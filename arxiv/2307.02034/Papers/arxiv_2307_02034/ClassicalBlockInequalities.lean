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

/-!
# Classical Block, Gram, and Bhatia–Davis Matrix Inequalities (Section 1)

Formalization of Section 1 of Jean-Christophe Bourin and Eun-Young Lee, *Diagonal and off-diagonal
blocks of positive definite partitioned matrices* (`main.tex`,
lines 83–183), over `[RCLike 𝕜]` ($\mathbb{R}$ or $\mathbb{C}$):

1. Tao's block eigenvalue inequality ((1.1)).
2. Spectral unitary alignment and the Bhatia–Kittaneh inequality ((1.2)).
3. Polar-absorbed off-diagonal block geometric-mean bound ((1.6)).
4. Gram-sum and single-pair AGM bounds ((1.3) and $n = 1$).
5. Polar factorization of the positive semidefinite matrix geometric mean ((1.4)).
6. Bhatia–Davis unitarily invariant norm Schwarz inequality ((1.5)), normalized trace
   limit, and determinantal Schwarz inequality.

## Main declarations

- `Papers.arxiv_2307_02034.PosSemidef.tao_two_mul_eigenvalues₀_abs_le`,
  `Papers.arxiv_2307_02034.PosSemidef.tao_two_mul_eigenvalues₀Ext_abs_le` ((1.1)).
- `Papers.arxiv_2307_02034.exists_unitary_le_conj_of_eigenvalues₀_le`,
  `Papers.arxiv_2307_02034.bhatiaKittaneh_abs_mul_le` ((1.2)).
- `Papers.arxiv_2307_02034.PosSemidef.fromBlocks_abs_le_posSemidefGeometricMean_and_half_add`
  ((1.6)).
- `Papers.arxiv_2307_02034.abs_sum_conjTranspose_mul_le_posSemidefGeometricMean_and_half_add`
  ((1.3)),
  `Papers.arxiv_2307_02034.abs_conjTranspose_mul_le_posSemidefGeometricMean_and_half_add`,
  `Papers.arxiv_2307_02034.abs_conjTranspose_mul_le_half_add` ($n = 1$ case).
- `Papers.arxiv_2307_02034.PosSemidef.posSemidefGeometricMean_polar_factorization`,
  `Papers.arxiv_2307_02034.PosDef.posSemidefGeometricMean_polar_factorization_unique`
  ((1.4)).
- `Papers.arxiv_2307_02034.bhatiaDavis_seminorm_rpow_sum_conjTranspose_mul` ((1.5)),
  `Papers.arxiv_2307_02034.tendsto_normalized_trace_abs_rpow_det`,
  `Papers.arxiv_2307_02034.re_det_abs_sum_conjTranspose_mul_sq_le`.

## Source correspondence

Corresponds to `main.tex`, lines 83–183.
-/

public section

noncomputable section

open Filter Finset Module Set Topology
open scoped BigOperators ComplexOrder MatrixOrder ENNReal

namespace Papers.arxiv_2307_02034

open Matrix

/-! ### Private Algebraic and Spectral Helpers -/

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

end PrivateHelpers

/-! ### Section 1: Arithmetic–Geometric Mean Inequalities -/

section Section1

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Tao's block eigenvalue inequality** (`\eqref{eqT}`): if `M = [[A, X], [Xᴴ, B]]` is positive
semidefinite, then `2 * λ_j(|X|) ≤ λ_j(M)` for every `j : Fin (Fintype.card n)`. -/
theorem PosSemidef.tao_two_mul_eigenvalues₀_abs_le {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) (j : Fin (Fintype.card n)) :
    2 * (isHermitian_abs X).eigenvalues₀ j ≤
      hM.isHermitian.eigenvalues₀ (Fin.castLE (by simp [Fintype.card_sum]) j) :=
  hM.two_mul_eigenvalues₀_abs_le j

/-- **Zero-extended Tao block eigenvalue inequality** (`\eqref{eqT}`): if
`M = [[A, X], [Xᴴ, B]]` is positive semidefinite, then
`2 * eigenvalues₀Ext (CFC.abs X) j ≤ eigenvalues₀Ext M j` for all `j : ℕ`. -/
theorem PosSemidef.tao_two_mul_eigenvalues₀Ext_abs_le {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) (j : ℕ) :
    2 * eigenvalues₀Ext (CFC.abs X) j ≤ eigenvalues₀Ext (Matrix.fromBlocks A X Xᴴ B) j :=
  hM.two_mul_eigenvalues₀Ext_abs_le j

/-- **Spectral unitary alignment**: for Hermitian matrices `P` and `Q`, the decreasing eigenvalues
of `P` are pointwise bounded by those of `Q` if and only if there exists a unitary matrix
`U ∈ unitaryGroup n 𝕜` such that `P ≤ U * Q * Uᴴ` in the Loewner order. -/
theorem exists_unitary_le_conj_of_eigenvalues₀_le {P Q : Matrix n n 𝕜}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (∀ j : Fin (Fintype.card n), hP.eigenvalues₀ j ≤ hQ.eigenvalues₀ j) ↔
      ∃ U ∈ unitaryGroup n 𝕜, P ≤ U * Q * Uᴴ := by
  constructor
  · intro hle
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have hdiag_le :
        diagonal (fun i : n ↦ (hP.eigenvalues i : 𝕜)) ≤
          diagonal (fun i : n ↦ (hQ.eigenvalues i : 𝕜)) := by
      rw [Matrix.le_iff]
      have hdiff : diagonal (fun i : n ↦ (hQ.eigenvalues i : 𝕜)) -
          diagonal (fun i : n ↦ (hP.eigenvalues i : 𝕜)) =
          diagonal (fun i : n ↦ ((hQ.eigenvalues i - hP.eigenvalues i : ℝ) : 𝕜)) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiff]
      refine PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by
        have hi := hle (e.symm i)
        change hP.eigenvalues i ≤ hQ.eigenvalues i at hi
        simpa using sub_nonneg.mpr hi, by simp⟩
    let UP : Matrix n n 𝕜 := hP.eigenvectorUnitary
    let UQ : Matrix n n 𝕜 := hQ.eigenvectorUnitary
    have hPspec : P = UP * diagonal (fun i : n ↦ (hP.eigenvalues i : 𝕜)) * UPᴴ := by
      have h0 := hP.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h0
      exact h0
    have hQspec : Q = UQ * diagonal (fun i : n ↦ (hQ.eigenvalues i : 𝕜)) * UQᴴ := by
      have h0 := hQ.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h0
      exact h0
    have hUQd : UQᴴ * Q * UQ = diagonal (fun i : n ↦ (hQ.eigenvalues i : 𝕜)) := by
      have hUQ1 : UQᴴ * UQ = 1 := by
        simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ.eigenvectorUnitary.2
      nth_rw 1 [hQspec]
      calc UQᴴ * (UQ * diagonal (fun i : n ↦ (hQ.eigenvalues i : 𝕜)) * UQᴴ) * UQ
          = (UQᴴ * UQ) * diagonal (fun i : n ↦ (hQ.eigenvalues i : 𝕜)) * (UQᴴ * UQ) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal (fun i : n ↦ (hQ.eigenvalues i : 𝕜)) := by
            rw [hUQ1, Matrix.one_mul, Matrix.mul_one]
    let U : Matrix n n 𝕜 := UP * UQᴴ
    have hU : U ∈ unitaryGroup n 𝕜 :=
      mul_mem hP.eigenvectorUnitary.2 (Unitary.star_mem hQ.eigenvectorUnitary.2)
    refine ⟨U, hU, ?_⟩
    have hconj : UP * diagonal (fun i : n ↦ (hQ.eigenvalues i : 𝕜)) * UPᴴ = U * Q * Uᴴ := by
      rw [← hUQd]
      simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hPspec, ← hconj, Matrix.le_iff]
    rw [Matrix.le_iff] at hdiag_le
    have hsub : UP * diagonal (fun i : n ↦ (hQ.eigenvalues i : 𝕜)) * UPᴴ -
        UP * diagonal (fun i : n ↦ (hP.eigenvalues i : 𝕜)) * UPᴴ =
        UP * (diagonal (fun i : n ↦ (hQ.eigenvalues i : 𝕜)) -
          diagonal (fun i : n ↦ (hP.eigenvalues i : 𝕜))) * UPᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    exact hdiag_le.mul_mul_conjTranspose_same UP
  · rintro ⟨U, hU, hle⟩ j
    have hUQU : (U * Q * Uᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose U hQ
    rw [← eigenvalues₀Ext_eq_eigenvalues₀ hP j.isLt,
      ← eigenvalues₀Ext_eq_eigenvalues₀ hQ j.isLt,
      ← eigenvalues₀Ext_unitary_conj Q hU j.val]
    exact eigenvalues₀Ext_mono hP hUQU hle j.val

private lemma exists_unitary_abs_le_add_quarter_iff_eigenvalues₀ {T : Matrix n n 𝕜}
    (hT : T.IsHermitian) (H : Matrix n n 𝕜) :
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

/-- **Bhatia–Kittaneh inequality** (`\eqref{eqBK}`): for any `A, B : Matrix n n 𝕜`, there exists a
unitary matrix `U ∈ unitaryGroup n 𝕜` such that
`CFC.abs (A * B) ≤ U * ((2⁻¹ : ℝ) • (Aᴴ * A + B * Bᴴ)) * Uᴴ`. -/
theorem bhatiaKittaneh_abs_mul_le (A B : Matrix n n 𝕜) :
    ∃ U ∈ unitaryGroup n 𝕜,
      CFC.abs (A * B) ≤ U * ((2⁻¹ : ℝ) • (Aᴴ * A + B * Bᴴ)) * Uᴴ := by
  let K : Matrix n (n ⊕ n) 𝕜 := Matrix.fromCols Aᴴ B
  have hKhK : Kᴴ * K = Matrix.fromBlocks (A * Aᴴ) (A * B) (A * B)ᴴ (Bᴴ * B) := by
    have hKh : Kᴴ = Matrix.fromRows A Bᴴ := by
      rw [show K = Matrix.fromCols Aᴴ B from rfl, conjTranspose_fromCols_eq_fromRows_conjTranspose,
        conjTranspose_conjTranspose]
    rw [hKh]
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
      fromRows_mul_fromCols A Bᴴ Aᴴ B
  have hKKh : K * Kᴴ = Aᴴ * A + B * Bᴴ := by
    have hKh : Kᴴ = Matrix.fromRows A Bᴴ := by
      rw [show K = Matrix.fromCols Aᴴ B from rfl, conjTranspose_fromCols_eq_fromRows_conjTranspose,
        conjTranspose_conjTranspose]
    rw [hKh, show K = Matrix.fromCols Aᴴ B from rfl, fromCols_mul_fromRows]
  have hM : (Matrix.fromBlocks (A * Aᴴ) (A * B) (A * B)ᴴ (Bᴴ * B)).PosSemidef := by
    rw [← hKhK]
    exact posSemidef_conjTranspose_mul_self K
  have hKKh_psd : (Aᴴ * A + B * Bᴴ).PosSemidef := by
    rw [← hKKh]
    exact posSemidef_self_mul_conjTranspose K
  have hhalf_herm : ((2⁻¹ : ℝ) • (Aᴴ * A + B * Bᴴ)).IsHermitian :=
    isHermitian_real_smul hKKh_psd.isHermitian (2⁻¹)
  refine (exists_unitary_le_conj_of_eigenvalues₀_le (isHermitian_abs (A * B)) hhalf_herm).mp
    fun j ↦ ?_
  have htao := (PosSemidef.tao_two_mul_eigenvalues₀_abs_le hM) j
  let T : EuclideanSpace 𝕜 (n ⊕ n) →ₗ[𝕜] EuclideanSpace 𝕜 n := K.toEuclideanLin
  have hT_adj_self : LinearMap.adjoint T ∘ₗ T = (Kᴴ * K).toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    exact (toLpLin_mul_same (p := 2) Kᴴ K).symm
  have hT_self_adj : T ∘ₗ LinearMap.adjoint T = (K * Kᴴ).toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    exact (toLpLin_mul_same (p := 2) K Kᴴ).symm
  have hsym_eq :
      hM.isHermitian.eigenvalues₀ (Fin.castLE (by simp [Fintype.card_sum]) j) =
        hKKh_psd.isHermitian.eigenvalues₀ j := by
    have hj_sum : j.val < Fintype.card (n ⊕ n) := by
      have := j.isLt; rw [Fintype.card_sum]; omega
    have h1 : hM.isHermitian.eigenvalues₀ (Fin.castLE (by simp [Fintype.card_sum]) j) =
        T.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace ⟨j.val, hj_sum⟩ := by
      simp only [Matrix.IsHermitian.eigenvalues₀]
      have hcongr := LinearMap.IsSymmetric.eigenvalues_congr
        (hT_adj_self.trans (congrArg Matrix.toEuclideanLin hKhK))
        T.isSymmetric_adjoint_comp_self (isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian)
        finrank_euclideanSpace
      exact (congrFun hcongr ⟨j.val, hj_sum⟩).symm
    have h2 : T.isSymmetric_self_comp_adjoint.eigenvalues finrank_euclideanSpace ⟨j.val, j.isLt⟩ =
        hKKh_psd.isHermitian.eigenvalues₀ j := by
      simp only [Matrix.IsHermitian.eigenvalues₀]
      have hcongr := LinearMap.IsSymmetric.eigenvalues_congr
        (hT_self_adj.trans (congrArg Matrix.toEuclideanLin hKKh))
        T.isSymmetric_self_comp_adjoint (isSymmetric_toEuclideanLin_iff.mpr hKKh_psd.isHermitian)
        finrank_euclideanSpace
      exact congrFun hcongr j
    rw [h1, ← h2]
    exact T.eigenvalues_adjoint_comp_self_eq_eigenvalues_self_comp_adjoint
      finrank_euclideanSpace finrank_euclideanSpace hj_sum j.isLt
  rw [hsym_eq] at htao
  rw [eigenvalues₀_real_smul hKKh_psd.isHermitian (by norm_num : (0 : ℝ) ≤ 2⁻¹) j]
  linarith

/-- **Polar-absorbed block AGM trick** (`\eqref{trick}`): if
`[[A, Xᴴ], [X, B]]` is positive semidefinite, then there exists a unitary matrix
`V ∈ unitaryGroup n 𝕜` such that `|X| ≤ A # (Vᴴ * B * V) ≤ (1 / 2) • (A + Vᴴ * B * V)`. -/
theorem PosSemidef.fromBlocks_abs_le_posSemidefGeometricMean_and_half_add {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A Xᴴ X B).PosSemidef) :
    ∃ V ∈ unitaryGroup n 𝕜,
      CFC.abs X ≤ posSemidefGeometricMean A (Vᴴ * B * V) ∧
        posSemidefGeometricMean A (Vᴴ * B * V) ≤ (1 / 2 : ℝ) • (A + Vᴴ * B * V) := by
  obtain ⟨V, hV, hVX⟩ := exists_unitary_mul_abs_eq X
  have hblk := hM.fromBlocks_abs_of_polar hV hVX
  have hA : A.PosSemidef := by
    have heq : A = (Matrix.fromBlocks A Xᴴ X B).submatrix Sum.inl Sum.inl := by ext i j; rfl
    exact heq ▸ hM.submatrix Sum.inl
  have hB : B.PosSemidef := by
    have heq : B = (Matrix.fromBlocks A Xᴴ X B).submatrix Sum.inr Sum.inr := by ext i j; rfl
    exact heq ▸ hM.submatrix Sum.inr
  have hVBV : (Vᴴ * B * V).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using hB.mul_mul_conjTranspose_same Vᴴ
  exact ⟨V, hV,
    hA.le_posSemidefGeometricMean_of_fromBlocks hVBV (isHermitian_abs X) hblk,
    hA.posSemidefGeometricMean_le_half_add hVBV⟩

/-- **Gram-sum block AGM inequality** (`\eqref{eq1}` and AGM consequence): for any finite families
`A, B : ι → Matrix d d 𝕜`, there exists a unitary matrix `V ∈ unitaryGroup d 𝕜` such that
`|∑ i, (B i)ᴴ * A i| ≤ (∑ i, (A i)ᴴ * A i) # (Vᴴ * (∑ i, (B i)ᴴ * B i) * V)` and this
geometric mean is at most `(1 / 2) • ((∑ i, (A i)ᴴ * A i) + Vᴴ * (∑ i, (B i)ᴴ * B i) * V)`. -/
theorem abs_sum_conjTranspose_mul_le_posSemidefGeometricMean_and_half_add
    {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d] (A B : ι → Matrix d d 𝕜) :
    ∃ V ∈ unitaryGroup d 𝕜,
      CFC.abs (∑ i, (B i)ᴴ * A i) ≤
          posSemidefGeometricMean (∑ i, (A i)ᴴ * A i) (Vᴴ * (∑ i, (B i)ᴴ * B i) * V) ∧
        posSemidefGeometricMean (∑ i, (A i)ᴴ * A i) (Vᴴ * (∑ i, (B i)ᴴ * B i) * V) ≤
          (1 / 2 : ℝ) • ((∑ i, (A i)ᴴ * A i) + Vᴴ * (∑ i, (B i)ᴴ * B i) * V) := by
  have hterm (i : ι) :
      (Matrix.fromBlocks ((A i)ᴴ * A i) ((A i)ᴴ * B i)
        ((B i)ᴴ * A i) ((B i)ᴴ * B i)).PosSemidef := by
    let M : Matrix d (d ⊕ d) 𝕜 := Matrix.fromCols (A i) (B i)
    have hM : Mᴴ * M =
        Matrix.fromBlocks ((A i)ᴴ * A i) ((A i)ᴴ * B i) ((B i)ᴴ * A i) ((B i)ᴴ * B i) := by
      have hMh : Mᴴ = Matrix.fromRows (A i)ᴴ (B i)ᴴ :=
        conjTranspose_fromCols_eq_fromRows_conjTranspose (A i) (B i)
      rw [hMh, show M = Matrix.fromCols (A i) (B i) from rfl, fromRows_mul_fromCols]
    rw [← hM]
    exact posSemidef_conjTranspose_mul_self M
  have hsum :
      (Matrix.fromBlocks (∑ i, (A i)ᴴ * A i) (∑ i, (B i)ᴴ * A i)ᴴ
        (∑ i, (B i)ᴴ * A i) (∑ i, (B i)ᴴ * B i)).PosSemidef := by
    have hblocks :
        Matrix.fromBlocks (∑ i, (A i)ᴴ * A i) (∑ i, (B i)ᴴ * A i)ᴴ
          (∑ i, (B i)ᴴ * A i) (∑ i, (B i)ᴴ * B i) =
          ∑ i : ι, Matrix.fromBlocks ((A i)ᴴ * A i) ((A i)ᴴ * B i)
            ((B i)ᴴ * A i) ((B i)ᴴ * B i) := by
      ext (r | r) (s | s) <;> simp [Matrix.sum_apply, conjTranspose_sum, conjTranspose_mul]
    rw [hblocks]
    exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      PosSemidef.zero fun i _ ↦ hterm i
  exact (PosSemidef.fromBlocks_abs_le_posSemidefGeometricMean_and_half_add hsum)

/-- **Single-pair (`n = 1`) Gram AGM inequality**: for any `A, B : Matrix d d 𝕜`, there exists a
unitary matrix `V ∈ unitaryGroup d 𝕜` such that
`|Bᴴ * A| ≤ (Aᴴ * A) # (Vᴴ * (Bᴴ * B) * V) ≤ (1 / 2) • (Aᴴ * A + Vᴴ * (Bᴴ * B) * V)`. -/
theorem abs_conjTranspose_mul_le_posSemidefGeometricMean_and_half_add
    {d : Type*} [Fintype d] [DecidableEq d] (A B : Matrix d d 𝕜) :
    ∃ V ∈ unitaryGroup d 𝕜,
      CFC.abs (Bᴴ * A) ≤ posSemidefGeometricMean (Aᴴ * A) (Vᴴ * (Bᴴ * B) * V) ∧
        posSemidefGeometricMean (Aᴴ * A) (Vᴴ * (Bᴴ * B) * V) ≤
          (1 / 2 : ℝ) • (Aᴴ * A + Vᴴ * (Bᴴ * B) * V) := by
  simpa using abs_sum_conjTranspose_mul_le_posSemidefGeometricMean_and_half_add
    (fun _ : Unit ↦ A) (fun _ : Unit ↦ B)

/-- **Single-pair (`n = 1`) complement to Bhatia–Kittaneh**: for any `A, B : Matrix d d 𝕜`, there
exists a unitary matrix `V ∈ unitaryGroup d 𝕜` such that
`CFC.abs (Bᴴ * A) ≤ (1 / 2) • (Aᴴ * A + Vᴴ * (Bᴴ * B) * V)`. -/
theorem abs_conjTranspose_mul_le_half_add {d : Type*} [Fintype d] [DecidableEq d]
    (A B : Matrix d d 𝕜) :
    ∃ V ∈ unitaryGroup d 𝕜,
      CFC.abs (Bᴴ * A) ≤ (1 / 2 : ℝ) • (Aᴴ * A + Vᴴ * (Bᴴ * B) * V) := by
  obtain ⟨V, hV, h1, h2⟩ := abs_conjTranspose_mul_le_posSemidefGeometricMean_and_half_add A B
  exact ⟨V, hV, h1.trans h2⟩

/-- **Polar factorization of the geometric mean** (`\eqref{eq-geom}`): for positive semidefinite
matrices `A, B : Matrix n n 𝕜`, there exists `W ∈ unitaryGroup n 𝕜` such that
`A # B = CFC.sqrt A * W * CFC.sqrt B`. -/
theorem PosSemidef.posSemidefGeometricMean_polar_factorization {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ W ∈ unitaryGroup n 𝕜, posSemidefGeometricMean A B = CFC.sqrt A * W * CFC.sqrt B :=
  hA.exists_unitary_posSemidefGeometricMean_eq hB

/-- **Unique polar factorization of the positive definite geometric mean** (`\eqref{eq-geom}`):
when `A` and `B` are positive definite, there exists a unique `W ∈ unitaryGroup n 𝕜` such that
`A # B = CFC.sqrt A * W * CFC.sqrt B`. -/
theorem PosDef.posSemidefGeometricMean_polar_factorization_unique {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    ∃! W : Matrix n n 𝕜, W ∈ unitaryGroup n 𝕜 ∧
      posSemidefGeometricMean A B = CFC.sqrt A * W * CFC.sqrt B :=
  hA.existsUnique_unitary_posSemidefGeometricMean_eq hB

/-- **Bhatia–Davis norm Schwarz inequality** (`\eqref{eq-BD}`): for any finite families
`A, B : ι → Matrix d d 𝕜`, any `α > 0`, and any unitarily invariant seminorm `N` on
`EuclideanSpace 𝕜 d`,
`(N |∑ i, (B i)ᴴ * A i| ^ α) ^ 2 ≤ N |∑ i, (B i)ᴴ * B i| ^ α * N |∑ i, (A i)ᴴ * A i| ^ α`. -/
theorem bhatiaDavis_seminorm_rpow_sum_conjTranspose_mul
    {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (A B : ι → Matrix d d 𝕜) {α : ℝ} (hα : 0 < α)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 d) (EuclideanSpace 𝕜 d)) :
    (N (CFC.abs (∑ i, (B i)ᴴ * A i) ^ α).toEuclideanLin) ^ 2 ≤
      N (CFC.abs (∑ i, (B i)ᴴ * B i) ^ α).toEuclideanLin *
        N (CFC.abs (∑ i, (A i)ᴴ * A i) ^ α).toEuclideanLin := by
  let P : Matrix d d 𝕜 := ∑ i, (A i)ᴴ * A i
  let Q : Matrix d d 𝕜 := ∑ i, (B i)ᴴ * B i
  let H : Matrix d d 𝕜 := CFC.abs (∑ i, (B i)ᴴ * A i)
  have hP : P.PosSemidef :=
    Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
      fun i _ ↦ posSemidef_conjTranspose_mul_self (A i)
  have hQ : Q.PosSemidef :=
    Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
      fun i _ ↦ posSemidef_conjTranspose_mul_self (B i)
  obtain ⟨V, hV, hle, -⟩ := abs_sum_conjTranspose_mul_le_posSemidefGeometricMean_and_half_add A B
  have hV' : Vᴴ ∈ unitaryGroup d 𝕜 := Unitary.star_mem hV
  have hVQV : (Vᴴ * Q * V).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using hQ.mul_mul_conjTranspose_same Vᴴ
  have hBD := (posSemidef_abs (∑ i, (B i)ᴴ * A i)).seminorm_rpow_sq_le_of_le_posSemidefGeometricMean
    hP hVQV hle hα N
  have hconj : (Vᴴ * Q * V) ^ α = Vᴴ * (Q ^ α) * V := by
    simpa only [conjTranspose_conjTranspose] using hQ.rpow_unitary_conj hV' α
  have hN_eq : N ((Vᴴ * Q * V) ^ α).toEuclideanLin = N (Q ^ α).toEuclideanLin := by
    rw [hconj]
    let U₁ : EuclideanSpace 𝕜 d ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 d :=
      UnitaryGroup.toLinearIsometryEquiv ⟨Vᴴ, hV'⟩
    let U₂ : EuclideanSpace 𝕜 d ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 d :=
      UnitaryGroup.toLinearIsometryEquiv ⟨V, hV⟩
    have hcomp : (Vᴴ * (Q ^ α) * V).toEuclideanLin =
        (U₁ : EuclideanSpace 𝕜 d →ₗ[𝕜] EuclideanSpace 𝕜 d) ∘ₗ
          (Q ^ α).toEuclideanLin ∘ₗ (U₂ : EuclideanSpace 𝕜 d →ₗ[𝕜] EuclideanSpace 𝕜 d) := by
      have hcoe (W : unitaryGroup d 𝕜) :
          ((UnitaryGroup.toLinearIsometryEquiv W :
              EuclideanSpace 𝕜 d ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 d) :
            EuclideanSpace 𝕜 d →ₗ[𝕜] EuclideanSpace 𝕜 d) = (W : Matrix d d 𝕜).toEuclideanLin := by
        ext x i
        change ((UnitaryGroup.toLinearIsometryEquiv W x).ofLp i) =
          (((W : Matrix d d 𝕜).toEuclideanLin x).ofLp i)
        rw [UnitaryGroup.toLinearIsometryEquiv_apply, toEuclideanLin, toLpLin_apply]
      rw [hcoe ⟨Vᴴ, hV'⟩, hcoe ⟨V, hV⟩, Matrix.mul_assoc, toLpLin_mul_same (p := 2),
        toLpLin_mul_same (p := 2)]
    rw [hcomp]
    exact N.map_linearIsometryEquiv_comp_comp U₁ U₂ (Q ^ α).toEuclideanLin
  rw [hN_eq, mul_comm (N (P ^ α).toEuclideanLin)] at hBD
  rw [abs_of_posSemidef hQ, abs_of_posSemidef hP]
  exact hBD

/-- **Normalized trace limit to the determinant**: for any matrix `X : Matrix d d 𝕜` on a nonempty
finite index type `d`, `((Fintype.card d : ℝ)⁻¹ * RCLike.re (CFC.abs X ^ α).trace) ^ (1 / α)`
converges to `(RCLike.re (CFC.abs X).det) ^ (1 / Fintype.card d)` as `α → 0⁺`. -/
theorem tendsto_normalized_trace_abs_rpow_det {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] (X : Matrix d d 𝕜) :
    Tendsto (fun α : ℝ ↦
        ((Fintype.card d : ℝ)⁻¹ * RCLike.re ((CFC.abs X ^ α).trace)) ^ (1 / α))
      (𝓝[>] 0) (𝓝 ((RCLike.re (CFC.abs X).det) ^ (1 / (Fintype.card d : ℝ)))) :=
  (posSemidef_abs X).tendsto_normalized_trace_rpow_det

/-- **Determinantal Schwarz inequality**: for any finite families `A, B : ι → Matrix d d 𝕜`,
`RCLike.re (CFC.abs (∑ i, (B i)ᴴ * A i)).det ^ 2 ≤
  RCLike.re (∑ i, (B i)ᴴ * B i).det * RCLike.re (∑ i, (A i)ᴴ * A i).det`. -/
theorem re_det_abs_sum_conjTranspose_mul_sq_le
    {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d] (A B : ι → Matrix d d 𝕜) :
    RCLike.re (CFC.abs (∑ i, (B i)ᴴ * A i)).det ^ 2 ≤
      RCLike.re (∑ i, (B i)ᴴ * B i).det * RCLike.re (∑ i, (A i)ᴴ * A i).det := by
  rcases isEmpty_or_nonempty d with hd | hd
  · simp [Matrix.det_isEmpty]
  · let P : Matrix d d 𝕜 := ∑ i, (A i)ᴴ * A i
    let Q : Matrix d d 𝕜 := ∑ i, (B i)ᴴ * B i
    let X : Matrix d d 𝕜 := ∑ i, (B i)ᴴ * A i
    have hP : P.PosSemidef :=
      Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
        fun i _ ↦ posSemidef_conjTranspose_mul_self (A i)
    have hQ : Q.PosSemidef :=
      Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
        fun i _ ↦ posSemidef_conjTranspose_mul_self (B i)
    have hX : (CFC.abs X).PosSemidef := posSemidef_abs X
    let N₁ := TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜
      (EuclideanSpace 𝕜 d) (EuclideanSpace 𝕜 d) 1
    have hN_eq {M : Matrix d d 𝕜} (hM : M.PosSemidef) {α : ℝ} :
        N₁ (M ^ α).toEuclideanLin = RCLike.re ((M ^ α).trace) := by
      have hMα : (M ^ α).PosSemidef := posSemidef_rpow M α
      have h1 := (schattenNorm_eq_tauCeti_schatten (p := (1 : ℝ≥0∞)) ENNReal.one_ne_top
        (M ^ α)).symm
      rw [ENNReal.toReal_one] at h1
      rw [h1, schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hMα,
        CFC.rpow_one _ hMα.nonneg, div_one, Real.rpow_one]
    let m : ℝ := Fintype.card d
    have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
    have h_ev : ∀ᶠ α : ℝ in 𝓝[>] 0,
        (((m⁻¹ * RCLike.re ((CFC.abs X ^ α).trace)) ^ (1 / α)) ^ 2) ≤
          ((m⁻¹ * RCLike.re ((CFC.abs Q ^ α).trace)) ^ (1 / α)) *
            ((m⁻¹ * RCLike.re ((CFC.abs P ^ α).trace)) ^ (1 / α)) := by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hBD := bhatiaDavis_seminorm_rpow_sum_conjTranspose_mul A B hα N₁
      have hXα : (CFC.abs X ^ α).PosSemidef := posSemidef_rpow _ α
      have hQα : (Q ^ α).PosSemidef := posSemidef_rpow _ α
      have hPα : (P ^ α).PosSemidef := posSemidef_rpow _ α
      rw [abs_of_posSemidef hQ, abs_of_posSemidef hP] at hBD ⊢
      change (N₁ (CFC.abs X ^ α).toEuclideanLin) ^ 2 ≤
        N₁ (Q ^ α).toEuclideanLin * N₁ (P ^ α).toEuclideanLin at hBD
      rw [hN_eq hX, hN_eq hQ, hN_eq hP] at hBD
      have htrX : 0 ≤ RCLike.re ((CFC.abs X ^ α).trace) := by
        rw [← hN_eq hX]; exact apply_nonneg N₁ _
      have htrQ : 0 ≤ RCLike.re ((Q ^ α).trace) := by
        rw [← hN_eq hQ]; exact apply_nonneg N₁ _
      have htrP : 0 ≤ RCLike.re ((P ^ α).trace) := by
        rw [← hN_eq hP]; exact apply_nonneg N₁ _
      have hnorm :
          (m⁻¹ * RCLike.re ((CFC.abs X ^ α).trace)) ^ 2 ≤
            (m⁻¹ * RCLike.re ((Q ^ α).trace)) * (m⁻¹ * RCLike.re ((P ^ α).trace)) := by
        have hsq := mul_le_mul_of_nonneg_left hBD (sq_nonneg m⁻¹)
        linarith [show m⁻¹ ^ 2 * RCLike.re ((CFC.abs X ^ α).trace) ^ 2 =
            (m⁻¹ * RCLike.re ((CFC.abs X ^ α).trace)) ^ 2 by ring,
          show m⁻¹ ^ 2 * (RCLike.re ((Q ^ α).trace) * RCLike.re ((P ^ α).trace)) =
            (m⁻¹ * RCLike.re ((Q ^ α).trace)) * (m⁻¹ * RCLike.re ((P ^ α).trace)) by ring]
      have hrpow := Real.rpow_le_rpow (sq_nonneg _) hnorm (one_div_pos.mpr hα).le
      rw [← Real.rpow_natCast (m⁻¹ * RCLike.re ((CFC.abs X ^ α).trace)) 2,
        ← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr hm.le) htrX),
        Nat.cast_ofNat, mul_comm (2 : ℝ) (1 / α),
        Real.rpow_mul (mul_nonneg (inv_nonneg.mpr hm.le) htrX),
        Real.rpow_two,
        Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hm.le) htrQ)
          (mul_nonneg (inv_nonneg.mpr hm.le) htrP)] at hrpow
      exact hrpow
    have hlim_lhs :
        Tendsto (fun α : ℝ ↦ ((m⁻¹ * RCLike.re ((CFC.abs X ^ α).trace)) ^ (1 / α)) ^ 2)
          (𝓝[>] 0) (𝓝 (((RCLike.re (CFC.abs X).det) ^ (1 / m)) ^ 2)) :=
      (tendsto_normalized_trace_abs_rpow_det X).pow 2
    have hlim_rhs :
        Tendsto (fun α : ℝ ↦
            ((m⁻¹ * RCLike.re ((CFC.abs Q ^ α).trace)) ^ (1 / α)) *
              ((m⁻¹ * RCLike.re ((CFC.abs P ^ α).trace)) ^ (1 / α)))
          (𝓝[>] 0)
          (𝓝 ((RCLike.re (CFC.abs Q).det) ^ (1 / m) *
            (RCLike.re (CFC.abs P).det) ^ (1 / m))) :=
      (tendsto_normalized_trace_abs_rpow_det Q).mul (tendsto_normalized_trace_abs_rpow_det P)
    have hlim_le := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs h_ev
    rw [abs_of_posSemidef hQ, abs_of_posSemidef hP] at hlim_le
    have hdet_nonneg {M : Matrix d d 𝕜} (hM : M.PosSemidef) : 0 ≤ RCLike.re M.det := by
      rw [hM.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
      exact Finset.prod_nonneg fun i _ ↦ hM.eigenvalues_nonneg i
    have hpow := pow_le_pow_left₀ (sq_nonneg _) hlim_le (Fintype.card d)
    have hrpow_id {x : ℝ} (hx : 0 ≤ x) :
        ((x ^ (1 / m)) ^ Fintype.card d) = x := by
      rw [← Real.rpow_natCast (x ^ (1 / m)) (Fintype.card d),
        ← Real.rpow_mul hx, show (Fintype.card d : ℝ) = m from rfl,
        one_div_mul_cancel hm.ne', Real.rpow_one]
    rw [← pow_mul, mul_comm 2 (Fintype.card d), pow_mul, hrpow_id (hdet_nonneg hX),
      mul_pow, hrpow_id (hdet_nonneg hQ), hrpow_id (hdet_nonneg hP)] at hpow
    exact hpow

end Section1

end Papers.arxiv_2307_02034
