module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jingyang Li,
   Guojian Yin, "Restoration Guarantee of Image Inpainting via Low Rank Patch Matrix
   Completion", arXiv:2309.01328 (v1), https://arxiv.org/abs/2309.01328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01328.DeterministicRecovery
public import PaperLib.Probability.Concentration.BoundedDifferences

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Operator Concentration and McDiarmid Bounds for Patch-Based Completion

Formalization of parameter consequences from `PatchInpaintingAssumptions`, Lemma 3.5
(`lemma:estofptbomegapt-expectation`, `template.tex:601-632`) for `sampleOpB` and
`distinctSampleOpB`, and McDiarmid's lower tail bound on the number of distinct sampled pixels.

## Main declarations

- **Parameter consequences**: `one_le_K_n_Np_of_assumptions`, `one_le_M_of_assumptions`,
  `patch_dims_le_four_mul_sq`, `one_le_K_inv_mul_nu_mul_totalRank`,
  `K_le_M_mul_totalRank_mul_N_sq`, `two_mul_N_le_lifted_dim`.
- **Lemma 3.5 (i.i.d. `sampleOpB`)**: `probReal_sampleOpB_tangentProj_ge_le`,
  `probReal_sampleOpB_tangentProj_norm_ge_le`.
- **Distinct pixel count and `distinctSampleOpB`**: `probReal_card_image_lt_half_le`,
  `probReal_distinctSampleOpB_tangentProj_ge_le`.
-/

namespace Papers.arxiv_2309_01328

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator

public section

noncomputable section

private abbrev LiftedIdx (K n N_p : ℕ) := LiftedRow K n × LiftedCol K N_p

private lemma card_pixel (N : ℕ) : Fintype.card (Pixel N) = N ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, sq]

private lemma card_patchCoord (n : ℕ) : Fintype.card (PatchCoord n) = n ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, sq]

private lemma card_liftedIdx (K n N_p : ℕ) :
    Fintype.card (LiftedIdx K n N_p) = (K * n ^ 2) * (K * N_p) := by
  rw [Fintype.card_prod, Fintype.card_prod, card_patchCoord, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-! ### 1. Parameter Consequences from `PatchInpaintingAssumptions` -/

/-- Under `PatchInpaintingAssumptions` and `1 ≤ N`, all lifted dimensions `K`, `n`, `N_p` are at
least `1`. -/
lemma one_le_K_n_Np_of_assumptions {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν) (hN : 1 ≤ N) :
    1 ≤ K ∧ 1 ≤ n ∧ 1 ≤ N_p := by
  let ω₀ : Pixel N := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hprod : 0 < K * n ^ 2 * N_p := (hA.occurrence_pos ω₀).trans_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ω₀)).trans_eq
      (sum_pixelOccurrence_eq φ))
  exact ⟨Nat.pos_of_ne_zero fun h ↦ by simp [h] at hprod,
    Nat.pos_of_ne_zero fun h ↦ by simp [h] at hprod,
    Nat.pos_of_ne_zero fun h ↦ by simp [h] at hprod⟩

/-- Under `PatchInpaintingAssumptions` with `[NeZero N]`, the occurrence balance factor satisfies
`1 ≤ M`. -/
lemma one_le_M_of_assumptions {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν) [NeZero N] : 1 ≤ M := by
  have : (0 : ℝ) < (pixelOccurrence φ (0, 0) : ℝ) := Nat.cast_pos.mpr (hA.occurrence_pos (0, 0))
  nlinarith [hA.occurrence_ratio (0, 0) (0, 0)]

/-- Under `PatchInpaintingAssumptions` and `1 ≤ N`, row/column sparsity bounds yield `n^2 ≤ 4 N^2`
and `N_p ≤ 4 N^2`. -/
lemma patch_dims_le_four_mul_sq {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν) (hN : 1 ≤ N) :
    n ^ 2 ≤ 4 * N ^ 2 ∧ N_p ≤ 4 * N ^ 2 := by
  obtain ⟨hK, hn, hNp⟩ := one_le_K_n_Np_of_assumptions hA hN
  let k₀ : Fin K := ⟨0, by omega⟩; let i₀ : PatchCoord n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  refine ⟨?_, ?_⟩
  · rw [← card_patchCoord n, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun i : PatchCoord n ↦ φ k₀ i ⟨0, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)]
    exact (Finset.sum_le_sum fun ω _ ↦ hA.col_sparsity ω k₀ ⟨0, by omega⟩).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, card_pixel, smul_eq_mul, mul_comm])
  · rw [← Fintype.card_fin N_p, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun j : Fin N_p ↦ φ k₀ i₀ j) (fun _ _ ↦ Finset.mem_univ _)]
    exact (Finset.sum_le_sum fun ω _ ↦ hA.row_sparsity ω k₀ i₀).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, card_pixel, smul_eq_mul, mul_comm])

/-- Under `PatchInpaintingAssumptions`, `1 ≤ K`, `1 ≤ n`, and `0 < totalRank r_k`, incoherence
gives `1 ≤ K⁻¹ * ν * r` and `1 ≤ ν`. -/
lemma one_le_K_inv_mul_nu_mul_totalRank {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν) (hK : 1 ≤ K) (hn : 1 ≤ n)
    (hr : 0 < totalRank r_k) : 1 ≤ (K : ℝ)⁻¹ * ν * (totalRank r_k : ℝ) ∧ 1 ≤ ν := by
  classical
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : (0 : ℝ) < totalRank r_k := Nat.cast_pos.mpr hr
  obtain ⟨k₀, _, hk₀_ne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [← totalRank_def]; exact hr.ne')
  have hsum_k₀ : ∑ i : PatchCoord n, ∑ q, (S.U (k₀, i) q) ^ 2 = (r_k k₀ : ℝ) := by
    rw [Finset.sum_comm, Fintype.sum_sigma, Finset.sum_eq_single k₀]
    · have hsum_s : (∑ s : Fin (r_k k₀), ∑ i, S.U (k₀, i) ⟨k₀, s⟩ ^ 2) =
          ∑ s, ((S.U_k k₀)ᵀ * S.U_k k₀) s s :=
        Finset.sum_congr rfl fun s _ ↦ by simp [Matrix.mul_apply, BlockCompactSVD.U_apply, sq]
      rw [hsum_s, S.U_orthonormal k₀]; simp
    · exact fun k _ hne ↦ Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun i _ ↦ by
        simp [BlockCompactSVD.U_apply, hne.symm]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  have hle_k₀ : ((K * n ^ 2 : ℝ) / totalRank r_k) * r_k k₀ ≤ (n : ℝ) ^ 2 * ν := by
    rw [← hsum_k₀, Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ ↦ hA.incoh_U (k₀, i)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, card_patchCoord, nsmul_eq_mul, Nat.cast_pow])
  have hstep : (K : ℝ) / totalRank r_k * r_k k₀ ≤ ν := le_of_mul_le_mul_left
    ((show (n : ℝ) ^ 2 * ((K : ℝ) / totalRank r_k * r_k k₀) =
      ((K * n ^ 2 : ℝ) / totalRank r_k) * r_k k₀ by ring).trans_le hle_k₀) (sq_pos_of_pos hn_pos)
  have hK_div : (K : ℝ) ≤ ν * totalRank r_k := (div_le_iff₀ hr_pos).mp
    ((le_mul_of_one_le_right (by positivity)
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk₀_ne))).trans hstep)
  have hsum_all : ∑ p : LiftedRow K n, ∑ q, (S.U p q) ^ 2 = (totalRank r_k : ℝ) := by
    rw [Finset.sum_comm, show (∑ q : Σ k : Fin K, Fin (r_k k), ∑ p, S.U p q ^ 2) =
      ∑ q, (S.Uᵀ * S.U) q q from Finset.sum_congr rfl fun q _ ↦ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]]
    simp [S.U_transpose_mul_U, Fintype.card_sigma, totalRank_def]
  have hle_all : (K * n ^ 2 : ℝ) ≤ (K * n ^ 2 : ℝ) * ν := by
    have hsum : ((K * n ^ 2 : ℝ) / totalRank r_k) * totalRank r_k ≤ (K * n ^ 2 : ℝ) * ν := by
      conv_lhs => arg 2; rw [← hsum_all]
      rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun p _ ↦ hA.incoh_U p).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          card_patchCoord, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow])
    rwa [div_mul_cancel₀ _ hr_pos.ne'] at hsum
  refine ⟨?_, ?_⟩
  · rw [mul_assoc, ← div_eq_inv_mul]; exact (one_le_div hK_pos).mpr hK_div
  · exact le_of_mul_le_mul_left (by simpa using hle_all) (mul_pos hK_pos (sq_pos_of_pos hn_pos))

/-- Under `PatchInpaintingAssumptions`, `K ≤ M * totalRank r_k * N^2`. -/
lemma K_le_M_mul_totalRank_mul_N_sq {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν) (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n)
    (hNp : 1 ≤ N_p) (hr : 0 < totalRank r_k) :
    (K : ℝ) ≤ M * (totalRank r_k : ℝ) * (N : ℝ) ^ 2 := by
  classical
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  obtain ⟨k₀, _, hk₀_ne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [← totalRank_def]; exact hr.ne')
  obtain ⟨i₀, j₀, hz_ne⟩ : ∃ i₀ j₀, patchGroupMatrix φ z_star k₀ i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall; have hrk := hA.rank_eq k₀
    rw [show patchGroupMatrix φ z_star k₀ = 0 from by ext i j; exact hall i j,
      Matrix.rank_zero] at hrk; exact hk₀_ne hrk.symm
  let ω₀ : Pixel N := φ k₀ i₀ j₀
  have hz_ω₀ : z_star ω₀ ≠ 0 := by simpa [patchGroupMatrix_apply, ω₀] using hz_ne
  let K_pos : Finset (Fin K) := Finset.univ.filter fun k ↦ 0 < r_k k
  have hsub : (Finset.univ.filter fun t : Fin K × PatchCoord n × Fin N_p ↦
      φ t.1 t.2.1 t.2.2 = ω₀) ⊆ K_pos ×ˢ Finset.univ := fun ⟨k, i, j⟩ ht ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ k,
      Nat.pos_of_ne_zero fun hr0 ↦ ?_⟩, Finset.mem_univ _⟩
    have : IsEmpty (Fin (r_k k)) := ⟨fun s ↦ by have := s.isLt; simp [hr0] at this⟩
    have hent := congrFun (congrFun (S.svd_eq k) i) j
    simp only [patchGroupMatrix_apply, ht, Matrix.mul_apply, Fintype.sum_empty] at hent
    exact hz_ω₀ hent
  have hKpos_le : K_pos.card ≤ totalRank r_k := (Finset.card_eq_sum_ones K_pos).trans_le
    ((Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2).trans
      ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_eq (totalRank_def r_k).symm))
  have hocc_le : (pixelOccurrence φ ω₀ : ℝ) ≤ (totalRank r_k : ℝ) * (n ^ 2 * N_p : ℝ) := by
    exact_mod_cast (by
      rw [pixelOccurrence_def]
      refine (Finset.card_le_card hsub).trans ((Finset.card_product _ _).trans_le ?_)
      rw [Finset.card_univ, Fintype.card_prod, card_patchCoord, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hKpos_le : pixelOccurrence φ ω₀ ≤ totalRank r_k * (n ^ 2 * N_p))
  have hden_pos : 0 < M * (N : ℝ) ^ 2 := mul_pos hA.M_pos (sq_pos_of_pos (Nat.cast_pos.mpr hN))
  have hcomb := ((show (K : ℝ) / (M * (N : ℝ) ^ 2) * (n ^ 2 * N_p : ℝ) =
      (K * N_p * n ^ 2 : ℝ) / (M * (N : ℝ) ^ 2) by ring).trans_le
    (min_pixelOccurrence_ge hA hN ω₀)).trans hocc_le
  have hdiv := (div_le_iff₀ hden_pos).mp (le_of_mul_le_mul_right hcomb
    (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hn)) (Nat.cast_pos.mpr hNp)))
  exact (one_le_div hK_pos).mp ((one_le_div hK_pos).mpr (hdiv.trans_eq (by ring)))

/-- Under `PatchInpaintingAssumptions` and `1 ≤ N`, `2 * N ≤ K * n^2 + K * N_p`. -/
lemma two_mul_N_le_lifted_dim {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν) (hN : 1 ≤ N) :
    2 * N ≤ K * n ^ 2 + K * N_p := by
  obtain ⟨hK, _, _⟩ := one_le_K_n_Np_of_assumptions hA hN
  have hN2 : N ^ 2 ≤ K * n ^ 2 * N_p := by
    rw [← sum_pixelOccurrence_eq φ]
    calc N ^ 2 = ∑ _ω : Pixel N, 1 := by
          rw [Finset.sum_const, Finset.card_univ, card_pixel, smul_eq_mul, mul_one]
      _ ≤ ∑ ω : Pixel N, pixelOccurrence φ ω := Finset.sum_le_sum fun ω _ ↦ hA.occurrence_pos ω
  have hprod : N ^ 2 ≤ (K * n ^ 2) * (K * N_p) :=
    (hN2.trans (Nat.le_mul_of_pos_left _ hK)).trans_eq (by ring)
  exact (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp (by
    zify at hprod ⊢; nlinarith [sq_nonneg ((K : ℤ) * (n : ℤ) ^ 2 - (K : ℤ) * (N_p : ℤ))])

/-! ### 2. Rank-One Symmetric Operator Representation of `P_T B_ω P_T` -/

private def basisTangentVec {N K n N_p : ℕ} (φ : PatchMap N K n N_p) {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (ω : Pixel N)
    (p : LiftedIdx K n N_p) : ℝ := tangentProj S (samplingBasis φ ω) p.1 p.2

private def basisTangentOpMat {N K n N_p : ℕ} (φ : PatchMap N K n N_p) {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (ω : Pixel N) :
    Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ :=
  fun p q ↦ basisTangentVec φ S ω p * basisTangentVec φ S ω q

private def fullTangentOpMat {N K n N_p : ℕ} (φ : PatchMap N K n N_p) {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) :
    Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ := ∑ ω : Pixel N, basisTangentOpMat φ S ω

private def centeredSampleOpMat {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k)
    (k_real : ℝ) (ω : Pixel N) : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ :=
  ((N : ℝ) ^ 2 / k_real) • (basisTangentOpMat φ S ω - ((N : ℝ) ^ 2)⁻¹ • fullTangentOpMat φ S)

private lemma rankOneMat_dotProduct_mulVec {d : Type*} [Fintype d] (u v : d → ℝ) :
    star v ⬝ᵥ ((fun p q ↦ u p * u q) *ᵥ v) = (∑ p : d, u p * v p) ^ 2 := by
  simp only [dotProduct, star_trivial, mulVec, mul_assoc, ← Finset.mul_sum, sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

private lemma basisTangentOpMat_isSymm {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (ω : Pixel N) :
    (basisTangentOpMat φ S ω).IsSymm := by ext p q; simp [basisTangentOpMat, mul_comm]

private lemma fullTangentOpMat_isSymm {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) :
    (fullTangentOpMat φ S).IsSymm := by
  ext p q; simp [fullTangentOpMat, Matrix.sum_apply, basisTangentOpMat, mul_comm]

private lemma basisTangentOpMat_posSemidef {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (ω : Pixel N) :
    (basisTangentOpMat φ S ω).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (basisTangentOpMat_isSymm φ S ω)) fun v ↦ ?_
  rw [show basisTangentOpMat φ S ω = fun p q ↦ basisTangentVec φ S ω p * basisTangentVec φ S ω q
    from rfl, rankOneMat_dotProduct_mulVec]; exact sq_nonneg _

private lemma frobInner_tangentProj_samplingBasis_eq {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k)
    (H : LiftedMatrix K n N_p) (ω : Pixel N) :
    ∑ p : LiftedIdx K n N_p, basisTangentVec φ S ω p * H p.1 p.2 =
      frobInner (tangentProj S H) (samplingBasis φ ω) := by
  rw [frobInner_tangentProj_symm, frobInner_eq_sum, ← Fintype.sum_prod_type
    (f := fun p : LiftedIdx K n N_p ↦ H p.1 p.2 * tangentProj S (samplingBasis φ ω) p.1 p.2)]
  exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

private lemma fullTangentOpMat_le_one {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) :
    fullTangentOpMat φ S ≤ (1 : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ) := by
  rw [Matrix.le_iff]; refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_one.sub (fullTangentOpMat_isSymm φ S))) fun v ↦ ?_
  let H : LiftedMatrix K n N_p := fun i j ↦ v (i, j)
  have hv_norm : star v ⬝ᵥ ((1 : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ) *ᵥ v) =
      frobNorm H ^ 2 := by
    rw [one_mulVec, frobNorm_sq_eq_sum,
      ← Fintype.sum_prod_type (f := fun p : LiftedIdx K n N_p ↦ H p.1 p.2 ^ 2)]
    simp [dotProduct, H, sq]
  have hquad : star v ⬝ᵥ (fullTangentOpMat φ S *ᵥ v) =
      ∑ ω : Pixel N, frobInner (tangentProj S H) (samplingBasis φ ω) ^ 2 := by
    simp only [fullTangentOpMat, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [show basisTangentOpMat φ S ω = fun p q ↦ basisTangentVec φ S ω p * basisTangentVec φ S ω q
      from rfl, rankOneMat_dotProduct_mulVec, show (∑ p, basisTangentVec φ S ω p * v p) =
      ∑ p, basisTangentVec φ S ω p * H p.1 p.2 from rfl, frobInner_tangentProj_samplingBasis_eq]
  rw [sub_mulVec, dotProduct_sub, hv_norm, hquad]
  linarith [sum_frobInner_samplingBasis_sq_le φ (tangentProj S H),
    frobNorm_sq_eq_tangentProj_add_tangentProjCompl S H,
    sq_nonneg (frobNorm (tangentProjCompl S H))]

private lemma tangentProj_sum {N K n N_p : ℕ} {φ : PatchMap N K n N_p} {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) {α : Type*} (s : Finset α)
    (f : α → LiftedMatrix K n N_p) :
    tangentProj S (∑ x ∈ s, f x) = ∑ x ∈ s, tangentProj S (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tangentProj_def]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tangentProj_add, ih]

private lemma opNorm_ge_of_exists_frobNorm_gt {N K n N_p : ℕ} {α : Type*}
    (φ : PatchMap N K n N_p) {z_star : Image N} {r_k : Fin K → ℕ}
    (S : BlockCompactSVD φ z_star r_k) (hN : 1 ≤ N) (s : Finset α) (hs : 1 ≤ s.card)
    (g : α → Pixel N) {ε : ℝ}
    (hex : ∃ H : LiftedMatrix K n N_p, ε * frobNorm H < frobNorm (tangentProj S
      (((N : ℝ) ^ 2 / (s.card : ℝ)) • (∑ i ∈ s, singleSampleOpB φ (g i) (tangentProj S H)) -
        projB φ (tangentProj S H)))) :
    ε ≤ ‖∑ i ∈ s, centeredSampleOpMat φ S (s.card : ℝ) (g i)‖ := by
  obtain ⟨H, hH⟩ := hex
  have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs
  have hN2 : (N : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos (Nat.cast_pos.mpr hN)).ne'
  have hbmv (ω : Pixel N) (p : LiftedIdx K n N_p) :
      ∑ q : LiftedIdx K n N_p, basisTangentOpMat φ S ω p q * H q.1 q.2 =
        tangentProj S (singleSampleOpB φ ω (tangentProj S H)) p.1 p.2 := by
    simp only [basisTangentOpMat, mul_assoc, ← Finset.mul_sum]
    rw [frobInner_tangentProj_samplingBasis_eq, mul_comm]
    simp [singleSampleOpB_def, tangentProj_smul, basisTangentVec]
  set A := ∑ i ∈ s, centeredSampleOpMat φ S (s.card : ℝ) (g i)
  set M := tangentProj S (((N : ℝ) ^ 2 / (s.card : ℝ)) •
    (∑ i ∈ s, singleSampleOpB φ (g i) (tangentProj S H)) - projB φ (tangentProj S H))
  have hM (p : LiftedIdx K n N_p) : ∑ q : LiftedIdx K n N_p, A p q * H q.1 q.2 = M p.1 p.2 := by
    have hceq (ω : Pixel N) : centeredSampleOpMat φ S (s.card : ℝ) ω =
        ((N : ℝ) ^ 2 / (s.card : ℝ)) • basisTangentOpMat φ S ω -
          (s.card : ℝ)⁻¹ • fullTangentOpMat φ S := by
      simp only [centeredSampleOpMat, smul_sub, smul_smul]; congr 2; field_simp [hN2, hs_pos.ne']
    have hfull : ∑ q : LiftedIdx K n N_p, fullTangentOpMat φ S p q * H q.1 q.2 =
        tangentProj S (projB φ (tangentProj S H)) p.1 p.2 := by
      rw [projB_def, tangentProj_sum]
      simp only [fullTangentOpMat, Matrix.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ω _ ↦ hbmv ω p
    have hlhs : ∑ q : LiftedIdx K n N_p, A p q * H q.1 q.2 = ((N : ℝ) ^ 2 / (s.card : ℝ)) *
        (∑ i ∈ s, tangentProj S (singleSampleOpB φ (g i) (tangentProj S H)) p.1 p.2) -
        tangentProj S (projB φ (tangentProj S H)) p.1 p.2 := by
      simp_rw [A, hceq]; simp only [Matrix.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      simp_rw [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.smul_apply, smul_eq_mul,
        mul_assoc, ← Finset.mul_sum, hbmv]
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul, hfull]
    rw [hlhs]; dsimp only [M]; rw [tangentProj_sub, tangentProj_smul, tangentProj_sum]
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  let x : EuclideanSpace ℝ (LiftedIdx K n N_p) := WithLp.toLp 2 fun p ↦ H p.1 p.2
  have hl2 (X : LiftedMatrix K n N_p) : ‖(WithLp.toLp 2 fun p : LiftedIdx K n N_p ↦ X p.1 p.2 :
      EuclideanSpace ℝ (LiftedIdx K n N_p))‖ = frobNorm X := by
    rw [EuclideanSpace.norm_eq, frobNorm_def, frobInner_eq_sum,
      ← Fintype.sum_prod_type (f := fun p : LiftedIdx K n N_p ↦ X p.1 p.2 * X p.1 p.2)]
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ by simp [Real.norm_eq_abs, sq]
  have hAx : A *ᵥ x.ofLp = fun p ↦ M p.1 p.2 :=
    funext fun p ↦ by simpa [Matrix.mulVec, dotProduct, x] using hM p
  have hle : frobNorm M ≤ ‖A‖ * frobNorm H :=
    (by rw [hAx]; exact hl2 M :
      ‖(EuclideanSpace.equiv (LiftedIdx K n N_p) ℝ).symm (A *ᵥ x.ofLp)‖ = frobNorm M).symm.trans_le
      ((Matrix.l2_opNorm_mulVec A x).trans_eq (by rw [hl2 H]))
  have hH_pos : 0 < frobNorm H := by
    rcases (frobNorm_nonneg H).eq_or_lt with h0 | hpos
    · have hH0 : H = 0 := (frobNorm_eq_zero_iff H).mp h0.symm
      have hM0 : M = 0 := by
        simp [M, hH0, singleSampleOpB_def, projB_def, tangentProj_def, frobInner_zero_left]
      rw [hH0, hM0, (frobNorm_eq_zero_iff (0 : LiftedMatrix K n N_p)).mpr rfl, mul_zero] at hH
      exact absurd hH (lt_irrefl _)
    · exact hpos
  exact (lt_of_mul_lt_mul_right (lt_of_lt_of_le hH hle) hH_pos.le).le

/-! ### 3. Shared Bernstein Setup and Lemma 3.5 (`sampleOpB`) -/

private lemma tangentProj_eq_zero_of_totalRank_zero {N K n N_p : ℕ}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    (S : BlockCompactSVD φ z_star r_k) (hr0 : totalRank r_k = 0)
    (A : LiftedMatrix K n N_p) : tangentProj S A = 0 := by
  have : IsEmpty (Σ k : Fin K, Fin (r_k k)) := ⟨fun q ↦ by
    have hle : r_k q.1 ≤ totalRank r_k := by
      rw [totalRank_def]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q.1)
    have hq := q.2.isLt; omega⟩
  ext p q; simp [tangentProj_def, Matrix.mul_apply]

private lemma centeredSampleOpMat_bounds {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν) (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n)
    (hNp : 1 ≤ N_p) (hr_pos : 0 < totalRank r_k) {c_s k_real : ℝ} (hcs_pos : 0 < c_s)
    (hcs_le : c_s ≤ 1) (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2)
    (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2) (hk_pos : 0 < k_real) :
    let u := (8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) * (totalRank r_k : ℝ)
    (8 ≤ u) ∧ (∑ ω : Pixel N, centeredSampleOpMat φ S k_real ω = 0) ∧
    (∀ ω : Pixel N, (centeredSampleOpMat φ S k_real ω).IsSymm) ∧
    (∀ ω : Pixel N, ‖centeredSampleOpMat φ S k_real ω‖ ≤ u / k_real) ∧
    ((k_real / (N : ℝ) ^ 2) • ∑ ω : Pixel N, centeredSampleOpMat φ S k_real ω ^ 2 ≤
      (u / k_real) • (1 : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ)) := by
  have _ : NeZero N := ⟨by omega⟩
  have _ : Nonempty (LiftedIdx K n N_p) :=
    ⟨((⟨0, by omega⟩, (⟨0, by omega⟩, ⟨0, by omega⟩)), (⟨0, by omega⟩, ⟨0, by omega⟩))⟩
  set u : ℝ := (8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) * (totalRank r_k : ℝ)
  have hu8 : 8 ≤ u := by
    have hcs1 : 1 ≤ c_s ^ (-2 : ℤ) := by
      rw [_root_.zpow_neg, zpow_two, ← sq, one_le_inv₀ (sq_pos_of_pos hcs_pos)]
      exact pow_le_one₀ hcs_pos.le hcs_le
    have h2 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hcs1
      (one_le_M_of_assumptions hA)) (one_le_K_inv_mul_nu_mul_totalRank hA hK hn hr_pos).1
    linarith [show u = 8 * ((c_s ^ (-2 : ℤ) * M) * ((K : ℝ)⁻¹ * ν * (totalRank r_k : ℝ))) by ring]
  have hT (ω : Pixel N) : frobNorm (tangentProj S (samplingBasis φ ω)) ^ 2 ≤ u / (N : ℝ) ^ 2 :=
    (frobNorm_tangentProj_samplingBasis_sq_le hA hN hK hn hNp hcs_pos hcs_le
      hcs_n hcs_Np ω).trans_eq (by dsimp only [u]; ring)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hN)
  have hsum : ∑ ω : Pixel N, centeredSampleOpMat φ S k_real ω = 0 := by
    simp only [centeredSampleOpMat, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, card_pixel, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, smul_smul,
      inv_mul_cancel₀ hN2_pos.ne', one_smul]
    rw [show ∑ ω : Pixel N, basisTangentOpMat φ S ω = fullTangentOpMat φ S from rfl, sub_self,
      smul_zero]
  have hsymm (ω : Pixel N) : (centeredSampleOpMat φ S k_real ω).IsSymm :=
    ((basisTangentOpMat_isSymm φ S ω).sub ((fullTangentOpMat_isSymm φ S).smul _)).smul _
  set S_op := fullTangentOpMat φ S; set E := ((N : ℝ) ^ 2)⁻¹ • S_op; set B_op := u / (N : ℝ) ^ 2
  have hfull_psd : S_op.PosSemidef := Finset.sum_induction _
    (fun M : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ ↦ M.PosSemidef)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero fun α _ ↦ basisTangentOpMat_posSemidef φ S α
  have hB_psd : E.PosSemidef := hfull_psd.smul (inv_nonneg.mpr hN2_pos.le)
  have hB_ge : ((N : ℝ) ^ 2)⁻¹ ≤ B_op := by
    rw [← one_div]; exact div_le_div_of_nonneg_right (by linarith) hN2_pos.le
  have hsum_sq_vec (ω : Pixel N) : ∑ p : LiftedIdx K n N_p, basisTangentVec φ S ω p ^ 2 =
      frobNorm (tangentProj S (samplingBasis φ ω)) ^ 2 := by
    rw [frobNorm_sq_eq_sum, Fintype.sum_prod_type (α₁ := LiftedRow K n) (α₂ := LiftedCol K N_p)]
    rfl
  have hnorm (ω : Pixel N) : ‖centeredSampleOpMat φ S k_real ω‖ ≤ u / k_real := by
    set A := basisTangentOpMat φ S ω
    have hA_le : A ≤ (frobNorm (tangentProj S (samplingBasis φ ω)) ^ 2) • 1 := by
      rw [Matrix.le_iff]; refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr
        ((isSymm_one.smul _).sub (basisTangentOpMat_isSymm φ S ω))) fun v ↦ ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (basisTangentVec φ S ω) v
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        show star v ⬝ᵥ v = ∑ p, v p ^ 2 by simp [dotProduct, sq],
        show A = fun p q ↦ basisTangentVec φ S ω p * basisTangentVec φ S ω q from rfl,
        rankOneMat_dotProduct_mulVec, ← hsum_sq_vec ω]; linarith
    have hAc : A ≤ B_op • 1 := hA_le.trans (Matrix.le_iff.mpr (by
      rw [← sub_smul]; exact PosSemidef.one.smul (sub_nonneg.mpr (hT ω))))
    have hEc : E ≤ B_op • 1 := (Matrix.le_iff.mpr (by
      rw [← smul_sub]; exact (Matrix.le_iff.mp (fullTangentOpMat_le_one φ S)).smul
        (by positivity))).trans (Matrix.le_iff.mpr (by
      rw [← sub_smul]; exact PosSemidef.one.smul (sub_nonneg.mpr hB_ge)))
    have hAE : (A - E).IsSymm :=
      (basisTangentOpMat_isSymm φ S ω).sub ((fullTangentOpMat_isSymm φ S).smul _)
    have hle : ‖A - E‖ ≤ B_op := (hAE.norm_le_iff_lambdaMax_le B_op).mpr
      ⟨by rw [hAE.lambdaMax_le_iff_le_smul_one, Matrix.le_iff,
            show B_op • 1 - (A - E) = (B_op • 1 - A) + E by abel]
          exact (Matrix.le_iff.mp hAc).add hB_psd,
       by rw [hAE.neg.lambdaMax_le_iff_le_smul_one, Matrix.le_iff,
            show B_op • 1 - (-(A - E)) = (B_op • 1 - E) + A by abel]
          exact (Matrix.le_iff.mp hEc).add (basisTangentOpMat_posSemidef φ S ω)⟩
    rw [centeredSampleOpMat, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
      (by dsimp only [B_op]; field_simp [hN2_pos.ne'])
  have hvar : (k_real / (N : ℝ) ^ 2) • ∑ ω : Pixel N, centeredSampleOpMat φ S k_real ω ^ 2 ≤
      (u / k_real) • (1 : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ) := by
    have hS_eq : S_op = (N : ℝ) ^ 2 • E := by
      simp only [E, S_op, smul_smul, mul_inv_cancel₀ hN2_pos.ne', one_smul]
    have hsub_sq : (∑ ω : Pixel N, basisTangentOpMat φ S ω ^ 2) -
        ∑ ω : Pixel N, (basisTangentOpMat φ S ω - E) ^ 2 = (N : ℝ) ^ 2 • E ^ 2 := by
      have hterm (ω : Pixel N) : (basisTangentOpMat φ S ω - E) ^ 2 = basisTangentOpMat φ S ω ^ 2 -
          basisTangentOpMat φ S ω * E - E * basisTangentOpMat φ S ω + E ^ 2 := by
        simp only [sq, sub_mul, mul_sub]; abel
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, show ∑ ω : Pixel N, basisTangentOpMat φ S ω = S_op from rfl, hS_eq,
        Finset.sum_const, Finset.card_univ, card_pixel, ← Nat.cast_smul_eq_nsmul ℝ,
        Nat.cast_pow, smul_mul_assoc, mul_smul_comm, ← sq]; abel_nf
    have h1 : ∑ ω : Pixel N, (basisTangentOpMat φ S ω - E) ^ 2 ≤
        ∑ ω : Pixel N, basisTangentOpMat φ S ω ^ 2 := by
      rw [Matrix.le_iff, hsub_sq, show E ^ 2 = Eᴴ * E by
        rw [sq, conjTranspose_eq_transpose_of_trivial, ((fullTangentOpMat_isSymm φ S).smul _).eq]]
      exact (posSemidef_conjTranspose_mul_self E).smul (sq_nonneg _)
    have hsq_b (ω : Pixel N) : basisTangentOpMat φ S ω ^ 2 =
        (frobNorm (tangentProj S (samplingBasis φ ω)) ^ 2) • basisTangentOpMat φ S ω := by
      rw [sq]; ext p q; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        basisTangentOpMat, ← hsum_sq_vec ω, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have h2 : ∑ ω : Pixel N, basisTangentOpMat φ S ω ^ 2 ≤ B_op • S_op := by
      rw [Matrix.le_iff, show B_op • S_op - ∑ ω : Pixel N, basisTangentOpMat φ S ω ^ 2 =
        ∑ ω : Pixel N, (B_op - frobNorm (tangentProj S (samplingBasis φ ω)) ^ 2) •
          basisTangentOpMat φ S ω by
        simp only [S_op, fullTangentOpMat, Finset.smul_sum, ← Finset.sum_sub_distrib, hsq_b,
          sub_smul]]
      exact Finset.sum_induction _
        (fun M : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ ↦ M.PosSemidef)
        (fun _ _ a b ↦ a.add b) PosSemidef.zero
        fun ω _ ↦ (basisTangentOpMat_posSemidef φ S ω).smul (sub_nonneg.mpr (hT ω))
    have hB_op_nn : 0 ≤ B_op := by dsimp only [B_op]; positivity
    have hfull_B : B_op • S_op ≤
        B_op • (1 : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ) := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp (fullTangentOpMat_le_one φ S)).smul hB_op_nn
    have hsum_le : ∑ ω : Pixel N, (basisTangentOpMat φ S ω - E) ^ 2 ≤ B_op • 1 :=
      h1.trans (h2.trans hfull_B)
    have hsq (ω : Pixel N) : centeredSampleOpMat φ S k_real ω ^ 2 =
        ((N : ℝ) ^ 2 / k_real) ^ 2 • (basisTangentOpMat φ S ω - E) ^ 2 := by
      dsimp only [centeredSampleOpMat, E, S_op]; rw [sq, smul_mul_smul_comm, ← sq, ← sq]
    simp_rw [hsq, ← Finset.smul_sum, smul_smul]
    have hfin : ((k_real / (N : ℝ) ^ 2) * ((N : ℝ) ^ 2 / k_real) ^ 2) •
        ∑ ω : Pixel N, (basisTangentOpMat φ S ω - E) ^ 2 ≤
        ((k_real / (N : ℝ) ^ 2) * ((N : ℝ) ^ 2 / k_real) ^ 2) •
          (B_op • (1 : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ)) := by
      rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.mp hsum_le).smul (by positivity)
    refine hfin.trans_eq ?_; rw [smul_smul]; congr 1; dsimp only [B_op]
    field_simp [hN2_pos.ne', hk_pos.ne']
  exact ⟨hu8, hsum, hsymm, hnorm, hvar⟩

private lemma exp_tail_of_bernstein_bound {N K n N_p p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν) (hN : 2 ≤ N)
    {ε u k_real : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hu_pos : 0 < u) (hk_pos : 0 < k_real)
    (hk_lb : ((4 * (p + 2 : ℕ) : ℝ) / ε ^ 2) * u * Real.log (K * n ^ 2 + K * N_p : ℝ) ≤
      k_real) :
    2 * (Fintype.card (LiftedIdx K n N_p) : ℝ) * Real.exp (-(ε ^ 2 / 2) /
      (‖(u / k_real) • (1 : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ)‖ +
        (u / k_real) * ε / 3)) ≤ (K * n ^ 2 + K * N_p : ℝ) ^ (-(p : ℤ)) := by
  set B : ℝ := (K * n ^ 2 + K * N_p : ℝ)
  have hdim := two_mul_N_le_lifted_dim hA (by omega)
  have hB4 : (4 : ℝ) ≤ B := by dsimp only [B]; exact_mod_cast (by omega : 4 ≤ K * n ^ 2 + K * N_p)
  have hB_pos : 0 < B := by linarith
  have hcard_le : 2 * (Fintype.card (LiftedIdx K n N_p) : ℝ) ≤ B ^ 2 := by
    rw [show (Fintype.card (LiftedIdx K n N_p) : ℝ) = ((K : ℝ) * n ^ 2) * (K * N_p) by
      rw [card_liftedIdx]; push_cast; ring]
    nlinarith [sq_nonneg ((K : ℝ) * (n : ℝ) ^ 2 - (K : ℝ) * (N_p : ℝ))]
  have hV_norm : ‖(u / k_real) • (1 : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ)‖ ≤
      u / k_real := (norm_smul _ _).trans_le (by
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) Matrix.l2_opNorm_one_le)
  have hden_pos : 0 < ‖(u / k_real) • (1 : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ)‖ +
      (u / k_real) * ε / 3 := by positivity
  have hden_le : ‖(u / k_real) • (1 : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ)‖ +
      (u / k_real) * ε / 3 ≤ (4 / 3 : ℝ) * (u / k_real) := by
    linarith [mul_le_mul_of_nonneg_left hε_le (div_nonneg hu_pos.le hk_pos.le)]
  have h4p : (4 * (p + 2 : ℕ) : ℝ) * u * Real.log B ≤ ε ^ 2 * k_real :=
    (show (4 * (p + 2 : ℕ) : ℝ) * u * Real.log B =
      ε ^ 2 * (((4 * (p + 2 : ℕ) : ℝ) / ε ^ 2) * u * Real.log B) by
      field_simp [hε_pos.ne']).trans_le (mul_le_mul_of_nonneg_left hk_lb (sq_nonneg ε))
  have hrate : ((p + 2 : ℕ) : ℝ) * Real.log B ≤ (ε ^ 2 / 2) /
      (‖(u / k_real) • (1 : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ)‖ +
        (u / k_real) * ε / 3) := by
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity : 0 ≤ ε ^ 2 / 2) hden_pos hden_le)
    rw [le_div_iff₀ (by positivity)]
    calc ((p + 2 : ℕ) : ℝ) * Real.log B * ((4 / 3 : ℝ) * (u / k_real))
        = ((4 * (p + 2 : ℕ) : ℝ) * u * Real.log B) / (3 * k_real) := by push_cast; ring
      _ ≤ (ε ^ 2 * k_real) / (3 * k_real) := div_le_div_of_nonneg_right h4p (by positivity)
      _ ≤ ε ^ 2 / 2 := by rw [mul_div_mul_right _ _ hk_pos.ne']; nlinarith [sq_nonneg ε]
  have hexp_le : Real.exp (-(ε ^ 2 / 2) /
      (‖(u / k_real) • (1 : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ)‖ +
        (u / k_real) * ε / 3)) ≤ B ^ (-((p + 2 : ℕ) : ℤ)) := by
    rw [← Real.rpow_intCast B (-((p + 2 : ℕ) : ℤ)), Real.rpow_def_of_pos hB_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div]
    have hlhs : -((ε ^ 2 / 2) /
        (‖(u / k_real) • (1 : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ)‖ +
          (u / k_real) * ε / 3)) ≤ -(((p + 2 : ℕ) : ℝ) * Real.log B) := by linarith
    refine hlhs.trans_eq ?_
    push_cast; ring
  exact (mul_le_mul hcard_le hexp_le (Real.exp_pos _).le (sq_nonneg B)).trans_eq
    (by rw [← zpow_natCast B 2, ← zpow_add₀ hB_pos.ne']; congr 1; omega)

/-- Lemma 3.5 (`lemma:estofptbomegapt-expectation`) for i.i.d. sampling with replacement
(`sampleOpB`): operator-norm tail on `tangentProj` for general polynomial exponent `p ≥ 1`. -/
theorem probReal_sampleOpB_tangentProj_ge_le {N K n N_p m : ℕ}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 2 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p) (hm1 : 1 ≤ m)
    {c_s : ℝ} (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2) (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2)
    (p : ℕ) (hp : 1 ≤ p) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hm_lb : ((4 * (p + 2 : ℕ) : ℝ) / ε ^ 2) *
      (8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) * (totalRank r_k : ℝ) *
      Real.log (K * n ^ 2 + K * N_p : ℝ) ≤ (m : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω} {Λ : Fin m → Ω → Pixel N}
    (hΛ_ind : iIndepFun Λ μ_prob) (hΛ_unif : ∀ i : Fin m, IsUniformFintype (Λ i) μ_prob) :
    μ_prob.real {ω | ∃ H : LiftedMatrix K n N_p,
      ε * frobNorm H < frobNorm (tangentProj S
        (((N : ℝ) ^ 2 / (m : ℝ)) • sampleOpB φ (fun i ↦ Λ i ω) (tangentProj S H) -
          projB φ (tangentProj S H)))} ≤
      (K * n ^ 2 + K * N_p : ℝ) ^ (-(p : ℤ)) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have _ : Nonempty (Pixel N) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hB_pos : (0 : ℝ) < (K * n ^ 2 + K * N_p : ℝ) := by positivity
  let Bad : Set Ω := {ω | ∃ H : LiftedMatrix K n N_p, ε * frobNorm H < frobNorm (tangentProj S
    (((N : ℝ) ^ 2 / (m : ℝ)) • sampleOpB φ (fun i ↦ Λ i ω) (tangentProj S H) -
      projB φ (tangentProj S H)))}
  change μ_prob.real Bad ≤ _
  rcases Nat.eq_zero_or_pos (totalRank r_k) with hr0 | hr_pos
  · have hempty : Bad = ∅ := by
      ext ω; simp only [Bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_lt]
      intro H; rw [tangentProj_eq_zero_of_totalRank_zero S hr0,
        (frobNorm_eq_zero_iff (0 : LiftedMatrix K n N_p)).mpr rfl]
      exact mul_nonneg hε_pos.le (frobNorm_nonneg H)
    rw [hempty, measureReal_empty]; exact zpow_nonneg hB_pos.le _
  · have _ : IsProbabilityMeasure μ_prob := (hΛ_unif ⟨0, by omega⟩).isProbabilityMeasure
    have _ : Nonempty (LiftedIdx K n N_p) :=
      ⟨((⟨0, hK⟩, (⟨0, hn⟩, ⟨0, hn⟩)), (⟨0, hK⟩, ⟨0, hNp⟩))⟩
    set u : ℝ := (8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) * (totalRank r_k : ℝ)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    obtain ⟨hu8, hZ_sum, hZ_symm, hZ_norm, hZ_var⟩ := centeredSampleOpMat_bounds φ S hA
      (by omega) hK hn hNp hr_pos hcs_pos hcs_le hcs_n hcs_Np hm_pos
    let Zf := centeredSampleOpMat φ S (m : ℝ)
    let Z : Fin m → Ω → Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ := fun i ω ↦ Zf (Λ i ω)
    have hZ_mean : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∫ ω, Z i ω ∂μ_prob = 0 := fun i _ ↦ by
      change ∫ ω, Zf (Λ i ω) ∂μ_prob = 0
      rw [(hΛ_unif i).integral_comp Zf, hZ_sum, smul_zero]
    have hV_le : ∑ i ∈ (Finset.univ : Finset (Fin m)), ∫ ω, (Z i ω) ^ 2 ∂μ_prob ≤
        (u / (m : ℝ)) • (1 : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ) := by
      have hsingle (i : Fin m) : ∫ ω, (Z i ω) ^ 2 ∂μ_prob =
          ((N : ℝ) ^ 2)⁻¹ • ∑ α : Pixel N, (Zf α) ^ 2 := by
        change ∫ ω, (fun α ↦ (Zf α) ^ 2) (Λ i ω) ∂μ_prob = _
        rw [(hΛ_unif i).integral_comp (fun α ↦ (Zf α) ^ 2), card_pixel, Nat.cast_pow]
      simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        show (m : ℝ) * ((N : ℝ) ^ 2)⁻¹ = (m : ℝ) / (N : ℝ) ^ 2 by ring]
      exact hZ_var
    have hbern := Matrix.matrix_bernstein_norm
      (hΛ_ind.comp (fun _ ↦ Zf) (fun _ ↦ measurable_of_finite _))
      (fun i ↦ ((measurable_of_finite Zf).comp (hΛ_unif i).measurable_of_discrete).aemeasurable)
      (by positivity : 0 ≤ u / (m : ℝ)) (fun _ _ ↦ Filter.Eventually.of_forall fun ω ↦ hZ_symm _)
      hZ_mean (fun _ _ ↦ Filter.Eventually.of_forall fun ω ↦ hZ_norm _) hV_le hε_pos.le
    have hset : Bad ⊆ {ω : Ω | ε ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin m)), Z i ω‖} := by
      rintro ω ⟨H, hH⟩
      have hop := opNorm_ge_of_exists_frobNorm_gt φ S (by omega) Finset.univ (by simp [hm1])
        (fun i ↦ Λ i ω) ⟨H, by simpa only [Finset.card_univ, Fintype.card_fin, ← sampleOpB_def]
          using hH⟩
      rwa [Finset.card_univ, Fintype.card_fin] at hop
    have hm_lb' : ((4 * (p'.succ + 2 : ℕ) : ℝ) / ε ^ 2) * u *
        Real.log (K * n ^ 2 + K * N_p : ℝ) ≤ (m : ℝ) := by simpa only [u, mul_assoc] using hm_lb
    exact (measureReal_mono hset).trans (hbern.trans (exp_tail_of_bernstein_bound hA hN
      hε_pos hε_le (by linarith) hm_pos hm_lb'))

/-- Lemma 3.5 (`lemma:estofptbomegapt-expectation`, `p = 10` form): with probability at least
`1 - (N_1 + N_2)^{-10}`, the normalized i.i.d. sampling operator approximates `projB` on `P_T`
within `ε` in both operator norm and quadratic form. -/
theorem probReal_sampleOpB_tangentProj_norm_ge_le {N K n N_p m : ℕ}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 2 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p) (hm1 : 1 ≤ m)
    {c_s : ℝ} (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2) (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hm_lb : ((48 : ℝ) / ε ^ 2) *
      (8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) * (totalRank r_k : ℝ) *
      Real.log (K * n ^ 2 + K * N_p : ℝ) ≤ (m : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω} {Λ : Fin m → Ω → Pixel N}
    (hΛ_ind : iIndepFun Λ μ_prob) (hΛ_unif : ∀ i : Fin m, IsUniformFintype (Λ i) μ_prob) :
    1 - (K * n ^ 2 + K * N_p : ℝ) ^ (-10 : ℤ) ≤
      μ_prob.real {ω | ∀ H : LiftedMatrix K n N_p,
        frobNorm (tangentProj S
          (((N : ℝ) ^ 2 / (m : ℝ)) • sampleOpB φ (fun i ↦ Λ i ω) (tangentProj S H) -
            projB φ (tangentProj S H))) ≤ ε * frobNorm H ∧
        |frobInner H (tangentProj S
          (((N : ℝ) ^ 2 / (m : ℝ)) • sampleOpB φ (fun i ↦ Λ i ω) (tangentProj S H) -
            projB φ (tangentProj S H)))| ≤ ε * frobNorm H ^ 2} := by
  have _ : Nonempty (Pixel N) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have _ : IsProbabilityMeasure μ_prob := (hΛ_unif ⟨0, by omega⟩).isProbabilityMeasure
  let G' : Set (Fin m → Pixel N) := {x | ∀ H : LiftedMatrix K n N_p, frobNorm (tangentProj S
      (((N : ℝ) ^ 2 / (m : ℝ)) • sampleOpB φ x (tangentProj S H) - projB φ (tangentProj S H))) ≤
      ε * frobNorm H ∧ |frobInner H (tangentProj S (((N : ℝ) ^ 2 / (m : ℝ)) •
      sampleOpB φ x (tangentProj S H) - projB φ (tangentProj S H)))| ≤ ε * frobNorm H ^ 2}
  let G : Set Ω := (fun ω i ↦ Λ i ω) ⁻¹' G'
  have hG_meas : MeasurableSet G :=
    (IsUniformFintype.pi_of_iIndepFun hΛ_ind hΛ_unif).measurable_preimage G'
  have hsub : Gᶜ ⊆ {ω | ∃ H : LiftedMatrix K n N_p, ε * frobNorm H < frobNorm (tangentProj S
      (((N : ℝ) ^ 2 / (m : ℝ)) • sampleOpB φ (fun i ↦ Λ i ω) (tangentProj S H) -
        projB φ (tangentProj S H)))} := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, G, G', Set.mem_preimage, Set.mem_ofPred_eq, not_forall, not_and,
      not_le] at hω
    obtain ⟨H, hH⟩ := hω
    refine ⟨H, lt_of_not_ge fun hle ↦ not_lt_of_ge ?_ (hH hle)⟩
    exact (abs_frobInner_le H _).trans
      ((mul_le_mul_of_nonneg_left hle (frobNorm_nonneg H)).trans_eq (by ring))
  have hm_lb' : ((4 * (10 + 2 : ℕ) : ℝ) / ε ^ 2) * (8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) *
      (totalRank r_k : ℝ) * Real.log (K * n ^ 2 + K * N_p : ℝ) ≤ (m : ℝ) := by
    norm_num at hm_lb ⊢; exact hm_lb
  have hbad := (measureReal_mono hsub).trans (probReal_sampleOpB_tangentProj_ge_le hA hN hK hn hNp
    hm1 hcs_pos hcs_le hcs_n hcs_Np 10 (by omega) hε_pos hε_le hm_lb' hΛ_ind hΛ_unif)
  rw [measureReal_compl hG_meas, probReal_univ] at hbad
  change 1 - (K * n ^ 2 + K * N_p : ℝ) ^ (-((10 : ℕ) : ℤ)) ≤ μ_prob.real G; linarith

/-! ### 4. McDiarmid Lower Tail for Distinct Pixel Count -/

private lemma hasBoundedDifferences_card_image (N m : ℕ) :
    HasBoundedDifferences (fun x : Fin m → Pixel N ↦ ((Finset.univ.image x).card : ℝ))
      (fun _ : Fin m ↦ (1 : ℝ)) := by
  classical
  have hins (i : Fin m) (y : Fin m → Pixel N) :
      Finset.univ.image y = insert (y i) ((Finset.univ.erase i).image y) := by
    rw [← Finset.image_insert, Finset.insert_erase (Finset.mem_univ i)]
  rw [hasBoundedDifferences_iff]; intro i x x' hxx'
  let S₀ : Finset (Pixel N) := (Finset.univ.erase i).image x
  have hS₀' : S₀ = (Finset.univ.erase i).image x' :=
    Finset.image_congr fun j hj ↦ hxx' j (Finset.ne_of_mem_erase hj)
  have hbd (y : Fin m → Pixel N) (hS : S₀ = (Finset.univ.erase i).image y) :
      (S₀.card : ℝ) ≤ (Finset.univ.image y).card ∧
        ((Finset.univ.image y).card : ℝ) ≤ S₀.card + 1 := by
    have hy := hins i y; rw [← hS] at hy
    exact ⟨by exact_mod_cast (by rw [hy]; exact Finset.card_le_card (Finset.subset_insert _ _)),
      by exact_mod_cast (by rw [hy]; exact Finset.card_insert_le _ _)⟩
  obtain ⟨h1a, h1b⟩ := hbd x rfl; obtain ⟨h2a, h2b⟩ := hbd x' hS₀'
  rw [abs_le]; constructor <;> linarith

private lemma integral_card_image_pi {N m : ℕ} (hN : 1 ≤ N)
    {μ_pi : Measure (Fin m → Pixel N)}
    (hpi : IsUniformFintype (id : (Fin m → Pixel N) → (Fin m → Pixel N)) μ_pi) :
    ∫ x : Fin m → Pixel N, ((Finset.univ.image x).card : ℝ) ∂μ_pi =
      (N : ℝ) ^ 2 * (1 - (1 - ((N : ℝ) ^ 2)⁻¹) ^ m) := by
  classical
  have hN2_ne : (N : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos (Nat.cast_pos.mpr hN)).ne'
  have hsum_card : (∑ x : Fin m → Pixel N, ((Finset.univ.image x).card : ℝ)) =
      (N : ℝ) ^ 2 * (((N : ℝ) ^ 2) ^ m - ((N : ℝ) ^ 2 - 1) ^ m) := by
    simp_rw [show ∀ x : Fin m → Pixel N, ((Finset.univ.image x).card : ℝ) =
      ∑ ω : Pixel N, (if ω ∈ Finset.univ.image x then (1 : ℝ) else 0) from fun x ↦ by simp]
    rw [Finset.sum_comm]
    have hcount (ω : Pixel N) :
        (∑ x : Fin m → Pixel N, if ω ∈ Finset.univ.image x then (1 : ℝ) else 0) =
          ((N : ℝ) ^ 2) ^ m - ((N : ℝ) ^ 2 - 1) ^ m := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      let A : Finset (Fin m → Pixel N) := Fintype.piFinset fun _ : Fin m ↦ Finset.univ.erase ω
      have hcomp : A = (Finset.univ.filter fun x : Fin m → Pixel N ↦ ω ∈ Finset.univ.image x)ᶜ := by
        ext x; simp [A, eq_comm]
      have hpart : (Finset.univ.filter fun x : Fin m → Pixel N ↦ ω ∈ Finset.univ.image x).card +
          A.card = (N ^ 2) ^ m := by
        rw [hcomp, Finset.card_add_card_compl, Fintype.card_fun, card_pixel, Fintype.card_fin]
      have hA_card : A.card = (N ^ 2 - 1) ^ m := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ ω),
          Finset.card_univ, card_pixel, Finset.card_univ, Fintype.card_fin]
      have h1 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN
      have hnat : (Finset.univ.filter fun x : Fin m → Pixel N ↦
          ω ∈ Finset.univ.image x).card = (N ^ 2) ^ m - (N ^ 2 - 1) ^ m := by omega
      rw [hnat, Nat.cast_sub (Nat.pow_le_pow_left (by omega) _)]; push_cast [h1]; rfl
    simp_rw [hcount, Finset.sum_const, Finset.card_univ, card_pixel, nsmul_eq_mul]; push_cast; rfl
  change ∫ x, (fun y : Fin m → Pixel N ↦ ((Finset.univ.image y).card : ℝ)) (id x) ∂μ_pi = _
  rw [hpi.integral_comp (fun y : Fin m → Pixel N ↦ ((Finset.univ.image y).card : ℝ)),
    smul_eq_mul, Fintype.card_fun, card_pixel, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow,
    hsum_card, show ((N : ℝ) ^ 2) ^ m - ((N : ℝ) ^ 2 - 1) ^ m =
    ((N : ℝ) ^ 2) ^ m * (1 - (1 - ((N : ℝ) ^ 2)⁻¹) ^ m) by
      rw [mul_sub, mul_one, ← mul_pow]; congr 1; field_simp [hN2_ne]]
  field_simp [hN2_ne]

private lemma one_sub_one_sub_inv_pow_ge {N m : ℕ} (hN : 1 ≤ N) (hm2 : m ≤ N ^ 2) :
    (5 / 8 : ℝ) * (m : ℝ) ≤ (N : ℝ) ^ 2 * (1 - (1 - ((N : ℝ) ^ 2)⁻¹) ^ m) := by
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hN)
  have hN2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 N hN
  have hbase_nn : 0 ≤ 1 - ((N : ℝ) ^ 2)⁻¹ := by linarith [(inv_le_one_iff₀).mpr (Or.inr hN2_ge1)]
  set t : ℝ := (m : ℝ) / (N : ℝ) ^ 2; have ht_ge : 0 ≤ t := by positivity
  have hpow_exp : (1 - ((N : ℝ) ^ 2)⁻¹) ^ m ≤ Real.exp (-t) :=
    (pow_le_pow_left₀ (b := Real.exp (-((N : ℝ) ^ 2)⁻¹)) hbase_nn
      (by linarith [Real.add_one_le_exp (-((N : ℝ) ^ 2)⁻¹)]) m).trans_eq
      (by rw [← Real.exp_nat_mul]; dsimp only [t]; ring_nf)
  have hexp_one_gt : (8 / 3 : ℝ) < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg zero_le_one 5
    have hval : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 65 / 24 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  have hexp_neg1_lt : Real.exp (-1) < 3 / 8 := by
    rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos 1)]; linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by have := (div_le_one hN2_pos).mpr (by exact_mod_cast hm2 : (m : ℝ) ≤ (N : ℝ) ^ 2); linarith)
    ht_ge (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hconv
  have hexp_t : Real.exp (-t) ≤ 1 - (5 / 8 : ℝ) * t := by
    linarith [mul_le_mul_of_nonneg_left hexp_neg1_lt.le ht_ge]
  calc (5 / 8 : ℝ) * (m : ℝ) = (N : ℝ) ^ 2 * ((5 / 8 : ℝ) * t) := by
        dsimp only [t]; field_simp [hN2_pos.ne']
    _ ≤ (N : ℝ) ^ 2 * (1 - (1 - ((N : ℝ) ^ 2)⁻¹) ^ m) :=
        mul_le_mul_of_nonneg_left (by linarith) hN2_pos.le

/-- McDiarmid's lower tail bound on the number of distinct sampled pixels: for `1 ≤ m ≤ N^2`,
the event `2 * |(Finset.univ.image (fun i ↦ Λ i ω))| < m` has probability at most
`exp (-m / 32)`. -/
theorem probReal_card_image_lt_half_le {N m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hm2 : m ≤ N ^ 2)
    {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω} {Λ : Fin m → Ω → Pixel N}
    (hΛ_ind : iIndepFun Λ μ_prob) (hΛ_unif : ∀ i : Fin m, IsUniformFintype (Λ i) μ_prob) :
    μ_prob.real {ω | 2 * (Finset.univ.image (fun i ↦ Λ i ω)).card < m} ≤
      Real.exp (-(m : ℝ) / 32) := by
  classical
  have _ : Nonempty (Pixel N) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let ν : Measure (Pixel N) := ((Fintype.card (Pixel N) : ℕ) : ℝ≥0∞)⁻¹ • Measure.count
  have hν : IsUniformFintype (id : Pixel N → Pixel N) ν :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [ν]⟩
  have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let μ_pi : Measure (Fin m → Pixel N) := Measure.pi fun _ : Fin m ↦ ν
  let σ : Fin m → (Fin m → Pixel N) → Pixel N := fun i x ↦ x i
  have hσ_ind : iIndepFun σ μ_pi :=
    iIndepFun_pi (X := fun _ : Fin m ↦ (id : Pixel N → Pixel N)) fun _ ↦ aemeasurable_id
  have hσ_unif : ∀ i : Fin m, IsUniformFintype (σ i) μ_pi := fun i ↦
    isUniformFintype_iff.mpr ⟨fun a ↦ measurable_pi_apply i (measurableSet_singleton a), fun a ↦ by
      rw [(measurePreserving_eval (fun _ ↦ ν) i).measure_preimage
        (measurableSet_singleton a).nullMeasurableSet]
      simpa using hν.measure_preimage_singleton a⟩
  have hpi_unif := IsUniformFintype.pi_of_iIndepFun hσ_ind hσ_unif
  have hY_unif := IsUniformFintype.pi_of_iIndepFun hΛ_ind hΛ_unif
  let S_bad : Set (Fin m → Pixel N) := {x | 2 * (Finset.univ.image x).card < m}
  have heq_prob : μ_prob.real {ω | 2 * (Finset.univ.image (fun i ↦ Λ i ω)).card < m} =
      μ_pi.real S_bad := by
    change μ_prob.real ((fun ω i ↦ Λ i ω) ⁻¹' S_bad) = _
    rw [hY_unif.measureReal_preimage S_bad, ← hpi_unif.measureReal_preimage S_bad]; rfl
  let f : (Fin m → Pixel N) → ℝ := fun x ↦ ((Finset.univ.image x).card : ℝ)
  have hS_sub : S_bad ⊆ {x | f x - ∫ y, f y ∂μ_pi ≤ -((m : ℝ) / 8)} := fun x hx ↦ by
    have hint : (5 / 8 : ℝ) * (m : ℝ) ≤ ∫ y, f y ∂μ_pi := by
      rw [integral_card_image_pi hN hpi_unif]; exact one_sub_one_sub_inv_pow_ge hN hm2
    have hfx : 2 * ((Finset.univ.image x).card : ℝ) < (m : ℝ) := by exact_mod_cast hx
    change f x - ∫ y, f y ∂μ_pi ≤ -((m : ℝ) / 8); linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have htail := (hasBoundedDifferences_card_image N m).measureReal_sub_integral_le_neg_le
    (fun _ : Fin m ↦ ν) (measurable_of_finite f) (ε := (m : ℝ) / 8) (by positivity)
  have hexp_eq : -2 * ((m : ℝ) / 8) ^ 2 / ∑ _i : Fin m, (1 : ℝ) ^ 2 = -(m : ℝ) / 32 := by
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hm_pos.ne']; ring
  rw [hexp_eq] at htail; exact heq_prob.trans_le ((measureReal_mono hS_sub).trans htail)

/-! ### 5. Distinct-Support Operator Concentration (`distinctSampleOpB`) -/

private lemma uniformOn_finset_real_apply {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Finset α) (E : Set α) [DecidablePred (· ∈ E)] :
    (uniformOn (P : Set α)).real E = ((P.filter fun s ↦ s ∈ E).card : ℝ) / (P.card : ℝ) := by
  have h := Finset.measureReal_map_uniformOn_finset_apply P id E.toFinite.measurableSet
  simp only [Measure.map_id, id_eq] at h; rw [h]

private lemma probReal_card_image_eq_and_mem_le {N m k : ℕ} (hkN : k ≤ N ^ 2)
    {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω} {Λ : Fin m → Ω → Pixel N}
    (hΛ_ind : iIndepFun Λ μ_prob) (hΛ_unif : ∀ i : Fin m, IsUniformFintype (Λ i) μ_prob)
    (E : Set (Finset (Pixel N))) :
    μ_prob.real {ω | (Finset.univ.image (fun i ↦ Λ i ω)).card = k ∧
        Finset.univ.image (fun i ↦ Λ i ω) ∈ E} ≤
      (uniformOn ((Finset.univ : Finset (Pixel N)).powersetCard k :
        Set (Finset (Pixel N)))).real E := by
  classical
  let Y : Ω → (Fin m → Pixel N) := fun ω i ↦ Λ i ω
  have hY_unif := IsUniformFintype.pi_of_iIndepFun hΛ_ind hΛ_unif
  let P_k : Finset (Finset (Pixel N)) := (Finset.univ : Finset (Pixel N)).powersetCard k
  let fiber : Finset (Pixel N) → Finset (Fin m → Pixel N) :=
    fun s ↦ Finset.univ.filter fun f ↦ Finset.univ.image f = s
  have hfiber_eq : ∀ s₁ ∈ P_k, ∀ s₂ ∈ P_k, (fiber s₁).card = (fiber s₂).card := by
    intro s₁ hs₁ s₂ hs₂
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq s₁ s₂
      ((Finset.mem_powersetCard_univ.mp hs₁).trans (Finset.mem_powersetCard_univ.mp hs₂).symm)
    have hσ_img : s₁.image σ = s₂ := by simpa [Finset.map_eq_image] using hσ
    refine Finset.card_bij (fun f _ ↦ σ ∘ f) (fun f hf ↦ ?_)
      (fun _ _ _ _ heq ↦ funext fun i ↦ σ.injective (congrFun heq i)) (fun g hg ↦ ?_)
    · rw [Finset.mem_filter] at hf ⊢
      exact ⟨Finset.mem_univ _, by rw [Finset.image_comp, hf.2, hσ_img]⟩
    · rw [Finset.mem_filter] at hg
      refine ⟨σ.symm ∘ g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by funext i; simp⟩
      rw [Finset.image_comp, hg.2, ← hσ_img, Finset.image_image]; simp
  obtain ⟨s₀, _, hs₀_card⟩ := Finset.exists_subset_card_eq
    (by rw [Finset.card_univ, card_pixel]; exact hkN : k ≤ (Finset.univ : Finset (Pixel N)).card)
  have hs₀_mem : s₀ ∈ P_k := Finset.mem_powersetCard_univ.mpr hs₀_card
  set C : ℕ := (fiber s₀).card
  have hbi (Q : Finset (Finset (Pixel N))) (hQ : Q ⊆ P_k) :
      (Finset.univ.filter fun f : Fin m → Pixel N ↦ Finset.univ.image f ∈ Q).card = Q.card * C := by
    have heq : (Finset.univ.filter fun f : Fin m → Pixel N ↦ Finset.univ.image f ∈ Q) =
        Q.biUnion fiber := by
      ext f; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨Finset.univ.image f, h, rfl⟩, fun ⟨s, hs, hfs⟩ ↦ hfs ▸ hs⟩
    rw [heq, Finset.card_biUnion (fun s₁ _ s₂ _ hne ↦ Finset.disjoint_left.mpr fun f h₁ h₂ ↦ by
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact hne (h₁.symm.trans h₂)),
      Finset.sum_congr rfl (fun s hs ↦ hfiber_eq s (hQ hs) s₀ hs₀_mem),
      Finset.sum_const, smul_eq_mul]
  let F_E := Finset.univ.filter fun f : Fin m → Pixel N ↦ Finset.univ.image f ∈ P_k.filter (· ∈ E)
  have hFE_card : F_E.card = (P_k.filter fun s ↦ s ∈ E).card * C := hbi _ (Finset.filter_subset _ _)
  have hprob_eq : μ_prob.real {ω | (Finset.univ.image (fun i ↦ Λ i ω)).card = k ∧
      Finset.univ.image (fun i ↦ Λ i ω) ∈ E} =
      (F_E.card : ℝ) / (Fintype.card (Fin m → Pixel N) : ℝ) := by
    have hpre : {ω : Ω | (Finset.univ.image (fun i ↦ Λ i ω)).card = k ∧
        Finset.univ.image (fun i ↦ Λ i ω) ∈ E} = Y ⁻¹' (F_E : Set (Fin m → Pixel N)) := by
      ext ω; simp [F_E, P_k, Y]
    rw [hpre, hY_unif.measureReal_preimage_finset F_E]
  have hPk_pos : (0 : ℝ) < (P_k.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s₀, hs₀_mem⟩)
  have hC_div : (C : ℝ) / (Fintype.card (Fin m → Pixel N) : ℝ) ≤ (P_k.card : ℝ)⁻¹ := by
    have hnat : P_k.card * C ≤ Fintype.card (Fin m → Pixel N) := by
      rw [← hbi P_k Subset.rfl, ← Finset.card_univ]; exact Finset.card_le_univ _
    rcases Nat.eq_zero_or_pos (Fintype.card (Fin m → Pixel N)) with h0 | hcard_pos
    · have hC0 : C = 0 := (mul_eq_zero.mp (by omega : P_k.card * C = 0)).resolve_left
        (fun h ↦ hPk_pos.ne' (by exact_mod_cast h))
      simp [hC0, h0]
    · rw [div_le_iff₀ (Nat.cast_pos.mpr hcard_pos), inv_mul_eq_div, le_div_iff₀ hPk_pos, mul_comm]
      exact_mod_cast hnat
  rw [hprob_eq, hFE_card, Nat.cast_mul, mul_div_assoc, uniformOn_finset_real_apply, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hC_div (Nat.cast_nonneg _)

private lemma uniformOn_powersetCard_distinctOp_le {N K n N_p k : ℕ}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 2 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p)
    (hr_pos : 0 < totalRank r_k) (hk1 : 1 ≤ k) (hkN : k ≤ N ^ 2)
    {c_s : ℝ} (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2) (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2)
    (hk_lb : (224 : ℝ) * (8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) * (totalRank r_k : ℝ) *
      Real.log (K * n ^ 2 + K * N_p : ℝ) ≤ (k : ℝ)) :
    (uniformOn ((Finset.univ : Finset (Pixel N)).powersetCard k : Set (Finset (Pixel N)))).real
        {s : Finset (Pixel N) | ∃ H : LiftedMatrix K n N_p,
          (1 / 2 : ℝ) * frobNorm H < frobNorm (tangentProj S
            (((N : ℝ) ^ 2 / (k : ℝ)) • (∑ ω ∈ s, singleSampleOpB φ ω (tangentProj S H)) -
              projB φ (tangentProj S H)))} ≤
      (K * n ^ 2 + K * N_p : ℝ) ^ (-12 : ℤ) := by
  classical
  have : NeZero N := ⟨by omega⟩; have _ : Nonempty (Pixel N) := ⟨(0, 0)⟩
  have _ : Nonempty (LiftedIdx K n N_p) :=
    ⟨((⟨0, hK⟩, (⟨0, hn⟩, ⟨0, hn⟩)), (⟨0, hK⟩, ⟨0, hNp⟩))⟩
  set u : ℝ := (8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) * (totalRank r_k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  obtain ⟨hu8, hX_sum0, hX_symm0, hX_norm0, hX_var0⟩ := centeredSampleOpMat_bounds φ S hA
    (by omega) hK hn hNp hr_pos hcs_pos hcs_le hcs_n hcs_Np hk_pos
  let e : Pixel N ≃ Fin (N ^ 2) := (Fintype.equivFin (Pixel N)).trans (finCongr (card_pixel N))
  let X : Fin (N ^ 2) → Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ :=
    fun a ↦ centeredSampleOpMat φ S (k : ℝ) (e.symm a)
  let E_pix : Set (Finset (Pixel N)) := {s | ∃ H : LiftedMatrix K n N_p, (1 / 2 : ℝ) * frobNorm H <
    frobNorm (tangentProj S (((N : ℝ) ^ 2 / (k : ℝ)) •
      (∑ ω ∈ s, singleSampleOpB φ ω (tangentProj S H)) - projB φ (tangentProj S H)))}
  let E_norm : Set (Finset (Pixel N)) := {s | s.card = k ∧
    (1 / 2 : ℝ) ≤ ‖∑ ω ∈ s, centeredSampleOpMat φ S (k : ℝ) ω‖}
  let E_fin : Set (Finset (Fin (N ^ 2))) := {t | (1 / 2 : ℝ) ≤ ‖∑ a ∈ t, X a‖}
  let P_pix := (Finset.univ : Finset (Pixel N)).powersetCard k
  let P_fin := (Finset.univ : Finset (Fin (N ^ 2))).powersetCard k
  have hP_eval : (uniformOn (P_pix : Set (Finset (Pixel N)))).real E_pix ≤
      (uniformOn (P_pix : Set (Finset (Pixel N)))).real E_norm := by
    rw [uniformOn_finset_real_apply P_pix E_pix, uniformOn_finset_real_apply P_pix E_norm]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun s hs ↦ ?_))
      (Nat.cast_nonneg _)
    rw [Finset.mem_filter] at hs ⊢
    have hs_card : s.card = k := Finset.mem_powersetCard_univ.mp hs.1
    refine ⟨hs.1, hs_card, ?_⟩
    simpa only [hs_card, id_eq] using opNorm_ge_of_exists_frobNorm_gt φ S (by omega) s (by omega) id
      (by have h2 := hs.2; rw [hs_card]; exact h2)
  have hP_fin_eq : (uniformOn (P_pix : Set (Finset (Pixel N)))).real E_norm =
      (uniformOn (P_fin : Set (Finset (Fin (N ^ 2))))).real E_fin := by
    rw [uniformOn_finset_real_apply P_pix E_norm, uniformOn_finset_real_apply P_fin E_fin]
    have hsum_eq (s : Finset (Pixel N)) :
        ∑ a ∈ s.image e, X a = ∑ ω ∈ s, centeredSampleOpMat φ S (k : ℝ) ω := by
      rw [Finset.sum_image (fun _ _ _ _ hab ↦ e.injective hab)]
      exact Finset.sum_congr rfl fun ω _ ↦ by simp [X]
    have hcard_P : P_pix.card = P_fin.card := by
      simp [P_pix, P_fin, Finset.card_powersetCard, sq]
    have hcard_filt : (P_pix.filter fun s ↦ s ∈ E_norm).card =
        (P_fin.filter fun t ↦ t ∈ E_fin).card := by
      refine Finset.card_bij (fun s _ ↦ s.image e) (fun s hs ↦ ?_)
        (fun _ _ _ _ heq ↦ Finset.image_injective e.injective heq) (fun t ht ↦ ?_)
      · rw [Finset.mem_filter, Finset.mem_powersetCard_univ] at hs ⊢
        refine ⟨by rw [Finset.card_image_of_injective _ e.injective, hs.1], ?_⟩
        change (1 / 2 : ℝ) ≤ ‖∑ a ∈ s.image e, X a‖; rw [hsum_eq s]; exact hs.2.2
      · rw [Finset.mem_filter, Finset.mem_powersetCard_univ] at ht
        have himg : (t.image e.symm).image e = t := by ext a; simp [Finset.mem_image]
        have hcard : (t.image e.symm).card = k := by
          rw [Finset.card_image_of_injective _ e.symm.injective, ht.1]
        refine ⟨t.image e.symm, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard_univ.mpr hcard,
          hcard, ?_⟩, himg⟩
        rw [← hsum_eq, himg]; exact ht.2
    rw [hcard_P, hcard_filt]
  have hX_sum : ∑ a : Fin (N ^ 2), X a = 0 := by
    rw [e.symm.sum_comp (centeredSampleOpMat φ S (k : ℝ))]; exact hX_sum0
  have hV_le : ((k : ℝ) / (N ^ 2 : ℕ)) • ∑ a : Fin (N ^ 2), (X a) ^ 2 ≤
      (u / (k : ℝ)) • (1 : Matrix (LiftedIdx K n N_p) (LiftedIdx K n N_p) ℝ) := by
    rw [e.symm.sum_comp (fun ω ↦ centeredSampleOpMat φ S (k : ℝ) ω ^ 2), Nat.cast_pow]
    exact hX_var0
  let μ_fin : Measure (Finset (Fin (N ^ 2))) := uniformOn (P_fin : Set (Finset (Fin (N ^ 2))))
  have hbern := Matrix.matrix_bernstein_powersetCard_norm hkN
    (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw (id : Finset (Fin (N ^ 2)) → Finset (Fin (N ^ 2))) μ_fin μ_fin)
    (by positivity : 0 ≤ u / (k : ℝ)) X (fun a ↦ hX_symm0 (e.symm a)) hX_sum
    (fun a ↦ hX_norm0 (e.symm a)) hV_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hk_lb' : ((4 * (12 + 2 : ℕ) : ℝ) / (1 / 2 : ℝ) ^ 2) * u *
      Real.log (K * n ^ 2 + K * N_p : ℝ) ≤ (k : ℝ) := by
    norm_num; simpa only [u, mul_assoc] using hk_lb
  exact hP_eval.trans (hP_fin_eq.trans_le (hbern.trans (exp_tail_of_bernstein_bound hA hN
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (by linarith) hk_pos hk_lb')))

/-- Combined distinct-support operator concentration bound: under sample complexity
`m ≥ 448 μ r log(N_1 + N_2)` and `m ≤ N^2`, with probability at least
`1 - exp (-m / 32) - (N_1 + N_2)^{-10}` both `m ≤ 2 m'` and the `1/2`-RIP bound for
`(N^2 / m') P_T B'_Λ P_T` hold. -/
theorem probReal_distinctSampleOpB_tangentProj_ge_le {N K n N_p m : ℕ}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 2 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p) (hm1 : 1 ≤ m) (hm2 : m ≤ N ^ 2)
    {c_s : ℝ} (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2) (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2)
    (hm_lb : (448 : ℝ) * (8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) * (totalRank r_k : ℝ) *
      Real.log (K * n ^ 2 + K * N_p : ℝ) ≤ (m : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω} {Λ : Fin m → Ω → Pixel N}
    (hΛ_ind : iIndepFun Λ μ_prob) (hΛ_unif : ∀ i : Fin m, IsUniformFintype (Λ i) μ_prob) :
    μ_prob.real {ω | ¬ (m ≤ 2 * (Finset.univ.image (fun i ↦ Λ i ω)).card ∧
      ∀ H : LiftedMatrix K n N_p,
        |frobInner H (tangentProj S
          (((N : ℝ) ^ 2 / ((Finset.univ.image (fun i ↦ Λ i ω)).card : ℝ)) •
            distinctSampleOpB φ (fun i ↦ Λ i ω) (tangentProj S H) -
            projB φ (tangentProj S H)))| ≤
          (1 / 2) * frobNorm H ^ 2)} ≤
      Real.exp (-(m : ℝ) / 32) + (K * n ^ 2 + K * N_p : ℝ) ^ (-10 : ℤ) := by
  classical
  have _ : Nonempty (Pixel N) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have _ : IsProbabilityMeasure μ_prob := (hΛ_unif ⟨0, by omega⟩).isProbabilityMeasure
  have hB_pos : (0 : ℝ) < (K * n ^ 2 + K * N_p : ℝ) := by positivity
  let Bad : Set Ω := {ω | ¬ (m ≤ 2 * (Finset.univ.image (fun i ↦ Λ i ω)).card ∧
    ∀ H : LiftedMatrix K n N_p, |frobInner H (tangentProj S (((N : ℝ) ^ 2 /
      ((Finset.univ.image (fun i ↦ Λ i ω)).card : ℝ)) • distinctSampleOpB φ (fun i ↦ Λ i ω)
      (tangentProj S H) - projB φ (tangentProj S H)))| ≤ (1 / 2) * frobNorm H ^ 2)}
  change μ_prob.real Bad ≤ _
  let BadCard : Set Ω := {ω | 2 * (Finset.univ.image (fun i ↦ Λ i ω)).card < m}
  rcases Nat.eq_zero_or_pos (totalRank r_k) with hr0 | hr_pos
  · have hsub : Bad ⊆ BadCard := fun ω hω ↦ by
      simp only [Bad, BadCard, Set.mem_ofPred_eq, not_and] at hω ⊢
      by_contra hge; push Not at hge
      exact absurd (fun H ↦ by
        rw [tangentProj_eq_zero_of_totalRank_zero S hr0, frobInner_zero_right, abs_zero]
        exact mul_nonneg (by norm_num) (sq_nonneg _)) (hω hge)
    exact (measureReal_mono hsub).trans ((probReal_card_image_lt_half_le (by omega) hm1 hm2
      hΛ_ind hΛ_unif).trans (le_add_of_nonneg_right (zpow_nonneg hB_pos.le _)))
  · let BadOp : ℕ → Set Ω := fun k ↦
      {ω | (Finset.univ.image (fun i ↦ Λ i ω)).card = k ∧ ∃ H : LiftedMatrix K n N_p,
        (1 / 2 : ℝ) * frobNorm H < frobNorm (tangentProj S (((N : ℝ) ^ 2 / (k : ℝ)) •
          (∑ x ∈ Finset.univ.image (fun i ↦ Λ i ω), singleSampleOpB φ x (tangentProj S H)) -
          projB φ (tangentProj S H)))}
    let I_k : Finset ℕ := Finset.Icc ((m + 1) / 2) m
    have hsub : Bad ⊆ BadCard ∪ ⋃ k ∈ I_k, BadOp k := fun ω hω ↦ by
      simp only [Bad, Set.mem_ofPred_eq, not_and, not_forall, not_le] at hω
      by_cases hlt : 2 * (Finset.univ.image (fun i ↦ Λ i ω)).card < m
      · exact Or.inl hlt
      · push Not at hlt; right; obtain ⟨H, hH⟩ := hω hlt
        set k := (Finset.univ.image (fun i ↦ Λ i ω)).card
        have hk_mem : k ∈ I_k :=
          Finset.mem_Icc.mpr ⟨by omega, (Finset.card_image_le).trans (by simp)⟩
        refine Set.mem_iUnion₂.mpr ⟨k, hk_mem, rfl, H, ?_⟩; rw [distinctSampleOpB_def] at hH
        have habs := abs_frobInner_le H (tangentProj S (((N : ℝ) ^ 2 / (k : ℝ)) •
          (∑ x ∈ Finset.univ.image (fun i ↦ Λ i ω), singleSampleOpB φ x (tangentProj S H)) -
          projB φ (tangentProj S H)))
        exact lt_of_mul_lt_mul_left (lt_of_eq_of_lt (show
          frobNorm H * ((1 / 2 : ℝ) * frobNorm H) = (1 / 2) * frobNorm H ^ 2 by ring)
          (hH.trans_le habs)) (frobNorm_nonneg H)
    have hterm_le (k : ℕ) (hk : k ∈ I_k) :
        μ_prob.real (BadOp k) ≤ (K * n ^ 2 + K * N_p : ℝ) ^ (-12 : ℤ) := by
      rw [Finset.mem_Icc] at hk
      have hk_half : (m : ℝ) / 2 ≤ (k : ℝ) := by
        have : (m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * k)
        linarith
      exact (probReal_card_image_eq_and_mem_le (hk.2.trans hm2) hΛ_ind hΛ_unif _).trans
        (uniformOn_powersetCard_distinctOp_le hA hN hK hn hNp hr_pos (by omega) (hk.2.trans hm2)
          hcs_pos hcs_le hcs_n hcs_Np (by linarith))
    have hI_card : (I_k.card : ℝ) ≤ (K * n ^ 2 + K * N_p : ℝ) ^ 2 := by
      have h1 : I_k.card ≤ m := by dsimp only [I_k]; rw [Nat.card_Icc]; omega
      exact_mod_cast h1.trans (hm2.trans ((Nat.pow_le_pow_left (by omega) 2).trans
        (Nat.pow_le_pow_left (two_mul_N_le_lifted_dim hA (by omega)) 2)))
    have hsum_tail : ∑ k ∈ I_k, μ_prob.real (BadOp k) ≤ (K * n ^ 2 + K * N_p : ℝ) ^ (-10 : ℤ) :=
      calc ∑ k ∈ I_k, μ_prob.real (BadOp k)
          ≤ ∑ _k ∈ I_k, (K * n ^ 2 + K * N_p : ℝ) ^ (-12 : ℤ) := Finset.sum_le_sum hterm_le
        _ = (I_k.card : ℝ) * (K * n ^ 2 + K * N_p : ℝ) ^ (-12 : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K * n ^ 2 + K * N_p : ℝ) ^ 2 * (K * n ^ 2 + K * N_p : ℝ) ^ (-12 : ℤ) :=
            mul_le_mul_of_nonneg_right hI_card (zpow_nonneg hB_pos.le _)
        _ = (K * n ^ 2 + K * N_p : ℝ) ^ (-10 : ℤ) := by
            rw [← zpow_natCast _ 2, ← zpow_add₀ hB_pos.ne']; norm_num
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add (probReal_card_image_lt_half_le (by omega) hm1 hm2 hΛ_ind hΛ_unif)
        ((measureReal_biUnion_finset_le I_k BadOp).trans hsum_tail)))

end

end

end Papers.arxiv_2309_01328
