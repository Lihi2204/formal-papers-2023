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

public import Papers.arxiv_2309_01328.NoisyStability
public import Papers.arxiv_2309_01328.GolfingScheme

/-!
# Main Restoration Guarantee (Theorem 2.3)

Formalization of Theorem 2.3 (`\label{Theorem1}`, `template.tex`,
lines `382-395`) for noise-free uniqueness (2.8) and noisy stability (2.9) of patch-based low-rank
matrix completion (`arXiv:2309.01328v1`).

As documented in `README.md#formalization-notes` and demonstrated by
`golfing_residual_bound_counterexample`, the
literal `(log N)^2` sample complexity stated in `template.tex:389` omits the hypotheses `r ≤ N^2`
(`template.tex:862`) or `K = O(1)` (`template.tex:401,487`) implicitly used in the proof. We
formalize three complementary forms:

- `theorem_2_3_general_explicit` & `theorem_2_3_general`: unconditional on `totalRank r_k` and
  the number of groups `K`, replacing `(log N)^2` with `(log (K * n^2 + K * N_p))^2` with a
  constant `C > 0` depending only on `c_s`.
- `theorem_2_3_of_totalRank_le_sq`: restores the literal `(log N)^2` sample complexity with a
  constant `C > 0` depending only on `c_s` under the proof's regime `totalRank r_k ≤ N^2`
  (`template.tex:862`).
- `theorem_2_3_of_groups_le`: restores the literal `(log N)^2` sample complexity with a constant
  `C > 0` depending only on `(c_s, K₀)` under `K ≤ K₀` (`template.tex:401,487`).

The upper-ratio bound `n^2 / N^2, N_p / N^2 ≤ C_s` from `template.tex:385` is automatic with
`C_s = 4` from `PatchInpaintingAssumptions` via `patch_dims_le_four_mul_sq`.
-/

namespace Papers.arxiv_2309_01328

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

public section

noncomputable section

private lemma one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp1 : Real.exp 1 < 3 := by
    have hneg : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
    have hpos : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
      rw [show (1 / 6 : ℝ) = -(-(1 / 6 : ℝ)) by ring, Real.exp_neg]
      exact (inv_anti₀ (by norm_num) hneg).trans_eq (by norm_num)
    calc Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le hpos 6
      _ < 3 := by norm_num
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_half

private lemma probReal_inter_ge_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    [IsProbabilityMeasure μ_prob] {A B : Set Ω} {p₁ p₂ : ℝ}
    (hA : 1 - p₁ ≤ μ_prob.real A) (hB : 1 - p₂ ≤ μ_prob.real B)
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) :
    1 - (p₁ + p₂) ≤ μ_prob.real (A ∩ B) := by
  have hAc : μ_prob.real Aᶜ ≤ p₁ := by rw [measureReal_compl hAm, probReal_univ]; linarith
  have hBc : μ_prob.real Bᶜ ≤ p₂ := by rw [measureReal_compl hBm, probReal_univ]; linarith
  have hU : μ_prob.real (A ∩ B)ᶜ ≤ p₁ + p₂ := by
    rw [Set.compl_inter]
    exact (measureReal_union_le _ _).trans (add_le_add hAc hBc)
  rw [measureReal_compl (hAm.inter hBm), probReal_univ] at hU
  linarith

private lemma measurableSet_of_pixel_seq {N m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} {Λ : Fin m → Ω → Pixel N}
    (hΛ_unif : ∀ i : Fin m, IsUniformFintype (Λ i) μ_prob)
    (P : (Fin m → Pixel N) → Prop) :
    MeasurableSet {ω | P (fun i ↦ Λ i ω)} := by
  have hmeas_vec : Measurable (fun ω (i : Fin m) ↦ Λ i ω) :=
    Measurable.of_eval fun i ↦ (hΛ_unif i).measurable_of_discrete
  exact measurableSet_preimage hmeas_vec (Set.Finite.measurableSet (Set.toFinite _))

private lemma theorem_2_3_of_totalRank_zero {N K n N_p m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ} {Λ : Fin m → Ω → Pixel N}
    (hA : PatchInpaintingAssumptions φ z_star S M ν) (hN : 1 ≤ N) (hm1 : 1 ≤ m)
    (hr0 : totalRank r_k = 0) (hΛ_unif : ∀ i : Fin m, IsUniformFintype (Λ i) μ_prob) :
    1 - 4 * ((N : ℝ) ^ 2) ^ (-4 : ℤ) ≤
      μ_prob.real {ω |
        IsUniqueNoisefreeSolution φ (fun i ↦ Λ i ω) z_star ∧
        ∀ (y : Fin m → ℝ) (δ : ℝ) (z : Image N),
          vecL2Norm (fun i ↦ obsVec (fun i ↦ Λ i ω) z_star i - y i) ≤ Real.sqrt (m : ℝ) * δ →
          IsNoisySolution φ (fun i ↦ Λ i ω) y δ z →
          vecL2Norm (fun p ↦ z p - z_star p) ≤
            26 * Real.sqrt (M * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) * δ} := by
  have _ : NeZero N := ⟨by omega⟩
  have _ : IsProbabilityMeasure μ_prob := (hΛ_unif ⟨0, hm1⟩).isProbabilityMeasure
  have hrk0 : ∀ k : Fin K, r_k k = 0 := fun k ↦ by
    rw [totalRank_def] at hr0
    exact Finset.sum_eq_zero_iff.mp hr0 k (Finset.mem_univ k)
  have hpgm0 : ∀ k : Fin K, patchGroupMatrix φ z_star k = 0 := fun k ↦ by
    have : IsEmpty (Fin (r_k k)) := ⟨fun s ↦ by have := s.isLt; simp [hrk0 k] at this⟩
    ext i j
    rw [S.svd_eq k]
    simp [Matrix.mul_apply]
  have hlift0 : liftBlockDiag φ z_star = 0 := by
    ext ⟨k₁, i⟩ ⟨k₂, j⟩
    rw [liftBlockDiag_apply, Matrix.zero_apply]
    split_ifs with hk
    · subst hk
      simpa [patchGroupMatrix_apply] using congrFun (congrFun (hpgm0 k₁) i) j
    · rfl
  have hz_star0 : z_star = 0 := by
    refine liftBlockDiag_injective hA.occurrence_pos ?_
    rw [hlift0]
    ext ⟨k₁, i⟩ ⟨k₂, j⟩
    simp [liftBlockDiag_apply]
  have hsum0 : patchNuclearNormSum φ z_star = 0 := by
    rw [patchNuclearNormSum_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [S.svd_eq k, Matrix.nuclearNorm_of_svd (S.U_orthonormal k) (S.V_orthonormal k)
      (fun s ↦ (S.σ_pos k s).le)]
    have : IsEmpty (Fin (r_k k)) := ⟨fun s ↦ by have := s.isLt; simp [hrk0 k] at this⟩
    simp
  have huniv : {ω : Ω |
      IsUniqueNoisefreeSolution φ (fun i ↦ Λ i ω) z_star ∧
      ∀ (y : Fin m → ℝ) (δ : ℝ) (z : Image N),
        vecL2Norm (fun i ↦ obsVec (fun i ↦ Λ i ω) z_star i - y i) ≤ Real.sqrt (m : ℝ) * δ →
        IsNoisySolution φ (fun i ↦ Λ i ω) y δ z →
        vecL2Norm (fun p ↦ z p - z_star p) ≤
          26 * Real.sqrt (M * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) * δ} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨?_, ?_⟩
    · rw [isUniqueNoisefreeSolution_iff]
      intro z _ hne
      have hne0 : liftBlockDiag φ z ≠ 0 := by
        intro heq
        apply hne
        rw [hz_star0]
        refine liftBlockDiag_injective hA.occurrence_pos ?_
        rw [heq]
        ext ⟨k₁, i⟩ ⟨k₂, j⟩
        simp [liftBlockDiag_apply]
      have hfrob_pos : 0 < frobNorm (liftBlockDiag φ z) :=
        lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm ((frobNorm_eq_zero_iff _).not.mpr hne0))
      rw [hsum0, ← nuclearNorm_liftBlockDiag_eq_patchNuclearNormSum]
      exact hfrob_pos.trans_le (frobNorm_le_nuclearNorm _)
    · intro y δ z hobs hz
      have hδ_nn : 0 ≤ δ := by
        have hm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm1)
        exact nonneg_of_mul_nonneg_right ((vecL2Norm_nonneg _).trans hobs) hm_pos
      have hsum_le : patchNuclearNormSum φ z ≤ 0 := by
        have := ((isNoisySolution_iff φ (fun i ↦ Λ i ω) y δ z).mp hz).2 z_star hobs
        linarith only [this, hsum0]
      have hfrob0 : frobNorm (liftBlockDiag φ z) = 0 := by
        have h1 := frobNorm_le_nuclearNorm (liftBlockDiag φ z)
        rw [nuclearNorm_liftBlockDiag_eq_patchNuclearNormSum] at h1
        linarith only [h1, hsum_le, frobNorm_nonneg (liftBlockDiag φ z)]
      have hliftz0 : liftBlockDiag φ z = liftBlockDiag φ z_star := by
        rw [(frobNorm_eq_zero_iff _).mp hfrob0, hlift0]
      have hzz : z = z_star := liftBlockDiag_injective hA.occurrence_pos hliftz0
      have hv0 : vecL2Norm (fun p ↦ z p - z_star p) = 0 := by
        rw [hzz, show (fun p : Pixel N ↦ z_star p - z_star p) = 0 from by ext p; simp,
          vecL2Norm_def]
        simp [Finset.sum_const_zero]
      rw [hv0]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hδ_nn
  rw [huniv, probReal_univ]
  have hN2_pos : (0 : ℝ) ≤ ((N : ℝ) ^ 2) ^ (-4 : ℤ) :=
    zpow_nonneg (sq_nonneg _) _
  linarith only [hN2_pos]

/-- Explicit unconditional restoration guarantee (Theorem 2.3 without hidden `r ≤ N^2` or
`K = O(1)` hypotheses, replacing `log^2 N` with `log^2 (K n^2 + K N_p)`): for any `c_s > 0`,
taking `C = 10^9 * (min c_s 1)^{-2}`, whenever `m ≥ C M K^{-1} ν r log^2 (K n^2 + K N_p)` and
`1 ≤ m ≤ N^2`, both exact noisefree recovery and noisy stability hold simultaneously with
probability at least `1 - 4 |Ω|^{-4}`. -/
theorem theorem_2_3_general_explicit {N K n N_p m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν c_s : ℝ} {Λ : Fin m → Ω → Pixel N}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hm2 : m ≤ N ^ 2)
    (hcs_pos : 0 < c_s) (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2)
    (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2)
    (hΛ_ind : iIndepFun Λ μ_prob) (hΛ_unif : ∀ i : Fin m, IsUniformFintype (Λ i) μ_prob)
    (hm_lb : (10 ^ 9 : ℝ) * (min c_s 1) ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν *
      (totalRank r_k : ℝ) * (Real.log (K * n ^ 2 + K * N_p : ℝ)) ^ 2 ≤ (m : ℝ)) :
    1 - 4 * ((N : ℝ) ^ 2) ^ (-4 : ℤ) ≤
      μ_prob.real {ω |
        IsUniqueNoisefreeSolution φ (fun i ↦ Λ i ω) z_star ∧
        ∀ (y : Fin m → ℝ) (δ : ℝ) (z : Image N),
          vecL2Norm (fun i ↦ obsVec (fun i ↦ Λ i ω) z_star i - y i) ≤ Real.sqrt (m : ℝ) * δ →
          IsNoisySolution φ (fun i ↦ Λ i ω) y δ z →
          vecL2Norm (fun p ↦ z p - z_star p) ≤
            26 * Real.sqrt (M * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) * δ} := by
  by_cases hN1 : N < 2
  · have hN_eq : N = 1 := by omega
    subst hN_eq
    exact (by norm_num : 1 - 4 * (((1 : ℕ) : ℝ) ^ 2) ^ (-4 : ℤ) ≤ 0).trans measureReal_nonneg
  have hN2 : 2 ≤ N := by omega
  rcases Nat.eq_zero_or_pos (totalRank r_k) with hr0 | hr_pos
  · exact theorem_2_3_of_totalRank_zero hA hN hm1 hr0 hΛ_unif
  have _ : NeZero N := ⟨by omega⟩
  have _ : IsProbabilityMeasure μ_prob := (hΛ_unif ⟨0, hm1⟩).isProbabilityMeasure
  obtain ⟨hK, hn, hNp⟩ := one_le_K_n_Np_of_assumptions hA hN
  have hM_ge1 : 1 ≤ M := one_le_M_of_assumptions hA
  have ⟨hKvr_ge1, _⟩ := one_le_K_inv_mul_nu_mul_totalRank hA hK hn hr_pos
  set c_s' : ℝ := min c_s 1
  have hcs'_pos : 0 < c_s' := lt_min hcs_pos zero_lt_one
  have hcs'_le : c_s' ≤ 1 := min_le_right _ _
  have hcs'_n : c_s' ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2 := (min_le_left _ _).trans hcs_n
  have hcs'_Np : c_s' ≤ (N_p : ℝ) / (N : ℝ) ^ 2 := (min_le_left _ _).trans hcs_Np
  have hcs'_inv_ge1 : 1 ≤ c_s' ^ (-2 : ℤ) := by
    rw [_root_.zpow_neg, zpow_two, one_le_inv₀ (mul_pos hcs'_pos hcs'_pos)]
    nlinarith only [hcs'_pos, hcs'_le]
  set μ : ℝ := 8 * c_s' ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν
  set r : ℝ := (totalRank r_k : ℝ)
  set D : ℝ := (K * n ^ 2 + K * N_p : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ge1 : 1 ≤ r := Nat.one_le_cast.mpr hr_pos
  have hdim := two_mul_N_le_lifted_dim hA hN
  have hD_ge4 : (4 : ℝ) ≤ D := by
    dsimp only [D]; exact_mod_cast (by omega : 4 ≤ K * n ^ 2 + K * N_p)
  have hD_pos : 0 < D := by linarith only [hD_ge4]
  have hN_le_D : (N : ℝ) ≤ D := by
    dsimp only [D]; exact_mod_cast (by omega : N ≤ K * n ^ 2 + K * N_p)
  have hr_le_D : r ≤ D := by
    have hnat : totalRank r_k ≤ K * n ^ 2 + K * N_p := by
      have h1 : totalRank r_k ≤ ∑ _k : Fin K, n ^ 2 := by
        rw [totalRank_def]
        exact Finset.sum_le_sum fun k _ ↦
          Nat.le_of_lt ((hA.rank_lt k).trans_le (min_le_left _ _))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
      omega
    dsimp only [r, D]
    exact_mod_cast hnat
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := one_half_lt_log_two
  have hlogN_ge : (1 / 2 : ℝ) < Real.log (N : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hN2))
  have hlogD_gt1 : 1 < Real.log D := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hD_ge4
    linarith only [hlog2, h4, hle]
  have hlogN_le_D : Real.log (N : ℝ) ≤ Real.log D := Real.log_le_log hN_pos hN_le_D
  have hlogr_le_D : Real.log r ≤ Real.log D :=
    Real.log_le_log (by linarith only [hr_ge1]) hr_le_D
  have hμr_ge8 : 8 ≤ μ * r := by
    have h1 : 1 ≤ M * ((K : ℝ)⁻¹ * ν * r) :=
      one_le_mul_of_one_le_of_one_le hM_ge1 hKvr_ge1
    calc (8 : ℝ) = 8 * 1 * 1 := by ring
      _ ≤ 8 * c_s' ^ (-2 : ℤ) * (M * ((K : ℝ)⁻¹ * ν * r)) := by
          gcongr
      _ = μ * r := by dsimp only [μ]; ring
  have hμr_nn : 0 ≤ μ * r := by linarith only [hμr_ge8]
  have hm_big : 125000000 * μ * r * Real.log D ^ 2 ≤ (m : ℝ) := by
    calc 125000000 * μ * r * Real.log D ^ 2
        = (10 ^ 9 : ℝ) * c_s' ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν * r * Real.log D ^ 2 := by
            dsimp only [μ]; ring
      _ ≤ (m : ℝ) := hm_lb
  set L : ℕ := Nat.ceil (4 * Real.log (N : ℝ) + (1 / 2 : ℝ) * Real.log r)
  have hlogr_nn : 0 ≤ Real.log r := Real.log_nonneg hr_ge1
  have hL_ge3 : 3 ≤ L := by
    have hgt : (2 : ℝ) < 4 * Real.log (N : ℝ) + (1 / 2 : ℝ) * Real.log r := by
      linarith only [hlogN_ge, hlogr_nn]
    exact Nat.lt_of_lt_of_le (by exact_mod_cast (hgt.trans_le (Nat.le_ceil _))) le_rfl
  have hL_le_D : (L : ℝ) ≤ 6 * Real.log D := by
    have hlt := Nat.ceil_lt_add_one (by linarith only [hlogN_ge, hlogr_nn] :
      0 ≤ 4 * Real.log (N : ℝ) + (1 / 2 : ℝ) * Real.log r)
    linarith only [hlt, hlogN_le_D, hlogr_le_D, hlogD_gt1]
  have hL_exp : (1 / (2 * Real.exp 1)) ^ L * Real.sqrt r < 1 / (2 * (N : ℝ) ^ 4) := by
    have h2_pow : (1 / 2 : ℝ) ^ L ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ L ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    have hsqrt_r_exp : Real.exp ((1 / 2 : ℝ) * Real.log r) = Real.sqrt r := by
      refine (pow_left_inj₀ (Real.exp_pos _).le (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)).mp ?_
      rw [← Real.exp_nat_mul,
        show (2 : ℕ) * ((1 / 2 : ℝ) * Real.log r) = Real.log r by norm_num; ring,
        Real.exp_log (by linarith only [hr_ge1]), Real.sq_sqrt (by linarith only [hr_ge1])]
    have he_pow : (1 / Real.exp 1) ^ L ≤ (N : ℝ) ^ (-4 : ℤ) * (Real.sqrt r)⁻¹ := by
      have hceil : 4 * Real.log (N : ℝ) + (1 / 2 : ℝ) * Real.log r ≤ (L : ℝ) := Nat.le_ceil _
      rw [one_div, inv_pow, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
      calc Real.exp (-(L : ℝ))
          ≤ Real.exp (-(4 * Real.log (N : ℝ) + (1 / 2 : ℝ) * Real.log r)) :=
            Real.exp_le_exp.mpr (by linarith only [hceil])
        _ = Real.exp (-(4 * Real.log (N : ℝ))) * Real.exp (-((1 / 2 : ℝ) * Real.log r)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = (N : ℝ) ^ (-4 : ℤ) * (Real.sqrt r)⁻¹ := by
            rw [Real.exp_neg, Real.exp_neg, show (4 : ℝ) * Real.log (N : ℝ) =
              ((4 : ℕ) : ℝ) * Real.log (N : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hN_pos,
              hsqrt_r_exp, _root_.zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]
    have h1 : (1 / (2 * Real.exp 1)) ^ L = (1 / 2 : ℝ) ^ L * (1 / Real.exp 1) ^ L := by
      rw [← mul_pow]; congr 1; ring
    have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by linarith only [hr_ge1])
    calc (1 / (2 * Real.exp 1)) ^ L * Real.sqrt r
        = (1 / 2 : ℝ) ^ L * ((1 / Real.exp 1) ^ L * Real.sqrt r) := by rw [h1, mul_assoc]
      _ ≤ (1 / 4 : ℝ) * (((N : ℝ) ^ (-4 : ℤ) * (Real.sqrt r)⁻¹) * Real.sqrt r) := by
          gcongr
      _ = (1 / 4 : ℝ) * (N : ℝ) ^ (-4 : ℤ) := by
          rw [mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', mul_one]
      _ < (1 / 2 : ℝ) * (N : ℝ) ^ (-4 : ℤ) := by
          have hpos : (0 : ℝ) < (N : ℝ) ^ (-4 : ℤ) := zpow_pos hN_pos _
          linarith only [hpos]
      _ = 1 / (2 * (N : ℝ) ^ 4) := by
          rw [_root_.zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]; ring
  set m₀ : ℕ := m / L
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm0_lb : 1000000 * μ * r * Real.log D ≤ (m₀ : ℝ) := by
    have hprod_le : (L : ℝ) * (1000000 * μ * r * Real.log D + 1) ≤ (m : ℝ) := by
      have h1 : 1 ≤ μ * r * Real.log D := by nlinarith only [hμr_ge8, hlogD_gt1]
      have hnn : 0 ≤ μ * r * Real.log D ^ 2 := mul_nonneg hμr_nn (sq_nonneg _)
      calc (L : ℝ) * (1000000 * μ * r * Real.log D + 1)
          ≤ (6 * Real.log D) * (1000001 * μ * r * Real.log D) := by
            gcongr; linarith only [h1]
        _ = 6000006 * μ * r * Real.log D ^ 2 := by ring
        _ ≤ 125000000 * μ * r * Real.log D ^ 2 := by linarith only [hnn]
        _ ≤ (m : ℝ) := hm_big
    have hdiv_le : 1000000 * μ * r * Real.log D + 1 ≤ (m : ℝ) / (L : ℝ) :=
      (le_div_iff₀ hL_pos).mpr (by linarith only [hprod_le])
    have hm_lt : (m : ℝ) < (L : ℝ) * ((m₀ : ℝ) + 1) := by
      have hnat : m < L * (m₀ + 1) := by
        have hdm := Nat.div_add_mod m L
        have hmod := Nat.mod_lt m (by omega : 0 < L)
        dsimp only [m₀]
        nlinarith only [hdm, hmod]
      exact_mod_cast hnat
    have hdiv_lt : (m : ℝ) / (L : ℝ) < (m₀ : ℝ) + 1 :=
      (div_lt_iff₀ hL_pos).mpr (by linarith only [hm_lt])
    linarith only [hdiv_le, hdiv_lt]
  have hm0 : 1 ≤ m₀ := by
    have hgt : (1 : ℝ) < (m₀ : ℝ) := by nlinarith only [hm0_lb, hμr_ge8, hlogD_gt1]
    exact_mod_cast hgt.le
  have hm_split : L * m₀ ≤ m := Nat.mul_div_le m L
  let split : Fin L × Fin m₀ → Fin m := fun p ↦
    ⟨p.1.1 * m₀ + p.2.1, by
      have h1 : p.1.1 * m₀ + p.2.1 < (p.1.1 + 1) * m₀ := by
        rw [Nat.add_one_mul]; omega
      exact h1.trans_le ((Nat.mul_le_mul_right m₀ p.1.isLt).trans hm_split)⟩
  have hsplit : Function.Injective split := by
    intro p₁ p₂ heq
    have hval : p₁.1.1 * m₀ + p₁.2.1 = p₂.1.1 * m₀ + p₂.2.1 := Fin.mk.inj heq
    have hfst : p₁.1 = p₂.1 := by
      ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : p₁.1.1 * m₀ + p₁.2.1 < (p₁.1.1 + 1) * m₀ := by
          rw [Nat.add_one_mul]; exact Nat.add_lt_add_left p₁.2.isLt _
        have h2 : (p₁.1.1 + 1) * m₀ ≤ p₂.1.1 * m₀ := Nat.mul_le_mul_right m₀ hlt
        omega
      · have h1 : p₂.1.1 * m₀ + p₂.2.1 < (p₂.1.1 + 1) * m₀ := by
          rw [Nat.add_one_mul]; exact Nat.add_lt_add_left p₂.2.isLt _
        have h2 : (p₂.1.1 + 1) * m₀ ≤ p₁.1.1 * m₀ := Nat.mul_le_mul_right m₀ hgt
        omega
    have hsnd : p₁.2 = p₂.2 := by
      ext
      rw [hfst] at hval
      omega
    exact Prod.ext hfst hsnd
  have hm_op : ((48 : ℝ) / (1 / 2 : ℝ) ^ 2) * (8 * c_s' ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) *
      (totalRank r_k : ℝ) * Real.log (K * n ^ 2 + K * N_p : ℝ) ≤ (m : ℝ) := by
    have hcoeff : (48 : ℝ) / (1 / 2 : ℝ) ^ 2 = 192 := by norm_num
    rw [hcoeff]
    have hlog_le : Real.log D ≤ Real.log D ^ 2 := le_self_pow₀ hlogD_gt1.le (by norm_num)
    have hnn : 0 ≤ μ * r * Real.log D ^ 2 := mul_nonneg hμr_nn (sq_nonneg _)
    calc 192 * μ * r * Real.log D
        = (192 * (μ * r)) * Real.log D := by ring
      _ ≤ (192 * (μ * r)) * Real.log D ^ 2 :=
          mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (by norm_num) hμr_nn)
      _ ≤ 125000000 * μ * r * Real.log D ^ 2 := by linarith only [hnn]
      _ ≤ (m : ℝ) := hm_big
  have hE1 := probReal_sampleOpB_tangentProj_norm_ge_le hA hN2 hK hn hNp hm1 hcs'_pos hcs'_le
    hcs'_n hcs'_Np (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hm_op hΛ_ind hΛ_unif
  have hm_dist : (448 : ℝ) * (8 * c_s' ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) *
      (totalRank r_k : ℝ) * Real.log (K * n ^ 2 + K * N_p : ℝ) ≤ (m : ℝ) := by
    have hlog_le : Real.log D ≤ Real.log D ^ 2 := le_self_pow₀ hlogD_gt1.le (by norm_num)
    have hnn : 0 ≤ μ * r * Real.log D ^ 2 := mul_nonneg hμr_nn (sq_nonneg _)
    calc 448 * μ * r * Real.log D
        = (448 * (μ * r)) * Real.log D := by ring
      _ ≤ (448 * (μ * r)) * Real.log D ^ 2 :=
          mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (by norm_num) hμr_nn)
      _ ≤ 125000000 * μ * r * Real.log D ^ 2 := by linarith only [hnn]
      _ ≤ (m : ℝ) := hm_big
  have hE2_compl := probReal_distinctSampleOpB_tangentProj_ge_le hA hN2 hK hn hNp hm1 hm2
    hcs'_pos hcs'_le hcs'_n hcs'_Np hm_dist hΛ_ind hΛ_unif
  set E1 : Set Ω := {ω | ∀ H : LiftedMatrix K n N_p,
    frobNorm (tangentProj S (((N : ℝ) ^ 2 / (m : ℝ)) •
      sampleOpB φ (fun i ↦ Λ i ω) (tangentProj S H) - projB φ (tangentProj S H))) ≤
      (1 / 2) * frobNorm H ∧
    |frobInner H (tangentProj S (((N : ℝ) ^ 2 / (m : ℝ)) •
      sampleOpB φ (fun i ↦ Λ i ω) (tangentProj S H) - projB φ (tangentProj S H)))| ≤
      (1 / 2) * frobNorm H ^ 2}
  set E2 : Set Ω := {ω | m ≤ 2 * (Finset.univ.image (fun i ↦ Λ i ω)).card ∧
    ∀ H : LiftedMatrix K n N_p,
      |frobInner H (tangentProj S
        (((N : ℝ) ^ 2 / ((Finset.univ.image (fun i ↦ Λ i ω)).card : ℝ)) •
          distinctSampleOpB φ (fun i ↦ Λ i ω) (tangentProj S H) -
          projB φ (tangentProj S H)))| ≤
        (1 / 2) * frobNorm H ^ 2}
  let q : ℝ := (m₀ : ℝ) / (N : ℝ) ^ 2
  let Y : Ω → LiftedMatrix K n N_p := fun ω ↦
    golfingCert φ S q (fun i j ↦ Λ (split (i, j)) ω)
  set E3 : Set Ω := {ω |
    projB φ (Y ω) - distinctSampleOpB φ (fun idx ↦ Λ idx ω) (Y ω) = 0 ∧
    specNorm (tangentProjCompl S (Y ω)) ≤ 1 / 2 ∧
    frobNorm (S.U * S.Vᵀ - tangentProj S (Y ω)) < 1 / (2 * (N : ℝ) ^ 4)}
  have hmE1 : MeasurableSet E1 := measurableSet_of_pixel_seq hΛ_unif fun x ↦
    ∀ H : LiftedMatrix K n N_p,
      frobNorm (tangentProj S (((N : ℝ) ^ 2 / (m : ℝ)) •
        sampleOpB φ x (tangentProj S H) - projB φ (tangentProj S H))) ≤
        (1 / 2) * frobNorm H ∧
      |frobInner H (tangentProj S (((N : ℝ) ^ 2 / (m : ℝ)) •
        sampleOpB φ x (tangentProj S H) - projB φ (tangentProj S H)))| ≤
        (1 / 2) * frobNorm H ^ 2
  have hmE2 : MeasurableSet E2 := measurableSet_of_pixel_seq hΛ_unif fun x ↦
    m ≤ 2 * (Finset.univ.image x).card ∧
    ∀ H : LiftedMatrix K n N_p,
      |frobInner H (tangentProj S
        (((N : ℝ) ^ 2 / ((Finset.univ.image x).card : ℝ)) •
          distinctSampleOpB φ x (tangentProj S H) - projB φ (tangentProj S H)))| ≤
        (1 / 2) * frobNorm H ^ 2
  have hmE3 : MeasurableSet E3 := measurableSet_of_pixel_seq hΛ_unif fun x ↦
    let Yx := golfingCert φ S q fun i j ↦ x (split (i, j))
    projB φ Yx - distinctSampleOpB φ x Yx = 0 ∧
    specNorm (tangentProjCompl S Yx) ≤ 1 / 2 ∧
    frobNorm (S.U * S.Vᵀ - tangentProj S Yx) < 1 / (2 * (N : ℝ) ^ 4)
  have hE1' : 1 - D ^ (-10 : ℤ) ≤ μ_prob.real E1 := by
    simpa only [D, E1, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hE1
  have hE2' : 1 - (Real.exp (-(m : ℝ) / 32) + D ^ (-10 : ℤ)) ≤ μ_prob.real E2 := by
    have hcomp : μ_prob.real E2ᶜ ≤ Real.exp (-(m : ℝ) / 32) + D ^ (-10 : ℤ) := by
      change μ_prob.real {ω | ¬ (m ≤ 2 * (Finset.univ.image (fun i ↦ Λ i ω)).card ∧
        ∀ H : LiftedMatrix K n N_p,
          |frobInner H (tangentProj S
            (((N : ℝ) ^ 2 / ((Finset.univ.image (fun i ↦ Λ i ω)).card : ℝ)) •
              distinctSampleOpB φ (fun i ↦ Λ i ω) (tangentProj S H) -
              projB φ (tangentProj S H)))| ≤
            (1 / 2) * frobNorm H ^ 2)} ≤ _
      simpa only [D, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hE2_compl
    rw [measureReal_compl hmE2, probReal_univ] at hcomp
    linarith only [hcomp]
  have hE3' : 1 - (L : ℝ) * (2 * (N : ℝ) ^ (-10 : ℤ) + 2 * D ^ (-10 : ℤ)) ≤ μ_prob.real E3 := by
    simpa only [q, Y, D, E3, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
      dual_certificate_probReal_ge hA hN2 hK hn hNp hm0 (by omega : 1 ≤ L) hr_pos
        hcs'_pos hcs'_le hcs'_n hcs'_Np le_rfl hm0_lb hL_exp split hsplit hΛ_ind hΛ_unif
  have h12 := probReal_inter_ge_of_compl_le hE1' hE2' hmE1 hmE2
  have h123 := probReal_inter_ge_of_compl_le h12 hE3' (hmE1.inter hmE2) hmE3
  have hm_sq_lb : (10 ^ 9 : ℝ) * Real.log D ^ 2 ≤ (m : ℝ) := by
    have hlogD_sq_nn : 0 ≤ Real.log D ^ 2 := sq_nonneg _
    calc (10 ^ 9 : ℝ) * Real.log D ^ 2 = 125000000 * 8 * Real.log D ^ 2 := by ring
      _ ≤ 125000000 * (μ * r) * Real.log D ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hμr_ge8 (by norm_num)) hlogD_sq_nn
      _ = 125000000 * μ * r * Real.log D ^ 2 := by ring
      _ ≤ (m : ℝ) := hm_big
  have hm_le_N2 : (m : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hm2
  have hexp_tail : Real.exp (-(m : ℝ) / 32) ≤ (N : ℝ) ^ (-8 : ℤ) := by
    have hm_log : 320 * Real.log (N : ℝ) ≤ (m : ℝ) := by
      have hsq_log : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (N : ℝ) ^ 2 := by
        nlinarith only [hlogN_ge]
      calc 320 * Real.log (N : ℝ) ≤ 10 ^ 9 * ((1 / 2 : ℝ) * Real.log (N : ℝ)) := by
            linarith only [hlogN_ge]
        _ ≤ 10 ^ 9 * Real.log (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_log (by norm_num)
        _ ≤ 10 ^ 9 * Real.log D ^ 2 := by gcongr
        _ ≤ (m : ℝ) := hm_sq_lb
    have hexp10 : Real.exp (-(m : ℝ) / 32) ≤ (N : ℝ) ^ (-10 : ℤ) := by
      calc Real.exp (-(m : ℝ) / 32)
          ≤ Real.exp (-((10 : ℕ) : ℝ) * Real.log (N : ℝ)) :=
            Real.exp_le_exp.mpr (by norm_num; linarith only [hm_log])
        _ = (N : ℝ) ^ (-10 : ℤ) := by
            rw [show -((10 : ℕ) : ℝ) * Real.log (N : ℝ) =
              -(((10 : ℕ) : ℝ) * Real.log (N : ℝ)) by ring, Real.exp_neg, Real.exp_nat_mul,
              Real.exp_log hN_pos, _root_.zpow_neg,
              show (10 : ℤ) = ((10 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact hexp10.trans (zpow_le_zpow_right₀ (by exact_mod_cast (by omega : 1 ≤ N)) (by omega))
  have hD_tail : D ^ (-10 : ℤ) ≤ (N : ℝ) ^ (-10 : ℤ) := by
    rw [_root_.zpow_neg, _root_.zpow_neg]
    exact inv_anti₀ (pow_pos hN_pos 10) (pow_le_pow_left₀ hN_pos.le hN_le_D 10)
  have hL_le_N : (L : ℝ) ≤ (N : ℝ) := by
    have hlogD_sq : Real.log D ^ 2 ≤ ((N : ℝ) / 10000) ^ 2 := by
      calc Real.log D ^ 2 ≤ (m : ℝ) / 10 ^ 9 :=
            (le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 9)).mpr (by linarith only [hm_sq_lb])
        _ ≤ (N : ℝ) ^ 2 / 10 ^ 9 := div_le_div_of_nonneg_right hm_le_N2 (by norm_num)
        _ ≤ ((N : ℝ) / 10000) ^ 2 := by nlinarith only [sq_nonneg (N : ℝ)]
    have hlogD_le : Real.log D ≤ (N : ℝ) / 10000 :=
      le_of_sq_le_sq hlogD_sq (div_nonneg hN_pos.le (by norm_num))
    linarith only [hL_le_D, hlogD_le, hN_pos]
  have hN_tail : (4 * (L : ℝ) + 2) * (N : ℝ) ^ (-10 : ℤ) ≤ 3 * (N : ℝ) ^ (-8 : ℤ) := by
    have h4L : 4 * (L : ℝ) + 2 ≤ 3 * (N : ℝ) ^ 2 := by
      have hN2_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      nlinarith only [hL_le_N, hN2_r]
    calc (4 * (L : ℝ) + 2) * (N : ℝ) ^ (-10 : ℤ)
        ≤ (3 * (N : ℝ) ^ 2) * (N : ℝ) ^ (-10 : ℤ) :=
          mul_le_mul_of_nonneg_right h4L (zpow_nonneg hN_pos.le _)
      _ = 3 * (N : ℝ) ^ (-8 : ℤ) := by
          rw [mul_assoc, ← zpow_natCast (N : ℝ) 2, ← zpow_add₀ hN_pos.ne']
          norm_num
  have hprob_total : 1 - 4 * ((N : ℝ) ^ 2) ^ (-4 : ℤ) ≤ μ_prob.real ((E1 ∩ E2) ∩ E3) := by
    have hpow8 : ((N : ℝ) ^ 2) ^ (-4 : ℤ) = (N : ℝ) ^ (-8 : ℤ) := by
      rw [← zpow_natCast (N : ℝ) 2, ← _root_.zpow_mul]; norm_num
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    have hbound_sum : D ^ (-10 : ℤ) + (Real.exp (-(m : ℝ) / 32) + D ^ (-10 : ℤ)) +
        (L : ℝ) * (2 * (N : ℝ) ^ (-10 : ℤ) + 2 * D ^ (-10 : ℤ)) ≤ 4 * (N : ℝ) ^ (-8 : ℤ) := by
      have h1 : (L : ℝ) * (2 * (N : ℝ) ^ (-10 : ℤ) + 2 * D ^ (-10 : ℤ)) ≤
          (L : ℝ) * (4 * (N : ℝ) ^ (-10 : ℤ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hD_tail]) hL_nn
      linarith only [h1, hD_tail, hexp_tail, hN_tail]
    rw [hpow8]
    linarith only [h123, hbound_sum]
  refine hprob_total.trans (measureReal_mono fun ω hω ↦ ?_)
  rcases hω with ⟨⟨hω1, hω2⟩, hω3⟩
  refine ⟨?_, ?_⟩
  · refine isUniqueNoisefreeSolution_of_isUniqueLiftedSolution hA ?_
    exact unique_lifted_solution_of_dual_certificate hA hN2 hm1 hm2
      (fun H ↦ (hω1 H).2) ⟨Y ω, hω3⟩
  · intro y δ z hobs hz
    exact noisy_recovery_deterministic hA hN2 hm1 hm2 hobs hz hω2.1 hω2.2 ⟨Y ω, hω3⟩

/-- Unconditional restoration guarantee (Theorem 2.3 with `(log (K n^2 + K N_p))^2`):
there exists `C > 0` depending only on `c_s` such that for all dimensions, groups, patch maps,
and independent uniform sample sequences with `m ≥ C M K^{-1} ν r log^2(K n^2 + K N_p)` and
`1 ≤ m ≤ N^2`, both exact noisefree recovery and noisy stability hold simultaneously with
probability at least `1 - 4 |Ω|^{-4}`. -/
theorem theorem_2_3_general.{u} {c_s : ℝ} (hcs_pos : 0 < c_s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N K n N_p m : ℕ} {Ω : Type u} [MeasurableSpace Ω] {μ_prob : Measure Ω}
        {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
        {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ} {Λ : Fin m → Ω → Pixel N},
        PatchInpaintingAssumptions φ z_star S M ν →
        1 ≤ N → 1 ≤ m → m ≤ N ^ 2 →
        c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2 →
        c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2 →
        iIndepFun Λ μ_prob →
        (∀ i : Fin m, IsUniformFintype (Λ i) μ_prob) →
        C * M * (K : ℝ)⁻¹ * ν * (totalRank r_k : ℝ) *
          (Real.log (K * n ^ 2 + K * N_p : ℝ)) ^ 2 ≤ (m : ℝ) →
        1 - 4 * ((N : ℝ) ^ 2) ^ (-4 : ℤ) ≤
          μ_prob.real {ω |
            IsUniqueNoisefreeSolution φ (fun i ↦ Λ i ω) z_star ∧
            ∀ (y : Fin m → ℝ) (δ : ℝ) (z : Image N),
              vecL2Norm (fun i ↦ obsVec (fun i ↦ Λ i ω) z_star i - y i) ≤
                Real.sqrt (m : ℝ) * δ →
              IsNoisySolution φ (fun i ↦ Λ i ω) y δ z →
              vecL2Norm (fun p ↦ z p - z_star p) ≤
                26 * Real.sqrt (M * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) * δ} := by
  refine ⟨(10 ^ 9 : ℝ) * (min c_s 1) ^ (-2 : ℤ), ?_, ?_⟩
  · have hmin : 0 < min c_s 1 := lt_min hcs_pos zero_lt_one
    positivity
  · intro N K n N_p m Ω _ μ_prob φ z_star r_k S M ν Λ hA hN hm1 hm2 hcs_n hcs_Np hΛ_ind
      hΛ_unif hm_lb
    exact theorem_2_3_general_explicit hA hN hm1 hm2 hcs_pos hcs_n hcs_Np hΛ_ind hΛ_unif hm_lb

/-- Literal Theorem 2.3 (`\label{Theorem1}`, `template.tex:382-395`) under the total-rank condition
`totalRank r_k ≤ N^2` invoked at `template.tex:862`: there exists `C > 0` depending only on `c_s`
such that `m ≥ C M K^{-1} ν r log^2(N)` (and `1 ≤ m ≤ N^2`) yields exact noisefree recovery and
noisy stability with probability at least `1 - 4 |Ω|^{-4}`. -/
theorem theorem_2_3_of_totalRank_le_sq.{u} {c_s : ℝ} (hcs_pos : 0 < c_s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N K n N_p m : ℕ} {Ω : Type u} [MeasurableSpace Ω] {μ_prob : Measure Ω}
        {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
        {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ} {Λ : Fin m → Ω → Pixel N},
        PatchInpaintingAssumptions φ z_star S M ν →
        1 ≤ N → 1 ≤ m → m ≤ N ^ 2 →
        totalRank r_k ≤ N ^ 2 →
        c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2 →
        c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2 →
        iIndepFun Λ μ_prob →
        (∀ i : Fin m, IsUniformFintype (Λ i) μ_prob) →
        C * M * (K : ℝ)⁻¹ * ν * (totalRank r_k : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (m : ℝ) →
        1 - 4 * ((N : ℝ) ^ 2) ^ (-4 : ℤ) ≤
          μ_prob.real {ω |
            IsUniqueNoisefreeSolution φ (fun i ↦ Λ i ω) z_star ∧
            ∀ (y : Fin m → ℝ) (δ : ℝ) (z : Image N),
              vecL2Norm (fun i ↦ obsVec (fun i ↦ Λ i ω) z_star i - y i) ≤
                Real.sqrt (m : ℝ) * δ →
              IsNoisySolution φ (fun i ↦ Λ i ω) y δ z →
              vecL2Norm (fun p ↦ z p - z_star p) ≤
                26 * Real.sqrt (M * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) * δ} := by
  refine ⟨121 * ((10 ^ 9 : ℝ) * (min c_s 1) ^ (-2 : ℤ)), ?_, ?_⟩
  · have hmin : 0 < min c_s 1 := lt_min hcs_pos zero_lt_one
    positivity
  · intro N K n N_p m Ω _ μ_prob φ z_star r_k S M ν Λ hA hN hm1 hm2 hr_le hcs_n hcs_Np hΛ_ind
      hΛ_unif hm_lb
    by_cases hN1 : N < 2
    · have hN_eq : N = 1 := by omega
      subst hN_eq
      exact (by norm_num : 1 - 4 * (((1 : ℕ) : ℝ) ^ 2) ^ (-4 : ℤ) ≤ 0).trans measureReal_nonneg
    have hN2 : 2 ≤ N := by omega
    rcases Nat.eq_zero_or_pos (totalRank r_k) with hr0 | hr_pos
    · exact theorem_2_3_of_totalRank_zero hA hN hm1 hr0 hΛ_unif
    have _ : NeZero N := ⟨by omega⟩
    obtain ⟨hK, hn, hNp⟩ := one_le_K_n_Np_of_assumptions hA hN
    have ⟨hKvr_ge1, _⟩ := one_le_K_inv_mul_nu_mul_totalRank hA hK hn hr_pos
    have hlogN_sq : (1 / 4 : ℝ) ≤ Real.log (N : ℝ) ^ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
        one_half_lt_log_two.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN2))
      nlinarith only [h1]
    have hmin_le : (1 : ℝ) ≤ (min c_s 1) ^ (-2 : ℤ) := by
      have hpos := lt_min hcs_pos zero_lt_one
      have hle := min_le_right c_s 1
      rw [_root_.zpow_neg, zpow_two, one_le_inv₀ (mul_pos hpos hpos)]
      nlinarith only [hpos, hle]
    have hM_le_N2 : M ≤ (N : ℝ) ^ 2 := by
      have hm_le : (m : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hm2
      have h1 : (121 * 10 ^ 9 / 4 : ℝ) * M ≤ (m : ℝ) := by
        have hM_nn : 0 ≤ M := hA.M_pos.le
        calc (121 * 10 ^ 9 / 4 : ℝ) * M
            = 121 * (10 ^ 9 * 1) * M * 1 * (1 / 4) := by ring
          _ ≤ 121 * (10 ^ 9 * (min c_s 1) ^ (-2 : ℤ)) * M *
                ((K : ℝ)⁻¹ * ν * (totalRank r_k : ℝ)) * Real.log (N : ℝ) ^ 2 := by
              gcongr
          _ = 121 * ((10 ^ 9 : ℝ) * (min c_s 1) ^ (-2 : ℤ)) * M * (K : ℝ)⁻¹ * ν *
                (totalRank r_k : ℝ) * Real.log (N : ℝ) ^ 2 := by ring
          _ ≤ (m : ℝ) := hm_lb
      have h2 : M ≤ (121 * 10 ^ 9 / 4 : ℝ) * M := by nlinarith only [hA.M_pos]
      linarith only [h1, h2, hm_le]
    have hK_le : (K : ℝ) ≤ (N : ℝ) ^ 6 := by
      have h1 := K_le_M_mul_totalRank_mul_N_sq hA hN hK hn hNp hr_pos
      have hr_le_r : (totalRank r_k : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hr_le
      calc (K : ℝ) ≤ M * (totalRank r_k : ℝ) * (N : ℝ) ^ 2 := h1
        _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ 2 * (N : ℝ) ^ 2 := by gcongr
        _ = (N : ℝ) ^ 6 := by ring
    obtain ⟨hn_le, hNp_le⟩ := patch_dims_le_four_mul_sq hA hN
    have hD_le_N11 : (K * n ^ 2 + K * N_p : ℝ) ≤ (N : ℝ) ^ 11 := by
      have hn_r : (n : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by exact_mod_cast hn_le
      have hNp_r : (N_p : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by exact_mod_cast hNp_le
      have h8_le : (8 : ℝ) ≤ (N : ℝ) ^ 3 :=
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hN2) 3
      calc (K * n ^ 2 + K * N_p : ℝ)
          ≤ (N : ℝ) ^ 6 * (4 * (N : ℝ) ^ 2) + (N : ℝ) ^ 6 * (4 * (N : ℝ) ^ 2) := by gcongr
        _ = 8 * (N : ℝ) ^ 8 := by ring
        _ ≤ (N : ℝ) ^ 3 * (N : ℝ) ^ 8 := by gcongr
        _ = (N : ℝ) ^ 11 := by ring
    have hlogD_le : Real.log (K * n ^ 2 + K * N_p : ℝ) ≤ 11 * Real.log (N : ℝ) := by
      have hD_pos : (0 : ℝ) < (K * n ^ 2 + K * N_p : ℝ) := by positivity
      calc Real.log (K * n ^ 2 + K * N_p : ℝ)
          ≤ Real.log ((N : ℝ) ^ (11 : ℕ)) := Real.log_le_log hD_pos hD_le_N11
        _ = 11 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
    have hlogD_nn : 0 ≤ Real.log (K * n ^ 2 + K * N_p : ℝ) := by
      have := two_mul_N_le_lifted_dim hA hN
      have hD1 : (1 : ℝ) ≤ (K * n ^ 2 + K * N_p : ℝ) := by norm_cast; omega
      exact Real.log_nonneg hD1
    have hm_gen : (10 ^ 9 : ℝ) * (min c_s 1) ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν *
        (totalRank r_k : ℝ) * (Real.log (K * n ^ 2 + K * N_p : ℝ)) ^ 2 ≤ (m : ℝ) := by
      have hsq : Real.log (K * n ^ 2 + K * N_p : ℝ) ^ 2 ≤ 121 * Real.log (N : ℝ) ^ 2 := by
        calc Real.log (K * n ^ 2 + K * N_p : ℝ) ^ 2
            ≤ (11 * Real.log (N : ℝ)) ^ 2 := pow_le_pow_left₀ hlogD_nn hlogD_le 2
          _ = 121 * Real.log (N : ℝ) ^ 2 := by ring
      have hfac_nn : 0 ≤ (10 ^ 9 : ℝ) * (min c_s 1) ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν *
          (totalRank r_k : ℝ) := by
        have := hA.M_pos.le; have := hA.ν_pos.le; positivity
      calc (10 ^ 9 : ℝ) * (min c_s 1) ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν *
              (totalRank r_k : ℝ) * Real.log (K * n ^ 2 + K * N_p : ℝ) ^ 2
          ≤ (10 ^ 9 : ℝ) * (min c_s 1) ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν *
              (totalRank r_k : ℝ) * (121 * Real.log (N : ℝ) ^ 2) := by gcongr
        _ = 121 * ((10 ^ 9 : ℝ) * (min c_s 1) ^ (-2 : ℤ)) * M * (K : ℝ)⁻¹ * ν *
              (totalRank r_k : ℝ) * Real.log (N : ℝ) ^ 2 := by ring
        _ ≤ (m : ℝ) := hm_lb
    exact theorem_2_3_general_explicit hA hN hm1 hm2 hcs_pos hcs_n hcs_Np hΛ_ind hΛ_unif hm_gen

/-- Literal Theorem 2.3 (`\label{Theorem1}`, `template.tex:382-395`) under bounded patch-group
count `K ≤ K₀` (`template.tex:401,487`): there exists `C > 0` depending only on `(c_s, K₀)` such
that `m ≥ C M K^{-1} ν r log^2(N)` (and `1 ≤ m ≤ N^2`) yields exact noisefree recovery and noisy
stability with probability at least `1 - 4 |Ω|^{-4}`. -/
theorem theorem_2_3_of_groups_le.{u} {c_s : ℝ} (hcs_pos : 0 < c_s) (K₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N K n N_p m : ℕ} {Ω : Type u} [MeasurableSpace Ω] {μ_prob : Measure Ω}
        {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
        {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ} {Λ : Fin m → Ω → Pixel N},
        PatchInpaintingAssumptions φ z_star S M ν →
        1 ≤ N → 1 ≤ m → m ≤ N ^ 2 →
        K ≤ K₀ →
        c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2 →
        c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2 →
        iIndepFun Λ μ_prob →
        (∀ i : Fin m, IsUniformFintype (Λ i) μ_prob) →
        C * M * (K : ℝ)⁻¹ * ν * (totalRank r_k : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (m : ℝ) →
        1 - 4 * ((N : ℝ) ^ 2) ^ (-4 : ℤ) ≤
          μ_prob.real {ω |
            IsUniqueNoisefreeSolution φ (fun i ↦ Λ i ω) z_star ∧
            ∀ (y : Fin m → ℝ) (δ : ℝ) (z : Image N),
              vecL2Norm (fun i ↦ obsVec (fun i ↦ Λ i ω) z_star i - y i) ≤
                Real.sqrt (m : ℝ) * δ →
              IsNoisySolution φ (fun i ↦ Λ i ω) y δ z →
              vecL2Norm (fun p ↦ z p - z_star p) ≤
                26 * Real.sqrt (M * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) * δ} := by
  let p : ℕ := Nat.clog 2 (8 * K₀) + 2
  refine ⟨(p : ℝ) ^ 2 * ((10 ^ 9 : ℝ) * (min c_s 1) ^ (-2 : ℤ)), ?_, ?_⟩
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by dsimp only [p]; positivity
    have hmin : 0 < min c_s 1 := lt_min hcs_pos zero_lt_one
    positivity
  · intro N K n N_p m Ω _ μ_prob φ z_star r_k S M ν Λ hA hN hm1 hm2 hK_le hcs_n hcs_Np hΛ_ind
      hΛ_unif hm_lb
    by_cases hN1 : N < 2
    · have hN_eq : N = 1 := by omega
      subst hN_eq
      exact (by norm_num : 1 - 4 * (((1 : ℕ) : ℝ) ^ 2) ^ (-4 : ℤ) ≤ 0).trans measureReal_nonneg
    have hN2 : 2 ≤ N := by omega
    rcases Nat.eq_zero_or_pos (totalRank r_k) with hr0 | hr_pos
    · exact theorem_2_3_of_totalRank_zero hA hN hm1 hr0 hΛ_unif
    obtain ⟨hK, _, _⟩ := one_le_K_n_Np_of_assumptions hA hN
    obtain ⟨hn_le, hNp_le⟩ := patch_dims_le_four_mul_sq hA hN
    have hD_le_Np : (K * n ^ 2 + K * N_p : ℝ) ≤ (N : ℝ) ^ p := by
      have h8K0 : 8 * K₀ ≤ 2 ^ Nat.clog 2 (8 * K₀) :=
        Nat.le_pow_clog (by omega : 1 < 2) (8 * K₀)
      have h8K0_N : (8 * K₀ : ℝ) ≤ (N : ℝ) ^ Nat.clog 2 (8 * K₀) :=
        (by exact_mod_cast h8K0 : (8 * K₀ : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (8 * K₀)).trans
          (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hN2) _)
      have hK_r : (K : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK_le
      have hn_r : (n : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by exact_mod_cast hn_le
      have hNp_r : (N_p : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by exact_mod_cast hNp_le
      calc (K * n ^ 2 + K * N_p : ℝ)
          ≤ (K₀ : ℝ) * (4 * (N : ℝ) ^ 2) + (K₀ : ℝ) * (4 * (N : ℝ) ^ 2) := by gcongr
        _ = (8 * K₀ : ℝ) * (N : ℝ) ^ 2 := by ring
        _ ≤ (N : ℝ) ^ Nat.clog 2 (8 * K₀) * (N : ℝ) ^ 2 := by gcongr
        _ = (N : ℝ) ^ p := by dsimp only [p]; rw [pow_add]
    have hlogD_le : Real.log (K * n ^ 2 + K * N_p : ℝ) ≤ (p : ℝ) * Real.log (N : ℝ) := by
      have hD_pos : (0 : ℝ) < (K * n ^ 2 + K * N_p : ℝ) := by positivity
      calc Real.log (K * n ^ 2 + K * N_p : ℝ)
          ≤ Real.log ((N : ℝ) ^ p) := Real.log_le_log hD_pos hD_le_Np
        _ = (p : ℝ) * Real.log (N : ℝ) := Real.log_pow _ _
    have hlogD_nn : 0 ≤ Real.log (K * n ^ 2 + K * N_p : ℝ) := by
      have := two_mul_N_le_lifted_dim hA hN
      have hD1 : (1 : ℝ) ≤ (K * n ^ 2 + K * N_p : ℝ) := by norm_cast; omega
      exact Real.log_nonneg hD1
    have hm_gen : (10 ^ 9 : ℝ) * (min c_s 1) ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν *
        (totalRank r_k : ℝ) * (Real.log (K * n ^ 2 + K * N_p : ℝ)) ^ 2 ≤ (m : ℝ) := by
      have hsq : Real.log (K * n ^ 2 + K * N_p : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 * Real.log (N : ℝ) ^ 2 := by
        calc Real.log (K * n ^ 2 + K * N_p : ℝ) ^ 2
            ≤ ((p : ℝ) * Real.log (N : ℝ)) ^ 2 := pow_le_pow_left₀ hlogD_nn hlogD_le 2
          _ = (p : ℝ) ^ 2 * Real.log (N : ℝ) ^ 2 := by ring
      have hfac_nn : 0 ≤ (10 ^ 9 : ℝ) * (min c_s 1) ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν *
          (totalRank r_k : ℝ) := by
        have := hA.M_pos.le; have := hA.ν_pos.le; positivity
      calc (10 ^ 9 : ℝ) * (min c_s 1) ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν *
              (totalRank r_k : ℝ) * Real.log (K * n ^ 2 + K * N_p : ℝ) ^ 2
          ≤ (10 ^ 9 : ℝ) * (min c_s 1) ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν *
              (totalRank r_k : ℝ) * ((p : ℝ) ^ 2 * Real.log (N : ℝ) ^ 2) := by gcongr
        _ = (p : ℝ) ^ 2 * ((10 ^ 9 : ℝ) * (min c_s 1) ^ (-2 : ℤ)) * M * (K : ℝ)⁻¹ * ν *
              (totalRank r_k : ℝ) * Real.log (N : ℝ) ^ 2 := by ring
        _ ≤ (m : ℝ) := hm_lb
    exact theorem_2_3_general_explicit hA hN hm1 hm2 hcs_pos hcs_n hcs_Np hΛ_ind hΛ_unif hm_gen

end

end

end Papers.arxiv_2309_01328
