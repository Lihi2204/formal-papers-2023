module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangkang Deng, Jiang Hu, "Decentralized
   projected Riemannian gradient method for smooth optimization on compact submanifolds",
   arXiv:2304.08241, https://arxiv.org/abs/2304.08241v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08241.DPRGD
public import Papers.arxiv_2304_08241.DPRGTConvergence
public import Papers.arxiv_2304_08241.Witnesses

/-!
# Concrete Convergence Witnesses for DPRGD and DPRGT

This module instantiates the main convergence theorems `dprgd_convergence`, `dprgd_isEpsStationary`,
`dprgt_convergence`, and `dprgt_isEpsStationary` on the non-degenerate unit-circle decentralized
optimization instance `(sphereCtx, witnessTwoNodeNet, 6, sphereProblem, sphereInit)`.
-/

public section

namespace Papers.arxiv_2304_08241

/-- Concrete joint witness instantiating `dprgd_convergence` and `dprgd_isEpsStationary` on
`(sphereCtx, witnessTwoNodeNet, 6, sphereProblem, sphereInit)`. -/
theorem sphere_dprgd_convergence_witness :
    (∃ M_c : ℝ, 0 ≤ M_c ∧
      (∀ K : ℕ, (2 : ℝ)⁻¹ *
          ‖dprgdSeq sphereProblem witnessTwoNodeNet 6 sphereProblem.dprgdAlpha sphereInit K -
            replicateVec (sphereCtx.projMean
              (dprgdSeq sphereProblem witnessTwoNodeNet 6 sphereProblem.dprgdAlpha sphereInit K))‖ ^
              2 ≤ M_c / ((K : ℝ) + 1)) ∧
      (∀ K : ℕ, 1 ≤ K → (2 : ℝ)⁻¹ *
          ‖dprgdSeq sphereProblem witnessTwoNodeNet 6 sphereProblem.dprgdAlpha sphereInit K -
            replicateVec (sphereCtx.projMean
              (dprgdSeq sphereProblem witnessTwoNodeNet 6 sphereProblem.dprgdAlpha sphereInit K))‖ ^
              2 ≤ M_c / K)) ∧
    (∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ K : ℕ, ∃ k ≤ K,
      ‖sphereProblem.avgRiemGrad (sphereCtx.projMean
        (dprgdSeq sphereProblem witnessTwoNodeNet 6 sphereProblem.dprgdAlpha sphereInit k))‖ ^ 2 ≤
        M_g / Real.sqrt ((K : ℝ) + 1)) ∧
    (∃ M_s : ℝ, 0 ≤ M_s ∧ ∀ K : ℕ, ∃ k ≤ K,
      sphereProblem.IsEpsStationary (M_s / Real.sqrt ((K : ℝ) + 1))
        (dprgdSeq sphereProblem witnessTwoNodeNet 6 sphereProblem.dprgdAlpha sphereInit k)) := by
  have hconv := dprgd_convergence sphereProblem witnessTwoNodeNet (t := 6)
    (by norm_num) witnessTwoNodeNet_secondLargestSV_pos sphereCtx_diam_pos
    sphereInit_mem_neighborhood sphere_witnessTwoNode_dprgd_round_threshold
  have hstat := dprgd_isEpsStationary sphereProblem witnessTwoNodeNet (t := 6)
    (by norm_num) witnessTwoNodeNet_secondLargestSV_pos sphereCtx_diam_pos
    sphereInit_mem_neighborhood sphere_witnessTwoNode_dprgd_round_threshold
  exact ⟨hconv.1, hconv.2, hstat⟩

/-- Existence of an explicit constant step size `α > 0` satisfying both `α < γ / (96 * L)` and
the full DPRGT step-size threshold `hα_step`, together with non-degenerate DPRGT convergence
and `IsEpsStationary` witnesses on `(sphereCtx, witnessTwoNodeNet, 6, sphereProblem,
  sphereInit)`. -/
theorem sphere_dprgt_convergence_witness :
    ∃ α : ℝ, 0 < α ∧
      ((∃ M_s : ℝ, 0 ≤ M_s ∧ ∀ K : ℕ, ∃ k ≤ K,
        (2 : ℝ)⁻¹ * ‖dprgtS sphereProblem witnessTwoNodeNet 6 α sphereInit k‖ ^ 2 ≤
          M_s / (α * ((K : ℝ) + 1))) ∧
      (∃ M_c : ℝ, 0 ≤ M_c ∧ ∀ K : ℕ, ∃ k ≤ K,
        (2 : ℝ)⁻¹ * ‖dprgtX sphereProblem witnessTwoNodeNet 6 α sphereInit k -
          replicateVec (sphereCtx.projMean
            (dprgtX sphereProblem witnessTwoNodeNet 6 α sphereInit k))‖ ^ 2 ≤
          M_c / ((K : ℝ) + 1)) ∧
      (∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ K : ℕ, ∃ k ≤ K,
        ‖sphereProblem.avgRiemGrad (sphereCtx.projMean
          (dprgtX sphereProblem witnessTwoNodeNet 6 α sphereInit k))‖ ^ 2 ≤
          M_g / (α * ((K : ℝ) + 1))) ∧
      (∃ M_stat : ℝ, 0 ≤ M_stat ∧ ∀ K : ℕ, ∃ k ≤ K,
        sphereProblem.IsEpsStationary (M_stat / (α * ((K : ℝ) + 1)))
          (dprgtX sphereProblem witnessTwoNodeNet 6 α sphereInit k))) := by
  have hL_pos : 0 < sphereProblem.L := sphereProblem_L_pos
  have hL_nn : 0 ≤ sphereProblem.L := hL_pos.le
  have hC1_nn : 0 ≤ dprgtC1 sphereCtx sphereProblem 1 := dprgtC1_nonneg sphereCtx sphereProblem 1
  have hD₀_nn : 0 ≤ dprgtD0 witnessTwoNodeNet 6 := dprgtD0_nonneg witnessTwoNodeNet 6
  have hC2_nn : 0 ≤ dprgtC2 sphereCtx sphereProblem 2 (dprgtD0 witnessTwoNodeNet 6) 1 :=
    dprgtC2_nonneg sphereCtx sphereProblem 2 hD₀_nn 1
  have hC0t_nn : 0 ≤ dprgtC0Tilde witnessTwoNodeNet 6 := dprgtC0Tilde_nonneg witnessTwoNodeNet 6
  have hC2t_nn : 0 ≤ dprgtC2Tilde witnessTwoNodeNet 6 := dprgtC2Tilde_nonneg witnessTwoNodeNet 6
  let M₁ : ℝ := dprgtC2Tilde witnessTwoNodeNet 6 * (128 * dprgtC0Tilde witnessTwoNodeNet 6 + 8) *
    sphereProblem.L ^ 2 +
    2 * (dprgtC1 sphereCtx sphereProblem 1 + 4 * dprgtC0Tilde witnessTwoNodeNet 6 *
      (dprgtC2 sphereCtx sphereProblem 2 (dprgtD0 witnessTwoNodeNet 6) 1 +
        dprgtC2 sphereCtx sphereProblem 2 (dprgtD0 witnessTwoNodeNet 6) 1))
  have hC1_pos : 0 < dprgtC1 sphereCtx sphereProblem 1 := by
    rw [dprgtC1_def]
    have hQ := sphereCtx.projQuadConst_nonneg
    have h1 : 0 ≤ 192 * sphereCtx.projQuadConst ^ 2 * (1 : ℝ) ^ 2 * sphereProblem.L ^ 3 := by
      positivity
    have h2 : 0 < (2 * sphereCtx.projQuadConst + 3) * sphereProblem.L :=
      mul_pos (by linarith) hL_pos
    linarith
  have hM₁_pos : 0 < M₁ := by
    dsimp only [M₁]
    have h1 : 0 ≤ dprgtC2Tilde witnessTwoNodeNet 6 *
        (128 * dprgtC0Tilde witnessTwoNodeNet 6 + 8) * sphereProblem.L ^ 2 := by positivity
    have h2 : 0 ≤ 4 * dprgtC0Tilde witnessTwoNodeNet 6 *
        (dprgtC2 sphereCtx sphereProblem 2 (dprgtD0 witnessTwoNodeNet 6) 1 +
          dprgtC2 sphereCtx sphereProblem 2 (dprgtD0 witnessTwoNodeNet 6) 1) := by positivity
    linarith
  let U : ℝ := min (sphereCtx.γ / (96 * sphereProblem.L))
    (min (sphereCtx.γ / (32 * sphereProblem.L)) (min (1 / (24 * sphereProblem.L))
      (min (1 / sphereProblem.L ^ 2) (min 1 (1 / (4 * M₁))))))
  have hγ_pos : 0 < sphereCtx.γ := sphereCtx.γ_pos
  have hU_pos : 0 < U := by positivity
  let α : ℝ := U / 2
  have hα_pos : 0 < α := half_pos hU_pos
  have hα_lt_U : α < U := half_lt_self hU_pos
  have hα_nbhd : α < sphereCtx.γ / (96 * sphereProblem.L) := hα_lt_U.trans_le (min_le_left _ _)
  have hα_32 : α < sphereCtx.γ / (32 * sphereProblem.L) :=
    hα_lt_U.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hα_24 : α < 1 / (24 * sphereProblem.L) :=
    hα_lt_U.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα_L2 : α < 1 / sphereProblem.L ^ 2 :=
    hα_lt_U.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hα_1 : α < 1 :=
    hα_lt_U.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hα_M₁ : α < 1 / (4 * M₁) :=
    hα_lt_U.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hC1_mono : dprgtC1 sphereCtx sphereProblem α ≤ dprgtC1 sphereCtx sphereProblem 1 := by
    rw [dprgtC1_def, dprgtC1_def]
    have hα2 : α ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_1.le 2
    have hQ := sphereCtx.projQuadConst_nonneg
    gcongr
  have hC2_mono : dprgtC2 sphereCtx sphereProblem 2 (dprgtD0 witnessTwoNodeNet 6) α ≤
      dprgtC2 sphereCtx sphereProblem 2 (dprgtD0 witnessTwoNodeNet 6) 1 := by
    rw [dprgtC2_def, dprgtC2_def]
    have hα2 : α ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_1.le 2
    gcongr
  have hM_le : dprgtC2Tilde witnessTwoNodeNet 6 * (128 * dprgtC0Tilde witnessTwoNodeNet 6 + 8) *
        sphereProblem.L ^ 2 +
      2 * (dprgtC1 sphereCtx sphereProblem α + 4 * dprgtC0Tilde witnessTwoNodeNet 6 *
        (dprgtC2 sphereCtx sphereProblem 2 (dprgtD0 witnessTwoNodeNet 6) α +
          dprgtC2 sphereCtx sphereProblem 2 (dprgtD0 witnessTwoNodeNet 6) α)) ≤ M₁ := by
    dsimp only [M₁]; gcongr
  have hM_pos : 0 < dprgtC2Tilde witnessTwoNodeNet 6 *
      (128 * dprgtC0Tilde witnessTwoNodeNet 6 + 8) * sphereProblem.L ^ 2 +
      2 * (dprgtC1 sphereCtx sphereProblem α + 4 * dprgtC0Tilde witnessTwoNodeNet 6 *
        (dprgtC2 sphereCtx sphereProblem 2 (dprgtD0 witnessTwoNodeNet 6) α +
          dprgtC2 sphereCtx sphereProblem 2 (dprgtD0 witnessTwoNodeNet 6) α)) := by
    have hC1a_pos : 0 < dprgtC1 sphereCtx sphereProblem α := by
      rw [dprgtC1_def]
      have hQ := sphereCtx.projQuadConst_nonneg
      have h1 : 0 ≤ 192 * sphereCtx.projQuadConst ^ 2 * α ^ 2 * sphereProblem.L ^ 3 := by
        positivity
      have h2 : 0 < (2 * sphereCtx.projQuadConst + 3) * sphereProblem.L :=
        mul_pos (by linarith) hL_pos
      linarith
    have h1 : 0 ≤ dprgtC2Tilde witnessTwoNodeNet 6 *
        (128 * dprgtC0Tilde witnessTwoNodeNet 6 + 8) * sphereProblem.L ^ 2 := by positivity
    have h2 : 0 ≤ 4 * dprgtC0Tilde witnessTwoNodeNet 6 *
        (dprgtC2 sphereCtx sphereProblem 2 (dprgtD0 witnessTwoNodeNet 6) α +
          dprgtC2 sphereCtx sphereProblem 2 (dprgtD0 witnessTwoNodeNet 6) α) := by
      have hC2a_nn := dprgtC2_nonneg sphereCtx sphereProblem 2 hD₀_nn α
      positivity
    linarith
  have hα_step : α < min (sphereCtx.γ / (32 * sphereProblem.L))
      (min (1 / (24 * sphereProblem.L)) (min (1 / sphereProblem.L ^ 2) (min 1
        (1 / (4 * (dprgtC2Tilde witnessTwoNodeNet 6 *
            (128 * dprgtC0Tilde witnessTwoNodeNet 6 + 8) * sphereProblem.L ^ 2 +
          2 * (dprgtC1 sphereCtx sphereProblem α + 4 * dprgtC0Tilde witnessTwoNodeNet 6 *
            (dprgtC2 sphereCtx sphereProblem 2 (dprgtD0 witnessTwoNodeNet 6) α +
              dprgtC2 sphereCtx sphereProblem 2 (dprgtD0 witnessTwoNodeNet 6) α)))))))) :=
    lt_min hα_32 (lt_min hα_24 (lt_min hα_L2 (lt_min hα_1
      (hα_M₁.trans_le (one_div_le_one_div_of_le (by positivity) (by gcongr))))))
  have hround_int :
      ((max ⌈Real.logb witnessTwoNodeNet.secondLargestSV (1 / (4 * Real.sqrt 2))⌉
        ⌈Real.logb witnessTwoNodeNet.secondLargestSV
          (sphereCtx.γ / (24 * Real.sqrt 2 * sphereCtx.diam))⌉ : ℤ) : ℝ) < ((6 : ℕ) : ℝ) := by
    exact_mod_cast sphere_witnessTwoNode_dprgt_round_threshold
  have hround :
      max (Real.logb witnessTwoNodeNet.secondLargestSV (1 / (4 * Real.sqrt 2)))
        (Real.logb witnessTwoNodeNet.secondLargestSV
          (sphereCtx.γ / (24 * Real.sqrt 2 * sphereCtx.diam))) ≤ ((6 : ℕ) : ℝ) := by
    refine le_trans (max_le ?_ ?_) hround_int.le
    · exact (Int.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
    · exact (Int.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hconv := dprgt_convergence sphereProblem witnessTwoNodeNet (t := 6)
    (by norm_num) hL_pos witnessTwoNodeNet_secondLargestSV_pos sphereCtx_diam_pos
    hround hα_pos hα_nbhd hα_step sphereInit_mem_neighborhood
  have hstat := dprgt_isEpsStationary sphereProblem witnessTwoNodeNet (t := 6)
    (by norm_num) hL_pos witnessTwoNodeNet_secondLargestSV_pos sphereCtx_diam_pos
    hround hα_pos hα_nbhd hα_step sphereInit_mem_neighborhood
  refine ⟨α, hα_pos, ?_, ?_, ?_, hstat⟩
  · obtain ⟨M_s, hMs, hs⟩ := hconv.1
    exact ⟨M_s, hMs, fun K ↦ let ⟨k, hk, h1, _⟩ := hs K; ⟨k, hk, h1⟩⟩
  · obtain ⟨M_c, hMc, hc⟩ := hconv.2.1
    exact ⟨M_c, hMc, fun K ↦ let ⟨k, hk, h1, _⟩ := hc K; ⟨k, hk, h1⟩⟩
  · obtain ⟨M_g, hMg, hg⟩ := hconv.2.2
    exact ⟨M_g, hMg, fun K ↦ let ⟨k, hk, h1, _⟩ := hg K; ⟨k, hk, h1⟩⟩

end Papers.arxiv_2304_08241
