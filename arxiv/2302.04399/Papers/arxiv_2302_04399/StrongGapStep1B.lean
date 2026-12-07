module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitrios Los and Thomas Sauerwald, "Balanced Allocations in Batches: The Tower of Two Choices",
arXiv:2302.04399 (v2), https://arxiv.org/abs/2302.04399 (SPAA 2023,
https://doi.org/10.1145/3558481.3591088). Original paper copyright (c) 2023 Dimitrios Los and
Thomas Sauerwald, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2302_04399.StrongGapStep1ADrop

import Papers.arxiv_2302_04399.KutinBoundedDifferences

/-!
# Section 4.1 (Part 3): Recovery, Single-Batch Concentration, and Lemma 4.2

This module formalizes the second half of Section 4.1 (`main.tex` lines 630–666 and 893–1038) of
Dimitrios Los and Thomas Sauerwald, *Balanced Allocations in Batches: The Tower of Two Choices*
(`arXiv:2302.04399v2`), under standard Lean axioms.

## Main declarations

* Lemma 4.8 (`lem_batched_gamma_1_poly_n_implies_gamma_2_linear_whp_scaled`,
  `lem_batched_gamma_1_poly_n_implies_gamma_2_linear_whp`): recovery of linear `Γ₂` within
  `⌊log^3 n⌋₊` batches.
* Single-batch Kutin concentration (`batchMeasure_gamma2_gt_le_scaled`): one-batch `O(n^{-4})`
  tail bound for `Γ₂ > cT * n` when `Γ₂ ≤ cT * n` and `Γ₁ ≤ cT * n^{12}`.
* Lemma 4.2 (`lem_batching_gamma_linear_whp_scaled`, `lem_batching_gamma_linear_whp`,
  `lem_batching_gamma_linear_whp_step`) and Remark 4.3 (`rem_load_vector_shape`,
  `rem_load_vector_shape_step`): high-probability linear bound on `Γ₂` across `⌊log^3 n⌋₊`
  consecutive batches and load-vector shape bound.

## Source correspondence

* `main.tex`, Section 4.1
  (`lem:batched_gamma_1_poly_n_implies_gamma_2_linear_whp`, lines 893–938):
  `lem_batched_gamma_1_poly_n_implies_gamma_2_linear_whp`.
* `main.tex`, Section 4.1
  (`lem:batching_gamma_linear_whp`, `rem:load_vector_shape`, lines 630–639, 664–666, 940–1038):
  `lem_batching_gamma_linear_whp`, `rem_load_vector_shape`.

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2302_04399

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

/-! ### 1. Scaled Reduction (`S' := S / rε`) and Threshold Helpers -/

private lemma isFiniteMgfDist_mono_S {μ : Measure ℝ} {ζ S S' : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hS : S ≤ S') :
    IsFiniteMgfDist μ ζ S' := by
  refine ⟨hμ.1, hμ.2.1.trans hS, fun γ hγ κ hκ ↦ ?_⟩
  rcases hμ.2.2 γ hγ κ hκ with ⟨hint, hle⟩
  exact ⟨hint, hle.trans
    (by linarith [mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ γ ^ 2 * κ ^ 2)])⟩

private lemma gamma1Param_div_eq {δ S rε : ℝ} (hrε : rε ≠ 0) (hS : S ≠ 0) (n b : ℕ) :
    gamma1Param δ (S / rε) n b = rε * gamma1Param δ S n b := by
  rw [gamma1Param_apply, gamma1Param_apply]; field_simp [hrε, hS]

private lemma gamma2Param_div_eq {δ S rε : ℝ} (hrε : rε ≠ 0) (hS : S ≠ 0) (n b : ℕ) :
    gamma2Param δ (S / rε) n b = rε * gamma2Param δ S n b := by
  rw [gamma2Param_apply, gamma2Param_apply, gamma1Param_div_eq hrε hS]; ring

private lemma satisfiesC3_of_scaled {n : ℕ} {p : Fin n → ℝ} {rC ε : ℝ}
    (hrC0 : 0 < rC) (hrC1 : rC ≤ 1) (hC3 : SatisfiesC3 p (1 + rC * ε)) :
    SatisfiesC3 p (1 + ε) := by
  have hε0 : 0 < ε := by nlinarith [hC3.1]
  refine ⟨by linarith, fun i ↦ (hC3.2 i).trans ?_⟩
  simp only [add_sub_cancel_left]
  exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg n)

private lemma rpow_neg_eq' {x : ℝ} (hx : 0 ≤ x) (y : ℝ) (k : ℕ)
    (hy : y = (k : ℝ) := by norm_num) : x ^ (-y) = (x ^ k)⁻¹ := by
  rw [hy, Real.rpow_neg hx, Real.rpow_natCast]

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have h3 : (1 : ℝ) < Real.log 3 := by
    refine (Real.lt_log_iff_exp_lt (by norm_num)).mpr ?_
    have hexp : Real.exp (1 / 6 : ℝ) ≤ (1 - (1 / 6 : ℝ))⁻¹ := by
      rw [← one_div, le_div_iff₀ (by norm_num)]
      have h1 : 1 - (1 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    calc Real.exp 1 = Real.exp (1 / 6 : ℝ) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ ((1 - (1 / 6 : ℝ))⁻¹) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le hexp 6
      _ < 3 := by norm_num
  exact h3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

private lemma batching_hb_pos {n b : ℕ} (hn2 : 2 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) : 0 < b :=
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
  Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hb)

private lemma strongGap1B_threshold {δ S rε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrε0 : 0 < rε) :
    let S₁ := max 1 S
    let cT := strongGapDriftConst δ
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ + 1 ≤ n →
      3 ≤ n ∧ 4 * cT ≤ (n : ℝ) ∧
      1 / Real.log (n : ℝ) ≤ rε ^ 2 * (δ ^ 2 / (16 * 8 * 30 * 40 * S₁)) ∧
      cT * (n : ℝ) ^ 9 * (1 - 1 / Real.log (n : ℝ)) ^ ⌊(Real.log (n : ℝ)) ^ 3⌋₊ ≤
        (n : ℝ) ^ (-7 : ℝ) ∧
      160 * (Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) ^ (1 / 2 : ℝ) ∧
      8 * (Real.log (n : ℝ)) ^ 3 + 6 ≤ (n : ℝ) := by
  intro S₁ cT
  have hS₁ : 1 ≤ S₁ := le_max_left 1 S
  have hc_pos : 0 < cT := strongGapDriftConst_pos hδ0 hδ1
  let c₁ : ℝ := rε ^ 2 * (δ ^ 2 / (16 * 8 * 30 * 40 * S₁))
  have hc₁ : 0 < c₁ := by positivity
  rcases exists_nat_const_mul_log_cube_add_le (by norm_num : (0 : ℝ) ≤ 8)
    (by norm_num : (0 : ℝ) ≤ 6) with ⟨N₆, _, hN₆⟩
  let N₀ : ℕ := max 3 (max ⌈4 * cT⌉₊ (max ⌈Real.exp c₁⁻¹⌉₊
    (max ⌈Real.exp (max 17 (Real.log cT + 1))⌉₊ (max ⌈(160 * 24 ^ 6 : ℝ) ^ 4⌉₊ N₆))))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hN : N₀ ≤ n := by omega
  simp only [N₀, max_le_iff] at hN
  rcases hN with ⟨hn3, hNc, hNc1, hNdrop, hN160, hN6⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1_lt_log : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans h1_lt_log
  have h4c : 4 * cT ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNc)
  have hinv_c1 : c₁⁻¹ ≤ Real.log (n : ℝ) := Real.log_exp c₁⁻¹ ▸
    Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans (Nat.cast_le.mpr hNc1))
  have hlog_c1 : 1 / Real.log (n : ℝ) ≤ c₁ := by
    rw [one_div, ← inv_inv c₁]; exact inv_anti₀ (inv_pos.mpr hc₁) hinv_c1
  have hlg_drop : max 17 (Real.log cT + 1) ≤ Real.log (n : ℝ) :=
    Real.log_exp (max 17 (Real.log cT + 1)) ▸
      Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans (Nat.cast_le.mpr hNdrop))
  have hdrop : cT * (n : ℝ) ^ 9 * (1 - 1 / Real.log (n : ℝ)) ^ ⌊(Real.log (n : ℝ)) ^ 3⌋₊ ≤
      (n : ℝ) ^ (-7 : ℝ) := by
    set L : ℕ := ⌊(Real.log (n : ℝ)) ^ 3⌋₊; set lg : ℝ := Real.log (n : ℝ)
    have h1_sub : 0 ≤ 1 - 1 / lg := sub_nonneg.mpr (div_le_one_of_le₀ h1_lt_log.le hlog_pos.le)
    have hexp_1 : (1 - 1 / lg) ^ L ≤ Real.exp (-(L : ℝ) / lg) :=
      (pow_le_pow_left₀ h1_sub (show 1 - 1 / lg ≤ Real.exp (-(1 / lg)) by
        linarith [Real.add_one_le_exp (-(1 / lg))]) L).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hL_ge : lg ^ 3 - 1 ≤ (L : ℝ) := by linarith [Nat.lt_floor_add_one (lg ^ 3)]
    have hexp_arg : -(L : ℝ) / lg ≤ -lg ^ 2 + 1 := by
      have h1 : -(L : ℝ) / lg ≤ -lg ^ 2 + 1 / lg :=
        (div_le_div_of_nonneg_right (by linarith : -(L : ℝ) ≤ -lg ^ 3 + 1)
          hlog_pos.le).trans_eq (by field_simp [hlog_pos.ne'])
      linarith [div_le_one_of_le₀ h1_lt_log.le hlog_pos.le]
    have hquad : 16 * lg + (Real.log cT + 1) ≤ lg ^ 2 := by
      nlinarith [(le_max_left 17 _).trans hlg_drop, (le_max_right 17 _).trans hlg_drop]
    have hcn9 : cT * (n : ℝ) ^ 9 = Real.exp (Real.log cT + 9 * lg) := by
      rw [Real.exp_add, Real.exp_log hc_pos,
        show (9 : ℝ) * lg = ((9 : ℕ) : ℝ) * lg by norm_num, Real.exp_nat_mul, Real.exp_log hn_pos]
    calc cT * (n : ℝ) ^ 9 * (1 - 1 / lg) ^ L
        ≤ cT * (n : ℝ) ^ 9 * Real.exp (-(L : ℝ) / lg) :=
          mul_le_mul_of_nonneg_left hexp_1 (by positivity)
      _ ≤ cT * (n : ℝ) ^ 9 * Real.exp (-lg ^ 2 + 1) := by gcongr
      _ ≤ (n : ℝ) ^ (-7 : ℝ) := by
          rw [hcn9, Real.rpow_def_of_pos hn_pos, mul_comm _ lg, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
  have h160 : 160 * (Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (Real.log (n : ℝ) / 24) ^ 6 ≤ (Real.exp (Real.log (n : ℝ) / 24)) ^ 6 :=
      pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (Real.log (n : ℝ) / 24)]) 6
    rw [← Real.exp_nat_mul, show (6 : ℕ) * (Real.log (n : ℝ) / 24) =
      Real.log (n : ℝ) * (1 / 4 : ℝ) by push_cast; ring, ← Real.rpow_def_of_pos hn_pos,
      div_pow] at h1
    have hlog6 : (Real.log (n : ℝ)) ^ 6 ≤ 24 ^ 6 * (n : ℝ) ^ (1 / 4 : ℝ) :=
      ((div_le_iff₀ (by norm_num)).mp h1).trans_eq (mul_comm _ _)
    have hn14 : 160 * 24 ^ 6 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hrp := Real.rpow_le_rpow (by positivity)
        ((Nat.le_ceil ((160 * 24 ^ 6 : ℝ) ^ 4)).trans (Nat.cast_le.mpr hN160))
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hrp
    calc 160 * (Real.log (n : ℝ)) ^ 6 ≤ (160 * 24 ^ 6) * (n : ℝ) ^ (1 / 4 : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left hlog6 (by norm_num : (0 : ℝ) ≤ 160)]
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by gcongr
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  exact ⟨hn3, h4c, hlog_c1, hdrop, h160, hN₆ n (by omega)⟩

/-! ### 2. Recovery (`lem_batched_gamma_1_poly_n_implies_gamma_2_linear_whp`) -/

private lemma recovery_killed_integral_le {n b : ℕ} (hn : 3 ≤ n)
    (hb : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ)) {μ : Measure ℝ} {ζ S δ rε rC : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrε0 : 0 < rε) (hrε1 : rε ≤ 1) (hrC0 : 0 < rC) (hrC1 : rC ≤ 1)
    (hlog : 1 / Real.log (n : ℝ) ≤ rε ^ 2 * (δ ^ 2 / (16 * 8 * 30 * 40 * S)))
    {policy p_base : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hp_base : ∀ k ω, IsProbVec (p_base k ω))
    (hC1 : ∀ k ω, SatisfiesC1 (p_base k ω) δ
      (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hC3 : ∀ k ω, SatisfiesC3 (policy k ω)
      (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))))
    (hlin : ∀ (k : ℕ) (ω : AllocTraj) (f : Fin n → ℝ),
      (∀ i j : Fin n, batchSortedLoad (by omega) b policy k ω i =
        batchSortedLoad (by omega) b policy k ω j → f i = f j) →
      (∑ i : Fin n, f i * policy k ω i) = ∑ i : Fin n, f i * p_base k ω i)
    (k₀ j : ℕ) :
    let γ₂ := rε * gamma2Param δ S n b
    let cT := strongGapDriftConst δ
    let E₀ := {ω : AllocTraj |
      gammaPotential γ₂ (batchSortedLoad (by omega) b policy k₀ ω) ≤ cT * (n : ℝ) ^ 9}
    let A : ℕ → Set AllocTraj := fun r ↦ ⋂ s ∈ Finset.Icc 0 r, {ω : AllocTraj |
      cT * (n : ℝ) < gammaPotential γ₂ (batchSortedLoad (by omega) b policy (k₀ + s) ω)}
    (∫ ω, (E₀ ∩ A j).indicator
      (fun ω ↦ gammaPotential γ₂ (batchSortedLoad (by omega) b policy (k₀ + j) ω)) ω
      ∂allocMeasure μ) ≤ (cT * (n : ℝ) ^ 9) * (1 - 1 / Real.log (n : ℝ)) ^ j := by
  intro γ₂ cT E₀ A
  have : IsProbabilityMeasure μ := hμ.1.1; have hn2 : 2 ≤ n := by omega
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (1 / ζ)).trans hμ.2.1)
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hn)
  have h1_sub : 0 ≤ 1 - 1 / Real.log (n : ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (one_lt_log_of_three_le hn).le hlog_pos.le)
  have hb_pos : 0 < b := batching_hb_pos hn2 hb
  have hγ₂_pos : 0 < γ₂ := mul_pos hrε0 (gamma2Param_pos hδ0 hS0 hn2 hb_pos)
  have hγ₂_lt : γ₂ < min (ζ / 2) 1 := (mul_le_of_le_one_left
    (gamma2Param_pos hδ0 hS0 hn2 hb_pos).le hrε1).trans_lt
    (gamma2Param_lt_min_half_zeta_one hμ hδ0 hδ1 hn2 hb)
  have hInt : ∀ m : ℕ, Integrable (fun ω ↦
      gammaPotential γ₂ (batchSortedLoad (by omega) b policy m ω)) (allocMeasure μ) := fun m ↦
    integrable_gammaPotential_batchSortedLoad_of_isFiniteMgfDist (by omega) hμ hpol hγ₂_pos hγ₂_lt m
  have hmeas_E₀ : MeasurableSet[allocFiltration (k₀ * b)] E₀ :=
    ((measurable_gammaPotential γ₂).comp (measurable_batchSortedLoad (by omega) b hpol.1 k₀))
      measurableSet_Iic
  have hmeas_B : ∀ r : ℕ, MeasurableSet[allocFiltration ((k₀ + r) * b)] (E₀ ∩ A r) := fun r ↦
    (allocFiltration.mono (Nat.mul_le_mul_right b (Nat.le_add_right k₀ r)) _ hmeas_E₀).inter
      (Finset.measurableSet_biInter _ fun s hs ↦ allocFiltration.mono
        (Nat.mul_le_mul_right b (Nat.add_le_add_left (Finset.mem_Icc.mp hs).2 k₀)) _
        (((measurable_gammaPotential γ₂).comp (measurable_batchSortedLoad (by omega) b hpol.1
          (k₀ + s))) measurableSet_Ioi))
  induction j with
  | zero =>
    have hpt : ∀ ω : AllocTraj, (E₀ ∩ A 0).indicator (fun ω ↦ gammaPotential γ₂
        (batchSortedLoad (by omega) b policy (k₀ + 0) ω)) ω ≤ cT * (n : ℝ) ^ 9 := fun ω ↦ by
      by_cases hmem : ω ∈ E₀ ∩ A 0
      · rw [Set.indicator_of_mem hmem]; exact hmem.1
      · rw [Set.indicator_of_notMem hmem]
        exact mul_nonneg (strongGapDriftConst_pos hδ0 hδ1).le (by positivity)
    simpa only [integral_const, probReal_univ, one_smul, pow_zero, mul_one] using
      integral_mono ((hInt (k₀ + 0)).indicator (allocFiltration.le _ _ (hmeas_B 0)))
        (integrable_const (cT * (n : ℝ) ^ 9)) hpt
  | succ j ih =>
    have hsub : E₀ ∩ A (j + 1) ⊆ E₀ ∩ A j := fun ω ⟨hE, hA⟩ ↦ ⟨hE, Set.mem_biInter fun s hs ↦
      Set.mem_iInter₂.mp hA s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
        (Finset.mem_Icc.mp hs).2.trans (Nat.le_succ j)⟩)⟩
    have hpt : ∀ ω : AllocTraj, (E₀ ∩ A (j + 1)).indicator (fun ω ↦ gammaPotential γ₂
          (batchSortedLoad (by omega) b policy (k₀ + (j + 1)) ω)) ω ≤
        (E₀ ∩ A j).indicator (fun ω ↦ gammaPotential γ₂
          (batchSortedLoad (by omega) b policy (k₀ + j + 1) ω)) ω := fun ω ↦ by
      by_cases h1 : ω ∈ E₀ ∩ A (j + 1)
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hsub h1)]; rfl
      · rw [Set.indicator_of_notMem h1]
        exact Set.indicator_nonneg (fun _ _ ↦ gammaPotential_nonneg _ _) ω
    have hBj : MeasurableSet (E₀ ∩ A j) := allocFiltration.le _ _ (hmeas_B j)
    have hBj1 : MeasurableSet (E₀ ∩ A (j + 1)) := allocFiltration.le _ _ (hmeas_B (j + 1))
    have hce := condExp_gamma2_le_of_ge_explicit_scaled hn2 hb hμ hδ0 hδ1 hrε0 hrε1 hrC0 hrC1
      hlog hpol hp_base hC1 hC3 hlin (k₀ + j)
    have hae_res : ∀ᵐ ω ∂((allocMeasure μ).restrict (E₀ ∩ A j)),
        (allocMeasure μ)[fun ω' ↦ gammaPotential γ₂
            (batchSortedLoad (by omega) b policy (k₀ + j + 1) ω') |
          allocFiltration ((k₀ + j) * b)] ω ≤
          gammaPotential γ₂ (batchSortedLoad (by omega) b policy (k₀ + j) ω) *
            (1 - 1 / Real.log (n : ℝ)) := by
      filter_upwards [ae_restrict_of_ae hce, ae_restrict_mem hBj] with ω hω hmem
      exact hω (Set.mem_iInter₂.mp hmem.2 j (Finset.mem_Icc.mpr ⟨Nat.zero_le j, le_rfl⟩)).le
    calc _ ≤ ∫ ω, (E₀ ∩ A j).indicator (fun ω ↦ gammaPotential γ₂
            (batchSortedLoad (by omega) b policy (k₀ + j + 1) ω)) ω ∂allocMeasure μ :=
          integral_mono ((hInt _).indicator hBj1) ((hInt _).indicator hBj) hpt
      _ = ∫ ω in E₀ ∩ A j, gammaPotential γ₂
            (batchSortedLoad (by omega) b policy (k₀ + j + 1) ω) ∂allocMeasure μ :=
          integral_indicator hBj
      _ = ∫ ω in E₀ ∩ A j, (allocMeasure μ)[fun ω' ↦ gammaPotential γ₂
            (batchSortedLoad (by omega) b policy (k₀ + j + 1) ω') |
          allocFiltration ((k₀ + j) * b)] ω ∂allocMeasure μ :=
          (setIntegral_condExp (allocFiltration.le ((k₀ + j) * b)) (hInt _) (hmeas_B j)).symm
      _ ≤ ∫ ω in E₀ ∩ A j, gammaPotential γ₂ (batchSortedLoad (by omega) b policy (k₀ + j) ω) *
            (1 - 1 / Real.log (n : ℝ)) ∂allocMeasure μ :=
          integral_mono_ae integrable_condExp.restrict
            ((hInt (k₀ + j)).mul_const _).restrict hae_res
      _ = (1 - 1 / Real.log (n : ℝ)) * ∫ ω, (E₀ ∩ A j).indicator (fun ω ↦ gammaPotential γ₂
            (batchSortedLoad (by omega) b policy (k₀ + j) ω)) ω ∂allocMeasure μ := by
          rw [integral_mul_const, mul_comm, integral_indicator hBj]
      _ ≤ (1 - 1 / Real.log (n : ℝ)) * ((cT * (n : ℝ) ^ 9) * (1 - 1 / Real.log (n : ℝ)) ^ j) :=
          mul_le_mul_of_nonneg_left ih h1_sub
      _ = (cT * (n : ℝ) ^ 9) * (1 - 1 / Real.log (n : ℝ)) ^ (j + 1) := by rw [pow_succ]; ring

/-- Scaled and tie-breaking recovery bound: within any window of `⌊log^3 n⌋₊ + 1` consecutive
batches starting at `k₀`, `Γ₂` drops to at most `strongGapDriftConst δ * n` with probability at
least `1 - 2 * n^{-8}`. -/
theorem lem_batched_gamma_1_poly_n_implies_gamma_2_linear_whp_scaled
    {δ S rε rC : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrε0 : 0 < rε) (hrε1 : rε ≤ 1) (hrC0 : 0 < rC) (hrC1 : rC ≤ 1) :
    ∃ N₀ : ℕ, ∀ {n b : ℕ} {μ : Measure ℝ} {ζ : ℝ} (hn : N₀ + 1 ≤ n),
      2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) →
      IsFiniteMgfDist μ ζ S →
      ∀ {policy p_base : ℕ → AllocTraj → Fin n → ℝ},
        IsAdaptiveBatchPolicy b policy →
        (∀ k ω, IsProbVec (p_base k ω)) →
        (∀ k ω, SatisfiesC1 (p_base k ω) δ
          (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
        (∀ k ω, SatisfiesC3 (policy k ω)
          (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
        (∀ (k : ℕ) (ω : AllocTraj) (f : Fin n → ℝ),
          (∀ i j : Fin n, batchSortedLoad (by omega) b policy k ω i =
            batchSortedLoad (by omega) b policy k ω j → f i = f j) →
          (∑ i : Fin n, f i * policy k ω i) = ∑ i : Fin n, f i * p_base k ω i) →
        ∀ k₀ : ℕ,
        1 - 2 * (n : ℝ) ^ (-8 : ℝ) ≤
          (allocMeasure μ).real (⋃ s ∈ Finset.Icc 0 ⌊(Real.log (n : ℝ)) ^ 3⌋₊,
            {ω : AllocTraj | gammaPotential (rε * gamma2Param δ S n b)
              (batchSortedLoad (by omega) b policy (k₀ + s) ω) ≤
                strongGapDriftConst δ * (n : ℝ)}) := by
  rcases strongGap1B_threshold (S := S) hδ0 hδ1 hrε0 with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun {n b μ ζ} hn hb hμ policy p_base hpol hp_base hC1 hC3 hlin k₀ ↦ ?_⟩
  have : IsProbabilityMeasure μ := hμ.1.1
  have hS1 := (le_max_left 1 (1 / ζ)).trans hμ.2.1; have hS0 := zero_lt_one.trans_le hS1
  rcases hN₀ n hn with ⟨hn3, _, hlog1, hdrop, _, _⟩; rw [max_eq_right hS1] at hlog1
  have hn2 : 2 ≤ n := Nat.le_of_succ_le hn3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hb_pos : 0 < b := batching_hb_pos hn2 hb
  set γ₂ : ℝ := rε * gamma2Param δ S n b; set cT : ℝ := strongGapDriftConst δ
  have hc_pos : 0 < cT := strongGapDriftConst_pos hδ0 hδ1
  set L : ℕ := ⌊(Real.log (n : ℝ)) ^ 3⌋₊
  set E₀ : Set AllocTraj := {ω | gammaPotential γ₂ (batchSortedLoad (by omega) b policy k₀ ω) ≤
    cT * (n : ℝ) ^ 9}
  set A : Set AllocTraj := ⋂ s ∈ Finset.Icc 0 L, {ω |
    cT * (n : ℝ) < gammaPotential γ₂ (batchSortedLoad (by omega) b policy (k₀ + s) ω)}
  set Ghat : AllocTraj → ℝ := (E₀ ∩ A).indicator fun ω ↦
    gammaPotential γ₂ (batchSortedLoad (by omega) b policy (k₀ + L) ω)
  have hγ₂_pos : 0 < γ₂ := mul_pos hrε0 (gamma2Param_pos hδ0 hS0 hn2 hb_pos)
  have hγ₂_lt : γ₂ < min (ζ / 2) 1 := (mul_le_of_le_one_left
    (gamma2Param_pos hδ0 hS0 hn2 hb_pos).le hrε1).trans_lt
    (gamma2Param_lt_min_half_zeta_one hμ hδ0 hδ1 hn2 hb)
  have hInt : ∀ m, Integrable (fun ω ↦ gammaPotential γ₂
      (batchSortedLoad (by omega) b policy m ω)) (allocMeasure μ) := fun m ↦
    integrable_gammaPotential_batchSortedLoad_of_isFiniteMgfDist (by omega) hμ hpol hγ₂_pos hγ₂_lt m
  have hmeas_E₀ : MeasurableSet E₀ :=
    ((measurable_gammaPotential γ₂).comp ((measurable_batchSortedLoad (by omega) b hpol.1 k₀).mono
      (allocFiltration.le _) le_rfl)) measurableSet_Iic
  have hmeas_A : MeasurableSet A := Finset.measurableSet_biInter _ fun s _ ↦
    ((measurable_gammaPotential γ₂).comp ((measurable_batchSortedLoad (by omega) b hpol.1
      (k₀ + s)).mono (allocFiltration.le _) le_rfl)) measurableSet_Ioi
  have hE₀c : (allocMeasure μ).real E₀ᶜ ≤ (n : ℝ) ^ (-8 : ℝ) := by
    have hT_pos : 0 < cT * (n : ℝ) ^ 9 := by positivity
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ gammaPotential_nonneg _ _) (hInt k₀) (cT * (n : ℝ) ^ 9)
    have hexp := gamma2_expectation_le_scaled hn2 hb hμ hδ0 hδ1 hrε0 hrε1 hrC0 hrC1 hpol
      hp_base hC1 hC3 hlin k₀
    have hsub : E₀ᶜ ⊆ {ω | cT * (n : ℝ) ^ 9 ≤
        gammaPotential γ₂ (batchSortedLoad (by omega) b policy k₀ ω)} := fun ω hω ↦ by
      simp only [E₀, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω; exact hω.le
    have h1 : (cT * (n : ℝ) ^ 9) * (allocMeasure μ).real E₀ᶜ ≤ cT * (n : ℝ) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) hT_pos.le).trans
        (hmk.trans (hexp.trans (by linarith [show 0 ≤ cT * (n : ℝ) by positivity])))
    have hid : (cT * (n : ℝ) ^ 9) * (n : ℝ) ^ (-8 : ℝ) = cT * (n : ℝ) := by
      rw [rpow_neg_eq' hn_pos.le 8 8]; field_simp [hn_pos.ne']
    exact le_of_mul_le_mul_left (h1.trans_eq hid.symm) hT_pos
  have hEA : (allocMeasure μ).real (E₀ ∩ A) ≤ (n : ℝ) ^ (-8 : ℝ) := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω ↦
      Set.indicator_nonneg (fun _ _ ↦ gammaPotential_nonneg _ _) ω)
      ((hInt (k₀ + L)).indicator (hmeas_E₀.inter hmeas_A)) (n : ℝ)
    have hint_le := (recovery_killed_integral_le hn3 hb hμ hδ0 hδ1 hrε0 hrε1 hrC0 hrC1 hlog1
      hpol hp_base hC1 hC3 hlin k₀ L).trans hdrop
    have hsub : E₀ ∩ A ⊆ {ω | (n : ℝ) ≤ Ghat ω} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Ghat, Set.indicator_of_mem hω]
      linarith [two_mul_le_gammaPotential γ₂ (batchSortedLoad (by omega) b policy (k₀ + L) ω)]
    have h1 : (n : ℝ) * (allocMeasure μ).real (E₀ ∩ A) ≤ (n : ℝ) ^ (-7 : ℝ) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _))
        hn_pos.le).trans (hmk.trans hint_le)
    have hid : (n : ℝ) * (n : ℝ) ^ (-8 : ℝ) = (n : ℝ) ^ (-7 : ℝ) := by
      rw [rpow_neg_eq' hn_pos.le 8 8, rpow_neg_eq' hn_pos.le 7 7]; field_simp [hn_pos.ne']
    exact le_of_mul_le_mul_left (h1.trans_eq hid.symm) hn_pos
  have hA_le : (allocMeasure μ).real A ≤ 2 * (n : ℝ) ^ (-8 : ℝ) :=
    (measureReal_mono (fun ω hω ↦ by
        by_cases h : ω ∈ E₀ <;> [exact Or.inr ⟨h, hω⟩; exact Or.inl h] :
      A ⊆ E₀ᶜ ∪ (E₀ ∩ A)) (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (by linarith))
  have hcompl := probReal_compl_eq_one_sub (μ := allocMeasure μ) hmeas_A
  have hAc : Aᶜ = ⋃ s ∈ Finset.Icc 0 L, {ω : AllocTraj | gammaPotential γ₂
      (batchSortedLoad (by omega) b policy (k₀ + s) ω) ≤ cT * (n : ℝ)} := by
    ext ω
    simp only [A, Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq,
      exists_prop, not_forall, not_lt]
  rw [hAc] at hcompl; linarith

/-- Recovery bound for `Γ₂`: within any window of `⌊log^3 n⌋₊ + 1` consecutive batches starting at
`k₀`, `Γ₂` drops to at most `strongGapDriftConst δ * n` with probability at least
`1 - 2 * n^{-8}`. -/
theorem lem_batched_gamma_1_poly_n_implies_gamma_2_linear_whp
    {δ S : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N₀ : ℕ, ∀ {n b : ℕ} {μ : Measure ℝ} {ζ : ℝ} (hn : N₀ + 1 ≤ n),
      2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) →
      IsFiniteMgfDist μ ζ S →
      ∀ {policy : ℕ → AllocTraj → Fin n → ℝ},
        IsAdaptiveBatchPolicy b policy →
        (∀ k ω, SatisfiesC1 (policy k ω) δ
          (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
        (∀ k ω, SatisfiesC3 (policy k ω)
          (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
        ∀ k₀ : ℕ,
        1 - 2 * (n : ℝ) ^ (-8 : ℝ) ≤
          (allocMeasure μ).real (⋃ s ∈ Finset.Icc 0 ⌊(Real.log (n : ℝ)) ^ 3⌋₊,
            {ω : AllocTraj | gammaPotential (gamma2Param δ S n b)
              (batchSortedLoad (by omega) b policy (k₀ + s) ω) ≤
                strongGapDriftConst δ * (n : ℝ)}) := by
  rcases lem_batched_gamma_1_poly_n_implies_gamma_2_linear_whp_scaled (S := S) hδ0 hδ1
    zero_lt_one le_rfl zero_lt_one le_rfl with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun hn hb hμ policy hpol hC1 hC3 k₀ ↦ ?_⟩
  simpa only [one_mul] using hN₀ hn hb hμ hpol hpol.2
    (fun k ω ↦ by simpa only [one_mul] using hC1 k ω)
    (fun k ω ↦ by simpa only [one_mul] using hC3 k ω)
    (fun _ _ _ _ ↦ rfl) k₀

/-! ### 3. Single-Batch Kutin Concentration (`batchMeasure_gamma2_gt_le_scaled`) -/

private def clampW (W w : ℝ) : ℝ := min (max w 0) W

private lemma clampW_mem {W w : ℝ} (hW : 0 ≤ W) : 0 ≤ clampW W w ∧ clampW W w ≤ W :=
  ⟨le_min (le_max_right _ _) hW, min_le_right _ _⟩

private lemma clampW_eq_self {W w : ℝ} (hw0 : 0 ≤ w) (hwW : w ≤ W) : clampW W w = w := by
  simp [clampW, max_eq_left hw0, min_eq_left hwW]

private lemma measurable_clampW (W : ℝ) : Measurable (clampW W) :=
  ((continuous_id.max continuous_const).min continuous_const).measurable

private lemma measurable_batchRawUpdate_z {n b : ℕ} (hn : 0 < n) (y₀ p_act : Fin n → ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) (r : ℕ) :
    Measurable (fun z : Fin b → BatchStepSpace ↦ batchRawUpdate y₀
      (fun l ↦ sampleBin hn p_act (z l).1) (fun l ↦ f (z l).2) r) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  rw [show (fun z : Fin b → BatchStepSpace ↦ batchRawUpdate y₀
      (fun l ↦ sampleBin hn p_act (z l).1) (fun l ↦ f (z l).2) r i) =
      fun z ↦ y₀ i + ∑ l ∈ Finset.univ.filter (fun l : Fin b ↦ (l : ℕ) < r),
        ((if sampleBin hn p_act (z l).1 = i then f (z l).2 else 0) - f (z l).2 / (n : ℝ)) from
      funext fun z ↦ batchRawUpdate_apply _ _ _ _ _]
  refine measurable_const.add (Finset.measurable_sum _ fun l _ ↦ ?_)
  have hu : Measurable (fun z : Fin b → BatchStepSpace ↦ (z l).1) :=
    measurable_fst.comp (measurable_pi_apply l)
  have hw : Measurable (fun z : Fin b → BatchStepSpace ↦ f (z l).2) :=
    hf.comp (measurable_snd.comp (measurable_pi_apply l))
  exact (Measurable.ite (((measurable_sampleBin hn p_act).comp hu) (measurableSet_singleton i))
    hw measurable_const).sub (hw.div_const _)

/-- Single-batch Kutin concentration bound: starting from `Γ₂(y₀) ≤ strongGapDriftConst δ * n` and
`Γ₁(y₀) ≤ strongGapDriftConst δ * n^{12}`, a single batch exceeds `strongGapDriftConst δ * n` in
`Γ₂` with probability at most `3 * n^{-4}`. -/
theorem batchMeasure_gamma2_gt_le_scaled
    {δ S rε rC : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrε0 : 0 < rε) (hrε1 : rε ≤ 1) (hrC0 : 0 < rC) (hrC1 : rC ≤ 1) :
    ∃ N₀ : ℕ, ∀ {n b : ℕ} {μ : Measure ℝ} {ζ : ℝ} (hn : N₀ + 1 ≤ n),
      2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) → b ≤ n ^ 3 →
      IsFiniteMgfDist μ ζ S →
      ∀ {y₀ p_act p_base : Fin n → ℝ},
        IsSortedNormalized y₀ →
        IsProbVec p_act → IsProbVec p_base →
        SatisfiesC1 p_base δ (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))) →
        SatisfiesC3 p_act (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))) →
        (∀ f : Fin n → ℝ, (∀ i j : Fin n, y₀ i = y₀ j → f i = f j) →
          (∑ i : Fin n, f i * p_act i) = ∑ i : Fin n, f i * p_base i) →
        gammaPotential (rε * gamma2Param δ S n b) y₀ ≤ strongGapDriftConst δ * (n : ℝ) →
        gammaPotential (rε * gamma1Param δ S n b) y₀ ≤ strongGapDriftConst δ * (n : ℝ) ^ 12 →
        (batchMeasure b μ).real {z : Fin b → BatchStepSpace |
          strongGapDriftConst δ * (n : ℝ) <
            gammaPotential (rε * gamma2Param δ S n b)
              (batchSortedUpdate y₀ (fun l ↦ sampleBin (by omega) p_act (z l).1)
                (fun l ↦ (z l).2) b)} ≤
          3 * (n : ℝ) ^ (-4 : ℝ) := by
  rcases strongGap1B_threshold (S := S) hδ0 hδ1 hrε0 with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun {n b μ ζ} hn hb_lo hb_hi hμ y₀ p_act p_base hy₀ hp_act hp_base hC1 hC3
      hlin hy₀_g2 hy₀_g1 ↦ ?_⟩
  have : IsProbabilityMeasure μ := hμ.1.1
  have hS1 := (le_max_left 1 (1 / ζ)).trans hμ.2.1; have hS0 := zero_lt_one.trans_le hS1
  rcases hN₀ n hn with ⟨hn3, hn_c, hlog1, _, h160, _⟩; rw [max_eq_right hS1] at hlog1
  have hn2 : 2 ≤ n := Nat.le_of_succ_le hn3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1_lt_log := one_lt_log_of_three_le hn3; have hlog_pos := zero_lt_one.trans h1_lt_log
  have hb_pos : 0 < b := batching_hb_pos hn2 hb_lo
  have hb_pos_real : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  set S' : ℝ := S / rε
  have hSS' : S ≤ S' := le_div_self hS0.le hrε0 hrε1; have hS'1 : 1 ≤ S' := hS1.trans hSS'
  have hμ' : IsFiniteMgfDist μ ζ S' := isFiniteMgfDist_mono_S hμ hSS'
  have hγ₁_eq : gamma1Param δ S' n b = rε * gamma1Param δ S n b :=
    gamma1Param_div_eq hrε0.ne' hS0.ne' n b
  have hγ₂_eq : gamma2Param δ S' n b = rε * gamma2Param δ S n b :=
    gamma2Param_div_eq hrε0.ne' hS0.ne' n b
  have hC3' : SatisfiesC3 p_act (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))) :=
    satisfiesC3_of_scaled hrC0 hrC1 hC3
  set W : ℝ := weightCapS S' n
  have hW_nn : 0 ≤ W := weightCapS_nonneg (by positivity) (by omega)
  set cT : ℝ := strongGapDriftConst δ; have hc_pos : 0 < cT := strongGapDriftConst_pos hδ0 hδ1
  let U_raw : (Fin b → BatchStepSpace) → ℕ → Fin n → ℝ := fun z r ↦
    batchRawUpdate y₀ (fun l ↦ sampleBin (by omega) p_act (z l).1) (fun l ↦ (z l).2) r
  let U_cl : (Fin b → BatchStepSpace) → ℕ → Fin n → ℝ := fun z r ↦
    batchRawUpdate y₀ (fun l ↦ sampleBin (by omega) p_act (z l).1) (fun l ↦ clampW W (z l).2) r
  let W_ok : Set (Fin b → BatchStepSpace) := {z | ∀ l : Fin b, 0 ≤ (z l).2 ∧ (z l).2 ≤ W}
  let G_z : Set (Fin b → BatchStepSpace) := W_ok ∩ {z | ∀ r ∈ Finset.range (b + 1),
    gammaPotential (gamma1Param δ S' n b) (U_raw z r) ≤ cT * (n : ℝ) ^ 26}
  let B_z : Set (Fin b → BatchStepSpace) := G_zᶜ
  let G_tilde : Set (Fin b → BatchStepSpace) := {z | ∀ r ∈ Finset.range (b + 1),
    gammaPotential (gamma1Param δ S' n b) (U_cl z r) ≤ 4 * cT * (n : ℝ) ^ 26}
  let X : (Fin b → BatchStepSpace) → ℝ := G_tilde.indicator fun z ↦
    gammaPotential (gamma2Param δ S' n b) (U_cl z b)
  have hU_raw_m : ∀ r, Measurable (fun z ↦ U_raw z r) :=
    measurable_batchRawUpdate_z (by omega) y₀ p_act id measurable_id
  have hU_cl_m : ∀ r, Measurable (fun z ↦ U_cl z r) :=
    measurable_batchRawUpdate_z (by omega) y₀ p_act (clampW W) (measurable_clampW W)
  have hW_ok_m : MeasurableSet W_ok := by
    rw [show W_ok = ⋂ l : Fin b, (fun z : Fin b → BatchStepSpace ↦ (z l).2) ⁻¹' Set.Icc 0 W by
      ext z; simp [W_ok]]
    exact MeasurableSet.iInter fun l ↦
      (measurable_snd.comp (measurable_pi_apply l)) measurableSet_Icc
  have hG_z_m : MeasurableSet G_z := by
    rw [show G_z = W_ok ∩ ⋂ r ∈ Finset.range (b + 1), {z |
        gammaPotential (gamma1Param δ S' n b) (U_raw z r) ≤ cT * (n : ℝ) ^ 26} by ext z; simp [G_z]]
    exact hW_ok_m.inter <| Finset.measurableSet_biInter _ fun r _ ↦
      ((measurable_gammaPotential _).comp (hU_raw_m r)) measurableSet_Iic
  have hG_tilde_m : MeasurableSet G_tilde := by
    rw [show G_tilde = ⋂ r ∈ Finset.range (b + 1), {z |
        gammaPotential (gamma1Param δ S' n b) (U_cl z r) ≤ 4 * cT * (n : ℝ) ^ 26} by
      ext z; simp [G_tilde]]
    exact Finset.measurableSet_biInter _ fun r _ ↦
      ((measurable_gammaPotential _).comp (hU_cl_m r)) measurableSet_Iic
  have hX_m : Measurable X := ((measurable_gammaPotential _).comp (hU_cl_m b)).indicator hG_tilde_m
  have hW_bad : (batchMeasure b μ).real W_okᶜ ≤ 2 * (n : ℝ) ^ (-11 : ℝ) := by
    rw [show W_okᶜ = {z : Fin b → BatchStepSpace | ∃ l : Fin b, (z l).2 < 0 ∨ W < (z l).2} by
      ext z; simp only [W_ok, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and_or, not_le]]
    exact batchMeasure_real_exists_weight_bad_le hn2 hb_hi hμ'
  have hB_z_le : (batchMeasure b μ).real B_z ≤ 4 * (n : ℝ) ^ (-11 : ℝ) := by
    have hg1_bad := batchMeasure_real_exists_gamma1_gt_le hn2 hb_hi hb_lo hμ' hδ0 hδ1
      (y₀ := y₀) (by rwa [hγ₁_eq]) hp_act hC3'
    have hsub : B_z ⊆ W_okᶜ ∪ {z : Fin b → BatchStepSpace | ∃ r ≤ b, cT * (n : ℝ) ^ 26 <
        gammaPotential (gamma1Param δ S' n b) (U_raw z r)} := fun z hz ↦ by
      by_cases hw : z ∈ W_ok
      · right; simp only [Set.mem_ofPred_eq]; by_contra! hall
        exact hz ⟨hw, fun r hr ↦ hall r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))⟩
      · exact Or.inl hw
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (by linarith))
  have hX_bounds : ∀ z, 0 ≤ X z ∧ X z ≤ (n : ℝ) ^ (5 / 4 : ℝ) := fun z ↦ by
    by_cases hz : z ∈ G_tilde
    · simp only [X, Set.indicator_of_mem hz]
      exact ⟨gammaPotential_nonneg _ _, gammaPotential_gamma2_le_of_gamma1_le hδ0 hδ1 hS'1 hn_c
        hb_lo (hz b (Finset.mem_range.mpr (Nat.lt_succ_self b)))⟩
    · simp only [X, Set.indicator_of_notMem hz]; exact ⟨le_rfl, by positivity⟩
  have hX_all : ∀ (k : Fin b) (z z' : Fin b → BatchStepSpace),
      (∀ j, j ≠ k → z j = z' j) → |X z - X z'| ≤ (n : ℝ) ^ (5 / 4 : ℝ) := fun _ z z' _ ↦
    abs_le.mpr ⟨by linarith [(hX_bounds z).1, (hX_bounds z').2],
      by linarith [(hX_bounds z).2, (hX_bounds z').1]⟩
  have hU_cl_eq_raw : ∀ z ∈ W_ok, ∀ r, U_cl z r = U_raw z r := fun z hz r ↦ by
    ext i; dsimp only [U_cl, U_raw]; congr 2; ext l; exact clampW_eq_self (hz l).1 (hz l).2
  have hG_sub_tilde : ∀ z ∈ G_z, z ∈ G_tilde := fun z hz r hr ↦ by
    rw [hU_cl_eq_raw z hz.1 r]; linarith [hz.2 r hr, show 0 ≤ cT * (n : ℝ) ^ 26 by positivity]
  have hX_good : ∀ (k : Fin b) (z z' : Fin b → BatchStepSpace),
      (∀ j, j ≠ k → z j = z' j) → z ∉ B_z →
      |X z - X z'| ≤ (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)) :=
    fun k z z' hzz' hnotB ↦ by
      have hz : z ∈ G_z := not_not.mp hnotB
      have hdiff_cl : ∀ r (i : Fin n), |U_cl z' r i - U_cl z r i| ≤
          if i = sampleBin (by omega) p_act (z k).1 ∨ i = sampleBin (by omega) p_act (z' k).1
          then W else W / (n : ℝ) := fun r i ↦
        abs_batchRawUpdate_sub_single_update_le (by omega) y₀
          (fun l ↦ sampleBin (by omega) p_act (z l).1)
          (fun l ↦ sampleBin (by omega) p_act (z' l).1)
          (fun l ↦ clampW W (z l).2) (fun l ↦ clampW W (z' l).2) k
          (fun l hl ↦ by rw [hzz' l hl]) (fun l hl ↦ by rw [hzz' l hl])
          (clampW_mem hW_nn) (clampW_mem hW_nn) r i
      have hz'_tilde : z' ∈ G_tilde := fun r hr ↦ by
        have hstep : ∀ i : Fin n, |U_cl z' r i - U_cl z r i| ≤ W := fun i ↦ (hdiff_cl r i).trans <|
          by split_ifs; exacts [le_rfl, div_le_self hW_nn (by exact_mod_cast (by omega : 1 ≤ n))]
        have h2 := gammaPotential_gamma1_le_two_mul_of_abs_sub_le_weightCapS hδ0 hδ1 hS'1 hn2 hb_lo
          hstep
        have h1 := hz.2 r hr; rw [← hU_cl_eq_raw z hz.1 r] at h1
        linarith [show 0 ≤ cT * (n : ℝ) ^ 26 by positivity]
      simp only [X, Set.indicator_of_mem (hG_sub_tilde z hz), Set.indicator_of_mem hz'_tilde]
      rw [abs_sub_comm]
      exact abs_gammaPotential_gamma2_sub_le_S hδ0 hδ1 hS'1 hn2 hn_c hb_lo
        (sampleBin (by omega) p_act (z k).1) (sampleBin (by omega) p_act (z' k).1)
        (hG_sub_tilde z hz b (Finset.mem_range.mpr (Nat.lt_succ_self b)))
        fun i ↦ (hdiff_cl b i).trans (by
          split_ifs; exacts [le_mul_of_one_le_left hW_nn (by norm_num), le_rfl])
  let F_orig : (Fin b → BatchStepSpace) → ℝ := fun z ↦
    gammaPotential (rε * gamma2Param δ S n b) (batchSortedUpdate y₀
      (fun l ↦ sampleBin (by omega) p_act (z l).1) (fun l ↦ (z l).2) b)
  have hF_orig_eq : ∀ z, F_orig z = gammaPotential (gamma2Param δ S' n b) (U_raw z b) :=
    fun z ↦ by dsimp only [F_orig, U_raw]; rw [hγ₂_eq, gammaPotential_batchSortedUpdate]
  have hF_int : Integrable F_orig (batchMeasure b μ) :=
    (integral_batchMeasure_gamma2_drift_le_scaled hn2 hb_lo hμ hδ0 hδ1 hrε0 hrε1 hrC0 hrC1
      hy₀ hp_act hp_base hC1 hC3 hlin (mul_pos hrε0 (gamma2Param_pos hδ0 hS0 hn2 hb_pos))
      (mul_le_mul_of_nonneg_left (gamma2Param_le_gamma1Param hδ0.le hS0 n b) hrε0.le)).1
  have hF_mean : (∫ z, F_orig z ∂batchMeasure b μ) ≤
      cT * (n : ℝ) - (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
    integral_batchMeasure_gamma2_le_of_le_scaled hn2 hb_lo hμ hδ0 hδ1 hrε0 hrε1 hrC0 hrC1
      hlog1 hy₀ hp_act hp_base hC1 hC3 hlin hy₀_g2
  have hX_int : Integrable X (batchMeasure b μ) :=
    (integrable_const ((n : ℝ) ^ (5 / 4 : ℝ))).mono' hX_m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (hX_bounds z).1]; exact (hX_bounds z).2)
  have hX_pt : ∀ z, X z ≤ F_orig z + W_okᶜ.indicator (fun _ ↦ (n : ℝ) ^ (5 / 4 : ℝ)) z :=
    fun z ↦ by
      by_cases hw : z ∈ W_ok
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hw), add_zero, hF_orig_eq z,
          ← hU_cl_eq_raw z hw b]
        exact Set.indicator_le_self' (fun _ _ ↦ gammaPotential_nonneg _ _) z
      · rw [Set.indicator_of_mem hw]
        linarith [(hX_bounds z).2, show 0 ≤ F_orig z from gammaPotential_nonneg _ _]
  have hW_tail : (n : ℝ) ^ (5 / 4 : ℝ) * (batchMeasure b μ).real W_okᶜ ≤
      (1 / 2 : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
    have h1 : (n : ℝ) ^ (5 / 4 : ℝ) * (batchMeasure b μ).real W_okᶜ ≤ 2 * (n : ℝ) ^ (-9 : ℝ) :=
      (mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        (by norm_num : (5 / 4 : ℝ) ≤ 2)) hW_bad measureReal_nonneg (by positivity)).trans_eq
        (by rw [mul_left_comm, ← Real.rpow_add hn_pos]; norm_num)
    have h4log : 4 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 10 := by
      have : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hlog_pos.le
        (by linarith [Real.log_le_sub_one_of_pos hn_pos]) 2
      have : (4 : ℝ) ≤ (n : ℝ) ^ 8 := (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 8).trans
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn2) 8)
      nlinarith [sq_nonneg (n : ℝ)]
    refine h1.trans ?_
    rw [rpow_neg_eq' hn_pos.le 9 9, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hlog_pos)]
    calc 2 * ((n : ℝ) ^ 9)⁻¹ * (Real.log (n : ℝ)) ^ 2
        = (4 * (Real.log (n : ℝ)) ^ 2) / (2 * (n : ℝ) ^ 9) := by
          field_simp [pow_ne_zero 9 hn_pos.ne']; ring
      _ ≤ (n : ℝ) ^ 10 / (2 * (n : ℝ) ^ 9) := div_le_div_of_nonneg_right h4log (by positivity)
      _ = (1 / 2 : ℝ) * (n : ℝ) := by field_simp [pow_ne_zero 9 hn_pos.ne']
  have hX_mean : (∫ z, X z ∂batchMeasure b μ) ≤
      cT * (n : ℝ) - (1 / 2 : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
    have hind_int : Integrable (W_okᶜ.indicator (fun _ ↦ (n : ℝ) ^ (5 / 4 : ℝ)))
        (batchMeasure b μ) :=
      (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hW_ok_m.compl
    have hint_le := (integral_mono hX_int (hF_int.add hind_int) hX_pt).trans_eq
      (integral_add hF_int hind_int)
    rw [integral_indicator hW_ok_m.compl, setIntegral_const, smul_eq_mul, mul_comm] at hint_le
    linarith
  set η₁ : ℝ := (n : ℝ) ^ (5 / 4 : ℝ)
  set η₂ : ℝ := (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))
  set γ_k : Fin b → ℝ := fun _ ↦ 1 / (b : ℝ)
  set t_val : ℝ := (1 / 2 : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)
  have hkutin : (batchMeasure b μ).real {z | (∫ z', X z' ∂batchMeasure b μ) + t_val ≤ X z} ≤
      Real.exp (-t_val ^ 2 / (2 * ∑ k : Fin b, (η₂ + η₁ * γ_k k) ^ 2)) +
        (batchMeasure b μ).real B_z * ∑ k : Fin b, (1 / γ_k k) := by
    rw [batchMeasure_def] at hX_int ⊢
    exact kutin_3_3 (fun _ : Fin b ↦ allocStepMeasure μ) hX_m
      ⟨hG_z_m.compl, rfl, hX_good, hX_all⟩ (by positivity) (by positivity)
      (by positivity) (fun _ ↦ by positivity)
  have hη₁_le : η₁ * (1 / (b : ℝ)) ≤ η₂ := by
    have hq_le_log : (n : ℝ) / (b : ℝ) ≤ Real.log (n : ℝ) :=
      (div_le_one_of_le₀ (by nlinarith) hb_pos_real.le).trans h1_lt_log.le
    have hsqrt : (n : ℝ) / (b : ℝ) ≤ Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)) :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_left hq_le_log (by positivity))
    rw [show (n : ℝ) ^ (5 / 4 : ℝ) * (1 / (b : ℝ)) = (n : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) / (b : ℝ))
      by rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]; ring]
    exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have hV_le : ∑ k : Fin b, (η₂ + η₁ * γ_k k) ^ 2 ≤
      4 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) := by
    have h12 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have h32 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
      nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; norm_num
    calc ∑ k : Fin b, (η₂ + η₁ * γ_k k) ^ 2
        ≤ ∑ _k : Fin b, (2 * η₂) ^ 2 := Finset.sum_le_sum fun k _ ↦
          pow_le_pow_left₀ (by positivity) (by linarith [hη₁_le]) 2
      _ = (b : ℝ) * (4 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 *
          (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ))) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [η₂]; ring
      _ = 4 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) := by
          rw [Real.sq_sqrt (by positivity), h12]; field_simp [hb_pos_real.ne']; rw [← h32]
  have hexp_le : Real.exp (-t_val ^ 2 / (2 * ∑ k : Fin b, (η₂ + η₁ * γ_k k) ^ 2)) ≤
      (n : ℝ) ^ (-5 : ℝ) := by
    have hV_pos : 0 < ∑ k : Fin b, (η₂ + η₁ * γ_k k) ^ 2 := Finset.sum_pos
      (fun _ _ ↦ pow_pos (by positivity) 2) ⟨⟨0, hb_pos⟩, Finset.mem_univ _⟩
    have hn2s : (n : ℝ) ^ 2 = (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hid : t_val ^ 2 / (2 * (4 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ))) =
        (n : ℝ) ^ (1 / 2 : ℝ) / (32 * (Real.log (n : ℝ)) ^ 5) := by
      have h32 : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      dsimp only [t_val]; rw [mul_pow, div_pow, div_pow, hn2s]; field_simp [hlog_pos.ne', h32]
      ring
    have h1_rhs : 5 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (32 * (Real.log (n : ℝ)) ^ 5) :=
      (le_div_iff₀ (by positivity)).mpr <| (by ring : 5 * Real.log (n : ℝ) *
        (32 * (Real.log (n : ℝ)) ^ 5) = 160 * (Real.log (n : ℝ)) ^ 6).trans_le h160
    have h1 : 5 * Real.log (n : ℝ) ≤ t_val ^ 2 / (2 * ∑ k : Fin b, (η₂ + η₁ * γ_k k) ^ 2) :=
      h1_rhs.trans <| hid ▸ div_le_div_of_nonneg_left (sq_nonneg t_val) (by positivity)
        (mul_le_mul_of_nonneg_left hV_le (by norm_num))
    exact (Real.exp_le_exp.mpr ((neg_div _ _).trans_le (neg_le_neg h1))).trans_eq
      (by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring)
  have hbad_prod : (batchMeasure b μ).real B_z * ∑ k : Fin b, (1 / γ_k k) ≤
      4 * (n : ℝ) ^ (-5 : ℝ) := by
    rw [show ∑ k : Fin b, (1 / γ_k k) = (b : ℝ) ^ 2 by simp [γ_k]; ring]
    have hb_rpow : (b : ℝ) ^ 2 ≤ (n : ℝ) ^ (6 : ℝ) :=
      (pow_le_pow_left₀ hb_pos_real.le
        (by exact_mod_cast hb_hi : (b : ℝ) ≤ (n : ℝ) ^ 3) 2).trans_eq
        (by rw [← pow_mul, ← Real.rpow_natCast]; norm_num)
    exact (mul_le_mul hB_z_le hb_rpow (sq_nonneg _) (by positivity)).trans_eq
      (by rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num)
  have hcov_top : {z : Fin b → BatchStepSpace | cT * (n : ℝ) < F_orig z} ⊆
      B_z ∪ {z | (∫ z', X z' ∂batchMeasure b μ) + t_val ≤ X z} := fun z hz ↦ by
    by_cases hbz : z ∈ B_z
    · exact Or.inl hbz
    · right; have hgz : z ∈ G_z := not_not.mp hbz
      have hX_eq : X z = F_orig z := (Set.indicator_of_mem (hG_sub_tilde z hgz) _).trans <| by
        rw [hU_cl_eq_raw z hgz.1 b, hF_orig_eq z]
      rw [Set.mem_ofPred_eq, hX_eq]; linarith [hX_mean, Set.mem_ofPred_eq.mp hz]
  have htot : (batchMeasure b μ).real {z : Fin b → BatchStepSpace | cT * (n : ℝ) < F_orig z} ≤
      (batchMeasure b μ).real B_z + ((n : ℝ) ^ (-5 : ℝ) + 4 * (n : ℝ) ^ (-5 : ℝ)) :=
    (measureReal_mono hcov_top (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (hkutin.trans (add_le_add hexp_le hbad_prod))))
  have h4n11 : (n : ℝ) ^ (-11 : ℝ) ≤ (n : ℝ) ^ (-5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have h9n5 : 9 * (n : ℝ) ^ (-5 : ℝ) ≤ 3 * (n : ℝ) ^ (-4 : ℝ) := by
    rw [rpow_neg_eq' hn_pos.le 5 5, rpow_neg_eq' hn_pos.le 4 4,
      show 9 * ((n : ℝ) ^ 5)⁻¹ = (9 / (n : ℝ)) * ((n : ℝ) ^ 4)⁻¹ by field_simp [hn_pos.ne']]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hn_pos).mpr <|
      (by norm_num : (9 : ℝ) ≤ 3 * 3).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hn3) (by norm_num))) (by positivity)
  change (batchMeasure b μ).real {z : Fin b → BatchStepSpace | cT * (n : ℝ) < F_orig z} ≤
    3 * (n : ℝ) ^ (-4 : ℝ)
  linarith

/-! ### 4. Lemma 4.2 (`lem_batching_gamma_linear_whp`) and Remark 4.1 (`rem_load_vector_shape`) -/

private lemma measurable_batchSortedUpdate_prod {n b : ℕ} (hn : 0 < n)
    {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol_meas : ∀ j : ℕ, Measurable[allocFiltration (j * b)] (policy j)) (k r : ℕ)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) :
    Measurable[(allocFiltration (k * b)).prod inferInstance]
      (Function.uncurry fun ω (z : Fin b → BatchStepSpace) ↦
        f (batchSortedUpdate (batchSortedLoad hn b policy k ω)
          (fun l : Fin b ↦ sampleBin hn (policy k ω) (z l).1) (fun l : Fin b ↦ (z l).2) r)) := by
  let mF :=
    (allocFiltration (k * b)).prod (inferInstance : MeasurableSpace (Fin b → BatchStepSpace))
  have hfst : Measurable[mF, allocFiltration (k * b)] Prod.fst :=
    @measurable_fst _ _ (allocFiltration (k * b)) _
  have hsnd : Measurable[mF, inferInstance]
      (Prod.snd : AllocTraj × (Fin b → BatchStepSpace) → Fin b → BatchStepSpace) :=
    @measurable_snd _ _ (allocFiltration (k * b)) _
  refine (hf.comp (measurable_sortDesc n)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  rw [show (fun q : AllocTraj × (Fin b → BatchStepSpace) ↦ batchRawUpdate
      (batchSortedLoad hn b policy k q.1)
      (fun l : Fin b ↦ sampleBin hn (policy k q.1) (q.2 l).1) (fun l : Fin b ↦ (q.2 l).2) r i) =
      fun q ↦ batchSortedLoad hn b policy k q.1 i + ∑ l ∈ Finset.univ.filter
        (fun l : Fin b ↦ (l : ℕ) < r), ((if sampleBin hn (policy k q.1) (q.2 l).1 = i
          then (q.2 l).2 else 0) - (q.2 l).2 / (n : ℝ)) from
        funext fun q ↦ batchRawUpdate_apply _ _ _ _ _]
  refine ((measurable_pi_apply i).comp ((measurable_batchSortedLoad hn b hpol_meas k).comp
    hfst)).add (Finset.measurable_sum _ fun l _ ↦ ?_)
  have hpl : Measurable[mF] (fun q ↦ q.2 l) := (measurable_pi_apply l).comp hsnd
  have hbin : Measurable[mF] (fun q ↦ sampleBin hn (policy k q.1) (q.2 l).1) :=
    (measurable_uncurry_sampleBin hn).comp
      (((hpol_meas k).comp hfst).prodMk (measurable_fst.comp hpl))
  have hw : Measurable[mF] (fun q ↦ (q.2 l).2) := measurable_snd.comp hpl
  exact (Measurable.ite (hbin (measurableSet_singleton i)) hw measurable_const).sub (hw.div_const _)

private lemma measureReal_biUnion_Icc_sub_le {μ : Measure AllocTraj} [IsFiniteMeasure μ]
    (k₀ L : ℕ) (S : ℕ → Set AllocTraj) {c : ℝ} (hc : 0 ≤ c)
    (hS : ∀ r ∈ Finset.Icc (k₀ - L) (k₀ + L), μ.real (S r) ≤ c) :
    μ.real (⋃ r ∈ Finset.Icc (k₀ - L) (k₀ + L), S r) ≤ (2 * (L : ℝ) + 1) * c :=
  (measureReal_biUnion_finset_le_sum _ _ _).trans <| (Finset.sum_le_sum hS).trans <| by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : k₀ + L + 1 - (k₀ - L) ≤ 2 * L + 1)) hc

private lemma batching_window_cover (Γ₁ Γ₂ : ℕ → AllocTraj → ℝ) (k₀ L : ℕ) (B₁ B₂ : ℝ) :
    (⋂ j ∈ Finset.Icc 0 L, {ω : AllocTraj | Γ₂ (k₀ + j) ω ≤ B₂})ᶜ ⊆
      (⋃ r ∈ Finset.Icc (k₀ - L) k₀, {ω | Γ₂ r ω ≤ B₂})ᶜ ∪
        ((⋂ r ∈ Finset.Icc (k₀ - L) (k₀ + L), {ω | Γ₁ r ω ≤ B₁})ᶜ ∪
          ⋃ r ∈ Finset.Icc (k₀ - L) (k₀ + L),
            {ω | Γ₂ r ω ≤ B₂ ∧ Γ₁ r ω ≤ B₁ ∧ B₂ < Γ₂ (r + 1) ω}) := by
  intro ω hnot; by_contra hmem
  simp only [Set.mem_union, not_or, Set.notMem_compl_iff] at hmem
  rcases hmem with ⟨hEs, hEg1, hnoBad⟩
  rcases Set.mem_iUnion₂.mp hEs with ⟨r₀, hr₀, hΓr₀⟩
  have hstep : ∀ d : ℕ, r₀ + d ≤ k₀ + L → Γ₂ (r₀ + d) ω ≤ B₂ := fun d ↦ by
    induction d with
    | zero => intro _; simpa only [Nat.add_zero] using Set.mem_ofPred_eq.mp hΓr₀
    | succ d ih =>
      intro hd
      have hr_mem : r₀ + d ∈ Finset.Icc (k₀ - L) (k₀ + L) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr₀).1.trans (Nat.le_add_right r₀ d), by omega⟩
      by_contra! hgt
      exact hnoBad (Set.mem_biUnion hr_mem ⟨ih (by omega), Set.mem_iInter₂.mp hEg1 _ hr_mem, hgt⟩)
  apply hnot; refine Set.mem_biInter fun j hj ↦ ?_
  have hr₀_le : r₀ ≤ k₀ := (Finset.mem_Icc.mp hr₀).2
  have hkj : k₀ + j = r₀ + (k₀ + j - r₀) := by omega
  rw [Set.mem_ofPred_eq, hkj]
  exact hstep (k₀ + j - r₀) (by have := (Finset.mem_Icc.mp hj).2; omega)

private lemma batching_fail_arith {n L : ℕ} (hn_pos : (0 : ℝ) < n) (hn1 : (1 : ℝ) ≤ n)
    (hL_le : (L : ℝ) ≤ (Real.log (n : ℝ)) ^ 3)
    (h8 : 8 * (Real.log (n : ℝ)) ^ 3 + 6 ≤ (n : ℝ)) :
    2 * (n : ℝ) ^ (-8 : ℝ) + (2 * (L : ℝ) + 1) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-11 : ℝ)) +
      (2 * (L : ℝ) + 1) * (3 * (n : ℝ) ^ (-4 : ℝ)) ≤ (n : ℝ) ^ (-3 : ℝ) := by
  have hn84 : (n : ℝ) ^ (-8 : ℝ) ≤ (n : ℝ) ^ (-4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hn114 : (n : ℝ) ^ (-11 : ℝ) ≤ (n : ℝ) ^ (-4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  calc _ ≤ 2 * (n : ℝ) ^ (-4 : ℝ) + (2 * (L : ℝ) + 1) * (n : ℝ) ^ (-4 : ℝ) +
        (2 * (L : ℝ) + 1) * (3 * (n : ℝ) ^ (-4 : ℝ)) := by
        gcongr; linarith [hn114, show 0 ≤ (n : ℝ) ^ (-11 : ℝ) by positivity]
    _ = (8 * (L : ℝ) + 6) * (n : ℝ) ^ (-4 : ℝ) := by ring
    _ ≤ (n : ℝ) * (n : ℝ) ^ (-4 : ℝ) := by gcongr; linarith
    _ = (n : ℝ) ^ (-3 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; norm_num

private lemma batching_badStep_le {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol_meas : ∀ j : ℕ, Measurable[allocFiltration (j * b)] (policy j))
    (γ₁ γ₂ B₁ B₂ α : ℝ) (hα : 0 ≤ α)
    (hKut_step : ∀ (r : ℕ) (ω : AllocTraj),
      gammaPotential γ₂ (batchSortedLoad hn b policy r ω) ≤ B₂ →
      gammaPotential γ₁ (batchSortedLoad hn b policy r ω) ≤ B₁ →
      (batchMeasure b μ).real {z : Fin b → BatchStepSpace |
        B₂ < gammaPotential γ₂ (batchSortedUpdate (batchSortedLoad hn b policy r ω)
          (fun l ↦ sampleBin hn (policy r ω) (z l).1) (fun l ↦ (z l).2) b)} ≤ α) (r : ℕ) :
    (allocMeasure μ).real {ω : AllocTraj |
      gammaPotential γ₂ (batchSortedLoad hn b policy r ω) ≤ B₂ ∧
      gammaPotential γ₁ (batchSortedLoad hn b policy r ω) ≤ B₁ ∧
      B₂ < gammaPotential γ₂ (batchSortedLoad hn b policy (r + 1) ω)} ≤ α := by
  let A_r : Set AllocTraj := {ω | gammaPotential γ₂ (batchSortedLoad hn b policy r ω) ≤ B₂ ∧
    gammaPotential γ₁ (batchSortedLoad hn b policy r ω) ≤ B₁}
  let E_r : Set (AllocTraj × (Fin b → BatchStepSpace)) := {q | B₂ < gammaPotential γ₂
    (batchSortedUpdate (batchSortedLoad hn b policy r q.1)
      (fun l ↦ sampleBin hn (policy r q.1) (q.2 l).1) (fun l ↦ (q.2 l).2) b)}
  have hA_r : MeasurableSet[allocFiltration (r * b)] A_r :=
    (((measurable_gammaPotential γ₂).comp (measurable_batchSortedLoad hn b hpol_meas r))
      measurableSet_Iic).inter (((measurable_gammaPotential γ₁).comp
        (measurable_batchSortedLoad hn b hpol_meas r)) measurableSet_Iic)
  have hE_r : MeasurableSet[(allocFiltration (r * b)).prod inferInstance] E_r :=
    (measurable_batchSortedUpdate_prod hn hpol_meas r b (measurable_gammaPotential γ₂))
      measurableSet_Ioi
  have heq : {ω : AllocTraj | gammaPotential γ₂ (batchSortedLoad hn b policy r ω) ≤ B₂ ∧
      gammaPotential γ₁ (batchSortedLoad hn b policy r ω) ≤ B₁ ∧
      B₂ < gammaPotential γ₂ (batchSortedLoad hn b policy (r + 1) ω)} =
      A_r ∩ {ω | (ω, batchDraw b r ω) ∈ E_r} := by
    ext ω; dsimp only [A_r, E_r]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [batchSortedLoad_succ hn b policy r ω, and_assoc]
  rw [heq]
  exact (measureReal_batch_inter_le_mul hA_r hE_r fun ω hω ↦ hKut_step r ω hω.1 hω.2).trans
    (mul_le_of_le_one_right hα measureReal_le_one)

/-- Scaled and tie-breaking high-probability persistence bound: for `N₀ + 1 ≤ n`,
`2 * n * log n ≤ b ≤ n ^ 3`, and any starting batch `k₀`, `Γ₂` stays bounded by
`strongGapDriftConst δ * n` across `⌊log^3 n⌋₊ + 1` consecutive batches with probability at least
`1 - n^{-3}`. -/
theorem lem_batching_gamma_linear_whp_scaled
    {δ S rε rC : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrε0 : 0 < rε) (hrε1 : rε ≤ 1) (hrC0 : 0 < rC) (hrC1 : rC ≤ 1) :
    ∃ N₀ : ℕ, ∀ {n b : ℕ} {μ : Measure ℝ} {ζ : ℝ} (hn : N₀ + 1 ≤ n),
      2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) → b ≤ n ^ 3 →
      IsFiniteMgfDist μ ζ S →
      ∀ {policy p_base : ℕ → AllocTraj → Fin n → ℝ},
        IsAdaptiveBatchPolicy b policy →
        (∀ k ω, IsProbVec (p_base k ω)) →
        (∀ k ω, SatisfiesC1 (p_base k ω) δ
          (rε * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
        (∀ k ω, SatisfiesC3 (policy k ω)
          (1 + rC * Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
        (∀ (k : ℕ) (ω : AllocTraj) (f : Fin n → ℝ),
          (∀ i j : Fin n, batchSortedLoad (by omega) b policy k ω i =
            batchSortedLoad (by omega) b policy k ω j → f i = f j) →
          (∑ i : Fin n, f i * policy k ω i) = ∑ i : Fin n, f i * p_base k ω i) →
        ∀ k₀ : ℕ,
        1 - (n : ℝ) ^ (-3 : ℝ) ≤
          (allocMeasure μ).real (⋂ j ∈ Finset.Icc 0 ⌊(Real.log (n : ℝ)) ^ 3⌋₊,
            {ω : AllocTraj | gammaPotential (rε * gamma2Param δ S n b)
              (batchSortedLoad (by omega) b policy (k₀ + j) ω) ≤
                strongGapDriftConst δ * (n : ℝ)}) := by
  rcases lem_batched_gamma_1_poly_n_implies_gamma_2_linear_whp_scaled (S := S) hδ0 hδ1
    hrε0 hrε1 hrC0 hrC1 with ⟨N₁, hRec⟩
  rcases batchMeasure_gamma2_gt_le_scaled (S := S) hδ0 hδ1 hrε0 hrε1 hrC0 hrC1 with ⟨N₂, hKut⟩
  rcases strongGap1B_threshold (S := S) hδ0 hδ1 hrε0 with ⟨N₃, hThr⟩
  refine ⟨max N₁ (max N₂ N₃), fun {n b μ ζ} hn hb_lo hb_hi hμ policy p_base hpol hp_base hC1
      hC3 hlin k₀ ↦ ?_⟩
  have : IsProbabilityMeasure μ := hμ.1.1
  have hS1 := (le_max_left 1 (1 / ζ)).trans hμ.2.1; have hS0 := zero_lt_one.trans_le hS1
  rcases hThr n (by omega) with ⟨hn_3, _, _, _, _, h8⟩
  have hn_2 := Nat.le_of_succ_le hn_3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1_le_n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hb_pos : 0 < b := batching_hb_pos hn_2 hb_lo
  set γ₁ : ℝ := rε * gamma1Param δ S n b; set γ₂ : ℝ := rε * gamma2Param δ S n b
  set cT : ℝ := strongGapDriftConst δ; set L : ℕ := ⌊(Real.log (n : ℝ)) ^ 3⌋₊
  set k_start : ℕ := k₀ - L
  let Γ₁ : ℕ → AllocTraj → ℝ := fun r ω ↦ gammaPotential γ₁
    (batchSortedLoad (by omega) b policy r ω)
  let Γ₂ : ℕ → AllocTraj → ℝ := fun r ω ↦ gammaPotential γ₂
    (batchSortedLoad (by omega) b policy r ω)
  let E_start : Set AllocTraj := ⋃ r ∈ Finset.Icc k_start k₀, {ω | Γ₂ r ω ≤ cT * (n : ℝ)}
  let E_g1 : Set AllocTraj := ⋂ r ∈ Finset.Icc k_start (k₀ + L), {ω | Γ₁ r ω ≤ cT * (n : ℝ) ^ 12}
  let BadStep : ℕ → Set AllocTraj := fun r ↦ {ω |
    Γ₂ r ω ≤ cT * (n : ℝ) ∧ Γ₁ r ω ≤ cT * (n : ℝ) ^ 12 ∧ cT * (n : ℝ) < Γ₂ (r + 1) ω}
  let target : Set AllocTraj :=
    ⋂ j ∈ Finset.Icc 0 L, {ω : AllocTraj | Γ₂ (k₀ + j) ω ≤ cT * (n : ℝ)}
  have hE_start_m : MeasurableSet E_start := Finset.measurableSet_biUnion _ fun r _ ↦
    ((measurable_gammaPotential γ₂).comp ((measurable_batchSortedLoad (by omega) b hpol.1 r).mono
      (allocFiltration.le _) le_rfl)) measurableSet_Iic
  have hE_start_bad : (allocMeasure μ).real E_startᶜ ≤ 2 * (n : ℝ) ^ (-8 : ℝ) := by
    have hge : 1 - 2 * (n : ℝ) ^ (-8 : ℝ) ≤ (allocMeasure μ).real E_start := by
      rcases lt_or_ge k₀ L with hk_lt | hk_le
      · have huniv : E_start = Set.univ := Set.eq_univ_iff_forall.mpr fun ω ↦
          Set.mem_biUnion (Finset.mem_Icc.mpr ⟨(Nat.sub_eq_zero_of_le hk_lt.le).le,
            Nat.zero_le k₀⟩) <| by
            simp only [Set.mem_ofPred_eq, Γ₂, batchSortedLoad_zero, gammaPotential_zero]
            exact mul_le_mul_of_nonneg_right
              (by linarith [strongGapDriftConst_ge_256 hδ0 hδ1]) hn_pos.le
        rw [huniv, probReal_univ]; linarith [show 0 ≤ 2 * (n : ℝ) ^ (-8 : ℝ) by positivity]
      · have heq : E_start = ⋃ s ∈ Finset.Icc 0 L, {ω | Γ₂ (k_start + s) ω ≤ cT * (n : ℝ)} := by
          ext ω; dsimp only [E_start]
          simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq, exists_prop]
          exact ⟨fun ⟨r, ⟨hr1, _⟩, hr⟩ ↦ ⟨r - k_start, ⟨Nat.zero_le _, by omega⟩,
              by rwa [Nat.add_sub_cancel' hr1]⟩,
            fun ⟨s, _, hs⟩ ↦ ⟨k_start + s, ⟨Nat.le_add_right _ _, by omega⟩, hs⟩⟩
        rw [heq]; exact hRec (by omega) hb_lo hμ hpol hp_base hC1 hC3 hlin k_start
    rw [probReal_compl_eq_one_sub hE_start_m] at ⊢; linarith
  have hE_g1_bad : (allocMeasure μ).real E_g1ᶜ ≤
      (2 * (L : ℝ) + 1) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-11 : ℝ)) := by
    have hγ₁_pos : 0 < γ₁ := mul_pos hrε0 (gamma1Param_pos hδ0 hS0 hn_2 hb_pos)
    have hγ₁_lt : γ₁ < min (ζ / 2) 1 := (mul_le_of_le_one_left
      (gamma1Param_pos hδ0 hS0 hn_2 hb_pos).le hrε1).trans_lt
      (gamma1Param_lt_min_half_zeta_one hμ hδ0 hδ1 hn_2 hb_lo)
    rw [show E_g1ᶜ = ⋃ r ∈ Finset.Icc k_start (k₀ + L), {ω | cT * (n : ℝ) ^ 12 < Γ₁ r ω} by
      ext ω; simp only [E_g1, Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq, not_forall,
        not_le, Set.mem_iUnion, exists_prop]]
    refine measureReal_biUnion_Icc_sub_le k₀ L _ (by positivity) fun r _ ↦ ?_
    have hInt := integrable_gammaPotential_batchSortedLoad_of_isFiniteMgfDist (by omega) hμ hpol
      hγ₁_pos hγ₁_lt r
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ gammaPotential_nonneg _ _) hInt (cT * (n : ℝ) ^ 12)
    have hexp := gamma1_expectation_le_scaled hn_2 hb_lo hμ hδ0 hδ1 hrε0 hrε1 hrC0 hrC1 hpol
      hp_base hC1 hC3 hlin r
    have hc_pos : 0 < cT := strongGapDriftConst_pos hδ0 hδ1
    have h1 : (cT * (n : ℝ) ^ 12) *
        (allocMeasure μ).real {ω | cT * (n : ℝ) ^ 12 < Γ₁ r ω} ≤ (cT / 2) * (n : ℝ) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.le)
        (measure_ne_top _ _)) (by positivity)).trans (hmk.trans hexp)
    have hid : (cT * (n : ℝ) ^ 12) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-11 : ℝ)) = (cT / 2) * (n : ℝ) := by
      rw [rpow_neg_eq' hn_pos.le 11 11]; field_simp [hn_pos.ne']
    exact le_of_mul_le_mul_left (h1.trans_eq hid.symm) (by positivity)
  have hBadStep_le : ∀ r : ℕ, (allocMeasure μ).real (BadStep r) ≤ 3 * (n : ℝ) ^ (-4 : ℝ) :=
    batching_badStep_le (by omega) hpol.1 γ₁ γ₂ (cT * (n : ℝ) ^ 12) (cT * (n : ℝ))
      (3 * (n : ℝ) ^ (-4 : ℝ)) (by positivity) fun r ω hg2 hg1 ↦
        hKut (by omega) hb_lo hb_hi hμ (isSortedNormalized_batchSortedLoad (by omega) b policy r ω)
          (hpol.2 r ω) (hp_base r ω) (hC1 r ω) (hC3 r ω) (hlin r ω) hg2 hg1
  have htarget_m : MeasurableSet target :=
    Finset.measurableSet_biInter _ fun j _ ↦ ((measurable_gammaPotential γ₂).comp
      ((measurable_batchSortedLoad (by omega) b hpol.1 (k₀ + j)).mono (allocFiltration.le _)
        le_rfl)) measurableSet_Iic
  have hfail : (allocMeasure μ).real targetᶜ ≤ (n : ℝ) ^ (-3 : ℝ) := by
    have h1 := (measureReal_mono (batching_window_cover Γ₁ Γ₂ k₀ L (cT * (n : ℝ) ^ 12)
      (cT * (n : ℝ))) (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
      (add_le_add hE_start_bad ((measureReal_union_le _ _).trans (add_le_add hE_g1_bad
        (measureReal_biUnion_Icc_sub_le k₀ L BadStep (by positivity) fun r _ ↦ hBadStep_le r)))))
    rw [← add_assoc] at h1
    exact h1.trans (batching_fail_arith hn_pos h1_le_n (Nat.floor_le (by positivity)) h8)
  change 1 - (n : ℝ) ^ (-3 : ℝ) ≤ (allocMeasure μ).real target
  linarith [probReal_compl_eq_one_sub (μ := allocMeasure μ) htarget_m]

/-- High-probability persistence bound for `Γ₂`: for `N₀ + 1 ≤ n`, `2 * n * log n ≤ b ≤ n ^ 3`,
and any starting batch `k₀`, `Γ₂` stays bounded by `strongGapDriftConst δ * n` across
`⌊log^3 n⌋₊ + 1` consecutive batches with probability at least `1 - n^{-3}`. -/
theorem lem_batching_gamma_linear_whp
    {δ S : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N₀ : ℕ, ∀ {n b : ℕ} {μ : Measure ℝ} {ζ : ℝ} (hn : N₀ + 1 ≤ n),
      2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) → b ≤ n ^ 3 →
      IsFiniteMgfDist μ ζ S →
      ∀ {policy : ℕ → AllocTraj → Fin n → ℝ},
        IsAdaptiveBatchPolicy b policy →
        (∀ k ω, SatisfiesC1 (policy k ω) δ
          (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
        (∀ k ω, SatisfiesC3 (policy k ω)
          (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
        ∀ k₀ : ℕ,
        1 - (n : ℝ) ^ (-3 : ℝ) ≤
          (allocMeasure μ).real (⋂ j ∈ Finset.Icc 0 ⌊(Real.log (n : ℝ)) ^ 3⌋₊,
            {ω : AllocTraj | gammaPotential (gamma2Param δ S n b)
              (batchSortedLoad (by omega) b policy (k₀ + j) ω) ≤
                strongGapDriftConst δ * (n : ℝ)}) := by
  rcases lem_batching_gamma_linear_whp_scaled (S := S) hδ0 hδ1 zero_lt_one le_rfl zero_lt_one
    le_rfl with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun hn hb_lo hb_hi hμ policy hpol hC1 hC3 k₀ ↦ ?_⟩
  simpa only [one_mul] using hN₀ hn hb_lo hb_hi hμ hpol hpol.2
    (fun k ω ↦ by simpa only [one_mul] using hC1 k ω)
    (fun k ω ↦ by simpa only [one_mul] using hC3 k ω) (fun _ _ _ _ ↦ rfl) k₀

/-- Step-indexed persistence bound for `Γ₂`: for any step `t` divisible by `b`, `Γ₂` at steps
`t + j * b` (`0 ≤ j ≤ ⌊log^3 n⌋₊`) stays at most `strongGapDriftConst δ * n` with probability at
least `1 - n^{-3}`. -/
theorem lem_batching_gamma_linear_whp_step
    {δ S : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N₀ : ℕ, ∀ {n b : ℕ} {μ : Measure ℝ} {ζ : ℝ} (hn : N₀ + 1 ≤ n),
      2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) → b ≤ n ^ 3 →
      IsFiniteMgfDist μ ζ S →
      ∀ {policy : ℕ → AllocTraj → Fin n → ℝ},
        IsAdaptiveBatchPolicy b policy →
        (∀ k ω, SatisfiesC1 (policy k ω) δ
          (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
        (∀ k ω, SatisfiesC3 (policy k ω)
          (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
        ∀ {t : ℕ}, b ∣ t →
        1 - (n : ℝ) ^ (-3 : ℝ) ≤
          (allocMeasure μ).real (⋂ j ∈ Finset.Icc 0 ⌊(Real.log (n : ℝ)) ^ 3⌋₊,
            {ω : AllocTraj | gammaPotential (gamma2Param δ S n b)
              (stepSortedLoad (by omega) b policy (t + j * b) ω) ≤
                strongGapDriftConst δ * (n : ℝ)}) := by
  rcases lem_batching_gamma_linear_whp (S := S) hδ0 hδ1 with ⟨N₀, hN₀⟩
  refine ⟨max 2 N₀, fun {n b μ ζ} hn hb_lo hb_hi hμ policy hpol hC1 hC3 t ht ↦ ?_⟩
  have hb_pos : 0 < b := batching_hb_pos (by omega) hb_lo
  rcases ht with ⟨k₀, rfl⟩
  have heq : (⋂ j ∈ Finset.Icc 0 ⌊(Real.log (n : ℝ)) ^ 3⌋₊, {ω : AllocTraj |
        gammaPotential (gamma2Param δ S n b) (batchSortedLoad (by omega) b policy (k₀ + j) ω) ≤
          strongGapDriftConst δ * (n : ℝ)}) =
      ⋂ j ∈ Finset.Icc 0 ⌊(Real.log (n : ℝ)) ^ 3⌋₊, {ω : AllocTraj |
        gammaPotential (gamma2Param δ S n b)
          (stepSortedLoad (by omega) b policy (b * k₀ + j * b) ω) ≤
          strongGapDriftConst δ * (n : ℝ)} := by
    ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact forall₂_congr fun j _ ↦ by
      rw [show b * k₀ + j * b = (k₀ + j) * b by ring, stepSortedLoad_mul_right _ hb_pos]
  rw [← heq]; exact hN₀ (by omega) hb_lo hb_hi hμ hpol hC1 hC3 k₀

/-- Load-vector shape bound: for any threshold `z : ℝ` and batch `k₀ : ℕ`, with probability at
least `1 - n^{-3}`, the number of bins with normalized load at least `z` is at most
`strongGapDriftConst δ * n * exp (-gamma2Param δ S n b * z)`. -/
theorem rem_load_vector_shape
    {δ S : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N₀ : ℕ, ∀ {n b : ℕ} {μ : Measure ℝ} {ζ : ℝ} (hn : N₀ + 1 ≤ n),
      2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) → b ≤ n ^ 3 →
      IsFiniteMgfDist μ ζ S →
      ∀ {policy : ℕ → AllocTraj → Fin n → ℝ},
        IsAdaptiveBatchPolicy b policy →
        (∀ k ω, SatisfiesC1 (policy k ω) δ
          (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
        (∀ k ω, SatisfiesC3 (policy k ω)
          (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
        ∀ (k₀ : ℕ) (z : ℝ),
        1 - (n : ℝ) ^ (-3 : ℝ) ≤
          (allocMeasure μ).real
            {ω : AllocTraj |
              ((Finset.univ.filter (fun i : Fin n ↦
                z ≤ batchSortedLoad (by omega) b policy k₀ ω i)).card : ℝ) ≤
                strongGapDriftConst δ * (n : ℝ) * Real.exp (-gamma2Param δ S n b * z)} := by
  rcases lem_batching_gamma_linear_whp (S := S) hδ0 hδ1 with ⟨N₀, hN₀⟩
  refine ⟨max 2 N₀, fun {n b μ ζ} hn hb_lo hb_hi hμ policy hpol hC1 hC3 k₀ z ↦ ?_⟩
  have : IsProbabilityMeasure μ := hμ.1.1
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (1 / ζ)).trans hμ.2.1)
  have hb_pos : 0 < b := batching_hb_pos (by omega) hb_lo
  refine (hN₀ (by omega) hb_lo hb_hi hμ hpol hC1 hC3 k₀).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  have h0 := Set.mem_iInter₂.mp hω 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
  simp only [Set.mem_ofPred_eq, Nat.add_zero] at h0
  exact (card_ge_le_gammaPotential_mul_exp_neg
    (gamma2Param_pos hδ0 hS0 (by omega) hb_pos).le _ z).trans
    (mul_le_mul_of_nonneg_right h0 (Real.exp_nonneg _))

/-- Step-indexed load-vector shape bound: for any `z : ℝ` and `t` divisible by `b`, with
probability at least `1 - n^{-3}`, at most
`strongGapDriftConst δ * n * exp (-gamma2Param δ S n b * z)` bins have normalized load at least
`z` at step `t`. -/
theorem rem_load_vector_shape_step
    {δ S : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N₀ : ℕ, ∀ {n b : ℕ} {μ : Measure ℝ} {ζ : ℝ} (hn : N₀ + 1 ≤ n),
      2 * (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) → b ≤ n ^ 3 →
      IsFiniteMgfDist μ ζ S →
      ∀ {policy : ℕ → AllocTraj → Fin n → ℝ},
        IsAdaptiveBatchPolicy b policy →
        (∀ k ω, SatisfiesC1 (policy k ω) δ
          (Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
        (∀ k ω, SatisfiesC3 (policy k ω)
          (1 + Real.sqrt (((n : ℝ) / (b : ℝ)) * Real.log (n : ℝ)))) →
        ∀ {t : ℕ}, b ∣ t → ∀ (z : ℝ),
        1 - (n : ℝ) ^ (-3 : ℝ) ≤
          (allocMeasure μ).real
            {ω : AllocTraj |
              ((Finset.univ.filter (fun i : Fin n ↦
                z ≤ stepSortedLoad (by omega) b policy t ω i)).card : ℝ) ≤
                strongGapDriftConst δ * (n : ℝ) * Real.exp (-gamma2Param δ S n b * z)} := by
  rcases rem_load_vector_shape (S := S) hδ0 hδ1 with ⟨N₀, hN₀⟩
  refine ⟨max 2 N₀, fun {n b μ ζ} hn hb_lo hb_hi hμ policy hpol hC1 hC3 t ht z ↦ ?_⟩
  have hb_pos : 0 < b := batching_hb_pos (by omega) hb_lo
  rcases ht with ⟨k₀, rfl⟩
  have hset : {ω | ((Finset.univ.filter (fun i : Fin n ↦
        z ≤ stepSortedLoad (by omega) b policy (b * k₀) ω i)).card : ℝ) ≤
        strongGapDriftConst δ * (n : ℝ) * Real.exp (-gamma2Param δ S n b * z)} =
      {ω | ((Finset.univ.filter (fun i : Fin n ↦
        z ≤ batchSortedLoad (by omega) b policy k₀ ω i)).card : ℝ) ≤
        strongGapDriftConst δ * (n : ℝ) * Real.exp (-gamma2Param δ S n b * z)} := by
    ext ω; simp only [Set.mem_ofPred_eq, mul_comm b k₀, stepSortedLoad_mul_right _ hb_pos]
  rw [hset]; exact hN₀ (by omega) hb_lo hb_hi hμ hpol hC1 hC3 k₀ z

end Papers.arxiv_2302_04399
