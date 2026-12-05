module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Tidiane Seck, Salha Mamane, "Strong
   uniform convergence rates of the linear wavelet estimator of a multivariate copula density",
   arXiv:2303.05627, https://arxiv.org/abs/2303.05627. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_05627.ChungLilBox
public import Papers.arxiv_2303_05627.ChungLilLIL
public import Papers.arxiv_2303_05627.Estimators
public import Papers.arxiv_2303_05627.Hypotheses

import PaperLib.Probability.Concentration.BoundedLil

/-!
# Localized Rank-Error Bound and Asymptotic Convergence Rates

This module proves the repaired localized rank-error bound (`ae_eventually_sup_abs_estRn_le`)
and its asymptotic convergence corollaries (`ae_tendsto_sup_abs_estRn_zero` for `d ≥ 1` and
`ae_tendsto_rateSeq_mul_sup_abs_estRn_zero` for `2 ≤ d`), while re-exporting
`ae_eventually_sup_abs_marginalEmpCdf_sub_le` (from `ChungLilLIL`) and
`ae_eventually_box_occupancy_le` (from `ChungLilBox`).

All declarations are constructed in Lean 4 under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2303_05627

private theorem tendsto_two_pow_j_mul_sqrt_log_log_div_zero {d : ℕ} [NeZero d] {j : ℕ → ℕ}
    (hj : ResolutionH4 d j) :
    Tendsto (fun n : ℕ ↦
      (2 : ℝ) ^ (j n) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) atTop (𝓝 0) := by
  obtain ⟨_, hj_top, hj_ratio, hj_log⟩ := (ResolutionH4_def d j).mp hj
  have h1 : Tendsto (fun n : ℕ ↦
      ((j n : ℝ) * (2 : ℝ) ^ ((d + 1) * j n)) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hj_ratio
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / (j n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hj_log
  have hsq_lim : Tendsto (fun n : ℕ ↦
      (((j n : ℝ) * (2 : ℝ) ^ ((d + 1) * j n)) / (n : ℝ)) *
        (Real.log (Real.log (n : ℝ)) / (j n : ℝ))) atTop (𝓝 0) := by
    simpa using h1.mul h2
  have h_sqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
  rw [Real.sqrt_zero] at h_sqrt
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h_sqrt
  filter_upwards [eventually_ge_atTop 16, hj_top.eventually_ge_atTop 1] with n hn16 hj1
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    lt_trans zero_lt_one (ProbabilityTheory.one_lt_log_log_of_sixteen_le hn16)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hj_pos : (0 : ℝ) < (j n : ℝ) := by exact_mod_cast hj1
  rw [← Real.sqrt_sq (pow_nonneg two_pos.le (j n)), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have hd2 : 2 ≤ d + 1 := Nat.succ_le_succ (NeZero.pos d)
  have hpow : ((2 : ℝ) ^ (j n)) ^ 2 ≤ (2 : ℝ) ^ ((d + 1) * j n) := by
    rw [← pow_mul, mul_comm (j n) 2]
    exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hd2)
  calc ((2 : ℝ) ^ (j n)) ^ 2 * (Real.log (Real.log (n : ℝ)) / (n : ℝ))
      ≤ (2 : ℝ) ^ ((d + 1) * j n) * (Real.log (Real.log (n : ℝ)) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow (div_nonneg hll_pos.le hn_pos.le)
    _ = (((j n : ℝ) * (2 : ℝ) ^ ((d + 1) * j n)) / (n : ℝ)) *
          (Real.log (Real.log (n : ℝ)) / (j n : ℝ)) := by
        field_simp [hj_pos.ne', hn_pos.ne']

private theorem abs_prod_sub_prod_le : ∀ (n : ℕ) (a b : Fin n → ℝ) {M ε : ℝ},
    0 ≤ M → 0 ≤ ε → (∀ m, |a m| ≤ M) → (∀ m, |b m| ≤ M) → (∀ m, |a m - b m| ≤ ε) →
    |∏ m : Fin n, a m - ∏ m : Fin n, b m| ≤ (n : ℝ) * M ^ (n - 1) * ε
  | 0, _, _, _, _, _, _, _, _, _ => by simp
  | n + 1, a, b, M, ε, hM, hε, ha, hb, hab => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsplit : a 0 * (∏ m : Fin n, a m.succ) - b 0 * (∏ m : Fin n, b m.succ) =
        (a 0 - b 0) * (∏ m : Fin n, a m.succ) +
          b 0 * (∏ m : Fin n, a m.succ - ∏ m : Fin n, b m.succ) := by ring
    have hprod_a : |∏ m : Fin n, a m.succ| ≤ M ^ n := by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun m _ ↦ ha m.succ).trans_eq (by
        simp)
    have hih := abs_prod_sub_prod_le n (fun m ↦ a m.succ) (fun m ↦ b m.succ) hM hε
      (fun m ↦ ha m.succ) (fun m ↦ hb m.succ) (fun m ↦ hab m.succ)
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |a 0 - b 0| * |∏ m : Fin n, a m.succ| ≤ ε * M ^ n :=
      mul_le_mul (hab 0) hprod_a (abs_nonneg _) hε
    have h2 : |b 0| * |∏ m : Fin n, a m.succ - ∏ m : Fin n, b m.succ| ≤
        M * ((n : ℝ) * M ^ (n - 1) * ε) :=
      mul_le_mul (hb 0) hih (abs_nonneg _) hM
    rcases n with _ | n
    · simp only [CharP.cast_eq_zero, zero_mul, mul_zero, pow_zero, zero_add, Nat.sub_self,
        Nat.cast_one, one_mul, mul_one] at h1 h2 ⊢
      linarith
    · calc |a 0 - b 0| * |∏ m : Fin (n + 1), a m.succ| +
            |b 0| * |∏ m : Fin (n + 1), a m.succ - ∏ m : Fin (n + 1), b m.succ|
          ≤ ε * M ^ (n + 1) + M * (((n + 1 : ℕ) : ℝ) * M ^ n * ε) := add_le_add h1 h2
        _ = (((n + 1 + 1 : ℕ) : ℝ) * M ^ (n + 1) * ε) := by
            rw [show M ^ (n + 1) = M * M ^ n from pow_succ' M n]; push_cast; ring

/-- **Localized rank-error bound**: under `WaveletH1 φ B`, `ResolutionH4 d j`, bounded copula
density `c`, and i.i.d. observations `X`, almost surely eventually
`sup_{u ∈ [0, 1]ᵈ} |R_n(u)| ≤ C * 2^{j n} * √(log log n / n)`. -/
theorem ae_eventually_sup_abs_estRn_le
    {d B : ℕ} [NeZero d] {φ : ℝ → ℝ} {j : ℕ → ℕ}
    (h1 : WaveletH1 φ B) (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i, μ.map (X i) = μ.map (X 0))
    (hF_eq : ∀ m, F m = ProbabilityTheory.cdf (μ.map (fun ω' ↦ X 0 ω' m)))
    (hU_law : μ.map (fun ω m ↦ F m (X 0 ω m)) = C.measure) :
    ∃ C_rn : ℝ, 0 < C_rn ∧ ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ u ∈ unitClosedCube d,
      |estRn d φ (j n) n F X ω u| ≤
        C_rn * (2 : ℝ) ^ (j n) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
  have hF_meas : ∀ m, Measurable (F m) := fun m ↦ by
    rw [hF_eq m]; exact (ProbabilityTheory.cdf _).mono.measurable
  have hU_law_all : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure := fun i ↦ by
    let Φ : (Fin d → ℝ) → (Fin d → ℝ) := fun x m ↦ F m (x m)
    have hΦ_meas : Measurable Φ :=
      measurable_pi_iff.mpr fun m ↦ (hF_meas m).comp (measurable_pi_apply m)
    rw [show (fun ω m ↦ F m (X i ω m)) = Φ ∘ X i from rfl,
      ← Measure.map_map hΦ_meas (hX_meas i), hX_ident i,
      Measure.map_map hΦ_meas (hX_meas 0)]
    exact hU_law
  obtain ⟨Φ, hΦ⟩ := h1.exists_waveletH2
  obtain ⟨_, _, ⟨M_K0, _, _, _, hΦM, _⟩, hdom, _⟩ := (WaveletH2_def φ Φ).mp hΦ
  let M_K : ℝ := max M_K0 1
  have hMK_pos : 0 < M_K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbd_K (x y : ℝ) : |waveletKernelZ φ x y| ≤ M_K :=
    (hdom x y).trans ((hΦM (x - y)).trans (le_max_left _ _))
  obtain ⟨K_L, hKL⟩ := waveletKernelZ_lipschitz_snd h1
  have h_lil_all : ∀ m : Fin d, ∃ C_m : ℝ, 0 < C_m ∧ ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ t : ℝ,
      |marginalEmpCdf n (fun i ↦ X i ω) m t - F m t| ≤
        C_m * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := fun m ↦ by
    simpa only [← hF_eq m] using
      ae_eventually_sup_abs_marginalEmpCdf_sub_le m hX_meas hX_indep hX_ident
  choose C_m hCm_pos hCm_ae using h_lil_all
  let C_lil : ℝ := 1 + ∑ m : Fin d, C_m m
  have hClil_pos : 0 < C_lil := by
    have : 0 ≤ ∑ m : Fin d, C_m m := Finset.sum_nonneg fun m _ ↦ (hCm_pos m).le
    linarith
  have hCm_le (m : Fin d) : C_m m ≤ C_lil := by
    have := Finset.single_le_sum (fun m' _ ↦ (hCm_pos m').le) (Finset.mem_univ m)
    linarith
  have h_lil_ae : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ m : Fin d, ∀ t : ℝ,
      |marginalEmpCdf n (fun i ↦ X i ω) m t - F m t| ≤
        C_lil * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
    filter_upwards [ae_all_iff.mpr hCm_ae] with ω hω
    filter_upwards [Filter.eventually_all.mpr hω] with n hn m t
    exact (hn m t).trans (mul_le_mul_of_nonneg_right (hCm_le m) (Real.sqrt_nonneg _))
  obtain ⟨C_occ, hCocc_pos, h_occ_ae⟩ := ae_eventually_box_occupancy_le (B := B) hj hc_dens
    hc_bdd hX_meas hX_indep hF_meas hU_law_all
  refine ⟨C_occ * (d : ℝ) * M_K ^ (d - 1) * (K_L : ℝ) * C_lil + 1, by positivity, ?_⟩
  filter_upwards [h_lil_ae, h_occ_ae] with ω hω_lil hω_occ
  filter_upwards [hω_lil, hω_occ, eventually_ge_atTop 1,
    ((tendsto_two_pow_j_mul_sqrt_log_log_div_zero hj).const_mul C_lil).eventually
      (Iic_mem_nhds (by rw [mul_zero]; exact zero_lt_one))] with
    n hn_lil hn_occ hn1 hn_small u hu
  have hΔ_le : C_lil * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤
      (2 : ℝ) ^ (-(j n : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← one_div, le_div_iff₀ (pow_pos two_pos (j n))]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hn_small
  let v_hat (i : Fin n) (m : Fin d) : ℝ :=
    marginalEmpCdf n (fun i' ↦ X i' ω) m (X i ω m)
  let v_true (i : Fin n) (m : Fin d) : ℝ := F m (X i ω m)
  let diff (i : Fin n) : ℝ :=
    tensorKernelZRescaled d φ (j n) (v_hat i) u - tensorKernelZRescaled d φ (j n) (v_true i) u
  let active := (Finset.univ : Finset (Fin n)).filter (fun i ↦
    ∀ m : Fin d, |v_true i m - u m| ≤ ((B : ℝ) + 1) * (2 : ℝ) ^ (-(j n : ℤ)))
  have hzero_out : ∀ i : Fin n, i ∉ active → diff i = 0 := fun i hi ↦ by
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hi
    obtain ⟨m₀, hm₀⟩ := hi
    have h_vtrue_gt :
        (B : ℝ) < |(2 : ℝ) ^ (j n) * v_true i m₀ - (2 : ℝ) ^ (j n) * u m₀| := by
      rw [← mul_sub, abs_mul, abs_of_pos (pow_pos two_pos (j n))]
      have h1 : (B : ℝ) * (2 : ℝ) ^ (-(j n : ℤ)) < |v_true i m₀ - u m₀| := by
        have : 0 < (2 : ℝ) ^ (-(j n : ℤ)) := by positivity
        linarith
      have := mul_lt_mul_of_pos_left h1 (pow_pos two_pos (j n))
      rwa [mul_left_comm, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity),
        mul_one] at this
    have h_vhat_gt :
        (B : ℝ) < |(2 : ℝ) ^ (j n) * v_hat i m₀ - (2 : ℝ) ^ (j n) * u m₀| := by
      have h_vt_vh : |v_true i m₀ - v_hat i m₀| ≤ (2 : ℝ) ^ (-(j n : ℤ)) := by
        rw [abs_sub_comm]; exact (hn_lil m₀ (X i ω m₀)).trans hΔ_le
      have h1 : (B : ℝ) * (2 : ℝ) ^ (-(j n : ℤ)) < |v_hat i m₀ - u m₀| := by
        have := abs_sub_le (v_true i m₀) (v_hat i m₀) (u m₀)
        linarith
      rw [← mul_sub, abs_mul, abs_of_pos (pow_pos two_pos (j n))]
      have := mul_lt_mul_of_pos_left h1 (pow_pos two_pos (j n))
      rwa [mul_left_comm, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity),
        mul_one] at this
    have hkill (v : Fin d → ℝ)
        (hv : (B : ℝ) < |(2 : ℝ) ^ (j n) * v m₀ - (2 : ℝ) ^ (j n) * u m₀|) :
        tensorKernelZRescaled d φ (j n) v u = 0 := by
      rw [tensorKernelZRescaled_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ m₀) (by
        rw [waveletKernelZRescaled_apply,
          waveletKernelZ_eq_zero_of_abs_sub_gt h1.support hv, mul_zero])
    simp [diff, hkill (v_hat i) h_vhat_gt, hkill (v_true i) h_vtrue_gt]
  have hdiff_bd (i : Fin n) : |diff i| ≤ (d : ℝ) * M_K ^ (d - 1) * (K_L : ℝ) *
      (2 : ℝ) ^ ((d + 1) * j n) *
      (C_lil * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) := by
    dsimp only [diff]
    rw [tensorKernelZRescaled_eq, tensorKernelZRescaled_eq, ← mul_sub, abs_mul,
      abs_of_pos (pow_pos two_pos (d * j n)), tensorKernelZ_apply, tensorKernelZ_apply]
    have hprod := abs_prod_sub_prod_le d
      (fun m ↦ waveletKernelZ φ ((2 : ℝ) ^ (j n) * v_hat i m) ((2 : ℝ) ^ (j n) * u m))
      (fun m ↦ waveletKernelZ φ ((2 : ℝ) ^ (j n) * v_true i m) ((2 : ℝ) ^ (j n) * u m))
      hMK_pos.le (by positivity : 0 ≤ (K_L : ℝ) * ((2 : ℝ) ^ (j n) *
        (C_lil * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)))))
      (fun m ↦ hbd_K _ _) (fun m ↦ hbd_K _ _) fun m ↦ by
        rw [waveletKernelZ_symm φ _ ((2 : ℝ) ^ (j n) * u m),
          waveletKernelZ_symm φ _ ((2 : ℝ) ^ (j n) * u m)]
        have hdist := (hKL ((2 : ℝ) ^ (j n) * u m)).dist_le_mul
          ((2 : ℝ) ^ (j n) * v_hat i m) ((2 : ℝ) ^ (j n) * v_true i m)
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_pos (pow_pos (two_pos : (0 : ℝ) < 2) (j n))] at hdist
        exact hdist.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hn_lil m (X i ω m)) (pow_nonneg two_pos.le (j n))) K_L.coe_nonneg)
    refine (mul_le_mul_of_nonneg_left hprod (pow_nonneg two_pos.le (d * j n))).trans_eq ?_
    rw [show (2 : ℝ) ^ ((d + 1) * j n) = (2 : ℝ) ^ (d * j n) * (2 : ℝ) ^ (j n) by
      rw [add_mul, one_mul, pow_add]]
    ring
  have hcard_le : (active.card : ℝ) ≤ C_occ * (n : ℝ) * (2 : ℝ) ^ (-(d * j n : ℤ)) := by
    let S_nat := (Finset.range n).filter (fun i ↦
      ∀ m : Fin d, |F m (X i ω m) - u m| ≤ ((B : ℝ) + 1) * (2 : ℝ) ^ (-(j n : ℤ)))
    have hcard_nat : active.card ≤ S_nat.card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ ?_) fun _ _ _ _ h ↦ Fin.ext h
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩
    exact (Nat.cast_le.mpr hcard_nat).trans (hn_occ u hu)
  have hRn_eq : estRn d φ (j n) n F X ω u = ((n : ℝ)⁻¹) * ∑ i ∈ active, diff i := by
    rw [estRn_apply, hatEstimatorZ_apply, tildeEstimatorZ_apply, ← mul_sub,
      ← Finset.sum_sub_distrib,
      Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ hzero_out i hi]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [hRn_eq, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc (n : ℝ)⁻¹ * |∑ i ∈ active, diff i|
      ≤ (n : ℝ)⁻¹ * ∑ i ∈ active, |diff i| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ((active.card : ℝ) * ((d : ℝ) * M_K ^ (d - 1) * (K_L : ℝ) *
          (2 : ℝ) ^ ((d + 1) * j n) *
          (C_lil * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ i ∈ active, |diff i|
            ≤ ∑ _i ∈ active, _ := Finset.sum_le_sum fun i _ ↦ hdiff_bd i
          _ = _ := by simp [nsmul_eq_mul]
    _ ≤ (n : ℝ)⁻¹ * ((C_occ * (n : ℝ) * (2 : ℝ) ^ (-(d * j n : ℤ))) *
          ((d : ℝ) * M_K ^ (d - 1) * (K_L : ℝ) * (2 : ℝ) ^ ((d + 1) * j n) *
            (C_lil * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))))) := by
        gcongr
    _ = (C_occ * (d : ℝ) * M_K ^ (d - 1) * (K_L : ℝ) * C_lil) * (2 : ℝ) ^ (j n) *
          Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
        have hpow_simp : (2 : ℝ) ^ (-(d * j n : ℤ)) * (2 : ℝ) ^ ((d + 1) * j n) =
            (2 : ℝ) ^ (j n) := by
          rw [zpow_neg, ← Nat.cast_mul, zpow_natCast, add_mul, one_mul, pow_add,
            inv_mul_cancel_left₀ (by positivity)]
        calc (n : ℝ)⁻¹ * ((C_occ * (n : ℝ) * (2 : ℝ) ^ (-(d * j n : ℤ))) *
              ((d : ℝ) * M_K ^ (d - 1) * (K_L : ℝ) * (2 : ℝ) ^ ((d + 1) * j n) *
                (C_lil * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)))))
            = ((n : ℝ)⁻¹ * (n : ℝ)) * (C_occ * (d : ℝ) * M_K ^ (d - 1) * (K_L : ℝ) * C_lil) *
                ((2 : ℝ) ^ (-(d * j n : ℤ)) * (2 : ℝ) ^ ((d + 1) * j n)) *
                Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hn_pos.ne', one_mul, hpow_simp]
    _ ≤ (C_occ * (d : ℝ) * M_K ^ (d - 1) * (K_L : ℝ) * C_lil + 1) * (2 : ℝ) ^ (j n) *
          Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
        gcongr; linarith

/-- Almost sure uniform convergence `sup_{u ∈ (0, 1)ᵈ} |R_n(u)| → 0` for all `d ≥ 1`. -/
theorem ae_tendsto_sup_abs_estRn_zero
    {d B : ℕ} [NeZero d] {φ : ℝ → ℝ} {j : ℕ → ℕ}
    (h1 : WaveletH1 φ B) (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i, μ.map (X i) = μ.map (X 0))
    (hF_eq : ∀ m, F m = ProbabilityTheory.cdf (μ.map (fun ω' ↦ X 0 ω' m)))
    (hU_law : μ.map (fun ω m ↦ F m (X 0 ω m)) = C.measure) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦
      sSup ((fun u ↦ |estRn d φ (j n) n F X ω u|) '' unitOpenCube d)) atTop (𝓝 0) := by
  obtain ⟨C_rn, _, hae⟩ := ae_eventually_sup_abs_estRn_le h1 hj hc_dens hc_bdd hX_meas hX_indep
    hX_ident hF_eq hU_law
  have hlim : Tendsto (fun n : ℕ ↦ C_rn * (2 : ℝ) ^ (j n) *
      Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) atTop (𝓝 0) := by
    simpa [mul_assoc, mul_zero] using
      (tendsto_two_pow_j_mul_sqrt_log_log_div_zero hj).const_mul C_rn
  have hne (n : ℕ) (ω : Ω) :
      ((fun u ↦ |estRn d φ (j n) n F X ω u|) '' unitOpenCube d).Nonempty :=
    ⟨|estRn d φ (j n) n F X ω (fun _ ↦ 1 / 2)|, fun _ ↦ 1 / 2,
      mem_unitOpenCube.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩
  filter_upwards [hae] with ω hω
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)) ?_ hlim
  filter_upwards [hω] with n hn
  refine csSup_le (hne n ω) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hn u (unitOpenCube_subset_unitClosedCube d hu)

/-- Almost sure rate-normalized convergence `r_n * sup_{u ∈ (0, 1)ᵈ} |R_n(u)| → 0` for
`2 ≤ d`. -/
theorem ae_tendsto_rateSeq_mul_sup_abs_estRn_zero
    {d B : ℕ} [NeZero d] (hd2 : 2 ≤ d) {φ : ℝ → ℝ} {j : ℕ → ℕ}
    (h1 : WaveletH1 φ B) (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i, μ.map (X i) = μ.map (X 0))
    (hF_eq : ∀ m, F m = ProbabilityTheory.cdf (μ.map (fun ω' ↦ X 0 ω' m)))
    (hU_law : μ.map (fun ω m ↦ F m (X 0 ω m)) = C.measure) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ rateSeq d j n *
      sSup ((fun u ↦ |estRn d φ (j n) n F X ω u|) '' unitOpenCube d)) atTop (𝓝 0) := by
  obtain ⟨C_rn, hCrn_pos, hae⟩ := ae_eventually_sup_abs_estRn_le h1 hj hc_dens hc_bdd hX_meas
    hX_indep hX_ident hF_eq hU_law
  obtain ⟨_, hj_top, _, hj_log⟩ := (ResolutionH4_def d j).mp hj
  have h_log_div : Tendsto (fun n : ℕ ↦
      Real.log (Real.log (n : ℝ)) / (j n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hj_log
  have h_sqrt_lim : Tendsto (fun n : ℕ ↦
      C_rn * Real.sqrt ((Real.log (Real.log (n : ℝ)) / (j n : ℝ)) /
        (2 * (d : ℝ) * Real.log 2))) atTop (𝓝 0) := by
    have h0 := Real.continuous_sqrt.continuousAt.tendsto.comp
      (h_log_div.div_const (2 * (d : ℝ) * Real.log 2))
    rw [zero_div, Real.sqrt_zero] at h0
    simpa [mul_zero] using h0.const_mul C_rn
  have hne (n : ℕ) (ω : Ω) :
      ((fun u ↦ |estRn d φ (j n) n F X ω u|) '' unitOpenCube d).Nonempty :=
    ⟨|estRn d φ (j n) n F X ω (fun _ ↦ 1 / 2)|, fun _ ↦ 1 / 2,
      mem_unitOpenCube.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩
  filter_upwards [hae] with ω hω
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    mul_nonneg (by rw [rateSeq_apply]; positivity)
      (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))) ?_ h_sqrt_lim
  filter_upwards [hω, eventually_ge_atTop 16, hj_top.eventually_ge_atTop 1] with n hn hn16 hj1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hj_pos : (0 : ℝ) < (j n : ℝ) := by exact_mod_cast hj1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    lt_trans zero_lt_one (ProbabilityTheory.one_lt_log_log_of_sixteen_le hn16)
  have hsup_le : sSup ((fun u ↦ |estRn d φ (j n) n F X ω u|) '' unitOpenCube d) ≤
      C_rn * (2 : ℝ) ^ (j n) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
    refine csSup_le (hne n ω) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hn u (unitOpenCube_subset_unitClosedCube d hu)
  calc rateSeq d j n * sSup ((fun u ↦ |estRn d φ (j n) n F X ω u|) '' unitOpenCube d)
      ≤ rateSeq d j n * (C_rn * (2 : ℝ) ^ (j n) *
          Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hsup_le (by rw [rateSeq_apply]; positivity)
    _ = C_rn * (Real.sqrt ((n : ℝ) / ((2 * (d : ℝ) * Real.log 2) * (j n : ℝ) *
          (2 : ℝ) ^ (d * j n))) * Real.sqrt (((2 : ℝ) ^ (j n)) ^ 2) *
          Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) := by
        rw [rateSeq_apply, Real.sqrt_sq (pow_nonneg two_pos.le (j n))]; ring
    _ = C_rn * Real.sqrt (((Real.log (Real.log (n : ℝ)) / (j n : ℝ)) /
          (2 * (d : ℝ) * Real.log 2)) * ((2 : ℝ) ^ (2 * j n) / (2 : ℝ) ^ (d * j n))) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 2; rw [← pow_mul, mul_comm (j n) 2]; field_simp [hn_pos.ne', hj_pos.ne']
    _ ≤ C_rn * Real.sqrt ((Real.log (Real.log (n : ℝ)) / (j n : ℝ)) /
          (2 * (d : ℝ) * Real.log 2)) := by
        have hpow_le : (2 : ℝ) ^ (2 * j n) / (2 : ℝ) ^ (d * j n) ≤ 1 :=
          (div_le_one (by positivity)).mpr
            (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hd2))
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hCrn_pos.le
        simpa using mul_le_mul_of_nonneg_left hpow_le
          (div_nonneg (div_nonneg hll_pos.le hj_pos.le) (by positivity))

end Papers.arxiv_2303_05627
