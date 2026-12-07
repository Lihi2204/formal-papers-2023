module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Yuxing Liu, Xiaoyu Wang, Tong
   Zhang, "Accelerated Convergence of Stochastic Heavy Ball Method under Anisotropic Gradient
   Noise", arXiv:2312.14567 (v2), https://arxiv.org/abs/2312.14567. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14567.StagewiseBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Step-Decay Bias and Four-Regime Variance Mode-Product Bounds

Formalization of the step-decay monotonicity properties, real-eigenvalue suffix bounds,
complex-eigenvalue stage product bounds, bias mode-product and exponential bounds, and the
four-regime variance mode-product and summed variance bounds for Stochastic Heavy Ball.

## Main declarations

- `Papers.arxiv_2312_14567.l2_opNorm_sq_momentumProd_zero_T_le`: bias mode-product squared
  operator-norm bound over `0..T`.
- `Papers.arxiv_2312_14567.stepDecay_bias_exp_le`: exponential upper bound on the bias prefactor.
- `Papers.arxiv_2312_14567.stepDecay_var_mode_bound`: four-regime variance mode-product bound
  across Cases 1.1, 1.2, 2.1, and 2.2.
- `Papers.arxiv_2312_14567.stepDecay_var_sum_bound`: summed variance bound across all `d`
  eigenmodes and `T` iterations.

## Source correspondence

Anchored to `new_proof.tex`:
- Bias mode-product bound and exponential upper bound (`new_proof.tex` lines 747–1078).
- Four-regime variance analysis Cases 1.1, 1.2, 2.1, and 2.2 and summed variance bound
  (`new_proof.tex` lines 1129–1336).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14567

open Optimization
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Step-Decay Monotonicity, Suffix Bounds, and Bias Mode-Product Bound -/

private lemma two_le_sqrt_of_four_le {κ : ℝ} (hκ : 4 ≤ κ) : 2 ≤ Real.sqrt κ := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma stepDecayStageLr_nonneg {L C : ℝ} (hL : 0 < L) (hC : 0 < C) (ℓ : ℕ) :
    0 ≤ stepDecayStageLr L C ℓ := by
  rw [stepDecayStageLr_def]; positivity

private lemma stepDecayStageLr_antitone {L C : ℝ} (hL : 0 < L) (hC1 : 1 < C)
    {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    stepDecayStageLr L C ℓ₂ ≤ stepDecayStageLr L C ℓ₁ := by
  rw [stepDecayStageLr_def, stepDecayStageLr_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact one_div_le_one_div_of_le (pow_pos (by linarith) _)
    (pow_le_pow_right₀ hC1.le (Nat.sub_le_sub_right h 1))

private lemma stepDecayStageLr_succ {L C : ℝ} (hC : C ≠ 0) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    stepDecayStageLr L C (ℓ + 1) = stepDecayStageLr L C ℓ / C := by
  have hpow : C ^ ℓ = C ^ (ℓ - 1) * C := by
    conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_succ]
  rw [stepDecayStageLr_def, stepDecayStageLr_def, Nat.add_sub_cancel, hpow]
  field_simp [hC, pow_ne_zero (ℓ - 1) hC]

private lemma stepDecayLr_nonneg {L C : ℝ} (hL : 0 < L) (hC : 0 < C) (K t : ℕ) :
    0 ≤ stepDecayLr L C K t := by
  rw [stepDecayLr_def, multistageLr_def]
  exact stepDecayStageLr_nonneg hL hC (t / K + 1)

private lemma stepDecayLr_antitone {L C : ℝ} (hL : 0 < L) (hC1 : 1 < C) (K : ℕ)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    stepDecayLr L C K t₂ ≤ stepDecayLr L C K t₁ := by
  rw [stepDecayLr_def, stepDecayLr_def, multistageLr_def, multistageLr_def]
  exact stepDecayStageLr_antitone hL hC1 (Nat.add_le_add_right (Nat.div_le_div_right h) 1)

private lemma stepDecayLr_mul_lam_le_one {L C lam : ℝ} (hL : 0 < L) (hC1 : 1 < C)
    (hlam0 : 0 ≤ lam) (hlamL : lam ≤ L) (K t : ℕ) :
    stepDecayLr L C K t * lam ≤ 1 := by
  have h1 : stepDecayLr L C K t ≤ stepDecayStageLr L C 1 := by
    rw [stepDecayLr_def, multistageLr_def]
    exact stepDecayStageLr_antitone hL hC1 (Nat.le_add_left 1 (t / K))
  have hstage1 : stepDecayStageLr L C 1 = 1 / L := by simp [stepDecayStageLr_def]
  calc stepDecayLr L C K t * lam
      ≤ (1 / L) * L := mul_le_mul (h1.trans_eq hstage1) hlamL hlam0 (by positivity)
    _ = 1 := one_div_mul_cancel hL.ne'

private lemma momentumProd_stage {L C β lam : ℝ} {K : ℕ} (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    momentumProd (stepDecayLr L C K) β lam ((ℓ - 1) * K) K =
      (heavyBallCompanion (stepDecayStageLr L C ℓ) β lam) ^ K := by
  refine momentumProd_const β lam ((ℓ - 1) * K) K fun i hi ↦ ?_
  rw [stepDecayLr_def, show (ℓ - 1) * K + i = K * (ℓ - 1) + i by ring]
  exact multistageLr_stage hℓ hi

private lemma l2_opNorm_real_suffix_le {L μ κ C β lam : ℝ} {n K T : ℕ}
    (hμ : 0 < μ) (hκ_def : κ = L / μ) (hκ : 4 ≤ κ)
    (hβ : β = (1 - 1 / Real.sqrt κ) ^ 2)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ) (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)))
    (hlam : lam ∈ Set.Icc μ L) {s : ℕ} (hsT : s ≤ T)
    (hreal : s < T → stepDecayLr L C K s * lam ≤ (1 - Real.sqrt β) ^ 2) :
    ‖momentumProd (stepDecayLr L C K) β lam s (T - s)‖ ≤ 16 * Real.sqrt κ := by
  have hsqrt2 : 2 ≤ Real.sqrt κ := two_le_sqrt_of_four_le hκ
  have hlam0 : 0 ≤ lam := hμ.le.trans hlam.1
  rcases eq_or_lt_of_le hsT with rfl | hlt
  · simp only [Nat.sub_self, momentumProd_zero]
    exact Matrix.l2_opNorm_one_le.trans (by linarith)
  · rcases stepDecay_beta_props hκ hβ with ⟨hβ_mem, _, _⟩
    have hL_pos : 0 < L := by linarith [hμ, hlam.1, hlam.2]
    have hk1 : 1 ≤ T - s := by omega
    have hend : s + (T - s) - 1 = T - 1 := by omega
    have hinv_sq := stepDecay_final_inv_sqrt_discriminant_sq_le
      hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req hlam
    have hΔ_ne : (1 + β - stepDecayLr L C K (s + (T - s) - 1) * lam) ^ 2 - 4 * β ≠ 0 := by
      rw [hend]
      rcases stepDecay_one_le_stages_and_length hκ hC1 hT_eq hK_eq hT_req with ⟨_, hK1, hn1⟩
      have hTm1 : stepDecayLr L C K (T - 1) = stepDecayStageLr L C n := by
        have h1 : n * K = K * (n - 1) + K :=
          calc n * K = (n - 1 + 1) * K := by rw [Nat.sub_add_cancel hn1]
            _ = K * (n - 1) + K := by ring
        rw [stepDecayLr_def, show T - 1 = K * (n - 1) + (K - 1) by omega]
        exact multistageLr_stage hn1 (by omega)
      rw [hTm1]
      exact (stepDecay_final_discriminant_pos hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req hlam).ne'
    have hbound := l2_opNorm_momentumProd_le_inv_sqrt hβ_mem hlam0 hk1
      (fun i _ ↦ stepDecayLr_nonneg hL_pos (by linarith) K _)
      (fun i j hij _ ↦ stepDecayLr_antitone hL_pos hC1 K (Nat.add_le_add_left hij s))
      (hreal hlt) hΔ_ne
    rw [hend] at hbound
    have hρ_le1 : momentumSpectralRadius (stepDecayLr L C K (T - 1)) β lam ≤ 1 :=
      momentumSpectralRadius_le_one (by linarith [hβ_mem.1]) hβ_mem.2.le
        (mul_nonneg (stepDecayLr_nonneg hL_pos (by linarith) K _) hlam0)
        (stepDecayLr_mul_lam_le_one hL_pos hC1 hlam0 hlam.2 K _)
    have hpow1 : momentumSpectralRadius (stepDecayLr L C K (T - 1)) β lam ^ (T - s) ≤ 1 :=
      pow_le_one₀ (momentumSpectralRadius_nonneg _ _ _) hρ_le1
    have hfac_le : 8 / Real.sqrt |(1 + β - stepDecayLr L C K (T - 1) * lam) ^ 2 - 4 * β| ≤
        16 * Real.sqrt κ := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      calc (8 / Real.sqrt |(1 + β - stepDecayLr L C K (T - 1) * lam) ^ 2 - 4 * β|) ^ 2
          ≤ 256 * κ := hinv_sq
        _ = (16 * Real.sqrt κ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    calc ‖momentumProd (stepDecayLr L C K) β lam s (T - s)‖
        ≤ (8 / Real.sqrt |(1 + β - stepDecayLr L C K (T - 1) * lam) ^ 2 - 4 * β|) * 1 :=
          hbound.trans (mul_le_mul_of_nonneg_left hpow1 (by positivity))
      _ ≤ 16 * Real.sqrt κ := by linarith

private lemma l2_opNorm_complex_stages_le_one {L C κ β lam : ℝ} {K T : ℕ}
    (hL : 0 < L) (hκ : 4 ≤ κ) (hβ : β = (1 - 1 / Real.sqrt κ) ^ 2)
    (hC1 : 1 < C) (hK : 1 ≤ K) (hKT : K ≤ T)
    (hlam0 : 0 ≤ lam) (hlamL : lam ≤ L)
    (hstage1 : Real.sqrt κ * Real.log (8 * (T : ℝ)) ≤ (K : ℝ))
    (a d : ℕ) (ha : 1 ≤ a)
    (hcomp : ∀ r < d, (1 - Real.sqrt β) ^ 2 ≤ stepDecayStageLr L C (a + r) * lam) :
    ‖momentumProd (stepDecayLr L C K) β lam ((a - 1) * K) (d * K)‖ ≤ 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show (d + 1) * K = d * K + K by ring, momentumProd_add]
    have hstart : (a - 1) * K + d * K = (a + d - 1) * K := by
      rw [show a + d - 1 = (a - 1) + d by omega, Nat.add_mul]
    rw [hstart, momentumProd_stage (a + d) (by omega)]
    have h1 := ih fun r hr ↦ hcomp r (Nat.lt_succ_of_lt hr)
    have hη1 : stepDecayStageLr L C (a + d) * lam ≤ 1 := by
      have hle := stepDecayStageLr_antitone hL hC1 (by omega : 1 ≤ a + d)
      have hs1 : stepDecayStageLr L C 1 = 1 / L := by simp [stepDecayStageLr_def]
      calc stepDecayStageLr L C (a + d) * lam ≤ (1 / L) * L :=
            mul_le_mul (hle.trans_eq hs1) hlamL hlam0 (by positivity)
        _ = 1 := one_div_mul_cancel hL.ne'
    have h2 := l2_opNorm_momentumMatrix_pow_stage_le_one hκ hβ hK hKT
      (hcomp d (Nat.lt_succ_self d)) hη1 hstage1
    have hnn : 0 ≤ ‖momentumProd (stepDecayLr L C K) β lam ((a - 1) * K) (d * K)‖ :=
      norm_nonneg _
    exact (Matrix.l2_opNorm_mul _ _).trans (by nlinarith)

private lemma exists_first_real_stage (L C b lam : ℝ) (a n : ℕ) (han : a ≤ n + 1) :
    ∃ s, a ≤ s ∧ s ≤ n + 1 ∧
      (∀ ℓ, a ≤ ℓ → ℓ < s → b < stepDecayStageLr L C ℓ * lam) ∧
      (s ≤ n → stepDecayStageLr L C s * lam ≤ b) := by
  classical
  by_cases hex : ∃ ℓ ∈ Finset.Icc a n, stepDecayStageLr L C ℓ * lam ≤ b
  · let S := (Finset.Icc a n).filter fun ℓ ↦ stepDecayStageLr L C ℓ * lam ≤ b
    have hS_ne : S.Nonempty := by
      rcases hex with ⟨ℓ, hℓ_mem, hℓ_le⟩
      exact ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ_mem, hℓ_le⟩⟩
    let s := S.min' hS_ne
    have hs_mem : s ∈ S := Finset.min'_mem S hS_ne
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hs_mem).1 with ⟨has, hsn⟩
    refine ⟨s, has, by omega, fun ℓ haℓ hℓs ↦ ?_, fun _ ↦ (Finset.mem_filter.mp hs_mem).2⟩
    by_contra hle
    exact not_le_of_gt hℓs (Finset.min'_le S ℓ
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨haℓ, by omega⟩, not_lt.mp hle⟩))
  · refine ⟨n + 1, han, le_rfl, fun ℓ haℓ hℓ ↦ ?_, fun h ↦ absurd h (by omega)⟩
    by_contra hle
    exact hex ⟨ℓ, Finset.mem_Icc.mpr ⟨haℓ, by omega⟩, not_lt.mp hle⟩

/-- Bias mode-product squared norm bound over `0..T`:
`‖momentumProd (stepDecayLr L C K) β lam 0 T‖ ^ 2 ≤ 256 * κ * (8 * K * (1 - 1 / √κ) ^ K) ^ 2`. -/
theorem l2_opNorm_sq_momentumProd_zero_T_le {L μ κ C β lam : ℝ} {n K T : ℕ}
    (hμ : 0 < μ) (hκ_def : κ = L / μ) (hκ : 4 ≤ κ)
    (hβ : β = (1 - 1 / Real.sqrt κ) ^ 2)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ) (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)))
    (hlam : lam ∈ Set.Icc μ L) :
    ‖momentumProd (stepDecayLr L C K) β lam 0 T‖ ^ 2 ≤
      256 * κ * (8 * (K : ℝ) * (1 - 1 / Real.sqrt κ) ^ K) ^ 2 := by
  rcases stepDecay_one_le_stages_and_length hκ hC1 hT_eq hK_eq hT_req with ⟨_, hK1, hn1⟩
  rcases stepDecay_beta_props hκ hβ with ⟨hβ_mem, hsqrt_β, h1s⟩
  have hlam0 : 0 ≤ lam := hμ.le.trans hlam.1
  have hL_eq : L = κ * μ := by rw [hκ_def, div_mul_cancel₀ _ hμ.ne']
  have hL_pos : 0 < L := by rw [hL_eq]; positivity
  have hKT : K ≤ T := by rw [hT_eq]; exact Nat.le_mul_of_pos_left K hn1
  have hsqrt2 : 2 ≤ Real.sqrt κ := two_le_sqrt_of_four_le hκ
  have h1m_nn : 0 ≤ 1 - 1 / Real.sqrt κ := by
    have : 1 / Real.sqrt κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hsqrt2
    linarith
  have hstage1_norm : ‖momentumProd (stepDecayLr L C K) β lam 0 K‖ ≤
      8 * (K : ℝ) * (1 - 1 / Real.sqrt κ) ^ K := by
    have h0K : 0 = (1 - 1) * K := by simp
    rw [h0K, momentumProd_stage 1 (le_refl 1)]
    have hs1 : stepDecayStageLr L C 1 = 1 / L := by simp [stepDecayStageLr_def]
    have hη_ge : (1 - Real.sqrt β) ^ 2 ≤ stepDecayStageLr L C 1 * lam := by
      rw [h1s, hs1, hκ_def]
      have : 1 / (L / μ) = (1 / L) * μ := by field_simp [hL_pos.ne', hμ.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_left hlam.1 (by positivity)
    have hη_le1 : stepDecayStageLr L C 1 * lam ≤ 1 := by
      rw [hs1]
      exact (mul_le_mul_of_nonneg_left hlam.2 (by positivity)).trans_eq
        (one_div_mul_cancel hL_pos.ne')
    have hΔ_le0 : momentumDiscriminant (stepDecayStageLr L C 1) β lam ≤ 0 := by
      rw [momentumDiscriminant_eq_mul (by linarith [hβ_mem.1])]
      have hs : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hη_ge) (by nlinarith)
    have hfrob := frobenius_norm_momentumMatrix_pow_le_linear hβ_mem.1 hβ_mem.2.le
      ((sq_nonneg _).trans hη_ge) hη_le1 hK1
    calc ‖(heavyBallCompanion (stepDecayStageLr L C 1) β lam) ^ K‖
        ≤ 8 * (K : ℝ) * momentumSpectralRadius (stepDecayStageLr L C 1) β lam ^ K :=
          (l2_opNorm_le_frobenius_fin2 _).trans hfrob
      _ = 8 * (K : ℝ) * (1 - 1 / Real.sqrt κ) ^ K := by
          rw [momentumSpectralRadius_eq_complex (by linarith [hβ_mem.1]) hΔ_le0, hsqrt_β]
  have hnorm_le : ‖momentumProd (stepDecayLr L C K) β lam 0 T‖ ≤
      16 * Real.sqrt κ * (8 * (K : ℝ) * (1 - 1 / Real.sqrt κ) ^ K) := by
    rcases eq_or_lt_of_le hn1 with rfl | hn_gt1
    · have hTK : T = K := by simpa using hT_eq
      rw [hTK]
      exact hstage1_norm.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    · obtain ⟨s, h2s, hsn1, hcomp, hreal_s⟩ :=
        exists_first_real_stage L C ((1 - Real.sqrt β) ^ 2) lam 2 n (by omega)
      have hsn : s ≤ n := by
        by_contra hgt
        have hs_eq : s = n + 1 := by omega
        have hgt_n := hcomp n hn_gt1 (by omega)
        have hle_n : stepDecayStageLr L C n * lam ≤ (1 - Real.sqrt β) ^ 2 :=
          (stepDecay_final_stageLr_mul_le hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req hlam).trans
            (by linarith [sq_nonneg (1 - Real.sqrt β)])
        linarith
      have hsplit1 : T = K + ((s - 2) * K + (T - (s - 1) * K)) := by
        have hsK : (s - 1) * K ≤ T := by rw [hT_eq]; exact Nat.mul_le_mul_right K (by omega)
        have : K + (s - 2) * K = (s - 1) * K := by
          rw [show s - 1 = 1 + (s - 2) by omega, Nat.add_mul, one_mul]
        omega
      have hprod_eq : momentumProd (stepDecayLr L C K) β lam 0 T =
          momentumProd (stepDecayLr L C K) β lam ((s - 1) * K) (T - (s - 1) * K) *
            (momentumProd (stepDecayLr L C K) β lam K ((s - 2) * K) *
              momentumProd (stepDecayLr L C K) β lam 0 K) := by
        conv_lhs => rw [hsplit1, momentumProd_add, zero_add, momentumProd_add]
        have hstart : K + (s - 2) * K = (s - 1) * K := by
          rw [show s - 1 = 1 + (s - 2) by omega, Nat.add_mul, one_mul]
        rw [hstart, Matrix.mul_assoc]
      have hmid_le1 : ‖momentumProd (stepDecayLr L C K) β lam K ((s - 2) * K)‖ ≤ 1 := by
        simpa only [Nat.reduceSub, one_mul] using
          l2_opNorm_complex_stages_le_one hL_pos hκ hβ hC1 hK1 hKT hlam0 hlam.2
            (stepDecay_stageLength_ge_sqrt_mul_log hκ hC1 hCT hK_eq hT_req) 2 (s - 2) (by omega)
            (fun r hr ↦ (hcomp (2 + r) (by omega) (by omega)).le)
      have hsuf_le : ‖momentumProd (stepDecayLr L C K) β lam ((s - 1) * K) (T - (s - 1) * K)‖ ≤
          16 * Real.sqrt κ := by
        refine l2_opNorm_real_suffix_le hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req hlam
          (by rw [hT_eq]; exact Nat.mul_le_mul_right K (by omega)) fun _ ↦ ?_
        have hlr : stepDecayLr L C K ((s - 1) * K) = stepDecayStageLr L C s := by
          rw [stepDecayLr_def, show (s - 1) * K = K * (s - 1) + 0 by ring]
          exact multistageLr_stage (by omega) hK1
        rw [hlr]; exact hreal_s hsn
      rw [hprod_eq]
      have h12 : ‖momentumProd (stepDecayLr L C K) β lam K ((s - 2) * K) *
          momentumProd (stepDecayLr L C K) β lam 0 K‖ ≤
          8 * (K : ℝ) * (1 - 1 / Real.sqrt κ) ^ K := by
        calc ‖momentumProd (stepDecayLr L C K) β lam K ((s - 2) * K) *
                momentumProd (stepDecayLr L C K) β lam 0 K‖
            ≤ ‖momentumProd (stepDecayLr L C K) β lam K ((s - 2) * K)‖ *
                ‖momentumProd (stepDecayLr L C K) β lam 0 K‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ 1 * (8 * (K : ℝ) * (1 - 1 / Real.sqrt κ) ^ K) :=
              mul_le_mul hmid_le1 hstage1_norm (norm_nonneg _) zero_le_one
          _ = 8 * (K : ℝ) * (1 - 1 / Real.sqrt κ) ^ K := one_mul _
      calc ‖momentumProd (stepDecayLr L C K) β lam ((s - 1) * K) (T - (s - 1) * K) *
              (momentumProd (stepDecayLr L C K) β lam K ((s - 2) * K) *
                momentumProd (stepDecayLr L C K) β lam 0 K)‖
          ≤ ‖momentumProd (stepDecayLr L C K) β lam ((s - 1) * K) (T - (s - 1) * K)‖ *
              ‖momentumProd (stepDecayLr L C K) β lam K ((s - 2) * K) *
                momentumProd (stepDecayLr L C K) β lam 0 K‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (16 * Real.sqrt κ) * (8 * (K : ℝ) * (1 - 1 / Real.sqrt κ) ^ K) :=
            mul_le_mul hsuf_le h12 (norm_nonneg _) (by positivity)
  calc ‖momentumProd (stepDecayLr L C K) β lam 0 T‖ ^ 2
      ≤ (16 * Real.sqrt κ * (8 * (K : ℝ) * (1 - 1 / Real.sqrt κ) ^ K)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = 256 * κ * (8 * (K : ℝ) * (1 - 1 / Real.sqrt κ) ^ K) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring

/-- Exponential upper bound on the bias prefactor:
`2 * (256 * κ * (8 * K * (1 - 1 / √κ) ^ K) ^ 2) ≤
  exp (15 * log 2 + 2 * log T + 2 * log κ - 2 * T / (√κ * log_C (T * √κ)))`. -/
theorem stepDecay_bias_exp_le {κ C : ℝ} {n K T : ℕ}
    (hκ : 4 ≤ κ) (hC1 : 1 < C) (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    2 * (256 * κ * (8 * (K : ℝ) * (1 - 1 / Real.sqrt κ) ^ K) ^ 2) ≤
      Real.exp (15 * Real.log 2 + 2 * Real.log (T : ℝ) + 2 * Real.log κ -
        2 * (T : ℝ) / (Real.sqrt κ * Real.logb C ((T : ℝ) * Real.sqrt κ))) := by
  rcases stepDecay_one_le_stages_and_length hκ hC1 hT_eq hK_eq hT_req with ⟨hlogb_pos, hK1, hn1⟩
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hT_req
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hKT : (K : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (by rw [hT_eq]; exact Nat.le_mul_of_pos_left K hn1 : K ≤ T)
  have hsqrt2 : 2 ≤ Real.sqrt κ := two_le_sqrt_of_four_le hκ
  have hsqrt_pos : 0 < Real.sqrt κ := by linarith
  have hinv_le : 1 / Real.sqrt κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hsqrt2
  have hbase_le : 1 - 1 / Real.sqrt κ ≤ Real.exp (-(1 / Real.sqrt κ)) := by
    linarith [Real.add_one_le_exp (-(1 / Real.sqrt κ))]
  have hpow_le : ((1 - 1 / Real.sqrt κ) ^ K) ^ 2 ≤
      Real.exp (-(2 * (T : ℝ) / (Real.sqrt κ * Real.logb C ((T : ℝ) * Real.sqrt κ)))) := by
    rw [← pow_mul]
    calc (1 - 1 / Real.sqrt κ) ^ (K * 2)
        ≤ Real.exp (-(1 / Real.sqrt κ)) ^ (K * 2) :=
          pow_le_pow_left₀ (by linarith) hbase_le (K * 2)
      _ = Real.exp (-(2 * (K : ℝ) / Real.sqrt κ)) := by
          rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
      _ = Real.exp (-(2 * (T : ℝ) / (Real.sqrt κ * Real.logb C ((T : ℝ) * Real.sqrt κ)))) := by
          rw [hK_eq]; congr 1; field_simp [hsqrt_pos.ne', hlogb_pos.ne']
  have hexp_split :
      Real.exp (15 * Real.log 2 + 2 * Real.log (T : ℝ) + 2 * Real.log κ -
        2 * (T : ℝ) / (Real.sqrt κ * Real.logb C ((T : ℝ) * Real.sqrt κ))) =
      2 ^ 15 * (T : ℝ) ^ 2 * κ ^ 2 *
        Real.exp (-(2 * (T : ℝ) / (Real.sqrt κ * Real.logb C ((T : ℝ) * Real.sqrt κ)))) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add]
    have h15 : Real.exp (15 * Real.log 2) = (2 : ℝ) ^ 15 := by
      rw [show (15 : ℝ) = (15 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hTsq : Real.exp (2 * Real.log (T : ℝ)) = (T : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hT_pos]
    have hκsq : Real.exp (2 * Real.log κ) = κ ^ 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [h15, hTsq, hκsq]
  rw [hexp_split]
  have hcoef : 2 * 256 * 64 * κ * (K : ℝ) ^ 2 ≤ 2 ^ 15 * (T : ℝ) ^ 2 * κ ^ 2 := by
    have hK2 : (K : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg K) hKT 2
    have hκ2 : κ ≤ κ ^ 2 := by nlinarith
    have hnum : (2 : ℝ) * 256 * 64 = 2 ^ 15 := by norm_num
    calc 2 * 256 * 64 * κ * (K : ℝ) ^ 2
        = 2 ^ 15 * κ * (K : ℝ) ^ 2 := by rw [hnum]
      _ ≤ 2 ^ 15 * κ ^ 2 * (T : ℝ) ^ 2 :=
          mul_le_mul (by linarith) hK2 (by positivity) (by positivity)
      _ = 2 ^ 15 * (T : ℝ) ^ 2 * κ ^ 2 := by ring
  calc 2 * (256 * κ * (8 * (K : ℝ) * (1 - 1 / Real.sqrt κ) ^ K) ^ 2)
      = (2 * 256 * 64 * κ * (K : ℝ) ^ 2) * (((1 - 1 / Real.sqrt κ) ^ K) ^ 2) := by ring
    _ ≤ (2 ^ 15 * (T : ℝ) ^ 2 * κ ^ 2) *
          Real.exp (-(2 * (T : ℝ) / (Real.sqrt κ * Real.logb C ((T : ℝ) * Real.sqrt κ)))) :=
        mul_le_mul hcoef hpow_le (by positivity) (by positivity)

/-! ### 2. Four-Regime Variance Mode-Product Bound and Summed Variance Bound -/

private lemma pow_one_sub_le_inv {x : ℝ} {K : ℕ} (hx1 : x ≤ 1) {A : ℝ}
    (hA : 0 < A) (hlog : Real.log A ≤ 2 * (K : ℝ) * x) :
    (1 - x) ^ (2 * K) ≤ A⁻¹ := by
  have hbase : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  calc (1 - x) ^ (2 * K)
      ≤ Real.exp (-x) ^ (2 * K) := pow_le_pow_left₀ (by linarith) hbase (2 * K)
    _ = Real.exp (-(2 * (K : ℝ) * x)) := by
        rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    _ ≤ Real.exp (-Real.log A) := Real.exp_le_exp.mpr (neg_le_neg hlog)
    _ = A⁻¹ := by rw [Real.exp_neg, Real.exp_log hA]


private lemma stepDecay_complex_partial_stage
    {L μ κ C β lam : ℝ} {n K T t : ℕ}
    (hμ : 0 < μ) (hκ_def : κ = L / μ) (hκ : 4 ≤ κ)
    (hβ : β = (1 - 1 / Real.sqrt κ) ^ 2)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ) (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)))
    (hlam : lam ∈ Set.Icc μ L) (ht : t < T)
    (hcomp_t : 1 / κ < stepDecayLr L C K t * lam) :
    1 ≤ K ∧ K ≤ T ∧ (0 : ℝ) < (T : ℝ) ∧ 0 < L ∧ 1 ≤ stepDecayAuxH C κ T ∧
      2 ≤ Real.sqrt κ ∧ 0 ≤ stepDecayLr L C K t * lam ∧ stepDecayLr L C K t * lam ≤ 1 ∧
      t < (t / K + 1) * K ∧ t / K + 1 < n ∧
      (t / K + 1) * K - (t + 1) ≤ K ∧
      ‖momentumProd (stepDecayLr L C K) β lam (t + 1) ((t / K + 1) * K - (t + 1))‖ ≤
        8 * (K : ℝ) := by
  rcases stepDecay_one_le_stages_and_length hκ hC1 hT_eq hK_eq hT_req with ⟨_, hK1, hn1⟩
  rcases stepDecay_beta_props hκ hβ with ⟨hβ_mem, _, h1s⟩
  have hlam0 : 0 ≤ lam := hμ.le.trans hlam.1
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hT_req
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hsqrt2 : 2 ≤ Real.sqrt κ := two_le_sqrt_of_four_le hκ
  have hL_pos : 0 < L := by
    have : L = κ * μ := by rw [hκ_def, div_mul_cancel₀ _ hμ.ne']
    rw [this]; positivity
  have hh1 : 1 ≤ stepDecayAuxH C κ T := one_le_stepDecayAuxH hκ hC1 hCT hT_req
  have hKT : K ≤ T := by rw [hT_eq]; exact Nat.le_mul_of_pos_left K hn1
  have hC_pos : 0 < C := by linarith
  have hηt_nn : 0 ≤ stepDecayLr L C K t * lam :=
    mul_nonneg (stepDecayLr_nonneg hL_pos hC_pos K t) hlam0
  have hηt_le1 : stepDecayLr L C K t * lam ≤ 1 :=
    stepDecayLr_mul_lam_le_one hL_pos hC1 hlam0 hlam.2 K t
  set ℓ_t : ℕ := t / K + 1 with hℓt_def
  have hℓt_ge1 : 1 ≤ ℓ_t := Nat.le_add_left 1 (t / K)
  have ht_lt_ℓtK : t < ℓ_t * K := by
    rw [hℓt_def, mul_comm]
    have hmod := Nat.div_add_mod t K
    have hrem := Nat.mod_lt t (by omega : 0 < K)
    linarith
  have hℓt_le_n : ℓ_t ≤ n := by
    have hdiv : t / K < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr (ht.trans_eq hT_eq)
    omega
  have hηt_eq : stepDecayLr L C K t = stepDecayStageLr L C ℓ_t := by
    rw [stepDecayLr_def, multistageLr_def]
  have hℓt_lt_n : ℓ_t < n := by
    by_contra hge
    have hℓ_eq : ℓ_t = n := by omega
    have hle_n := stepDecay_final_stageLr_mul_le hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req hlam
    rw [h1s] at hle_n
    rw [hηt_eq, hℓ_eq] at hcomp_t
    have : 0 < 1 / κ := by positivity
    linarith
  set m₀ : ℕ := ℓ_t * K - (t + 1)
  have hm₀_le_K : m₀ ≤ K := by
    have ht_ge : (t / K) * K ≤ t := Nat.div_mul_le_self t K
    have hℓtK : ℓ_t * K = (t / K) * K + K := by rw [hℓt_def, Nat.add_mul, one_mul]
    omega
  have hpart_eq : momentumProd (stepDecayLr L C K) β lam (t + 1) m₀ =
      (heavyBallCompanion (stepDecayStageLr L C ℓ_t) β lam) ^ m₀ := by
    refine momentumProd_const β lam (t + 1) m₀ fun i hi ↦ ?_
    have hidx : t + 1 + i = K * (ℓ_t - 1) + ((t % K) + 1 + i) := by
      have hdiv := Nat.div_add_mod t K
      have : K * (ℓ_t - 1) = K * (t / K) := by rw [hℓt_def, Nat.add_sub_cancel]
      omega
    have hrem_lt : (t % K) + 1 + i < K := by
      have hdiv := Nat.div_add_mod t K
      have : K * (t / K) + K = ℓ_t * K := by rw [hℓt_def]; ring
      omega
    rw [stepDecayLr_def, hidx]
    exact multistageLr_stage hℓt_ge1 hrem_lt
  have hpart_norm : ‖momentumProd (stepDecayLr L C K) β lam (t + 1) m₀‖ ≤ 8 * (K : ℝ) := by
    rw [hpart_eq]
    have hnn' : 0 ≤ stepDecayStageLr L C ℓ_t * lam := hηt_eq ▸ hηt_nn
    have hle1' : stepDecayStageLr L C ℓ_t * lam ≤ 1 := hηt_eq ▸ hηt_le1
    exact l2_opNorm_momentumMatrix_pow_le_eight_mul hβ_mem.1 hβ_mem.2.le hnn' hle1'
      hK1 hm₀_le_K
  exact ⟨hK1, hKT, hT_pos, hL_pos, hh1, hsqrt2, hηt_nn, hηt_le1, ht_lt_ℓtK, hℓt_lt_n,
    hm₀_le_K, hpart_norm⟩

private lemma stepDecay_var_mode_small_complex
    {L μ κ C β lam : ℝ} {n K T t : ℕ}
    (hμ : 0 < μ) (hκ_def : κ = L / μ) (hκ : 4 ≤ κ)
    (hβ : β = (1 - 1 / Real.sqrt κ) ^ 2)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ) (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)))
    (hlam : lam ∈ Set.Icc μ L) (ht : t < T)
    (hcomp_t : 1 / κ < stepDecayLr L C K t * lam)
    (hsmall_comp : stepDecayLr L C K t * lam ≤ C / κ) :
    stepDecayLr L C K t ^ 2 * lam ^ 2 *
        ‖momentumProd (stepDecayLr L C K) β lam (t + 1) (T - 1 - t)‖ ^ 2 ≤
      256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 / (T : ℝ) ^ 2 := by
  obtain ⟨hK1, hKT, hT_pos, hL_pos, hh1, hsqrt2, hηt_nn, _, ht_lt_ℓtK, hℓt_lt_n, hm₀_le_K,
    hpart_norm⟩ := stepDecay_complex_partial_stage hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req
      hlam ht hcomp_t
  rcases stepDecay_beta_props hκ hβ with ⟨hβ_mem, hsqrt_β, h1s⟩
  have hlam0 : 0 ≤ lam := hμ.le.trans hlam.1
  have hsqrt_pos : 0 < Real.sqrt κ := by linarith
  have hKT_real : (K : ℝ) ≤ (T : ℝ) := by exact_mod_cast hKT
  have hC_pos : 0 < C := by linarith
  have hκ_pos : 0 < κ := by linarith
  set ℓ_t : ℕ := t / K + 1 with hℓt_def
  have hℓt_ge1 : 1 ≤ ℓ_t := Nat.le_add_left 1 (t / K)
  have hηt_eq : stepDecayLr L C K t = stepDecayStageLr L C ℓ_t := by
    rw [stepDecayLr_def, multistageLr_def]
  set m₀ : ℕ := ℓ_t * K - (t + 1) with hm₀_def
  set t_star : ℕ := ℓ_t * K with ht_star_def
  have ht_star_add_le : t_star + K ≤ T := by
    rw [hT_eq, ht_star_def, show ℓ_t * K + K = (ℓ_t + 1) * K by ring]
    exact Nat.mul_le_mul_right K hℓt_lt_n
  have hnext_gt : 1 / (C * κ) < stepDecayStageLr L C (ℓ_t + 1) * lam := by
    rw [stepDecayStageLr_succ hC_pos.ne' hℓt_ge1, div_mul_eq_mul_div,
      div_lt_div_iff₀ (mul_pos hC_pos hκ_pos) hC_pos]
    rw [hηt_eq] at hcomp_t
    have h1 : 1 < stepDecayStageLr L C ℓ_t * lam * κ := (div_lt_iff₀ hκ_pos).mp hcomp_t
    calc 1 * C < (stepDecayStageLr L C ℓ_t * lam * κ) * C :=
          mul_lt_mul_of_pos_right h1 hC_pos
      _ = stepDecayStageLr L C ℓ_t * lam * (C * κ) := by ring
  have hnext_le : stepDecayStageLr L C (ℓ_t + 1) * lam ≤ (1 - Real.sqrt β) ^ 2 := by
    rw [h1s, stepDecayStageLr_succ hC_pos.ne' hℓt_ge1, div_mul_eq_mul_div,
      div_le_iff₀ hC_pos]
    rw [hηt_eq] at hsmall_comp
    linarith [show 1 / κ * C = C / κ by ring]
  have hmid_stage : momentumProd (stepDecayLr L C K) β lam t_star K =
      (heavyBallCompanion (stepDecayStageLr L C (ℓ_t + 1)) β lam) ^ K := by
    simpa only [Nat.add_sub_cancel] using
      (momentumProd_stage (L := L) (C := C) (β := β) (lam := lam) (K := K) (ℓ_t + 1)
        (by omega))
  have hstage_next_nn : 0 ≤ stepDecayStageLr L C (ℓ_t + 1) * lam :=
    mul_nonneg (stepDecayStageLr_nonneg hL_pos hC_pos _) hlam0
  have hρ_next : momentumSpectralRadius (stepDecayStageLr L C (ℓ_t + 1)) β lam ≤
      1 - 1 / (4 * C * Real.sqrt κ) := by
    have h1b : stepDecayStageLr L C (ℓ_t + 1) * lam ≤ 1 + β := by
      have : (1 - Real.sqrt β) ^ 2 ≤ 1 + β := by
        rw [h1s]; linarith [show 1 / κ ≤ (1 / 4 : ℝ) from
          one_div_le_one_div_of_le (by norm_num) hκ, hβ_mem.1]
      linarith
    have hΔ_nn : 0 ≤ momentumDiscriminant (stepDecayStageLr L C (ℓ_t + 1)) β lam :=
      (momentumDiscriminant_nonneg_iff (by linarith [hβ_mem.1]) h1b).mpr hnext_le
    have hsub := momentumSpectralRadius_le_one_sub_quarter (by linarith [hβ_mem.1]) hβ_mem.2
      hstage_next_nn hΔ_nn h1b
    have h1ms : 1 - Real.sqrt β = 1 / Real.sqrt κ := by linarith
    rw [h1ms] at hsub
    have hdiv_ge : 1 / (4 * C * Real.sqrt κ) ≤
        stepDecayStageLr L C (ℓ_t + 1) * lam / (4 * (1 / Real.sqrt κ)) := by
      have h1 : 1 / (4 * C * Real.sqrt κ) = (1 / (C * κ)) / (4 * (1 / Real.sqrt κ)) := by
        field_simp [hsqrt_pos.ne', hC_pos.ne']
        rw [Real.sq_sqrt hκ_pos.le]
      rw [h1]
      exact div_le_div_of_nonneg_right hnext_gt.le (by positivity)
    linarith
  have h4C_ge1 : 1 ≤ 4 * C * Real.sqrt κ := by
    linarith [mul_le_mul hC1.le hsqrt2 zero_le_two hC_pos.le]
  have hx_le1 : 1 / (4 * C * Real.sqrt κ) ≤ 1 :=
    div_le_one_of_le₀ h4C_ge1 (by positivity)
  have h1m_nn : 0 ≤ 1 - 1 / (4 * C * Real.sqrt κ) := sub_nonneg.mpr hx_le1
  have hmid_norm : ‖momentumProd (stepDecayLr L C K) β lam t_star K‖ ≤
      8 * (T : ℝ) * (1 - 1 / (4 * C * Real.sqrt κ)) ^ K := by
    rw [hmid_stage]
    have hnext_le1 : stepDecayStageLr L C (ℓ_t + 1) * lam ≤ 1 := by
      have : (1 - Real.sqrt β) ^ 2 ≤ 1 := by
        rw [h1s]; linarith [show 1 / κ ≤ (1 / 4 : ℝ) from
          one_div_le_one_div_of_le (by norm_num) hκ]
      linarith
    have hfrob := (l2_opNorm_le_frobenius_fin2 _).trans
      (frobenius_norm_momentumMatrix_pow_le_linear hβ_mem.1 hβ_mem.2.le
        hstage_next_nn hnext_le1 hK1)
    have hpow_le : momentumSpectralRadius (stepDecayStageLr L C (ℓ_t + 1)) β lam ^ K ≤
        (1 - 1 / (4 * C * Real.sqrt κ)) ^ K :=
      pow_le_pow_left₀ (momentumSpectralRadius_nonneg _ _ _) hρ_next K
    calc ‖(heavyBallCompanion (stepDecayStageLr L C (ℓ_t + 1)) β lam) ^ K‖
        ≤ 8 * (K : ℝ) * (1 - 1 / (4 * C * Real.sqrt κ)) ^ K :=
          hfrob.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      _ ≤ 8 * (T : ℝ) * (1 - 1 / (4 * C * Real.sqrt κ)) ^ K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKT_real (by norm_num))
            (pow_nonneg h1m_nn K)
  have hsuf_norm : ‖momentumProd (stepDecayLr L C K) β lam (t_star + K) (T - (t_star + K))‖ ≤
      16 * Real.sqrt κ := by
    refine l2_opNorm_real_suffix_le hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req hlam
      ht_star_add_le fun _ ↦ ?_
    have hlr : stepDecayLr L C K (t_star + K) ≤ stepDecayStageLr L C (ℓ_t + 1) := by
      have h1 : stepDecayStageLr L C (ℓ_t + 1) = stepDecayLr L C K t_star := by
        rw [stepDecayLr_def, show t_star = K * ((ℓ_t + 1) - 1) + 0 by
          rw [ht_star_def, Nat.add_sub_cancel]; ring]
        exact (multistageLr_stage (by omega) hK1).symm
      rw [h1]
      exact stepDecayLr_antitone hL_pos hC1 K (Nat.le_add_right t_star K)
    exact (mul_le_mul_of_nonneg_right hlr hlam0).trans hnext_le
  have hpow_exp : (1 - 1 / (4 * C * Real.sqrt κ)) ^ (2 * K) ≤
      (2 ^ 12 * (T : ℝ) ^ 6)⁻¹ := by
    refine pow_one_sub_le_inv hx_le1 (by positivity) ?_
    have hreq5 := stepDecay_stageLength_ge_two_mul_C_sqrt_log hκ hC1 hCT hK_eq hT_req
    rw [show 2 * (K : ℝ) * (1 / (4 * C * Real.sqrt κ)) =
      (K : ℝ) / (2 * C * Real.sqrt κ) by ring, le_div_iff₀ (by positivity), mul_comm]
    exact hreq5
  have hprod_norm :
      ‖momentumProd (stepDecayLr L C K) β lam (t_star + K) (T - (t_star + K)) *
        momentumProd (stepDecayLr L C K) β lam t_star K *
        momentumProd (stepDecayLr L C K) β lam (t + 1) m₀‖ ^ 2 ≤
      2 ^ 20 * κ * (T : ℝ) ^ 4 * (1 - 1 / (4 * C * Real.sqrt κ)) ^ (2 * K) := by
    have hmul12 := (Matrix.l2_opNorm_mul
      (momentumProd (stepDecayLr L C K) β lam (t_star + K) (T - (t_star + K)))
      (momentumProd (stepDecayLr L C K) β lam t_star K)).trans
      (mul_le_mul hsuf_norm hmid_norm (norm_nonneg _) (by positivity))
    have hmul := (Matrix.l2_opNorm_mul _
      (momentumProd (stepDecayLr L C K) β lam (t + 1) m₀)).trans
      (mul_le_mul hmul12 hpart_norm (norm_nonneg _) (by positivity))
    have hKT_8 : 8 * (K : ℝ) ≤ 8 * (T : ℝ) := mul_le_mul_of_nonneg_left hKT_real (by norm_num)
    have hmul' : ‖momentumProd (stepDecayLr L C K) β lam (t_star + K) (T - (t_star + K)) *
        momentumProd (stepDecayLr L C K) β lam t_star K *
        momentumProd (stepDecayLr L C K) β lam (t + 1) m₀‖ ≤
        16 * Real.sqrt κ * (8 * (T : ℝ) * (1 - 1 / (4 * C * Real.sqrt κ)) ^ K) *
          (8 * (T : ℝ)) :=
      hmul.trans (mul_le_mul_of_nonneg_left hKT_8
        (mul_nonneg (by positivity) (mul_nonneg (by positivity) (pow_nonneg h1m_nn K))))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hmul' 2
    calc ‖momentumProd (stepDecayLr L C K) β lam (t_star + K) (T - (t_star + K)) *
            momentumProd (stepDecayLr L C K) β lam t_star K *
            momentumProd (stepDecayLr L C K) β lam (t + 1) m₀‖ ^ 2
        ≤ (16 * Real.sqrt κ * (8 * (T : ℝ) * (1 - 1 / (4 * C * Real.sqrt κ)) ^ K) *
            (8 * (T : ℝ))) ^ 2 := hsq
      _ = 2 ^ 20 * κ * (T : ℝ) ^ 4 * (1 - 1 / (4 * C * Real.sqrt κ)) ^ (2 * K) := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hκ_pos.le, ← pow_mul,
            mul_comm K 2]; ring
  have hη_sq : (stepDecayLr L C K t * lam) ^ 2 ≤ C ^ 2 / κ ^ 2 := by
    simpa [div_pow] using pow_le_pow_left₀ hηt_nn hsmall_comp 2
  have hV_bound : stepDecayLr L C K t ^ 2 * lam ^ 2 *
      ‖momentumProd (stepDecayLr L C K) β lam (t_star + K) (T - (t_star + K)) *
        momentumProd (stepDecayLr L C K) β lam t_star K *
        momentumProd (stepDecayLr L C K) β lam (t + 1) m₀‖ ^ 2 ≤
      256 * C ^ 2 / ((T : ℝ) ^ 2 * κ) := by
    calc stepDecayLr L C K t ^ 2 * lam ^ 2 *
            ‖momentumProd (stepDecayLr L C K) β lam (t_star + K) (T - (t_star + K)) *
              momentumProd (stepDecayLr L C K) β lam t_star K *
              momentumProd (stepDecayLr L C K) β lam (t + 1) m₀‖ ^ 2
        = (stepDecayLr L C K t * lam) ^ 2 *
            ‖momentumProd (stepDecayLr L C K) β lam (t_star + K) (T - (t_star + K)) *
              momentumProd (stepDecayLr L C K) β lam t_star K *
              momentumProd (stepDecayLr L C K) β lam (t + 1) m₀‖ ^ 2 := by ring
      _ ≤ (C ^ 2 / κ ^ 2) * (2 ^ 20 * κ * (T : ℝ) ^ 4 * (2 ^ 12 * (T : ℝ) ^ 6)⁻¹) :=
          mul_le_mul hη_sq
            (hprod_norm.trans (mul_le_mul_of_nonneg_left hpow_exp (by positivity)))
            (by positivity) (by positivity)
      _ = 256 * C ^ 2 / ((T : ℝ) ^ 2 * κ) := by
          field_simp [hT_pos.ne', hκ_pos.ne']; ring
  have hfinal : 256 * C ^ 2 / ((T : ℝ) ^ 2 * κ) ≤
      256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 / (T : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh2 : 1 ≤ stepDecayAuxH C κ T ^ 2 := one_le_pow₀ hh1
    calc 256 * C ^ 2 * (T : ℝ) ^ 2
        = (256 * C ^ 2 * (T : ℝ) ^ 2) * 1 * 1 := by ring
      _ ≤ (256 * C ^ 2 * (T : ℝ) ^ 2) * stepDecayAuxH C κ T ^ 2 * κ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hh2 (by positivity))
            (by linarith : 1 ≤ κ) (by positivity) (by positivity)
      _ = 256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 * ((T : ℝ) ^ 2 * κ) := by ring
  have hsplit : T - 1 - t = m₀ + (K + (T - (t_star + K))) := by omega
  have hstart1 : t + 1 + m₀ = t_star := by omega
  rw [hsplit, momentumProd_add, hstart1, momentumProd_add]
  exact hV_bound.trans hfinal

private lemma stepDecay_var_mode_large_complex
    {L μ κ C β lam : ℝ} {n K T t : ℕ}
    (hμ : 0 < μ) (hκ_def : κ = L / μ) (hκ : 4 ≤ κ)
    (hβ : β = (1 - 1 / Real.sqrt κ) ^ 2)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ) (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)))
    (hlam : lam ∈ Set.Icc μ L) (ht : t < T)
    (hcomp_t : 1 / κ < stepDecayLr L C K t * lam)
    (hbig_comp : C / κ < stepDecayLr L C K t * lam) :
    stepDecayLr L C K t ^ 2 * lam ^ 2 *
        ‖momentumProd (stepDecayLr L C K) β lam (t + 1) (T - 1 - t)‖ ^ 2 ≤
      256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 / (T : ℝ) ^ 2 := by
  obtain ⟨hK1, hKT, hT_pos, hL_pos, hh1, hsqrt2, hηt_nn, hηt_le1, ht_lt_ℓtK, hℓt_lt_n,
    hm₀_le_K, hpart_norm⟩ := stepDecay_complex_partial_stage hμ hκ_def hκ hβ hC1 hCT hT_eq
      hK_eq hT_req hlam ht hcomp_t
  rcases stepDecay_beta_props hκ hβ with ⟨hβ_mem, hsqrt_β, h1s⟩
  have hlam0 : 0 ≤ lam := hμ.le.trans hlam.1
  have hKT_real : (K : ℝ) ≤ (T : ℝ) := by exact_mod_cast hKT
  have hC_pos : 0 < C := by linarith
  have hκ_pos : 0 < κ := by linarith
  set ℓ_t : ℕ := t / K + 1 with hℓt_def
  have hℓt_ge1 : 1 ≤ ℓ_t := Nat.le_add_left 1 (t / K)
  have hηt_eq : stepDecayLr L C K t = stepDecayStageLr L C ℓ_t := by
    rw [stepDecayLr_def, multistageLr_def]
  set m₀ : ℕ := ℓ_t * K - (t + 1) with hm₀_def
  have hnext_comp : (1 - Real.sqrt β) ^ 2 < stepDecayStageLr L C (ℓ_t + 1) * lam := by
    rw [h1s, stepDecayStageLr_succ hC_pos.ne' hℓt_ge1, div_mul_eq_mul_div,
      lt_div_iff₀ hC_pos]
    rw [hηt_eq] at hbig_comp
    linarith [show 1 / κ * C = C / κ by ring]
  obtain ⟨s, hs_ge, hs_le_n1, hcomp, hreal_s⟩ :=
    exists_first_real_stage L C ((1 - Real.sqrt β) ^ 2) lam (ℓ_t + 1) n (by omega)
  have hsn : s ≤ n := by
    by_contra hgt
    have hs_eq : s = n + 1 := by omega
    have hgt_n := hcomp n (by omega) (by omega)
    have hle_n : stepDecayStageLr L C n * lam ≤ (1 - Real.sqrt β) ^ 2 :=
      (stepDecay_final_stageLr_mul_le
        hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req hlam).trans
        (by linarith [sq_nonneg (1 - Real.sqrt β)])
    linarith
  have hs_gt : ℓ_t + 1 < s := by
    by_contra hle
    have hs_eq : s = ℓ_t + 1 := by omega
    have := hreal_s hsn
    rw [hs_eq] at this
    linarith
  set ℓ_star : ℕ := s - 1 with hℓ_star_def
  have hℓ_star_ge : ℓ_t + 1 ≤ ℓ_star := by omega
  have hℓ_star_lt_n : ℓ_star < n := by omega
  set d : ℕ := ℓ_star - (ℓ_t + 1) with hd_def
  have hmid_le1 : ‖momentumProd (stepDecayLr L C K) β lam (ℓ_t * K) (d * K)‖ ≤ 1 := by
    simpa only [Nat.add_sub_cancel] using
      l2_opNorm_complex_stages_le_one hL_pos hκ hβ hC1 hK1 hKT hlam0 hlam.2
        (stepDecay_stageLength_ge_sqrt_mul_log hκ hC1 hCT hK_eq hT_req) (ℓ_t + 1) d (by omega)
        (fun r hr ↦ (hcomp (ℓ_t + 1 + r) (by omega) (by omega)).le)
  have hstar_norm : ‖momentumProd (stepDecayLr L C K) β lam ((ℓ_star - 1) * K) K‖ ≤
      8 * (K : ℝ) * (1 - 1 / Real.sqrt κ) ^ K := by
    rw [momentumProd_stage ℓ_star (by omega)]
    have hcomp_star : (1 - Real.sqrt β) ^ 2 ≤ stepDecayStageLr L C ℓ_star * lam :=
      (hcomp ℓ_star (by omega) (by omega)).le
    have hle1_star : stepDecayStageLr L C ℓ_star * lam ≤ 1 := by
      have hle := stepDecayStageLr_antitone hL_pos hC1 (by omega : 1 ≤ ℓ_star)
      have hs1 : stepDecayStageLr L C 1 = 1 / L := by simp [stepDecayStageLr_def]
      exact (mul_le_mul (hle.trans_eq hs1) hlam.2 hlam0 (by positivity)).trans_eq
        (one_div_mul_cancel hL_pos.ne')
    have hΔ_le0 : momentumDiscriminant (stepDecayStageLr L C ℓ_star) β lam ≤ 0 := by
      rw [momentumDiscriminant_eq_mul (by linarith [hβ_mem.1])]
      have hs0 : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcomp_star) (by nlinarith)
    have hfrob := frobenius_norm_momentumMatrix_pow_le_linear hβ_mem.1 hβ_mem.2.le
      ((sq_nonneg _).trans hcomp_star) hle1_star hK1
    calc ‖(heavyBallCompanion (stepDecayStageLr L C ℓ_star) β lam) ^ K‖
        ≤ 8 * (K : ℝ) * momentumSpectralRadius (stepDecayStageLr L C ℓ_star) β lam ^ K :=
          (l2_opNorm_le_frobenius_fin2 _).trans hfrob
      _ = 8 * (K : ℝ) * (1 - 1 / Real.sqrt κ) ^ K := by
          rw [momentumSpectralRadius_eq_complex (by linarith [hβ_mem.1]) hΔ_le0, hsqrt_β]
  have hsuf_norm : ‖momentumProd (stepDecayLr L C K) β lam (ℓ_star * K) (T - ℓ_star * K)‖ ≤
      16 * Real.sqrt κ := by
    refine l2_opNorm_real_suffix_le hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req hlam
      (by rw [hT_eq]; exact Nat.mul_le_mul_right K (by omega)) fun _ ↦ ?_
    have hlr : stepDecayLr L C K (ℓ_star * K) = stepDecayStageLr L C s := by
      rw [stepDecayLr_def, show ℓ_star * K = K * (s - 1) + 0 by rw [← hℓ_star_def]; ring]
      exact multistageLr_stage (by omega) hK1
    rw [hlr]; exact hreal_s hsn
  have hinv_le_half : 1 / Real.sqrt κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hsqrt2
  have h1m_nn : 0 ≤ 1 - 1 / Real.sqrt κ := by linarith
  have hx_le1 : 1 / Real.sqrt κ ≤ 1 := by linarith
  have hpow_exp : (1 - 1 / Real.sqrt κ) ^ (2 * K) ≤
      (2 ^ 14 * (T : ℝ) ^ 6 * κ)⁻¹ := by
    refine pow_one_sub_le_inv hx_le1 (by positivity) ?_
    have hreq6 := stepDecay_stageLength_ge_half_sqrt_log hκ hC1 hCT hK_eq hT_req
    rw [show 2 * (K : ℝ) * (1 / Real.sqrt κ) =
      (K : ℝ) / (Real.sqrt κ / 2) by ring, le_div_iff₀ (by positivity), mul_comm]
    exact hreq6
  have hprod_norm :
      ‖momentumProd (stepDecayLr L C K) β lam (ℓ_star * K) (T - ℓ_star * K) *
        momentumProd (stepDecayLr L C K) β lam ((ℓ_star - 1) * K) K *
        momentumProd (stepDecayLr L C K) β lam (ℓ_t * K) (d * K) *
        momentumProd (stepDecayLr L C K) β lam (t + 1) m₀‖ ^ 2 ≤
      2 ^ 20 * κ * (T : ℝ) ^ 4 * (1 - 1 / Real.sqrt κ) ^ (2 * K) := by
    have hm1 := (Matrix.l2_opNorm_mul
      (momentumProd (stepDecayLr L C K) β lam (ℓ_star * K) (T - ℓ_star * K))
      (momentumProd (stepDecayLr L C K) β lam ((ℓ_star - 1) * K) K)).trans
      (mul_le_mul hsuf_norm hstar_norm (norm_nonneg _) (by positivity))
    have hm2 := (Matrix.l2_opNorm_mul _
      (momentumProd (stepDecayLr L C K) β lam (ℓ_t * K) (d * K))).trans
      (mul_le_mul hm1 hmid_le1 (norm_nonneg _) (by positivity))
    have hm3 := (Matrix.l2_opNorm_mul _
      (momentumProd (stepDecayLr L C K) β lam (t + 1) m₀)).trans
      (mul_le_mul hm2 hpart_norm (norm_nonneg _) (by positivity))
    have hm3' :
        ‖momentumProd (stepDecayLr L C K) β lam (ℓ_star * K) (T - ℓ_star * K) *
          momentumProd (stepDecayLr L C K) β lam ((ℓ_star - 1) * K) K *
          momentumProd (stepDecayLr L C K) β lam (ℓ_t * K) (d * K) *
          momentumProd (stepDecayLr L C K) β lam (t + 1) m₀‖ ≤
        16 * Real.sqrt κ * (8 * (T : ℝ) * (1 - 1 / Real.sqrt κ) ^ K) * 1 * (8 * (T : ℝ)) := by
      refine hm3.trans ?_
      have h1 : 8 * (K : ℝ) * (1 - 1 / Real.sqrt κ) ^ K ≤
          8 * (T : ℝ) * (1 - 1 / Real.sqrt κ) ^ K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKT_real (by norm_num))
          (pow_nonneg h1m_nn K)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) zero_le_one)
        (mul_le_mul_of_nonneg_left hKT_real (by norm_num)) (by positivity)
        (mul_nonneg
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) (pow_nonneg h1m_nn K)))
          zero_le_one)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hm3' 2
    calc ‖momentumProd (stepDecayLr L C K) β lam (ℓ_star * K) (T - ℓ_star * K) *
            momentumProd (stepDecayLr L C K) β lam ((ℓ_star - 1) * K) K *
            momentumProd (stepDecayLr L C K) β lam (ℓ_t * K) (d * K) *
            momentumProd (stepDecayLr L C K) β lam (t + 1) m₀‖ ^ 2
        ≤ (16 * Real.sqrt κ * (8 * (T : ℝ) * (1 - 1 / Real.sqrt κ) ^ K) * 1 *
            (8 * (T : ℝ))) ^ 2 := hsq
      _ = 2 ^ 20 * κ * (T : ℝ) ^ 4 * (1 - 1 / Real.sqrt κ) ^ (2 * K) := by
          rw [mul_one, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hκ_pos.le,
            ← pow_mul, mul_comm K 2]; ring
  have hη_sq : (stepDecayLr L C K t * lam) ^ 2 ≤ 1 := pow_le_one₀ hηt_nn hηt_le1
  have hV_bound : stepDecayLr L C K t ^ 2 * lam ^ 2 *
      ‖momentumProd (stepDecayLr L C K) β lam (ℓ_star * K) (T - ℓ_star * K) *
        momentumProd (stepDecayLr L C K) β lam ((ℓ_star - 1) * K) K *
        momentumProd (stepDecayLr L C K) β lam (ℓ_t * K) (d * K) *
        momentumProd (stepDecayLr L C K) β lam (t + 1) m₀‖ ^ 2 ≤
      64 / (T : ℝ) ^ 2 := by
    calc stepDecayLr L C K t ^ 2 * lam ^ 2 *
            ‖momentumProd (stepDecayLr L C K) β lam (ℓ_star * K) (T - ℓ_star * K) *
              momentumProd (stepDecayLr L C K) β lam ((ℓ_star - 1) * K) K *
              momentumProd (stepDecayLr L C K) β lam (ℓ_t * K) (d * K) *
              momentumProd (stepDecayLr L C K) β lam (t + 1) m₀‖ ^ 2
        = (stepDecayLr L C K t * lam) ^ 2 *
            ‖momentumProd (stepDecayLr L C K) β lam (ℓ_star * K) (T - ℓ_star * K) *
              momentumProd (stepDecayLr L C K) β lam ((ℓ_star - 1) * K) K *
              momentumProd (stepDecayLr L C K) β lam (ℓ_t * K) (d * K) *
              momentumProd (stepDecayLr L C K) β lam (t + 1) m₀‖ ^ 2 := by ring
      _ ≤ 1 * (2 ^ 20 * κ * (T : ℝ) ^ 4 * (2 ^ 14 * (T : ℝ) ^ 6 * κ)⁻¹) :=
          mul_le_mul hη_sq
            (hprod_norm.trans (mul_le_mul_of_nonneg_left hpow_exp (by positivity)))
            (by positivity) zero_le_one
      _ = 64 / (T : ℝ) ^ 2 := by
          field_simp [hT_pos.ne', hκ_pos.ne']; ring
  have hfinal : 64 / (T : ℝ) ^ 2 ≤
      256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 / (T : ℝ) ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hCh : 1 ≤ C ^ 2 * stepDecayAuxH C κ T ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC1.le) (one_le_pow₀ hh1)
    linarith
  have hsplit : T - 1 - t = m₀ + (d * K + (K + (T - ℓ_star * K))) := by
    have hℓK_le : ℓ_star * K ≤ T := by rw [hT_eq]; exact Nat.mul_le_mul_right K (by omega)
    have hsumK : ℓ_t * K + d * K + K = ℓ_star * K := by
      have : ℓ_t + d + 1 = ℓ_star := by omega
      calc ℓ_t * K + d * K + K = (ℓ_t + d + 1) * K := by ring
        _ = ℓ_star * K := by rw [this]
    omega
  have hstart1 : t + 1 + m₀ = ℓ_t * K := by omega
  have hstart2 : ℓ_t * K + d * K = (ℓ_star - 1) * K := by
    rw [show ℓ_star - 1 = ℓ_t + d by omega]; ring
  have hstart3 : (ℓ_star - 1) * K + K = ℓ_star * K := by
    calc (ℓ_star - 1) * K + K = ((ℓ_star - 1) + 1) * K := by ring
      _ = ℓ_star * K := by rw [Nat.sub_add_cancel (by omega)]
  rw [hsplit, momentumProd_add, hstart1, momentumProd_add, hstart2, momentumProd_add, hstart3]
  exact hV_bound.trans hfinal

/-- Four-regime variance mode-product bound for every `t < T` and `lam ∈ [μ, L]`:
`stepDecayLr L C K t ^ 2 * lam ^ 2 *
  ‖momentumProd (stepDecayLr L C K) β lam (t + 1) (T - 1 - t)‖ ^ 2
  ≤ 256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 / T ^ 2`. -/
theorem stepDecay_var_mode_bound {L μ κ C β lam : ℝ} {n K T t : ℕ}
    (hμ : 0 < μ) (hκ_def : κ = L / μ) (hκ : 4 ≤ κ)
    (hβ : β = (1 - 1 / Real.sqrt κ) ^ 2)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ) (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)))
    (hlam : lam ∈ Set.Icc μ L) (ht : t < T) :
    stepDecayLr L C K t ^ 2 * lam ^ 2 *
        ‖momentumProd (stepDecayLr L C K) β lam (t + 1) (T - 1 - t)‖ ^ 2 ≤
      256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 / (T : ℝ) ^ 2 := by
  rcases stepDecay_one_le_stages_and_length hκ hC1 hT_eq hK_eq hT_req with ⟨_, hK1, hn1⟩
  rcases stepDecay_beta_props hκ hβ with ⟨hβ_mem, hsqrt_β, h1s⟩
  have hlam0 : 0 ≤ lam := hμ.le.trans hlam.1
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hT_req
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hsqrt2 : 2 ≤ Real.sqrt κ := two_le_sqrt_of_four_le hκ
  have hsqrt_pos : 0 < Real.sqrt κ := by linarith
  have hL_eq : L = κ * μ := by rw [hκ_def, div_mul_cancel₀ _ hμ.ne']
  have hL_pos : 0 < L := by rw [hL_eq]; positivity
  have hh1 : 1 ≤ stepDecayAuxH C κ T := one_le_stepDecayAuxH hκ hC1 hCT hT_req
  have hKT : K ≤ T := by rw [hT_eq]; exact Nat.le_mul_of_pos_left K hn1
  have hKT_real : (K : ℝ) ≤ (T : ℝ) := by exact_mod_cast hKT
  have hηt_nn : 0 ≤ stepDecayLr L C K t * lam :=
    mul_nonneg (stepDecayLr_nonneg hL_pos (by linarith) K t) hlam0
  have hηt_le1 : stepDecayLr L C K t * lam ≤ 1 :=
    stepDecayLr_mul_lam_le_one hL_pos hC1 hlam0 hlam.2 K t
  -- Boundary case t = T - 1
  rcases eq_or_lt_of_le (by omega : t + 1 ≤ T) with ht_last | ht1_lt
  · have hrem : T - 1 - t = 0 := by omega
    have ht_eq : t = T - 1 := by omega
    rw [hrem, momentumProd_zero, ht_eq]
    have hTm1 : stepDecayLr L C K (T - 1) = stepDecayStageLr L C n := by
      have h1 : n * K = K * (n - 1) + K :=
        calc n * K = (n - 1 + 1) * K := by rw [Nat.sub_add_cancel hn1]
          _ = K * (n - 1) + K := by ring
      rw [stepDecayLr_def, show T - 1 = K * (n - 1) + (K - 1) by omega]
      exact multistageLr_stage hn1 (by omega)
    have hη_le : stepDecayLr L C K (T - 1) * lam ≤
        C * stepDecayAuxH C κ T / ((T : ℝ) * Real.sqrt κ) := by
      rw [hTm1]
      exact (mul_le_mul_of_nonneg_left hlam.2
        (stepDecayStageLr_nonneg hL_pos (by linarith) n)).trans
        (stepDecay_final_stageLr_mul_L_le_div_auxH hL_pos hκ hC1 hCT hT_eq hK_eq hT_req).2
    have h1_sq : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) Matrix.l2_opNorm_one_le
    have hprod_sq : (stepDecayLr L C K (T - 1) * lam) ^ 2 ≤
        C ^ 2 * stepDecayAuxH C κ T ^ 2 / ((T : ℝ) ^ 2 * κ) :=
      calc (stepDecayLr L C K (T - 1) * lam) ^ 2
          ≤ (C * stepDecayAuxH C κ T / ((T : ℝ) * Real.sqrt κ)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (stepDecayLr_nonneg hL_pos (by linarith) K _) hlam0)
              hη_le 2
        _ = C ^ 2 * stepDecayAuxH C κ T ^ 2 / ((T : ℝ) ^ 2 * κ) := by
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    calc stepDecayLr L C K (T - 1) ^ 2 * lam ^ 2 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2
        = (stepDecayLr L C K (T - 1) * lam) ^ 2 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 := by ring
      _ ≤ (C ^ 2 * stepDecayAuxH C κ T ^ 2 / ((T : ℝ) ^ 2 * κ)) * 1 :=
          mul_le_mul hprod_sq h1_sq (by positivity) (by positivity)
      _ ≤ 256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 / (T : ℝ) ^ 2 := by
          rw [mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
          have hnn : 0 ≤ C ^ 2 * stepDecayAuxH C κ T ^ 2 * (T : ℝ) ^ 2 := by positivity
          calc C ^ 2 * stepDecayAuxH C κ T ^ 2 * (T : ℝ) ^ 2
              = (C ^ 2 * stepDecayAuxH C κ T ^ 2 * (T : ℝ) ^ 2) * 1 := (mul_one _).symm
            _ ≤ (C ^ 2 * stepDecayAuxH C κ T ^ 2 * (T : ℝ) ^ 2) * (256 * κ) :=
                mul_le_mul_of_nonneg_left (by linarith) hnn
            _ = 256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 * ((T : ℝ) ^ 2 * κ) := by ring
  -- Now t + 1 < T
  set ℓ_t : ℕ := t / K + 1 with hℓt_def
  have hℓt_ge1 : 1 ≤ ℓ_t := Nat.le_add_left 1 (t / K)
  have ht_lt_ℓtK : t < ℓ_t * K := by
    rw [hℓt_def, mul_comm]
    have hmod := Nat.div_add_mod t K
    have hrem := Nat.mod_lt t (by omega : 0 < K)
    linarith
  have hℓt_le_n : ℓ_t ≤ n := by
    have hdiv : t / K < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr (ht.trans_eq hT_eq)
    omega
  have hηt_eq : stepDecayLr L C K t = stepDecayStageLr L C ℓ_t := by
    rw [stepDecayLr_def, multistageLr_def]
  -- Split into real vs complex at t
  by_cases hreal_t : stepDecayLr L C K t * lam ≤ 1 / κ
  · -- Case 1: Real eigenvalues at t
    by_cases hsmall_real :
        stepDecayLr L C K t * lam ≤ C * stepDecayAuxH C κ T / ((T : ℝ) * Real.sqrt κ)
    · -- Case 1.1: Small step size
      have hsuf : ‖momentumProd (stepDecayLr L C K) β lam (t + 1) (T - (t + 1))‖ ≤
          16 * Real.sqrt κ := by
        refine l2_opNorm_real_suffix_le hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req hlam
          (by omega) fun _ ↦ ?_
        rw [h1s]
        exact (mul_le_mul_of_nonneg_right
          (stepDecayLr_antitone hL_pos hC1 K (Nat.le_succ t)) hlam0).trans hreal_t
      have hrem_eq : T - 1 - t = T - (t + 1) := by omega
      rw [hrem_eq]
      have hsuf_sq : ‖momentumProd (stepDecayLr L C K) β lam (t + 1) (T - (t + 1))‖ ^ 2 ≤
          256 * κ := by
        calc ‖momentumProd (stepDecayLr L C K) β lam (t + 1) (T - (t + 1))‖ ^ 2
            ≤ (16 * Real.sqrt κ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsuf 2
          _ = 256 * κ := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      have hη_sq : (stepDecayLr L C K t * lam) ^ 2 ≤
          C ^ 2 * stepDecayAuxH C κ T ^ 2 / ((T : ℝ) ^ 2 * κ) :=
        calc (stepDecayLr L C K t * lam) ^ 2
            ≤ (C * stepDecayAuxH C κ T / ((T : ℝ) * Real.sqrt κ)) ^ 2 :=
              pow_le_pow_left₀ hηt_nn hsmall_real 2
          _ = C ^ 2 * stepDecayAuxH C κ T ^ 2 / ((T : ℝ) ^ 2 * κ) := by
              rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      calc stepDecayLr L C K t ^ 2 * lam ^ 2 *
              ‖momentumProd (stepDecayLr L C K) β lam (t + 1) (T - (t + 1))‖ ^ 2
          = (stepDecayLr L C K t * lam) ^ 2 *
              ‖momentumProd (stepDecayLr L C K) β lam (t + 1) (T - (t + 1))‖ ^ 2 := by ring
        _ ≤ (C ^ 2 * stepDecayAuxH C κ T ^ 2 / ((T : ℝ) ^ 2 * κ)) * (256 * κ) :=
            mul_le_mul hη_sq hsuf_sq (by positivity) (by positivity)
        _ = 256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 / (T : ℝ) ^ 2 := by
            field_simp [hT_pos.ne', show κ ≠ 0 by linarith]
    · -- Case 1.2: Large real step size
      have hgt : C * stepDecayAuxH C κ T / ((T : ℝ) * Real.sqrt κ) <
          stepDecayLr L C K t * lam := not_le.mp hsmall_real
      have hℓt_lt_n : ℓ_t < n := by
        by_contra hge
        have hℓ_eq : ℓ_t = n := by omega
        have hle_n : stepDecayStageLr L C n * lam ≤
            C * stepDecayAuxH C κ T / ((T : ℝ) * Real.sqrt κ) :=
          (mul_le_mul_of_nonneg_left hlam.2
            (stepDecayStageLr_nonneg hL_pos (by linarith) n)).trans
            (stepDecay_final_stageLr_mul_L_le_div_auxH hL_pos hκ hC1 hCT hT_eq hK_eq hT_req).2
        rw [hηt_eq, hℓ_eq] at hgt
        linarith
      set s_star : ℕ := (ℓ_t + 1) * K with hs_star_def
      have hs_star_le_T : s_star ≤ T := by
        rw [hT_eq, hs_star_def]; exact Nat.mul_le_mul_right K hℓt_lt_n
      set m : ℕ := s_star - (t + 1) with hm_def
      have hm_ge_K : K ≤ m := by
        have : ℓ_t * K + K = (ℓ_t + 1) * K := by ring
        omega
      have hm_le_T : (m : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : m ≤ T)
      have hsplit : T - 1 - t = m + (T - s_star) := by omega
      have hstart_add : t + 1 + m = s_star := by omega
      rw [hsplit, momentumProd_add, hstart_add]
      have hend_idx : t + 1 + m - 1 = s_star - 1 := by omega
      have hlr_end : stepDecayLr L C K (s_star - 1) = stepDecayStageLr L C (ℓ_t + 1) := by
        rw [stepDecayLr_def, show s_star - 1 = K * ((ℓ_t + 1) - 1) + (K - 1) by
          rw [hs_star_def, Nat.add_sub_cancel]; have : (ℓ_t + 1) * K = K * ℓ_t + K := by ring
          omega]
        exact multistageLr_stage (by omega) (by omega)
      have hnext_gt : stepDecayAuxH C κ T / ((T : ℝ) * Real.sqrt κ) <
          stepDecayStageLr L C (ℓ_t + 1) * lam := by
        rw [stepDecayStageLr_succ (by linarith) hℓt_ge1, div_mul_eq_mul_div,
          lt_div_iff₀ (by linarith : 0 < C)]
        rw [hηt_eq] at hgt
        linarith [show C * stepDecayAuxH C κ T / ((T : ℝ) * Real.sqrt κ) =
          stepDecayAuxH C κ T / ((T : ℝ) * Real.sqrt κ) * C by ring]
      have hnext_le : stepDecayStageLr L C (ℓ_t + 1) * lam ≤ (1 - Real.sqrt β) ^ 2 := by
        rw [h1s, stepDecayStageLr_succ (by linarith) hℓt_ge1, div_mul_eq_mul_div]
        exact (div_le_self (by rw [← hηt_eq]; exact hηt_nn) hC1.le).trans
          (by rwa [← hηt_eq])
      rcases stepDecayAuxH_eq_div_stageLength hκ hC1 hCT hK_eq hT_req with ⟨hh_eq, hh_pos, hh_lt1⟩
      have hρ_end : momentumSpectralRadius (stepDecayLr L C K (s_star - 1)) β lam ≤
          1 - stepDecayAuxH C κ T / (4 * (T : ℝ)) := by
        rw [hlr_end]
        have h1b : stepDecayStageLr L C (ℓ_t + 1) * lam ≤ 1 + β := by
          have : (1 - Real.sqrt β) ^ 2 ≤ 1 + β := by
            rw [h1s]
            linarith [show 1 / κ ≤ (1 / 4 : ℝ) from
              one_div_le_one_div_of_le (by norm_num) hκ, hβ_mem.1]
          linarith
        have hΔ_nn : 0 ≤ momentumDiscriminant (stepDecayStageLr L C (ℓ_t + 1)) β lam :=
          (momentumDiscriminant_nonneg_iff (by linarith [hβ_mem.1]) h1b).mpr hnext_le
        have hsub := momentumSpectralRadius_le_one_sub_quarter (by linarith [hβ_mem.1]) hβ_mem.2
          (mul_nonneg (stepDecayStageLr_nonneg hL_pos (by linarith) _) hlam0) hΔ_nn h1b
        have h1ms : 1 - Real.sqrt β = 1 / Real.sqrt κ := by linarith
        rw [h1ms] at hsub
        have hdiv_ge : stepDecayAuxH C κ T / (4 * (T : ℝ)) ≤
            stepDecayStageLr L C (ℓ_t + 1) * lam / (4 * (1 / Real.sqrt κ)) := by
          have h1 : stepDecayAuxH C κ T / (4 * (T : ℝ)) =
              (stepDecayAuxH C κ T / ((T : ℝ) * Real.sqrt κ)) / (4 * (1 / Real.sqrt κ)) := by
            field_simp [hT_pos.ne', hsqrt_pos.ne']
          rw [h1]
          exact div_le_div_of_nonneg_right hnext_gt.le (by positivity)
        linarith
      have hpref : ‖momentumProd (stepDecayLr L C K) β lam (t + 1) m‖ ≤
          8 * (T : ℝ) * (1 - stepDecayAuxH C κ T / (4 * (T : ℝ))) ^ K := by
        have hstart_real : stepDecayLr L C K (t + 1) * lam ≤ (1 - Real.sqrt β) ^ 2 := by
          rw [h1s]
          exact (mul_le_mul_of_nonneg_right
            (stepDecayLr_antitone hL_pos hC1 K (Nat.le_succ t)) hlam0).trans hreal_t
        have hlin := l2_opNorm_momentumProd_le_linear hβ_mem hlam0 (by omega : 1 ≤ m)
          (fun i _ ↦ stepDecayLr_nonneg hL_pos (by linarith) K _)
          (fun i j hij _ ↦ stepDecayLr_antitone hL_pos hC1 K (Nat.add_le_add_left hij (t + 1)))
          hstart_real
        rw [hend_idx] at hlin
        have hpow_m : momentumSpectralRadius (stepDecayLr L C K (s_star - 1)) β lam ^ m ≤
            (1 - stepDecayAuxH C κ T / (4 * (T : ℝ))) ^ K := by
          calc momentumSpectralRadius (stepDecayLr L C K (s_star - 1)) β lam ^ m
              ≤ (1 - stepDecayAuxH C κ T / (4 * (T : ℝ))) ^ m :=
                pow_le_pow_left₀ (momentumSpectralRadius_nonneg _ _ _) hρ_end m
            _ ≤ (1 - stepDecayAuxH C κ T / (4 * (T : ℝ))) ^ K :=
                pow_le_pow_of_le_one (by linarith) (by linarith) hm_ge_K
        calc ‖momentumProd (stepDecayLr L C K) β lam (t + 1) m‖
            ≤ 8 * (m : ℝ) * (1 - stepDecayAuxH C κ T / (4 * (T : ℝ))) ^ K :=
              hlin.trans (mul_le_mul_of_nonneg_left hpow_m (by positivity))
          _ ≤ 8 * (T : ℝ) * (1 - stepDecayAuxH C κ T / (4 * (T : ℝ))) ^ K :=
              mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) K)
      have hsuf : ‖momentumProd (stepDecayLr L C K) β lam s_star (T - s_star)‖ ≤
          16 * Real.sqrt κ := by
        refine l2_opNorm_real_suffix_le hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req hlam
          hs_star_le_T fun _ ↦ ?_
        exact (mul_le_mul_of_nonneg_right
          (stepDecayLr_antitone hL_pos hC1 K (by omega : s_star - 1 ≤ s_star)) hlam0).trans
          (by rwa [hlr_end])
      have hpow_exp : (1 - stepDecayAuxH C κ T / (4 * (T : ℝ))) ^ (2 * K) ≤
          ((2 ^ 6 * (T : ℝ) ^ 4) ^ 2)⁻¹ := by
        refine pow_one_sub_le_inv hh_lt1.le (by positivity) ?_
        rw [Real.log_pow, hh_eq]
        have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
        push_cast
        have : 2 * (K : ℝ) * (4 * (T : ℝ) / (K : ℝ) * Real.log (2 ^ 6 * (T : ℝ) ^ 4) /
            (4 * (T : ℝ))) = 2 * Real.log (2 ^ 6 * (T : ℝ) ^ 4) := by
          field_simp [hK_ne, hT_pos.ne']
        linarith
      have hprod_norm :
          ‖momentumProd (stepDecayLr L C K) β lam s_star (T - s_star) *
            momentumProd (stepDecayLr L C K) β lam (t + 1) m‖ ^ 2 ≤
          2 ^ 14 * κ * (T : ℝ) ^ 2 * (1 - stepDecayAuxH C κ T / (4 * (T : ℝ))) ^ (2 * K) := by
        have hmul := (Matrix.l2_opNorm_mul
          (momentumProd (stepDecayLr L C K) β lam s_star (T - s_star))
          (momentumProd (stepDecayLr L C K) β lam (t + 1) m)).trans
          (mul_le_mul hsuf hpref (norm_nonneg _) (by positivity))
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hmul 2
        calc ‖momentumProd (stepDecayLr L C K) β lam s_star (T - s_star) *
                momentumProd (stepDecayLr L C K) β lam (t + 1) m‖ ^ 2
            ≤ (16 * Real.sqrt κ * (8 * (T : ℝ) *
                (1 - stepDecayAuxH C κ T / (4 * (T : ℝ))) ^ K)) ^ 2 := hsq
          _ = 2 ^ 14 * κ * (T : ℝ) ^ 2 *
                (1 - stepDecayAuxH C κ T / (4 * (T : ℝ))) ^ (2 * K) := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← pow_mul, mul_comm K 2]
              ring
      have hη_sq : (stepDecayLr L C K t * lam) ^ 2 ≤ 1 / κ ^ 2 := by
        simpa [div_pow] using pow_le_pow_left₀ hηt_nn hreal_t 2
      have hV_bound : stepDecayLr L C K t ^ 2 * lam ^ 2 *
          ‖momentumProd (stepDecayLr L C K) β lam s_star (T - s_star) *
            momentumProd (stepDecayLr L C K) β lam (t + 1) m‖ ^ 2 ≤
          4 / ((T : ℝ) ^ 6 * κ) := by
        calc stepDecayLr L C K t ^ 2 * lam ^ 2 *
                ‖momentumProd (stepDecayLr L C K) β lam s_star (T - s_star) *
                  momentumProd (stepDecayLr L C K) β lam (t + 1) m‖ ^ 2
            = (stepDecayLr L C K t * lam) ^ 2 *
                ‖momentumProd (stepDecayLr L C K) β lam s_star (T - s_star) *
                  momentumProd (stepDecayLr L C K) β lam (t + 1) m‖ ^ 2 := by ring
          _ ≤ (1 / κ ^ 2) * (2 ^ 14 * κ * (T : ℝ) ^ 2 * ((2 ^ 6 * (T : ℝ) ^ 4) ^ 2)⁻¹) :=
              mul_le_mul hη_sq
                (hprod_norm.trans (mul_le_mul_of_nonneg_left hpow_exp (by positivity)))
                (by positivity) (by positivity)
          _ = 4 / ((T : ℝ) ^ 6 * κ) := by
              field_simp [hT_pos.ne', show κ ≠ 0 by linarith]; ring
      have hfinal : 4 / ((T : ℝ) ^ 6 * κ) ≤
          256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 / (T : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hCh : 1 ≤ C ^ 2 * stepDecayAuxH C κ T ^ 2 :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC1.le) (one_le_pow₀ hh1)
        have hT4 : (1 : ℝ) ≤ (T : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ T))
        calc 4 * (T : ℝ) ^ 2
            ≤ 256 * 1 * ((T : ℝ) ^ 2 * 1 * 1) := by linarith [pow_pos hT_pos 2]
          _ ≤ 256 * (C ^ 2 * stepDecayAuxH C κ T ^ 2) * ((T : ℝ) ^ 2 * (T : ℝ) ^ 4 * κ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hCh (by norm_num))
                (mul_le_mul (mul_le_mul_of_nonneg_left hT4 (by positivity))
                  (by linarith : 1 ≤ κ) (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = 256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 * ((T : ℝ) ^ 6 * κ) := by ring
      exact hV_bound.trans hfinal
  · -- Case 2: Complex eigenvalues at t (`1 / κ < stepDecayLr L C K t * lam`)
    have hcomp_t : 1 / κ < stepDecayLr L C K t * lam := not_le.mp hreal_t
    by_cases hsmall_comp : stepDecayLr L C K t * lam ≤ C / κ
    · exact stepDecay_var_mode_small_complex hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req
        hlam ht hcomp_t hsmall_comp
    · exact stepDecay_var_mode_large_complex hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req
        hlam ht hcomp_t (not_le.mp hsmall_comp)
/-- Summed variance bound across all `d` eigenmodes and `T` iterations:
`∑ j : Fin d, lam j ^ 2 *
  ∑ τ ∈ range T, η_τ ^ 2 * ‖momentumProd η β (lam j) (τ + 1) (T - 1 - τ)‖ ^ 2
  ≤ (4096 * C ^ 2 * d / T) * log (2 ^ 6 * T ^ 4) ^ 2 * log_C (T * √κ) ^ 2`. -/
theorem stepDecay_var_sum_bound {d : ℕ} {L μ κ C β : ℝ} {lam : Fin d → ℝ} {n K T : ℕ}
    (hμ : 0 < μ) (hκ_def : κ = L / μ) (hκ : 4 ≤ κ)
    (hβ : β = (1 - 1 / Real.sqrt κ) ^ 2)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ) (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)))
    (hlam : ∀ j : Fin d, lam j ∈ Set.Icc μ L) :
    ∑ j : Fin d, lam j ^ 2 * ∑ τ ∈ Finset.range T,
        stepDecayLr L C K τ ^ 2 *
          ‖momentumProd (stepDecayLr L C K) β (lam j) (τ + 1) (T - 1 - τ)‖ ^ 2 ≤
      (4096 * C ^ 2 * (d : ℝ) / (T : ℝ)) * Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
        Real.logb C ((T : ℝ) * Real.sqrt κ) ^ 2 := by
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hT_req
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hmode : ∀ j : Fin d,
      lam j ^ 2 * ∑ τ ∈ Finset.range T,
        stepDecayLr L C K τ ^ 2 *
          ‖momentumProd (stepDecayLr L C K) β (lam j) (τ + 1) (T - 1 - τ)‖ ^ 2 ≤
      256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 / (T : ℝ) := fun j ↦ by
    rw [Finset.mul_sum]
    have hsum : ∑ τ ∈ Finset.range T,
        lam j ^ 2 * (stepDecayLr L C K τ ^ 2 *
          ‖momentumProd (stepDecayLr L C K) β (lam j) (τ + 1) (T - 1 - τ)‖ ^ 2) ≤
        ∑ _τ ∈ Finset.range T, (256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 / (T : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun τ hτ ↦ ?_
      rw [show lam j ^ 2 * (stepDecayLr L C K τ ^ 2 *
          ‖momentumProd (stepDecayLr L C K) β (lam j) (τ + 1) (T - 1 - τ)‖ ^ 2) =
        stepDecayLr L C K τ ^ 2 * lam j ^ 2 *
          ‖momentumProd (stepDecayLr L C K) β (lam j) (τ + 1) (T - 1 - τ)‖ ^ 2 by ring]
      exact stepDecay_var_mode_bound hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req
        (hlam j) (Finset.mem_range.mp hτ)
    calc ∑ τ ∈ Finset.range T,
            lam j ^ 2 * (stepDecayLr L C K τ ^ 2 *
              ‖momentumProd (stepDecayLr L C K) β (lam j) (τ + 1) (T - 1 - τ)‖ ^ 2)
        ≤ (T : ℝ) * (256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 / (T : ℝ) ^ 2) := by
          simpa using hsum
      _ = 256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 / (T : ℝ) := by
          field_simp [hT_pos.ne']
  calc ∑ j : Fin d, lam j ^ 2 * ∑ τ ∈ Finset.range T,
          stepDecayLr L C K τ ^ 2 *
            ‖momentumProd (stepDecayLr L C K) β (lam j) (τ + 1) (T - 1 - τ)‖ ^ 2
      ≤ ∑ _j : Fin d, (256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 / (T : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ hmode j
    _ = (d : ℝ) * (256 * C ^ 2 * stepDecayAuxH C κ T ^ 2 / (T : ℝ)) := by simp
    _ = (4096 * C ^ 2 * (d : ℝ) / (T : ℝ)) * Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
          Real.logb C ((T : ℝ) * Real.sqrt κ) ^ 2 := by
        rw [stepDecayAuxH_def]; field_simp [hT_pos.ne']; ring

end Papers.arxiv_2312_14567
