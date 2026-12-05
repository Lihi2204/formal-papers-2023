module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import PaperLib.Algebra.GeneralisedGaussKuzmin.KhintchineLevy
public import Papers.arxiv_2303_15992.DensityWindows
public import Papers.arxiv_2303_15992.GrowthReduction
public import Papers.arxiv_2303_15992.LogRemainderDet
public import Papers.arxiv_2303_15992.OstrowskiLogSawtoothL2
public import Papers.arxiv_2303_15992.Representation

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2303_15992.LogAsymmetricPrep

/-!
# Unconditional `L²` Ostrowski-Remainder Engine for Asymmetric Logarithmic Singularities

This module combines the deterministic Ostrowski-remainder comparison from `LogRemainderDet.lean`
with the `log q_ℓ`-weighted `L²` bad-set control from `OstrowskiLogSawtoothL2.lean`, the linear
majorant lemma `BorelCantelliQuant.not_summable_max_linear`, and the quantitative Borel–Bernstein
theorem `BorelCantelliQuant.ae_restrict_Ico_infinite_mod_avoidBad` to prove upper natural density
`1` for any observable decomposing as `c₂ * log {· - x₁}` (`c₂ ≠ 0`) plus finitely many symmetric
logarithmic kernels `symLogKernel (· - y_i)` plus a `1`-periodic BV function — requiring ONLY
`Monotone ψ`, `∀ x > 0, 0 < ψ x`, and `¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))`.

## Main declarations

- `ae_restrict_Ico_asymLog_add_symLogs_add_bv_pos_eq_one_zero`
- `ae_restrict_Ico_asymLog_add_symLogs_add_bv_eq_one_zero`

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - Theorem 3(i) (`\label{logthm}`(i), lines 198–207 & Subsection 4.4, lines 1296–1337) and
    Remark 1.3(1) (lines 222–228): unconditional divergent upper-density-`1` engine.

## Formalization notes

None.
-/

@[expose] public section

open Dynamics Finset Filter Function GenContFract MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2303_15992

section UnconditionalAsymLogEngine

private lemma ae_restrict_Ico_irrational_logRem :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), Irrational α := by
  refine ae_restrict_of_ae ?_; rw [ae_iff]
  have hset : {a : ℝ | ¬ Irrational a} = Set.range ((↑) : ℚ → ℝ) := by ext a; simp [Irrational]
  rw [hset]; exact (Set.countable_range _).measure_zero volume

private lemma exists_strictMono_mem_of_infinite_logRem {S : Set ℕ} (hS : S.Infinite) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ j, k j ∈ S := by
  have hex : ∀ n : ℕ, ∃ m ∈ S, n < m := fun n ↦ by
    obtain ⟨m, hm_ge, hmS⟩ :=
      Filter.frequently_atTop.mp (Nat.frequently_atTop_iff_infinite.mpr hS) (n + 1)
    exact ⟨m, hmS, by omega⟩
  let k : ℕ → ℕ := Nat.rec (hex 0).choose (fun _ prev ↦ (hex prev).choose)
  refine ⟨k, strictMono_nat_of_lt_succ fun j ↦ (hex (k j)).choose_spec.2, fun j ↦ ?_⟩
  cases j with
  | zero => exact (hex 0).choose_spec.1
  | succ j => exact (hex (k j)).choose_spec.1

/-- Deterministic pointwise lower bound at a single good Ostrowski scale `K` once the remainder
`N % q_{K-1}` avoids the `L²` bad remainder set. Extracted as a standalone lemma so arithmetic
tactics operate on plain scalar parameters. -/
private lemma asymLog_window_pointwise_ge
    {F : ℝ → ℝ} (x₁ : ℚ) {c₂ : ℝ} (hc₂_ne : c₂ ≠ 0)
    {m_s : ℕ} (w_sym : Fin m_s → ℝ) (y_sym : Fin m_s → ℚ)
    {h_bv : ℝ → ℝ} (hbv_per : Function.Periodic h_bv 1)
    (hbv : BoundedVariationOn h_bv (Set.Ico (0 : ℝ) 1))
    (hF_split : ∀ (α : ℝ) (N : ℕ), periodicBirkhoffSum F α 0 N =
      c₂ * periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - (x₁ : ℝ)))) α 0 N +
        (∑ i : Fin m_s,
          w_sym i * periodicBirkhoffSum (fun x ↦ symLogKernel (x - (y_sym i : ℝ))) α 0 N) +
        periodicBirkhoffSum h_bv α 0 N)
    {C_sym_fn : Fin m_s → ℝ} (hCsym_pos : ∀ i, 0 < C_sym_fn i)
    (hCsym_bd : ∀ (i : Fin m_s) {α : ℝ}, Irrational α → ∀ {K N : ℕ},
      16 ≤ K → N < convDen α K → cfPartQuotNat α K < K ^ 2 →
      ((∑ l ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α l : ℕ) : ℝ) ≤
        2 * (K : ℝ) * Real.log (K : ℝ) →
      |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (y_sym i : ℝ))) α 0 N| ≤
        23 * (cfPartQuotNat α K : ℝ) * Real.log (K : ℝ) +
          C_sym_fn i * (K : ℝ) * ((K : ℝ) + Real.log (convDen α (K - 1) : ℝ) +
            Real.log (4 * ((y_sym i).den : ℝ) *
              (convDen α (K + 2 * (y_sym i).den + 1) : ℝ)) + 1))
    {d_max : ℕ} (hd_max_x₁ : x₁.den ≤ d_max) (hd_max_y : ∀ i, (y_sym i).den ≤ d_max)
    {C_sub : ℝ} (hC_sub_pos : 0 < C_sub)
    (hC_sub_ge : 23 * (∑ i : Fin m_s, |w_sym i|) +
      2 * (eVariationOn h_bv (Set.Ico (0 : ℝ) 1)).toReal ≤ C_sub)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ x, 0 < x → 0 < ψ x)
    {c δ B_coef W_tot : ℝ} (hc_lt1 : c < 1) (hc_le_quarter : c ≤ 1 / 4) (hδ_pos : 0 < δ)
    (hB_coef_nn : 0 ≤ B_coef)
    (hW_tot_ge :
      (|c₂| * B_coef * (2 * GenContFract.khintchineLevyConst + 1) +
        |c₂| * (88 + 12 * GenContFract.khintchineLevyConst +
          4 * (1 + 2 * GenContFract.khintchineLevyConst * (3 * (d_max : ℝ) + 1)) + 8)) +
      (∑ i : Fin m_s, |w_sym i| * C_sym_fn i *
        (2 + 2 * GenContFract.khintchineLevyConst +
          (1 + 2 * GenContFract.khintchineLevyConst * (3 * (d_max : ℝ) + 1)))) +
      4 * (eVariationOn h_bv (Set.Ico (0 : ℝ) 1)).toReal ≤ W_tot)
    {α : ℝ} (hα : Irrational α)
    {k_KL K N : ℕ}
    (hk_KL : ∀ k ≥ k_KL,
      Real.log (convDen α k : ℝ) / (k : ℝ) ∈
        Set.Ioo (GenContFract.khintchineLevyConst / 2) (2 * GenContFract.khintchineLevyConst))
    (hK16 : 16 ≤ K) (hk_kl_le : k_KL + 2 ≤ K) (hK_dmax : 4 * d_max ≤ K)
    (hK_sub_sq : (2 * C_sub / (|c₂| * δ / 256)) ^ 2 ≤ (K : ℝ))
    (hk_par : K % 2 = if 0 < c₂ then 0 else 1)
    (hq_mod : convDen α (K - 1) % x₁.den = 0)
    (ha_sq : cfPartQuotNat α K < K ^ 2)
    (hsum_pref : ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) ≤
      2 * (K : ℝ) * Real.log (K : ℝ))
    (hA_lin : ((W_tot + 1) / (|c₂| * δ / 256)) * (K : ℝ) ≤ (cfPartQuotNat α K : ℝ))
    (hA_ψ : (512 / (|c₂| * δ)) * ψ (8 * GenContFract.khintchineLevyConst * (K : ℝ)) ≤
      (cfPartQuotNat α K : ℝ))
    (hqN : convDen α (K - 1) ≤ N)
    (hN_le_prod : (N : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) * (convDen α (K - 1) : ℝ))
    (hb_lo : δ * (cfPartQuotNat α K : ℝ) ≤ ((N / convDen α (K - 1) : ℕ) : ℝ))
    (hb_hi : ((N / convDen α (K - 1) : ℕ) : ℝ) ≤ c * (cfPartQuotNat α K : ℝ))
    (hl2_rem : |∑ ℓ ∈ Finset.range (K - 1),
        Real.log (convDen α ℓ : ℝ) *
          periodicBirkhoffSum (shiftedSawtooth (x₁ : ℝ)) α
            (((ostrowskiUpperTail α K (N / convDen α (K - 1)) (N % convDen α (K - 1)) (ℓ + 1) : ℕ) :
              ℝ) * α)
            (ostrowskiDigit α (N % convDen α (K - 1)) ℓ * convDen α ℓ)| ≤
      B_coef * (K : ℝ) * (Real.log (convDen α (K - 1) : ℝ) + (K : ℝ))) :
    Real.log (N : ℝ) * ψ (Real.log (N : ℝ)) ≤ periodicBirkhoffSum F α 0 N := by
  have hc₂_abs_pos : 0 < |c₂| := abs_pos.mpr hc₂_ne
  have hs1 : 1 ≤ x₁.den := x₁.pos
  have hd_max_ge1 : 1 ≤ d_max := hs1.trans hd_max_x₁
  let γ : ℝ := GenContFract.khintchineLevyConst
  have hγ_gt1 : 1 < γ := GenContFract.one_lt_khintchineLevyConst
  let L_cut_factor : ℝ := 1 + 2 * γ * (3 * (d_max : ℝ) + 1)
  have hL_cut_factor_pos : 0 < L_cut_factor := by dsimp only [L_cut_factor]; positivity
  let V_bv : ℝ := (eVariationOn h_bv (Set.Ico (0 : ℝ) 1)).toReal
  have hV_bv_nn : 0 ≤ V_bv := ENNReal.toReal_nonneg
  let W_sym_sum : ℝ := ∑ i : Fin m_s, |w_sym i|
  let C_sym_sq : ℝ := ∑ i : Fin m_s, |w_sym i| * C_sym_fn i * (2 + 2 * γ + L_cut_factor)
  let C_det_asym : ℝ := |c₂| * (88 + 12 * γ + 4 * L_cut_factor + 8)
  let f_log : ℝ → ℝ := fun x ↦ Real.log (Int.fract (x - (x₁ : ℝ)))
  have hKR : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
  have hK1 : 1 ≤ K := by omega
  set qm : ℕ := convDen α (K - 1)
  set b : ℕ := N / qm
  set N' : ℕ := N % qm
  set A_K : ℝ := (cfPartQuotNat α K : ℝ)
  have hqm_pos_nat : 0 < qm := one_le_convDen hα (K - 1)
  have hN'_lt : N' < qm := Nat.mod_lt N hqm_pos_nat
  have hN_split : N = b * qm + N' := by
    have h := (Nat.div_add_mod N qm).symm; rwa [mul_comm] at h
  have hb_quarter : (b : ℝ) ≤ A_K / 4 := by
    have := mul_le_mul_of_nonneg_right hc_le_quarter (Nat.cast_nonneg (cfPartQuotNat α K))
    linarith only [hb_hi, this]
  have hb_le_aK : b ≤ cfPartQuotNat α K :=
    Nat.cast_le.mp (hb_quarter.trans (div_le_self (Nat.cast_nonneg _) (by norm_num)))
  have hN_lt_qK : N < convDen α K := by
    have hK_eq : K - 1 + 1 = K := Nat.sub_add_cancel hK1
    have hprod_le : A_K * (qm : ℝ) ≤ (convDen α K : ℝ) := by
      have hnat : cfPartQuotNat α (K - 1 + 1) * convDen α (K - 1) ≤ convDen α (K - 1 + 1) := by
        rw [convDen_succ_eq]; exact Nat.le_add_right _ _
      rw [hK_eq] at hnat; dsimp only [A_K, qm]; exact_mod_cast hnat
    have haK_pos : (0 : ℝ) < A_K := by
      dsimp only [A_K]; rw [← hK_eq]; exact_mod_cast one_le_cfPartQuotNat_succ hα (K - 1)
    have hqm_pos : (0 : ℝ) < (qm : ℝ) := Nat.cast_pos.mpr hqm_pos_nat
    have hN_lt_prod : (N : ℝ) < A_K * (qm : ℝ) :=
      (hN_le_prod.trans_eq (mul_assoc c _ _)).trans_lt
        (mul_lt_of_lt_one_left (mul_pos haK_pos hqm_pos) hc_lt1)
    exact_mod_cast hN_lt_prod.trans_le hprod_le
  have hkl_prev := hk_KL (K - 1) (by omega)
  have hKm1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKm1_ge : (K : ℝ) / 2 ≤ ((K - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hK1, Nat.cast_one]; linarith only [hKR]
  have hKm1_le : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.sub_le K 1)
  have hL_prev_lo : (1 / 4 : ℝ) * (K : ℝ) ≤ Real.log (qm : ℝ) := by
    have h1 : (γ / 2) * ((K - 1 : ℕ) : ℝ) ≤ Real.log (qm : ℝ) :=
      ((lt_div_iff₀ hKm1_pos).mp hkl_prev.1).le
    have h2 : (γ / 2) * ((K : ℝ) / 2) ≤ (γ / 2) * ((K - 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hKm1_ge (by positivity : 0 ≤ γ / 2)
    have h3 : (1 / 4 : ℝ) * (K : ℝ) ≤ (γ / 2) * ((K : ℝ) / 2) := by
      nlinarith only [hγ_gt1, hKR]
    linarith only [h1, h2, h3]
  have hL_prev_pos : 0 < Real.log (qm : ℝ) := lt_of_lt_of_le (by positivity) hL_prev_lo
  have hL_prev_hi : Real.log (qm : ℝ) ≤ 2 * γ * (K : ℝ) :=
    (((div_lt_iff₀ hKm1_pos).mp hkl_prev.2).le).trans
      (mul_le_mul_of_nonneg_left hKm1_le (by positivity))
  have hL_cut_ub : ∀ {d : ℕ}, 1 ≤ d → d ≤ d_max →
      Real.log (4 * (d : ℝ) * (convDen α (K + 2 * d + 1) : ℝ)) ≤
        L_cut_factor * (K : ℝ) := fun {d} hd1 hdd ↦ by
    have hdR : (d : ℝ) ≤ (d_max : ℝ) := Nat.cast_le.mpr hdd
    have h4d_le_K : 4 * (d : ℝ) ≤ (K : ℝ) := by
      have h4d_nat : 4 * d ≤ K := (Nat.mul_le_mul_left 4 hdd).trans hK_dmax
      exact_mod_cast h4d_nat
    have hkl_d := hk_KL (K + 2 * d + 1) (by omega)
    have hpos_idx : (0 : ℝ) < ((K + 2 * d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_q_d : Real.log (convDen α (K + 2 * d + 1) : ℝ) ≤
        2 * γ * (3 * (d_max : ℝ) + 1) * (K : ℝ) := by
      have h1 := ((div_lt_iff₀ hpos_idx).mp hkl_d.2).le
      have hidx_le : ((K + 2 * d + 1 : ℕ) : ℝ) ≤ (3 * (d_max : ℝ) + 1) * (K : ℝ) := by
        have hd_posR : (1 : ℝ) ≤ (d_max : ℝ) := Nat.one_le_cast.mpr hd_max_ge1
        push_cast; nlinarith only [hdR, hd_posR, hKR]
      exact h1.trans ((mul_le_mul_of_nonneg_left hidx_le (by positivity : 0 ≤ 2 * γ)).trans_eq
        (by ring))
    have hlog4d : Real.log (4 * (d : ℝ)) ≤ (K : ℝ) :=
      (Real.log_le_log (by positivity) h4d_le_K).trans
        ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
    have hmul_log : Real.log (4 * (d : ℝ) * (convDen α (K + 2 * d + 1) : ℝ)) =
        Real.log (4 * (d : ℝ)) + Real.log (convDen α (K + 2 * d + 1) : ℝ) :=
      Real.log_mul (by positivity) (Nat.cast_pos.mpr (one_le_convDen hα _)).ne'
    rw [hmul_log]
    linarith [hlog4d, hlog_q_d, show L_cut_factor * (K : ℝ) =
      (K : ℝ) + 2 * γ * (3 * (d_max : ℝ) + 1) * (K : ℝ) by dsimp only [L_cut_factor]; ring]
  have hmain_raw := le_neg_one_pow_mul_periodicBirkhoffSum_log_fract_sub hα x₁ hK1
    (Nat.dvd_of_mod_eq_zero hq_mod) hb_lo hb_quarter
  have hsign_c₂ : c₂ * (-1 : ℝ) ^ K = |c₂| := by
    split_ifs at hk_par with hc₂_pos
    · rw [(Nat.even_iff.mpr hk_par).neg_one_pow, mul_one, abs_of_pos hc₂_pos]
    · rw [(Nat.odd_iff.mpr hk_par).neg_one_pow, mul_neg_one,
        abs_of_neg (lt_of_le_of_ne (not_lt.mp hc₂_pos) hc₂_ne)]
  have hmain_c₂ : (|c₂| * δ / 16) * A_K * Real.log (qm : ℝ) ≤
      c₂ * periodicBirkhoffSum f_log α 0 (b * qm) := by
    have hsq1 : (-1 : ℝ) ^ K * (-1 : ℝ) ^ K = 1 := by rw [← mul_pow]; norm_num
    rw [show c₂ * periodicBirkhoffSum f_log α 0 (b * qm) =
      |c₂| * ((-1 : ℝ) ^ K * periodicBirkhoffSum f_log α 0 (b * qm)) by
        rw [← hsign_c₂, mul_assoc, ← mul_assoc ((-1 : ℝ) ^ K), hsq1, one_mul]]
    have hm := mul_le_mul_of_nonneg_left hmain_raw hc₂_abs_pos.le
    dsimp only [A_K] at hm ⊢
    linarith [hm, show |c₂| * (1 / 16 * δ * (cfPartQuotNat α K : ℝ) * Real.log (qm : ℝ)) =
      (|c₂| * δ / 16) * (cfPartQuotNat α K : ℝ) * Real.log (qm : ℝ) by ring]
  have hdet_cmp := abs_periodicBirkhoffSum_log_fract_sub_ostrowski_sawtooth_le hα x₁ hK16
    hN'_lt (hN_split ▸ hN_lt_qK) hsum_pref
  have hasym_rem : |c₂ * periodicBirkhoffSum f_log α (((b * qm : ℕ) : ℝ) * α) N'| ≤
      (|c₂| * B_coef * (2 * γ + 1) + C_det_asym) * (K : ℝ) ^ 2 := by
    rw [abs_mul]
    have hcut_x₁ := hL_cut_ub hs1 hd_max_x₁
    have hdet_K2 : 88 * (K : ℝ) ^ 2 + (K : ℝ) * (6 * Real.log (qm : ℝ) +
        4 * Real.log (4 * (x₁.den : ℝ) * (convDen α (K + 2 * x₁.den + 1) : ℝ)) + 8) ≤
        (88 + 12 * γ + 4 * L_cut_factor + 8) * (K : ℝ) ^ 2 := by
      have hlin : 6 * Real.log (qm : ℝ) +
          4 * Real.log (4 * (x₁.den : ℝ) * (convDen α (K + 2 * x₁.den + 1) : ℝ)) + 8 ≤
          (12 * γ + 4 * L_cut_factor + 8) * (K : ℝ) := by linarith only [hL_prev_hi, hcut_x₁, hKR]
      have hm := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ (K : ℝ))
      linarith [hm, show (88 + 12 * γ + 4 * L_cut_factor + 8) * (K : ℝ) ^ 2 =
        88 * (K : ℝ) ^ 2 + (K : ℝ) * ((12 * γ + 4 * L_cut_factor + 8) * (K : ℝ)) by ring]
    have hl2_K2 : B_coef * (K : ℝ) * (Real.log (qm : ℝ) + (K : ℝ)) ≤
        B_coef * (2 * γ + 1) * (K : ℝ) ^ 2 := by
      have h1 : Real.log (qm : ℝ) + (K : ℝ) ≤ (2 * γ + 1) * (K : ℝ) := by linarith only [hL_prev_hi]
      have hm := mul_le_mul_of_nonneg_left h1 (mul_nonneg hB_coef_nn (Nat.cast_nonneg K))
      linarith [hm, show B_coef * (K : ℝ) * ((2 * γ + 1) * (K : ℝ)) =
        B_coef * (2 * γ + 1) * (K : ℝ) ^ 2 by ring]
    set S_rem_f := periodicBirkhoffSum f_log α (((b * qm : ℕ) : ℝ) * α) N'
    set S_rem_s := ∑ ℓ ∈ Finset.range (K - 1),
      Real.log (convDen α ℓ : ℝ) *
        periodicBirkhoffSum (shiftedSawtooth (x₁ : ℝ)) α
          (((ostrowskiUpperTail α K b N' (ℓ + 1) : ℕ) : ℝ) * α)
          (ostrowskiDigit α N' ℓ * convDen α ℓ)
    have htri : |S_rem_f| ≤ |S_rem_f - S_rem_s| + |S_rem_s| := by
      simpa using abs_sub_le S_rem_f S_rem_s 0
    have htot : |S_rem_f| ≤
        (B_coef * (2 * γ + 1) + (88 + 12 * γ + 4 * L_cut_factor + 8)) * (K : ℝ) ^ 2 := by
      have h1 := hdet_cmp.trans hdet_K2
      have h2 := hl2_rem.trans hl2_K2
      linarith [htri, h1, h2,
        show (B_coef * (2 * γ + 1) + (88 + 12 * γ + 4 * L_cut_factor + 8)) * (K : ℝ) ^ 2 =
          B_coef * (2 * γ + 1) * (K : ℝ) ^ 2 +
            (88 + 12 * γ + 4 * L_cut_factor + 8) * (K : ℝ) ^ 2 by ring]
    have hm := mul_le_mul_of_nonneg_left htot hc₂_abs_pos.le
    dsimp only [C_det_asym] at hm ⊢
    linarith [hm, show |c₂| * ((B_coef * (2 * γ + 1) +
          (88 + 12 * γ + 4 * L_cut_factor + 8)) * (K : ℝ) ^ 2) =
      (|c₂| * B_coef * (2 * γ + 1) +
        |c₂| * (88 + 12 * γ + 4 * L_cut_factor + 8)) * (K : ℝ) ^ 2 by ring]
  have hsym_tot : |∑ i : Fin m_s,
        w_sym i * periodicBirkhoffSum (fun x ↦ symLogKernel (x - (y_sym i : ℝ))) α 0 N| ≤
      23 * W_sym_sum * A_K * Real.log (K : ℝ) + C_sym_sq * (K : ℝ) ^ 2 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m_s)),
        |w_sym i * periodicBirkhoffSum (fun x ↦ symLogKernel (x - (y_sym i : ℝ))) α 0 N| ≤
          |w_sym i| * (23 * A_K * Real.log (K : ℝ)) +
            (|w_sym i| * C_sym_fn i * (2 + 2 * γ + L_cut_factor)) * (K : ℝ) ^ 2 :=
      fun i _ ↦ by
        rw [abs_mul]
        have hbi := hCsym_bd i hα hK16 hN_lt_qK ha_sq hsum_pref
        have hcut_i := hL_cut_ub (y_sym i).pos (hd_max_y i)
        have hlin_i : (K : ℝ) + Real.log (qm : ℝ) +
            Real.log (4 * ((y_sym i).den : ℝ) *
              (convDen α (K + 2 * (y_sym i).den + 1) : ℝ)) + 1 ≤
            (2 + 2 * γ + L_cut_factor) * (K : ℝ) := by linarith only [hL_prev_hi, hcut_i, hKR]
        have hsq_i : C_sym_fn i * (K : ℝ) * ((K : ℝ) + Real.log (qm : ℝ) +
            Real.log (4 * ((y_sym i).den : ℝ) *
              (convDen α (K + 2 * (y_sym i).den + 1) : ℝ)) + 1) ≤
            C_sym_fn i * (2 + 2 * γ + L_cut_factor) * (K : ℝ) ^ 2 :=
          (mul_le_mul_of_nonneg_left hlin_i
            (mul_nonneg (hCsym_pos i).le (by positivity))).trans_eq (by ring)
        have hm := mul_le_mul_of_nonneg_left (hbi.trans (add_le_add le_rfl hsq_i))
          (abs_nonneg (w_sym i))
        dsimp only [A_K] at hm ⊢
        linarith [hm, show |w_sym i| * (23 * (cfPartQuotNat α K : ℝ) * Real.log (K : ℝ) +
            C_sym_fn i * (2 + 2 * γ + L_cut_factor) * (K : ℝ) ^ 2) =
          |w_sym i| * (23 * (cfPartQuotNat α K : ℝ) * Real.log (K : ℝ)) +
            (|w_sym i| * C_sym_fn i * (2 + 2 * γ + L_cut_factor)) * (K : ℝ) ^ 2 by ring]
    have hsum_le := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum_le
    dsimp only [W_sym_sum, C_sym_sq]
    linarith [hsum_le, show W_sym_sum * (23 * A_K * Real.log (K : ℝ)) =
      23 * W_sym_sum * A_K * Real.log (K : ℝ) by ring]
  have hbv_bd : |periodicBirkhoffSum h_bv α 0 N| ≤
      2 * V_bv * A_K * Real.log (K : ℝ) + 4 * V_bv * (K : ℝ) ^ 2 := by
    have hraw := abs_periodicBirkhoffSum_bv_scale_le hbv_per hbv hα hN'_lt (b := b)
    rw [← hN_split] at hraw
    have hlogK_ge2 : 2 ≤ Real.log (K : ℝ) := two_le_log_of_sixteen_le hK16
    have hb_le_Alog : (b : ℝ) ≤ A_K * Real.log (K : ℝ) := by
      have hb_A : (b : ℝ) ≤ A_K := Nat.cast_le.mpr hb_le_aK
      calc (b : ℝ) ≤ A_K * 1 := by linarith only [hb_A]
        _ ≤ A_K * Real.log (K : ℝ) :=
            mul_le_mul_of_nonneg_left (by linarith only [hlogK_ge2]) (Nat.cast_nonneg _)
    have hpref_K2 : ∑ i ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α i : ℝ) ≤
        2 * (K : ℝ) ^ 2 := by
      have hlogK_le : Real.log (K : ℝ) ≤ (K : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only [hKR])
      have hcast : ∑ i ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α i : ℝ) =
          ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) :=
        (Nat.cast_sum _ _).symm
      rw [hcast]
      exact hsum_pref.trans
        (mul_le_mul_of_nonneg_left hlogK_le (by positivity) |>.trans_eq (by ring))
    linarith [hraw, mul_le_mul_of_nonneg_left hb_le_Alog (by positivity : 0 ≤ 2 * V_bv),
      mul_le_mul_of_nonneg_left hpref_K2 (by positivity : 0 ≤ 2 * V_bv)]
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by
    have hL : ((K - 1 : ℕ) : ℕ∞) ≤ cfLength α := by
      rw [cfLength_eq_top_iff.mpr hα]; exact le_top
    have hq3 : 3 ≤ qm := (by omega : 3 ≤ K - 1).trans (le_convDen_of_le_cfLength hL)
    exact_mod_cast (by omega : 1 < N))
  have hlogN_bounds : Real.log (N : ℝ) ≤ 8 * γ * (K : ℝ) ∧
      Real.log (N : ℝ) ≤ 16 * Real.log (qm : ℝ) := by
    have h3 : c * A_K ≤ (K : ℝ) ^ 2 :=
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hc_lt1.le).trans (by exact_mod_cast ha_sq.le)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hqm_pos_nat.trans_le hqN)
    have hlp := Real.log_le_log hN_pos
      (hN_le_prod.trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)))
    rw [Real.log_mul (by positivity) (Nat.cast_pos.mpr hqm_pos_nat).ne',
      Real.log_pow, Nat.cast_two] at hlp
    have hlogK_le : Real.log (K : ℝ) ≤ (K : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only [hKR])
    refine ⟨by nlinarith only [hlp, hlogK_le, hL_prev_hi, hγ_gt1, hKR],
      by linarith only [hlp, hlogK_le, hL_prev_lo]⟩
  have hpiece1 : Real.log (N : ℝ) * ψ (Real.log (N : ℝ)) ≤
      (|c₂| * δ / 32) * A_K * Real.log (qm : ℝ) := by
    have hψ_le : ψ (Real.log (N : ℝ)) ≤ ψ (8 * γ * (K : ℝ)) := hψ_mono hlogN_bounds.1
    have hm512 := mul_le_mul_of_nonneg_left hA_ψ (by positivity : 0 ≤ |c₂| * δ / 32)
    have hsimp : (|c₂| * δ / 32) * ((512 / (|c₂| * δ)) * ψ (8 * γ * (K : ℝ))) =
        16 * ψ (8 * γ * (K : ℝ)) := by field_simp [hc₂_abs_pos.ne', hδ_pos.ne']; ring
    have h1 := mul_le_mul hlogN_bounds.2 hψ_le (hψ_pos _ hlogN_pos).le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (by linarith only [hm512, hsimp] :
      16 * ψ (8 * γ * (K : ℝ)) ≤ (|c₂| * δ / 32) * A_K) hL_prev_pos.le
    linarith [h1, h2, show 16 * Real.log (qm : ℝ) * ψ (8 * γ * (K : ℝ)) =
      16 * ψ (8 * γ * (K : ℝ)) * Real.log (qm : ℝ) by ring]
  let d_slope : ℝ := |c₂| * δ / 256
  have hd_pos : 0 < d_slope := by dsimp only [d_slope]; positivity
  have hpiece2 : C_sub * A_K * Real.log (K : ℝ) ≤
      (|c₂| * δ / 64) * A_K * Real.log (qm : ℝ) := by
    have hsqrt_le : 2 * C_sub / d_slope ≤ Real.sqrt (K : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C_sub / d_slope)]
      exact Real.sqrt_le_sqrt hK_sub_sq
    have hlog_sqrt : Real.log (K : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < (K : ℝ)))
      rw [Real.log_sqrt (by positivity)] at h; linarith
    have hC_sub_K : C_sub * Real.log (K : ℝ) ≤ d_slope * (K : ℝ) := by
      have hm1 : 2 * C_sub * Real.sqrt (K : ℝ) ≤ d_slope * (K : ℝ) := by
        have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd_pos).mp hsqrt_le)
          (Real.sqrt_nonneg (K : ℝ))
        have hsq : Real.sqrt (K : ℝ) * d_slope * Real.sqrt (K : ℝ) = d_slope * (K : ℝ) := by
          rw [mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg K), mul_comm]
        linarith only [h, hsq]
      have hm2 := mul_le_mul_of_nonneg_left hlog_sqrt hC_sub_pos.le
      linarith [hm1, hm2, show C_sub * (2 * Real.sqrt (K : ℝ)) =
        2 * C_sub * Real.sqrt (K : ℝ) by ring]
    have h1 := mul_le_mul_of_nonneg_left hC_sub_K (Nat.cast_nonneg (cfPartQuotNat α K))
    have h2 := mul_le_mul_of_nonneg_left hL_prev_lo
      (by positivity : 0 ≤ (|c₂| * δ / 64) * A_K)
    dsimp only [d_slope, A_K] at h1 h2 ⊢
    linarith [h1, h2,
      show (|c₂| * δ / 64) * (cfPartQuotNat α K : ℝ) * ((1 / 4 : ℝ) * (K : ℝ)) =
        (cfPartQuotNat α K : ℝ) * ((|c₂| * δ / 256) * (K : ℝ)) by ring,
      show C_sub * (cfPartQuotNat α K : ℝ) * Real.log (K : ℝ) =
        (cfPartQuotNat α K : ℝ) * (C_sub * Real.log (K : ℝ)) by ring]
  have hpiece3 : W_tot * (K : ℝ) ^ 2 ≤
      (|c₂| * δ / 64) * A_K * Real.log (qm : ℝ) := by
    have h1 : (W_tot + 1) * (K : ℝ) ≤ d_slope * A_K := by
      change ((W_tot + 1) / d_slope) * (K : ℝ) ≤ A_K at hA_lin
      have hm := mul_le_mul_of_nonneg_left hA_lin hd_pos.le
      have hs_eq : d_slope * (((W_tot + 1) / d_slope) * (K : ℝ)) = (W_tot + 1) * (K : ℝ) := by
        field_simp [hd_pos.ne']
      linarith only [hm, hs_eq]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (K : ℝ))
    have h3 := mul_le_mul_of_nonneg_left hL_prev_lo
      (by positivity : 0 ≤ (|c₂| * δ / 64) * A_K)
    dsimp only [d_slope] at h2
    linarith [h2, h3, sq_nonneg (K : ℝ),
      show (W_tot + 1) * (K : ℝ) * (K : ℝ) = W_tot * (K : ℝ) ^ 2 + (K : ℝ) ^ 2 by ring,
      show (|c₂| * δ / 64) * A_K * ((1 / 4 : ℝ) * (K : ℝ)) =
        (|c₂| * δ / 256) * A_K * (K : ℝ) by ring]
  have hS_log_add : c₂ * periodicBirkhoffSum f_log α 0 N =
      c₂ * periodicBirkhoffSum f_log α 0 (b * qm) +
        c₂ * periodicBirkhoffSum f_log α (((b * qm : ℕ) : ℝ) * α) N' := by
    conv_lhs => rw [hN_split]
    rw [periodicBirkhoffSum_add, zero_add, mul_add]
  rw [hF_split α N, hS_log_add]
  have hn1 := neg_abs_le (c₂ * periodicBirkhoffSum f_log α (((b * qm : ℕ) : ℝ) * α) N')
  have hn2 := neg_abs_le
    (∑ i : Fin m_s, w_sym i *
      periodicBirkhoffSum (fun x ↦ symLogKernel (x - (y_sym i : ℝ))) α 0 N)
  have hn3 := neg_abs_le (periodicBirkhoffSum h_bv α 0 N)
  have hsplit_main : (|c₂| * δ / 16) * A_K * Real.log (qm : ℝ) =
      (|c₂| * δ / 32) * A_K * Real.log (qm : ℝ) +
        (|c₂| * δ / 64) * A_K * Real.log (qm : ℝ) +
        (|c₂| * δ / 64) * A_K * Real.log (qm : ℝ) := by ring
  have hsub_sum : 23 * W_sym_sum * A_K * Real.log (K : ℝ) +
      2 * V_bv * A_K * Real.log (K : ℝ) ≤ C_sub * A_K * Real.log (K : ℝ) := by
    have hnn : 0 ≤ A_K * Real.log (K : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith only [hKR]))
    have hm := mul_le_mul_of_nonneg_right hC_sub_ge hnn
    linarith [hm, show (23 * W_sym_sum + 2 * V_bv) * (A_K * Real.log (K : ℝ)) =
        23 * W_sym_sum * A_K * Real.log (K : ℝ) + 2 * V_bv * A_K * Real.log (K : ℝ) by ring,
      show C_sub * (A_K * Real.log (K : ℝ)) = C_sub * A_K * Real.log (K : ℝ) by ring]
  have hW_sum : (|c₂| * B_coef * (2 * γ + 1) + C_det_asym) * (K : ℝ) ^ 2 +
        C_sym_sq * (K : ℝ) ^ 2 + 4 * V_bv * (K : ℝ) ^ 2 ≤
      W_tot * (K : ℝ) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hW_tot_ge (sq_nonneg (K : ℝ))
    linarith [hm, show ((|c₂| * B_coef * (2 * γ + 1) + C_det_asym) + C_sym_sq + 4 * V_bv) *
          (K : ℝ) ^ 2 =
        (|c₂| * B_coef * (2 * γ + 1) + C_det_asym) * (K : ℝ) ^ 2 +
          C_sym_sq * (K : ℝ) ^ 2 + 4 * V_bv * (K : ℝ) ^ 2 by ring]
  linarith only [hmain_c₂, hn1, hasym_rem, hn2, hsym_tot, hn3, hbv_bd,
    hpiece1, hpiece2, hpiece3, hsplit_main, hsub_sum, hW_sum]

/-- **Unconditional upper-density-`1` engine for asymmetric logarithmic singularities plus
symmetric logarithmic kernels and `1`-periodic BV remainders**: requires ONLY `c₂ ≠ 0`,
`Monotone ψ`, `∀ x > 0, 0 < ψ x`, and `¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))`. -/
theorem ae_restrict_Ico_asymLog_add_symLogs_add_bv_pos_eq_one_zero
    {F : ℝ → ℝ} (x₁ : ℚ) {c₂ : ℝ} (hc₂_ne : c₂ ≠ 0)
    {m_s : ℕ} (w_sym : Fin m_s → ℝ) (y_sym : Fin m_s → ℚ)
    {h_bv : ℝ → ℝ} (hbv_per : Function.Periodic h_bv 1)
    (hbv : BoundedVariationOn h_bv (Set.Ico (0 : ℝ) 1))
    (hF_eq : ∀ x : ℝ, F x = c₂ * Real.log (Int.fract (x - (x₁ : ℝ))) +
      (∑ i : Fin m_s, w_sym i * symLogKernel (x - (y_sym i : ℝ))) + h_bv x)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ x, 0 < x → 0 < ψ x)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity (birkhoffPosGeSet F α 0
        (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ)))) = 1 := by
  let P := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure P := isProbabilityMeasure_restrict_Ico
  have hc₂_abs_pos : 0 < |c₂| := abs_pos.mpr hc₂_ne
  let s : ℕ := x₁.den
  have hs1 : 1 ≤ s := x₁.pos
  let c : ℝ := 1 / (4 * (s : ℝ))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_le_quarter : c ≤ 1 / 4 := by
    dsimp only [c]; have : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs1
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hc_lt1 : c < 1 := hc_le_quarter.trans_lt (by norm_num)
  let a_par : ℕ := if 0 < c₂ then 0 else 1
  have ha_par_lt : a_par < 2 := by dsimp only [a_par]; split_ifs <;> omega
  let γ : ℝ := GenContFract.khintchineLevyConst
  have hγ_gt1 : 1 < γ := GenContFract.one_lt_khintchineLevyConst
  let C₂ : ℝ := 8 * γ
  have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; positivity
  obtain ⟨C_bad, hC_bad_pos, Bad, hBad_meas, hBad_prob, hBad_rem⟩ :=
    exists_badLogSawtoothSet_bounds x₁
  let C_sym_fn : Fin m_s → ℝ := fun i ↦
    (exists_abs_periodicBirkhoffSum_symLogKernel_scale_le (y_sym i)).choose
  have hCsym_pos : ∀ i, 0 < C_sym_fn i := fun i ↦
    (exists_abs_periodicBirkhoffSum_symLogKernel_scale_le (y_sym i)).choose_spec.1
  have hCsym_bd : ∀ (i : Fin m_s) {α : ℝ}, Irrational α → ∀ {K N : ℕ},
      16 ≤ K → N < convDen α K → cfPartQuotNat α K < K ^ 2 →
      ((∑ l ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α l : ℕ) : ℝ) ≤
        2 * (K : ℝ) * Real.log (K : ℝ) →
      |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (y_sym i : ℝ))) α 0 N| ≤
        23 * (cfPartQuotNat α K : ℝ) * Real.log (K : ℝ) +
          C_sym_fn i * (K : ℝ) * ((K : ℝ) + Real.log (convDen α (K - 1) : ℝ) +
            Real.log (4 * ((y_sym i).den : ℝ) *
              (convDen α (K + 2 * (y_sym i).den + 1) : ℝ)) + 1) :=
    fun i ↦ (exists_abs_periodicBirkhoffSum_symLogKernel_scale_le (y_sym i)).choose_spec.2
  let d_max : ℕ := max x₁.den (Finset.univ.sup fun i : Fin m_s ↦ (y_sym i).den)
  have hd_max_x₁ : x₁.den ≤ d_max := le_max_left _ _
  have hd_max_y : ∀ i : Fin m_s, (y_sym i).den ≤ d_max := fun i ↦
    (Finset.le_sup (f := fun j : Fin m_s ↦ (y_sym j).den) (Finset.mem_univ i)).trans
      (le_max_right _ _)
  let V_bv : ℝ := (eVariationOn h_bv (Set.Ico (0 : ℝ) 1)).toReal
  have hV_bv_nn : 0 ≤ V_bv := ENNReal.toReal_nonneg
  let W_sym_sum : ℝ := ∑ i : Fin m_s, |w_sym i|
  have hW_sym_nn : 0 ≤ W_sym_sum := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C_sub : ℝ := 23 * W_sym_sum + 2 * V_bv + 1
  have hC_sub_pos : 0 < C_sub := by dsimp only [C_sub]; positivity
  let L_cut_factor : ℝ := 1 + 2 * γ * (3 * (d_max : ℝ) + 1)
  have hL_cut_factor_pos : 0 < L_cut_factor := by dsimp only [L_cut_factor]; positivity
  let C_sym_sq : ℝ := ∑ i : Fin m_s,
    |w_sym i| * C_sym_fn i * (2 + 2 * γ + L_cut_factor)
  have hCsym_sq_nn : 0 ≤ C_sym_sq := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (hCsym_pos i).le) (by positivity)
  let C_det_asym : ℝ := |c₂| * (88 + 12 * γ + 4 * L_cut_factor + 8)
  have hC_det_asym_pos : 0 < C_det_asym := by dsimp only [C_det_asym]; positivity
  let f_log : ℝ → ℝ := fun x ↦ Real.log (Int.fract (x - (x₁ : ℝ)))
  have hF_split : ∀ (α : ℝ) (N : ℕ), periodicBirkhoffSum F α 0 N =
      c₂ * periodicBirkhoffSum f_log α 0 N +
        (∑ i : Fin m_s,
          w_sym i * periodicBirkhoffSum (fun x ↦ symLogKernel (x - (y_sym i : ℝ))) α 0 N) +
        periodicBirkhoffSum h_bv α 0 N := fun α N ↦ by
    have hf_int : IntegrableOn (fun x ↦ c₂ * f_log x) (Set.Ico (0 : ℝ) 1) :=
      (integrableOn_log_fract_sub_det (x₁ : ℝ)).const_mul c₂
    have hs_int : IntegrableOn
        (fun x ↦ ∑ i : Fin m_s, w_sym i * symLogKernel (x - (y_sym i : ℝ)))
        (Set.Ico (0 : ℝ) 1) := by
      change Integrable (fun x ↦ ∑ i : Fin m_s, w_sym i * symLogKernel (x - (y_sym i : ℝ))) _
      exact integrable_finsetSum Finset.univ fun i _ ↦
        (integrableOn_symLogKernel_sub (y_sym i : ℝ)).const_mul (w_sym i)
    have hbv_int := integrableOn_of_periodic_bv_Ico hbv_per hbv
    have hfun : F = fun x ↦ (c₂ * f_log x +
        ∑ i : Fin m_s, w_sym i * symLogKernel (x - (y_sym i : ℝ))) + h_bv x :=
      funext hF_eq
    rw [hfun,
      periodicBirkhoffSum_add_fun
        (f := fun x ↦ c₂ * f_log x +
          ∑ i : Fin m_s, w_sym i * symLogKernel (x - (y_sym i : ℝ)))
        (g := h_bv) (hf_int.add hs_int) hbv_int,
      periodicBirkhoffSum_add_fun (f := fun x ↦ c₂ * f_log x)
        (g := fun x ↦ ∑ i : Fin m_s, w_sym i * symLogKernel (x - (y_sym i : ℝ)))
        hf_int hs_int,
      periodicBirkhoffSum_smul_fun,
      periodicBirkhoffSum_finset_sum Finset.univ w_sym
        (fun i x ↦ symLogKernel (x - (y_sym i : ℝ)))
        (fun i _ ↦ integrableOn_symLogKernel_sub _)]
  have hae_m : ∀ᵐ α ∂P, ∀ m : ℕ,
      (1 - 1 / (2 * ((m : ℝ) + 2))) ^ 2 ≤
        upperNaturalDensity (birkhoffPosGeSet F α 0
          (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ)))) := by
    rw [MeasureTheory.ae_all_iff]; intro m
    let ε_m : ℝ := 1 / (2 * ((m : ℝ) + 2))
    have hε0 : 0 < ε_m := by dsimp only [ε_m]; positivity
    have hε1 : ε_m < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
    let δ : ℝ := c * ε_m
    have hδ_pos : 0 < δ := mul_pos hc_pos hε0
    have hδ_lt_c : δ < c := mul_lt_of_lt_one_right hc_pos hε1
    have hratio : ((c - δ) / c) * (1 - ε_m) = (1 - ε_m) ^ 2 := by
      dsimp only [δ]; field_simp [hc_pos.ne']
    let d_slope : ℝ := |c₂| * δ / 256
    have hd_pos : 0 < d_slope := by dsimp only [d_slope]; positivity
    let C₁ : ℝ := 512 / (|c₂| * δ) + 1
    have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
    let φ₀ : ℕ → ℝ := fun k ↦ if k = 0 then 0 else C₁ * ψ (C₂ * (k : ℝ))
    have hφ₀_nn : ∀ k, 0 ≤ φ₀ k := fun k ↦ by
      cases k with
      | zero => simp [φ₀]
      | succ k =>
        simp only [φ₀, Nat.succ_ne_zero, ↓reduceIte]
        exact mul_nonneg hC₁_pos.le (hψ_pos _ (by positivity)).le
    have hφ₀_mono : Monotone φ₀ := fun i j hij ↦ by
      cases i with
      | zero => exact (by simp [φ₀] : φ₀ 0 = 0).trans_le (hφ₀_nn j)
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          simp only [φ₀, Nat.succ_ne_zero, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left
            (hψ_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hC₂_pos.le)) hC₁_pos.le
    have hφ₀_div : ¬ Summable (fun k : ℕ ↦ 1 / φ₀ (k + 1)) := by
      simpa only [φ₀, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one] using
        not_summable_inv_comp_mul_of_monotone hψ_mono hψ_pos hψ_div hC₁_pos hC₂_pos
    let η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have hη0 : ∀ n, 0 < η n := fun n ↦ by dsimp only [η]; positivity
    have hη1 : ∀ n, η n ≤ 1 / 2 := fun n ↦
      one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let B_seq : ℕ → ℕ := fun n ↦
      Nat.ceil (C_bad * 208 * ((max 2 s : ℕ) : ℝ) ^ 2 / η n) + 1
    have hB_pos : ∀ n, 1 ≤ B_seq n := fun n ↦ Nat.succ_pos _
    let B_coef_fn : ℕ → ℝ := fun n ↦
      48 + 2 * (((B_seq n) ^ 2 : ℕ) : ℝ) / Real.sqrt ε_m
    have hB_coef_nn : ∀ n, 0 ≤ B_coef_fn n := fun n ↦ by dsimp only [B_coef_fn]; positivity
    let W_rem : ℕ → ℝ := fun n ↦
      |c₂| * B_coef_fn n * (2 * γ + 1) + C_det_asym + C_sym_sq + 4 * V_bv + 1
    have hW_pos : ∀ n, 0 < W_rem n := fun n ↦ by
      dsimp only [W_rem]
      have : 0 ≤ |c₂| * B_coef_fn n * (2 * γ + 1) :=
        mul_nonneg (mul_nonneg hc₂_abs_pos.le (hB_coef_nn n)) (by positivity)
      linarith [hCsym_sq_nn, hV_bv_nn, hC_det_asym_pos]
    let M_lin : ℕ → ℝ := fun n ↦ (W_rem n + 1) / d_slope
    have hM_pos : ∀ n, 0 < M_lin n := fun n ↦ div_pos (by linarith [hW_pos n]) hd_pos
    let g_seq : ℕ → ℕ → ℝ := fun n k ↦
      if k = 0 then 0 else max (φ₀ k) (M_lin n * (k : ℝ))
    have h_avoid : ∀ n : ℕ, ∃ S : Set ℝ, MeasurableSet S ∧
        (1 - η n) ^ 2 ≤ P.real S ∧
        ∀ᵐ α ∂P, α ∈ S →
          {K : ℕ | 1 ≤ K ∧ K % 2 = a_par ∧ convDen α (K - 1) % s = 0 ∧
            g_seq n K < (cfPartQuotNat α K : ℝ) ∧ cfPartQuotNat α K < K ^ 2 ∧
            ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) ≤
              2 * (K : ℝ) * Real.log (K : ℝ) ∧ α ∉ Bad (B_seq n) K}.Infinite := fun n ↦ by
      obtain ⟨hg_mono, hg_nn, hg_div⟩ :=
        not_summable_max_linear hφ₀_mono hφ₀_nn hφ₀_div (hM_pos n)
      refine ae_restrict_Ico_infinite_mod_avoidBad hg_mono hg_nn hg_div
        (by omega : 1 ≤ 2) hs1 ha_par_lt (by omega : 0 < s)
        (hη0 n) (hη1 n) (hBad_meas (B_seq n)) ⟨0, fun K _ ↦ ?_⟩
      have hBn_ge : C_bad * 208 * ((max 2 s : ℕ) : ℝ) ^ 2 / η n ≤ (B_seq n : ℝ) := by
        dsimp only [B_seq]; push_cast
        exact (Nat.le_ceil _).trans (by linarith)
      have hden_pos : 0 < 208 * ((max 2 s : ℕ) : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ ((max 2 s : ℕ) : ℝ) := by exact_mod_cast le_max_left 2 s
        positivity
      calc gaussMeasure.real (Bad (B_seq n) K)
          ≤ C_bad / (B_seq n : ℝ) := hBad_prob (hB_pos n) K
        _ ≤ C_bad / (C_bad * 208 * ((max 2 s : ℕ) : ℝ) ^ 2 / η n) :=
            div_le_div_of_nonneg_left hC_bad_pos.le (div_pos (by positivity) (hη0 n)) hBn_ge
        _ = η n / (208 * ((max 2 s : ℕ) : ℝ) ^ 2) := by
            field_simp [hC_bad_pos.ne', (hη0 n).ne', hden_pos.ne']
    let S_n : ℕ → Set ℝ := fun n ↦ (h_avoid n).choose
    have hSn_meas : ∀ n, MeasurableSet (S_n n) := fun n ↦ (h_avoid n).choose_spec.1
    have hSn_prob : ∀ n, (1 - η n) ^ 2 ≤ P.real (S_n n) := fun n ↦ (h_avoid n).choose_spec.2.1
    have hae_Sn : ∀ᵐ α ∂P, ∀ n : ℕ, α ∈ S_n n →
        {K : ℕ | 1 ≤ K ∧ K % 2 = a_par ∧ convDen α (K - 1) % s = 0 ∧
          g_seq n K < (cfPartQuotNat α K : ℝ) ∧ cfPartQuotNat α K < K ^ 2 ∧
          ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) ≤
            2 * (K : ℝ) * Real.log (K : ℝ) ∧ α ∉ Bad (B_seq n) K}.Infinite :=
      MeasureTheory.ae_all_iff.mpr fun n ↦ (h_avoid n).choose_spec.2.2
    have hc_lim : Tendsto (fun n : ℕ ↦ (1 - η n) ^ 2) atTop (𝓝 1) := by
      have hη_lim : Tendsto η atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ 1 - η n) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hη_lim
      simpa using h1.pow 2
    let R : ℝ → Prop := fun α ↦ α ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational α ∧
      Tendsto (fun k : ℕ ↦ Real.log (convDen α k : ℝ) / (k : ℝ)) atTop (𝓝 γ) ∧
      (∀ n : ℕ, α ∈ S_n n →
        {K : ℕ | 1 ≤ K ∧ K % 2 = a_par ∧ convDen α (K - 1) % s = 0 ∧
          g_seq n K < (cfPartQuotNat α K : ℝ) ∧ cfPartQuotNat α K < K ^ 2 ∧
          ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) ≤
            2 * (K : ℝ) * Real.log (K : ℝ) ∧ α ∉ Bad (B_seq n) K}.Infinite)
    have hR_ae : ∀ᵐ α ∂P, R α := by
      filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_Ico_irrational_logRem,
        GenContFract.ae_restrict_Ico_tendsto_log_convDen_div, hae_Sn] with α h01 hirr hkl hsn
      exact ⟨h01, hirr, hkl, hsn⟩
    rw [← hratio]
    refine ae_of_measurable_subset_lim_one hR_ae hSn_meas hc_lim hSn_prob fun n α hR hαSn ↦ ?_
    obtain ⟨hα01, hα, hkl, hsn_all⟩ := hR
    obtain ⟨k_KL, hk_KL⟩ := eventually_atTop.mp
      (hkl.eventually (Ioo_mem_nhds (by linarith : γ / 2 < γ) (by linarith : γ < 2 * γ)))
    obtain ⟨k, hk_mono, hk_mem⟩ := exists_strictMono_mem_of_infinite_logRem (hsn_all n hαSn)
    have hk_top : Tendsto k atTop atTop := hk_mono.tendsto_atTop
    let A : ℕ → ℝ := fun j ↦ (cfPartQuotNat α (k j) : ℝ)
    let q_j : ℕ → ℕ := fun j ↦ convDen α (k j - 1)
    let M_win : ℕ → ℕ := fun j ↦ Nat.floor (c * A j * (q_j j : ℝ))
    have hA_lin : ∀ j, M_lin n * (k j : ℝ) < A j := fun j ↦ by
      have hk1 := (hk_mem j).1
      have hlt := (hk_mem j).2.2.2.1
      dsimp only [g_seq] at hlt; rw [ite_eq_right (by omega)] at hlt
      exact (le_max_right _ _).trans_lt hlt
    have hA_ψ : ∀ j, C₁ * ψ (C₂ * (k j : ℝ)) < A j := fun j ↦ by
      have hk1 := (hk_mem j).1
      have hlt := (hk_mem j).2.2.2.1
      dsimp only [g_seq, φ₀] at hlt; rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hlt
      exact (le_max_left _ _).trans_lt hlt
    have hA_top : Tendsto A atTop atTop :=
      tendsto_atTop_mono' atTop (Eventually.of_forall fun j ↦ (hA_lin j).le)
        (Tendsto.const_mul_atTop (hM_pos n) (tendsto_natCast_atTop_atTop.comp hk_top))
    have hM_top : Tendsto M_win atTop atTop := by
      rw [tendsto_atTop_atTop]; intro R_tgt
      obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hA_top.eventually_ge_atTop (((R_tgt : ℝ) + 1) / c))
      refine ⟨J₀, fun j hj ↦ Nat.le_floor ?_⟩
      have hq1 : (1 : ℝ) ≤ (q_j j : ℝ) := Nat.one_le_cast.mpr (one_le_convDen hα (k j - 1))
      have ha1 : (R_tgt : ℝ) + 1 ≤ c * A j := by
        have := (div_le_iff₀ hc_pos).mp (hJ₀ j hj); linarith
      nlinarith only [hq1, ha1, hc_pos, Nat.cast_nonneg (α := ℝ) R_tgt]
    have hex_rem : ∀ j, ∃ BadN' : Finset ℕ,
        (BadN'.card : ℝ) ≤ ε_m * (q_j j : ℝ) ∧
        ∀ N' ∈ Finset.range (q_j j) \ BadN', ∀ {b : ℕ}, b ≤ cfPartQuotNat α (k j) →
          |∑ ℓ ∈ Finset.range (k j - 1),
              Real.log (convDen α ℓ : ℝ) *
                periodicBirkhoffSum (shiftedSawtooth (x₁ : ℝ)) α
                  (((ostrowskiUpperTail α (k j) b N' (ℓ + 1) : ℕ) : ℝ) * α)
                  (ostrowskiDigit α N' ℓ * convDen α ℓ)| ≤
            B_coef_fn n * (k j : ℝ) * (Real.log (q_j j : ℝ) + (k j : ℝ)) := fun j ↦ by
      obtain ⟨hk1, _, _, _, _, _, hnBad⟩ := hk_mem j
      exact hBad_rem (hB_pos n) hk1 hα01 hα hnBad hε0 hε1.le
    let BadN' : ℕ → Finset ℕ := fun j ↦ (hex_rem j).choose
    have hBadN'_card : ∀ j, ((BadN' j).card : ℝ) ≤ ε_m * (q_j j : ℝ) :=
      fun j ↦ (hex_rem j).choose_spec.1
    have hBadN'_rem : ∀ j, ∀ N' ∈ Finset.range (q_j j) \ BadN' j,
        ∀ {b : ℕ}, b ≤ cfPartQuotNat α (k j) →
          |∑ ℓ ∈ Finset.range (k j - 1),
              Real.log (convDen α ℓ : ℝ) *
                periodicBirkhoffSum (shiftedSawtooth (x₁ : ℝ)) α
                  (((ostrowskiUpperTail α (k j) b N' (ℓ + 1) : ℕ) : ℝ) * α)
                  (ostrowskiDigit α N' ℓ * convDen α ℓ)| ≤
            B_coef_fn n * (k j : ℝ) * (Real.log (q_j j : ℝ) + (k j : ℝ)) :=
      fun j ↦ (hex_rem j).choose_spec.2
    obtain ⟨J_A, hJ_A⟩ := eventually_atTop.mp (hA_top.eventually_ge_atTop (1 / c))
    have hex_win : ∀ j, ∃ B : Finset ℕ,
        (j ≥ J_A → B ⊆ Finset.Icc 1 (M_win j) ∧
          (∀ N ∈ B, 1 ≤ N ∧ N ≤ M_win j ∧ q_j j ≤ N ∧
            δ * A j ≤ ((N / q_j j : ℕ) : ℝ) ∧ ((N / q_j j : ℕ) : ℝ) ≤ c * A j ∧
            N % q_j j ∈ Finset.range (q_j j) \ BadN' j) ∧
          ((c - δ) / c - 3 / (c * A j)) * (1 - ε_m) ≤ (B.card : ℝ) / (M_win j : ℝ)) := fun j ↦ by
      by_cases hj : J_A ≤ j
      · obtain ⟨_, B, hsub, hprop, hcard⟩ := ostrowskiClosedWindow_avoidBad_card_div_ge
          hδ_pos.le hδ_lt_c (hJ_A j hj) (one_le_convDen hα (k j - 1))
          (BadN' j) hε0.le hε1.le (hBadN'_card j)
        exact ⟨B, fun _ ↦ ⟨hsub, hprop, hcard⟩⟩
      · exact ⟨∅, fun hge ↦ absurd hge hj⟩
    let B_win : ℕ → Finset ℕ := fun j ↦ (hex_win j).choose
    have hB_card : ∀ᶠ j in atTop,
        ((c - δ) / c - 3 / (c * A j)) * (1 - ε_m) ≤ ((B_win j).card : ℝ) / (M_win j : ℝ) := by
      filter_upwards [eventually_ge_atTop J_A] with j hj
      exact ((hex_win j).choose_spec hj).2.2
    have hL_lim : Tendsto (fun j ↦ ((c - δ) / c - 3 / (c * A j)) * (1 - ε_m)) atTop
        (𝓝 (((c - δ) / c) * (1 - ε_m))) := by
      have h0 : Tendsto (fun j ↦ 3 / (c * A j)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hc_pos hA_top)
      simpa only [sub_zero] using (tendsto_const_nhds.sub h0).mul_const (1 - ε_m)
    let K_sub : ℕ := Nat.ceil ((2 * C_sub / d_slope) ^ 2) + 16
    let K_min : ℕ := max (max 16 (k_KL + 2)) (max K_sub (4 * d_max))
    have hB_sub : ∀ᶠ j in atTop, ∀ N ∈ B_win j, N ∈ Set.Icc 1 (M_win j) ∧
        N ∈ birkhoffPosGeSet F α 0 (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ))) := by
      filter_upwards [eventually_ge_atTop J_A, hk_top.eventually_ge_atTop K_min]
        with j hj_JA hj_K N hN
      obtain ⟨_, hprop, _⟩ := (hex_win j).choose_spec hj_JA
      obtain ⟨hN1, hNM, hqN, hb_lo, hb_hi, hN'_good⟩ := hprop N hN
      refine ⟨⟨hN1, hNM⟩, hN1, ?_⟩
      obtain ⟨_, hk_par, hq_mod, _, ha_sq, hsum_pref, _⟩ := hk_mem j
      have hK16 : 16 ≤ k j := ((le_max_left 16 _).trans (le_max_left _ _)).trans hj_K
      have hk_kl_le : k_KL + 2 ≤ k j := ((le_max_right 16 _).trans (le_max_left _ _)).trans hj_K
      have hK_sub_le : K_sub ≤ k j := ((le_max_left K_sub _).trans (le_max_right _ _)).trans hj_K
      have hK_dmax : 4 * d_max ≤ k j :=
        ((le_max_right K_sub _).trans (le_max_right _ _)).trans hj_K
      have hK_sub_sq : (2 * C_sub / (|c₂| * δ / 256)) ^ 2 ≤ (k j : ℝ) := by
        have hceil : Nat.ceil ((2 * C_sub / d_slope) ^ 2) ≤ k j :=
          (Nat.le_add_right _ 16).trans hK_sub_le
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
      have hb_le_aK : N / q_j j ≤ cfPartQuotNat α (k j) := by
        have hqtr : ((N / q_j j : ℕ) : ℝ) ≤ A j / 4 := by
          have := mul_le_mul_of_nonneg_right hc_le_quarter (Nat.cast_nonneg (cfPartQuotNat α (k j)))
          linarith only [hb_hi, this]
        exact Nat.cast_le.mp (hqtr.trans (div_le_self (Nat.cast_nonneg _) (by norm_num)))
      have hN_le_prod : (N : ℝ) ≤ c * A j * (q_j j : ℝ) :=
        (Nat.cast_le.mpr hNM).trans (Nat.floor_le (by positivity))
      have h512 : (512 / (|c₂| * δ)) * ψ (8 * γ * (k j : ℝ)) ≤ A j := by
        have hψ_nn : 0 ≤ ψ (C₂ * (k j : ℝ)) := (hψ_pos _ (by positivity)).le
        exact (mul_le_mul_of_nonneg_right (by dsimp only [C₁]; linarith) hψ_nn).trans (hA_ψ j).le
      exact asymLog_window_pointwise_ge x₁ hc₂_ne w_sym y_sym hbv_per hbv hF_split
        hCsym_pos hCsym_bd hd_max_x₁ hd_max_y hC_sub_pos
        (by dsimp only [C_sub, W_sym_sum, V_bv]; linarith)
        hψ_mono hψ_pos hc_lt1 hc_le_quarter hδ_pos (hB_coef_nn n)
        (by dsimp only [W_rem, C_det_asym, C_sym_sq, L_cut_factor, V_bv, γ]; linarith)
        hα hk_KL hK16 hk_kl_le hK_dmax hK_sub_sq hk_par hq_mod ha_sq hsum_pref
        (hA_lin j).le h512 hqN hN_le_prod hb_lo hb_hi
        (hBadN'_rem j (N % q_j j) hN'_good hb_le_aK)
    exact le_upperNaturalDensity_of_card_filter_subseq hM_top hB_sub hL_lim hB_card
  filter_upwards [hae_m] with α hα_all
  refine upperNaturalDensity_eq_one_of_forall_one_sub_le fun ε hε ↦ ?_
  let m : ℕ := Nat.ceil (1 / ε)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1 : 1 / ε ≤ (m : ℝ) + 2 := (Nat.le_ceil (1 / ε)).trans (by linarith)
  have h2 : 1 / (2 * ((m : ℝ) + 2)) ≤ ε / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have := (div_le_iff₀ hε).mp h1
    linarith
  have hsq : 1 - ε ≤ (1 - 1 / (2 * ((m : ℝ) + 2))) ^ 2 := by
    have hpos : 0 ≤ 1 / (2 * ((m : ℝ) + 2)) := by positivity
    nlinarith only [h2, hpos, sq_nonneg (1 / (2 * ((m : ℝ) + 2)))]
  exact hsq.trans (hα_all m)

/-- **Two-sided unconditional upper-density-`1` engine** at `q = 0` for `F` decomposing as
`c₂ * log {· - x₁}` (`c₂ ≠ 0`) plus finitely many symmetric logarithmic kernels plus a `1`-periodic
bounded-variation observable. -/
theorem ae_restrict_Ico_asymLog_add_symLogs_add_bv_eq_one_zero
    {F : ℝ → ℝ} (x₁ : ℚ) {c₂ : ℝ} (hc₂_ne : c₂ ≠ 0)
    {m_s : ℕ} (w_sym : Fin m_s → ℝ) (y_sym : Fin m_s → ℚ)
    {h_bv : ℝ → ℝ} (hbv_per : Function.Periodic h_bv 1)
    (hbv : BoundedVariationOn h_bv (Set.Ico (0 : ℝ) 1))
    (hF_eq : ∀ x : ℝ, F x = c₂ * Real.log (Int.fract (x - (x₁ : ℝ))) +
      (∑ i : Fin m_s, w_sym i * symLogKernel (x - (y_sym i : ℝ))) + h_bv x)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ x, 0 < x → 0 < ψ x)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity (birkhoffPosGeSet F α 0
        (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ)))) = 1 ∧
      upperNaturalDensity (birkhoffNegLeSet F α 0
        (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ)))) = 1 := by
  have hpos_ae := ae_restrict_Ico_asymLog_add_symLogs_add_bv_pos_eq_one_zero x₁ hc₂_ne
    w_sym y_sym hbv_per hbv hF_eq hψ_mono hψ_pos hψ_div
  have hneg_ae := ae_restrict_Ico_asymLog_add_symLogs_add_bv_pos_eq_one_zero
    (F := fun x ↦ -F x) (h_bv := fun x ↦ -h_bv x) x₁ (neg_ne_zero.mpr hc₂_ne)
    (fun i ↦ -w_sym i) y_sym (fun x ↦ congrArg Neg.neg (hbv_per x))
    (LipschitzWith.id.neg.comp_boundedVariationOn hbv)
    (fun x ↦ by
      rw [hF_eq x]; simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib]; ring)
    hψ_mono hψ_pos hψ_div
  filter_upwards [hpos_ae, hneg_ae] with α hp hn
  have hset : birkhoffNegLeSet F α 0 (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ))) =
      birkhoffPosGeSet (fun x ↦ -F x) α 0 (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ))) := by
    ext N
    change (1 ≤ N ∧ periodicBirkhoffSum F α 0 N ≤ -_) ↔
      (1 ≤ N ∧ _ ≤ periodicBirkhoffSum (fun x ↦ -F x) α 0 N)
    rw [periodicBirkhoffSum_neg_fun]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
  rw [hset]
  exact ⟨hp, hn⟩

end UnconditionalAsymLogEngine

end Papers.arxiv_2303_15992
