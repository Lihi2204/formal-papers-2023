module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktoria Rudykh, Nikita Shulga, "Difference
   of irrationality measure functions", arXiv:2305.10264, https://arxiv.org/abs/2305.10264, DOI:
   https://doi.org/10.1007/s00605-023-01914-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10264.WordBlocks
public import Papers.arxiv_2305_10264.PeriodicRatios

/-!
# Case Elimination on `B`-Blocks and Main Lower-Bound Theorems

This module completes Section 3 of Viktoria Rudykh and Nikita Shulga, *Difference of
irrationality measure functions* (`arXiv:2305.10264`): eliminating all consecutive `B`-letter
configurations (Cases 1, 2.1, 2.2, 2.3.a, 2.3.b, and 2.4 of Figure 1) under the uniform
small-difference hypothesis `\eqref{eq1}`, proving finiteness of `B`-letters in `W`, and
deducing the main lower bound `C_{α,β} ≥ C_2 = √(√2 + 1) - 1` (`\label{maintheorem}`) as well as
Moshchevitin's general bound `C_{α,β} ≥ C_1 = √τ - 1` (`\label{TheoremBB}`, `\label{TheoremB}`).

## Main declarations

- `Papers.«arxiv-2305.10264».finite_isBoth_denomWord_of_eventually_diff_lt`: finiteness of
  `B`-letters in `denomWord α β` whenever `|ψ_α(t) - ψ_β(t)| < C_2 min(ψ_α(t), ψ_β(t))` holds
  for all sufficiently large `t`.
- `Papers.«arxiv-2305.10264».forall_exists_irrationalityMeasureFun_diff_ge_silverConst`,
  `Papers.«arxiv-2305.10264».le_irrationalityDiffConst_silverConst`: **Main Theorem 3**
  (`\label{maintheorem}`) — for irrational `α, β` with `α ± β ∉ ℤ` such that at least one of
  `α, β` is not continued-fraction tail equivalent to `Real.goldenRatio`, arbitrarily large
  `t ≥ T` satisfy `C_2 min(ψ_α(t), ψ_β(t)) ≤ |ψ_α(t) - ψ_β(t)|` and `C_2 ≤ C_{α,β}`.
- `Papers.«arxiv-2305.10264».forall_exists_irrationalityMeasureFun_diff_ge_goldenConst`,
  `Papers.«arxiv-2305.10264».le_irrationalityDiffConst_goldenConst`: **Theorem 2**
  (`\label{TheoremBB}`, `\label{TheoremB}`) — Moshchevitin's unconditional bound `C_1 ≤ C_{α,β}`
  for all irrational `α, β` with `α ± β ∉ ℤ`.

## Source correspondence

In `main.tex` (`arXiv:2305.10264`):
- Section 3 (`\label{fig1}`, Cases 1, 2.1, 2.2, 2.3.a, 2.3.b, 2.4, finiteness of `B`):
  `finite_isBoth_denomWord_of_eventually_diff_lt`.
- `\label{maintheorem}`: `forall_exists_irrationalityMeasureFun_diff_ge_silverConst`,
  `le_irrationalityDiffConst_silverConst`.
- `\label{TheoremBB}`, `\label{TheoremB}`:
  `forall_exists_irrationalityMeasureFun_diff_ge_goldenConst`,
  `le_irrationalityDiffConst_goldenConst`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2305_10264

open Real Dynamics PaperLib.Dynamics

/-! ### 1. Complete-quotient bounds from initial partial quotients -/

private lemma cfIter_eq_pq_add_inv {γ : ℝ} (hγ : Irrational γ) (m : ℕ) :
    cfIter γ m = (cfPartQuot γ m : ℝ) + 1 / cfIter γ (m + 1) := by
  have hfr : Int.fract (cfIter γ m) ≠ 0 := fun h0 ↦ by
    obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp h0
    exact irrational_cfIter hγ m ⟨z, by simpa using hz⟩
  rw [cfPartQuot_def, cfIter_succ, one_div, inv_inv, Int.floor_add_fract]

private lemma cfIter_lt_two_of_pq_one {γ : ℝ} (hγ : Irrational γ) {m : ℕ}
    (ha : cfPartQuot γ m = 1) : cfIter γ m < 2 := by
  have h1 : 1 < cfIter γ (m + 1) := one_lt_cfIter_succ hγ m
  rw [cfIter_eq_pq_add_inv hγ m, ha, Int.cast_one]
  linarith [one_div_lt_one_div_of_lt zero_lt_one h1]

private lemma cfIter_gt_three_halves_of_pq_one_one {γ : ℝ} (hγ : Irrational γ) {m : ℕ}
    (ha0 : cfPartQuot γ m = 1) (ha1 : cfPartQuot γ (m + 1) = 1) : 3 / 2 < cfIter γ m := by
  have hy_pos : 0 < cfIter γ (m + 1) := zero_lt_one.trans (one_lt_cfIter_succ hγ m)
  have hy_lt2 : cfIter γ (m + 1) < 2 := cfIter_lt_two_of_pq_one hγ ha1
  rw [cfIter_eq_pq_add_inv hγ m, ha0, Int.cast_one]
  linarith [one_div_lt_one_div_of_lt hy_pos hy_lt2]

private lemma cfIter_gt_three_halves_of_pq_ge_one_one {γ : ℝ} (hγ : Irrational γ) {m : ℕ}
    (ha0 : 1 ≤ cfPartQuot γ m) (ha1 : cfPartQuot γ (m + 1) = 1) : 3 / 2 < cfIter γ m := by
  have hy_pos : 0 < cfIter γ (m + 1) := zero_lt_one.trans (one_lt_cfIter_succ hγ m)
  have hy_lt2 : cfIter γ (m + 1) < 2 := cfIter_lt_two_of_pq_one hγ ha1
  have ha0' : (1 : ℝ) ≤ (cfPartQuot γ m : ℝ) := mod_cast ha0
  rw [cfIter_eq_pq_add_inv hγ m]
  linarith [one_div_lt_one_div_of_lt hy_pos hy_lt2]

private lemma cfIter_lt_five_thirds_of_pq_one_ge_one_one {γ : ℝ} (hγ : Irrational γ) {m : ℕ}
    (ha0 : cfPartQuot γ m = 1) (ha1 : 1 ≤ cfPartQuot γ (m + 1)) (ha2 : cfPartQuot γ (m + 2) = 1) :
    cfIter γ m < 5 / 3 := by
  have hy_gt : 3 / 2 < cfIter γ (m + 1) := cfIter_gt_three_halves_of_pq_ge_one_one hγ ha1 ha2
  rw [cfIter_eq_pq_add_inv hγ m, ha0, Int.cast_one]
  linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 3 / 2) hy_gt]

private lemma cfIter_gt_eight_fifths_of_pq_one_one_ge_one_one {γ : ℝ} (hγ : Irrational γ) {m : ℕ}
    (ha0 : cfPartQuot γ m = 1) (ha1 : cfPartQuot γ (m + 1) = 1)
    (ha2 : 1 ≤ cfPartQuot γ (m + 2)) (ha3 : cfPartQuot γ (m + 3) = 1) :
    8 / 5 < cfIter γ m := by
  have hy_pos : 0 < cfIter γ (m + 1) := zero_lt_one.trans (one_lt_cfIter_succ hγ m)
  have hy_lt : cfIter γ (m + 1) < 5 / 3 :=
    cfIter_lt_five_thirds_of_pq_one_ge_one_one hγ ha1 ha2 ha3
  rw [cfIter_eq_pq_add_inv hγ m, ha0, Int.cast_one]
  linarith [one_div_lt_one_div_of_lt hy_pos hy_lt]

private lemma cfIter_lt_seven_fourths_of_pq_one_one_le_two {γ : ℝ} (hγ : Irrational γ) {m : ℕ}
    (ha0 : cfPartQuot γ m = 1) (ha1 : cfPartQuot γ (m + 1) = 1)
    (ha2 : cfPartQuot γ (m + 2) ≤ 2) : cfIter γ m < 7 / 4 := by
  have h2_lt3 : cfIter γ (m + 2) < 3 := by
    have hfl := Int.lt_floor_add_one (cfIter γ (m + 2))
    rw [← cfPartQuot_def] at hfl
    have : (cfPartQuot γ (m + 2) : ℝ) ≤ 2 := mod_cast ha2
    linarith
  have h1_gt : 4 / 3 < cfIter γ (m + 1) := by
    rw [cfIter_eq_pq_add_inv hγ (m + 1), ha1, Int.cast_one]
    linarith [one_div_lt_one_div_of_lt (zero_lt_one.trans (one_lt_cfIter_succ hγ (m + 1))) h2_lt3]
  rw [cfIter_eq_pq_add_inv hγ m, ha0, Int.cast_one]
  linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 4 / 3) h1_gt]

private lemma cfIter_gt_eleven_sevenths_of_pq_one_one_one_le_two {γ : ℝ} (hγ : Irrational γ) {m : ℕ}
    (ha0 : cfPartQuot γ m = 1) (ha1 : cfPartQuot γ (m + 1) = 1)
    (ha2 : cfPartQuot γ (m + 2) = 1) (ha3 : cfPartQuot γ (m + 3) ≤ 2) :
    11 / 7 < cfIter γ m := by
  have hy_pos : 0 < cfIter γ (m + 1) := zero_lt_one.trans (one_lt_cfIter_succ hγ m)
  have hy_lt : cfIter γ (m + 1) < 7 / 4 :=
    cfIter_lt_seven_fourths_of_pq_one_one_le_two hγ ha1 ha2 ha3
  rw [cfIter_eq_pq_add_inv hγ m, ha0, Int.cast_one]
  linarith [one_div_lt_one_div_of_lt hy_pos hy_lt]

private lemma cfIter_gt_four_thirds_of_pq_one_le_two {γ : ℝ} (hγ : Irrational γ) {m : ℕ}
    (ha0 : cfPartQuot γ m = 1) (ha1 : cfPartQuot γ (m + 1) ≤ 2) : 4 / 3 < cfIter γ m := by
  have h1_lt3 : cfIter γ (m + 1) < 3 := by
    have hfl := Int.lt_floor_add_one (cfIter γ (m + 1))
    rw [← cfPartQuot_def] at hfl
    have : (cfPartQuot γ (m + 1) : ℝ) ≤ 2 := mod_cast ha1
    linarith
  rw [cfIter_eq_pq_add_inv hγ m, ha0, Int.cast_one]
  linarith [one_div_lt_one_div_of_lt (zero_lt_one.trans (one_lt_cfIter_succ hγ m)) h1_lt3]

private lemma cfIter_gt_two_of_pq_two {γ : ℝ} (hγ : Irrational γ) {m : ℕ}
    (ha0 : cfPartQuot γ m = 2) : 2 < cfIter γ m := by
  rw [cfIter_eq_pq_add_inv hγ m, ha0, Int.cast_ofNat]
  linarith [one_div_pos.mpr (zero_lt_one.trans (one_lt_cfIter_succ hγ m))]

/-! ### 2. Algebraic comparison bridges (`\eqref{eq5}` and `\eqref{eq16}`) -/

private lemma bridge_pred_eq {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
        irrationalitySilverConst *
          min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n s : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hT : T₀ ≤ (convDen α (n - 1) : ℝ))
    (hψ_lt : β.irrationalityMeasureFun (convDen β (s - 1)) <
      α.irrationalityMeasureFun (convDen α (n - 1))) :
    (convDen β s : ℝ) + (convDen α (n - 1) : ℝ) / cfIter β (s + 1) <
      irrationalitySilverRatio *
        ((convDen α n : ℝ) + (convDen α (n - 1) : ℝ) / cfIter α (n + 1)) := by
  have hqpred_ge1 : (1 : ℝ) ≤ (convDen α (n - 1) : ℝ) := mod_cast one_le_convDen hα (n - 1)
  have hqpred_ge1' : (1 : ℝ) ≤ (convDen β (s - 1) : ℝ) := mod_cast one_le_convDen hβ (s - 1)
  have h1 := heq1 (convDen α (n - 1) : ℝ) hT
  have hψβ_eq : β.irrationalityMeasureFun (convDen α (n - 1)) =
      β.irrationalityMeasureFun (convDen β (s - 1)) := by rw [hpred_eq]
  rw [hψβ_eq] at h1
  set ξ := α.irrationalityMeasureFun (convDen α (n - 1))
  set η := β.irrationalityMeasureFun (convDen β (s - 1))
  have hη_pos : 0 < η := hβ.irrationalityMeasureFun_pos hqpred_ge1'
  have hξ_pos : 0 < ξ := hα.irrationalityMeasureFun_pos hqpred_ge1
  rw [min_eq_right hψ_lt.le, abs_of_nonneg (sub_nonneg.mpr hψ_lt.le)] at h1
  have hK_eq : irrationalitySilverConst + 1 = irrationalitySilverRatio :=
    irrationalitySilverRatio_eq_add_one.symm
  have hξ_lt_Kη : ξ < irrationalitySilverRatio * η := by
    linear_combination h1 + η * hK_eq
  have hidxα : lastConvDenIdx α (convDen α (n - 1)) = n - 1 := by
    have hlt := convDen_lt_succ_of_one_le hα (by omega : 1 ≤ n - 1)
    exact lastConvDenIdx_eq_of_mem_Ico hα le_rfl (mod_cast hlt)
  have hidxβ : lastConvDenIdx β (convDen β (s - 1)) = s - 1 := by
    have hlt := convDen_lt_succ_of_one_le hβ (by omega : 1 ≤ s - 1)
    exact lastConvDenIdx_eq_of_mem_Ico hβ le_rfl (mod_cast hlt)
  have hξ_inv : ξ = 1 / ((convDen α n : ℝ) + (convDen α (n - 1) : ℝ) / cfIter α (n + 1)) := by
    have h := hα.irrationalityMeasureFun_eq_one_div_succ_lastConvDenIdx hqpred_ge1
    rw [hidxα, show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at h
    exact h
  have hη_inv : η = 1 / ((convDen β s : ℝ) + (convDen α (n - 1) : ℝ) / cfIter β (s + 1)) := by
    have h := hβ.irrationalityMeasureFun_eq_one_div_succ_lastConvDenIdx hqpred_ge1'
    rw [hidxβ, show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] at h
    exact h.trans (by rw [← hpred_eq])
  set A := (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) / cfIter α (n + 1)
  set B := (convDen β s : ℝ) + (convDen α (n - 1) : ℝ) / cfIter β (s + 1)
  have hA_pos : 0 < A := by
    have := one_le_convDen hα n; have := one_lt_cfIter_succ hα n; positivity
  have hB_pos : 0 < B := by
    have := one_le_convDen hβ s; have := one_lt_cfIter_succ hβ s; positivity
  rw [hξ_inv, hη_inv] at hξ_lt_Kη
  have hmul := (div_lt_iff₀ hA_pos).mp hξ_lt_Kη
  rw [show irrationalitySilverRatio * (1 / B) * A = (irrationalitySilverRatio * A) / B by ring]
    at hmul
  simpa only [one_mul] using (lt_div_iff₀ hB_pos).mp hmul

private lemma bridge_mid_sandwich {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
        irrationalitySilverConst *
          min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n s : ℕ} (_hn : 2 ≤ n) (hs : 2 ≤ s)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hsand_lo : convDen α (n + 1) < convDen β s)
    (hsand_hi : convDen β s < convDen α (n + 2))
    (hT : T₀ ≤ (convDen β s : ℝ) - 1 / 2)
    (hψ_lt : α.irrationalityMeasureFun (convDen α (n + 1)) <
      β.irrationalityMeasureFun (convDen β (s - 1))) :
    (convDen α (n + 1) : ℝ) * cfIter α (n + 2) + (convDen α n : ℝ) <
      irrationalitySilverRatio *
        ((convDen β s : ℝ) + (convDen α (n - 1) : ℝ) / cfIter β (s + 1)) := by
  have hts_ge2 : 2 ≤ convDen β s := by
    have := one_le_convDen hα (n + 1); omega
  have ht_ge1 : (1 : ℝ) ≤ (convDen β s : ℝ) - 1 / 2 := by
    have : (2 : ℝ) ≤ (convDen β s : ℝ) := mod_cast hts_ge2; linarith
  have hts_pred_lt : convDen β (s - 1) < convDen β s := by
    have h := convDen_lt_succ_of_one_le hβ (by omega : 1 ≤ s - 1)
    rwa [show s - 1 + 1 = s by omega] at h
  have hβ_val : β.irrationalityMeasureFun ((convDen β s : ℝ) - 1 / 2) =
      β.irrationalityMeasureFun (convDen β (s - 1)) := by
    have hlo : (convDen β (s - 1) : ℝ) ≤ (convDen β s : ℝ) - 1 / 2 := by
      have : (convDen β (s - 1) : ℝ) + 1 ≤ (convDen β s : ℝ) := mod_cast hts_pred_lt; linarith
    have hhi : (convDen β s : ℝ) - 1 / 2 < (convDen β (s - 1 + 1) : ℝ) := by
      rw [show s - 1 + 1 = s by omega]; linarith
    have hhi0 : (convDen β (s - 1) : ℝ) < (convDen β (s - 1 + 1) : ℝ) := by
      rw [show s - 1 + 1 = s by omega]; exact_mod_cast hts_pred_lt
    rw [hβ.irrationalityMeasureFun_eq_cfApproxDist hlo hhi,
      hβ.irrationalityMeasureFun_eq_cfApproxDist le_rfl hhi0]
  have hα_val : α.irrationalityMeasureFun ((convDen β s : ℝ) - 1 / 2) =
      α.irrationalityMeasureFun (convDen α (n + 1)) := by
    have hlo : (convDen α (n + 1) : ℝ) ≤ (convDen β s : ℝ) - 1 / 2 := by
      have : (convDen α (n + 1) : ℝ) + 1 ≤ (convDen β s : ℝ) := mod_cast hsand_lo; linarith
    have hhi : (convDen β s : ℝ) - 1 / 2 < (convDen α (n + 1 + 1) : ℝ) := by
      rw [show n + 1 + 1 = n + 2 by omega]
      have : (convDen β s : ℝ) < (convDen α (n + 2) : ℝ) := mod_cast hsand_hi; linarith
    have hhi0 : (convDen α (n + 1) : ℝ) < (convDen α (n + 1 + 1) : ℝ) := by
      rw [show n + 1 + 1 = n + 2 by omega]; exact_mod_cast (hsand_lo.trans hsand_hi)
    rw [hα.irrationalityMeasureFun_eq_cfApproxDist hlo hhi,
      hα.irrationalityMeasureFun_eq_cfApproxDist le_rfl hhi0]
  have h1 := heq1 ((convDen β s : ℝ) - 1 / 2) hT
  rw [hα_val, hβ_val] at h1
  set ξ := α.irrationalityMeasureFun (convDen α (n + 1))
  set η := β.irrationalityMeasureFun (convDen β (s - 1))
  rw [min_eq_left hψ_lt.le, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hψ_lt.le)] at h1
  have hK_eq : irrationalitySilverConst + 1 = irrationalitySilverRatio :=
    irrationalitySilverRatio_eq_add_one.symm
  have hη_lt_Kξ : η < irrationalitySilverRatio * ξ := by
    linear_combination h1 + ξ * hK_eq
  have hidxα : lastConvDenIdx α (convDen α (n + 1)) = n + 1 :=
    lastConvDenIdx_eq_of_mem_Ico hα le_rfl (mod_cast (hsand_lo.trans hsand_hi))
  have hidxβ : lastConvDenIdx β (convDen β (s - 1)) = s - 1 := by
    have hlt := convDen_lt_succ_of_one_le hβ (by omega : 1 ≤ s - 1)
    exact lastConvDenIdx_eq_of_mem_Ico hβ le_rfl (mod_cast hlt)
  have hqn1_ge1 : (1 : ℝ) ≤ (convDen α (n + 1) : ℝ) := mod_cast one_le_convDen hα (n + 1)
  have hts_pred_ge1 : (1 : ℝ) ≤ (convDen β (s - 1) : ℝ) := mod_cast one_le_convDen hβ (s - 1)
  have hξ_inv : ξ = 1 / ((convDen α (n + 1) : ℝ) * cfIter α (n + 2) + (convDen α n : ℝ)) := by
    have h := hα.irrationalityMeasureFun_eq_one_div_lastConvDenIdx hqn1_ge1
    rw [hidxα, show n + 1 + 1 = n + 2 by omega, convDenPred_succ] at h
    exact h
  have hη_inv : η = 1 / ((convDen β s : ℝ) + (convDen α (n - 1) : ℝ) / cfIter β (s + 1)) := by
    have h := hβ.irrationalityMeasureFun_eq_one_div_succ_lastConvDenIdx hts_pred_ge1
    rw [hidxβ, show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] at h
    exact h.trans (by rw [← hpred_eq])
  set A := (convDen α (n + 1) : ℝ) * cfIter α (n + 2) + (convDen α n : ℝ)
  set B := (convDen β s : ℝ) + (convDen α (n - 1) : ℝ) / cfIter β (s + 1)
  have hA_pos : 0 < A := by
    have := one_le_convDen hα (n + 1); have := one_lt_cfIter_succ hα (n + 1); positivity
  have hB_pos : 0 < B := by
    have := one_le_convDen hβ s; have := one_lt_cfIter_succ hβ s; positivity
  rw [hξ_inv, hη_inv] at hη_lt_Kξ
  have hmul := (div_lt_iff₀ hB_pos).mp hη_lt_Kξ
  rw [show irrationalitySilverRatio * (1 / A) * B = (irrationalitySilverRatio * B) / A by ring]
    at hmul
  simpa only [one_mul] using (lt_div_iff₀ hA_pos).mp hmul

/-! ### 3. Fibonacci ratio inequalities for Case 2.2 -/

private lemma fib_ratio_ge_eight_fifths : ∀ r : ℕ, 4 ≤ r → 8 * Nat.fib (r + 1) ≤ 5 * Nat.fib (r + 2)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | 5, _ => by decide
  | r + 6, _ => by
    have ih1 : 8 * Nat.fib (r + 6) ≤ 5 * Nat.fib (r + 7) :=
      fib_ratio_ge_eight_fifths (r + 5) (by omega)
    have ih0 : 8 * Nat.fib (r + 5) ≤ 5 * Nat.fib (r + 6) :=
      fib_ratio_ge_eight_fifths (r + 4) (by omega)
    have hf8 : Nat.fib (r + 8) = Nat.fib (r + 6) + Nat.fib (r + 7) := Nat.fib_add_two
    have hf7 : Nat.fib (r + 7) = Nat.fib (r + 5) + Nat.fib (r + 6) := Nat.fib_add_two
    have hgoal : 8 * Nat.fib (r + 7) ≤ 5 * Nat.fib (r + 8) := by
      rw [hf8, hf7]
      linarith
    exact hgoal

private lemma fib_diff_ge_three_eighths : ∀ r : ℕ, 4 ≤ r → 3 * Nat.fib (r + 1) ≤ 8 * Nat.fib (r - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | 5, _ => by decide
  | r + 6, _ => by
    have ih1 := fib_diff_ge_three_eighths (r + 5) (by omega)
    have ih0 := fib_diff_ge_three_eighths (r + 4) (by omega)
    simp only [show r + 5 - 1 = r + 4 by omega, show r + 4 - 1 = r + 3 by omega,
      show r + 6 - 1 = r + 5 by omega, Nat.add_assoc, Nat.reduceAdd] at ih1 ih0 ⊢
    have hf7 : Nat.fib (r + 7) = Nat.fib (r + 5) + Nat.fib (r + 6) := Nat.fib_add_two
    have hf5 : Nat.fib (r + 5) = Nat.fib (r + 3) + Nat.fib (r + 4) := Nat.fib_add_two
    omega

private lemma fib_ratio_ge_five_halves {m' k' : ℕ} (hm : 1 ≤ m') (hk : m' + 2 ≤ k') :
    5 * Nat.fib (m' + 1) ≤ 2 * Nat.fib (k' + 1) := by
  have hmono : Nat.fib (m' + 3) ≤ Nat.fib (k' + 1) := Nat.fib_mono (by omega)
  have hstep : 5 * Nat.fib (m' + 1) ≤ 2 * Nat.fib (m' + 3) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rcases r with _ | r
    · decide
    · have hf5 : Nat.fib (r + 5) = Nat.fib (r + 3) + Nat.fib (r + 4) := Nat.fib_add_two
      have hf4 : Nat.fib (r + 4) = Nat.fib (r + 2) + Nat.fib (r + 3) := Nat.fib_add_two
      have hf3 : Nat.fib (r + 3) = Nat.fib (r + 1) + Nat.fib (r + 2) := Nat.fib_add_two
      have hmono12 : Nat.fib (r + 1) ≤ Nat.fib (r + 2) := Nat.fib_mono (by omega)
      have h5 : 5 * Nat.fib (r + 3) ≤ 2 * Nat.fib (r + 5) := by
        rw [hf5, hf4, hf3]
        omega
      exact h5
  exact hstep.trans (Nat.mul_le_mul_left 2 hmono)

private lemma fib_diff_ge_one {m' k' : ℕ} (_hm : 1 ≤ m') (hk : m' + 2 ≤ k') :
    Nat.fib (m' + 1) + Nat.fib m' ≤ Nat.fib k' := by
  have hmono : Nat.fib (m' + 2) ≤ Nat.fib k' := Nat.fib_mono hk
  rw [Nat.fib_add_two, add_comm] at hmono
  exact hmono

/-! ### 4. Elimination of Cases 1, 2.1, 2.2, 2.3, and 2.4 under `\eqref{eq1}` -/

private lemma case1_contradiction {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
        irrationalitySilverConst *
          min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n s k : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) (hk : 1 ≤ k)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + k) = convDen β s)
    (hT : T₀ ≤ (convDen α (n - 1) : ℝ))
    (hk1_case : k = 1 → cfPartQuot α (n + 1) = 2)
    (hk2_case : 2 ≤ k →
      cfPartQuot α (n + 1) = 1 ∧ (cfPartQuot α (n + 2) = 1 ∨ cfPartQuot α (n + 2) = 2)) :
    False := by
  have hq_gt : (convDen α (n - 1) : ℝ) < (convDen α n : ℝ) := by
    have h := convDen_lt_succ_of_one_le hα (by omega : 1 ≤ n - 1)
    rw [show n - 1 + 1 = n by omega] at h
    exact_mod_cast h
  have hts_ge : 2 * convDen α n + convDen α (n - 1) ≤ convDen β s := by
    rw [← hend_eq]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have ha : cfPartQuotNat α (n + 1) = 2 := by rw [cfPartQuotNat_def, hk1_case rfl]; rfl
      have hpred : convDenPred α n = convDen α (n - 1) := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n); simp
      rw [convDen_succ_eq, ha, hpred]
    · obtain ⟨ha1, ha2⟩ := hk2_case hk2
      have ha1_n : cfPartQuotNat α (n + 1) = 1 := by rw [cfPartQuotNat_def, ha1]; rfl
      have ha2_n : 1 ≤ cfPartQuotNat α (n + 2) := by
        rw [cfPartQuotNat_def]; rcases ha2 with h | h <;> simp [h]
      have hpred : convDenPred α n = convDen α (n - 1) := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n); simp
      have hqn1 : convDen α (n + 1) = convDen α n + convDen α (n - 1) := by
        rw [convDen_succ_eq, ha1_n, one_mul, hpred]
      have hqn2 : 2 * convDen α n + convDen α (n - 1) ≤ convDen α (n + 2) := by
        rw [convDen_add_two, hqn1]; nlinarith [one_le_convDen hα (n + 1)]
      have hmon := monotone_nat_of_le_succ (convDen_le_succ hα)
      exact hqn2.trans (hmon (by omega : n + 2 ≤ n + k))
  have hα_gt : 4 / 3 < cfIter α (n + 1) := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · linarith [cfIter_gt_two_of_pq_two hα (hk1_case rfl)]
    · obtain ⟨ha1, ha2⟩ := hk2_case hk2
      have ha2_le : cfPartQuot α (n + 1 + 1) ≤ 2 := by
        rw [show n + 1 + 1 = n + 2 by omega]; rcases ha2 with h | h <;> omega
      exact cfIter_gt_four_thirds_of_pq_one_le_two hα ha1 ha2_le
  have hqn1_le_ts : convDen α (n + 1) ≤ convDen β s := by
    have hmon := monotone_nat_of_le_succ (convDen_le_succ hα)
    exact (hmon (by omega : n + 1 ≤ n + k)).trans hend_eq.le
  have hψ_lt := hα.irrationalityMeasureFun_convDen_lt_of_convDen_le hβ hn hs hqn1_le_ts
  have hbridge := bridge_pred_eq hα hβ heq1 hn hs hpred_eq hT hψ_lt
  have hα_pos : 0 < cfIter α (n + 1) := zero_lt_one.trans (one_lt_cfIter_succ hα n)
  have hβ_pos : 0 < cfIter β (s + 1) := zero_lt_one.trans (one_lt_cfIter_succ hβ s)
  have hqpred_pos : 0 < (convDen α (n - 1) : ℝ) := mod_cast one_le_convDen hα (n - 1)
  have hinv_α : (convDen α (n - 1) : ℝ) / cfIter α (n + 1) <
      (3 / 4) * (convDen α (n - 1) : ℝ) := by
    rw [div_lt_iff₀ hα_pos]; nlinarith
  have hts_R : 2 * (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) ≤ (convDen β s : ℝ) := by
    exact_mod_cast hts_ge
  have hK_lt : irrationalitySilverRatio < 777 / 500 := irrationalitySilverRatio_lt
  have hK_pos : 0 < irrationalitySilverRatio := irrationalitySilverRatio_pos
  have hterm_β : 0 < (convDen α (n - 1) : ℝ) / cfIter β (s + 1) := div_pos hqpred_pos hβ_pos
  nlinarith

private lemma case2_2_contradiction {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
        irrationalitySilverConst *
          min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n s k m : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hmidα : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → cfPartQuot α (n + i) = 1)
    (hlastα : cfPartQuot α (n + k) = 1 ∨ cfPartQuot α (n + k) = 2)
    (hmidβ : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → cfPartQuot β (s + j) = 1)
    (hlastβ : cfPartQuot β (s + m) = 1 ∨ cfPartQuot β (s + m) = 2)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + k) = convDen β (s + m))
    (hT : T₀ ≤ (convDen α (n - 1) : ℝ))
    (hcase : (if cfPartQuot β (s + m) = 1 then m else m + 1) + 2 ≤
        (if cfPartQuot α (n + k) = 1 then k else k + 1) ∨
      ((if cfPartQuot α (n + k) = 1 then k else k + 1) =
          (if cfPartQuot β (s + m) = 1 then m else m + 1) + 1 ∧
        4 ≤ (if cfPartQuot α (n + k) = 1 then k else k + 1))) :
    False := by
  set k' := if cfPartQuot α (n + k) = 1 then k else k + 1
  set m' := if cfPartQuot β (s + m) = 1 then m else m + 1
  have hk'_ge_m'1 : m' + 1 ≤ k' := by rcases hcase with h | ⟨h, _⟩ <;> omega
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    have hk1 : k = 1 := by omega
    have hm'1 : 1 ≤ m' := by dsimp only [m']; split_ifs <;> omega
    have hk'2 : k' ≤ 2 := by dsimp only [k']; split_ifs <;> omega
    omega
  have hsand := convDen_succ_lt_of_block_gt hα hβ hn (by omega : 1 ≤ s) hk2 hm
    hmidα hlastα hmidβ hlastβ hpred_eq hend_eq hk'_ge_m'1
  have hψ_lt := hα.irrationalityMeasureFun_convDen_lt_of_convDen_le hβ hn hs hsand.le
  have hbridge := bridge_pred_eq hα hβ heq1 hn hs hpred_eq hT hψ_lt
  have heq3 := convDen_eq_fib_ratio_of_block_eq hα hβ (by omega) (by omega) hk hm
    hmidα hlastα hmidβ hlastβ hpred_eq hend_eq
  dsimp only at heq3
  have hq_gt : (convDen α (n - 1) : ℝ) < (convDen α n : ℝ) := by
    have h := convDen_lt_succ_of_one_le hα (by omega : 1 ≤ n - 1)
    rw [show n - 1 + 1 = n by omega] at h
    exact_mod_cast h
  have hqpred_pos : 0 < (convDen α (n - 1) : ℝ) := mod_cast one_le_convDen hα (n - 1)
  have hα_pos : 0 < cfIter α (n + 1) := zero_lt_one.trans (one_lt_cfIter_succ hα n)
  have hβ_pos : 0 < cfIter β (s + 1) := zero_lt_one.trans (one_lt_cfIter_succ hβ s)
  have hFm'1_pos : 0 < (Nat.fib (m' + 1) : ℝ) := by
    have : 0 < Nat.fib (m' + 1) := Nat.fib_pos.mpr (by omega); exact_mod_cast this
  have hK_lt : irrationalitySilverRatio < 777 / 500 := irrationalitySilverRatio_lt
  have hK_pos : 0 < irrationalitySilverRatio := irrationalitySilverRatio_pos
  rcases hcase with hge2 | ⟨heq_succ, hk'4⟩
  · have hm'1 : 1 ≤ m' := by dsimp only [m']; split_ifs <;> omega
    have hfib1 : 5 / 2 ≤ (Nat.fib (k' + 1) : ℝ) / (Nat.fib (m' + 1) : ℝ) := by
      rw [le_div_iff₀ hFm'1_pos]
      have h : (5 : ℝ) * (Nat.fib (m' + 1) : ℝ) ≤ 2 * (Nat.fib (k' + 1) : ℝ) :=
        mod_cast fib_ratio_ge_five_halves hm'1 hge2
      linarith
    have hfib2 : 1 ≤ ((Nat.fib k' : ℝ) - (Nat.fib m' : ℝ)) / (Nat.fib (m' + 1) : ℝ) := by
      rw [le_div_iff₀ hFm'1_pos]
      have h : (Nat.fib (m' + 1) : ℝ) + (Nat.fib m' : ℝ) ≤ (Nat.fib k' : ℝ) :=
        mod_cast fib_diff_ge_one hm'1 hge2
      linarith
    have hinv_α : (convDen α (n - 1) : ℝ) / cfIter α (n + 1) < (convDen α (n - 1) : ℝ) := by
      rw [div_lt_iff₀ hα_pos]; nlinarith [one_lt_cfIter_succ hα n]
    have hterm_β : 0 < (convDen α (n - 1) : ℝ) / cfIter β (s + 1) := div_pos hqpred_pos hβ_pos
    have hts_lb : (5 / 2) * (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) ≤ (convDen β s : ℝ) := by
      rw [heq3]
      nlinarith [one_le_convDen hα n]
    nlinarith
  · have hm'3 : 3 ≤ m' := by omega
    have hα_gt : 11 / 7 < cfIter α (n + 1) := by
      by_cases hk3 : k = 3
      · subst hk3
        have ha1 : cfPartQuot α (n + 1) = 1 := hmidα 1 le_rfl (by omega)
        have ha2 : cfPartQuot α (n + 2) = 1 := hmidα 2 (by omega) (by omega)
        have ha3 : cfPartQuot α (n + 3) = 2 := by
          rcases hlastα with h1 | h2
          · dsimp only [k'] at hk'4; simp [h1] at hk'4
          · exact h2
        have h3_gt2 : 2 < cfIter α (n + 3) := cfIter_gt_two_of_pq_two hα ha3
        have h2_lt : cfIter α (n + 2) < 3 / 2 := by
          rw [cfIter_eq_pq_add_inv hα (n + 2), ha2, Int.cast_one]
          linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 2) h3_gt2]
        have h1_gt : 5 / 3 < cfIter α (n + 1) := by
          rw [cfIter_eq_pq_add_inv hα (n + 1), ha1, Int.cast_one]
          have hpos1 := zero_lt_one.trans (one_lt_cfIter_succ hα (n + 1))
          linarith [one_div_lt_one_div_of_lt hpos1 h2_lt]
        linarith
      · have hk4 : 4 ≤ k := by dsimp only [k'] at hk'4; split_ifs at hk'4 <;> omega
        have ha4 : cfPartQuot α (n + 4) ≤ 2 := by
          rcases eq_or_lt_of_le hk4 with rfl | hk5
          · rcases hlastα with h1 | h2 <;> omega
          · rw [hmidα 4 (by omega) (by omega)]; norm_num
        exact cfIter_gt_eleven_sevenths_of_pq_one_one_one_le_two hα
          (hmidα 1 le_rfl (by omega)) (hmidα 2 (by omega) (by omega))
          (hmidα 3 (by omega) (by omega)) ha4
    have hβ_lt : cfIter β (s + 1) < 7 / 4 := by
      have hm2 : 2 ≤ m := by dsimp only [m'] at hm'3; split_ifs at hm'3 <;> omega
      by_cases hm2_eq : m = 2
      · subst hm2_eq
        have hb1 : cfPartQuot β (s + 1) = 1 := hmidβ 1 le_rfl (by omega)
        have hb2 : cfPartQuot β (s + 2) = 2 := by
          rcases hlastβ with h1 | h2
          · dsimp only [m'] at hm'3; simp [h1] at hm'3
          · exact h2
        have h2_gt2 : 2 < cfIter β (s + 2) := cfIter_gt_two_of_pq_two hβ hb2
        have h1_lt : cfIter β (s + 1) < 3 / 2 := by
          rw [cfIter_eq_pq_add_inv hβ (s + 1), hb1, Int.cast_one]
          linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 2) h2_gt2]
        linarith
      · have hm3 : 3 ≤ m := by omega
        have hb3 : cfPartQuot β (s + 3) ≤ 2 := by
          rcases eq_or_lt_of_le hm3 with rfl | hm4
          · rcases hlastβ with h1 | h2 <;> omega
          · rw [hmidβ 3 (by omega) (by omega)]; norm_num
        exact cfIter_lt_seven_fourths_of_pq_one_one_le_two hβ
          (hmidβ 1 le_rfl (by omega)) (hmidβ 2 (by omega) (by omega)) hb3
    have hinv_α : (convDen α (n - 1) : ℝ) / cfIter α (n + 1) <
        (7 / 11) * (convDen α (n - 1) : ℝ) := by
      rw [div_lt_iff₀ hα_pos]; nlinarith
    have hinv_β : (4 / 7) * (convDen α (n - 1) : ℝ) <
        (convDen α (n - 1) : ℝ) / cfIter β (s + 1) := by
      rw [lt_div_iff₀ hβ_pos]; nlinarith
    have hts_lb : (8 / 5) * (convDen α n : ℝ) + (3 / 8) * (convDen α (n - 1) : ℝ) ≤
        (convDen β s : ℝ) := by
      rcases eq_or_lt_of_le hk'4 with hk'eq | hk'5
      · have hm'eq : m' = 3 := by
          have h4 : 4 = m' + 1 := hk'eq.trans heq_succ
          omega
        have hf5 : (Nat.fib (k' + 1) : ℝ) = 5 := by
          rw [← hk'eq]; exact_mod_cast (by decide : Nat.fib 5 = 5)
        have hf4 : (Nat.fib k' : ℝ) = 3 := by
          rw [← hk'eq]; exact_mod_cast (by decide : Nat.fib 4 = 3)
        have hf4' : (Nat.fib (m' + 1) : ℝ) = 3 := by
          rw [hm'eq]; exact_mod_cast (by decide : Nat.fib 4 = 3)
        have hf3 : (Nat.fib m' : ℝ) = 2 := by
          rw [hm'eq]; exact_mod_cast (by decide : Nat.fib 3 = 2)
        rw [heq3]
        change (8 / 5) * (convDen α n : ℝ) + (3 / 8) * (convDen α (n - 1) : ℝ) ≤
          (Nat.fib (k' + 1) : ℝ) / (Nat.fib (m' + 1) : ℝ) * (convDen α n : ℝ) +
            ((Nat.fib k' : ℝ) - (Nat.fib m' : ℝ)) / (Nat.fib (m' + 1) : ℝ) *
              (convDen α (n - 1) : ℝ)
        rw [hf5, hf4, hf4', hf3]
        linarith
      · have hm'4 : 4 ≤ m' := by omega
        have hfib1 : 8 / 5 ≤ (Nat.fib (k' + 1) : ℝ) / (Nat.fib (m' + 1) : ℝ) := by
          rw [heq_succ, le_div_iff₀ hFm'1_pos]
          have h1 : (8 : ℝ) * (Nat.fib (m' + 1) : ℝ) ≤ 5 * (Nat.fib (m' + 2) : ℝ) :=
            mod_cast fib_ratio_ge_eight_fifths m' hm'4
          linarith
        have hfib2 : 3 / 8 ≤ ((Nat.fib k' : ℝ) - (Nat.fib m' : ℝ)) / (Nat.fib (m' + 1) : ℝ) := by
          rw [heq_succ, le_div_iff₀ hFm'1_pos]
          have h2 : (3 : ℝ) * (Nat.fib (m' + 1) : ℝ) ≤ 8 * (Nat.fib (m' - 1) : ℝ) :=
            mod_cast fib_diff_ge_three_eighths m' hm'4
          have hfib_sub : (Nat.fib (m' + 1) : ℝ) - (Nat.fib m' : ℝ) = (Nat.fib (m' - 1) : ℝ) := by
            have : Nat.fib ((m' - 1) + 2) = Nat.fib (m' - 1) + Nat.fib (m' - 1 + 1) :=
              Nat.fib_add_two
            rw [show m' - 1 + 2 = m' + 1 by omega, show m' - 1 + 1 = m' by omega] at this
            have : (Nat.fib (m' + 1) : ℝ) = (Nat.fib (m' - 1) : ℝ) + (Nat.fib m' : ℝ) :=
              mod_cast this
            linarith
          linarith
        rw [heq3]
        nlinarith [one_le_convDen hα n]
    nlinarith

private lemma case2_1_eq {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {n s k m : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hmidα : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → cfPartQuot α (n + i) = 1)
    (hlastα : cfPartQuot α (n + k) = 1 ∨ cfPartQuot α (n + k) = 2)
    (hmidβ : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → cfPartQuot β (s + j) = 1)
    (hlastβ : cfPartQuot β (s + m) = 1 ∨ cfPartQuot β (s + m) = 2)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + k) = convDen β (s + m))
    (heq_km : (if cfPartQuot α (n + k) = 1 then k else k + 1) =
      if cfPartQuot β (s + m) = 1 then m else m + 1) :
    convDen α (n - 1) = convDen β (s - 1) ∧
      convDen α ((n - 1) + 1) = convDen β ((s - 1) + 1) := by
  have heq3 := convDen_eq_fib_ratio_of_block_eq hα hβ hn hs hk hm
    hmidα hlastα hmidβ hlastβ hpred_eq hend_eq
  dsimp only at heq3
  rw [heq_km] at heq3
  set m' := if cfPartQuot β (s + m) = 1 then m else m + 1
  have hFm'1_ne : (Nat.fib (m' + 1) : ℝ) ≠ 0 := by
    have : 0 < Nat.fib (m' + 1) := Nat.fib_pos.mpr (by omega)
    exact_mod_cast this.ne'
  rw [div_self hFm'1_ne, sub_self, zero_div, one_mul, zero_mul, add_zero] at heq3
  have hns : convDen α n = convDen β s := by exact_mod_cast heq3.symm
  refine ⟨hpred_eq, ?_⟩
  rw [show n - 1 + 1 = n by omega, show s - 1 + 1 = s by omega]
  exact hns

private lemma case2_3_a_contradiction {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
        irrationalitySilverConst *
          min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n s k m : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hmidα : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → cfPartQuot α (n + i) = 1)
    (hlastα : cfPartQuot α (n + k) = 1 ∨ cfPartQuot α (n + k) = 2)
    (hmidβ : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → cfPartQuot β (s + j) = 1)
    (hlastβ : cfPartQuot β (s + m) = 1 ∨ cfPartQuot β (s + m) = 2)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + k) = convDen β (s + m))
    (hT : T₀ ≤ (convDen α (n - 1) : ℝ))
    (hk'3 : (if cfPartQuot α (n + k) = 1 then k else k + 1) = 3)
    (hm'2 : (if cfPartQuot β (s + m) = 1 then m else m + 1) = 2)
    (hor2 : cfPartQuot α (n + k) = 2 ∨ cfPartQuot β (s + m) = 2) :
    False := by
  have heq3 := convDen_eq_fib_ratio_of_block_eq hα hβ (by omega) (by omega) hk hm
    hmidα hlastα hmidβ hlastβ hpred_eq hend_eq
  dsimp only at heq3
  rw [hk'3, hm'2, show Nat.fib 4 = 3 by decide, show Nat.fib 3 = 2 by decide,
    show Nat.fib 2 = 1 by decide] at heq3
  push_cast at heq3
  have hts_eq : (convDen β s : ℝ) =
      (3 / 2) * (convDen α n : ℝ) + (1 / 2) * (convDen α (n - 1) : ℝ) := by linarith
  have hk2 : 2 ≤ k := by split_ifs at hk'3 <;> omega
  have ha1 : cfPartQuot α (n + 1) = 1 := hmidα 1 le_rfl (by omega)
  have ha1_n : cfPartQuotNat α (n + 1) = 1 := by rw [cfPartQuotNat_def, ha1]; rfl
  have hpred_n : convDenPred α n = convDen α (n - 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n); simp
  have hqn1 : convDen α (n + 1) = convDen α n + convDen α (n - 1) := by
    rw [convDen_succ_eq, ha1_n, one_mul, hpred_n]
  have hqn_gt : convDen α (n - 1) < convDen α n := by
    have h := convDen_lt_succ_of_one_le hα (by omega : 1 ≤ n - 1)
    rwa [show n - 1 + 1 = n by omega] at h
  have hqn_gtR : (convDen α (n - 1) : ℝ) < (convDen α n : ℝ) := mod_cast hqn_gt
  have hsand_lo : convDen α (n + 1) < convDen β s := by
    exact_mod_cast (show (convDen α (n + 1) : ℝ) < (convDen β s : ℝ) by
      rw [hqn1, hts_eq]; push_cast; linarith)
  have ha2_ge1 : 1 ≤ cfPartQuotNat α (n + 2) := one_le_cfPartQuotNat_succ hα (n + 1)
  have hqn2_ge : 2 * convDen α n + convDen α (n - 1) ≤ convDen α (n + 2) := by
    rw [convDen_add_two, hqn1]; nlinarith [one_le_convDen hα (n + 1)]
  have hsand_hi : convDen β s < convDen α (n + 2) := by
    have hgeR : 2 * (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) ≤ (convDen β s : ℝ) → False := by
      intro h; linarith
    have h2R : 2 * (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) ≤ (convDen α (n + 2) : ℝ) := by
      exact_mod_cast hqn2_ge
    exact_mod_cast (show (convDen β s : ℝ) < (convDen α (n + 2) : ℝ) by linarith)
  have hT_mid : T₀ ≤ (convDen β s : ℝ) - 1 / 2 := by
    have : (convDen α (n - 1) : ℝ) + 1 ≤ (convDen β s : ℝ) :=
      mod_cast ((show convDen α (n - 1) < convDen α (n + 1) by omega).trans hsand_lo)
    linarith
  have hψ_lt : α.irrationalityMeasureFun (convDen α (n + 1)) <
      β.irrationalityMeasureFun (convDen β (s - 1)) := by
    have hidxα : lastConvDenIdx α (convDen α (n + 1)) = n + 1 :=
      lastConvDenIdx_eq_of_mem_Ico hα le_rfl (mod_cast (hsand_lo.trans hsand_hi))
    have hidxβ : lastConvDenIdx β (convDen β (s - 1)) = s - 1 := by
      have hlt := convDen_lt_succ_of_one_le hβ (by omega : 1 ≤ s - 1)
      exact lastConvDenIdx_eq_of_mem_Ico hβ le_rfl (mod_cast hlt)
    have hqn1_ge1 : (1 : ℝ) ≤ (convDen α (n + 1) : ℝ) := mod_cast one_le_convDen hα (n + 1)
    have hts_pred_ge1 : (1 : ℝ) ≤ (convDen β (s - 1) : ℝ) := mod_cast one_le_convDen hβ (s - 1)
    have hξ : α.irrationalityMeasureFun (convDen α (n + 1)) =
        1 / ((convDen α (n + 1) : ℝ) * cfIter α (n + 2) + (convDen α n : ℝ)) := by
      have h := hα.irrationalityMeasureFun_eq_one_div_lastConvDenIdx hqn1_ge1
      rw [hidxα, show n + 1 + 1 = n + 2 by omega, convDenPred_succ] at h
      exact h
    have hη : β.irrationalityMeasureFun (convDen β (s - 1)) =
        1 / ((convDen β s : ℝ) + (convDen α (n - 1) : ℝ) / cfIter β (s + 1)) := by
      have h := hβ.irrationalityMeasureFun_eq_one_div_succ_lastConvDenIdx hts_pred_ge1
      rw [hidxβ, show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] at h
      exact h.trans (by rw [← hpred_eq])
    have hβ_pos0 : 0 < cfIter β (s + 1) := zero_lt_one.trans (one_lt_cfIter_succ hβ s)
    have hqpred_pos0 : 0 < (convDen α (n - 1) : ℝ) := mod_cast one_le_convDen hα (n - 1)
    have hB_pos : 0 < (convDen β s : ℝ) + (convDen α (n - 1) : ℝ) / cfIter β (s + 1) := by
      have := one_le_convDen hβ s; positivity
    have hinv_β0 : (convDen α (n - 1) : ℝ) / cfIter β (s + 1) < (convDen α (n - 1) : ℝ) := by
      rw [div_lt_iff₀ hβ_pos0]; nlinarith [one_lt_cfIter_succ hβ s]
    have hqn1R0 : (convDen α (n + 1) : ℝ) = (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) := by
      exact_mod_cast hqn1
    have hA_gt : 2 * (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) <
        (convDen α (n + 1) : ℝ) * cfIter α (n + 2) + (convDen α n : ℝ) := by
      rw [hqn1R0]
      nlinarith [one_lt_cfIter_succ hα (n + 1), one_le_convDen hα n]
    rw [hξ, hη]
    exact one_div_lt_one_div_of_lt hB_pos (by linarith)
  have hbridge := bridge_mid_sandwich hα hβ heq1 hn hs hpred_eq hsand_lo hsand_hi hT_mid hψ_lt
  have hβ_pos : 0 < cfIter β (s + 1) := zero_lt_one.trans (one_lt_cfIter_succ hβ s)
  have hK_lt : irrationalitySilverRatio < 777 / 500 := irrationalitySilverRatio_lt
  have hK_pos : 0 < irrationalitySilverRatio := irrationalitySilverRatio_pos
  have hqn1R : (convDen α (n + 1) : ℝ) = (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) := by
    exact_mod_cast hqn1
  have hq_pos : 0 < (convDen α n : ℝ) := mod_cast one_le_convDen hα n
  have hqpred_pos : 0 < (convDen α (n - 1) : ℝ) := mod_cast one_le_convDen hα (n - 1)
  by_cases hb1 : cfPartQuot β (s + 1) = 2
  · have hβ_gt2 : 2 < cfIter β (s + 1) := cfIter_gt_two_of_pq_two hβ hb1
    have hα_gt : 3 / 2 < cfIter α (n + 2) := by
      rcases eq_or_lt_of_le hk2 with rfl | hk3
      · have ha2 : cfPartQuot α (n + 2) = 2 := by
          rcases hlastα with h1 | h2
          · simp [h1] at hk'3
          · exact h2
        linarith [cfIter_gt_two_of_pq_two hα ha2]
      · have hk_eq3 : k = 3 := by split_ifs at hk'3 <;> omega
        subst hk_eq3
        have ha3 : cfPartQuot α (n + 3) = 1 := by
          rcases hlastα with h1 | h2
          · exact h1
          · simp [h2] at hk'3
        exact cfIter_gt_three_halves_of_pq_one_one hα (hmidα 2 (by omega) (by omega)) ha3
    have hinv_β : (convDen α (n - 1) : ℝ) / cfIter β (s + 1) <
        (1 / 2) * (convDen α (n - 1) : ℝ) := by
      rw [div_lt_iff₀ hβ_pos]; nlinarith
    rw [hqn1R, hts_eq] at hbridge
    nlinarith
  · have hm_eq2 : m = 2 := by
      by_cases h1 : cfPartQuot β (s + m) = 1
      · simp only [h1, ↓reduceIte] at hm'2; exact hm'2
      · simp only [h1, ↓reduceIte] at hm'2
        have hm1 : m = 1 := by omega
        subst hm1
        rcases hlastβ with h | h <;> contradiction
    subst hm_eq2
    have hb2 : cfPartQuot β (s + 2) = 1 := by
      rcases hlastβ with h1 | h2
      · exact h1
      · simp [h2] at hm'2
    have hβ_gt : 3 / 2 < cfIter β (s + 1) :=
      cfIter_gt_three_halves_of_pq_one_one hβ (hmidβ 1 le_rfl (by omega)) hb2
    have hk_eq2 : k = 2 := by
      rcases hor2 with ha2 | hb2'
      · split_ifs at hk'3 with h1 <;> omega
      · omega
    subst hk_eq2
    have ha2 : cfPartQuot α (n + 2) = 2 := by
      rcases hlastα with h1 | h2
      · simp [h1] at hk'3
      · exact h2
    have hα_gt2 : 2 < cfIter α (n + 2) := cfIter_gt_two_of_pq_two hα ha2
    have hinv_β : (convDen α (n - 1) : ℝ) / cfIter β (s + 1) <
        (2 / 3) * (convDen α (n - 1) : ℝ) := by
      rw [div_lt_iff₀ hβ_pos]; nlinarith
    rw [hqn1R, hts_eq] at hbridge
    nlinarith

private lemma case2_3_b_contradiction {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
        irrationalitySilverConst *
          min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n s k m : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + k) = convDen β (s + m))
    (hT : T₀ ≤ (convDen α (n - 1) : ℝ))
    (hk'2 : (if cfPartQuot α (n + k) = 1 then k else k + 1) = 2)
    (hm'1 : (if cfPartQuot β (s + m) = 1 then m else m + 1) = 1)
    (hor2 : cfPartQuot α (n + k) = 2 ∨ cfPartQuot β (s + m) = 2) :
    False := by
  have hm_eq1 : m = 1 := by split_ifs at hm'1 <;> omega
  subst hm_eq1
  have hb1 : cfPartQuot β (s + 1) = 1 := by
    by_cases h1 : cfPartQuot β (s + 1) = 1
    · exact h1
    · simp [h1] at hm'1
  have hk_eq1 : k = 1 := by
    rcases hor2 with ha | hb
    · simp [ha] at hk'2; omega
    · omega
  subst hk_eq1
  have ha1 : cfPartQuot α (n + 1) = 2 := by
    rcases hor2 with ha | hb
    · exact ha
    · omega
  have ha1_n : cfPartQuotNat α (n + 1) = 2 := by rw [cfPartQuotNat_def, ha1]; rfl
  have hb1_n : cfPartQuotNat β (s + 1) = 1 := by rw [cfPartQuotNat_def, hb1]; rfl
  have hpred_n : convDenPred α n = convDen α (n - 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n); simp
  have hpred_s : convDenPred β s = convDen β (s - 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s); simp
  have hts1_eq : convDen β (s + 1) = convDen β s + convDen α (n - 1) := by
    rw [convDen_succ_eq, hb1_n, one_mul, hpred_s, hpred_eq]
  have hqn1 : convDen α (n + 1) = 2 * convDen α n + convDen α (n - 1) := by
    rw [convDen_succ_eq, ha1_n, hpred_n]
  have hts_eq : convDen β s = 2 * convDen α n := by omega
  have hα_pos : 0 < cfIter α (n + 1) := zero_lt_one.trans (one_lt_cfIter_succ hα n)
  have hβ_pos : 0 < cfIter β (s + 1) := zero_lt_one.trans (one_lt_cfIter_succ hβ s)
  have hqn_gt : (convDen α (n - 1) : ℝ) < (convDen α n : ℝ) := by
    have h := convDen_lt_succ_of_one_le hα (by omega : 1 ≤ n - 1)
    rw [show n - 1 + 1 = n by omega] at h
    exact_mod_cast h
  have hq_pos : 0 < (convDen α n : ℝ) := mod_cast one_le_convDen hα n
  have hqpred_pos : 0 < (convDen α (n - 1) : ℝ) := mod_cast one_le_convDen hα (n - 1)
  have htsR : (convDen β s : ℝ) = 2 * (convDen α n : ℝ) := by exact_mod_cast hts_eq
  have hψ_lt : β.irrationalityMeasureFun (convDen β (s - 1)) <
      α.irrationalityMeasureFun (convDen α (n - 1)) := by
    have hidxα : lastConvDenIdx α (convDen α (n - 1)) = n - 1 := by
      have hlt := convDen_lt_succ_of_one_le hα (by omega : 1 ≤ n - 1)
      exact lastConvDenIdx_eq_of_mem_Ico hα le_rfl (mod_cast hlt)
    have hidxβ : lastConvDenIdx β (convDen β (s - 1)) = s - 1 := by
      have hlt := convDen_lt_succ_of_one_le hβ (by omega : 1 ≤ s - 1)
      exact lastConvDenIdx_eq_of_mem_Ico hβ le_rfl (mod_cast hlt)
    have hq1 : (1 : ℝ) ≤ (convDen α (n - 1) : ℝ) := mod_cast one_le_convDen hα (n - 1)
    have ht1 : (1 : ℝ) ≤ (convDen β (s - 1) : ℝ) := mod_cast one_le_convDen hβ (s - 1)
    have hξ_inv : α.irrationalityMeasureFun (convDen α (n - 1)) =
        1 / ((convDen α n : ℝ) + (convDen α (n - 1) : ℝ) / cfIter α (n + 1)) := by
      have h := hα.irrationalityMeasureFun_eq_one_div_succ_lastConvDenIdx hq1
      rw [hidxα, show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at h
      exact h
    have hη_inv : β.irrationalityMeasureFun (convDen β (s - 1)) =
        1 / ((convDen β s : ℝ) + (convDen α (n - 1) : ℝ) / cfIter β (s + 1)) := by
      have h := hβ.irrationalityMeasureFun_eq_one_div_succ_lastConvDenIdx ht1
      rw [hidxβ, show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] at h
      exact h.trans (by rw [← hpred_eq])
    rw [hξ_inv, hη_inv]
    apply one_div_lt_one_div_of_lt
    · positivity
    · have : (convDen α (n - 1) : ℝ) / cfIter α (n + 1) < (convDen α (n - 1) : ℝ) := by
        rw [div_lt_iff₀ hα_pos]; nlinarith [one_lt_cfIter_succ hα n]
      have : 0 < (convDen α (n - 1) : ℝ) / cfIter β (s + 1) := div_pos hqpred_pos hβ_pos
      linarith
  have hbridge := bridge_pred_eq hα hβ heq1 hn hs hpred_eq hT hψ_lt
  have hα_gt2 : 2 < cfIter α (n + 1) := cfIter_gt_two_of_pq_two hα ha1
  have hβ_lt2 : cfIter β (s + 1) < 2 := cfIter_lt_two_of_pq_one hβ hb1
  have hinv_α : (convDen α (n - 1) : ℝ) / cfIter α (n + 1) <
      (1 / 2) * (convDen α (n - 1) : ℝ) := by
    rw [div_lt_iff₀ hα_pos]; nlinarith
  have hinv_β : (1 / 2) * (convDen α (n - 1) : ℝ) <
      (convDen α (n - 1) : ℝ) / cfIter β (s + 1) := by
    rw [lt_div_iff₀ hβ_pos]; nlinarith
  have hK_lt : irrationalitySilverRatio < 777 / 500 := irrationalitySilverRatio_lt
  have hK_pos : 0 < irrationalitySilverRatio := irrationalitySilverRatio_pos
  rw [htsR] at hbridge
  nlinarith

private lemma case2_4_first_contradiction {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
        irrationalitySilverConst *
          min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n s : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + 2) = convDen β (s + 1))
    (hT : T₀ ≤ (convDen α (n - 1) : ℝ))
    (ha1 : cfPartQuot α (n + 1) = 1) (ha2 : cfPartQuot α (n + 2) = 1)
    (hb1 : cfPartQuot β (s + 1) = 1) (hb3 : cfPartQuot β (s + 3) = 1) :
    False := by
  have heq3 := convDen_eq_fib_ratio_of_block_eq hα hβ (by omega) (by omega)
    (k := 2) (m := 1) (by omega) (by omega)
    (fun i hi1 hi2 ↦ by interval_cases i; exact ha1) (Or.inl ha2)
    (fun j hj1 hj2 ↦ by omega) (Or.inl hb1) hpred_eq hend_eq
  dsimp only at heq3
  simp only [ha2, hb1, ↓reduceIte, show Nat.fib 3 = 2 by decide,
    show Nat.fib 2 = 1 by decide, show Nat.fib 1 = 1 by decide] at heq3
  push_cast at heq3
  have hts_eq : (convDen β s : ℝ) = 2 * (convDen α n : ℝ) := by linarith
  have ha1_n : cfPartQuotNat α (n + 1) = 1 := by rw [cfPartQuotNat_def, ha1]; rfl
  have hpred_n : convDenPred α n = convDen α (n - 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n); simp
  have hqn1 : convDen α (n + 1) = convDen α n + convDen α (n - 1) := by
    rw [convDen_succ_eq, ha1_n, one_mul, hpred_n]
  have hqn_gt : (convDen α (n - 1) : ℝ) < (convDen α n : ℝ) := by
    have h := convDen_lt_succ_of_one_le hα (by omega : 1 ≤ n - 1)
    rw [show n - 1 + 1 = n by omega] at h
    exact_mod_cast h
  have hqn1_le : convDen α (n + 1) ≤ convDen β s := by
    exact_mod_cast (show (convDen α (n + 1) : ℝ) ≤ (convDen β s : ℝ) by
      rw [hqn1, hts_eq]; push_cast; linarith)
  have hψ_lt := hα.irrationalityMeasureFun_convDen_lt_of_convDen_le hβ hn hs hqn1_le
  have hbridge := bridge_pred_eq hα hβ heq1 hn hs hpred_eq hT hψ_lt
  have hb2_ge1 : 1 ≤ cfPartQuot β (s + 2) :=
    Int.le_floor.mpr (by exact_mod_cast (one_lt_cfIter_succ hβ (s + 1)).le)
  have hα_gt : 3 / 2 < cfIter α (n + 1) :=
    cfIter_gt_three_halves_of_pq_one_one hα ha1 ha2
  have hβ_lt : cfIter β (s + 1) < 5 / 3 :=
    cfIter_lt_five_thirds_of_pq_one_ge_one_one hβ hb1 hb2_ge1 hb3
  have hα_pos : 0 < cfIter α (n + 1) := zero_lt_one.trans (one_lt_cfIter_succ hα n)
  have hβ_pos : 0 < cfIter β (s + 1) := zero_lt_one.trans (one_lt_cfIter_succ hβ s)
  have hq_pos : 0 < (convDen α n : ℝ) := mod_cast one_le_convDen hα n
  have hqpred_pos : 0 < (convDen α (n - 1) : ℝ) := mod_cast one_le_convDen hα (n - 1)
  have hinv_α : (convDen α (n - 1) : ℝ) / cfIter α (n + 1) <
      (2 / 3) * (convDen α (n - 1) : ℝ) := by
    rw [div_lt_iff₀ hα_pos]; nlinarith
  have hinv_β : (3 / 5) * (convDen α (n - 1) : ℝ) <
      (convDen α (n - 1) : ℝ) / cfIter β (s + 1) := by
    rw [lt_div_iff₀ hβ_pos]; nlinarith
  have hK_lt : irrationalitySilverRatio < 777 / 500 := irrationalitySilverRatio_lt
  have hK_pos : 0 < irrationalitySilverRatio := irrationalitySilverRatio_pos
  rw [hts_eq] at hbridge
  nlinarith

private lemma case2_4_second_contradiction {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
        irrationalitySilverConst *
          min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n s : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + 3) = convDen β (s + 2))
    (hT : T₀ ≤ (convDen α (n - 1) : ℝ))
    (ha1 : cfPartQuot α (n + 1) = 1) (ha2 : cfPartQuot α (n + 2) = 1)
    (ha3 : cfPartQuot α (n + 3) = 1) (ha5 : cfPartQuot α (n + 5) = 1)
    (hb1 : cfPartQuot β (s + 1) = 1) (hb2 : cfPartQuot β (s + 2) = 1)
    (hb4 : cfPartQuot β (s + 4) = 1) :
    False := by
  have heq3 := convDen_eq_fib_ratio_of_block_eq hα hβ (by omega) (by omega)
    (k := 3) (m := 2) (by omega) (by omega)
    (fun i hi1 hi2 ↦ by interval_cases i <;> assumption) (Or.inl ha3)
    (fun j hj1 hj2 ↦ by interval_cases j; exact hb1) (Or.inl hb2) hpred_eq hend_eq
  dsimp only at heq3
  simp only [ha3, hb2, ↓reduceIte, show Nat.fib 4 = 3 by decide,
    show Nat.fib 3 = 2 by decide, show Nat.fib 2 = 1 by decide] at heq3
  push_cast at heq3
  have hts_eq : (convDen β s : ℝ) =
      (3 / 2) * (convDen α n : ℝ) + (1 / 2) * (convDen α (n - 1) : ℝ) := by linarith
  have ha1_n : cfPartQuotNat α (n + 1) = 1 := by rw [cfPartQuotNat_def, ha1]; rfl
  have ha2_n : cfPartQuotNat α (n + 2) = 1 := by rw [cfPartQuotNat_def, ha2]; rfl
  have hpred_n : convDenPred α n = convDen α (n - 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n); simp
  have hqn1 : convDen α (n + 1) = convDen α n + convDen α (n - 1) := by
    rw [convDen_succ_eq, ha1_n, one_mul, hpred_n]
  have hqn2 : convDen α (n + 2) = 2 * convDen α n + convDen α (n - 1) := by
    rw [convDen_add_two, ha2_n, one_mul, hqn1]; ring
  have hqn_gt : convDen α (n - 1) < convDen α n := by
    have h := convDen_lt_succ_of_one_le hα (by omega : 1 ≤ n - 1)
    rwa [show n - 1 + 1 = n by omega] at h
  have hqn_gtR : (convDen α (n - 1) : ℝ) < (convDen α n : ℝ) := mod_cast hqn_gt
  have hsand_lo : convDen α (n + 1) < convDen β s := by
    exact_mod_cast (show (convDen α (n + 1) : ℝ) < (convDen β s : ℝ) by
      rw [hqn1, hts_eq]; push_cast; linarith)
  have hsand_hi : convDen β s < convDen α (n + 2) := by
    exact_mod_cast (show (convDen β s : ℝ) < (convDen α (n + 2) : ℝ) by
      rw [hqn2, hts_eq]; push_cast; linarith)
  have hT_mid : T₀ ≤ (convDen β s : ℝ) - 1 / 2 := by
    have : (convDen α (n - 1) : ℝ) + 1 ≤ (convDen β s : ℝ) :=
      mod_cast ((show convDen α (n - 1) < convDen α (n + 1) by omega).trans hsand_lo)
    linarith
  have hψ_lt : α.irrationalityMeasureFun (convDen α (n + 1)) <
      β.irrationalityMeasureFun (convDen β (s - 1)) := by
    have hb1_n : cfPartQuotNat β (s + 1) = 1 := by rw [cfPartQuotNat_def, hb1]; rfl
    have hpred_s : convDenPred β s = convDen β (s - 1) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s); simp
    have hts1_le : convDen β (s + 1) ≤ convDen α (n + 2) := by
      have hts1_R : (convDen β (s + 1) : ℝ) =
          (3 / 2) * (convDen α n : ℝ) + (3 / 2) * (convDen α (n - 1) : ℝ) := by
        rw [convDen_succ_eq, hb1_n, one_mul, hpred_s, ← hpred_eq]
        push_cast; linarith
      have h2R : (convDen α (n + 2) : ℝ) =
          2 * (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) := by exact_mod_cast hqn2
      exact_mod_cast (show (convDen β (s + 1) : ℝ) ≤ (convDen α (n + 2) : ℝ) by linarith)
    have h := hβ.irrationalityMeasureFun_convDen_lt_of_convDen_le
      (n := s) (s := n + 2) hα (by omega) (by omega) hts1_le
    have hn1_eq : n + 2 - 1 = n + 1 := by omega
    rw [hn1_eq] at h
    exact h
  have hbridge := bridge_mid_sandwich hα hβ heq1 hn hs hpred_eq hsand_lo hsand_hi hT_mid hψ_lt
  have ha4_ge1 : 1 ≤ cfPartQuot α (n + 4) :=
    Int.le_floor.mpr (by exact_mod_cast (one_lt_cfIter_succ hα (n + 3)).le)
  have hb3_ge1 : 1 ≤ cfPartQuot β (s + 3) :=
    Int.le_floor.mpr (by exact_mod_cast (one_lt_cfIter_succ hβ (s + 2)).le)
  have hα_gt : 8 / 5 < cfIter α (n + 2) :=
    cfIter_gt_eight_fifths_of_pq_one_one_ge_one_one hα ha2 ha3 ha4_ge1 ha5
  have hβ_gt : 8 / 5 < cfIter β (s + 1) :=
    cfIter_gt_eight_fifths_of_pq_one_one_ge_one_one hβ hb1 hb2 hb3_ge1 hb4
  have hβ_pos : 0 < cfIter β (s + 1) := zero_lt_one.trans (one_lt_cfIter_succ hβ s)
  have hq_pos : 0 < (convDen α n : ℝ) := mod_cast one_le_convDen hα n
  have hqpred_pos : 0 < (convDen α (n - 1) : ℝ) := mod_cast one_le_convDen hα (n - 1)
  have hinv_β : (convDen α (n - 1) : ℝ) / cfIter β (s + 1) <
      (5 / 8) * (convDen α (n - 1) : ℝ) := by
    rw [div_lt_iff₀ hβ_pos]; nlinarith
  have hK_lt : irrationalitySilverRatio < 777 / 500 := irrationalitySilverRatio_lt
  have hK_pos : 0 < irrationalitySilverRatio := irrationalitySilverRatio_pos
  have hqn1R : (convDen α (n + 1) : ℝ) = (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) := by
    exact_mod_cast hqn1
  rw [hqn1R, hts_eq] at hbridge
  nlinarith

/-! ### 5. Finiteness of `B`-letters and Main Theorems 3 & 2 -/

private lemma block_must_be_case2_4_or_swap {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
        irrationalitySilverConst *
          min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {N_eq K_1 : ℕ}
    (hN_eq : ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 →
      convDen α p.1 = convDen β p.2 → convDen α (p.1 + 1) = convDen β (p.2 + 1) →
      p.1 ≤ N_eq ∧ p.2 ≤ N_eq)
    (hK_1L : ∀ k₀ : ℕ, (∃ n₀ s₀ : ℕ, 1 ≤ n₀ ∧ 1 ≤ s₀ ∧
      denomWord α β k₀ = .both (n₀ - 1) (s₀ - 1) ∧
      denomWord α β (k₀ + 1) = .left n₀ ∧
      denomWord α β (k₀ + 2) = .both (n₀ + 1) s₀ ∧
      cfPartQuot α (n₀ + 1) = 1) → k₀ ≤ K_1)
    (hK_1R : ∀ k₀ : ℕ, (∃ n₀ s₀ : ℕ, 1 ≤ n₀ ∧ 1 ≤ s₀ ∧
      denomWord α β k₀ = .both (n₀ - 1) (s₀ - 1) ∧
      denomWord α β (k₀ + 1) = .right s₀ ∧
      denomWord α β (k₀ + 2) = .both n₀ (s₀ + 1) ∧
      cfPartQuot β (s₀ + 1) = 1) → k₀ ≤ K_1)
    {k₁ k₂ n s k m : ℕ} (hk₁ : K_1 + 1 ≤ k₁) (hk12 : k₁ < k₂)
    (hn : 3 ≤ n) (hs : 3 ≤ s) (hN : N_eq < n - 1 ∧ N_eq < s - 1)
    (hb₁ : denomWord α β k₁ = .both (n - 1) (s - 1))
    (hb₂ : denomWord α β k₂ = .both (n + k) (s + m))
    (hmid : ∀ p, k₁ < p → p < k₂ → ¬ (denomWord α β p).IsBoth)
    (hk_def : k = ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsLeft}).card)
    (hm_def : m = ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsRight}).card)
    (hT : T₀ ≤ (convDen α (n - 1) : ℝ) - 1) :
    ((k = 2 ∧ m = 1) ∨ (k = 3 ∧ m = 2) ∨ (k = 1 ∧ m = 2) ∨ (k = 2 ∧ m = 3)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ k → cfPartQuot α (n + i) = 1) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m → cfPartQuot β (s + j) = 1) := by
  have heq1' : ∀ t : ℝ, T₀ ≤ t →
      |β.irrationalityMeasureFun t - α.irrationalityMeasureFun t| <
        irrationalitySilverConst *
          min (β.irrationalityMeasureFun t) (α.irrationalityMeasureFun t) := fun t ht ↦ by
    rw [abs_sub_comm, min_comm]; exact heq1 t ht
  obtain ⟨_, _, _, _, hsum, hL_ex, hR_ex⟩ :=
    denomWord_block_between_both hα hβ (by omega : 1 ≤ k₁) hk12 hb₁ hb₂ hmid
  rw [← hk_def, ← hm_def] at hsum
  obtain ⟨hq0, ht0⟩ := (both_mem_range_denomWord_of_one_le hα hβ (by omega : 1 ≤ k₁)).mp hb₁
  obtain ⟨hq2, ht2⟩ := (both_mem_range_denomWord_of_one_le hα hβ (by omega)).mp hb₂
  have hpred_eq : convDen α (n - 1) = convDen β (s - 1) := hq0.trans ht0.symm
  have hend_eq : convDen α (n + k) = convDen β (s + m) := hq2.trans ht2.symm
  have hT_pt : T₀ ≤ (convDen α (n - 1) : ℝ) := by linarith
  have hT_ptβ : T₀ ≤ (convDen β (s - 1) : ℝ) := by
    rw [show (convDen β (s - 1) : ℝ) = (convDen α (n - 1) : ℝ) from mod_cast hpred_eq.symm]
    exact hT_pt
  have hTα : T₀ ≤ (convDen α n : ℝ) - 1 := by
    have h1 : (convDen α (n - 1) : ℝ) ≤ (convDen α (n - 1 + 1) : ℝ) :=
      mod_cast convDen_le_succ hα (n - 1)
    rw [show n - 1 + 1 = n by omega] at h1; linarith
  have hTβ : T₀ ≤ (convDen β s : ℝ) - 1 := by
    have h1 : (convDen β (s - 1) : ℝ) ≤ (convDen β (s - 1 + 1) : ℝ) :=
      mod_cast convDen_le_succ hβ (s - 1)
    rw [show s - 1 + 1 = s by omega] at h1
    linarith [show (convDen β (s - 1) : ℝ) = (convDen α (n - 1) : ℝ) from mod_cast hpred_eq.symm]
  have hprop2 := prop2_of_denomWord_block hα hβ heq1 (by omega : 1 ≤ k₁) hk12
    (by omega) (by omega) hmid hTα hTβ
  dsimp only at hprop2
  rw [← hk_def, ← hm_def] at hprop2
  obtain ⟨hleft2, hright2⟩ := hprop2 hb₁ hb₂
  have hkm_ne0 : ¬ (k = 0 ∧ m = 0) := by
    rintro ⟨rfl, rfl⟩
    have h1 := hN_eq (n - 1, s - 1) (by omega) (by omega) hpred_eq
      (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n),
        Nat.sub_add_cancel (by omega : 1 ≤ s)] using hend_eq)
    omega
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    have hk1 : 1 ≤ k := by omega
    obtain ⟨hmidα, hlastα⟩ := hleft2 hk1
    have hend_s : convDen α (n + k) = convDen β s := by simpa [hm0] using hend_eq
    exact case1_contradiction hα hβ heq1 (by omega) (by omega) hk1 hpred_eq hend_s hT_pt
      (fun hk1_eq ↦ by
        subst hk1_eq
        rcases hlastα with h1 | h2
        · exfalso
          have hk2_eq : k₂ = k₁ + 2 := by rw [hm0] at hsum; omega
          obtain ⟨p, hp_mem, hpw⟩ := hL_ex n (by omega) (by omega)
          obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Ioo.mp hp_mem
          have hp_eq : p = k₁ + 1 := by omega
          subst hp_eq
          have hle := hK_1L k₁ ⟨n, s, by omega, by omega, hb₁, hpw,
            by simpa [hk2_eq, hm0] using hb₂, h1⟩
          omega
        · exact h2)
      (fun hk2 ↦ ⟨hmidα 1 le_rfl (by omega), by
        rcases eq_or_lt_of_le hk2 with rfl | hk3
        · exact hlastα
        · exact Or.inl (hmidα 2 (by omega) (by omega))⟩)
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    have hm1 : 1 ≤ m := by omega
    obtain ⟨hmidβ, hlastβ⟩ := hright2 hm1
    have hend_n : convDen β (s + m) = convDen α n := by simpa [hk0] using hend_eq.symm
    exact case1_contradiction hβ hα heq1' (by omega) (by omega) hm1 hpred_eq.symm hend_n hT_ptβ
      (fun hm1_eq ↦ by
        subst hm1_eq
        rcases hlastβ with h1 | h2
        · exfalso
          have hk2_eq : k₂ = k₁ + 2 := by rw [hk0] at hsum; omega
          obtain ⟨p, hp_mem, hpw⟩ := hR_ex s (by omega) (by omega)
          obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Ioo.mp hp_mem
          have hp_eq : p = k₁ + 1 := by omega
          subst hp_eq
          have hle := hK_1R k₁ ⟨n, s, by omega, by omega, hb₁, hpw,
            by simpa [hk2_eq, hk0] using hb₂, h1⟩
          omega
        · exact h2)
      (fun hm2 ↦ ⟨hmidβ 1 le_rfl (by omega), by
        rcases eq_or_lt_of_le hm2 with rfl | hm3
        · exact hlastβ
        · exact Or.inl (hmidβ 2 (by omega) (by omega))⟩)
  have hk1 : 1 ≤ k := by omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hmidα, hlastα⟩ := hleft2 hk1
  obtain ⟨hmidβ, hlastβ⟩ := hright2 hm1
  set k' := if cfPartQuot α (n + k) = 1 then k else k + 1
  set m' := if cfPartQuot β (s + m) = 1 then m else m + 1
  have hk'1 : 1 ≤ k' := by dsimp only [k']; split_ifs <;> omega
  have hm'1 : 1 ≤ m' := by dsimp only [m']; split_ifs <;> omega
  have hne_km : k' ≠ m' := by
    intro heq_km
    have h1 := case2_1_eq hα hβ (by omega) (by omega) hk1 hm1 hmidα hlastα hmidβ hlastβ
      hpred_eq hend_eq heq_km
    have h2 := hN_eq (n - 1, s - 1) (by omega) (by omega) h1.1 h1.2
    omega
  rcases lt_or_gt_of_ne hne_km with hlt | hgt
  · by_cases hbig : k' + 1 < m' ∨ (m' = k' + 1 ∧ 4 ≤ m')
    · exact False.elim (case2_2_contradiction hβ hα heq1' (by omega) (by omega) hm1 hk1
        hmidβ hlastβ hmidα hlastα hpred_eq.symm hend_eq.symm hT_ptβ hbig)
    · have hm'_eq : m' = k' + 1 := by omega
      have hm'_le3 : m' ≤ 3 := by omega
      by_cases hor2 : cfPartQuot β (s + m) = 2 ∨ cfPartQuot α (n + k) = 2
      · rcases eq_or_lt_of_le hm'_le3 with hm'3 | hm'2
        · exact False.elim (case2_3_a_contradiction hβ hα heq1' (by omega) (by omega) hm1 hk1
            hmidβ hlastβ hmidα hlastα hpred_eq.symm hend_eq.symm hT_ptβ hm'3 (by omega) hor2)
        · exact False.elim (case2_3_b_contradiction hβ hα heq1' (by omega) (by omega) hm1 hk1
            hpred_eq.symm hend_eq.symm hT_ptβ (show m' = 2 by omega) (show k' = 1 by omega) hor2)
      · have ha_last1 : cfPartQuot α (n + k) = 1 := by rcases hlastα with h1 | h2 <;> omega
        have hb_last1 : cfPartQuot β (s + m) = 1 := by rcases hlastβ with h1 | h2 <;> omega
        have hk'_eq : k' = k := by simp [k', ha_last1]
        have hm'_eq2 : m' = m := by simp [m', hb_last1]
        clear_value k' m'
        have hallα : ∀ i : ℕ, 1 ≤ i → i ≤ k → cfPartQuot α (n + i) = 1 := fun i hi1 hi2 ↦ by
          rcases eq_or_lt_of_le hi2 with rfl | hlt_i
          · exact ha_last1
          · exact hmidα i hi1 (by omega)
        have hallβ : ∀ j : ℕ, 1 ≤ j → j ≤ m → cfPartQuot β (s + j) = 1 := fun j hj1 hj2 ↦ by
          rcases eq_or_lt_of_le hj2 with rfl | hlt_j
          · exact hb_last1
          · exact hmidβ j hj1 (by omega)
        refine ⟨?_, hallα, hallβ⟩
        have hkm_cases : (k = 1 ∧ m = 2) ∨ (k = 2 ∧ m = 3) := by
          clear hm_def hk_def hsum; omega
        rcases hkm_cases with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
  · by_cases hbig : m' + 1 < k' ∨ (k' = m' + 1 ∧ 4 ≤ k')
    · exact False.elim (case2_2_contradiction hα hβ heq1 (by omega) (by omega) hk1 hm1
        hmidα hlastα hmidβ hlastβ hpred_eq hend_eq hT_pt hbig)
    · have hk'_eq : k' = m' + 1 := by omega
      have hk'_le3 : k' ≤ 3 := by omega
      by_cases hor2 : cfPartQuot α (n + k) = 2 ∨ cfPartQuot β (s + m) = 2
      · rcases eq_or_lt_of_le hk'_le3 with hk'3 | hk'2
        · exact False.elim (case2_3_a_contradiction hα hβ heq1 (by omega) (by omega) hk1 hm1
            hmidα hlastα hmidβ hlastβ hpred_eq hend_eq hT_pt hk'3 (by omega) hor2)
        · exact False.elim (case2_3_b_contradiction hα hβ heq1 (by omega) (by omega) hk1 hm1
            hpred_eq hend_eq hT_pt (show k' = 2 by omega) (show m' = 1 by omega) hor2)
      · have ha_last1 : cfPartQuot α (n + k) = 1 := by rcases hlastα with h1 | h2 <;> omega
        have hb_last1 : cfPartQuot β (s + m) = 1 := by rcases hlastβ with h1 | h2 <;> omega
        have hk'_eq2 : k' = k := by simp [k', ha_last1]
        have hm'_eq : m' = m := by simp [m', hb_last1]
        clear_value k' m'
        have hallα : ∀ i : ℕ, 1 ≤ i → i ≤ k → cfPartQuot α (n + i) = 1 := fun i hi1 hi2 ↦ by
          rcases eq_or_lt_of_le hi2 with rfl | hlt_i
          · exact ha_last1
          · exact hmidα i hi1 (by omega)
        have hallβ : ∀ j : ℕ, 1 ≤ j → j ≤ m → cfPartQuot β (s + j) = 1 := fun j hj1 hj2 ↦ by
          rcases eq_or_lt_of_le hj2 with rfl | hlt_j
          · exact hb_last1
          · exact hmidβ j hj1 (by omega)
        refine ⟨?_, hallα, hallβ⟩
        have hkm_cases : (k = 2 ∧ m = 1) ∨ (k = 3 ∧ m = 2) := by
          clear hm_def hk_def hsum; omega
        rcases hkm_cases with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)

/-- Finiteness of `B`-letters in `denomWord α β` under `\eqref{eq1}`: if `α, β` are irrational
with `α ± β ∉ ℤ` and `|ψ_α(t) - ψ_β(t)| < C_2 min(ψ_α(t), ψ_β(t))` holds for all `t ≥ T₀`, then
only finitely many indices `k : ℕ` have `(denomWord α β k).IsBoth`. -/
theorem finite_isBoth_denomWord_of_eventually_diff_lt {α β T₀ : ℝ}
    (hα : Irrational α) (hβ : Irrational β) (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z)
    (heq1 : ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
        irrationalitySilverConst *
          min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t)) :
    {k : ℕ | (denomWord α β k).IsBoth}.Finite := by
  by_contra hinf
  have hinf' : {k : ℕ | (denomWord α β k).IsBoth}.Infinite := hinf
  have hfin_eq := finite_convDen_eq_and_succ_eq hα hβ hsep
  obtain ⟨S_eq, hS_eq⟩ := hfin_eq.exists_finset_coe
  let N_eq := S_eq.sup (fun p ↦ max p.1 p.2)
  have hN_eq : ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 →
      convDen α p.1 = convDen β p.2 → convDen α (p.1 + 1) = convDen β (p.2 + 1) →
      p.1 ≤ N_eq ∧ p.2 ≤ N_eq := by
    intro p hp1 hp2 h1 h2
    have hmem : p ∈ S_eq := by rw [← Finset.mem_coe, hS_eq]; exact ⟨hp1, hp2, h1, h2⟩
    have hle := Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2) hmem
    exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
  obtain ⟨K_1L, hK_1L⟩ := (finite_subword_both_left_both_one hα hβ hsep).bddAbove
  obtain ⟨K_1R, hK_1R⟩ := (finite_subword_both_right_both_one hα hβ hsep).bddAbove
  let K_1 := max K_1L K_1R
  have hK_1L' : ∀ k₀, _ → k₀ ≤ K_1 := fun k₀ h ↦ (hK_1L h).trans (le_max_left _ _)
  have hK_1R' : ∀ k₀, _ → k₀ ≤ K_1 := fun k₀ h ↦ (hK_1R h).trans (le_max_right _ _)
  let M_thresh := max (max (K_1 + 1) (max (N_eq + 5) 5))
    (max (convDen α (N_eq + 5) + 1) (max (convDen β (N_eq + 5) + 1) (⌈T₀⌉₊ + 2)))
  obtain ⟨k₁, hk₁_both, hk₁_gt⟩ := hinf'.exists_gt M_thresh
  have hM_qα : convDen α (N_eq + 5) + 1 < k₁ :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hk₁_gt
  have hM_qβ : convDen β (N_eq + 5) + 1 < k₁ :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      hk₁_gt
  have hM_T : ⌈T₀⌉₊ + 2 < k₁ :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      hk₁_gt
  have hM_K1 : K_1 + 1 < k₁ :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hk₁_gt
  have hM_N : max (N_eq + 5) 5 < k₁ :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hk₁_gt
  have hex₂ := hinf'.exists_gt k₁
  let k₂ := Nat.find hex₂
  have hk₂_spec := Nat.find_spec hex₂
  have hex₃ := hinf'.exists_gt k₂
  let k₃ := Nat.find hex₃
  have hk₃_spec := Nat.find_spec hex₃
  have hmid₁₂ : ∀ p, k₁ < p → p < k₂ → ¬ (denomWord α β p).IsBoth := fun p hp1 hp2 hbp ↦
    Nat.find_min hex₂ hp2 ⟨hbp, hp1⟩
  have hmid₂₃ : ∀ p, k₂ < p → p < k₃ → ¬ (denomWord α β p).IsBoth := fun p hp1 hp2 hbp ↦
    Nat.find_min hex₃ hp2 ⟨hbp, hp1⟩
  obtain ⟨n₀, s₀, hb₁⟩ := DenomLetter.isBoth_iff.mp hk₁_both
  obtain ⟨n₁, s₁, hb₂⟩ := DenomLetter.isBoth_iff.mp hk₂_spec.1
  obtain ⟨n₂, s₂, hb₃⟩ := DenomLetter.isBoth_iff.mp hk₃_spec.1
  obtain ⟨hn₀1, hs₀1, hn₁_eq, hs₁_eq, _, _, _⟩ :=
    denomWord_block_between_both hα hβ (by omega : 1 ≤ k₁) hk₂_spec.2 hb₁ hb₂ hmid₁₂
  obtain ⟨_, _, hn₂_eq, hs₂_eq, _, _, _⟩ :=
    denomWord_block_between_both hα hβ (by omega : 1 ≤ k₂) hk₃_spec.2 hb₂ hb₃ hmid₂₃
  set k_1 := ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsLeft}).card
  set m_1 := ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsRight}).card
  set k_2 := ({p ∈ Finset.Ioo k₂ k₃ | (denomWord α β p).IsLeft}).card
  set m_2 := ({p ∈ Finset.Ioo k₂ k₃ | (denomWord α β p).IsRight}).card
  have hk₁_u : k₁ ≤ denomUnionSeq α β k₁ :=
    (denomUnionSeq_strictMono (β := β) (Or.inl hα)).id_le k₁
  obtain ⟨hq₀_eq, ht₀_eq⟩ := (both_mem_range_denomWord_of_one_le hα hβ (by omega : 1 ≤ k₁)).mp hb₁
  have hmonα := monotone_nat_of_le_succ (convDen_le_succ hα)
  have hmonβ := monotone_nat_of_le_succ (convDen_le_succ hβ)
  have hn₀_gt : N_eq + 4 < n₀ := by
    by_contra! hle
    have h1 : convDen α n₀ ≤ convDen α (N_eq + 4) := hmonα hle
    have h2 : convDen α (N_eq + 4) ≤ convDen α (N_eq + 5) := convDen_le_succ hα (N_eq + 4)
    have h3 : convDen α (N_eq + 5) + 1 < k₁ := hM_qα
    have h4 : k₁ ≤ convDen α n₀ := hk₁_u.trans hq₀_eq.symm.le
    linarith
  have hs₀_gt : N_eq + 4 < s₀ := by
    by_contra! hle
    have h1 : convDen β s₀ ≤ convDen β (N_eq + 4) := hmonβ hle
    have h2 : convDen β (N_eq + 4) ≤ convDen β (N_eq + 5) := convDen_le_succ hβ (N_eq + 4)
    have h3 : convDen β (N_eq + 5) + 1 < k₁ := hM_qβ
    have h4 : k₁ ≤ convDen β s₀ := hk₁_u.trans ht₀_eq.symm.le
    linarith
  have hT₀ : T₀ ≤ (convDen α n₀ : ℝ) - 1 := by
    have h1 : T₀ ≤ (⌈T₀⌉₊ : ℝ) := Nat.le_ceil T₀
    have h2 : (⌈T₀⌉₊ + 2 : ℝ) ≤ (convDen α n₀ : ℝ) := by
      exact_mod_cast (by omega : ⌈T₀⌉₊ + 2 ≤ convDen α n₀)
    linarith
  have hb₁' : denomWord α β k₁ = .both ((n₀ + 1) - 1) ((s₀ + 1) - 1) := by simpa using hb₁
  have hb₂' : denomWord α β k₂ = .both ((n₀ + 1) + k_1) ((s₀ + 1) + m_1) := by
    rw [hb₂]; congr 1 <;> omega
  obtain ⟨hcase₁, hallα₁, hallβ₁⟩ := block_must_be_case2_4_or_swap hα hβ heq1 hN_eq hK_1L' hK_1R'
    (by omega) hk₂_spec.2 (by omega) (by omega) (by omega) hb₁' hb₂' hmid₁₂ rfl rfl
    (by simpa using hT₀)
  have hb₂'' : denomWord α β k₂ = .both ((n₁ + 1) - 1) ((s₁ + 1) - 1) := by simpa using hb₂
  have hb₃' : denomWord α β k₃ = .both ((n₁ + 1) + k_2) ((s₁ + 1) + m_2) := by
    rw [hb₃]; congr 1 <;> omega
  have hT₁ : T₀ ≤ (convDen α n₁ : ℝ) - 1 := by
    have : (convDen α n₀ : ℝ) ≤ (convDen α n₁ : ℝ) := mod_cast hmonα (by omega)
    linarith
  obtain ⟨hcase₂, hallα₂, hallβ₂⟩ := block_must_be_case2_4_or_swap hα hβ heq1 hN_eq hK_1L' hK_1R'
    (by omega) hk₃_spec.2 (by omega) (by omega) (by omega) hb₂'' hb₃' hmid₂₃ rfl rfl
    (by simpa using hT₁)
  have ha_after2 : cfPartQuot α (n₁ + 2) = 1 := by
    have h := hallα₂ 1 le_rfl (by omega)
    rwa [show n₁ + 1 + 1 = n₁ + 2 by omega] at h
  have hb_after2 : cfPartQuot β (s₁ + 2) = 1 := by
    have h := hallβ₂ 1 le_rfl (by omega)
    rwa [show s₁ + 1 + 1 = s₁ + 2 by omega] at h
  have heq1' : ∀ t : ℝ, T₀ ≤ t →
      |β.irrationalityMeasureFun t - α.irrationalityMeasureFun t| <
        irrationalitySilverConst *
          min (β.irrationalityMeasureFun t) (α.irrationalityMeasureFun t) := fun t ht ↦ by
    rw [abs_sub_comm, min_comm]; exact heq1 t ht
  have hT₀β : T₀ ≤ (convDen β ((s₀ + 1) - 1) : ℝ) := by
    simpa [show (convDen β s₀ : ℝ) = (convDen α n₀ : ℝ) from mod_cast ht₀_eq.trans hq₀_eq.symm]
      using hT₀.trans (by linarith)
  obtain ⟨hq₁_eq, ht₁_eq⟩ := (both_mem_range_denomWord_of_one_le hα hβ (by omega)).mp hb₂
  have hend₁ : convDen α n₁ = convDen β s₁ := hq₁_eq.trans ht₁_eq.symm
  have hpred₁ : convDen α ((n₀ + 1) - 1) = convDen β ((s₀ + 1) - 1) := by
    simpa using hq₀_eq.trans ht₀_eq.symm
  rcases hcase₁ with ⟨hk1_2, hm1_1⟩ | ⟨hk1_3, hm1_2⟩ | ⟨hk1_1, hm1_2⟩ | ⟨hk1_2, hm1_3⟩
  · exact case2_4_first_contradiction hα hβ heq1 (by omega) (by omega) hpred₁
      (by simpa [show n₀ + 1 + 2 = n₁ by omega, show s₀ + 1 + 1 = s₁ by omega] using hend₁)
      (by simpa using hT₀.trans (by linarith))
      (by simpa using hallα₁ 1 le_rfl (by omega))
      (by simpa using hallα₁ 2 (by omega) (by omega))
      (by simpa using hallβ₁ 1 le_rfl (by omega))
      (by rw [show (s₀ + 1) + 3 = s₁ + 2 by omega]; exact hb_after2)
  · exact case2_4_second_contradiction hα hβ heq1 (by omega) (by omega) hpred₁
      (by simpa [show n₀ + 1 + 3 = n₁ by omega, show s₀ + 1 + 2 = s₁ by omega] using hend₁)
      (by simpa using hT₀.trans (by linarith))
      (by simpa using hallα₁ 1 le_rfl (by omega))
      (by simpa using hallα₁ 2 (by omega) (by omega))
      (by simpa using hallα₁ 3 (by omega) (by omega))
      (by rw [show (n₀ + 1) + 5 = n₁ + 2 by omega]; exact ha_after2)
      (by simpa using hallβ₁ 1 le_rfl (by omega))
      (by simpa using hallβ₁ 2 (by omega) (by omega))
      (by rw [show (s₀ + 1) + 4 = s₁ + 2 by omega]; exact hb_after2)
  · exact case2_4_first_contradiction hβ hα heq1' (by omega) (by omega) hpred₁.symm
      (by simpa [show s₀ + 1 + 2 = s₁ by omega, show n₀ + 1 + 1 = n₁ by omega] using hend₁.symm)
      hT₀β
      (by simpa using hallβ₁ 1 le_rfl (by omega))
      (by simpa using hallβ₁ 2 (by omega) (by omega))
      (by simpa using hallα₁ 1 le_rfl (by omega))
      (by rw [show (n₀ + 1) + 3 = n₁ + 2 by omega]; exact ha_after2)
  · exact case2_4_second_contradiction hβ hα heq1' (by omega) (by omega) hpred₁.symm
      (by simpa [show s₀ + 1 + 3 = s₁ by omega, show n₀ + 1 + 2 = n₁ by omega] using hend₁.symm)
      hT₀β
      (by simpa using hallβ₁ 1 le_rfl (by omega))
      (by simpa using hallβ₁ 2 (by omega) (by omega))
      (by simpa using hallβ₁ 3 (by omega) (by omega))
      (by rw [show (s₀ + 1) + 5 = s₁ + 2 by omega]; exact hb_after2)
      (by simpa using hallα₁ 1 le_rfl (by omega))
      (by simpa using hallα₁ 2 (by omega) (by omega))
      (by rw [show (n₀ + 1) + 4 = n₁ + 2 by omega]; exact ha_after2)

private lemma exists_irrationalityMeasureFun_diff_ge_silverConst_of_not_left {α β T : ℝ}
    (hα : Irrational α) (hβ : Irrational β) (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z)
    (hnot : ¬ IsCFEquiv α goldenRatio) (hT : 1 ≤ T) :
    ∃ t : ℝ, T ≤ t ∧
      irrationalitySilverConst *
        min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
        |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| := by
  by_contra! hall
  obtain ⟨K_B, hK_B⟩ := (finite_isBoth_denomWord_of_eventually_diff_lt hα hβ hsep hall).bddAbove
  have hceil_pos : 1 ≤ ⌈T⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans_le hT)
  let U_B := denomUnionSeq α β (K_B + 1) + ⌈T⌉₊
  have hleft_large : ∀ n : ℕ, U_B + 1 ≤ n →
      DenomLetter.left n ∈ Set.range (denomWord α β) ∧ T ≤ (convDen α n : ℝ) - 1 := by
    intro n hn
    have hqn_ge_n : n - 1 ≤ convDen α n := by
      have h := le_convDen_succ hα (n - 1)
      rwa [show n - 1 + 1 = n by omega] at h
    have hT_le : T ≤ (convDen α n : ℝ) - 1 := by
      have h1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
      have hk1 : 1 ≤ denomUnionSeq α β (K_B + 1) :=
        (Nat.succ_le_succ (Nat.zero_le _)).trans
          ((denomUnionSeq_strictMono (β := β) (Or.inl hα)).id_le (K_B + 1))
      have h2 : (⌈T⌉₊ + 1 : ℝ) ≤ (convDen α n : ℝ) := by
        exact_mod_cast (by omega : ⌈T⌉₊ + 1 ≤ convDen α n)
      linarith
    refine ⟨(left_mem_range_denomWord_iff hα hβ).mpr ?_, hT_le⟩
    rintro ⟨s, hs_eq⟩
    have hmemU : convDen α n ∈ Set.range (denomUnionSeq α β) := by
      rw [range_denomUnionSeq (Or.inl hα), mem_denomUnionSet_iff]
      exact Or.inl ⟨n, rfl⟩
    obtain ⟨k, hk_eq⟩ := hmemU
    have hk_gt : K_B + 1 < k := by
      by_contra! hle
      have h1 := (denomUnionSeq_strictMono (β := β) (Or.inl hα)).monotone hle
      omega
    have hboth : denomWord α β k = .both n s :=
      (both_mem_range_denomWord_of_one_le hα hβ (by omega : 1 ≤ k)).mpr
        ⟨hk_eq.symm, hs_eq.trans hk_eq.symm⟩
    have hk_le := hK_B (by simp [hboth] : (denomWord α β k).IsBoth)
    omega
  have hex_ne1 : ∃ n : ℕ, U_B + 2 ≤ n ∧ cfPartQuot α n ≠ 1 := by
    by_contra! hall1
    apply hnot
    exact isCFEquiv_goldenRatio_iff.mpr ⟨hα, Filter.eventually_atTop.mpr ⟨U_B + 2, hall1⟩⟩
  obtain ⟨n, hn_ge, hne1⟩ := hex_ne1
  obtain ⟨hmem_prev, hT_prev⟩ := hleft_large (n - 1) (by omega)
  obtain ⟨hmem_cur, hT_cur⟩ := hleft_large n (by omega)
  have hprop1 := (prop1_of_denomWord_left hα hβ hall hmem_prev (by linarith)).2.2.2.1
  rw [show n - 1 + 1 = n by omega] at hprop1
  have ha_eq2 : cfPartQuot α n = 2 := by omega
  have hsqrt_eq : √(√2 + 1) - 1 = irrationalitySilverConst := irrationalitySilverConst_def.symm
  rcases sqrt_two_add_one_le_cfIter_or_succ_of_cfPartQuot_eq_two hα ha_eq2 with hge0 | hge1
  · have hge0' : √2 + 1 ≤ cfIter α ((n - 1) + 1) := by rwa [show n - 1 + 1 = n by omega]
    rcases exists_irrationalityMeasureFun_diff_ge_of_left_mem_denomWord hα hβ hmem_prev hge0' with
      hIco | hpt
    · have ht_ge : T ≤ (convDen α (n - 1) : ℝ) - 1 := hT_prev
      have hlt := hall ((convDen α (n - 1) : ℝ) - 1) ht_ge
      have hge := hIco ((convDen α (n - 1) : ℝ) - 1) (Set.left_mem_Ico.mpr (by linarith))
      rw [hsqrt_eq] at hge
      linarith
    · have ht_ge : T ≤ (convDen α (n - 1) : ℝ) := by linarith
      have hlt := hall (convDen α (n - 1) : ℝ) ht_ge
      rw [hsqrt_eq] at hpt
      linarith
  · rcases exists_irrationalityMeasureFun_diff_ge_of_left_mem_denomWord hα hβ hmem_cur hge1 with
      hIco | hpt
    · have hlt := hall ((convDen α n : ℝ) - 1) hT_cur
      have hge := hIco ((convDen α n : ℝ) - 1) (Set.left_mem_Ico.mpr (by linarith))
      rw [hsqrt_eq] at hge
      linarith
    · have hlt := hall (convDen α n : ℝ) (by linarith)
      rw [hsqrt_eq] at hpt
      linarith

/-- **Main Theorem 3 (`\label{maintheorem}`, threshold form)**: for any two irrational numbers
`α, β : ℝ` with `α ± β ∉ ℤ` such that at least one of `α` or `β` is not continued-fraction tail
equivalent to `Real.goldenRatio`, for every `T ≥ 1` there exists `t ≥ T` satisfying
`C_2 * min (ψ_α(t)) (ψ_β(t)) ≤ |ψ_α(t) - ψ_β(t)|`. -/
theorem forall_exists_irrationalityMeasureFun_diff_ge_silverConst {α β : ℝ}
    (hα : Irrational α) (hβ : Irrational β) (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z)
    (hnot : ¬ IsCFEquiv α goldenRatio ∨ ¬ IsCFEquiv β goldenRatio) {T : ℝ} (hT : 1 ≤ T) :
    ∃ t : ℝ, T ≤ t ∧
      irrationalitySilverConst *
        min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
        |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| := by
  rcases hnot with hnotα | hnotβ
  · exact exists_irrationalityMeasureFun_diff_ge_silverConst_of_not_left hα hβ hsep hnotα hT
  · have hsep' : ∀ z : ℤ, β + α ≠ z ∧ β - α ≠ z := fun z ↦
      ⟨by rw [add_comm]; exact (hsep z).1, fun h ↦ (hsep (-z)).2 (by push_cast; linarith)⟩
    obtain ⟨t, ht, hbound⟩ :=
      exists_irrationalityMeasureFun_diff_ge_silverConst_of_not_left hβ hα hsep' hnotβ hT
    refine ⟨t, ht, ?_⟩
    rw [min_comm, abs_sub_comm]
    exact hbound

/-- **Main Theorem 3 (`\label{maintheorem}`, `C_{α,β}` form)**: for any two irrational numbers
`α, β : ℝ` with `α ± β ∉ ℤ` such that at least one of `α` or `β` is not continued-fraction tail
equivalent to `Real.goldenRatio`, one has `ENNReal.ofReal C_2 ≤ irrationalityDiffConst α β`. -/
theorem le_irrationalityDiffConst_silverConst {α β : ℝ}
    (hα : Irrational α) (hβ : Irrational β) (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z)
    (hnot : ¬ IsCFEquiv α goldenRatio ∨ ¬ IsCFEquiv β goldenRatio) :
    ENNReal.ofReal irrationalitySilverConst ≤ irrationalityDiffConst α β :=
  le_irrationalityDiffConst_of_forall_exists_ge fun _ hT ↦
    forall_exists_irrationalityMeasureFun_diff_ge_silverConst hα hβ hsep hnot hT

/-- **Theorem 2 (`\label{TheoremBB}`, Moshchevitin's lower bound in threshold form)**: for any two
irrational numbers `α, β : ℝ` with `α ± β ∉ ℤ`, for every `T ≥ 1` there exists `t ≥ T` satisfying
`C_1 * min (ψ_α(t)) (ψ_β(t)) ≤ |ψ_α(t) - ψ_β(t)|`, where `C_1 = √Real.goldenRatio - 1`. -/
theorem forall_exists_irrationalityMeasureFun_diff_ge_goldenConst {α β : ℝ}
    (hα : Irrational α) (hβ : Irrational β) (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z)
    {T : ℝ} (hT : 1 ≤ T) :
    ∃ t : ℝ, T ≤ t ∧
      irrationalityGoldenConst *
        min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
        |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| := by
  by_cases hboth : IsCFEquiv α goldenRatio ∧ IsCFEquiv β goldenRatio
  · obtain ⟨ρ, _, _, _, hinf, _, _, hgt, _⟩ :=
      exists_asymptotic_ratio_of_isCFEquiv_goldenRatio hboth.1 hboth.2 hsep
    obtain ⟨n, ⟨_, hbound⟩, hn⟩ := hinf.exists_gt ⌈T⌉₊
    refine ⟨n, (Nat.le_ceil T).trans (mod_cast hn.le), ?_⟩
    have hmin : 0 ≤ min (α.irrationalityMeasureFun n) (β.irrationalityMeasureFun n) :=
      le_min (irrationalityMeasureFun_nonneg α n) (irrationalityMeasureFun_nonneg β n)
    have hC1_le : irrationalityGoldenConst ≤ max ρ (goldenRatio / ρ) - 1 := by
      rw [irrationalityGoldenConst_def]; exact hgt.le
    exact (mul_le_mul_of_nonneg_right hC1_le hmin).trans hbound
  · have hnot : ¬ IsCFEquiv α goldenRatio ∨ ¬ IsCFEquiv β goldenRatio := by tauto
    obtain ⟨t, ht, hbound⟩ :=
      forall_exists_irrationalityMeasureFun_diff_ge_silverConst hα hβ hsep hnot hT
    refine ⟨t, ht, ?_⟩
    have hmin : 0 ≤ min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) :=
      le_min (irrationalityMeasureFun_nonneg α t) (irrationalityMeasureFun_nonneg β t)
    exact (mul_le_mul_of_nonneg_right
      irrationalityGoldenConst_lt_irrationalitySilverConst.le hmin).trans hbound

/-- **Theorem 2' (`\label{TheoremB}`, Moshchevitin's lower bound on `C_{α,β}`)**: for any two
irrational numbers `α, β : ℝ` with `α ± β ∉ ℤ`, one has
`ENNReal.ofReal C_1 ≤ irrationalityDiffConst α β`. -/
theorem le_irrationalityDiffConst_goldenConst {α β : ℝ}
    (hα : Irrational α) (hβ : Irrational β) (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) :
    ENNReal.ofReal irrationalityGoldenConst ≤ irrationalityDiffConst α β :=
  le_irrationalityDiffConst_of_forall_exists_ge fun _ hT ↦
    forall_exists_irrationalityMeasureFun_diff_ge_goldenConst hα hβ hsep hT

end Papers.arxiv_2305_10264
