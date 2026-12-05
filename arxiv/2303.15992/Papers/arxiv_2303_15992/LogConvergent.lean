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

public import Papers.arxiv_2303_15992.LogMain

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Convergent Logarithmic Singularities and Mixed-Singularity Generalizations

This module formalizes the convergent half of Theorem 3(i) (`\label{logthm}`(i)) and the
mixed-singularity generalization in Remark 1.3 bullet 1 (`main.tex` lines 220–223) of Frühwirth
and Hauke (`arXiv:2303.15992`):

- **Theorem 3(i), convergent case** (`smoothLog_cutoff_scale_bounds`,
  `exists_const_ae_restrict_Ico_smoothLog_finite`, `exists_const_ae_restrict_Ico_asymLog_finite`):
  combines the cutoff Denjoy–Koksma inequality (`\label{denj_koks_log}`), inhomogeneous Diophantine
  clearance (`exists_cutoff_radius_bounds`), Diamond–Vaaler trimmed partial-quotient asymptotics,
  and Borel–Bernstein finiteness to show that when `∑_{k=0}^∞ 1 / ψ(k + 1) < ∞`, there exists
  `c > 0` (independent of `α`) such that for Lebesgue-almost every `α ∈ [0, 1)` the exceedance set
  `{N ≥ 1 | log N · (ψ(log N) + c · log N · log(log N)) ≤ |S_N(f, α, q)|}` is finite.
- **Remark 1.3, bullet 1** (`ae_restrict_Ico_sum_asym_sym_ratDisc_upperNaturalDensity_eq_one`,
  `ae_restrict_Ico_sum_asym_sym_ratDisc_upperNaturalDensity_eq_one_of_eventually_le`,
  `exists_const_ae_restrict_Ico_sum_asym_sym_ratDisc_finite`): extends both the unconditional
  divergent and convergent statements of Theorem 3(i) to sums `f₁ + ∑_{j} f₂_j + f₃` of an
  asymmetric rational logarithmic singularity `f₁`, finitely many symmetric rational logarithmic
  singularities `f₂_j`, and a piecewise smooth observable `f₃` with finitely many rational
  discontinuities.

## Main declarations

- `smoothLog_cutoff_scale_bounds`
- `exists_const_ae_restrict_Ico_smoothLog_finite`, `exists_const_ae_restrict_Ico_asymLog_finite`
- `ae_restrict_Ico_sum_asym_sym_ratDisc_upperNaturalDensity_eq_one`,
  `ae_restrict_Ico_sum_asym_sym_ratDisc_upperNaturalDensity_eq_one_of_eventually_le`,
  `exists_const_ae_restrict_Ico_sum_asym_sym_ratDisc_finite`

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - `\label{logthm}`(i), convergent case (lines 207–211 & Subsection 4.4, line 1338):
    `exists_const_ae_restrict_Ico_smoothLog_finite`,
    `exists_const_ae_restrict_Ico_asymLog_finite`.
  - Remark 1.3, bullet 1 (lines 220–223):
    `ae_restrict_Ico_sum_asym_sym_ratDisc_upperNaturalDensity_eq_one`,
    `ae_restrict_Ico_sum_asym_sym_ratDisc_upperNaturalDensity_eq_one_of_eventually_le`,
    `exists_const_ae_restrict_Ico_sum_asym_sym_ratDisc_finite`.

## Formalization notes

None.
-/

@[expose] public section

open Asymptotics Dynamics Finset Filter Function MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2303_15992

/-! ### 1. Theorem 3(i), Convergent Case -/

section Theorem3iConvergent

/-- Scale-`K` cutoff radius, avoidance, supremum, and cutoff-integral bounds for `N < q_K(α)` under
upper Khintchine–Lévy growth at `K + 2 x₁.den + 1`. -/
lemma smoothLog_cutoff_scale_bounds {α : ℝ} (hα : Irrational α) (fq : ℝ → ℝ) {x₁ : ℚ}
    {C_b : ℝ} (hCb_pos : 0 < C_b)
    (hball : ∀ {r : ℝ}, 0 < r → r ≤ 1 / 4 →
      sSup ((fun x ↦ |fq x|) '' (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ) r)) ≤
          C_b * (-Real.log r + 1) ∧
        |∫ x in modOneBall (x₁ : ℝ) r, fq x| ≤ C_b * r * (-Real.log r + 1))
    {K N : ℕ} (hK_ge : 2 * x₁.den + 4 ≤ K) (hN_lt_qK : N < convDen α K)
    (hkl_succ : Real.log (convDen α (K + 2 * x₁.den + 1) : ℝ) /
      ((K + 2 * x₁.den + 1 : ℕ) : ℝ) < 2 * GenContFract.khintchineLevyConst) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧
      (∀ n ∈ Finset.Icc 1 N, Int.fract ((n : ℝ) * α + 0) ∉ modOneBall (x₁ : ℝ) r) ∧
      sSup ((fun x ↦ |fq x|) '' (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ) r)) + 1 ≤
        (C_b * (2 * GenContFract.khintchineLevyConst * (2 * (x₁.den : ℝ) + 4) + 2) + 1) *
          (K : ℝ) ∧
      (N : ℝ) * |∫ x in modOneBall (x₁ : ℝ) r, fq x| ≤
        (C_b * (2 * GenContFract.khintchineLevyConst * (2 * (x₁.den : ℝ) + 4) + 2)) * (K : ℝ) := by
  let s : ℕ := x₁.den
  let γ : ℝ := GenContFract.khintchineLevyConst
  have hγ_gt1 : 1 < γ := GenContFract.one_lt_khintchineLevyConst
  obtain ⟨r, hr0, hr_le_qK, horb, hlogr_le⟩ := exists_cutoff_radius_bounds hα x₁ hN_lt_qK
  have hqK_ge1 : (1 : ℝ) ≤ (convDen α K : ℝ) := by exact_mod_cast one_le_convDen hα K
  have hr14 : r ≤ 1 / 4 := hr_le_qK.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  obtain ⟨hsup_le, hint_le⟩ := hball hr0 hr14
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hneg_logr : -Real.log r + 1 ≤ (2 * γ * (2 * (s : ℝ) + 4) + 2) * (K : ℝ) := by
    have hhi := ((div_lt_iff₀ (by positivity : (0 : ℝ) < ((K + 2 * s + 1 : ℕ) : ℝ))).mp hkl_succ).le
    have hq_pos : (0 : ℝ) < (convDen α (K + 2 * s + 1) : ℝ) :=
      Nat.cast_pos.mpr (one_le_convDen hα _)
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr x₁.pos
    have h4s_le : Real.log (4 * (s : ℝ)) ≤ 4 * (s : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hs_le : (s : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : s ≤ K)
    have hidx_le : ((K + 2 * s + 1 : ℕ) : ℝ) ≤ (2 * (s : ℝ) + 2) * (K : ℝ) := by
      push_cast; nlinarith
    have hlogq_le : Real.log (convDen α (K + 2 * s + 1) : ℝ) ≤
        2 * γ * (2 * (s : ℝ) + 2) * (K : ℝ) :=
      hhi.trans (by nlinarith [mul_le_mul_of_nonneg_left hidx_le (by positivity : 0 ≤ 2 * γ)])
    rw [Real.log_mul (by positivity) hq_pos.ne'] at hlogr_le; nlinarith
  have hNr_le : (N : ℝ) * r ≤ 1 / 4 := by
    have := mul_le_mul (by exact_mod_cast hN_lt_qK.le : (N : ℝ) ≤ (convDen α K : ℝ))
      hr_le_qK hr0.le (by positivity)
    have : (convDen α K : ℝ) * (1 / (4 * (convDen α K : ℝ))) = 1 / 4 := by
      field_simp [(zero_lt_one.trans_le hqK_ge1).ne']
    linarith
  refine ⟨r, hr0, hr14, fun n hn ↦ by
    simpa only [add_zero] using notMem_modOneBall_of_distInt_ge (horb n hn), ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hneg_logr hCb_pos.le]
  · have hlogr_nn : 0 ≤ -Real.log r + 1 := by
      linarith [neg_nonneg.mpr (Real.log_nonpos hr0.le (by linarith : r ≤ 1))]
    calc (N : ℝ) * |∫ x in modOneBall (x₁ : ℝ) r, fq x|
        ≤ (N : ℝ) * (C_b * r * (-Real.log r + 1)) :=
          mul_le_mul_of_nonneg_left hint_le (Nat.cast_nonneg N)
      _ = C_b * ((N : ℝ) * r) * (-Real.log r + 1) := by ring
      _ ≤ (C_b * (1 / 4)) * ((2 * γ * (2 * (s : ℝ) + 4) + 2) * (K : ℝ)) :=
          mul_le_mul (by linarith [mul_le_mul_of_nonneg_left hNr_le hCb_pos.le]) hneg_logr
            hlogr_nn (by positivity)
      _ ≤ (C_b * (2 * γ * (2 * (s : ℝ) + 4) + 2)) * (K : ℝ) := by
          nlinarith [show 0 ≤ C_b * (2 * γ * (2 * (s : ℝ) + 4) + 2) * (K : ℝ) by positivity]

private lemma smoothLog_final_arith_bound {M_c B_s ψ_val L LL K : ℝ}
    (hMc : 0 < M_c) (hBs : 0 ≤ B_s) (_hL1 : 1 ≤ L) (hLL1 : 1 ≤ LL)
    (hKL : K * Real.log K ≤ 16 * L * LL) (hK_bd : K ≤ 4 * L ^ 2 * LL) :
    M_c * L * ((2 / Real.log 2) * K * Real.log K) + B_s * K <
      L * (ψ_val + (16 * (M_c * (2 / Real.log 2 + 1) + B_s + 2) + 1) * L * LL) -
        L * (ψ_val + L) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : M_c * L * ((2 / Real.log 2) * K * Real.log K) ≤
      16 * M_c * (2 / Real.log 2) * L ^ 2 * LL := by
    nlinarith [mul_le_mul_of_nonneg_left hKL (by positivity : 0 ≤ M_c * (2 / Real.log 2) * L),
      show (M_c * (2 / Real.log 2) * L) * (16 * L * LL) =
        16 * M_c * (2 / Real.log 2) * L ^ 2 * LL by ring,
      show M_c * L * ((2 / Real.log 2) * K * Real.log K) =
        (M_c * (2 / Real.log 2) * L) * (K * Real.log K) by ring]
  have h2 : B_s * K ≤ 4 * B_s * L ^ 2 * LL := by
    nlinarith [mul_le_mul_of_nonneg_left hK_bd hBs,
      show B_s * (4 * L ^ 2 * LL) = 4 * B_s * L ^ 2 * LL by ring]
  have hsq_le : L ^ 2 ≤ L ^ 2 * LL := le_mul_of_one_le_right (sq_nonneg _) hLL1
  have hcoef : 1 + 16 * M_c * (2 / Real.log 2) + 4 * B_s <
      16 * (M_c * (2 / Real.log 2 + 1) + B_s + 2) + 1 := by
    have h16 : 0 < 16 * M_c := by positivity
    linarith
  have hmul := mul_lt_mul_of_pos_right hcoef (by positivity : 0 < L ^ 2 * LL)
  have hring : L * (ψ_val + (16 * (M_c * (2 / Real.log 2 + 1) + B_s + 2) + 1) * L * LL) -
      L * (ψ_val + L) =
    (16 * (M_c * (2 / Real.log 2 + 1) + B_s + 2) + 1) * L ^ 2 * LL - L ^ 2 := by ring
  linarith only [h1, h2, hsq_le, hmul, hring]

/-- Convergent Khintchine-type finiteness for smooth rational logarithmic singularities: if
`IsSmoothLogSingularity f c₁ c₂ x₁` and `∑_{k=0}^∞ 1 / ψ(k + 1) < ∞`, then there exists `c > 0`
(independent of `α`) such that for Lebesgue-almost every `α ∈ [0, 1)` the exceedance set
`{N ≥ 1 | log N · (ψ(log N) + c · log N · log(log N)) ≤ |S_N(f, α, q)|}` is finite. -/
theorem exists_const_ae_restrict_Ico_smoothLog_finite {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ}
    (hf : IsSmoothLogSingularity f c₁ c₂ x₁) (q : ℚ) {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_pos : ∀ x : ℝ, 0 < x → 0 < ψ x) (hψ_sum : Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∃ c > (0 : ℝ), ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      {N : ℕ | 1 ≤ N ∧
        Real.log (N : ℝ) * (ψ (Real.log (N : ℝ)) +
          c * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
          |periodicBirkhoffSum f α (q : ℝ) N|}.Finite := by
  by_cases hc : c₁ = 0 ∧ c₂ = 0
  · obtain ⟨t, ht_per, ht_bv, _, hdecomp⟩ := hf.exists_eq_asymLog_add_symLog_add_bv
    obtain ⟨C₀, hC₀_pos, hae_bv⟩ := exists_const_ae_restrict_Ico_bv_periodic_eventually_le
      ht_per ht_bv
    refine ⟨C₀ + 1, by positivity, ?_⟩
    filter_upwards [hae_bv] with α ⟨N₀, hN₀⟩
    refine (Set.finite_lt_nat (max N₀ 3)).subset fun N ⟨_, hle⟩ ↦ ?_
    rw [Set.mem_ofPred_eq]; by_contra hnot
    have hN_ge : max N₀ 3 ≤ N := not_lt.mp hnot
    have hN3 : 3 ≤ N := (le_max_right N₀ 3).trans hN_ge
    have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hll := log_log_pos_of_three_le hN3
    have hψ_nn := (hψ_pos _ hl).le
    have hbig : |periodicBirkhoffSum f α (q : ℝ) N| ≤
        C₀ * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) :=
      (show f = t from funext fun x ↦ by rw [hdecomp x, hc.1, hc.2]; ring) ▸ hN₀ (q : ℝ) N hN_ge
    have hpow : 0 < (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by positivity
    nlinarith [show Real.log (N : ℝ) * (ψ (Real.log (N : ℝ)) +
        (C₀ + 1) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) =
      Real.log (N : ℝ) * ψ (Real.log (N : ℝ)) +
        C₀ * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) +
        (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) by ring]
  · have hc_ne : c₁ ≠ 0 ∨ c₂ ≠ 0 := by tauto
    let fq : ℝ → ℝ := fun x ↦ f (x + (q : ℝ))
    have hfq : IsSmoothLogSingularity fq c₁ c₂ (x₁ - q) := hf.translate_rat q
    obtain ⟨C_f, hCf_pos, hdk⟩ := denjoyKoksma_singularity_log_observable hfq hc_ne
    obtain ⟨C_b, hCb_pos, hball⟩ := hfq.exists_sSup_and_abs_integral_modOneBall_le
    let γ : ℝ := GenContFract.khintchineLevyConst
    have hγ_gt1 : 1 < γ := GenContFract.one_lt_khintchineLevyConst
    let s : ℕ := (x₁ - q).den
    let B_s : ℝ := C_b * (2 * γ * (2 * (s : ℝ) + 4) + 2)
    let M_c : ℝ := C_f * (B_s + 1) * 4 + 1
    let c : ℝ := 16 * (M_c * (2 / Real.log 2 + 1) + B_s + 2) + 1
    refine ⟨c, by positivity, ?_⟩
    have hrescaled_sum :
        Summable (fun k : ℕ ↦ 1 / (M_c⁻¹ * ψ ((1 / 8 : ℝ) * ((k + 1 : ℕ) : ℝ)))) :=
      (summable_inv_comp_mul_of_monotone (C₁ := M_c⁻¹) (C₂ := (1 / 8 : ℝ)) hψ_mono hψ_pos hψ_sum
        (inv_pos.mpr (by positivity)) (by norm_num)).congr fun k ↦ by
          rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
    have hrescaled_pos : ∀ k : ℕ, 1 ≤ k → 0 < M_c⁻¹ * ψ ((1 / 8 : ℝ) * (k : ℝ)) := fun k _ ↦
      mul_pos (inv_pos.mpr (by positivity)) (hψ_pos _ (by positivity))
    filter_upwards [ae_restrict_Ico_typical_cf_logMain,
      ae_restrict_Ico_finite_mod_cfPartQuotNat_gt hrescaled_pos hrescaled_sum 1 1 0 0]
      with α ⟨_, hα_irr, hkl, hdv, _⟩ hfin_a
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
      (hkl.eventually (Ioo_mem_nhds (by linarith : γ / 2 < γ) (by linarith : γ < 2 * γ)))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hdv.eventually (gt_mem_nhds one_lt_two))
    obtain ⟨K₃, hK₃⟩ := hfin_a.bddAbove
    let K_cut : ℕ := max (max K₁ K₂) (max K₃ 32) + 2 * s + 4
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    let A_small : ℕ := (Finset.Icc 1 K₃).sup (cfPartQuotNat α) + 1
    let N_cut : ℕ := max (max (convDen α K_cut) (Nat.ceil (Real.exp ((A_small : ℝ) * M_c)) + 1)) 3
    refine (Set.finite_lt_nat N_cut).subset fun N ⟨_, hle⟩ ↦ ?_
    rw [Set.mem_ofPred_eq]; by_contra hnot
    have hN_ge : N_cut ≤ N := not_lt.mp hnot
    have hN3 : 3 ≤ N := (le_max_right _ 3).trans hN_ge
    have hq_cut_le_N : convDen α K_cut ≤ N :=
      ((le_max_left _ _).trans (le_max_left _ 3)).trans hN_ge
    have hN_exp : (A_small : ℝ) * M_c < Real.log (N : ℝ) := by
      have hceil : Nat.ceil (Real.exp ((A_small : ℝ) * M_c)) + 1 ≤ N :=
        ((le_max_right _ _).trans (le_max_left _ 3)).trans hN_ge
      have : (Nat.ceil (Real.exp ((A_small : ℝ) * M_c)) : ℝ) < (N : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (Real.exp ((A_small : ℝ) * M_c)) < N)
      have hexp : Real.exp ((A_small : ℝ) * M_c) < (N : ℝ) := by
        linarith [Nat.le_ceil (Real.exp ((A_small : ℝ) * M_c))]
      exact (Real.log_exp _).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hexp)
    let K : ℕ := cfScaleIndex α N
    obtain ⟨hK1_le, hqKm1_le, hN_lt_qK⟩ := cfScaleIndex_spec hα_irr (by omega : 1 ≤ N)
    have hK_ge : K_cut < K := by
      by_contra hnotK; push Not at hnotK
      have hL : (K_cut : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα_irr]; exact le_top
      have := convDen_mono_of_le_cfLength hnotK hL; linarith
    have hK_ge32 : 32 ≤ K := by dsimp only [K_cut] at hK_ge; omega
    obtain ⟨r, hr0, hr14, havoid, hsup_K, hint_N_le⟩ :=
      smoothLog_cutoff_scale_bounds hα_irr fq hCb_pos hball
        (by dsimp only [K_cut] at hK_ge; omega) hN_lt_qK
        (hK₁ (K + 2 * s + 1) (by dsimp only [K_cut] at hK_ge; omega)).2
    have hdk_N := hdk hα_irr hN_lt_qK hr0 hr14 havoid
    obtain ⟨_, hK_le_4logN, _, hllN_ge1_fn⟩ := scale_log_bounds hα_irr (by omega : 16 ≤ K)
      hqKm1_le (hK₁ (K - 1) (by dsimp only [K_cut] at hK_ge; omega)).1
    have hllN_ge1 : (1 : ℝ) ≤ Real.log (Real.log (N : ℝ)) := hllN_ge1_fn hK_ge32
    obtain ⟨K₀, hK₀_mem, _, htrim_eq⟩ :=
      GenContFract.exists_mem_Icc_trimmedPartQuotSum_eq_sum_erase α hK1_le
    obtain ⟨hK₀1, hK₀K⟩ := Finset.mem_Icc.mp hK₀_mem
    have hdigit_le : ∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ) ≤
        (cfPartQuotNat α K₀ : ℝ) + (GenContFract.trimmedPartQuotSum α K : ℝ) := by
      have hKL : (K : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα_irr]; exact le_top
      have hle_sum : ∑ ℓ ∈ Finset.range K, ostrowskiDigit α N ℓ ≤
          ∑ i ∈ Finset.Icc 1 K, cfPartQuotNat α i :=
        (Finset.sum_le_sum fun ℓ hℓ ↦
          (isOstrowskiAdmissible_ostrowskiDigit hKL hN_lt_qK).2.1 ℓ
            (Finset.mem_range.mp hℓ)).trans_eq <|
        Finset.sum_bij (fun ℓ _ ↦ ℓ + 1)
          (fun ℓ hℓ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hℓ⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
            by rw [Finset.mem_Icc] at hi; omega⟩) (fun _ _ ↦ rfl)
      have hnat : ∑ i ∈ Finset.Icc 1 K, cfPartQuotNat α i =
          cfPartQuotNat α K₀ + GenContFract.trimmedPartQuotSum α K := by
        rw [htrim_eq, add_comm, Finset.sum_erase_add _ _ hK₀_mem]
      exact_mod_cast hle_sum.trans_eq hnat
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have haK₀_bound : M_c * (cfPartQuotNat α K₀ : ℝ) ≤ ψ (Real.log (N : ℝ)) + Real.log (N : ℝ) := by
      by_cases hK₀_le : K₀ ≤ K₃
      · have hle_sup : (cfPartQuotNat α K₀ : ℝ) ≤ (A_small : ℝ) := by
          exact_mod_cast (Finset.le_sup (Finset.mem_Icc.mpr ⟨hK₀1, hK₀_le⟩)).trans (Nat.le_succ _)
        have hm := mul_le_mul_of_nonneg_left hle_sup (by positivity : 0 ≤ M_c)
        have hψ_nn := (hψ_pos _ hlogN_pos).le
        linarith only [hm, hN_exp, hψ_nn]
      · have ha_le : (cfPartQuotNat α K₀ : ℝ) ≤ M_c⁻¹ * ψ ((1 / 8 : ℝ) * (K₀ : ℝ)) := by
          by_contra hgt; push Not at hgt
          have := hK₃ ⟨hK₀1, Nat.mod_one _, Nat.mod_one _, hgt⟩; omega
        have hψ_le : ψ ((1 / 8 : ℝ) * (K₀ : ℝ)) ≤ ψ (Real.log (N : ℝ)) :=
          hψ_mono (by
            have hK₀R : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK₀K
            linarith only [hK₀R, hK_le_4logN, hlogN_pos])
        have hm := mul_le_mul_of_nonneg_left (ha_le.trans (mul_le_mul_of_nonneg_left hψ_le
          (inv_pos.mpr (by positivity)).le)) (by positivity : 0 ≤ M_c)
        have hcancel : M_c * (M_c⁻¹ * ψ (Real.log (N : ℝ))) = ψ (Real.log (N : ℝ)) := by
          field_simp [(by positivity : M_c ≠ 0)]
        linarith only [hm, hcancel, hlogN_pos]
    have htrim_le : (GenContFract.trimmedPartQuotSum α K : ℝ) ≤
        (2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ) := by
      have hdvK := hK₂ K (by dsimp only [K_cut] at hK_ge; omega)
      have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
      have hlt := (div_lt_iff₀ (by positivity :
        0 < (K : ℝ) * Real.log (K : ℝ) / Real.log 2)).mp hdvK
      have hring : 2 * ((K : ℝ) * Real.log (K : ℝ) / Real.log 2) =
          (2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ) := by ring
      linarith only [hlt, hring]
    have hK32R : (32 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge32
    have hK_le_sq : (K : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
      have hL8 : (8 : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hK32R, hK_le_4logN]
      nlinarith [show (Real.log (N : ℝ)) ^ 2 = Real.log (N : ℝ) * Real.log (N : ℝ) by ring]
    have hlogK_le_4llN : Real.log (K : ℝ) ≤ 4 * Real.log (Real.log (N : ℝ)) := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (K : ℝ)) hK_le_sq
      rw [Real.log_pow, Nat.cast_two] at h; linarith only [h, hllN_ge1]
    have hS_term : C_f * sSup ((fun x ↦ |fq x|) ''
          (Set.Ico (0 : ℝ) 1 \ modOneBall ((x₁ - q : ℚ) : ℝ) r)) *
          (∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ)) ≤
        M_c * Real.log (N : ℝ) *
          ((cfPartQuotNat α K₀ : ℝ) + (2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ)) := by
      have hcoef : C_f * sSup ((fun x ↦ |fq x|) ''
            (Set.Ico (0 : ℝ) 1 \ modOneBall ((x₁ - q : ℚ) : ℝ) r)) ≤
          M_c * Real.log (N : ℝ) :=
        (mul_le_mul_of_nonneg_left
          (le_trans (le_add_of_nonneg_right zero_le_one) hsup_K) hCf_pos.le).trans <| by
          dsimp only [M_c]
          have hm := mul_le_mul_of_nonneg_left hK_le_4logN (by positivity : 0 ≤ C_f * (B_s + 1))
          have hr1 : C_f * ((B_s + 1) * (K : ℝ)) = (C_f * (B_s + 1)) * (K : ℝ) := by ring
          have hr2 : (C_f * (B_s + 1)) * (4 * Real.log (N : ℝ)) =
              (C_f * (B_s + 1) * 4) * Real.log (N : ℝ) := by ring
          linarith only [hm, hr1, hr2, hlogN_pos]
      exact mul_le_mul hcoef (hdigit_le.trans (add_le_add_right htrim_le (cfPartQuotNat α K₀ : ℝ)))
        (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
    have hterm1 : M_c * Real.log (N : ℝ) * (cfPartQuotNat α K₀ : ℝ) ≤
        Real.log (N : ℝ) * (ψ (Real.log (N : ℝ)) + Real.log (N : ℝ)) := by
      rw [show M_c * Real.log (N : ℝ) * (cfPartQuotNat α K₀ : ℝ) =
        Real.log (N : ℝ) * (M_c * (cfPartQuotNat α K₀ : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left haK₀_bound hlogN_pos.le
    have hKL : (K : ℝ) * Real.log (K : ℝ) ≤
        16 * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by
      have hm := mul_le_mul hK_le_4logN hlogK_le_4llN
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))) (by positivity)
      have hr : (4 * Real.log (N : ℝ)) * (4 * Real.log (Real.log (N : ℝ))) =
          16 * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by ring
      linarith only [hm, hr]
    have hK_bd : (K : ℝ) ≤ 4 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) :=
      (by linarith only [hK_le_sq, sq_nonneg (Real.log (N : ℝ))] :
        (K : ℝ) ≤ 4 * (Real.log (N : ℝ)) ^ 2).trans
        (le_mul_of_one_le_right (by positivity) hllN_ge1)
    have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hK32R, hK_le_4logN]
    have harith := smoothLog_final_arith_bound (ψ_val := ψ (Real.log (N : ℝ)))
      (by positivity : 0 < M_c) (by positivity : 0 ≤ B_s) hL1 hllN_ge1 hKL hK_bd
    rw [periodicBirkhoffSum_eq_translate_zero hf.1 α (q : ℝ) N] at hle
    have hsplit : M_c * Real.log (N : ℝ) *
        ((cfPartQuotNat α K₀ : ℝ) + (2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ)) =
      M_c * Real.log (N : ℝ) * (cfPartQuotNat α K₀ : ℝ) +
      M_c * Real.log (N : ℝ) * ((2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ)) := by ring
    change Real.log (N : ℝ) * (ψ (Real.log (N : ℝ)) +
      (16 * (M_c * (2 / Real.log 2 + 1) + B_s + 2) + 1) * Real.log (N : ℝ) *
        Real.log (Real.log (N : ℝ))) ≤ _ at hle
    change (N : ℝ) * |∫ x in modOneBall ((x₁ - q : ℚ) : ℝ) r, fq x| ≤ B_s * (K : ℝ) at hint_N_le
    linarith only [hle, hdk_N, hS_term, hsplit, hterm1, hint_N_le, harith]

/-- Convergent Khintchine-type finiteness specialized to asymmetric rational logarithmic
singularities. -/
theorem exists_const_ae_restrict_Ico_asymLog_finite {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ}
    (hf : IsAsymmetricLogSingularity f c₁ c₂ x₁) (q : ℚ) {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_pos : ∀ x : ℝ, 0 < x → 0 < ψ x) (hψ_sum : Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∃ c > (0 : ℝ), ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      {N : ℕ | 1 ≤ N ∧ Real.log (N : ℝ) * (ψ (Real.log (N : ℝ)) +
          c * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
        |periodicBirkhoffSum f α (q : ℝ) N|}.Finite :=
  exists_const_ae_restrict_Ico_smoothLog_finite hf.1 q hψ_mono hψ_pos hψ_sum

end Theorem3iConvergent

/-! ### 2. Remark 1.3 Bullet 1: Mixed Asymmetric, Symmetric, and Piecewise Smooth Observables -/

section Remark13Mixed

private lemma isPiecewiseSmoothRatDisc_periodic {f : ℝ → ℝ} (hf : IsPiecewiseSmoothRatDisc f) :
    Function.Periodic f 1 := by
  obtain ⟨_, _, _, h⟩ := hf
  exact h.1

private lemma integrableOn_sum_fin {m : ℕ} (g : Fin m → ℝ → ℝ)
    (hg_int : ∀ j : Fin m, IntegrableOn (g j) (Set.Ico (0 : ℝ) 1)) :
    IntegrableOn (fun x ↦ ∑ j : Fin m, g j x) (Set.Ico (0 : ℝ) 1) := by
  rw [show (fun x ↦ ∑ j : Fin m, g j x) = ∑ j : Fin m, g j by ext x; simp]
  exact Finset.sum_induction g (fun h ↦ IntegrableOn h (Set.Ico (0 : ℝ) 1))
    (fun _ _ ha hb ↦ ha.add hb) (integrableOn_const (hs := measure_Ico_lt_top.ne))
    (fun j _ ↦ hg_int j)

private lemma periodicBirkhoffSum_sum_fin {m : ℕ} (g : Fin m → ℝ → ℝ)
    (hg_int : ∀ j : Fin m, IntegrableOn (g j) (Set.Ico (0 : ℝ) 1)) (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum (fun x ↦ ∑ j : Fin m, g j x) α q N =
      ∑ j : Fin m, periodicBirkhoffSum (g j) α q N := by
  induction m with
  | zero => simp [periodicBirkhoffSum_def]
  | succ m ih =>
    rw [show (fun x ↦ ∑ j : Fin (m + 1), g j x) =
        fun x ↦ (∑ j : Fin m, g j.castSucc x) + g (Fin.last m) x by
          ext x; exact Fin.sum_univ_castSucc (fun j ↦ g j x),
      periodicBirkhoffSum_add_fun (f := fun x ↦ ∑ j : Fin m, g j.castSucc x)
        (g := g (Fin.last m)) (integrableOn_sum_fin _ fun j ↦ hg_int j.castSucc)
        (hg_int (Fin.last m)),
      ih (fun j ↦ g j.castSucc) (fun j ↦ hg_int j.castSucc),
      ← Fin.sum_univ_castSucc (fun j ↦ periodicBirkhoffSum (g j) α q N)]

private lemma boundedVariationOn_zero_logConv (S : Set ℝ) :
    BoundedVariationOn (fun _ : ℝ ↦ (0 : ℝ)) S := by
  have h0 : eVariationOn (fun _ : ℝ ↦ (0 : ℝ)) S = 0 :=
    (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ by simp
  rw [BoundedVariationOn, h0]; exact ENNReal.zero_ne_top

private lemma boundedVariationOn_sum_fin_logConv {ι : Type*} (s : Finset ι)
    {F : ι → ℝ → ℝ} {S : Set ℝ} (hF : ∀ i ∈ s, BoundedVariationOn (F i) S) :
    BoundedVariationOn (fun t ↦ ∑ i ∈ s, F i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundedVariationOn_zero_logConv S
  | @insert i s hi ih =>
    have hsum : (fun t ↦ ∑ j ∈ insert i s, F j t) = F i + (fun t ↦ ∑ j ∈ s, F j t) := by
      ext t; simp [Finset.sum_insert hi]
    rw [hsum]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- **Remark 1.3(1), divergent case** (`main.tex` lines 220–223): unconditional upper natural
density `1` on both exceedance sets for `f₁ + ∑_{j} f₂_j + f₃`, where `f₁` has an asymmetric
rational logarithmic singularity, each `f₂_j` has a symmetric rational logarithmic singularity,
and `f₃` is piecewise smooth with finitely many rational discontinuities, for every monotone
positive `ψ : ℝ → ℝ` with `¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))`. -/
theorem ae_restrict_Ico_sum_asym_sym_ratDisc_upperNaturalDensity_eq_one
    {f₁ f₃ : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ} {m : ℕ} {f₂ : Fin m → ℝ → ℝ}
    {d₁ d₂ : Fin m → ℝ} {y : Fin m → ℚ} (hf₁ : IsAsymmetricLogSingularity f₁ c₁ c₂ x₁)
    (hf₂ : ∀ j : Fin m, IsSymmetricLogSingularity (f₂ j) (d₁ j) (d₂ j) (y j))
    (hf₃ : IsPiecewiseSmoothRatDisc f₃) (q : ℚ) {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_pos : ∀ x : ℝ, 0 < x → 0 < ψ x) (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity (birkhoffPosGeSet (fun x ↦ f₁ x + (∑ j : Fin m, f₂ j x) + f₃ x)
        α (q : ℝ) (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ)))) = 1 ∧
      upperNaturalDensity (birkhoffNegLeSet (fun x ↦ f₁ x + (∑ j : Fin m, f₂ j x) + f₃ x)
        α (q : ℝ) (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ)))) = 1 := by
  let F_tot : ℝ → ℝ := fun x ↦ f₁ x + (∑ j : Fin m, f₂ j x) + f₃ x
  have hF_per : Function.Periodic F_tot 1 := fun x ↦ by
    dsimp only [F_tot]
    rw [hf₁.1.1 x, Finset.sum_congr rfl fun j _ ↦ (hf₂ j).1.1 x,
      isPiecewiseSmoothRatDisc_periodic hf₃ x]
  let Fq : ℝ → ℝ := fun x ↦ F_tot (x + (q : ℝ))
  obtain ⟨t₁, ht₁_per, ht₁_bv, _, ht₁_eq⟩ :=
    (hf₁.translate_rat q).1.exists_eq_asymLog_add_symLog_add_bv
  have hex₂ : ∀ j : Fin m, ∃ t₂ : ℝ → ℝ, Function.Periodic t₂ 1 ∧
      BoundedVariationOn t₂ (Set.Ico (0 : ℝ) 1) ∧
      ∀ x : ℝ, f₂ j (x + (q : ℝ)) =
        d₁ j * symLogKernel (x - ((y j - q : ℚ) : ℝ)) + t₂ x := fun j ↦ by
    obtain ⟨t₂, hper, hbv, _, heq⟩ :=
      ((hf₂ j).translate_rat q).1.exists_eq_asymLog_add_symLog_add_bv
    exact ⟨t₂, hper, hbv, fun x ↦ by rw [heq x, (hf₂ j).2.1, zero_mul, zero_add]⟩
  choose t₂ ht₂_per ht₂_bv ht₂_eq using hex₂
  let w_sym : Fin (m + 1) → ℝ := Fin.cons c₁ d₁
  let y_sym : Fin (m + 1) → ℚ := Fin.cons (x₁ - q) (fun j ↦ y j - q)
  let h_bv : ℝ → ℝ := fun x ↦ t₁ x + (∑ j : Fin m, t₂ j x) + f₃ (x + (q : ℝ))
  have hbv_per : Function.Periodic h_bv 1 := fun x ↦ by
    dsimp only [h_bv]
    rw [ht₁_per x, Finset.sum_congr rfl fun j _ ↦ ht₂_per j x,
      show x + 1 + (q : ℝ) = (x + (q : ℝ)) + 1 by ring, isPiecewiseSmoothRatDisc_periodic hf₃]
  have hbv_Ico : BoundedVariationOn h_bv (Set.Ico (0 : ℝ) 1) := by
    have h12 : BoundedVariationOn (t₁ + fun x ↦ ∑ j : Fin m, t₂ j x) (Set.Ico (0 : ℝ) 1) :=
      ht₁_bv.add (boundedVariationOn_sum_fin_logConv Finset.univ fun j _ ↦ ht₂_bv j)
    have h3 : BoundedVariationOn (fun x ↦ f₃ (x + (q : ℝ))) (Set.Ico (0 : ℝ) 1) :=
      boundedVariationOn_Ico_translate_of_periodic (isPiecewiseSmoothRatDisc_periodic hf₃)
        hf₃.boundedVariationOn_Ico (q : ℝ)
    exact h12.add h3
  have hFq_eq : ∀ x : ℝ, Fq x = c₂ * Real.log (Int.fract (x - ((x₁ - q : ℚ) : ℝ))) +
      (∑ i : Fin (m + 1), w_sym i * symLogKernel (x - (y_sym i : ℝ))) + h_bv x := fun x ↦ by
    dsimp only [Fq, F_tot, h_bv]
    rw [Fin.sum_univ_succ, ht₁_eq x]
    simp only [w_sym, y_sym, Fin.cons_zero, Fin.cons_succ]
    rw [show (∑ j : Fin m, f₂ j (x + (q : ℝ))) =
        (∑ j : Fin m, d₁ j * symLogKernel (x - ((y j - q : ℚ) : ℝ))) +
          ∑ j : Fin m, t₂ j x by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ ht₂_eq j x]
    ring
  filter_upwards [ae_restrict_Ico_asymLog_add_symLogs_add_bv_eq_one_zero
      (x₁ - q) hf₁.2 w_sym y_sym hbv_per hbv_Ico hFq_eq hψ_mono hψ_pos hψ_div]
    with α ⟨hpos, hneg⟩
  have hset_pos : birkhoffPosGeSet F_tot α (q : ℝ)
        (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ))) =
      birkhoffPosGeSet Fq α 0
        (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ))) := by
    ext N
    change (1 ≤ N ∧ _ ≤ periodicBirkhoffSum F_tot α (q : ℝ) N) ↔
      (1 ≤ N ∧ _ ≤ periodicBirkhoffSum Fq α 0 N)
    rw [periodicBirkhoffSum_eq_translate_zero hF_per α (q : ℝ) N]
  have hset_neg : birkhoffNegLeSet F_tot α (q : ℝ)
        (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ))) =
      birkhoffNegLeSet Fq α 0
        (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ))) := by
    ext N
    change (1 ≤ N ∧ periodicBirkhoffSum F_tot α (q : ℝ) N ≤ -_) ↔
      (1 ≤ N ∧ periodicBirkhoffSum Fq α 0 N ≤ -_)
    rw [periodicBirkhoffSum_eq_translate_zero hF_per α (q : ℝ) N]
  rw [hset_pos, hset_neg]
  exact ⟨hpos, hneg⟩

/-- Specialization of `ae_restrict_Ico_sum_asym_sym_ratDisc_upperNaturalDensity_eq_one` when `ψ`
is monotone, positive on `(0, ∞)`, and eventually bounded by a constant multiple of
`iteratedLogBenchmark` (which automatically forces `∑ 1 / ψ(k + 1) = ∞`). -/
theorem ae_restrict_Ico_sum_asym_sym_ratDisc_upperNaturalDensity_eq_one_of_eventually_le
    {f₁ f₃ : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ} {m : ℕ} {f₂ : Fin m → ℝ → ℝ}
    {d₁ d₂ : Fin m → ℝ} {y : Fin m → ℚ} (hf₁ : IsAsymmetricLogSingularity f₁ c₁ c₂ x₁)
    (hf₂ : ∀ j : Fin m, IsSymmetricLogSingularity (f₂ j) (d₁ j) (d₂ j) (y j))
    (hf₃ : IsPiecewiseSmoothRatDisc f₃) (q : ℚ) {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_pos : ∀ x : ℝ, 0 < x → 0 < ψ x)
    (hψ_le : ∃ C > 0, ∀ᶠ x : ℝ in atTop, ψ x ≤ C * iteratedLogBenchmark x) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity (birkhoffPosGeSet (fun x ↦ f₁ x + (∑ j : Fin m, f₂ j x) + f₃ x)
        α (q : ℝ) (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ)))) = 1 ∧
      upperNaturalDensity (birkhoffNegLeSet (fun x ↦ f₁ x + (∑ j : Fin m, f₂ j x) + f₃ x)
        α (q : ℝ) (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ)))) = 1 := by
  obtain ⟨φ, _, hψφ, hφ_pos, hφ_div, _⟩ :=
    exists_super_klogk_majorant_of_eventually_le hψ_mono hψ_le
  have hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)) := fun hs ↦ hφ_div <|
    Summable.of_nonneg_of_le (fun k ↦ (one_div_pos.mpr (hφ_pos _ (by positivity))).le)
      (fun k ↦ one_div_le_one_div_of_le (hψ_pos _ (by positivity)) (hψφ _ (by positivity))) hs
  exact ae_restrict_Ico_sum_asym_sym_ratDisc_upperNaturalDensity_eq_one hf₁ hf₂ hf₃ q
    hψ_mono hψ_pos hψ_div

/-- Convergent Khintchine-type finiteness for `f₁ + ∑_{j} f₂_j + f₃`: when
`∑_{k=0}^∞ 1 / ψ(k + 1) < ∞`, there exists `c > 0` (independent of `α`) such that for almost every
`α ∈ [0, 1)` the exceedance set for `f₁ + ∑_{j} f₂_j + f₃` is finite. -/
theorem exists_const_ae_restrict_Ico_sum_asym_sym_ratDisc_finite
    {f₁ f₃ : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ} {m : ℕ} {f₂ : Fin m → ℝ → ℝ}
    {d₁ d₂ : Fin m → ℝ} {y : Fin m → ℚ} (hf₁ : IsAsymmetricLogSingularity f₁ c₁ c₂ x₁)
    (hf₂ : ∀ j : Fin m, IsSymmetricLogSingularity (f₂ j) (d₁ j) (d₂ j) (y j))
    (hf₃ : IsPiecewiseSmoothRatDisc f₃) (q : ℚ) {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_pos : ∀ x : ℝ, 0 < x → 0 < ψ x) (hψ_sum : Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∃ c > (0 : ℝ), ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      {N : ℕ | 1 ≤ N ∧
        Real.log (N : ℝ) * (ψ (Real.log (N : ℝ)) +
          c * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
          |periodicBirkhoffSum (fun x ↦ f₁ x + (∑ j : Fin m, f₂ j x) + f₃ x) α (q : ℝ) N|}.Finite :=
  by
  let w : ℝ := ((m : ℝ) + 2)⁻¹
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  let ψ_s : ℝ → ℝ := fun x ↦ w * ψ x
  have hψs_mono : Monotone ψ_s := fun _ _ h ↦ mul_le_mul_of_nonneg_left (hψ_mono h) hw_pos.le
  have hψs_pos : ∀ x : ℝ, 0 < x → 0 < ψ_s x := fun x hx ↦ mul_pos hw_pos (hψ_pos x hx)
  have hψs_sum : Summable (fun k : ℕ ↦ 1 / ψ_s (k + 1)) :=
    (hψ_sum.mul_left ((m : ℝ) + 2)).congr fun k ↦ by
      dsimp only [ψ_s, w]; field_simp [(by positivity : (m : ℝ) + 2 ≠ 0)]
  obtain ⟨c_asym, hc_asym_pos, hae_asym⟩ :=
    exists_const_ae_restrict_Ico_asymLog_finite hf₁ q hψs_mono hψs_pos hψs_sum
  have hex_sym : ∀ j : Fin m, ∃ cj > (0 : ℝ), ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      {N : ℕ | 1 ≤ N ∧
        Real.log (N : ℝ) * (ψ_s (Real.log (N : ℝ)) +
          cj * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
          |periodicBirkhoffSum (f₂ j) α (q : ℝ) N|}.Finite := fun j ↦
    exists_const_ae_restrict_Ico_smoothLog_finite (hf₂ j).1 q hψs_mono hψs_pos hψs_sum
  choose c_sym hc_sym_pos hae_sym using hex_sym
  obtain ⟨C₃, hC₃_pos, hae_bv⟩ := exists_const_ae_restrict_Ico_bv_periodic_eventually_le
    (isPiecewiseSmoothRatDisc_periodic hf₃) hf₃.boundedVariationOn_Ico
  have hae_sym_all : ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), ∀ j : Fin m,
      {N : ℕ | 1 ≤ N ∧
        Real.log (N : ℝ) * (ψ_s (Real.log (N : ℝ)) +
          c_sym j * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
          |periodicBirkhoffSum (f₂ j) α (q : ℝ) N|}.Finite := ae_all_iff.mpr hae_sym
  let c : ℝ := c_asym + (∑ j : Fin m, c_sym j) + C₃
  refine ⟨c, by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (hc_sym_pos j).le], ?_⟩
  filter_upwards [hae_asym, hae_sym_all, hae_bv] with α hfin₁ hfin₂ ⟨N₀, hN₀⟩
  obtain ⟨N₁, hN₁⟩ := hfin₁.bddAbove
  choose N₂ hN₂ using fun j ↦ (hfin₂ j).bddAbove
  let N_sup : ℕ := Finset.univ.sup N₂
  let N_cut : ℕ := max (max N₀ (N₁ + 1)) (max (N_sup + 1) 3)
  refine (Set.finite_lt_nat N_cut).subset fun N ⟨hN1, hle⟩ ↦ ?_
  rw [Set.mem_ofPred_eq]; by_contra hnot
  have hN_ge : N_cut ≤ N := not_lt.mp hnot
  have hN3 : 3 ≤ N := ((le_max_right _ 3).trans (le_max_right _ _)).trans hN_ge
  have hN_ge_N₀ : max N₀ 3 ≤ N := max_le
    (((le_max_left N₀ _).trans (le_max_left _ _)).trans hN_ge) hN3
  have hf₁_lt : |periodicBirkhoffSum f₁ α (q : ℝ) N| <
      Real.log (N : ℝ) * (ψ_s (Real.log (N : ℝ)) +
        c_asym * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
    by_contra hge
    have := hN₁ ⟨hN1, not_lt.mp hge⟩
    have := ((le_max_right N₀ (N₁ + 1)).trans (le_max_left _ _)).trans hN_ge
    omega
  have hf₂_le : ∀ j : Fin m, |periodicBirkhoffSum (f₂ j) α (q : ℝ) N| ≤
      Real.log (N : ℝ) * (ψ_s (Real.log (N : ℝ)) +
        c_sym j * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := fun j ↦ by
    by_contra hgt; push Not at hgt
    have := hN₂ j ⟨hN1, hgt.le⟩
    have hle_sup : N₂ j ≤ N_sup := Finset.le_sup (Finset.mem_univ j)
    have := ((le_max_left (N_sup + 1) 3).trans (le_max_right _ _)).trans hN_ge
    omega
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hψs_val_pos : 0 < Real.log (N : ℝ) * ψ_s (Real.log (N : ℝ)) :=
    mul_pos hl (hψs_pos _ hl)
  have hf₃_le : |periodicBirkhoffSum f₃ α (q : ℝ) N| ≤
      Real.log (N : ℝ) * (ψ_s (Real.log (N : ℝ)) +
        C₃ * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
    have hbv := hN₀ (q : ℝ) N hN_ge_N₀
    have hr : Real.log (N : ℝ) * (ψ_s (Real.log (N : ℝ)) +
        C₃ * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) =
      Real.log (N : ℝ) * ψ_s (Real.log (N : ℝ)) +
        C₃ * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by ring
    linarith only [hbv, hr, hψs_val_pos]
  have hsum₂_le : |∑ j : Fin m, periodicBirkhoffSum (f₂ j) α (q : ℝ) N| ≤
      Real.log (N : ℝ) * ((m : ℝ) * ψ_s (Real.log (N : ℝ)) +
        (∑ j : Fin m, c_sym j) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hf₂_le j).trans_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  have hS_eq : periodicBirkhoffSum (fun x ↦ f₁ x + (∑ j : Fin m, f₂ j x) + f₃ x) α (q : ℝ) N =
      periodicBirkhoffSum f₁ α (q : ℝ) N +
        (∑ j : Fin m, periodicBirkhoffSum (f₂ j) α (q : ℝ) N) +
        periodicBirkhoffSum f₃ α (q : ℝ) N := by
    rw [periodicBirkhoffSum_add_fun (f := fun x ↦ f₁ x + ∑ j : Fin m, f₂ j x) (g := f₃)
        (hf₁.1.2.1.add (integrableOn_sum_fin f₂ fun j ↦ (hf₂ j).1.2.1)) hf₃.integrableOn_Ico,
      periodicBirkhoffSum_add_fun (f := f₁) (g := fun x ↦ ∑ j : Fin m, f₂ j x)
        hf₁.1.2.1 (integrableOn_sum_fin f₂ fun j ↦ (hf₂ j).1.2.1),
      periodicBirkhoffSum_sum_fin f₂ (fun j ↦ (hf₂ j).1.2.1)]
  have htri : |periodicBirkhoffSum f₁ α (q : ℝ) N +
        (∑ j : Fin m, periodicBirkhoffSum (f₂ j) α (q : ℝ) N) +
        periodicBirkhoffSum f₃ α (q : ℝ) N| ≤
      |periodicBirkhoffSum f₁ α (q : ℝ) N| +
        |∑ j : Fin m, periodicBirkhoffSum (f₂ j) α (q : ℝ) N| +
        |periodicBirkhoffSum f₃ α (q : ℝ) N| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [hS_eq] at hle
  have hw_sum : ((m : ℝ) + 2) * ψ_s (Real.log (N : ℝ)) = ψ (Real.log (N : ℝ)) := by
    dsimp only [ψ_s, w]; field_simp [(by positivity : (m : ℝ) + 2 ≠ 0)]
  have hcomb : Real.log (N : ℝ) * (ψ_s (Real.log (N : ℝ)) +
        c_asym * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) +
      Real.log (N : ℝ) * ((m : ℝ) * ψ_s (Real.log (N : ℝ)) +
        (∑ j : Fin m, c_sym j) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) +
      Real.log (N : ℝ) * (ψ_s (Real.log (N : ℝ)) +
        C₃ * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) =
    Real.log (N : ℝ) * (((m : ℝ) + 2) * ψ_s (Real.log (N : ℝ)) +
      c * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
    dsimp only [c]; ring
  rw [hw_sum] at hcomb
  linarith only [hle, htri, hf₁_lt, hsum₂_le, hf₃_le, hcomb]

end Remark13Mixed

end Papers.arxiv_2303_15992
