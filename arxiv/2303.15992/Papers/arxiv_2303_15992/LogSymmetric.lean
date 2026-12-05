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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2303_15992.LogSymmetricMiddle

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import PaperLib.Algebra.GeneralisedGaussKuzmin.KhintchineLevy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Symmetric Logarithmic Singularities and Proof of Theorem 3(ii)

This module formalizes Subsection 4.3 (`\label{final_symm_log_estim}`) and the symmetric half of
Subsection 4.4 (`\label{logthm}`(ii)) of Frühwirth–Hauke (`arXiv:2303.15992`), combining the
preparatory clearance and three-part Ostrowski split (`LogSymmetricPrep`) with the middle-block
paired cancellation bound (`LogSymmetricMiddle`):

- **Symmetric logarithmic kernel almost-everywhere bound** (`ae_restrict_Ico_symLog_bigO`,
  `ae_restrict_Ico_symLog_rat_phase_bigO`, `ae_restrict_Ico_symLog_isBigO`): for every `q : ℚ`
  (and rational phase `p : ℚ`) and Lebesgue-almost every `α ∈ [0, 1)`,
  `|S_N(x ↦ log ‖x - q‖, α, p)| ≪ (log N)^2 log log N`.
- **General symmetric logarithmic singularity bound** (`ae_restrict_Ico_symLogSingularity_bigO`,
  `ae_restrict_Ico_symLogSingularity_isBigO`): for every `f` satisfying
  `IsSymmetricLogSingularity f c₁ c₂ x₁` and every rational shift `p : ℚ`,
  `|S_N(f, α, p)| ≪ (log N)^2 log log N` for Lebesgue-almost every `α ∈ [0, 1)`.

## Main declarations

- `ae_restrict_Ico_symLog_bigO`, `ae_restrict_Ico_symLog_rat_phase_bigO`,
  `ae_restrict_Ico_symLog_isBigO`
- `ae_restrict_Ico_symLogSingularity_bigO`, `ae_restrict_Ico_symLogSingularity_isBigO`

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - `\label{final_symm_log_estim}` (Subsection 4.3, lines 1085–1282):
    `ae_restrict_Ico_symLog_bigO`, `ae_restrict_Ico_symLog_rat_phase_bigO`,
    `ae_restrict_Ico_symLog_isBigO`.
  - `\label{logthm}`(ii) (Subsection 4.4, lines 212–214 & 1285–1294):
    `ae_restrict_Ico_symLogSingularity_bigO`, `ae_restrict_Ico_symLogSingularity_isBigO`.
-/

@[expose] public section

open Asymptotics Dynamics Finset Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2303_15992

/-! ### 4. Proof of Lemma 4.5 and Theorem 3(ii) -/

section Lemma45AndTheorem3ii

private lemma log_log_pos_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    0 < Real.log (Real.log (N : ℝ)) := by
  have h3 : Real.exp 1 < (N : ℝ) := by
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  exact Real.log_pos (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h3)

private lemma ae_restrict_Ico_typical_cf :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      α ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational α ∧
      Tendsto (fun k : ℕ ↦ Real.log (convDen α k : ℝ) / (k : ℝ)) atTop
        (𝓝 GenContFract.khintchineLevyConst) ∧
      Tendsto (fun K : ℕ ↦
          (GenContFract.trimmedPartQuotSum α K : ℝ) / ((K : ℝ) * Real.log K / Real.log 2))
        atTop (𝓝 1) ∧
      (∀ᶠ n : ℕ in atTop, cfPartQuotNat α n < n ^ 2) := by
  have hbb := GenContFract.borelBernstein_sq_witness.2.2
  have hrat : volume.restrict (Set.Ico (0 : ℝ) 1) (Set.range (Rat.cast : ℚ → ℝ)) = 0 := by
    rw [Measure.restrict_apply' measurableSet_Ico]
    exact measure_mono_null Set.inter_subset_left ((Set.countable_range _).measure_zero volume)
  have hirr : ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), Irrational α := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hrat
    obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hx; exact ⟨q, hq.symm⟩
  filter_upwards [ae_restrict_mem measurableSet_Ico, hirr,
    GenContFract.ae_restrict_Ico_tendsto_log_convDen_div,
    GenContFract.ae_restrict_Ico_tendsto_trimmedPartQuotSum_div, hbb]
    with α hα_Ico hα_irr hkl hdv hsq
  refine ⟨hα_Ico, hα_irr, hkl, hdv, ?_⟩
  filter_upwards [hsq, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  rwa [cfPartQuotNat_succ, Int.fract_eq_self.mpr hα_Ico, ← GenContFract.cfDigit_succ]

/-- Absorb a finite prefix `3 ≤ N < convDen α K_cut` into the big-O constant. -/
private lemma exists_bigO_from_cutoff {α : ℝ} (hα : Irrational α) (g : ℕ → ℝ) (K_cut : ℕ)
    {C_hi : ℝ} (hChi : 0 < C_hi)
    (hbig : ∀ N : ℕ, 3 ≤ N → K_cut ≤ cfScaleIndex α N →
      |g N| ≤ C_hi * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 3 ≤ N →
      |g N| ≤ C * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
  classical
  let N_fin : ℕ := convDen α K_cut
  let ratios : Finset ℝ := (Finset.Ico 3 N_fin).image fun N ↦
    |g N| / ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)))
  let C_fin : ℝ := if h : ratios.Nonempty then ratios.max' h else 0
  let C : ℝ := max C_hi (max C_fin 1)
  refine ⟨C, lt_of_lt_of_le hChi (le_max_left _ _), fun N hN3 ↦ ?_⟩
  have hll := log_log_pos_of_three_le hN3
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hden_pos : 0 < (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by positivity
  by_cases hK_ge : K_cut ≤ cfScaleIndex α N
  · have hmul := mul_le_mul_of_nonneg_right (le_max_left C_hi (max C_fin 1)) hden_pos.le
    linarith [hbig N hN3 hK_ge]
  · have hK_lt : cfScaleIndex α N < K_cut := not_le.mp hK_ge
    have hN_lt_fin : N < N_fin := by
      have hL : (K_cut : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα]; exact le_top
      exact (cfScaleIndex_spec hα (by omega : 1 ≤ N)).2.2.trans_le
        (convDen_mono_of_le_cfLength hK_lt.le hL)
    have hmem_r : |g N| / ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) ∈ ratios :=
      Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨hN3, hN_lt_fin⟩)
    have hle_fin : |g N| / ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) ≤ C := by
      have h1 : |g N| / ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) ≤ C_fin := by
        have hne : ratios.Nonempty := ⟨_, hmem_r⟩
        simp only [C_fin, hne, ↓reduceDIte]
        exact Finset.le_max' ratios _ hmem_r
      exact h1.trans ((le_max_left C_fin 1).trans (le_max_right _ _))
    linarith [(div_le_iff₀ hden_pos).mp hle_fin]

/-- Helper translating `K = cfScaleIndex α N ≥ 10` to `K ≤ 4 log N` and `1/2 ≤ log (log N)`
under the Khintchine–Lévy lower bound at `K - 1`. -/
private lemma scaleIndex_le_four_log_and_loglog {α : ℝ} (hα : Irrational α) {N K : ℕ}
    (hK10 : 10 ≤ K) (hqKm1 : convDen α (K - 1) ≤ N)
    (hkl_lo : GenContFract.khintchineLevyConst / 2 <
      Real.log (convDen α (K - 1) : ℝ) / ((K - 1 : ℕ) : ℝ)) :
    (K : ℝ) ≤ 4 * Real.log (N : ℝ) ∧
      (1 / 2 : ℝ) ≤ Real.log (Real.log (N : ℝ)) ∧
      Real.log (K : ℝ) ≤ 7 * Real.log (Real.log (N : ℝ)) := by
  have hKR : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK10
  have hγ : 1 < GenContFract.khintchineLevyConst := GenContFract.one_lt_khintchineLevyConst
  have hlogN_ge : (K : ℝ) / 4 ≤ Real.log (N : ℝ) := by
    have hpos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlo := (lt_div_iff₀ hpos).mp hkl_lo
    have hmono := Real.log_le_log (Nat.cast_pos.mpr (one_le_convDen hα _))
      (by exact_mod_cast hqKm1 : (convDen α (K - 1) : ℝ) ≤ (N : ℝ))
    have hKm1 : (K : ℝ) / 2 ≤ ((K - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    nlinarith
  have hloglogN_ge : (1 / 2 : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
    have hexp_half : Real.exp (1 / 2) ≤ 5 / 2 := by
      have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      have hlt : (Real.exp (1 / 2)) ^ 2 < (5 / 2 : ℝ) ^ 2 := by
        rw [hsq]; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.log (N : ℝ)) :=
          Real.log_le_log (Real.exp_pos _) (hexp_half.trans (by linarith))
  have hlogK_le : Real.log (K : ℝ) ≤ 7 * Real.log (Real.log (N : ℝ)) := by
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hlog4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc Real.log (K : ℝ) ≤ Real.log (4 * Real.log (N : ℝ)) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 4 + Real.log (Real.log (N : ℝ)) := Real.log_mul (by norm_num) hlogN_pos.ne'
      _ ≤ 7 * Real.log (Real.log (N : ℝ)) := by linarith
  exact ⟨by linarith, hloglogN_ge, hlogK_le⟩

/-- Borel–Bernstein polynomial bound on `cfPartQuotNat α K₀` and its logarithm for `1 ≤ K₀ ≤ K`
and `10 ≤ K`. -/
private lemma cfPartQuotNat_and_log_le {α : ℝ} (hα : Irrational α) {K₃ K K₀ : ℕ}
    (hK₀ : K₀ ∈ Finset.Icc 1 K) (hK10 : 10 ≤ K)
    (hK₃ : ∀ n : ℕ, K₃ ≤ n → cfPartQuotNat α n < n ^ 2) :
    let M_small : ℕ := (Finset.Icc 1 (max K₃ 2)).sup (cfPartQuotNat α) + 1
    (cfPartQuotNat α K₀ : ℝ) ≤ (M_small : ℝ) * (K : ℝ) ^ 2 ∧
      Real.log (8 * (cfPartQuotNat α K₀ : ℝ)) + 2 ≤
        (Real.log (8 * (M_small : ℝ)) + 4) * Real.log (K : ℝ) := by
  intro M_small
  obtain ⟨hK₀1, hK₀K⟩ := Finset.mem_Icc.mp hK₀
  have hKR : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK10
  have hK2_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hM1 : (1 : ℝ) ≤ (M_small : ℝ) := by exact_mod_cast (show 1 ≤ M_small by omega)
  have ha₀_le : (cfPartQuotNat α K₀ : ℝ) ≤ (M_small : ℝ) * (K : ℝ) ^ 2 := by
    by_cases hbig : K₃ ≤ K₀
    · have hle1 : (cfPartQuotNat α K₀ : ℝ) ≤ (K₀ : ℝ) ^ 2 := by exact_mod_cast (hK₃ K₀ hbig).le
      have hle2 : (K₀ : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by gcongr
      exact (hle1.trans hle2).trans (le_mul_of_one_le_left (by positivity) hM1)
    · have hsup : cfPartQuotNat α K₀ ≤ M_small :=
        (Finset.le_sup (f := cfPartQuotNat α) (Finset.mem_Icc.mpr ⟨hK₀1, by omega⟩)).trans
          (Nat.le_succ _)
      have hle1 : (cfPartQuotNat α K₀ : ℝ) ≤ (M_small : ℝ) := by exact_mod_cast hsup
      exact hle1.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hK2_ge1)
  refine ⟨ha₀_le, ?_⟩
  have hlogK_ge1 : 1 ≤ Real.log (K : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  have ha₀_pos : (0 : ℝ) < (cfPartQuotNat α K₀ : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK₀1
    exact_mod_cast one_le_cfPartQuotNat_succ hα k
  have h1 := Real.log_le_log (by positivity : 0 < 8 * (cfPartQuotNat α K₀ : ℝ))
    (by linarith : 8 * (cfPartQuotNat α K₀ : ℝ) ≤ 8 * (M_small : ℝ) * (K : ℝ) ^ 2)
  rw [Real.log_mul (by positivity : (8 * (M_small : ℝ)) ≠ 0) (by positivity), Real.log_pow] at h1
  push_cast at h1
  have hlog8M_nn : 0 ≤ Real.log (8 * (M_small : ℝ)) := Real.log_nonneg (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hlogK_ge1 hlog8M_nn
  linarith

private lemma exists_symLog_bigO_of_typical {α : ℝ} (hα : Irrational α)
    (hkl : Tendsto (fun k : ℕ ↦ Real.log (convDen α k : ℝ) / (k : ℝ)) atTop
      (𝓝 GenContFract.khintchineLevyConst))
    (hdv : Tendsto (fun K : ℕ ↦
        (GenContFract.trimmedPartQuotSum α K : ℝ) / ((K : ℝ) * Real.log K / Real.log 2))
      atTop (𝓝 1))
    (hsq : ∀ᶠ n : ℕ in atTop, cfPartQuotNat α n < n ^ 2) (q : ℚ) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 3 ≤ N →
      |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α 0 N| ≤
        C * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
  obtain ⟨C_q, hCq_pos, hdk⟩ := exists_abs_birkhoff_symLog_le_of_avoid q
  obtain ⟨C_mid, hCmid_pos, hmid⟩ := exists_abs_middle_block_centeredSymLog_le q
  let γ : ℝ := GenContFract.khintchineLevyConst
  have hγ_gt1 : 1 < γ := GenContFract.one_lt_khintchineLevyConst
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hkl.eventually (Ioo_mem_nhds (by linarith : γ / 2 < γ)
    (by linarith : γ < 2 * γ)))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hdv.eventually (gt_mem_nhds one_lt_two))
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp hsq
  let M_small : ℕ := ((Finset.Icc 1 (max K₃ 2)).sup (cfPartQuotNat α)) + 1
  let K_cut : ℕ := max (max K₁ K₂) (max K₃ 8) + 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let L_const : ℝ := 2 * γ * (2 + 2 * (q.den : ℝ)) + Real.log (4 * (q.den : ℝ)) + 3
  have hL_pos : 0 < L_const := by
    have hq1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.pos
    have hlog4q := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 4 * (q.den : ℝ))
    dsimp only [L_const]; positivity
  let C_asymp : ℝ :=
    (2 * C_q * L_const * (4 / Real.log 2 + 2)) +
      (4 * γ + 14 * (M_small : ℝ) + 4 * (M_small : ℝ) * (Real.log (8 * (M_small : ℝ)) + 4) +
        (4 + 2 * C_mid) * L_const)
  have hCasymp_pos : 0 < C_asymp := by
    have hM1 : (1 : ℝ) ≤ (M_small : ℝ) := by exact_mod_cast (show 1 ≤ M_small by omega)
    have hlog8M := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 8 * (M_small : ℝ))
    dsimp only [C_asymp]; positivity
  refine exists_bigO_from_cutoff hα _ K_cut (by positivity : 0 < 112 * C_asymp) ?_
  intro N hN3 hK_ge
  let K : ℕ := cfScaleIndex α N
  obtain ⟨hK1_le, hqKm1_le, hN_lt_qK⟩ := cfScaleIndex_spec hα (by omega : 1 ≤ N)
  have hK_ge10 : 10 ≤ K := by dsimp only [K, K_cut] at hK_ge ⊢; omega
  have hKR : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge10
  have hlogK_ge1 : 1 ≤ Real.log (K : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  obtain ⟨r₀, hr₀_pos, hr₀_qK, horb_r₀, hlogr₀_le⟩ :=
    exists_cutoff_radius_bounds hα q hN_lt_qK
  have hlogr₀_K : -Real.log r₀ + 3 ≤ L_const * (K : ℝ) := by
    have hkl_big := hK₁ (K + 2 * q.den + 1) (by dsimp only [K, K_cut] at hK_ge ⊢; omega)
    have hlog_qbig : Real.log (convDen α (K + 2 * q.den + 1) : ℝ) ≤
        2 * γ * ((K + 2 * q.den + 1 : ℕ) : ℝ) :=
      ((div_lt_iff₀ (by positivity : (0 : ℝ) < ((K + 2 * q.den + 1 : ℕ) : ℝ))).mp hkl_big.2).le
    have hqbig_ne : (convDen α (K + 2 * q.den + 1) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (one_le_convDen hα _)).ne'
    have hsplit : Real.log (4 * (q.den : ℝ) * (convDen α (K + 2 * q.den + 1) : ℝ)) =
        Real.log (4 * (q.den : ℝ)) + Real.log (convDen α (K + 2 * q.den + 1) : ℝ) :=
      Real.log_mul (by positivity) hqbig_ne
    have hidx_le : ((K + 2 * q.den + 1 : ℕ) : ℝ) ≤ (2 + 2 * (q.den : ℝ)) * (K : ℝ) := by
      have hqK_le : (q.den : ℝ) ≤ (q.den : ℝ) * (K : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
      push_cast; linarith
    have hlog4s_nn : 0 ≤ Real.log (4 * (q.den : ℝ)) := by
      have hq1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.pos
      exact Real.log_nonneg (by linarith)
    have hmul_γ := mul_le_mul_of_nonneg_left hidx_le (by positivity : 0 ≤ 2 * γ)
    have h1_le_K := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ (K : ℝ))
      (by positivity : 0 ≤ Real.log (4 * (q.den : ℝ)) + 3)
    dsimp only [L_const]; linarith
  have htrim_le : (GenContFract.trimmedPartQuotSum α K : ℝ) ≤
      (2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ) := by
    have hdvK := hK₂ K (by dsimp only [K, K_cut] at hK_ge ⊢; omega)
    have hlt :=
      (div_lt_iff₀ (by positivity : 0 < (K : ℝ) * Real.log (K : ℝ) / Real.log 2)).mp hdvK
    linarith [show 2 * ((K : ℝ) * Real.log (K : ℝ) / Real.log 2) =
      (2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ) by ring]
  obtain ⟨K₀, hK₀_mem, _, htrim_eq⟩ :=
    GenContFract.exists_mem_Icc_trimmedPartQuotSum_eq_sum_erase α hK1_le
  obtain ⟨hK₀1, hK₀K⟩ := Finset.mem_Icc.mp hK₀_mem
  obtain ⟨hN_decomp, hN'_lt, hN'_dig, hN''_lt, hN''_dig, _⟩ :=
    ostrowski_three_part_split hα hK₀_mem hN_lt_qK htrim_eq
  let N' : ℕ := ∑ ℓ ∈ Finset.Ico K₀ K, ostrowskiDigit α N ℓ * convDen α ℓ
  let b_top : ℕ := ostrowskiDigit α N (K₀ - 1)
  let q₀ : ℕ := convDen α (K₀ - 1)
  let N'' : ℕ := ∑ ℓ ∈ Finset.range (K₀ - 1), ostrowskiDigit α N ℓ * convDen α ℓ
  have hN_eq : N = N' + b_top * q₀ + N'' := hN_decomp
  have hS_split :
      periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α 0 N =
        periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α 0 N' +
        periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α ((N' : ℝ) * α) (b_top * q₀) +
        periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α
          (((N' + b_top * q₀ : ℕ) : ℝ) * α) N'' := by
    conv_lhs => rw [hN_eq]
    rw [periodicBirkhoffSum_add, periodicBirkhoffSum_add, zero_add, zero_add]
  have hfac1 : 0 ≤ C_q * (-Real.log r₀ + 3) := by
    have hqK1 : (1 : ℝ) ≤ (convDen α K : ℝ) := by exact_mod_cast one_le_convDen hα K
    have hr1 : r₀ ≤ 1 := hr₀_qK.trans (by
      have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
        (by linarith : 4 ≤ 4 * (convDen α K : ℝ))
      linarith)
    have hlog_nn : 0 ≤ -Real.log r₀ := neg_nonneg.mpr (Real.log_nonpos hr₀_pos.le hr1)
    positivity
  have hfac2 : 0 ≤ (2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ) + 1 := by positivity
  have hS_N' : |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α 0 N'| ≤
      C_q * (L_const * (K : ℝ)) * ((2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ) + 1) := by
    have hb := hdk hα hN'_lt hr₀_pos hr₀_qK fun n hn ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      rw [add_zero]; exact horb_r₀ n (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
    exact hb.trans ((mul_le_mul_of_nonneg_left (by linarith) hfac1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogr₀_K hCq_pos.le) hfac2))
  have hS_N'' : |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α
        (((N' + b_top * q₀ : ℕ) : ℝ) * α) N''| ≤
      C_q * (L_const * (K : ℝ)) * ((2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ) + 1) := by
    have hb := hdk hα hN''_lt hr₀_pos hr₀_qK fun n hn ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      have harg : (n : ℝ) * α + ((N' + b_top * q₀ : ℕ) : ℝ) * α - (q : ℝ) =
          ((n + (N' + b_top * q₀) : ℕ) : ℝ) * α - (q : ℝ) := by push_cast; ring
      rw [harg]; exact horb_r₀ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact hb.trans ((mul_le_mul_of_nonneg_left (by linarith) hfac1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogr₀_K hCq_pos.le) hfac2))
  have hKL : (K : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  have hS_mid : |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α ((N' : ℝ) * α)
        (b_top * q₀)| ≤
      2 * Real.log (q₀ : ℝ) + 14 * (cfPartQuotNat α K₀ : ℝ) +
        4 * (cfPartQuotNat α K₀ : ℝ) * (Real.log (8 * (cfPartQuotNat α K₀ : ℝ)) + 2) +
        4 * (-Real.log r₀ + 2) + 2 * C_mid * (-Real.log r₀ + 3) := by
    rw [periodicBirkhoffSum_symLog_eq_centered]
    exact hmid hα hK₀_mem hN_lt_qK hr₀_pos hr₀_qK horb_r₀
  obtain ⟨ha₀_le, hlog_8a⟩ := cfPartQuotNat_and_log_le hα hK₀_mem hK_ge10 hK₃
  have hlog_q0 : Real.log (q₀ : ℝ) ≤ 2 * γ * (K : ℝ) := by
    have hq0_le_qK : (q₀ : ℝ) ≤ (convDen α K : ℝ) := by
      exact_mod_cast convDen_mono_of_le_cfLength (by omega : K₀ - 1 ≤ K) hKL
    have hklK := hK₁ K (by dsimp only [K, K_cut] at hK_ge ⊢; omega)
    exact (Real.log_le_log (Nat.cast_pos.mpr (one_le_convDen hα _)) hq0_le_qK).trans
      ((div_lt_iff₀ (by positivity : (0 : ℝ) < (K : ℝ))).mp hklK.2).le
  have hK_le_K2logK : (K : ℝ) ≤ (K : ℝ) ^ 2 * Real.log (K : ℝ) := by
    have h1 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left (by positivity) (by linarith)
    exact h1.trans (le_mul_of_one_le_right (by positivity) hlogK_ge1)
  have hK2_le_K2logK : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * Real.log (K : ℝ) :=
    le_mul_of_one_le_right (by positivity) hlogK_ge1
  have hS_total_K : |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α 0 N| ≤
      C_asymp * (K : ℝ) ^ 2 * Real.log (K : ℝ) := by
    have htri1 : |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α 0 N| ≤
        |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α 0 N'| +
        |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α
          ((N' : ℝ) * α) (b_top * q₀)| +
        |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α
          (((N' + b_top * q₀ : ℕ) : ℝ) * α) N''| := by
      rw [hS_split]
      exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    have hN'N''_sum :
        2 * (C_q * (L_const * (K : ℝ)) *
            ((2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ) + 1)) ≤
          (2 * C_q * L_const * (4 / Real.log 2 + 2)) * ((K : ℝ) ^ 2 * Real.log (K : ℝ)) := by
      have h1 : (2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ) + 1 ≤
          (4 / Real.log 2 + 2) * (K : ℝ) * Real.log (K : ℝ) := by
        have hpos_k : 0 ≤ (2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ) := by positivity
        have h1_le_KlogK : 1 ≤ (K : ℝ) * Real.log (K : ℝ) :=
          one_le_mul_of_one_le_of_one_le (by linarith) hlogK_ge1
        have hexp : (4 / Real.log 2 + 2) * (K : ℝ) * Real.log (K : ℝ) =
            2 * ((2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ)) +
              2 * ((K : ℝ) * Real.log (K : ℝ)) := by ring
        linarith
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C_q * L_const * (K : ℝ)),
        show 2 * (C_q * (L_const * (K : ℝ)) *
              ((2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ) + 1)) =
            (2 * C_q * L_const * (K : ℝ)) *
              ((2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ) + 1) by ring,
        show (2 * C_q * L_const * (K : ℝ)) *
              ((4 / Real.log 2 + 2) * (K : ℝ) * Real.log (K : ℝ)) =
            (2 * C_q * L_const * (4 / Real.log 2 + 2)) *
              ((K : ℝ) ^ 2 * Real.log (K : ℝ)) by ring]
    have hprod : 4 * (cfPartQuotNat α K₀ : ℝ) * (Real.log (8 * (cfPartQuotNat α K₀ : ℝ)) + 2) ≤
        4 * (M_small : ℝ) * (Real.log (8 * (M_small : ℝ)) + 4) *
          ((K : ℝ) ^ 2 * Real.log (K : ℝ)) := by
      have hlog_nn : 0 ≤ Real.log (8 * (cfPartQuotNat α K₀ : ℝ)) + 2 := by
        have h1' : (1 : ℝ) ≤ (cfPartQuotNat α K₀ : ℝ) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK₀1
          exact_mod_cast one_le_cfPartQuotNat_succ hα k
        linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 8 * (cfPartQuotNat α K₀ : ℝ))]
      have h1 := mul_le_mul ha₀_le hlog_8a hlog_nn (by positivity)
      linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4),
        show 4 * (((M_small : ℝ) * (K : ℝ) ^ 2) *
            ((Real.log (8 * (M_small : ℝ)) + 4) * Real.log (K : ℝ))) =
          4 * (M_small : ℝ) * (Real.log (8 * (M_small : ℝ)) + 4) *
            ((K : ℝ) ^ 2 * Real.log (K : ℝ)) by ring]
    have hr_part : 4 * (-Real.log r₀ + 2) + 2 * C_mid * (-Real.log r₀ + 3) ≤
        (4 + 2 * C_mid) * L_const * (K : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlogr₀_K (by positivity : 0 ≤ 2 * C_mid)
      have hexp : (4 + 2 * C_mid) * L_const * (K : ℝ) =
          4 * (L_const * (K : ℝ)) + (2 * C_mid) * (L_const * (K : ℝ)) := by ring
      linarith
    have hterm_q0 : 2 * Real.log (q₀ : ℝ) ≤ 4 * γ * ((K : ℝ) ^ 2 * Real.log (K : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hK_le_K2logK (by positivity : 0 ≤ 4 * γ)
      linarith
    have hterm_14a : 14 * (cfPartQuotNat α K₀ : ℝ) ≤
        14 * (M_small : ℝ) * ((K : ℝ) ^ 2 * Real.log (K : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left ha₀_le (by norm_num : (0 : ℝ) ≤ 14)
      have h2 := mul_le_mul_of_nonneg_left hK2_le_K2logK (by positivity : 0 ≤ 14 * (M_small : ℝ))
      linarith [show 14 * ((M_small : ℝ) * (K : ℝ) ^ 2) =
        (14 * (M_small : ℝ)) * (K : ℝ) ^ 2 by ring]
    have hterm_r : 4 * (-Real.log r₀ + 2) + 2 * C_mid * (-Real.log r₀ + 3) ≤
        (4 + 2 * C_mid) * L_const * ((K : ℝ) ^ 2 * Real.log (K : ℝ)) :=
      hr_part.trans (mul_le_mul_of_nonneg_left hK_le_K2logK
        (by positivity : 0 ≤ (4 + 2 * C_mid) * L_const))
    have hrhs : C_asymp * (K : ℝ) ^ 2 * Real.log (K : ℝ) =
        (2 * C_q * L_const * (4 / Real.log 2 + 2)) * ((K : ℝ) ^ 2 * Real.log (K : ℝ)) +
          4 * γ * ((K : ℝ) ^ 2 * Real.log (K : ℝ)) +
          14 * (M_small : ℝ) * ((K : ℝ) ^ 2 * Real.log (K : ℝ)) +
          4 * (M_small : ℝ) * (Real.log (8 * (M_small : ℝ)) + 4) *
            ((K : ℝ) ^ 2 * Real.log (K : ℝ)) +
          (4 + 2 * C_mid) * L_const * ((K : ℝ) ^ 2 * Real.log (K : ℝ)) := by
      dsimp only [C_asymp]; ring
    linarith
  obtain ⟨hK_le, _, hlogK_le_7⟩ := scaleIndex_le_four_log_and_loglog hα hK_ge10 hqKm1_le
    (hK₁ (K - 1) (by dsimp only [K, K_cut] at hK_ge ⊢; omega)).1
  have hprod_K : (K : ℝ) ^ 2 * Real.log (K : ℝ) ≤
      112 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
    have hsq_K : (K : ℝ) ^ 2 ≤ 16 * (Real.log (N : ℝ)) ^ 2 := by
      have h1 := mul_le_mul hK_le hK_le (by positivity) (by positivity)
      linarith [show (K : ℝ) * (K : ℝ) = (K : ℝ) ^ 2 by ring,
        show (4 * Real.log (N : ℝ)) * (4 * Real.log (N : ℝ)) =
          16 * (Real.log (N : ℝ)) ^ 2 by ring]
    linarith [mul_le_mul hsq_K hlogK_le_7 (by positivity) (by positivity),
      show (16 * (Real.log (N : ℝ)) ^ 2) * (7 * Real.log (Real.log (N : ℝ))) =
        112 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) by ring]
  linarith [mul_le_mul_of_nonneg_left hprod_K hCasymp_pos.le,
    show C_asymp * (112 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) =
      112 * C_asymp * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) by ring,
    show C_asymp * (K : ℝ) ^ 2 * Real.log (K : ℝ) =
      C_asymp * ((K : ℝ) ^ 2 * Real.log (K : ℝ)) by ring]

/-- Almost-everywhere Birkhoff sum bound for the shifted symmetric logarithmic kernel: for every
rational `q : ℚ` and Lebesgue-almost every `α ∈ [0, 1)`, there exists a constant `C > 0` such that
`|S_N(x ↦ log ‖x - q‖, α, 0)| ≤ C * (log N)^2 * log (log N)` for all `N ≥ 3`. -/
theorem ae_restrict_Ico_symLog_bigO (q : ℚ) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∃ C > (0 : ℝ), ∀ N : ℕ, 3 ≤ N →
        |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α 0 N| ≤
          C * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
  filter_upwards [ae_restrict_Ico_typical_cf] with α ⟨_, hα_irr, hkl, hdv, hsq⟩
  exact exists_symLog_bigO_of_typical hα_irr hkl hdv hsq q

/-- Rational-phase Birkhoff sum bound for the shifted symmetric logarithmic kernel: for any
rationals `q p : ℚ` and Lebesgue-almost every `α ∈ [0, 1)`, there exists `C > 0` such that
`|S_N(x ↦ log ‖x - q‖, α, p)| ≤ C * (log N)^2 * log (log N)` for all `N ≥ 3`. -/
theorem ae_restrict_Ico_symLog_rat_phase_bigO (q p : ℚ) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∃ C > (0 : ℝ), ∀ N : ℕ, 3 ≤ N →
        |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α (p : ℝ) N| ≤
          C * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
  filter_upwards [ae_restrict_Ico_symLog_bigO (q - p)] with α ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun N hN ↦ ?_⟩
  have hshift : periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α (p : ℝ) N =
      periodicBirkhoffSum (fun x ↦ symLogKernel (x - ((q - p : ℚ) : ℝ))) α 0 N := by
    have hfun : (fun x : ℝ ↦ symLogKernel (x - ((q - p : ℚ) : ℝ))) =
        fun x ↦ (fun y ↦ symLogKernel (y - (q : ℝ))) (x + (p : ℝ)) := by
      ext x; push_cast; congr 1; ring
    have hper : Function.Periodic (fun y : ℝ ↦ symLogKernel (y - (q : ℝ))) 1 := fun y ↦ by
      dsimp only; rw [show y + 1 - (q : ℝ) = (y - (q : ℝ)) + 1 by ring, symLogKernel_periodic]
    rw [hfun, periodicBirkhoffSum_translate hper, zero_add]
  rw [hshift]; exact hbound N hN

/-- Asymptotics `IsBigO` bound for the shifted symmetric logarithmic kernel: for every rational
`q : ℚ` and Lebesgue-almost every `α ∈ [0, 1)`,
`(fun N ↦ S_N(x ↦ log ‖x - q‖, α, 0)) =O[atTop] (fun N ↦ (log N)^2 * log (log N))`. -/
theorem ae_restrict_Ico_symLog_isBigO (q : ℚ) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      (fun N : ℕ ↦ periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α 0 N) =O[atTop]
        (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) := by
  filter_upwards [ae_restrict_Ico_symLog_bigO q] with α ⟨C, _, hbound⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, eventually_atTop.mpr ⟨3, fun N hN ↦ ?_⟩⟩
  have hll := log_log_pos_of_three_le hN
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)))]
  linarith [hbound N hN]

/-- Almost-everywhere upper bound for general symmetric logarithmic singularities: for every
observable `f : ℝ → ℝ` satisfying `IsSymmetricLogSingularity f c₁ c₂ x₁`, every rational shift
`p : ℚ`, and Lebesgue-almost every `α ∈ [0, 1)`, there exists a constant `C > 0` such that
`|S_N(f, α, p)| ≤ C * (log N)^2 * log (log N)` for all `N ≥ 3`. -/
theorem ae_restrict_Ico_symLogSingularity_bigO {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ}
    (hf : IsSymmetricLogSingularity f c₁ c₂ x₁) (p : ℚ) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∃ C > (0 : ℝ), ∀ N : ℕ, 3 ≤ N →
        |periodicBirkhoffSum f α (p : ℝ) N| ≤
          C * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
  rcases hf with ⟨⟨_, _, _, t, ht_per, ht_bv, hnot_mem, hmem⟩, hc₂, _⟩
  filter_upwards [ae_restrict_Ico_typical_cf, ae_restrict_Ico_symLog_rat_phase_bigO x₁ p]
    with α ⟨_, hα_irr, hkl, hdv, hsq⟩ ⟨C_log, hClog_pos, hlog_bound⟩
  have hf_eq : f = fun x ↦ c₁ * symLogKernel (x - (x₁ : ℝ)) + t x := by
    ext x
    by_cases hfr : Int.fract (x - (x₁ : ℝ)) = 0
    · have hint : x - (x₁ : ℝ) = (⌊x - (x₁ : ℝ)⌋ : ℝ) := by
        have h := Int.fract_add_floor (x - (x₁ : ℝ)); linarith
      have hdist : Real.distInt (x - (x₁ : ℝ)) = 0 := by
        rw [hint, show (⌊x - (x₁ : ℝ)⌋ : ℝ) = 0 + (⌊x - (x₁ : ℝ)⌋ : ℝ) by ring,
          Real.distInt_add_intCast, Real.distInt_zero]
      rw [hmem x hfr, symLogKernel_eq, hdist, Real.log_zero, mul_zero, zero_add]
    · rw [hnot_mem x hfr, hc₂, zero_mul, add_zero, symLogKernel_eq]
  have ht_int : IntegrableOn t (Set.Ico (0 : ℝ) 1) := by
    have hbv_cc : BoundedVariationOn t (Set.Icc (0 : ℝ) 1) :=
      (boundedVariationOn_Icc_iff_Ico_of_periodic ht_per).mpr ht_bv
    exact (intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp
      (hbv_cc.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one]))
  have hS_decomp : ∀ N : ℕ, periodicBirkhoffSum f α (p : ℝ) N =
      c₁ * periodicBirkhoffSum (fun x ↦ symLogKernel (x - (x₁ : ℝ))) α (p : ℝ) N +
        periodicBirkhoffSum t α (p : ℝ) N := fun N ↦ by
    conv_lhs => rw [hf_eq]
    rw [periodicBirkhoffSum_add_fun ((integrableOn_symLogKernel_sub (x₁ : ℝ)).const_mul c₁) ht_int,
      periodicBirkhoffSum_smul_fun]
  let V : ℝ := (eVariationOn t (Set.Ico (0 : ℝ) 1)).toReal
  let γ : ℝ := GenContFract.khintchineLevyConst
  have hγ_gt1 : 1 < γ := GenContFract.one_lt_khintchineLevyConst
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hkl.eventually (Ioo_mem_nhds (by linarith : γ / 2 < γ)
    (by linarith : γ < 2 * γ)))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hdv.eventually (gt_mem_nhds one_lt_two))
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp hsq
  let M_small : ℕ := ((Finset.Icc 1 (max K₃ 2)).sup (cfPartQuotNat α)) + 1
  let K_cut : ℕ := max (max K₁ K₂) (max K₃ 8) + 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_t_asymp : ℝ := (2 * V + 1) * ((2 / Real.log 2) + (M_small : ℝ)) * 32
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hCt_asymp_pos : 0 < C_t_asymp := by dsimp only [C_t_asymp]; positivity
  obtain ⟨C_t, hCt_pos, hC_t_all⟩ := exists_bigO_from_cutoff hα_irr
    (fun N ↦ periodicBirkhoffSum t α (p : ℝ) N) K_cut hCt_asymp_pos
    (fun N hN3 hK_ge ↦ by
      let K : ℕ := cfScaleIndex α N
      obtain ⟨hK1_le, hqKm1_le, hN_lt_qK⟩ := cfScaleIndex_spec hα_irr (by omega : 1 ≤ N)
      have hK_ge10 : 10 ≤ K := by dsimp only [K, K_cut] at hK_ge ⊢; omega
      have hKR : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge10
      have hdk_t := abs_periodicBirkhoffSum_le_two_mul_Ico_mul_sum_cfPartQuotNat ht_per ht_bv
        hα_irr hN_lt_qK (p : ℝ)
      obtain ⟨K₀, hK₀_mem, _, htrim_eq⟩ :=
        GenContFract.exists_mem_Icc_trimmedPartQuotSum_eq_sum_erase α hK1_le
      have hsum_split : (∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ)) =
          (GenContFract.trimmedPartQuotSum α K : ℝ) + (cfPartQuotNat α K₀ : ℝ) := by
        have hnat : (∑ i ∈ Finset.Icc 1 K, cfPartQuotNat α i) =
            GenContFract.trimmedPartQuotSum α K + cfPartQuotNat α K₀ := by
          rw [htrim_eq, Finset.sum_erase_add _ _ hK₀_mem]
        exact_mod_cast hnat
      have htrim_le : (GenContFract.trimmedPartQuotSum α K : ℝ) ≤
          (2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ) := by
        have hdvK := hK₂ K (by dsimp only [K, K_cut] at hK_ge ⊢; omega)
        have hlt := (div_lt_iff₀ (by
          have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by linarith)
          positivity : 0 < (K : ℝ) * Real.log (K : ℝ) / Real.log 2)).mp hdvK
        linarith [show 2 * ((K : ℝ) * Real.log (K : ℝ) / Real.log 2) =
          (2 / Real.log 2) * (K : ℝ) * Real.log (K : ℝ) by ring]
      have ha₀_le : (cfPartQuotNat α K₀ : ℝ) ≤ (M_small : ℝ) * (K : ℝ) ^ 2 :=
        (cfPartQuotNat_and_log_le hα_irr hK₀_mem hK_ge10 hK₃).1
      have hlogK_le_K : Real.log (K : ℝ) ≤ (K : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hsum_le : (∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ)) ≤
          ((2 / Real.log 2) + (M_small : ℝ)) * (K : ℝ) ^ 2 := by
        rw [hsum_split]
        have hmul := mul_le_mul_of_nonneg_left hlogK_le_K
          (by positivity : 0 ≤ (2 / Real.log 2) * (K : ℝ))
        linarith [show (2 / Real.log 2) * (K : ℝ) * (K : ℝ) =
          (2 / Real.log 2) * (K : ℝ) ^ 2 by ring]
      obtain ⟨hK_le, hloglogN_ge, _⟩ := scaleIndex_le_four_log_and_loglog hα_irr hK_ge10 hqKm1_le
        (hK₁ (K - 1) (by dsimp only [K, K_cut] at hK_ge ⊢; omega)).1
      have hKsq : (K : ℝ) ^ 2 ≤ 32 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
        have h1 : (K : ℝ) ^ 2 ≤ 16 * (Real.log (N : ℝ)) ^ 2 := by
          have hm := mul_le_mul hK_le hK_le (by positivity) (by positivity)
          linarith
        have h2 := mul_le_mul_of_nonneg_left hloglogN_ge
          (by positivity : 0 ≤ 32 * (Real.log (N : ℝ)) ^ 2)
        linarith
      have hfac_nn : 0 ≤ (2 * V + 1) * ((2 / Real.log 2) + (M_small : ℝ)) := by positivity
      calc |periodicBirkhoffSum t α (p : ℝ) N|
          ≤ 2 * V * ∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ) := hdk_t
        _ ≤ (2 * V + 1) * (((2 / Real.log 2) + (M_small : ℝ)) * (K : ℝ) ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * V)
            have h2 : 0 ≤ ((2 / Real.log 2) + (M_small : ℝ)) * (K : ℝ) ^ 2 := by positivity
            linarith
        _ = ((2 * V + 1) * ((2 / Real.log 2) + (M_small : ℝ))) * (K : ℝ) ^ 2 := by ring
        _ ≤ ((2 * V + 1) * ((2 / Real.log 2) + (M_small : ℝ))) *
              (32 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hKsq hfac_nn
        _ = C_t_asymp * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
            dsimp only [C_t_asymp]; ring)
  refine ⟨|c₁| * C_log + C_t, by positivity, fun N hN3 ↦ ?_⟩
  rw [hS_decomp N]
  have h1 := hlog_bound N hN3
  have h2 := hC_t_all N hN3
  calc |c₁ * periodicBirkhoffSum (fun x ↦ symLogKernel (x - (x₁ : ℝ))) α (p : ℝ) N +
          periodicBirkhoffSum t α (p : ℝ) N|
      ≤ |c₁ * periodicBirkhoffSum (fun x ↦ symLogKernel (x - (x₁ : ℝ))) α (p : ℝ) N| +
        |periodicBirkhoffSum t α (p : ℝ) N| := abs_add_le _ _
    _ = |c₁| * |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (x₁ : ℝ))) α (p : ℝ) N| +
        |periodicBirkhoffSum t α (p : ℝ) N| := by rw [abs_mul]
    _ ≤ |c₁| * (C_log * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) +
        C_t * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2
    _ = (|c₁| * C_log + C_t) * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by ring

/-- Asymptotics `IsBigO` bound for general symmetric logarithmic singularities: for every observable
`f` satisfying `IsSymmetricLogSingularity f c₁ c₂ x₁`, every rational shift `p : ℚ`, and
Lebesgue-almost every `α ∈ [0, 1)`,
`(fun N ↦ S_N(f, α, p)) =O[atTop] (fun N ↦ (log N)^2 * log (log N))`. -/
theorem ae_restrict_Ico_symLogSingularity_isBigO {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ}
    (hf : IsSymmetricLogSingularity f c₁ c₂ x₁) (p : ℚ) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      (fun N : ℕ ↦ periodicBirkhoffSum f α (p : ℝ) N) =O[atTop]
        (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) := by
  filter_upwards [ae_restrict_Ico_symLogSingularity_bigO hf p] with α ⟨C, _, hbound⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, eventually_atTop.mpr ⟨3, fun N hN ↦ ?_⟩⟩
  have hll := log_log_pos_of_three_le hN
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)))]
  linarith [hbound N hN]

end Lemma45AndTheorem3ii

end Papers.arxiv_2303_15992
