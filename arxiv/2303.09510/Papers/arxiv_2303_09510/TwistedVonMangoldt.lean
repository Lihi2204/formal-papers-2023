/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "The Generalized Riemann
   Hypothesis from zeros of the zeta function", arXiv:2303.09510v3,
   https://arxiv.org/abs/2303.09510, DOI: https://doi.org/10.1007/s40993-023-00502-5. Original
   paper copyright (c) 2024 William D. Banks, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LFunctions.FunctionalFactor
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.NumberTheory.LFunctions.DirichletSmoothedEquiv
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLeftLine
import Papers.arxiv_2303_09510.TwistedRightLine
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Twisted Exponential Sums over the von Mangoldt Function

This module formalizes Section 3 of William Banks,
*The Generalized Riemann Hypothesis from zeros of the zeta function* (`arXiv:2303.09510v3`),
establishing the unconditional quantitative duality between sums of `ξ ^ (-ρ) * X(1 - ρ)` over
nontrivial zeros of `riemannZeta` and twisted von Mangoldt exponential sums
`Λ(n) * exp(-2 * π * i * n * ξ)`, together with its smoothed test-function corollary and a
disproof of the unguarded threshold in the source corollary under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_09510.thm_vonMangoldt_twist`: for every `ξ > 0` and `T ≥ 100`,
  `‖∑_{0 < Im ρ ≤ T} m_ρ ξ ^ (-ρ) X(1 - ρ) + ∑_{1 ≤ n ≤ T / (2π ξ)} Λ(n) e(-n ξ)‖ ≤`
  `C * T ^ (1 / 2) * (log T) ^ 2`.
* `Papers.arxiv_2303_09510.cor_vonMangoldt_twist`: smoothed version against `B ∈ C_c^∞(ℝ_{>0})`
  for `max 2 (100 * ξ⁻¹) ≤ X`.
* `Papers.arxiv_2303_09510.cor_vonMangoldt_twist_isBigO`: asymptotic `=O[atTop]` form with rate
  `X ^ (1 / 2) * (log X) ^ 2`.
* `Papers.arxiv_2303_09510.cor_vonMangoldt_twist_isBigO_half_add`: asymptotic `=O[atTop]` form
  with rate `X ^ (1 / 2 + ε)` for every `ε > 0`.
* `Papers.arxiv_2303_09510.cor_vonMangoldt_twist_literal_false`: disproof under standard Lean
  axioms of the literal source corollary under the unguarded threshold `100 * ξ⁻¹ < X`.
* `Papers.arxiv_2303_09510.exists_witness_thm_vonMangoldt_twist`: concrete witness instantiating
  `Papers.arxiv_2303_09510.thm_vonMangoldt_twist` at `ξ = 1 / 3` and `T = 100`.

## Source correspondence

* `RHvsGRH_II-v3.tex`, Section 3: Theorem 3.1 (`RHvsGRH_II-v3.tex:345-355`) and Corollary 3.2
  (`RHvsGRH_II-v3.tex:544-553`).

## Formalization Notes

* **Corollary 3.2 (`RHvsGRH_II-v3.tex:544-553`)**: The source paper states the threshold
  `X > 100 * ξ⁻¹` without a lower bound such as `X ≥ 2`. When `ξ > 100`, we have
  `100 * ξ⁻¹ < 1`, so `X = 1` satisfies `X > 100 * ξ⁻¹`, making the right-hand side
  `C * 1 ^ (1 / 2) * (Real.log 1) ^ 2 = 0`. Choosing `ξ ∈ (100, 200)` with `4 * π * ξ` avoiding
  zero ordinates and a smooth bump `B ∈ C_c^∞(ℝ_{>0})` supported sufficiently close to `2` with
  `B 2 = 1` kills the zero sum identically while leaving a prime sum of norm `Real.log 2 > 0`,
  refuting the literal statement (`Papers.arxiv_2303_09510.cor_vonMangoldt_twist_literal_false`).
  Repairing the threshold to `max 2 (100 * ξ⁻¹) ≤ X` restores unconditional validity
  (`Papers.arxiv_2303_09510.cor_vonMangoldt_twist`).
-/

public section

namespace Papers.arxiv_2303_09510

open Complex Real Filter Set Finset MeasureTheory Metric Asymptotics
open scoped Topology ArithmeticFunction ContDiff

/-! ### Section 1: Bottom, left, top, and truncation-shift estimates -/

private lemma real_log_mul_le' {a T : ℝ} (ha : 0 < a) (hT : 2 ≤ T) :
    Real.log (a * T) ≤ (|Real.log a| / Real.log 2 + 1) * Real.log T := by
  have hT_pos : 0 < T := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrat : (1 : ℝ) ≤ Real.log T / Real.log 2 :=
    (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) hT)
  have habs : |Real.log a| ≤ (|Real.log a| / Real.log 2) * Real.log T := by
    calc |Real.log a| = |Real.log a| * 1 := (mul_one _).symm
      _ ≤ |Real.log a| * (Real.log T / Real.log 2) := by gcongr
      _ = (|Real.log a| / Real.log 2) * Real.log T := by ring
  rw [Real.log_mul ha.ne' hT_pos.ne']
  linarith [le_abs_self (Real.log a)]

private lemma norm_bottom_edge_le {ξ t₀ : ℝ} (hξ : 0 < ξ) (ht₀ : t₀ ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hno_t₀ : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ t₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ c : ℝ, 1 ≤ c → c ≤ 2 →
      ‖∫ σ in (-1 : ℝ)..c, twistIntegrand ξ ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤ M := by
  have ht₀_pos : 0 < t₀ := by linarith [ht₀.1]
  have hcont : ContinuousOn (fun σ : ℝ ↦ twistIntegrand ξ ((σ : ℂ) + (t₀ : ℂ) * I))
      (Set.Icc (-1 : ℝ) 2) := fun σ _ ↦ by
    have hs1 : (σ : ℂ) + (t₀ : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hζs : riemannZeta ((σ : ℂ) + (t₀ : ℂ) * I) ≠ 0 := fun h0 ↦
      hno_t₀ _ h0 (by simp [abs_of_pos ht₀_pos])
    have han := analyticAt_twistIntegrand hξ hs1 hζs (by simpa using ht₀_pos)
    have hmap : Continuous fun y : ℝ ↦ (y : ℂ) + (t₀ : ℂ) * I := by fun_prop
    exact (han.continuousAt.comp_of_eq hmap.continuousAt rfl).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨3 * max M₀ 1, by positivity, fun c hc1 hc2 ↦ ?_⟩
  have hpt : ∀ σ ∈ Set.uIoc (-1 : ℝ) c,
      ‖twistIntegrand ξ ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤ max M₀ 1 := fun σ hσ ↦ by
    rw [Set.uIoc_of_le (by linarith)] at hσ
    exact (hM₀ σ ⟨hσ.1.le, hσ.2.trans hc2⟩).trans (le_max_left _ _)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hlen : |c - (-1 : ℝ)| ≤ 3 := by rw [abs_of_nonneg (by linarith)]; linarith
  calc ‖∫ σ in (-1 : ℝ)..c, twistIntegrand ξ ((σ : ℂ) + (t₀ : ℂ) * I)‖
      ≤ max M₀ 1 * |c - (-1 : ℝ)| := hnorm
    _ ≤ max M₀ 1 * 3 := by gcongr
    _ = 3 * max M₀ 1 := by ring

private lemma norm_left_edge_le {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t₀ : ℝ, t₀ ∈ Set.Icc (1 / 2 : ℝ) 1 →
      ∀ T' : ℝ, 100 ≤ T' →
        ‖∫ t in t₀..T', twistIntegrand ξ (-1 + (t : ℂ) * I)‖ ≤ M := by
  obtain ⟨C_L, hC_L, hL⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_neg_one_le
  obtain ⟨C_X, hC_X, hX⟩ := RiemannZeta.exists_norm_functionalFactor_one_sub_le (-1) (-1)
  have hcont_all : ∀ a b : ℝ, 0 < a → a ≤ b →
      ContinuousOn (fun t : ℝ ↦ twistIntegrand ξ (-1 + (t : ℂ) * I)) (Set.Icc a b) :=
    fun a b ha _ t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
      have hs1 : (-1 : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; norm_num at this
      have han := analyticAt_twistIntegrand hξ hs1
        (RiemannZeta.riemannZeta_neg_one_add_mul_I_ne_zero t) (by simpa using ht_pos)
      have hmap : Continuous fun y : ℝ ↦ (-1 : ℂ) + (y : ℂ) * I := by fun_prop
      exact (han.continuousAt.comp_of_eq hmap.continuousAt rfl).continuousWithinAt
  have hcont := hcont_all (1 / 2) 1 (by norm_num) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set M_lo : ℝ := max M₀ 1
  set M_hi : ℝ := 28 * ξ * C_L * C_X
  refine ⟨M_lo + M_hi + 1, by positivity, fun t₀ ht₀ T' hT' ↦ ?_⟩
  have hsplit : ∫ t in t₀..T', twistIntegrand ξ (-1 + (t : ℂ) * I) =
      (∫ t in t₀..1, twistIntegrand ξ (-1 + (t : ℂ) * I)) +
      (∫ t in (1 : ℝ)..T', twistIntegrand ξ (-1 + (t : ℂ) * I)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcont.mono (Set.Icc_subset_Icc_left ht₀.1)).intervalIntegrable_of_Icc ht₀.2)
      ((hcont_all 1 T' zero_lt_one (by linarith)).intervalIntegrable_of_Icc (by linarith))).symm
  have hbd_lo : ‖∫ t in t₀..1, twistIntegrand ξ (-1 + (t : ℂ) * I)‖ ≤ M_lo := by
    have hpt : ∀ t ∈ Set.uIoc t₀ 1, ‖twistIntegrand ξ (-1 + (t : ℂ) * I)‖ ≤ M_lo := fun t ht ↦ by
      rw [Set.uIoc_of_le ht₀.2] at ht
      exact (hM₀ t ⟨by linarith [ht₀.1, ht.1], ht.2⟩).trans (le_max_left _ _)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |1 - t₀| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr ht₀.2)]; linarith [ht₀.1]
    calc ‖∫ t in t₀..1, twistIntegrand ξ (-1 + (t : ℂ) * I)‖ ≤ M_lo * |1 - t₀| := hnorm
      _ ≤ M_lo * 1 := by gcongr
      _ = M_lo := mul_one _
  have hbd_hi : ‖∫ t in (1 : ℝ)..T', twistIntegrand ξ (-1 + (t : ℂ) * I)‖ ≤ M_hi := by
    have hpt : ∀ t ∈ Set.Ioc 1 T',
        ‖twistIntegrand ξ (-1 + (t : ℂ) * I)‖ ≤ (7 * ξ * C_L * C_X) * t ^ (-5 / 4 : ℝ) :=
      fun t ht ↦ by
      have ht1 : 1 ≤ t := ht.1.le
      have ht_pos : 0 < t := by linarith
      have hL_t := hL t
      rw [abs_of_pos ht_pos] at hL_t
      have hX_t := hX (-1) ⟨le_rfl, le_rfl⟩ t (by rwa [abs_of_pos ht_pos])
      rw [abs_of_pos ht_pos, show (-1 : ℝ) - 1 / 2 = -3 / 2 by ring,
        show ((-1 : ℝ) : ℂ) = (-1 : ℂ) by norm_num] at hX_t
      have hpow_t : ‖(ξ : ℂ) ^ (-(-1 + (t : ℂ) * I))‖ = ξ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hξ]
        have hre : (-((-1 : ℂ) + (t : ℂ) * I)).re = 1 := by simp
        rw [hre, Real.rpow_one]
      have hlog_t : Real.log (t + 2) ≤ 7 * t ^ (1 / 4 : ℝ) := by
        have h1 : Real.log (t + 2) ≤ Real.log 3 + Real.log t := by
          calc Real.log (t + 2) ≤ Real.log (3 * t) := Real.log_le_log (by positivity) (by linarith)
            _ = Real.log 3 + Real.log t := Real.log_mul (by norm_num) ht_pos.ne'
        have h2 : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
          have := Real.log_le_rpow_div ht_pos.le (by norm_num : (0 : ℝ) < 1 / 4); linarith
        have h3 : Real.log 3 ≤ 3 * t ^ (1 / 4 : ℝ) := by
          have h3_le : Real.log 3 ≤ 3 := (Real.log_le_self (by norm_num)).trans (by norm_num)
          have h1_le : (1 : ℝ) ≤ t ^ (1 / 4 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
          nlinarith
        linarith
      have hpow_mul : t ^ (1 / 4 : ℝ) * t ^ (-3 / 2 : ℝ) = t ^ (-5 / 4 : ℝ) := by
        rw [← Real.rpow_add ht_pos]; norm_num
      have hlog_nn : 0 ≤ C_L * Real.log (t + 2) * ξ := by
        have : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith); positivity
      rw [twistIntegrand_def, norm_mul, norm_mul, hpow_t]
      calc ‖logDeriv riemannZeta (-1 + (t : ℂ) * I)‖ * ξ *
            ‖RiemannZeta.functionalFactor (1 - (-1 + (t : ℂ) * I))‖
          ≤ (C_L * Real.log (t + 2)) * ξ * (C_X * t ^ (-3 / 2 : ℝ)) := by gcongr
        _ ≤ (C_L * (7 * t ^ (1 / 4 : ℝ))) * ξ * (C_X * t ^ (-3 / 2 : ℝ)) := by gcongr
        _ = (7 * ξ * C_L * C_X) * (t ^ (1 / 4 : ℝ) * t ^ (-3 / 2 : ℝ)) := by ring
        _ = (7 * ξ * C_L * C_X) * t ^ (-5 / 4 : ℝ) := by rw [hpow_mul]
    have h0_not : (0 : ℝ) ∉ Set.uIcc 1 T' := by
      rw [Set.uIcc_of_le (by linarith)]; intro hmem; linarith [hmem.1]
    have hint_rpow : ∫ t in (1 : ℝ)..T', t ^ (-5 / 4 : ℝ) ≤ 4 := by
      rw [integral_rpow (Or.inr ⟨by norm_num, h0_not⟩)]
      have h1 : (1 : ℝ) ^ (-5 / 4 + 1 : ℝ) = 1 := Real.one_rpow _
      have hnn : 0 ≤ T' ^ (-5 / 4 + 1 : ℝ) := Real.rpow_nonneg (by linarith) _
      have hdiv : (T' ^ (-5 / 4 + 1 : ℝ) - 1) / (-5 / 4 + 1 : ℝ) =
          4 * (1 - T' ^ (-5 / 4 + 1 : ℝ)) := by ring
      rw [h1, hdiv]; linarith
    have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (7 * ξ * C_L * C_X) * t ^ (-5 / 4 : ℝ))
        volume 1 T' :=
      ((continuousOn_id.rpow_const fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact Or.inl (by change t ≠ 0; linarith [ht.1])).const_mul _ |>.intervalIntegrable)
    calc ‖∫ t in (1 : ℝ)..T', twistIntegrand ξ (-1 + (t : ℂ) * I)‖
        ≤ ∫ t in (1 : ℝ)..T', (7 * ξ * C_L * C_X) * t ^ (-5 / 4 : ℝ) :=
          intervalIntegral.norm_integral_le_of_norm_le (by linarith)
            (Eventually.of_forall hpt) hint_rhs
      _ = (7 * ξ * C_L * C_X) * ∫ t in (1 : ℝ)..T', t ^ (-5 / 4 : ℝ) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (7 * ξ * C_L * C_X) * 4 := by gcongr
      _ = M_hi := by dsimp only [M_hi]; ring
  rw [hsplit]
  calc ‖(∫ t in t₀..1, twistIntegrand ξ (-1 + (t : ℂ) * I)) +
          (∫ t in (1 : ℝ)..T', twistIntegrand ξ (-1 + (t : ℂ) * I))‖
      ≤ ‖∫ t in t₀..1, twistIntegrand ξ (-1 + (t : ℂ) * I)‖ +
          ‖∫ t in (1 : ℝ)..T', twistIntegrand ξ (-1 + (t : ℂ) * I)‖ := norm_add_le _ _
    _ ≤ M_lo + M_hi + 1 := by linarith

private lemma norm_top_edge_le {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T T' C_hor : ℝ, 0 < C_hor → 100 ≤ T → T ≤ T' → T' ≤ T + 1 →
      (∀ σ : ℝ, -1 ≤ σ → σ ≤ 3 →
        ‖logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I)‖ ≤ C_hor * (Real.log T) ^ 2) →
      let c : ℝ := 1 + 1 / Real.log T'
      ‖∫ σ in (-1 : ℝ)..c, twistIntegrand ξ ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
        C * C_hor * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
  obtain ⟨C_X, hC_X, hX⟩ := RiemannZeta.exists_norm_functionalFactor_one_sub_le (-1) 2
  set M_ξ : ℝ := max ξ (ξ ^ (-2 : ℝ))
  refine ⟨6 * M_ξ * C_X * Real.exp 1, by positivity,
    fun T T' C_hor hC_hor hT hTlo _ hlog_bd ↦ ?_⟩
  set c : ℝ := 1 + 1 / Real.log T'
  have hT_pos : 0 < T := by linarith
  have hT'_pos : 0 < T' := by linarith
  have hT'_le_2T : T' ≤ 2 * T := by linarith
  have hlog100 : 1 < Real.log 100 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogT'_gt1 : 1 < Real.log T' :=
    hlog100.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hc1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos (by linarith : 0 < Real.log T')]
  have hc2 : c < 2 := by
    dsimp only [c]; linarith [(div_lt_one (by linarith : 0 < Real.log T')).mpr hlogT'_gt1]
  have hTc_eq : T' ^ (c - 1 / 2) = Real.exp 1 * T' ^ (1 / 2 : ℝ) := by
    dsimp only [c]
    rw [show (1 + 1 / Real.log T' - 1 / 2 : ℝ) = (1 / Real.log T') + (1 / 2 : ℝ) by ring,
      Real.rpow_add hT'_pos, Real.rpow_def_of_pos hT'_pos,
      mul_one_div_cancel (by linarith : Real.log T' ≠ 0)]
  have hT'_half : T' ^ (1 / 2 : ℝ) ≤ 2 * T ^ (1 / 2 : ℝ) := by
    calc T' ^ (1 / 2 : ℝ) ≤ (2 * T) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hT'_pos.le hT'_le_2T (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) := Real.mul_rpow zero_le_two hT_pos.le
      _ ≤ 2 * T ^ (1 / 2 : ℝ) := by
          gcongr; exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq
            (Real.rpow_one 2)
  have hpt : ∀ σ ∈ Set.uIoc (-1 : ℝ) c,
      ‖twistIntegrand ξ ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
        2 * M_ξ * C_X * Real.exp 1 * C_hor * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
    intro σ hσ
    rw [Set.uIoc_of_le (by linarith)] at hσ
    have hσ_mem2 : σ ∈ Set.Icc (-1 : ℝ) 2 := ⟨hσ.1.le, hσ.2.trans hc2.le⟩
    have hL := hlog_bd σ hσ.1.le (hσ.2.trans (by linarith))
    have hX_σ := hX σ hσ_mem2 T' (by rw [abs_of_pos hT'_pos]; linarith)
    rw [abs_of_pos hT'_pos] at hX_σ
    have hpow_T' : T' ^ (σ - 1 / 2) ≤ 2 * Real.exp 1 * T ^ (1 / 2 : ℝ) := by
      calc T' ^ (σ - 1 / 2) ≤ T' ^ (c - 1 / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hσ.2])
        _ = Real.exp 1 * T' ^ (1 / 2 : ℝ) := hTc_eq
        _ ≤ Real.exp 1 * (2 * T ^ (1 / 2 : ℝ)) := by gcongr
        _ = 2 * Real.exp 1 * T ^ (1 / 2 : ℝ) := by ring
    have hpow_ξ : ‖(ξ : ℂ) ^ (-((σ : ℂ) + (T' : ℂ) * I))‖ ≤ M_ξ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hξ]
      have hre : (-((σ : ℂ) + (T' : ℂ) * I)).re = -σ := by simp
      rw [hre]
      rcases le_total ξ 1 with hξ1 | hξ1
      · exact (Real.rpow_le_rpow_of_exponent_ge hξ hξ1 (by linarith [hσ_mem2.2])).trans
          (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_le hξ1 (by linarith [hσ_mem2.1])).trans
          ((Real.rpow_one ξ).le.trans (le_max_left _ _))
    rw [twistIntegrand_def, norm_mul, norm_mul]
    calc ‖logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I)‖ *
          ‖(ξ : ℂ) ^ (-((σ : ℂ) + (T' : ℂ) * I))‖ *
          ‖RiemannZeta.functionalFactor (1 - ((σ : ℂ) + (T' : ℂ) * I))‖
        ≤ (C_hor * (Real.log T) ^ 2) * M_ξ * (C_X * (2 * Real.exp 1 * T ^ (1 / 2 : ℝ))) := by
          refine mul_le_mul (mul_le_mul hL hpow_ξ (norm_nonneg _) (by positivity))
            (hX_σ.trans (mul_le_mul_of_nonneg_left hpow_T' hC_X.le)) (norm_nonneg _) (by positivity)
      _ = 2 * M_ξ * C_X * Real.exp 1 * C_hor * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hlen : |c - (-1 : ℝ)| ≤ 3 := by rw [abs_of_nonneg (by linarith)]; linarith
  calc ‖∫ σ in (-1 : ℝ)..c, twistIntegrand ξ ((σ : ℂ) + (T' : ℂ) * I)‖
      ≤ (2 * M_ξ * C_X * Real.exp 1 * C_hor * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) *
          |c - (-1 : ℝ)| := hnorm
    _ ≤ (2 * M_ξ * C_X * Real.exp 1 * C_hor * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) * 3 := by
        gcongr
    _ = (6 * M_ξ * C_X * Real.exp 1) * C_hor * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by ring

private lemma one_lt_log_of_ge_hundred {T : ℝ} (hT : 100 ≤ T) : 1 < Real.log T :=
  ((Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 100)).mpr
    (by linarith [Real.exp_one_lt_d9])).trans_le (Real.log_le_log (by norm_num) hT)

private lemma norm_zero_shift_le {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t₀ : ℝ, t₀ ∈ Set.Icc (1 / 2 : ℝ) 1 →
      ∀ T T' : ℝ, 100 ≤ T → T ≤ T' → T' ≤ T + 1 →
        ‖(∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T).filter (0 < ·.im),
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
              RiemannZeta.functionalFactor (1 - ρ)) -
          ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (t₀ < ·.im),
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
              RiemannZeta.functionalFactor (1 - ρ)‖ ≤
          C * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
  classical
  obtain ⟨C_u, hC_u, hunit⟩ := RiemannZeta.exists_zetaZeroCount_unit_strip_le
  obtain ⟨C_X, hC_X, hX⟩ := RiemannZeta.exists_norm_functionalFactor_one_sub_criticalStrip_le
  let zterm : ℂ → ℂ := fun ρ ↦
    (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) * RiemannZeta.functionalFactor (1 - ρ)
  set M_low : ℝ := ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 1, ‖zterm ρ‖
  set M_ξ : ℝ := max 1 (ξ⁻¹)
  set C_z : ℝ := M_low + 4 * M_ξ * C_X * C_u
  refine ⟨C_z + 1, by positivity, fun t₀ ht₀ T T' hT hTlo hThi ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlogT_gt1 : 1 < Real.log T := one_lt_log_of_ge_hundred hT
  have h1_le_sqrt : (1 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hlogT_le_sq : Real.log T ≤ (Real.log T) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right (by positivity) hlogT_gt1.le
  have h1_le_prod : (1 : ℝ) ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 :=
    one_le_mul_of_one_le_of_one_le h1_le_sqrt (one_le_pow₀ hlogT_gt1.le)
  let S_low := (RiemannZeta.zetaZerosInBox 0 T).filter fun ρ ↦ 0 < ρ.im ∧ ρ.im ≤ t₀
  let S_mid := (RiemannZeta.zetaZerosInBox 0 T).filter (t₀ < ·.im)
  let S_hi := (RiemannZeta.zetaZerosInBox 0 T' \ RiemannZeta.zetaZerosInBox 0 T).filter (t₀ < ·.im)
  have hpart1 : (RiemannZeta.zetaZerosInBox 0 T).filter (0 < ·.im) = S_low ∪ S_mid := by
    ext ρ; simp only [S_low, S_mid, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hmem, h0⟩; rcases le_or_gt ρ.im t₀ with h | h <;> tauto
    · rintro (⟨hmem, h0, _⟩ | ⟨hmem, ht⟩)
      · exact ⟨hmem, h0⟩
      · exact ⟨hmem, by linarith [ht₀.1]⟩
  have hdisj1 : Disjoint S_low S_mid := Finset.disjoint_left.mpr fun ρ h1 h2 ↦ by
    linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2]
  have hpart2 : (RiemannZeta.zetaZerosInBox 0 T').filter (t₀ < ·.im) = S_mid ∪ S_hi := by
    ext ρ; simp only [S_mid, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hmem', ht⟩
      by_cases hmem : ρ ∈ RiemannZeta.zetaZerosInBox 0 T
      · exact Or.inl ⟨hmem, ht⟩
      · exact Or.inr ⟨⟨hmem', hmem⟩, ht⟩
    · rintro (⟨hmem, ht⟩ | ⟨⟨hmem', _⟩, ht⟩)
      · obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hmem
        exact ⟨RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him.trans hTlo⟩, ht⟩
      · exact ⟨hmem', ht⟩
  have hdisj2 : Disjoint S_mid S_hi := Finset.disjoint_left.mpr fun ρ h1 h2 ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
  have hz_diff_eq :
      (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T).filter (0 < ·.im), zterm ρ) -
        (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (t₀ < ·.im), zterm ρ) =
        (∑ ρ ∈ S_low, zterm ρ) - (∑ ρ ∈ S_hi, zterm ρ) := by
    rw [hpart1, Finset.sum_union hdisj1, hpart2, Finset.sum_union hdisj2]; ring
  have hS_low_bd : ‖∑ ρ ∈ S_low, zterm ρ‖ ≤ M_low := by
    have hsub : S_low ⊆ RiemannZeta.zetaZerosInBox 0 1 := fun ρ hρ ↦ by
      rw [Finset.mem_filter] at hρ
      obtain ⟨hζ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ.1
      exact RiemannZeta.mem_zetaZerosInBox.mpr
        ⟨hζ, hlo, hhi, by rw [abs_of_pos hρ.2.1]; exact hρ.2.2.trans ht₀.2⟩
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _)
  have hS_hi_sub :
      S_hi ⊆ RiemannZeta.zetaZerosInBox 0 (T + 1) \ RiemannZeta.zetaZerosInBox 0 T := by
    intro ρ hρ
    rw [Finset.mem_filter, Finset.mem_sdiff] at hρ
    obtain ⟨hζ, hlo, hhi, him'⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ.1.1
    exact Finset.mem_sdiff.mpr
      ⟨RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him'.trans hThi⟩, hρ.1.2⟩
  have hT2_log : Real.log (T + 2) ≤ 2 * Real.log T := by
    calc Real.log (T + 2) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log T := by rw [Real.log_pow]; ring
  have hT1_half : (T + 1) ^ (1 / 2 : ℝ) ≤ 2 * T ^ (1 / 2 : ℝ) := by
    calc (T + 1) ^ (1 / 2 : ℝ) ≤ (2 * T) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) := Real.mul_rpow zero_le_two hT_pos.le
      _ ≤ 2 * T ^ (1 / 2 : ℝ) := by
          gcongr; exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq
            (Real.rpow_one 2)
  have hS_hi_bd : ‖∑ ρ ∈ S_hi, zterm ρ‖ ≤
      4 * M_ξ * C_X * C_u * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
    have hpt : ∀ ρ ∈ S_hi,
        ‖zterm ρ‖ ≤ (M_ξ * C_X * (2 * T ^ (1 / 2 : ℝ))) * (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
      intro ρ hρ
      have hρ' := hS_hi_sub hρ
      rw [Finset.mem_sdiff] at hρ'
      obtain ⟨hζ, hlo, hhi, him1⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ'.1
      have him_gt : T < |ρ.im| := by
        by_contra hle; push Not at hle
        exact hρ'.2 (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hle⟩)
      have hre_strip := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ'.1
      have hpow_ξ : ‖(ξ : ℂ) ^ (-ρ)‖ ≤ M_ξ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hξ, neg_re]
        rcases le_total ξ 1 with hξ1 | hξ1
        · exact (Real.rpow_le_rpow_of_exponent_ge hξ hξ1 (by linarith [hre_strip.2])).trans
            ((Real.rpow_neg_one ξ).le.trans (le_max_right _ _))
        · exact (Real.rpow_le_rpow_of_exponent_le hξ1 (by linarith [hre_strip.1])).trans
            ((Real.rpow_zero ξ).le.trans (le_max_left _ _))
      have hX_ρ : ‖RiemannZeta.functionalFactor (1 - ρ)‖ ≤ C_X * (2 * T ^ (1 / 2 : ℝ)) := by
        have harg : ρ = (ρ.re : ℂ) + (ρ.im : ℂ) * I := (Complex.re_add_im ρ).symm
        have h1 := hX ρ.re ⟨hre_strip.1.le, hre_strip.2.le⟩ ρ.im (by linarith)
        rw [← harg] at h1
        calc ‖RiemannZeta.functionalFactor (1 - ρ)‖ ≤ C_X * |ρ.im| ^ (1 / 2 : ℝ) := h1
          _ ≤ C_X * (T + 1) ^ (1 / 2 : ℝ) := by gcongr
          _ ≤ C_X * (2 * T ^ (1 / 2 : ℝ)) := by gcongr
      rw [show zterm ρ = (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
          RiemannZeta.functionalFactor (1 - ρ) from rfl, norm_mul, norm_mul, Complex.norm_natCast]
      calc (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖(ξ : ℂ) ^ (-ρ)‖ *
            ‖RiemannZeta.functionalFactor (1 - ρ)‖
          ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) * M_ξ * (C_X * (2 * T ^ (1 / 2 : ℝ))) := by gcongr
        _ = (M_ξ * C_X * (2 * T ^ (1 / 2 : ℝ))) * (RiemannZeta.zetaZeroOrder ρ : ℝ) := by ring
    have hcount_sub : ((∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (T + 1) \
          RiemannZeta.zetaZerosInBox 0 T, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) ≤
        C_u * (2 * Real.log T) := by
      have hsub : RiemannZeta.zetaZerosInBox 0 T ⊆ RiemannZeta.zetaZerosInBox 0 (T + 1) := by
        intro ρ hρ
        obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
        exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, by linarith⟩
      have hadd : (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (T + 1) \ RiemannZeta.zetaZerosInBox 0 T,
            RiemannZeta.zetaZeroOrder ρ) + RiemannZeta.zetaZeroCount 0 T =
          RiemannZeta.zetaZeroCount 0 (T + 1) := Finset.sum_sdiff hsub
      have hnat : ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (T + 1) \ RiemannZeta.zetaZerosInBox 0 T,
            RiemannZeta.zetaZeroOrder ρ =
          RiemannZeta.zetaZeroCount 0 (T + 1) - RiemannZeta.zetaZeroCount 0 T := by omega
      rw [hnat]
      exact (hunit T hT_pos.le).trans (by gcongr)
    calc ‖∑ ρ ∈ S_hi, zterm ρ‖
        ≤ ∑ ρ ∈ S_hi, ‖zterm ρ‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (T + 1) \ RiemannZeta.zetaZerosInBox 0 T,
            (M_ξ * C_X * (2 * T ^ (1 / 2 : ℝ))) * (RiemannZeta.zetaZeroOrder ρ : ℝ) :=
          (Finset.sum_le_sum hpt).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hS_hi_sub fun _ _ _ ↦ by positivity)
      _ = (M_ξ * C_X * (2 * T ^ (1 / 2 : ℝ))) *
            ((∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (T + 1) \ RiemannZeta.zetaZerosInBox 0 T,
              RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) := by rw [← Finset.mul_sum, Nat.cast_sum]
      _ ≤ (M_ξ * C_X * (2 * T ^ (1 / 2 : ℝ))) * (C_u * (2 * (Real.log T) ^ 2)) := by
          gcongr; exact hcount_sub.trans (by gcongr)
      _ = 4 * M_ξ * C_X * C_u * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by ring
  rw [hz_diff_eq]
  calc ‖(∑ ρ ∈ S_low, zterm ρ) - (∑ ρ ∈ S_hi, zterm ρ)‖
      ≤ ‖∑ ρ ∈ S_low, zterm ρ‖ + ‖∑ ρ ∈ S_hi, zterm ρ‖ := norm_sub_le _ _
    _ ≤ M_low * (T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) +
          4 * M_ξ * C_X * C_u * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 :=
        add_le_add (hS_low_bd.trans (le_mul_of_one_le_right
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) h1_le_prod)) hS_hi_bd
    _ ≤ (C_z + 1) * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
        dsimp only [C_z]
        nlinarith [Real.rpow_nonneg hT_pos.le (1 / 2 : ℝ), sq_nonneg (Real.log T)]

private lemma norm_prime_shift_le {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T T' : ℝ, 100 ≤ T → T ≤ T' → T' ≤ T + 1 →
      ‖(∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi * ξ)⌋₊,
          (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ))) -
        ∑ n ∈ Finset.Icc 1 ⌊T' / (2 * Real.pi * ξ)⌋₊,
          (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ))‖ ≤
        C * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
  let pterm : ℕ → ℂ := fun n ↦
    (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ))
  set K_card : ℝ := (Nat.ceil (1 / (2 * Real.pi * ξ) + 1) : ℝ)
  set K_log : ℝ := |Real.log (1 / (Real.pi * ξ))| / Real.log 2 + 1
  set C_p : ℝ := K_card * K_log
  refine ⟨C_p + 1, by positivity, fun T T' hT hTlo hThi ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hT'_pos : 0 < T' := by linarith
  have hlogT_gt1 : 1 < Real.log T := one_lt_log_of_ge_hundred hT
  have h1_le_sqrt : (1 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hlogT_le_sq : Real.log T ≤ (Real.log T) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right (by positivity) hlogT_gt1.le
  set N₁ : ℕ := ⌊T / (2 * Real.pi * ξ)⌋₊
  set N₂ : ℕ := ⌊T' / (2 * Real.pi * ξ)⌋₊
  have hN₁₂ : N₁ ≤ N₂ := Nat.floor_mono (div_le_div_of_nonneg_right hTlo (by positivity))
  have hp_diff_eq : (∑ n ∈ Finset.Icc 1 N₁, pterm n) - (∑ n ∈ Finset.Icc 1 N₂, pterm n) =
      -(∑ n ∈ Finset.Ioc N₁ N₂, pterm n) := by
    have hsplit : Finset.Icc 1 N₂ = Finset.Icc 1 N₁ ∪ Finset.Ioc N₁ N₂ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 N₁) (Finset.Ioc N₁ N₂) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]; ring
  have hp_card : ((Finset.Ioc N₁ N₂).card : ℝ) ≤ K_card := by
    rw [Nat.card_Ioc]
    have hN₂_lt : (N₂ : ℝ) ≤ T' / (2 * Real.pi * ξ) := Nat.floor_le (by positivity)
    have hN₁_gt : T / (2 * Real.pi * ξ) - 1 < (N₁ : ℝ) := by
      have := Nat.lt_floor_add_one (T / (2 * Real.pi * ξ)); linarith
    have hdiff_r : (N₂ : ℝ) - (N₁ : ℝ) ≤ 1 / (2 * Real.pi * ξ) + 1 := by
      have : T' / (2 * Real.pi * ξ) - T / (2 * Real.pi * ξ) ≤ 1 / (2 * Real.pi * ξ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hnat_le : N₂ - N₁ ≤ Nat.ceil (1 / (2 * Real.pi * ξ) + 1) := by
      have h1 : ((N₂ - N₁ : ℕ) : ℝ) ≤ (Nat.ceil (1 / (2 * Real.pi * ξ) + 1) : ℝ) := by
        rw [Nat.cast_sub hN₁₂]; exact hdiff_r.trans (Nat.le_ceil _)
      exact Nat.cast_le.mp h1
    dsimp only [K_card]
    exact_mod_cast hnat_le
  have hp_term_bd : ∀ n ∈ Finset.Ioc N₁ N₂, ‖pterm n‖ ≤ K_log * Real.log T := fun n hn ↦ by
    rw [Finset.mem_Ioc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_le : (n : ℝ) ≤ (1 / (Real.pi * ξ)) * T := by
      have h1 : (n : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hn.2
      have h2 : (N₂ : ℝ) ≤ T' / (2 * Real.pi * ξ) := Nat.floor_le (by positivity)
      have h3 : T' / (2 * Real.pi * ξ) ≤ (2 * T) / (2 * Real.pi * ξ) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h4 : (2 * T) / (2 * Real.pi * ξ) = (1 / (Real.pi * ξ)) * T := by ring
      linarith
    have hΛ_le : Λ n ≤ K_log * Real.log T :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_log hn_pos hn_le).trans (real_log_mul_le' (by positivity) (by linarith)))
    have hexp_norm : ‖Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ))‖ = 1 := by
      rw [show -2 * (Real.pi : ℂ) * I * ((n : ℝ) * ξ : ℂ) =
          ((-2 * Real.pi * ((n : ℝ) * ξ) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [show pterm n = (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ)) from rfl,
      norm_mul, hexp_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact hΛ_le
  rw [hp_diff_eq, norm_neg]
  calc ‖∑ n ∈ Finset.Ioc N₁ N₂, pterm n‖
      ≤ ∑ n ∈ Finset.Ioc N₁ N₂, ‖pterm n‖ := norm_sum_le _ _
    _ ≤ ((Finset.Ioc N₁ N₂).card : ℝ) * (K_log * Real.log T) :=
        (Finset.sum_le_sum hp_term_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ K_card * (K_log * (T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2)) := by
        gcongr; exact hlogT_le_sq.trans (le_mul_of_one_le_left (sq_nonneg _) h1_le_sqrt)
    _ ≤ (C_p + 1) * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
        dsimp only [C_p]
        nlinarith [Real.rpow_nonneg hT_pos.le (1 / 2 : ℝ), sq_nonneg (Real.log T)]

private lemma norm_zero_and_prime_shift_le {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t₀ : ℝ, t₀ ∈ Set.Icc (1 / 2 : ℝ) 1 →
      ∀ T T' : ℝ, 100 ≤ T → T ≤ T' → T' ≤ T + 1 →
        ‖(∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T).filter (0 < ·.im),
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
              RiemannZeta.functionalFactor (1 - ρ)) -
          ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (t₀ < ·.im),
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
              RiemannZeta.functionalFactor (1 - ρ)‖ +
        ‖(∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi * ξ)⌋₊,
            (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ))) -
          ∑ n ∈ Finset.Icc 1 ⌊T' / (2 * Real.pi * ξ)⌋₊,
            (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ))‖ ≤
          C * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
  obtain ⟨C_z, hC_z, hz⟩ := norm_zero_shift_le hξ
  obtain ⟨C_p, hC_p, hp⟩ := norm_prime_shift_le hξ
  refine ⟨C_z + C_p, by positivity, fun t₀ ht₀ T T' hT hTlo hThi ↦ ?_⟩
  linarith [hz t₀ ht₀ T T' hT hTlo hThi, hp T T' hT hTlo hThi]

/-! ### Section 2: Main theorem, smoothed corollary, Big-O bounds, and literal-threshold disproof -/

/-- **Twisted von Mangoldt explicit duality**: for every
`ξ > 0` and every `T ≥ 100`, the twisted sum over zeta zeros `0 < Im ρ ≤ T` plus the twisted
von Mangoldt sum over `1 ≤ n ≤ T / (2π ξ)` is `O_ξ(T ^ (1 / 2) * (log T) ^ 2)`. -/
theorem thm_vonMangoldt_twist {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 100 ≤ T →
      ‖(∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T).filter (0 < ·.im),
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
            RiemannZeta.functionalFactor (1 - ρ)) +
        ∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi * ξ)⌋₊,
          (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ))‖ ≤
        C * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
  obtain ⟨t₀, ht₀, hno_t₀⟩ := exists_good_bottom_height
  obtain ⟨C_hor, hC_hor, hhor⟩ := RiemannZeta.exists_good_height_and_logDeriv_bound_neg_one
  obtain ⟨C_R, _, hR⟩ := norm_right_edge_sub_prime_le hξ
  obtain ⟨M_bot, _, hbot⟩ := norm_bottom_edge_le hξ ht₀ hno_t₀
  obtain ⟨M_left, _, hleft⟩ := norm_left_edge_le hξ
  obtain ⟨C_top, _, htop⟩ := norm_top_edge_le hξ
  obtain ⟨C_sh, _, hsh⟩ := norm_zero_and_prime_shift_le hξ
  set C_tot : ℝ := C_R + (2 * Real.pi)⁻¹ * (M_bot + M_left) +
      (2 * Real.pi)⁻¹ * C_top * C_hor + C_sh + 1
  refine ⟨C_tot, by positivity, fun T hT ↦ ?_⟩
  obtain ⟨T', hTlo, hThi, hno_T', hhor_bd⟩ := hhor T (by linarith)
  have hT_pos : 0 < T := by linarith
  have hT'_ge100 : 100 ≤ T' := by linarith
  have hlog100 : 1 < Real.log 100 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogT_gt1 : 1 < Real.log T := hlog100.trans_le (Real.log_le_log (by norm_num) hT)
  have hlogT'_gt1 : 1 < Real.log T' :=
    hlog100.trans_le (Real.log_le_log (by norm_num) hT'_ge100)
  set c : ℝ := 1 + 1 / Real.log T'
  have hc1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos (by linarith : 0 < Real.log T')]
  have hc2 : c < 2 := by
    dsimp only [c]; linarith [(div_lt_one (by linarith : 0 < Real.log T')).mpr hlogT'_gt1]
  have hcont_id := rect_contour_twist_identity hξ (by linarith [ht₀.1])
    (by linarith [ht₀.2]) hc1 hno_t₀ hno_T'
  have hR_bd := hR t₀ ht₀ T T' hT hTlo hThi
  have hbot_bd := hbot c hc1.le hc2.le
  have hleft_bd := hleft t₀ ht₀ T' hT'_ge100
  have htop_bd := htop T T' C_hor hC_hor hT hTlo hThi (fun σ h1 h2 ↦ (hhor_bd σ h1 h2).1)
  have hsh_bd := hsh t₀ ht₀ T T' hT hTlo hThi
  set Z_T := ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T).filter (0 < ·.im),
    (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
      RiemannZeta.functionalFactor (1 - ρ)
  set Z_cont := ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (t₀ < ·.im),
    (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
      RiemannZeta.functionalFactor (1 - ρ)
  set P_T := ∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi * ξ)⌋₊,
    (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ))
  set P_T' := ∑ n ∈ Finset.Icc 1 ⌊T' / (2 * Real.pi * ξ)⌋₊,
    (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ))
  set I_bot := ∫ σ in (-1 : ℝ)..c, twistIntegrand ξ ((σ : ℂ) + (t₀ : ℂ) * I)
  set I_top := ∫ σ in (-1 : ℝ)..c, twistIntegrand ξ ((σ : ℂ) + (T' : ℂ) * I)
  set I_right := ∫ t in t₀..T', twistIntegrand ξ ((c : ℂ) + (t : ℂ) * I)
  set I_left := ∫ t in t₀..T', twistIntegrand ξ (-1 + (t : ℂ) * I)
  have hsum_id : Z_T + P_T =
      (Z_T - Z_cont) + (P_T - P_T') + (((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right + P_T') +
      (2 * (Real.pi : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left) := by
    linear_combination hcont_id
  have hnorm_2piI : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have h1_le_prod : (1 : ℝ) ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) (by norm_num))
      (one_le_pow₀ hlogT_gt1.le)
  have htri : ‖Z_T + P_T‖ ≤
      (‖Z_T - Z_cont‖ + ‖P_T - P_T'‖) +
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right + P_T'‖ +
      (2 * Real.pi)⁻¹ * (‖I_bot‖ + ‖I_top‖ + ‖I_left‖) := by
    rw [hsum_id]
    calc ‖(Z_T - Z_cont) + (P_T - P_T') + (((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right + P_T') +
          (2 * (Real.pi : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left)‖
        ≤ ‖(Z_T - Z_cont) + (P_T - P_T') + (((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right + P_T')‖ +
            ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left)‖ := norm_add_le _ _
      _ ≤ (‖Z_T - Z_cont‖ + ‖P_T - P_T'‖) + ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right + P_T'‖ +
            (2 * Real.pi)⁻¹ * (‖I_bot‖ + ‖I_top‖ + ‖I_left‖) := by
          gcongr
          · exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          · rw [norm_mul, hnorm_2piI]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ‖I_bot - I_top - I * I_left‖
                ≤ ‖I_bot - I_top‖ + ‖I * I_left‖ := norm_sub_le _ _
              _ ≤ (‖I_bot‖ + ‖I_top‖) + ‖I_left‖ := by
                  rw [norm_mul, Complex.norm_I, one_mul]; gcongr; exact norm_sub_le _ _
  have hML_bd : (2 * Real.pi)⁻¹ * (M_bot + M_left) ≤
      (2 * Real.pi)⁻¹ * (M_bot + M_left) * (T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) :=
    le_mul_of_one_le_right (by positivity) h1_le_prod
  have h2pi_nn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hR_le : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right + P_T'‖ ≤
      C_R * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := hR_bd
  have hbot_le : ‖I_bot‖ ≤ M_bot := hbot_bd
  have hleft_le : ‖I_left‖ ≤ M_left := hleft_bd
  have htop_le : ‖I_top‖ ≤ C_top * C_hor * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := htop_bd
  dsimp only [C_tot]
  nlinarith [Real.rpow_nonneg hT_pos.le (1 / 2 : ℝ), sq_nonneg (Real.log T)]

private lemma intervalIntegrable_deriv_mul_step {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B)
    {a b : ℝ} {P : ℝ → Prop} [DecidablePred P] (hP : MeasurableSet {u : ℝ | P u}) (c : ℂ) :
    IntervalIntegrable (fun u : ℝ ↦ deriv B u * (if P u then c else 0)) volume a b := by
  have hint_d : IntervalIntegrable (fun u : ℝ ↦ ‖deriv B u‖ * ‖c‖) volume a b :=
    (((hB.continuous_deriv (by simp)).norm).intervalIntegrable a b).mul_const _
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ deriv B u * (if P u then c else 0))
      (volume.restrict (Set.uIoc a b)) :=
    ((hB.continuous_deriv (by simp)).measurable.mul
      (Measurable.ite hP measurable_const measurable_const)).aestronglyMeasurable
  refine hint_d.mono_fun' hmeas (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [norm_mul]; split_ifs
  · exact le_rfl
  · rw [norm_zero, mul_zero]; positivity

private lemma smooth_step_ftc_eq {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B) {u₁ u₂ v : ℝ}
    (hu₁₂ : u₁ ≤ u₂) (hsupp : ∀ u : ℝ, u ∉ Set.Icc u₁ u₂ → B u = 0) (hv : v ≤ u₂) :
    B v = - ∫ u in u₁..u₂, deriv B u * (if v ≤ u then (1 : ℂ) else 0) := by
  have hB_diff : Differentiable ℝ B := hB.differentiable (by simp)
  have hBu₁ : B u₁ = 0 := by
    have htend : Tendsto B (𝓝[<] u₁) (𝓝 (B u₁)) :=
      hB.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : B =ᶠ[𝓝[<] u₁] 0 :=
      Eventually.mono self_mem_nhdsWithin fun u hu ↦ hsupp u fun hmem ↦ not_le.mpr hu hmem.1
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)
  have hBu₂ : B u₂ = 0 := by
    have htend : Tendsto B (𝓝[>] u₂) (𝓝 (B u₂)) :=
      hB.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : B =ᶠ[𝓝[>] u₂] 0 :=
      Eventually.mono self_mem_nhdsWithin fun u hu ↦ hsupp u fun hmem ↦ not_le.mpr hu hmem.2
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)
  have hderiv_int : ∀ a b : ℝ,
      IntervalIntegrable (fun u : ℝ ↦ deriv B u * (if v ≤ u then (1 : ℂ) else 0)) volume a b :=
    fun a b ↦ intervalIntegrable_deriv_mul_step hB measurableSet_Ici (1 : ℂ)
  have hftc : ∀ a b : ℝ, ∫ u in a..b, deriv B u = B b - B a := fun a b ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ (hB_diff u).hasDerivAt)
      ((hB.continuous_deriv (by simp)).intervalIntegrable a b)
  rcases le_or_gt v u₁ with hvu₁ | hu₁v
  · have hBv : B v = 0 := by
      rcases eq_or_lt_of_le hvu₁ with rfl | hlt
      · exact hBu₁
      · exact hsupp v fun hmem ↦ not_le.mpr hlt hmem.1
    have hcongr : ∫ u in u₁..u₂, deriv B u * (if v ≤ u then (1 : ℂ) else 0) =
        ∫ u in u₁..u₂, deriv B u := by
      rw [intervalIntegral.integral_of_le hu₁₂, intervalIntegral.integral_of_le hu₁₂]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        rw [ite_eq_left (hvu₁.trans hu.1.le), mul_one]
    rw [hBv, hcongr, hftc u₁ u₂, hBu₁, hBu₂, sub_zero, neg_zero]
  · have hsplit : ∫ u in u₁..u₂, deriv B u * (if v ≤ u then (1 : ℂ) else 0) =
        (∫ u in u₁..v, deriv B u * (if v ≤ u then (1 : ℂ) else 0)) +
        (∫ u in v..u₂, deriv B u * (if v ≤ u then (1 : ℂ) else 0)) :=
      (intervalIntegral.integral_add_adjacent_intervals (hderiv_int u₁ v) (hderiv_int v u₂)).symm
    have hleft0 : ∫ u in u₁..v, deriv B u * (if v ≤ u then (1 : ℂ) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hu₁v.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        rw [ite_eq_right (not_le.mpr hu.2), mul_zero]
    have hright_eq : ∫ u in v..u₂, deriv B u * (if v ≤ u then (1 : ℂ) else 0) = -B v := by
      have hcongr : ∫ u in v..u₂, deriv B u * (if v ≤ u then (1 : ℂ) else 0) =
          ∫ u in v..u₂, deriv B u := by
        rw [intervalIntegral.integral_of_le hv, intervalIntegral.integral_of_le hv]
        exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
          rw [ite_eq_left hu.1.le, mul_one]
      rw [hcongr, hftc v u₂, hBu₂, zero_sub]
    rw [hsplit, hleft0, hright_eq, zero_add, neg_neg]

private lemma filter_zetaZerosInBox_le_eq {M u u₂ : ℝ} (hM : 0 < M) (hu : u ≤ u₂) :
    ((RiemannZeta.zetaZerosInBox 0 (M * u₂)).filter (0 < ·.im)).filter (·.im ≤ M * u) =
      (RiemannZeta.zetaZerosInBox 0 (M * u)).filter (0 < ·.im) := by
  ext ρ
  simp only [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox]
  constructor
  · rintro ⟨⟨⟨hζ, hlo, hhi, _⟩, h0⟩, hle⟩
    exact ⟨⟨hζ, hlo, hhi, by rw [abs_of_pos h0]; exact hle⟩, h0⟩
  · rintro ⟨⟨hζ, hlo, hhi, hle⟩, h0⟩
    have hle' : ρ.im ≤ M * u := by rwa [abs_of_pos h0] at hle
    exact ⟨⟨⟨hζ, hlo, hhi, by rw [abs_of_pos h0]; exact hle'.trans (by gcongr)⟩, h0⟩, hle'⟩

private lemma smooth_twist_sum_eq_neg_integral {ξ u₁ u₂ X : ℝ} (hξ : 0 < ξ) (hu₁₂ : u₁ ≤ u₂)
    (hX_pos : 0 < X) {a : ℕ → ℂ} {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B)
    (hB_supp : ∀ u : ℝ, u ∉ Set.Icc u₁ u₂ → B u = 0)
    (hprime_eq : (∑' n : ℕ, a n * B ((n : ℝ) / X)) =
      - ∫ u in u₁..u₂, deriv B u * ∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, a n) :
    let zterm : ℂ → ℂ := fun ρ ↦
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) * RiemannZeta.functionalFactor (1 - ρ)
    (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (2 * Real.pi * ξ * X * u₂)).filter (0 < ·.im),
        zterm ρ * B (ρ.im / (2 * Real.pi * ξ * X))) +
      (∑' n : ℕ, a n * B ((n : ℝ) / X)) =
      - ∫ u in u₁..u₂, deriv B u *
        ((∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (2 * Real.pi * ξ * X * u)).filter (0 < ·.im),
            zterm ρ) +
          ∑ n ∈ Finset.Icc 1 ⌊(2 * Real.pi * ξ * X * u) / (2 * Real.pi * ξ)⌋₊, a n) := by
  classical
  intro zterm
  set Z_X : Finset ℂ := (RiemannZeta.zetaZerosInBox 0 (2 * Real.pi * ξ * X * u₂)).filter (0 < ·.im)
  have h2piξX_pos : 0 < 2 * Real.pi * ξ * X := by positivity
  have hint_ρ : ∀ ρ ∈ Z_X, IntervalIntegrable
      (fun u : ℝ ↦ deriv B u * (if ρ.im ≤ 2 * Real.pi * ξ * X * u then zterm ρ else 0))
      volume u₁ u₂ := fun ρ _ ↦
    intervalIntegrable_deriv_mul_step hB
      (measurableSet_le measurable_const (measurable_const.mul measurable_id)) (zterm ρ)
  have hz_ftc_sum :
      ∑ ρ ∈ Z_X, zterm ρ * B (ρ.im / (2 * Real.pi * ξ * X)) =
        - ∫ u in u₁..u₂, deriv B u *
          ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (2 * Real.pi * ξ * X * u)).filter (0 < ·.im),
            zterm ρ := by
    have hterm_eq : ∀ ρ ∈ Z_X,
        zterm ρ * B (ρ.im / (2 * Real.pi * ξ * X)) =
          - ∫ u in u₁..u₂, deriv B u *
            (if ρ.im ≤ 2 * Real.pi * ξ * X * u then zterm ρ else 0) := by
      intro ρ hρ
      rw [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox] at hρ
      have hv_le : ρ.im / (2 * Real.pi * ξ * X) ≤ u₂ := by
        rw [div_le_iff₀ h2piξX_pos]
        have h1 := hρ.1.2.2.2; rw [abs_of_pos hρ.2] at h1; linarith
      rw [smooth_step_ftc_eq hB hu₁₂ hB_supp hv_le, mul_neg,
        ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      by_cases hle : ρ.im / (2 * Real.pi * ξ * X) ≤ u
      · have hle' : ρ.im ≤ 2 * Real.pi * ξ * X * u :=
          ((div_le_iff₀ h2piξX_pos).mp hle).trans_eq (by ring)
        simp only [hle, hle', ↓reduceIte]; ring
      · have hgt' : ¬ (ρ.im ≤ 2 * Real.pi * ξ * X * u) := fun h ↦
          hle ((div_le_iff₀ h2piξX_pos).mpr (h.trans_eq (by ring)))
        simp only [hle, hgt', ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_neg_distrib,
      ← intervalIntegral.integral_finsetSum hint_ρ]
    congr 1
    rw [intervalIntegral.integral_of_le hu₁₂, intervalIntegral.integral_of_le hu₁₂]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter, filter_zetaZerosInBox_le_eq h2piξX_pos hu.2]
  have hint_z : IntervalIntegrable (fun u : ℝ ↦ deriv B u *
      ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (2 * Real.pi * ξ * X * u)).filter (0 < ·.im),
        zterm ρ) volume u₁ u₂ := by
    have hint_sum := IntervalIntegrable.sum Z_X hint_ρ
    rw [Finset.sum_fn] at hint_sum
    refine hint_sum.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with u hu
    rw [Set.uIoc_of_le hu₁₂] at hu
    rw [← Finset.mul_sum, ← Finset.sum_filter, filter_zetaZerosInBox_le_eq h2piξX_pos hu.2]
  have hint_p : IntervalIntegrable (fun u : ℝ ↦ deriv B u *
      ∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, a n) volume u₁ u₂ := by
    have hint_sum : IntervalIntegrable (fun u : ℝ ↦ ‖deriv B u‖ *
        (∑ n ∈ Finset.Ioc 0 ⌊X * u₂⌋₊, ‖a n‖)) volume u₁ u₂ :=
      (((hB.continuous_deriv (by simp)).norm).intervalIntegrable u₁ u₂).mul_const _
    have hfl : Measurable (fun u : ℝ ↦ ⌊X * u⌋₊) := (measurable_id.const_mul X).nat_floor
    have hmeas_p : Measurable (fun u : ℝ ↦ ∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, a n) :=
      Measurable.comp (g := fun m : ℕ ↦ ∑ n ∈ Finset.Ioc 0 m, a n) measurable_from_nat hfl
    have hmeas : AEStronglyMeasurable
        (fun u : ℝ ↦ deriv B u * ∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, a n)
        (volume.restrict (Set.uIoc u₁ u₂)) :=
      ((hB.continuous_deriv (by simp)).measurable.mul hmeas_p).aestronglyMeasurable
    refine hint_sum.mono_fun' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [Set.uIoc_of_le hu₁₂] at hu
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun _ _ _ ↦ norm_nonneg _))
      (norm_nonneg _)
    rw [Finset.mem_Ioc] at hn ⊢
    exact ⟨hn.1, hn.2.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left hu.2 hX_pos.le))⟩
  rw [hz_ftc_sum, hprime_eq, ← neg_add, ← intervalIntegral.integral_add hint_z hint_p]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have heq_Xu : (2 * Real.pi * ξ * X * u) / (2 * Real.pi * ξ) = X * u := by
    field_simp [Real.pi_ne_zero, hξ.ne']
  have hset : Finset.Ioc 0 ⌊X * u⌋₊ = Finset.Icc 1 ⌊X * u⌋₊ := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [heq_Xu, hset, ← mul_add]

private lemma norm_smooth_twist_integral_le {ξ u₁ u₂ X C_thm : ℝ} (hξ : 0 < ξ)
    (hu₁ : 0 < u₁) (hu₁₂ : u₁ ≤ u₂) (hX2 : 2 ≤ X)
    (hX_u1 : 100 / (2 * Real.pi * ξ * u₁) ≤ X) (hC_thm : 0 < C_thm)
    {a : ℕ → ℂ} {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B)
    (hthm : ∀ T : ℝ, 100 ≤ T →
      ‖(∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T).filter (0 < ·.im),
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
            RiemannZeta.functionalFactor (1 - ρ)) +
        ∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi * ξ)⌋₊, a n‖ ≤
        C_thm * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) :
    let zterm : ℂ → ℂ := fun ρ ↦
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) * RiemannZeta.functionalFactor (1 - ρ)
    let K_log : ℝ := |Real.log (2 * Real.pi * ξ * u₂)| / Real.log 2 + 1
    ‖∫ u in u₁..u₂, deriv B u *
        ((∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (2 * Real.pi * ξ * X * u)).filter (0 < ·.im),
            zterm ρ) +
          ∑ n ∈ Finset.Icc 1 ⌊(2 * Real.pi * ξ * X * u) / (2 * Real.pi * ξ)⌋₊, a n)‖ ≤
      (∫ u in u₁..u₂, ‖deriv B u‖) *
        (C_thm * (2 * Real.pi * ξ * u₂) ^ (1 / 2 : ℝ) * K_log ^ 2) *
        X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 := by
  classical
  intro zterm K_log
  have hX_pos : 0 < X := by linarith
  have hu₂_pos : 0 < u₂ := hu₁.trans_le hu₁₂
  have h2piξX_pos : 0 < 2 * Real.pi * ξ * X := by positivity
  set Z_X : Finset ℂ := (RiemannZeta.zetaZerosInBox 0 (2 * Real.pi * ξ * X * u₂)).filter (0 < ·.im)
  have hpt_bd : ∀ u ∈ Set.Icc u₁ u₂,
      ‖deriv B u *
        ((∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (2 * Real.pi * ξ * X * u)).filter (0 < ·.im),
            zterm ρ) +
          ∑ n ∈ Finset.Icc 1 ⌊(2 * Real.pi * ξ * X * u) / (2 * Real.pi * ξ)⌋₊, a n)‖ ≤
        ‖deriv B u‖ *
          (C_thm * (2 * Real.pi * ξ * u₂) ^ (1 / 2 : ℝ) * K_log ^ 2 *
            X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2) := by
    intro u hu
    have h100_le : 100 ≤ 2 * Real.pi * ξ * X * u := by
      have h100_u1 : 100 ≤ 2 * Real.pi * ξ * X * u₁ := by
        rw [div_le_iff₀ (by positivity)] at hX_u1; linarith
      calc (100 : ℝ) ≤ 2 * Real.pi * ξ * X * u₁ := h100_u1
        _ ≤ 2 * Real.pi * ξ * X * u := by gcongr; exact hu.1
    have hT_u := hthm (2 * Real.pi * ξ * X * u) h100_le
    have hle_u2 : 2 * Real.pi * ξ * X * u ≤ (2 * Real.pi * ξ * u₂) * X := by
      have : 2 * Real.pi * ξ * X * u ≤ 2 * Real.pi * ξ * X * u₂ := by gcongr; exact hu.2
      linarith
    have hpow_u : (2 * Real.pi * ξ * X * u) ^ (1 / 2 : ℝ) ≤
        (2 * Real.pi * ξ * u₂) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) :=
      (Real.rpow_le_rpow (by positivity) hle_u2 (by norm_num)).trans_eq
        (Real.mul_rpow (by positivity) hX_pos.le)
    have hlog_u : Real.log (2 * Real.pi * ξ * X * u) ≤ K_log * Real.log X :=
      (Real.log_le_log (by positivity) hle_u2).trans (real_log_mul_le' (by positivity) hX2)
    have hlog_nn : 0 ≤ Real.log (2 * Real.pi * ξ * X * u) := Real.log_nonneg (by linarith)
    have hsq_u : (Real.log (2 * Real.pi * ξ * X * u)) ^ 2 ≤ K_log ^ 2 * (Real.log X) ^ 2 :=
      (pow_le_pow_left₀ hlog_nn hlog_u 2).trans_eq (by ring)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left (hT_u.trans ?_) (norm_nonneg _)
    calc C_thm * (2 * Real.pi * ξ * X * u) ^ (1 / 2 : ℝ) *
          (Real.log (2 * Real.pi * ξ * X * u)) ^ 2
        ≤ C_thm * ((2 * Real.pi * ξ * u₂) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) *
            (K_log ^ 2 * (Real.log X) ^ 2) := by gcongr
      _ = C_thm * (2 * Real.pi * ξ * u₂) ^ (1 / 2 : ℝ) * K_log ^ 2 *
            X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 := by ring
  have hint_norm_rhs : IntervalIntegrable (fun u : ℝ ↦ ‖deriv B u‖ *
      (C_thm * (2 * Real.pi * ξ * u₂) ^ (1 / 2 : ℝ) * K_log ^ 2 *
        X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2)) volume u₁ u₂ :=
    (((hB.continuous_deriv (by simp)).norm).intervalIntegrable u₁ u₂).mul_const _
  have hint_norm_lhs : IntervalIntegrable (fun u : ℝ ↦ ‖deriv B u *
      ((∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (2 * Real.pi * ξ * X * u)).filter (0 < ·.im),
          zterm ρ) +
        ∑ n ∈ Finset.Icc 1 ⌊(2 * Real.pi * ξ * X * u) / (2 * Real.pi * ξ)⌋₊, a n)‖)
      volume u₁ u₂ := by
    have hmeas_z : Measurable (fun u : ℝ ↦
        ∑ ρ ∈ Z_X, if ρ.im ≤ 2 * Real.pi * ξ * X * u then zterm ρ else 0) :=
      Finset.measurable_sum Z_X fun ρ _ ↦ Measurable.ite
        (measurableSet_le measurable_const (measurable_const.mul measurable_id))
        measurable_const measurable_const
    have hfl : Measurable (fun u : ℝ ↦ ⌊X * u⌋₊) := (measurable_id.const_mul X).nat_floor
    have hmeas_p : Measurable (fun u : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊X * u⌋₊, a n) :=
      Measurable.comp (g := fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, a n) measurable_from_nat hfl
    have hcongr_ae :
        (fun u : ℝ ↦ ‖deriv B u *
          ((∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (2 * Real.pi * ξ * X * u)).filter (0 < ·.im),
              zterm ρ) +
            ∑ n ∈ Finset.Icc 1 ⌊(2 * Real.pi * ξ * X * u) / (2 * Real.pi * ξ)⌋₊, a n)‖)
        =ᶠ[ae (volume.restrict (Set.uIoc u₁ u₂))]
        (fun u : ℝ ↦ ‖deriv B u *
          ((∑ ρ ∈ Z_X, if ρ.im ≤ 2 * Real.pi * ξ * X * u then zterm ρ else 0) +
            ∑ n ∈ Finset.Icc 1 ⌊X * u⌋₊, a n)‖) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with u hu
      rw [Set.uIoc_of_le hu₁₂] at hu
      have heq_Xu : (2 * Real.pi * ξ * X * u) / (2 * Real.pi * ξ) = X * u := by
        field_simp [Real.pi_ne_zero, hξ.ne']
      rw [heq_Xu, ← Finset.sum_filter, filter_zetaZerosInBox_le_eq h2piξX_pos hu.2]
    refine hint_norm_rhs.mono_fun'
      ((((hB.continuous_deriv (by simp)).measurable.mul
        (hmeas_z.add hmeas_p)).norm).aestronglyMeasurable.congr hcongr_ae.symm) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [Set.uIoc_of_le hu₁₂] at hu
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hpt_bd u ⟨hu.1.le, hu.2⟩
  calc _ ≤ ∫ u in u₁..u₂, ‖deriv B u * _‖ :=
        intervalIntegral.norm_integral_le_integral_norm hu₁₂
    _ ≤ ∫ u in u₁..u₂, ‖deriv B u‖ *
          (C_thm * (2 * Real.pi * ξ * u₂) ^ (1 / 2 : ℝ) * K_log ^ 2 *
            X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2) :=
        intervalIntegral.integral_mono_on hu₁₂ hint_norm_lhs hint_norm_rhs hpt_bd
    _ = (∫ u in u₁..u₂, ‖deriv B u‖) *
          (C_thm * (2 * Real.pi * ξ * u₂) ^ (1 / 2 : ℝ) * K_log ^ 2) *
          X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 := by
        rw [intervalIntegral.integral_mul_const]; ring

/-- **Smoothed twisted von Mangoldt duality** (Corollary 3.2, repaired threshold):
for any `ξ > 0`, any smooth compactly supported test function `B` on `(0, ∞)`, and every
`X ≥ max 2 (100 * ξ⁻¹)`, the smoothed zero sum plus smoothed twisted prime sum is
`O_{ξ, B}(X ^ (1 / 2) * (log X) ^ 2)`. -/
theorem cor_vonMangoldt_twist {ξ : ℝ} (hξ : 0 < ξ)
    {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B) (hcomp : HasCompactSupport B)
    (hsupp : tsupport B ⊆ Set.Ioi 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, max 2 (100 * ξ⁻¹) ≤ X →
      ‖(∑' ρ : ℂ,
          if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
              RiemannZeta.functionalFactor (1 - ρ) *
              B (ρ.im / (2 * Real.pi * ξ * X))
          else 0) +
        ∑' n : ℕ, (Λ n : ℂ) *
          Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ)) * B ((n : ℝ) / X)‖ ≤
        C * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 := by
  classical
  let a : ℕ → ℂ := fun n ↦ (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ))
  have ha0 : a 0 = 0 := by simp [a, ArithmeticFunction.map_zero]
  obtain ⟨u₁, u₂, hu₁, hu₁₂, hB_supp, habel⟩ :=
    DirichletCharacter.exists_smooth_abel_summation ha0 hB hcomp hsupp
  obtain ⟨C_thm, hC_thm, hthm⟩ := thm_vonMangoldt_twist hξ
  obtain ⟨M_B, hM_B⟩ := isCompact_Icc.exists_bound_of_continuousOn hB.continuous.continuousOn
  have hB_bd : ∀ u : ℝ, ‖B u‖ ≤ max M_B 0 := fun u ↦ by
    by_cases hu : u ∈ Set.Icc u₁ u₂
    · exact (hM_B u hu).trans (le_max_left _ _)
    · rw [hB_supp u hu, norm_zero]; exact le_max_right _ _
  have hu₂_pos : 0 < u₂ := hu₁.trans_le hu₁₂
  set I_B : ℝ := ∫ u in u₁..u₂, ‖deriv B u‖
  have hI_B_nn : 0 ≤ I_B := intervalIntegral.integral_nonneg hu₁₂ fun _ _ ↦ norm_nonneg _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K_log : ℝ := |Real.log (2 * Real.pi * ξ * u₂)| / Real.log 2 + 1
  set C_large : ℝ := I_B * (C_thm * (2 * Real.pi * ξ * u₂) ^ (1 / 2 : ℝ) * K_log ^ 2)
  set X₀ : ℝ := max 2 (max (100 * ξ⁻¹) (100 / (2 * Real.pi * ξ * u₁)))
  set Z₀ : Finset ℂ := (RiemannZeta.zetaZerosInBox 0 (2 * Real.pi * ξ * X₀ * u₂)).filter (0 < ·.im)
  set M_Z : ℝ := max M_B 0 * ∑ ρ ∈ Z₀,
    ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) * RiemannZeta.functionalFactor (1 - ρ)‖
  set M_P : ℝ := max M_B 0 * ∑ n ∈ Finset.Icc 1 ⌊X₀ * u₂⌋₊, Λ n
  set C_small : ℝ := (M_Z + M_P) / ((2 : ℝ) ^ (1 / 2 : ℝ) * (Real.log 2) ^ 2)
  refine ⟨max C_large C_small + 1, by positivity, fun X hX ↦ ?_⟩
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hX_pos : 0 < X := by linarith
  have hX_log2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  set Z_X : Finset ℂ := (RiemannZeta.zetaZerosInBox 0 (2 * Real.pi * ξ * X * u₂)).filter (0 < ·.im)
  let zterm : ℂ → ℂ := fun ρ ↦
    (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) * RiemannZeta.functionalFactor (1 - ρ)
  have hz_tsum_eq :
      (∑' ρ : ℂ,
        if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
          zterm ρ * B (ρ.im / (2 * Real.pi * ξ * X))
        else 0) =
        ∑ ρ ∈ Z_X, zterm ρ * B (ρ.im / (2 * Real.pi * ξ * X)) := by
    rw [tsum_eq_sum (s := Z_X)]
    · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      rw [Finset.mem_filter] at hρ
      rw [ite_eq_left ⟨(RiemannZeta.mem_zetaZerosInBox.mp hρ.1).1,
        RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ.1⟩]
    · intro ρ hρ
      by_cases hcond : riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1
      · rw [ite_eq_left hcond]
        by_contra hne
        have hB_ne : B (ρ.im / (2 * Real.pi * ξ * X)) ≠ 0 := fun h0 ↦ hne (by simp [h0])
        have hmem_Icc : ρ.im / (2 * Real.pi * ξ * X) ∈ Set.Icc u₁ u₂ := by
          by_contra hnot; exact hB_ne (hB_supp _ hnot)
        have him_pos : 0 < ρ.im :=
          (div_pos_iff_of_pos_right (by positivity)).mp (hu₁.trans_le hmem_Icc.1)
        have him_le : ρ.im ≤ 2 * Real.pi * ξ * X * u₂ := by
          have := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi * ξ * X)).mp hmem_Icc.2; linarith
        exact hρ (Finset.mem_filter.mpr ⟨RiemannZeta.mem_zetaZerosInBox.mpr
          ⟨hcond.1, hcond.2.1.le, hcond.2.2.le, by rw [abs_of_pos him_pos]; exact him_le⟩,
          him_pos⟩)
      · rw [ite_eq_right hcond]
  rcases le_or_gt X₀ X with hX_ge | hX_lt
  · have hcomb := smooth_twist_sum_eq_neg_integral hξ hu₁₂ hX_pos hB hB_supp (habel hX_pos).2
    have hnorm_le := norm_smooth_twist_integral_le hξ hu₁ hu₁₂ hX2
      (((le_max_right _ _).trans (le_max_right _ _)).trans hX_ge) hC_thm hB hthm
    dsimp only at hcomb hnorm_le
    rw [hz_tsum_eq, hcomb, norm_neg]
    refine hnorm_le.trans ?_
    have : C_large ≤ max C_large C_small + 1 := (le_max_left _ _).trans (by linarith)
    gcongr
  · have hz_sub : Z_X ⊆ Z₀ := fun ρ hρ ↦ by
      rw [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox] at hρ ⊢
      exact ⟨⟨hρ.1.1, hρ.1.2.1, hρ.1.2.2.1, hρ.1.2.2.2.trans (by gcongr)⟩, hρ.2⟩
    have hz_bd : ‖∑ ρ ∈ Z_X, zterm ρ * B (ρ.im / (2 * Real.pi * ξ * X))‖ ≤ M_Z := by
      calc ‖∑ ρ ∈ Z_X, zterm ρ * B (ρ.im / (2 * Real.pi * ξ * X))‖
          ≤ ∑ ρ ∈ Z_X, ‖zterm ρ * B (ρ.im / (2 * Real.pi * ξ * X))‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ Z_X, max M_B 0 * ‖zterm ρ‖ := by
            refine Finset.sum_le_sum fun ρ _ ↦ ?_
            rw [norm_mul, mul_comm (max M_B 0) _]
            exact mul_le_mul_of_nonneg_left (hB_bd _) (norm_nonneg _)
        _ ≤ ∑ ρ ∈ Z₀, max M_B 0 * ‖zterm ρ‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hz_sub fun _ _ _ ↦ by positivity
        _ = M_Z := (Finset.mul_sum _ _ _).symm
    have hp_tsum_eq :
        ∑' n : ℕ, a n * B ((n : ℝ) / X) =
          ∑ n ∈ Finset.Icc 1 ⌊X₀ * u₂⌋₊, a n * B ((n : ℝ) / X) := by
      rw [tsum_eq_sum (s := Finset.Icc 1 ⌊X₀ * u₂⌋₊)]
      intro n hn
      rw [Finset.mem_Icc] at hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [a, ArithmeticFunction.map_zero]
      · have hnot : ⌊X₀ * u₂⌋₊ < n := by omega
        have hgt_X : u₂ < (n : ℝ) / X :=
          (lt_div_iff₀ hX_pos).mpr (by nlinarith [Nat.lt_of_floor_lt hnot])
        rw [hB_supp _ fun hmem ↦ not_le.mpr hgt_X hmem.2, mul_zero]
    have hp_bd : ‖∑' n : ℕ, a n * B ((n : ℝ) / X)‖ ≤ M_P := by
      rw [hp_tsum_eq]
      calc ‖∑ n ∈ Finset.Icc 1 ⌊X₀ * u₂⌋₊, a n * B ((n : ℝ) / X)‖
          ≤ ∑ n ∈ Finset.Icc 1 ⌊X₀ * u₂⌋₊, ‖a n * B ((n : ℝ) / X)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊X₀ * u₂⌋₊, max M_B 0 * Λ n := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            have ha_norm : ‖a n‖ = Λ n := by
              dsimp only [a]
              rw [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
                show -2 * (Real.pi : ℂ) * I * ((n : ℝ) * ξ : ℂ) =
                  ((-2 * Real.pi * ((n : ℝ) * ξ) : ℝ) : ℂ) * I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
            rw [norm_mul, ha_norm, mul_comm (max M_B 0) _]
            exact mul_le_mul_of_nonneg_left (hB_bd _) ArithmeticFunction.vonMangoldt_nonneg
        _ = M_P := (Finset.mul_sum _ _ _).symm
    have hdenom : (2 : ℝ) ^ (1 / 2 : ℝ) * (Real.log 2) ^ 2 ≤
        X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 :=
      mul_le_mul (Real.rpow_le_rpow (by norm_num) hX2 (by norm_num))
        (by gcongr) (by positivity) (by positivity)
    have hMZP_nn : 0 ≤ M_Z + M_P := add_nonneg
      (mul_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      (mul_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ ↦
        ArithmeticFunction.vonMangoldt_nonneg))
    rw [hz_tsum_eq]
    calc ‖(∑ ρ ∈ Z_X, zterm ρ * B (ρ.im / (2 * Real.pi * ξ * X))) +
            ∑' n : ℕ, a n * B ((n : ℝ) / X)‖
        ≤ ‖∑ ρ ∈ Z_X, zterm ρ * B (ρ.im / (2 * Real.pi * ξ * X))‖ +
            ‖∑' n : ℕ, a n * B ((n : ℝ) / X)‖ := norm_add_le _ _
      _ ≤ M_Z + M_P := add_le_add hz_bd hp_bd
      _ ≤ (M_Z + M_P) * ((X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2) /
            ((2 : ℝ) ^ (1 / 2 : ℝ) * (Real.log 2) ^ 2)) :=
          le_mul_of_one_le_right hMZP_nn ((one_le_div (by positivity)).mpr hdenom)
      _ = C_small * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 := by dsimp only [C_small]; ring
      _ ≤ (max C_large C_small + 1) * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 := by
          have : C_small ≤ max C_large C_small + 1 := (le_max_right _ _).trans (by linarith)
          gcongr

/-- Asymptotic `=O[Filter.atTop]` form of `Papers.arxiv_2303_09510.cor_vonMangoldt_twist`
with rate `X ^ (1 / 2) * (log X) ^ 2`. -/
theorem cor_vonMangoldt_twist_isBigO {ξ : ℝ} (hξ : 0 < ξ)
    {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B) (hcomp : HasCompactSupport B)
    (hsupp : tsupport B ⊆ Set.Ioi 0) :
    (fun X : ℝ ↦
      (∑' ρ : ℂ,
          if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
              RiemannZeta.functionalFactor (1 - ρ) *
              B (ρ.im / (2 * Real.pi * ξ * X))
          else 0) +
        ∑' n : ℕ, (Λ n : ℂ) *
          Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ)) * B ((n : ℝ) / X))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2) := by
  obtain ⟨C, _, hbd⟩ := cor_vonMangoldt_twist hξ hB hcomp hsupp
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max 2 (100 * ξ⁻¹))] with X hX
  have hX_pos : 0 ≤ X := le_trans (by norm_num) ((le_max_left _ _).trans hX)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hX_pos _) (sq_nonneg _))]
  exact (hbd X hX).trans_eq (by ring)

/-- Power-saving asymptotic `=O[Filter.atTop]` form of
`Papers.arxiv_2303_09510.cor_vonMangoldt_twist` with rate `X ^ (1 / 2 + ε)` for every
`ε > 0`. -/
theorem cor_vonMangoldt_twist_isBigO_half_add {ξ : ℝ} (hξ : 0 < ξ)
    {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B) (hcomp : HasCompactSupport B)
    (hsupp : tsupport B ⊆ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    (fun X : ℝ ↦
      (∑' ρ : ℂ,
          if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
              RiemannZeta.functionalFactor (1 - ρ) *
              B (ρ.im / (2 * Real.pi * ξ * X))
          else 0) +
        ∑' n : ℕ, (Λ n : ℂ) *
          Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ)) * B ((n : ℝ) / X))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) := by
  have hO := cor_vonMangoldt_twist_isBigO hξ hB hcomp hsupp
  have hpoly : (fun X : ℝ ↦ X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2) =O[Filter.atTop]
      (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) := by
    refine IsBigO.of_bound (4 / ε ^ 2) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hX_pos : 0 < X := by linarith
    have hlog_bd : Real.log X ≤ X ^ (ε / 2) / (ε / 2) :=
      Real.log_le_rpow_div hX_pos.le (half_pos hε)
    have hlog_sq : (Real.log X) ^ 2 ≤ (4 / ε ^ 2) * X ^ ε := by
      calc (Real.log X) ^ 2 ≤ (X ^ (ε / 2) / (ε / 2)) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg hX) hlog_bd 2
        _ = (4 / ε ^ 2) * (X ^ (ε / 2)) ^ (2 : ℕ) := by ring
        _ = (4 / ε ^ 2) * X ^ ε := by
            rw [← Real.rpow_natCast (X ^ (ε / 2)) 2, ← Real.rpow_mul hX_pos.le]; ring_nf
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hX_pos.le _) (sq_nonneg _)),
      Real.norm_of_nonneg (Real.rpow_nonneg hX_pos.le _)]
    calc X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2
        ≤ X ^ (1 / 2 : ℝ) * ((4 / ε ^ 2) * X ^ ε) := by gcongr
      _ = (4 / ε ^ 2) * (X ^ (1 / 2 : ℝ) * X ^ ε) := by ring
      _ = (4 / ε ^ 2) * X ^ ((1 / 2 : ℝ) + ε) := by rw [← Real.rpow_add hX_pos]
  exact hO.trans hpoly

/-- **Disproof of literal Corollary 3.2 threshold under standard Lean axioms**: the literal source
corollary with unguarded threshold `100 * ξ⁻¹ < X` is false. Choosing `ξ ∈ (100, 200)` with
`4 * π * ξ` avoiding zeta-zero ordinates and a smooth bump `B ∈ C_c^∞(ℝ_{>0})` supported near `2`
with `B 2 = 1` gives at `X = 1 > 100 * ξ⁻¹` a vanishing zero sum and a prime sum of norm
`Real.log 2 > 0`, whereas `C * 1 ^ (1 / 2) * (Real.log 1) ^ 2 = 0`. -/
theorem cor_vonMangoldt_twist_literal_false :
    ¬ ∀ {ξ : ℝ}, 0 < ξ → ∀ {B : ℝ → ℂ}, ContDiff ℝ ∞ B →
        HasCompactSupport B → tsupport B ⊆ Set.Ioi 0 →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 100 * ξ⁻¹ < X →
          ‖(∑' ρ : ℂ,
              if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
                (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
                  RiemannZeta.functionalFactor (1 - ρ) *
                  B (ρ.im / (2 * Real.pi * ξ * X))
              else 0) +
            ∑' n : ℕ, (Λ n : ℂ) *
              Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ)) * B ((n : ℝ) / X)‖ ≤
            C * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 := by
  intro hlit
  set F : Finset ℝ :=
    (RiemannZeta.zetaZerosInBox 0 (2 * Real.pi * 200 * 3)).image fun ρ ↦ ρ.im / (4 * Real.pi)
  obtain ⟨ξ, hξ_mem, hξ_not⟩ :=
    (Set.Ioo_infinite (by norm_num : (100 : ℝ) < 200)).exists_notMem_finset F
  have hξ_pos : 0 < ξ := by linarith [hξ_mem.1]
  have hξ_gt100 : 100 < ξ := hξ_mem.1
  have hξ_lt200 : ξ < 200 := hξ_mem.2
  set Z_box : Finset ℂ := RiemannZeta.zetaZerosInBox 0 (2 * Real.pi * ξ * 3)
  set S_dist : Finset ℝ := Z_box.image fun ρ ↦ |ρ.im / (2 * Real.pi * ξ) - 2|
  have hdist_pos : ∀ d ∈ S_dist, 0 < d := by
    intro d hd
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hd
    rw [abs_pos, sub_ne_zero]
    intro heq
    apply hξ_not
    refine Finset.mem_image.mpr ⟨ρ, ?_, ?_⟩
    · obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him.trans (by gcongr)⟩
    · have h1 : ρ.im = 4 * Real.pi * ξ := by
        rw [div_eq_iff (by positivity : 2 * Real.pi * ξ ≠ 0)] at heq; linarith
      rw [h1]; field_simp [Real.pi_ne_zero]
  let r₀ : ℝ := if hS : S_dist.Nonempty then min (1 / 4) (S_dist.min' hS / 2) else 1 / 4
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]; split_ifs with hS
    · exact lt_min (by norm_num) (half_pos (hdist_pos _ (S_dist.min'_mem hS)))
    · norm_num
  have hr₀_le : r₀ ≤ 1 / 4 := by
    dsimp only [r₀]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hr₀_lt_dist : ∀ ρ ∈ Z_box, r₀ < |ρ.im / (2 * Real.pi * ξ) - 2| := by
    intro ρ hρ
    have hd_mem : |ρ.im / (2 * Real.pi * ξ) - 2| ∈ S_dist := Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩
    have hS : S_dist.Nonempty := ⟨_, hd_mem⟩
    have hmin_le : S_dist.min' hS ≤ |ρ.im / (2 * Real.pi * ξ) - 2| := S_dist.min'_le _ hd_mem
    have hmin_pos : 0 < S_dist.min' hS := hdist_pos _ (S_dist.min'_mem hS)
    have hr₀_min : r₀ ≤ S_dist.min' hS / 2 := by
      dsimp only [r₀]; simp only [hS, ↓reduceDIte]; exact min_le_right _ _
    linarith
  let φ : ContDiffBump (2 : ℝ) := ⟨r₀ / 2, r₀, half_pos hr₀_pos, half_lt_self hr₀_pos⟩
  let B : ℝ → ℂ := fun u ↦ (φ u : ℂ)
  have hB : ContDiff ℝ ∞ B := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hcomp : HasCompactSupport B := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hclosed : tsupport B ⊆ Metric.closedBall 2 r₀ :=
    (tsupport_comp_subset Complex.ofReal_zero φ).trans_eq φ.tsupport_eq
  have hsupp : tsupport B ⊆ Set.Ioi 0 := fun u hu ↦ by
    have hmem := hclosed hu
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff] at hmem
    change 0 < u; linarith
  obtain ⟨C, _, hbd⟩ := hlit hξ_pos hB hcomp hsupp
  have hbd1 := hbd 1 ((mul_inv_lt_iff₀ hξ_pos).mpr (by linarith))
  have hz0 :
      (∑' ρ : ℂ,
        if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
            RiemannZeta.functionalFactor (1 - ρ) *
            B (ρ.im / (2 * Real.pi * ξ * 1))
        else 0) = 0 := by
    have hall : ∀ ρ : ℂ,
        (if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (ξ : ℂ) ^ (-ρ) *
            RiemannZeta.functionalFactor (1 - ρ) *
            B (ρ.im / (2 * Real.pi * ξ * 1))
        else 0) = 0 := fun ρ ↦ by
      split_ifs with hcond
      · have hB0 : B (ρ.im / (2 * Real.pi * ξ * 1)) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hu
          have hmem := hclosed hu
          rw [Metric.mem_closedBall, Real.dist_eq, mul_one] at hmem
          have him_pos : 0 < ρ.im := by
            by_contra hle; push Not at hle
            have hdiv : ρ.im / (2 * Real.pi * ξ) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg hle (by positivity)
            linarith [(abs_le.mp hmem).1]
          have him_hi : ρ.im ≤ 2 * Real.pi * ξ * 3 := by
            have hhi : ρ.im / (2 * Real.pi * ξ) ≤ 2 + r₀ := by linarith [(abs_le.mp hmem).2]
            rw [div_le_iff₀ (by positivity)] at hhi
            have : (2 + r₀) * (2 * Real.pi * ξ) ≤ 3 * (2 * Real.pi * ξ) := by gcongr; linarith
            linarith
          have hρ_box : ρ ∈ Z_box := RiemannZeta.mem_zetaZerosInBox.mpr
            ⟨hcond.1, hcond.2.1.le, hcond.2.2.le, by rw [abs_of_pos him_pos]; exact him_hi⟩
          linarith [hr₀_lt_dist ρ hρ_box]
        rw [hB0, mul_zero]
      · rfl
    simp only [hall, tsum_zero]
  have hp2 :
      ∑' n : ℕ, (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ)) * B ((n : ℝ) / 1) =
        (Λ 2 : ℂ) * Complex.exp (-2 * Real.pi * I * ((2 : ℝ) * ξ : ℂ)) := by
    have hsingle :
        ∑' n : ℕ,
          (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ξ : ℂ)) * B ((n : ℝ) / 1) =
          (Λ 2 : ℂ) * Complex.exp (-2 * Real.pi * I * ((2 : ℝ) * ξ : ℂ)) * B ((2 : ℝ) / 1) := by
      refine tsum_eq_single 2 fun n hn ↦ ?_
      have hB0 : B ((n : ℝ) / 1) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hu
        have hmem := hclosed hu
        rw [Metric.mem_closedBall, Real.dist_eq, div_one, abs_le] at hmem
        rcases lt_or_gt_of_ne hn with hlt | hgt
        · have : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
          linarith [hmem.1]
        · have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
          linarith [hmem.2]
      rw [hB0, mul_zero]
    have hB2 : B ((2 : ℝ) / 1) = 1 := by
      rw [div_one]
      have h1 : φ 2 = 1 :=
        φ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr₀_pos).le)
      simp [B, h1]
    rw [hsingle, hB2, mul_one]
  have hnorm_lhs :
      ‖(Λ 2 : ℂ) * Complex.exp (-2 * Real.pi * I * ((2 : ℝ) * ξ : ℂ))‖ = Real.log 2 := by
    have hexp : ‖Complex.exp (-2 * Real.pi * I * ((2 : ℝ) * ξ : ℂ))‖ = 1 := by
      rw [show -2 * (Real.pi : ℂ) * I * ((2 : ℝ) * ξ : ℂ) =
          ((-2 * Real.pi * ((2 : ℝ) * ξ) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  rw [hz0, zero_add, hp2, hnorm_lhs, Real.log_one, zero_pow two_ne_zero, mul_zero] at hbd1
  linarith [Real.log_pos one_lt_two]

/-- Concrete witness instantiating `Papers.arxiv_2303_09510.thm_vonMangoldt_twist` at
`ξ = 1 / 3` and `T = 100`. -/
theorem exists_witness_thm_vonMangoldt_twist :
    ∃ C : ℝ, 0 < C ∧
      ‖(∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 100).filter (0 < ·.im),
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * ((1 / 3 : ℝ) : ℂ) ^ (-ρ) *
            RiemannZeta.functionalFactor (1 - ρ)) +
        ∑ n ∈ Finset.Icc 1 ⌊(100 : ℝ) / (2 * Real.pi * (1 / 3 : ℝ))⌋₊,
          (Λ n : ℂ) * Complex.exp (-2 * Real.pi * I * ((n : ℝ) * (1 / 3 : ℝ) : ℂ))‖ ≤
        C * (100 : ℝ) ^ (1 / 2 : ℝ) * (Real.log 100) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := thm_vonMangoldt_twist (by norm_num : (0 : ℝ) < 1 / 3)
  exact ⟨C, hC, hbd 100 le_rfl⟩

end Papers.arxiv_2303_09510
