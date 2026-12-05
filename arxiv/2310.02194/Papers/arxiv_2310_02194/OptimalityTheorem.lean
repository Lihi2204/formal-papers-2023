module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vakhtang Tsagareishvili, Giorgi Tutberidze,
   Giorgi Cagareishvili, "Unconditional convergence of general Fourier series",
   arXiv:2310.02194v2, https://arxiv.org/abs/2310.02194v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02194.Defs

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Optimality of the Antiderivative Condition (Theorem 3.2)

This module formalizes Theorem 3.2 (`\label{theorem2}`, `\eqref{eq11}`–`\eqref{eq20}`) of
Vakhtang Tsagareishvili, Giorgi Tutberidze, and Giorgi Cagareishvili, *Unconditional convergence of
general Fourier series* (`arXiv:2310.02194`), under standard Lean axioms on canonical `Mathlib`,
`TauCeti`, and `Papers.«arxiv-2310.02194».Defs` carriers.

## Main declarations

* `Papers.«arxiv-2310.02194».theorem2`: if `(φ_n)` is an orthonormal system on `[0, 1]`,
  `ε ∈ (0, 1)`, and `b ∈ ℓ_{q(ε)}` satisfies `limsup_{n → ∞} M_n(b) = +∞`, then there exists
  `g ∈ Lip₁([0, 1])` such that `∑_{n=0}^∞ |C_n(g)|^{2 - ε'} = +∞` for every `ε' ∈ [ε, 1)`.

## Source correspondence

* Section 3, `\label{theorem2}`, `\eqref{eq11}`–`\eqref{eq20}`: `theorem2`.
-/

public section

namespace Papers.arxiv_2310_02194

open MeasureTheory Set Filter
open scoped NNReal ENNReal

/-- **Theorem 3.2** (`\label{theorem2}`, `\eqref{eq11}`): if `(φ_n)` is an orthonormal system,
`ε ∈ (0, 1)`, and `b ∈ ℓ_{q(ε)}` satisfies `limsup_{n → ∞} M_n(b) = +∞`, then there exists
`g ∈ Lip₁([0, 1])` such that `∑_{n=0}^∞ |C_n(g)|^{2 - ε'} = +∞` for every `ε' ∈ [ε, 1)`. -/
theorem theorem2 {φ : ℕ → L2Unit} (hφ : Orthonormal ℝ φ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {b : lpSeq (conjQ ε)}
    (hM : ∀ M : ℝ, ∀ N : ℕ, ∃ n ≥ N, M ≤ meanAntiderivativeNorm φ b n) :
    ∃ g : LipOneUnit, ∀ ε' ∈ Set.Ico ε 1,
      ¬ Summable (fun n ↦ |onsCoeff φ (lipOneExtend g) n| ^ (2 - ε')) := by
  have hunbdd : ∀ C' : ℝ, ∃ n : ℕ, C' < ‖coeffFunctionalCLM φ b n‖ := by
    by_cases hbd : ∃ K₃ : ℝ, ∀ n : ℕ, |∫ x in (0 : ℝ)..1, partialSystemSum φ b n x| ≤ K₃
    · obtain ⟨K₃, hK₃⟩ := hbd
      have hK₃_nonneg : 0 ≤ K₃ := (abs_nonneg _).trans (hK₃ 0)
      intro C'
      obtain ⟨n, hn2, hMn⟩ := hM (2 * max C' 0 + 3 * ‖b‖ + K₃ + 1) 2
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      let P : ℝ → ℝ := partialSystemSum φ b n
      have hP_int : IntervalIntegrable P MeasureTheory.volume 0 1 :=
        intervalIntegrable_partialSystemSum φ b n
      let P₀ : ℝ → ℝ := (Set.Ioc (0 : ℝ) 1).indicator P
      have hP₀_int : Integrable P₀ MeasureTheory.volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hP_int).integrable_indicator
          measurableSet_Ioc
      let A : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, P₀ u
      have hA_cont : Continuous A :=
        intervalIntegral.continuous_primitive (fun _ _ ↦ hP₀_int.intervalIntegrable) 0
      have hA_eq_P : ∀ t ∈ Set.Icc (0 : ℝ) 1, A t = ∫ u in (0 : ℝ)..t, P u := by
        intro t ht; dsimp [A, P₀]
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
          fun u hu ↦ Set.indicator_of_mem (s := Set.Ioc (0 : ℝ) 1) ⟨hu.1, hu.2.trans ht.2⟩ P
      let S : ℝ → ℝ := fun t ↦ if 0 < A t then 1 else if A t < 0 then -1 else 0
      have hS_meas : Measurable S :=
        measurable_const.ite (measurableSet_Ioi.preimage hA_cont.measurable)
          (measurable_const.ite (measurableSet_Iio.preimage hA_cont.measurable) measurable_const)
      have hS_abs : ∀ t, |S t| ≤ 1 := fun t ↦ by dsimp [S]; split_ifs <;> norm_num
      have hS_int : ∀ u v : ℝ, IntervalIntegrable S MeasureTheory.volume u v := fun u v ↦
        ⟨(integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
            hS_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ hS_abs t),
         (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
            hS_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ hS_abs t)⟩
      let gn : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, S t
      have hgn_zero : gn 0 = 0 := intervalIntegral.integral_same
      have hgn_diff : ∀ x y : ℝ, gn y - gn x = ∫ t in x..y, S t := fun x y ↦ by
        dsimp [gn]; exact intervalIntegral.integral_interval_sub_left (hS_int 0 y) (hS_int 0 x)
      have hgn_lip_all : LipschitzWith 1 gn := by
        refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
        rcases le_total x y with hxy | hyx
        · rw [← abs_neg, neg_sub, hgn_diff x y]
          calc |∫ t in x..y, S t| ≤ ∫ t in x..y, |S t| :=
                intervalIntegral.abs_integral_le_integral_abs hxy
            _ ≤ ∫ _ in x..y, (1 : ℝ) := intervalIntegral.integral_mono_on hxy (hS_int x y).abs
                intervalIntegrable_const fun t _ ↦ hS_abs t
            _ = y - x := by simp
            _ ≤ |x - y| := by rw [← abs_neg, neg_sub]; exact le_abs_self _
        · rw [hgn_diff y x]
          calc |∫ t in y..x, S t| ≤ ∫ t in y..x, |S t| :=
                intervalIntegral.abs_integral_le_integral_abs hyx
            _ ≤ ∫ _ in y..x, (1 : ℝ) := intervalIntegral.integral_mono_on hyx (hS_int y x).abs
                intervalIntegrable_const fun t _ ↦ hS_abs t
            _ = x - y := by simp
            _ ≤ |x - y| := le_abs_self _
      have hgn_lip : LipschitzOnWith 1 gn (Set.Icc (0 : ℝ) 1) := hgn_lip_all.lipschitzOnWith
      let gnLp : LipOneUnit := lipOneOfLipschitzOn hgn_lip
      have hgnLp_norm : ‖gnLp‖ ≤ 2 := by
        have hK : HolderWith (1 : ℝ≥0) 1 (gnLp : Set.Icc (0 : ℝ) 1 → ℝ) := by
          rw [holderWith_one]; intro x y
          simpa [gnLp, lipOneOfLipschitzOn_apply] using
            (lipschitzOnWith_iff_restrict.mp hgn_lip) x y
        have h1 : ‖gnLp‖ ≤ (1 : ℝ) + (1 : ℝ≥0) :=
          TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith zero_le_one (fun x ↦ by
            rw [Real.norm_eq_abs, lipOneOfLipschitzOn_apply]
            have h0 := hgn_lip_all.dist_le_mul x.1 0
            rw [hgn_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, NNReal.coe_one, one_mul,
              abs_of_nonneg x.2.1] at h0
            exact h0.trans x.2.2) hK
        norm_num at h1; exact h1
      have habel := abel_integral_identity
        (hP_int.continuousOn_mul hgn_lip_all.continuous.continuousOn) hP_int hn1
      let h₁ : ℝ := ∑ i ∈ Finset.Icc (1 : ℕ) (n - 1),
        (gn ((i : ℝ) / n) - gn (((i + 1 : ℕ) : ℝ) / n)) * A ((i : ℝ) / n)
      let h₂ : ℝ := ∑ i ∈ Finset.Icc (1 : ℕ) n,
        ∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n), (gn x - gn ((i : ℝ) / n)) * P x
      let h₃ : ℝ := gn 1 * ∫ x in (0 : ℝ)..1, P x
      have heval : coeffFunctionalCLM φ b n gnLp = h₁ + h₂ + h₃ := by
        rw [coeffFunctionalCLM_apply,
          coeffFunctional_eq_integral _ _ _ (continuous_lipOneExtend gnLp).continuousOn]
        have hcongr :
            ∫ x in (0 : ℝ)..1, lipOneExtend gnLp x * P x = ∫ x in (0 : ℝ)..1, gn x * P x :=
          intervalIntegral.integral_congr fun x hx ↦ by
            rw [Set.uIcc_of_le zero_le_one] at hx
            rw [lipOneExtend_eq_of_mem hx, lipOneOfLipschitzOn_apply]
        have hh₁_eq : (∑ i ∈ Finset.Icc (1 : ℕ) (n - 1),
              (gn ((i : ℝ) / n) - gn (((i + 1 : ℕ) : ℝ) / n)) *
                ∫ x in (0 : ℝ)..((i : ℝ) / n), P x) = h₁ := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
          have hmem : ((i : ℝ) / n) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
              (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))⟩
          rw [hA_eq_P _ hmem]
        rw [hcongr, habel, hh₁_eq]
      have hh₂_le : |h₂| ≤ ‖b‖ := by
        have hterm : ∀ i ∈ Finset.Icc (1 : ℕ) n,
            |∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n), (gn x - gn ((i : ℝ) / n)) * P x| ≤
              (1 / (n : ℝ)) * ∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n), |P x| := by
          intro i hi; rw [Finset.mem_Icc] at hi
          have hle : (((i - 1 : ℕ) : ℝ) / n) ≤ ((i : ℝ) / n) := by
            gcongr; exact Nat.cast_le.mpr (Nat.sub_le i 1)
          have hsub : Set.uIcc (((i - 1 : ℕ) : ℝ) / n) ((i : ℝ) / n) ⊆ Set.uIcc 0 1 := by
            rw [Set.uIcc_of_le hle, Set.uIcc_of_le zero_le_one]
            exact fun x hx ↦ ⟨(div_nonneg (Nat.cast_nonneg _) hn_pos.le).trans hx.1,
              hx.2.trans ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hi.2))⟩
          calc |∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n), (gn x - gn ((i : ℝ) / n)) * P x|
              ≤ ∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n),
                  |(gn x - gn ((i : ℝ) / n)) * P x| :=
                intervalIntegral.abs_integral_le_integral_abs hle
            _ ≤ ∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n), (1 / (n : ℝ)) * |P x| := by
                refine intervalIntegral.integral_mono_on hle
                  ((hP_int.mono_set hsub).continuousOn_mul
                    ((hgn_lip_all.continuous.sub continuous_const).continuousOn)).abs
                  ((hP_int.mono_set hsub).abs.const_mul _) fun x hx ↦ ?_
                rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                have hd := hgn_lip_all.dist_le_mul x ((i : ℝ) / n)
                rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
                  abs_of_nonpos (sub_nonpos.mpr hx.2)] at hd
                have hcast : ((i : ℝ) / n) - (((i - 1 : ℕ) : ℝ) / n) = 1 / (n : ℝ) := by
                  rw [Nat.cast_sub hi.1]; ring
                linarith [hx.1]
            _ = (1 / (n : ℝ)) * ∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n), |P x| :=
                intervalIntegral.integral_const_mul _ _
        have hadj : ∑ i ∈ Finset.Icc (1 : ℕ) n,
              ∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n), |P x| =
              ∫ x in (0 : ℝ)..1, |P x| := by
          have hbi : Finset.Icc (1 : ℕ) n =
              Finset.image (fun j : ℕ ↦ j + 1) (Finset.range n) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            exact ⟨fun ⟨hk1, hkn⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hjn, heq⟩ ↦ by omega⟩
          rw [hbi, Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
          have h0 : ((0 : ℕ) : ℝ) / n = 0 := by simp
          have hn' : ((n : ℕ) : ℝ) / n = 1 := div_self hn_pos.ne'
          conv_rhs => rw [← h0, ← hn']
          refine intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_
          have hk1 : k + 1 ≤ n := hk
          have hle : ((k : ℝ) / n) ≤ (((k + 1 : ℕ) : ℝ) / n) := by
            gcongr; exact Nat.cast_le.mpr (Nat.le_succ k)
          have hsub : Set.uIcc ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n) ⊆ Set.uIcc 0 1 := by
            rw [Set.uIcc_of_le hle, Set.uIcc_of_le zero_le_one]
            exact fun x hx ↦ ⟨(div_nonneg (Nat.cast_nonneg _) hn_pos.le).trans hx.1,
              hx.2.trans ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hk1))⟩
          exact (hP_int.mono_set hsub).abs
        calc |h₂| ≤ ∑ i ∈ Finset.Icc (1 : ℕ) n,
              (1 / (n : ℝ)) * ∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n), |P x| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
          _ = (1 / (n : ℝ)) * ∫ x in (0 : ℝ)..1, |P x| := by rw [← Finset.mul_sum, hadj]
          _ ≤ (1 / (n : ℝ)) * Real.sqrt (∑ k ∈ Finset.range n, (b k) ^ 2) :=
              mul_le_mul_of_nonneg_left (integral_abs_partialSystemSum_le hφ b n) (by positivity)
          _ ≤ ‖b‖ := l2_partial_bound_lpSeq hε0 hε1 b hn1
      have hh₃_le : |h₃| ≤ K₃ := by
        dsimp [h₃]; rw [abs_mul]
        have hg1 : |gn 1| ≤ 1 := by
          have hd := hgn_lip_all.dist_le_mul 1 0
          rw [hgn_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, NNReal.coe_one, one_mul,
            abs_one] at hd; exact hd
        calc |gn 1| * |∫ x in (0 : ℝ)..1, P x| ≤ 1 * |∫ x in (0 : ℝ)..1, P x| :=
              mul_le_mul_of_nonneg_right hg1 (abs_nonneg _)
          _ ≤ K₃ := by rw [one_mul]; exact hK₃ n
      classical
      let E : Finset ℕ := (Finset.Icc (1 : ℕ) (n - 1)).filter fun i ↦
        ∃ x₀ ∈ Set.Icc ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n), A x₀ = 0
      have hsubE : E ⊆ Finset.Icc (1 : ℕ) (n - 1) := Finset.filter_subset _ _
      have hE_sum : (1 / (n : ℝ)) * ∑ i ∈ E, |A ((i : ℝ) / n)| ≤ ‖b‖ := by
        have hterm : ∀ i ∈ E,
            |A ((i : ℝ) / n)| ≤ ∫ x in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), |P x| := by
          intro i hi; dsimp [E] at hi; rw [Finset.mem_filter, Finset.mem_Icc] at hi
          obtain ⟨hi_mem, x₀, hx₀, hAx₀⟩ := hi
          have hi1 : i + 1 ≤ n := by omega
          have hle : ((i : ℝ) / n) ≤ (((i + 1 : ℕ) : ℝ) / n) := by
            gcongr; exact Nat.cast_le.mpr (Nat.le_succ i)
          have hi_mem01 : ((i : ℝ) / n) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
              (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))⟩
          have hx₀_mem01 : x₀ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨hi_mem01.1.trans hx₀.1,
              hx₀.2.trans ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hi1))⟩
          have hsub1 : Set.uIcc ((i : ℝ) / n) x₀ ⊆ Set.uIcc 0 1 := by
            rw [Set.uIcc_of_le hx₀.1, Set.uIcc_of_le zero_le_one]
            exact Set.Icc_subset_Icc hi_mem01.1 hx₀_mem01.2
          have hsub2 : Set.uIcc ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n) ⊆ Set.uIcc 0 1 := by
            rw [Set.uIcc_of_le hle, Set.uIcc_of_le zero_le_one]
            exact fun x hx ↦ ⟨(div_nonneg (Nat.cast_nonneg _) hn_pos.le).trans hx.1,
              hx.2.trans ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hi1))⟩
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (hP_int.mono_set (by
              rw [Set.uIcc_of_le hi_mem01.1, Set.uIcc_of_le zero_le_one]
              exact Set.Icc_subset_Icc le_rfl hi_mem01.2))
            (hP_int.mono_set hsub1)
          have hA_eq : A ((i : ℝ) / n) = - ∫ x in ((i : ℝ) / n)..x₀, P x := by
            rw [hA_eq_P _ hi_mem01]; rw [hA_eq_P _ hx₀_mem01] at hAx₀; linarith
          rw [hA_eq, abs_neg]
          exact (intervalIntegral.abs_integral_le_integral_abs hx₀.1).trans
            (intervalIntegral.integral_mono_interval le_rfl hx₀.1 hx₀.2
              (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (hP_int.mono_set hsub2).abs)
        have hsum_Icc : ∑ i ∈ Finset.Icc (1 : ℕ) (n - 1),
              ∫ x in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), |P x| ≤
              ∫ x in (0 : ℝ)..1, |P x| := by
          have hbi : Finset.Icc (1 : ℕ) (n - 1) =
              Finset.image (fun j : ℕ ↦ j + 1) (Finset.range (n - 1)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; have := hn1
            exact ⟨fun ⟨hk1, hkn⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hjn, heq⟩ ↦ by omega⟩
          rw [hbi, Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
          have h1n : ((1 : ℕ) : ℝ) / n = 1 / (n : ℝ) := by simp
          have hnn : (((n - 1 + 1 : ℕ) : ℝ) / n) = 1 := by
            rw [Nat.sub_add_cancel hn1]; exact div_self hn_pos.ne'
          have hadj := intervalIntegral.sum_integral_adjacent_intervals (n := n - 1)
            (μ := MeasureTheory.volume) (f := fun x ↦ |P x|)
            (a := fun j ↦ (((j + 1 : ℕ) : ℝ) / n)) fun k hk ↦ ?_
          · rw [h1n, hnn] at hadj; rw [hadj]
            exact intervalIntegral.integral_mono_interval (by positivity)
              ((div_le_one hn_pos).mpr (Nat.one_le_cast.mpr hn1)) le_rfl
              (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hP_int.abs
          · have hk1 : k + 1 + 1 ≤ n := by omega
            have hle : (((k + 1 : ℕ) : ℝ) / n) ≤ (((k + 1 + 1 : ℕ) : ℝ) / n) := by
              gcongr; linarith
            have hsub : Set.uIcc (((k + 1 : ℕ) : ℝ) / n) (((k + 1 + 1 : ℕ) : ℝ) / n) ⊆
                Set.uIcc 0 1 := by
              rw [Set.uIcc_of_le hle, Set.uIcc_of_le zero_le_one]
              exact fun x hx ↦ ⟨(div_nonneg (Nat.cast_nonneg _) hn_pos.le).trans hx.1,
                hx.2.trans ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hk1))⟩
            exact (hP_int.mono_set hsub).abs
        calc (1 / (n : ℝ)) * ∑ i ∈ E, |A ((i : ℝ) / n)|
            ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc (1 : ℕ) (n - 1),
                ∫ x in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), |P x| :=
              mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hsubE
                  fun _ _ _ ↦ intervalIntegral.integral_nonneg
                    (by gcongr; exact Nat.cast_le.mpr (Nat.le_succ _)) fun _ _ ↦ abs_nonneg _))
                (by positivity)
          _ ≤ (1 / (n : ℝ)) * ∫ x in (0 : ℝ)..1, |P x| :=
              mul_le_mul_of_nonneg_left hsum_Icc (by positivity)
          _ ≤ (1 / (n : ℝ)) * Real.sqrt (∑ k ∈ Finset.range n, (b k) ^ 2) :=
              mul_le_mul_of_nonneg_left (integral_abs_partialSystemSum_le hφ b n) (by positivity)
          _ ≤ ‖b‖ := l2_partial_bound_lpSeq hε0 hε1 b hn1
      have hnotE_term : ∀ i ∈ Finset.Icc (1 : ℕ) (n - 1) \ E,
          (gn ((i : ℝ) / n) - gn (((i + 1 : ℕ) : ℝ) / n)) * A ((i : ℝ) / n) =
            -(1 / (n : ℝ)) * |A ((i : ℝ) / n)| := by
        intro i hi; rw [Finset.mem_sdiff] at hi
        have hno0 : ∀ t ∈ Set.Icc ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n), A t ≠ 0 := fun t ht hAt ↦
          hi.2 (by dsimp [E]; exact Finset.mem_filter.mpr ⟨hi.1, ⟨t, ht, hAt⟩⟩)
        have hle : ((i : ℝ) / n) ≤ (((i + 1 : ℕ) : ℝ) / n) := by
          gcongr; exact Nat.cast_le.mpr (Nat.le_succ i)
        have hlen : (((i + 1 : ℕ) : ℝ) / n) - ((i : ℝ) / n) = 1 / (n : ℝ) := by push_cast; ring
        have hself : ((i : ℝ) / n) ∈ Set.Icc ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n) := ⟨le_rfl, hle⟩
        rcases lt_or_gt_of_ne (hno0 _ hself) with hneg0 | hpos0
        · have hall_neg : ∀ t ∈ Set.Icc ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n), A t < 0 := by
            intro t ht; by_contra hge; push Not at hge
            obtain ⟨c, hc, hAc⟩ :=
              intermediate_value_Icc ht.1 hA_cont.continuousOn ⟨hneg0.le, hge⟩
            exact hno0 c ⟨hself.1.trans hc.1, hc.2.trans ht.2⟩ hAc
          have hdiff_gn : gn ((i : ℝ) / n) - gn (((i + 1 : ℕ) : ℝ) / n) = 1 / (n : ℝ) := by
            rw [← neg_sub, hgn_diff]
            have hcongr : ∫ t in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), S t =
                ∫ _ in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), (-1 : ℝ) :=
              intervalIntegral.integral_congr fun t ht ↦ by
                rw [Set.uIcc_of_le hle] at ht; have := hall_neg t ht
                dsimp [S]; split_ifs <;> linarith
            rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, hlen]; ring
          rw [hdiff_gn, abs_of_neg hneg0]; ring
        · have hall_pos : ∀ t ∈ Set.Icc ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n), 0 < A t := by
            intro t ht; by_contra hle0; push Not at hle0
            obtain ⟨c, hc, hAc⟩ :=
              intermediate_value_Icc' ht.1 hA_cont.continuousOn ⟨hle0, hpos0.le⟩
            exact hno0 c ⟨hself.1.trans hc.1, hc.2.trans ht.2⟩ hAc
          have hdiff_gn : gn ((i : ℝ) / n) - gn (((i + 1 : ℕ) : ℝ) / n) = -(1 / (n : ℝ)) := by
            rw [← neg_sub, hgn_diff]
            have hcongr : ∫ t in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), S t =
                ∫ _ in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), (1 : ℝ) :=
              intervalIntegral.integral_congr fun t ht ↦ by
                rw [Set.uIcc_of_le hle] at ht; have := hall_pos t ht
                dsimp [S]; split_ifs; linarith
            rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, hlen]; ring
          rw [hdiff_gn, abs_of_pos hpos0]
      have hgn_step : ∀ i : ℕ, |gn ((i : ℝ) / n) - gn (((i + 1 : ℕ) : ℝ) / n)| ≤ 1 / (n : ℝ) :=
        fun i ↦ by
          have hle : ((i : ℝ) / n) ≤ (((i + 1 : ℕ) : ℝ) / n) := by
            gcongr; exact Nat.cast_le.mpr (Nat.le_succ i)
          have hlen : (((i + 1 : ℕ) : ℝ) / n) - ((i : ℝ) / n) = 1 / (n : ℝ) := by push_cast; ring
          have hd := hgn_lip_all.dist_le_mul ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n)
          rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
            abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, hlen] at hd
          exact hd
      have hh₁_ge : meanAntiderivativeNorm φ b n - 2 * ‖b‖ ≤ |h₁| := by
        have hsplit := Finset.sum_sdiff hsubE
          (f := fun i : ℕ ↦ (gn ((i : ℝ) / n) - gn (((i + 1 : ℕ) : ℝ) / n)) * A ((i : ℝ) / n))
        have hsplit_abs := Finset.sum_sdiff hsubE (f := fun i : ℕ ↦ |A ((i : ℝ) / n)|)
        have h1_le : h₁ ≤ -(meanAntiderivativeNorm φ b n - 2 * ‖b‖) := by
          have hsum_notE : ∑ i ∈ Finset.Icc (1 : ℕ) (n - 1) \ E,
              (gn ((i : ℝ) / n) - gn (((i + 1 : ℕ) : ℝ) / n)) * A ((i : ℝ) / n) =
              -(1 / (n : ℝ)) * ∑ i ∈ Finset.Icc (1 : ℕ) (n - 1) \ E, |A ((i : ℝ) / n)| := by
            rw [Finset.sum_congr rfl hnotE_term, ← Finset.mul_sum]
          have hsum_E : ∑ i ∈ E,
              (gn ((i : ℝ) / n) - gn (((i + 1 : ℕ) : ℝ) / n)) * A ((i : ℝ) / n) ≤
              (1 / (n : ℝ)) * ∑ i ∈ E, |A ((i : ℝ) / n)| := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
            calc (gn ((i : ℝ) / n) - gn (((i + 1 : ℕ) : ℝ) / n)) * A ((i : ℝ) / n)
                ≤ |(gn ((i : ℝ) / n) - gn (((i + 1 : ℕ) : ℝ) / n)) * A ((i : ℝ) / n)| :=
                  le_abs_self _
              _ = |gn ((i : ℝ) / n) - gn (((i + 1 : ℕ) : ℝ) / n)| * |A ((i : ℝ) / n)| :=
                  abs_mul _ _
              _ ≤ (1 / (n : ℝ)) * |A ((i : ℝ) / n)| :=
                  mul_le_mul_of_nonneg_right (hgn_step i) (abs_nonneg _)
          have hM_eq : meanAntiderivativeNorm φ b n =
              (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc (1 : ℕ) (n - 1), |A ((i : ℝ) / n)| := by
            rw [meanAntiderivativeNorm_def]; congr 1
            refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
            have hmem : ((i : ℝ) / n) ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
                (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))⟩
            rw [hA_eq_P _ hmem]
          have hmul : (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc (1 : ℕ) (n - 1) \ E, |A ((i : ℝ) / n)| +
              (1 / (n : ℝ)) * ∑ i ∈ E, |A ((i : ℝ) / n)| = meanAntiderivativeNorm φ b n := by
            rw [← mul_add, hsplit_abs, hM_eq]
          dsimp [h₁]; rw [← hsplit, hsum_notE]; linarith [hmul, hE_sum]
        exact (by linarith : meanAntiderivativeNorm φ b n - 2 * ‖b‖ ≤ -h₁).trans (neg_le_abs h₁)
      have htot :
          meanAntiderivativeNorm φ b n - 3 * ‖b‖ - K₃ ≤ |coeffFunctionalCLM φ b n gnLp| := by
        rw [heval]
        have htri1 : |h₁| ≤ |h₁ + h₂| + |h₂| := by simpa using abs_add_le (h₁ + h₂) (-h₂)
        have htri2 : |h₁ + h₂| ≤ |h₁ + h₂ + h₃| + |h₃| := by
          simpa using abs_add_le (h₁ + h₂ + h₃) (-h₃)
        calc meanAntiderivativeNorm φ b n - 3 * ‖b‖ - K₃
            = (meanAntiderivativeNorm φ b n - 2 * ‖b‖) - ‖b‖ - K₃ := by ring
          _ ≤ |h₁| - |h₂| - |h₃| := by linarith [hh₁_ge, hh₂_le, hh₃_le]
          _ ≤ |h₁ + h₂| - |h₃| := by linarith
          _ ≤ |h₁ + h₂ + h₃| := by linarith
      have hop : |coeffFunctionalCLM φ b n gnLp| ≤ ‖coeffFunctionalCLM φ b n‖ * 2 :=
        ((coeffFunctionalCLM φ b n).le_opNorm gnLp).trans
          (mul_le_mul_of_nonneg_left hgnLp_norm (norm_nonneg _))
      refine ⟨n, ?_⟩; linarith [le_max_left C' 0]
    · push Not at hbd; intro C'
      let l : LipOneUnit := TauCeti.HolderSpace.const 1
      have hl_norm : ‖l‖ = 1 := by rw [TauCeti.HolderSpace.norm_const]; norm_num
      obtain ⟨n, hn⟩ := hbd (max C' 0); refine ⟨n, ?_⟩
      have heval : coeffFunctionalCLM φ b n l = ∫ x in (0 : ℝ)..1, partialSystemSum φ b n x := by
        rw [coeffFunctionalCLM_apply,
          coeffFunctional_eq_integral _ _ _ (continuous_lipOneExtend l).continuousOn]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hx
        rw [lipOneExtend_eq_of_mem hx]; simp [l, TauCeti.HolderSpace.const_apply]
      have hle := (coeffFunctionalCLM φ b n).le_opNorm l
      rw [heval, hl_norm, mul_one, Real.norm_eq_abs] at hle; linarith [le_max_left C' 0]
  have hpointwise : ∃ g : LipOneUnit,
      ∀ C : ℝ, ∃ n : ℕ, C < |coeffFunctional φ b n (lipOneExtend g)| := by
    by_contra hall_bdd; push Not at hall_bdd
    obtain ⟨C', hC'⟩ := banach_steinhaus (g := coeffFunctionalCLM φ b) fun g ↦ by
      obtain ⟨C, hC⟩ := hall_bdd g; refine ⟨C, fun n ↦ ?_⟩
      rw [Real.norm_eq_abs, coeffFunctionalCLM_apply]; exact hC n
    obtain ⟨n, hn⟩ := hunbdd C'; linarith [hC' n]
  obtain ⟨g, hg_unbdd⟩ := hpointwise
  refine ⟨g, fun ε' hε' hsum ↦ ?_⟩
  have hp_pos : 0 < conjP ε := conjP_pos hε1; have hq_pos : 0 < conjQ ε := conjQ_pos hε1
  have hconj : Real.HolderConjugate (conjP ε) (conjQ ε) := holderConjugate_conjP_conjQ hε0 hε1
  have hp'_pos : 0 < 2 - ε' := by linarith [hε'.2]
  have hp'_le : 2 - ε' ≤ conjP ε := by rw [conjP_def]; linarith [hε'.1]
  have hsum_p : Summable (fun n ↦ |onsCoeff φ (lipOneExtend g) n| ^ conjP ε) := by
    have hev : ∀ᶠ n in atTop, |onsCoeff φ (lipOneExtend g) n| ^ conjP ε ≤
        |onsCoeff φ (lipOneExtend g) n| ^ (2 - ε') := by
      filter_upwards [hsum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
      have hle1 : |onsCoeff φ (lipOneExtend g) n| ≤ 1 := by
        by_contra hgt1; push Not at hgt1
        linarith [Real.one_le_rpow hgt1.le hp'_pos.le]
      rcases eq_or_lt_of_le (abs_nonneg (onsCoeff φ (lipOneExtend g) n)) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow hp'_pos.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hle1 hp'_le
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    rw [← summable_nat_add_iff N₀] at hsum ⊢
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun m ↦ hN₀ (m + N₀) (Nat.le_add_left N₀ m)) hsum
  let Cp : ℝ := (∑' k, |onsCoeff φ (lipOneExtend g) k| ^ conjP ε) ^ (1 / conjP ε)
  obtain ⟨n, hn⟩ := hg_unbdd (Cp * ‖b‖)
  have hholder := Real.inner_le_Lp_mul_Lq (Finset.range n)
    (fun k ↦ |onsCoeff φ (lipOneExtend g) k|) (fun k ↦ |b k|) hconj
  have hsum_p_le : (∑ k ∈ Finset.range n,
      |onsCoeff φ (lipOneExtend g) k| ^ conjP ε) ^ (1 / conjP ε) ≤ Cp :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (hsum_p.sum_le_tsum (Finset.range n) fun _ _ ↦ by positivity) (by positivity)
  have hsum_q_le : (∑ k ∈ Finset.range n, |b k| ^ conjQ ε) ^ (1 / conjQ ε) ≤ ‖b‖ := by
    have hnorm_eq : ‖b‖ = (∑' k, |b k| ^ conjQ ε) ^ (1 / conjQ ε) := by
      have hq0 : 0 < (ENNReal.ofReal (conjQ ε)).toReal := by
        rw [ENNReal.toReal_ofReal hq_pos.le]; exact hq_pos
      rw [lp.norm_eq_tsum_rpow hq0 b, ENNReal.toReal_ofReal hq_pos.le]
      simp only [Real.norm_eq_abs]
    rw [hnorm_eq]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      ((summable_rpow_norm_lpSeq hq_pos b).sum_le_tsum (Finset.range n) fun _ _ ↦ by positivity)
      (by positivity)
  have hcoeff_le : |coeffFunctional φ b n (lipOneExtend g)| ≤ Cp * ‖b‖ := by
    rw [coeffFunctional_def]
    calc |∑ k ∈ Finset.range n, onsCoeff φ (lipOneExtend g) k * b k|
        ≤ ∑ k ∈ Finset.range n, |onsCoeff φ (lipOneExtend g) k| * |b k| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ (abs_mul _ _).le)
      _ ≤ (∑ k ∈ Finset.range n, |onsCoeff φ (lipOneExtend g) k| ^ conjP ε) ^ (1 / conjP ε) *
            (∑ k ∈ Finset.range n, |b k| ^ conjQ ε) ^ (1 / conjQ ε) := by
          simpa only [Real.norm_eq_abs, abs_abs] using hholder
      _ ≤ Cp * ‖b‖ := mul_le_mul hsum_p_le hsum_q_le
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
          (Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _)
  linarith

end Papers.arxiv_2310_02194
