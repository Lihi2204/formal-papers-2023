module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14748.Defs
public import Papers.arxiv_2304_14748.TractabilityDefs
public import Papers.arxiv_2304_14748.PeriodicApprox
public import Papers.arxiv_2304_14748.ExpKorobovSpaces
public import Papers.arxiv_2304_14748.ExpKorobovBounds

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponential Tractability Bounds for Exponential-Weight Korobov Spaces

Proves the $\{0, 1\}^d$ and anisotropic box lower bounds
(`expKorobov_nWorstAll_nor_gt_half_card_of_cube`, `expKorobov_nWorstAll_nor_gt_half_card_of_box`),
coordinate-cutoff upper bound helper (`expKorobov_cutoff_box_le`), and establishes the `EXP-SPT`
and `EXP-PT` characterizations (`expKorobov_expSPT_pt_iff`) for `ExpKorobovSpace d ω₀ a b` under
both the absolute and normalized error criteria.

## Main declarations

* `Papers.arxiv_2304_14748.initialErr_expKorobov_le_exp_sum`,
  `exists_initialErr_expKorobov_le_of_summable`, `expKorobov_expSTWT_nor_of_abs`,
  `expKorobov_cutoff_box_le`: uniform initial-error exponential trace bounds, criterion monotonicity
  for `EXP-(s, t)-WT`, and anisotropic coordinate-cutoff upper bound helper.
* `Papers.arxiv_2304_14748.expKorobov_nWorstAll_nor_gt_half_card_of_cube`,
  `expKorobov_nWorstAll_nor_gt_half_card_of_box`: normalized lower complexity bounds on $\{0,1\}^d$
  and anisotropic boxes.
* `Papers.arxiv_2304_14748.expKorobov_liminf_log_div_pos_iff`,
  `expKorobov_expSPT_pt_iff`: `EXP-SPT` and `EXP-PT` characterizations (Theorem 5.4 Part 1 /
  Theorem 5.6 Part 1).

## Source correspondence

From `main.tex` (`arXiv:2304.14748v1`, Section 5, Subsection 5.2):
* Theorem 5.4 Part 1 and Theorem 5.6 Part 1:
  `expKorobov_expSPT_pt_iff`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2304_14748

/-! ### 1. Elementary Growth, Trace, and Criterion Comparison Helpers -/

section Helpers

/-- Monotonicity of finite products for pointwise bounded nonnegative terms. -/
theorem prod_finset_le_prod_finset_of_nonneg {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Logarithmic growth bound `Real.log x ≤ γ⁻¹ * x ^ γ` for `0 < x` and `0 < γ`. -/
theorem expKorobov_log_le_inv_mul_rpow {x γ : ℝ} (hx : 0 < x) (hγ : 0 < γ) :
    Real.log x ≤ γ⁻¹ * x ^ γ := by
  have h1 : γ * Real.log x = Real.log (x ^ γ) := (Real.log_rpow hx γ).symm
  have h2 : Real.log (x ^ γ) ≤ x ^ γ :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx γ)).trans (by linarith)
  have h3 : γ * Real.log x ≤ x ^ γ := h1 ▸ h2
  calc Real.log x
      = γ⁻¹ * (γ * Real.log x) := by field_simp [hγ.ne']
    _ ≤ γ⁻¹ * x ^ γ := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hγ.le)

/-- Univariate box-size bound `2 ⌊x^{1/b}⌋ + 1 ≤ 3 U^{1/b}` for `0 ≤ x ≤ U`, `1 ≤ U`, `0 < b`. -/
theorem two_mul_floor_add_one_le {x b U : ℝ} (hx : 0 ≤ x) (hb : 0 < b)
    (hU1 : 1 ≤ U) (hxU : x ≤ U) :
    (2 * (Nat.floor (x ^ b⁻¹) : ℝ) + 1) ≤ 3 * U ^ b⁻¹ := by
  have hfl : (Nat.floor (x ^ b⁻¹) : ℝ) ≤ x ^ b⁻¹ := Nat.floor_le (Real.rpow_nonneg hx _)
  have hpow : x ^ b⁻¹ ≤ U ^ b⁻¹ := Real.rpow_le_rpow hx hxU (inv_nonneg.mpr hb.le)
  have h1pow : 1 ≤ U ^ b⁻¹ := Real.one_le_rpow hU1 (inv_nonneg.mpr hb.le)
  linarith

/-- Product trace upper bound
`∏_{k < d} ∑_m ω₀^{a_k |m|^{b_k}} ≤ exp(2(1 + C₀) ∑_{k < d} ω₀^{a_k})`. -/
theorem prod_univ_trace_le_exp_sum {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) {b_star : ℝ} (hb_star : 0 < b_star)
    (hbi : ∀ i : ℕ, b_star ≤ b i) (d : ℕ) :
    ∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1)) ≤
      Real.exp (2 * (1 + tailGeomConst ω₀ (a 0) b_star) * ∑ k : Fin d, ω₀ ^ (a k.1)) := by
  let C₀ := tailGeomConst ω₀ (a 0) b_star
  have hfactor : ∀ k : Fin d,
      ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1)) ≤
        Real.exp (2 * (1 + C₀) * ω₀ ^ (a k.1)) := fun k ↦
    (tsum_univariate_le_one_add_const hp.ω₀_pos hp.ω₀_lt_one hp.a_zero_pos hb_star
      (hp.a_mono (Nat.zero_le k.1)) (hbi k.1)).trans
      (by simpa [C₀, add_comm] using Real.add_one_le_exp (2 * (1 + C₀) * ω₀ ^ (a k.1)))
  calc ∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1))
      ≤ ∏ k : Fin d, Real.exp (2 * (1 + C₀) * ω₀ ^ (a k.1)) :=
        prod_finset_le_prod_finset_of_nonneg Finset.univ
          (fun k _ ↦ tsum_nonneg fun _ ↦ (Real.rpow_pos_of_pos hp.ω₀_pos _).le)
          (fun k _ ↦ hfactor k)
    _ = Real.exp (∑ k : Fin d, 2 * (1 + C₀) * ω₀ ^ (a k.1)) :=
        (Real.exp_sum Finset.univ _).symm
    _ = Real.exp (2 * (1 + C₀) * ∑ k : Fin d, ω₀ ^ (a k.1)) := by
        rw [← Finset.mul_sum]

/-- Uniform-constant exponential trace upper bound on the initial error
`e(0, APP_{∞, d}) ≤ exp((1 + C₀) ∑_{k < d} ω₀^{a_k})` with `C₀` independent of `d`. -/
theorem initialErr_expKorobov_le_exp_sum {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (d : ℕ), 1 ≤ d →
      let _ := factExpKorobovPos hp d
      let _ := factExpKorobovSum hp d
      initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b)) ≤
        Real.exp ((1 + C₀) * ∑ k : Fin d, ω₀ ^ (a k.1)) := by
  obtain ⟨b_star, hb_star, hbi⟩ := hp.b_pos_inf
  refine ⟨tailGeomConst ω₀ (a 0) b_star, tailGeomConst_nonneg hp.ω₀_pos _ _, fun d hd ↦ ?_⟩
  intro _ _
  rw [initialErr_periodicEmbeddingInfty d hd, tsum_expKorobovWeight_inv_sq hp d, Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le, ?_⟩
  calc ∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1))
      ≤ Real.exp (2 * (1 + tailGeomConst ω₀ (a 0) b_star) * ∑ k : Fin d, ω₀ ^ (a k.1)) :=
        prod_univ_trace_le_exp_sum hp hb_star hbi d
    _ = (Real.exp ((1 + tailGeomConst ω₀ (a 0) b_star) * ∑ k : Fin d, ω₀ ^ (a k.1))) ^ 2 := by
        rw [← Real.exp_nsmul]
        congr 1
        ring

/-- Uniform initial-error bound `e(0, APP_{∞, d}) ≤ M_Z` independent of `d` whenever
`∑_{j=0}^∞ ω₀^{a_j} < ∞`. -/
theorem exists_initialErr_expKorobov_le_of_summable {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (hsum : Summable fun j : ℕ ↦ ω₀ ^ (a j)) :
    ∃ M_Z : ℝ, 1 ≤ M_Z ∧ ∀ (d : ℕ), 1 ≤ d →
      let _ := factExpKorobovPos hp d
      let _ := factExpKorobovSum hp d
      initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b)) ≤ M_Z := by
  obtain ⟨C₀, hC₀, hle⟩ := initialErr_expKorobov_le_exp_sum hp
  have hS : 0 ≤ ∑' j : ℕ, ω₀ ^ (a j) :=
    tsum_nonneg fun j ↦ (Real.rpow_pos_of_pos hp.ω₀_pos _).le
  refine ⟨Real.exp ((1 + C₀) * ∑' j : ℕ, ω₀ ^ (a j)),
    Real.one_le_exp (mul_nonneg (by linarith) hS), fun d hd ↦ ?_⟩
  intro _ _
  refine (hle d hd).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by linarith)))
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ω₀ ^ a j) d]
  exact hsum.sum_le_tsum (Finset.range d) fun j _ ↦ (Real.rpow_pos_of_pos hp.ω₀_pos _).le

/-- Monotonicity from `abs` to `nor` for `EXP-(s, t)-WT` on `expKorobovWorstAll`. -/
theorem expKorobov_expSTWT_nor_of_abs {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) {s t : ℝ}
    (h :
      let nAbs : ℕ → ℝ → ℕ := fun d ε ↦
        let _ := factExpKorobovPos hp d
        let _ := factExpKorobovSum hp d
        expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε
      IsExpSTWT nAbs s t) :
    let nNor : ℕ → ℝ → ℕ := fun d ε ↦
      let _ := factExpKorobovPos hp d
      let _ := factExpKorobovSum hp d
      expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε
    IsExpSTWT nNor s t := by
  intro nNor δ hδ
  obtain ⟨M, hM⟩ := h δ hδ
  refine ⟨M, fun d ε hd hε hε1 hlarge ↦ ?_⟩
  let _ := factExpKorobovPos hp d
  let _ := factExpKorobovSum hp d
  let denom : ℝ := (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t
  have hL : 0 < 1 + Real.log ε⁻¹ := by
    have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1.le
    linarith [Real.log_nonneg h1]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  have hD : 0 < denom := by positivity
  by_cases hn : nNor d ε = 0
  · simp [hn, hδ]
  · have h1 : (1 : ℝ) ≤ (nNor d ε : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
    have hle : (nNor d ε : ℝ) ≤ (expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε : ℝ) :=
      Nat.cast_le.mpr (expKorobovWorstAll_nor_le_abs hp d hd hε)
    have hlog_le : Real.log (nNor d ε : ℝ) ≤
        Real.log (expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε : ℝ) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) hle
    rw [abs_of_nonneg (div_nonneg (Real.log_nonneg h1) hD.le)]
    calc Real.log (nNor d ε : ℝ) / denom
        ≤ Real.log (expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε : ℝ) / denom :=
          div_le_div_of_nonneg_right hlog_le hD.le
      _ ≤ |Real.log (expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε : ℝ) / denom| :=
          le_abs_self _
      _ < δ := hM d ε hd hε hε1 hlarge

end Helpers

/-! ### 2. Normalized `{0, 1}^d` and Anisotropic Box Lower Bounds -/

section CubeAndBoxLowerBounds

/-- Normalized `{0, 1}^d` lower bound: there exist `d`-independent constants `C₀ ≥ 0`, `C₁ > 0`
such that for every `d ≥ 1`, taking
`ε = (1 / 4) * exp(-((1 + C₀) * d)) * ω₀ ^ (d * a (d - 1) / 2)` gives `0 < ε < 1`,
`2^d < 2 * n^{NOR}(ε, d)`, and `1 + ln ε⁻¹ ≤ C₁ * d * (1 + a (d - 1))`. -/
theorem expKorobov_nWorstAll_nor_gt_half_card_of_cube {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) :
    ∃ (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 < C₁ ∧ ∀ (d : ℕ), 1 ≤ d →
      let _ := factExpKorobovPos hp d
      let _ := factExpKorobovSum hp d
      let ε : ℝ := (1 / 4 : ℝ) * Real.exp (-((1 + C₀) * (d : ℝ))) *
        ω₀ ^ ((d : ℝ) * a (d - 1) / 2)
      0 < ε ∧ ε < 1 ∧
        (2 : ℝ) ^ d < 2 * (expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε : ℝ) ∧
        1 + Real.log ε⁻¹ ≤ C₁ * (d : ℝ) * (1 + a (d - 1)) := by
  obtain ⟨C₀, hC₀, he₀_le⟩ := initialErr_expKorobov_le_exp_sum hp
  have hωinv : 1 < ω₀⁻¹ := (one_lt_inv₀ hp.ω₀_pos).mpr hp.ω₀_lt_one
  have hlogω : 0 < Real.log ω₀⁻¹ := Real.log_pos hωinv
  let C₁ : ℝ := max (2 + Real.log 4 + C₀) (Real.log ω₀⁻¹ / 2)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C₀, C₁, hC₀, hC₁, fun d hd ↦ ?_⟩
  intro _ _ ε
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have ha_pos : 0 < a (d - 1) := hp.a_pos (d - 1)
  have hexp_nn : 0 ≤ (d : ℝ) * a (d - 1) / 2 := by positivity
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (Real.rpow_pos_of_pos hp.ω₀_pos _)
  have hexp_le1 : Real.exp (-((1 + C₀) * (d : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hω_le1 : ω₀ ^ ((d : ℝ) * a (d - 1) / 2) ≤ 1 :=
    Real.rpow_le_one hp.ω₀_pos.le hp.ω₀_lt_one.le hexp_nn
  have hε_lt1 : ε < 1 := by
    dsimp [ε]
    have hmul : (1 / 4 : ℝ) * Real.exp (-((1 + C₀) * (d : ℝ))) *
        ω₀ ^ ((d : ℝ) * a (d - 1) / 2) ≤ (1 / 4 : ℝ) * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp_le1 (by norm_num)) hω_le1
        (Real.rpow_pos_of_pos hp.ω₀_pos _).le (by norm_num)
    linarith
  let F : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ ({0, 1} : Finset ℤ)
  have hF_ne : F.Nonempty := ⟨0, Fintype.mem_piFinset.mpr fun _ ↦ by simp⟩
  have hF_card : F.card = 2 ^ d := by
    rw [Fintype.card_piFinset]
    have h2 : ({0, 1} : Finset ℤ).card = 2 := by decide
    simp [h2]
  let e₀ := initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b))
  have he₀_pos : 0 < e₀ := initialErr_periodicEmbeddingInfty_pos d hd _
  have he₀_cube : e₀ ≤ Real.exp ((1 + C₀) * (d : ℝ)) := by
    refine (he₀_le d hd).trans (Real.exp_le_exp.mpr ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hsum_le : ∑ k : Fin d, ω₀ ^ (a k.1) ≤ ∑ _k : Fin d, (1 : ℝ) :=
      Finset.sum_le_sum fun k _ ↦
        Real.rpow_le_one hp.ω₀_pos.le hp.ω₀_lt_one.le (hp.a_pos k.1).le
    simpa using hsum_le
  have hF_low : ∀ h ∈ F, (2 * ε * criVal ErrorCriterion.nor e₀) ^ 2 <
      (expKorobovWeight d ω₀ a b h ^ 2)⁻¹ := by
    intro h hh
    have hh_mem : ∀ k : Fin d, h k = 0 ∨ h k = 1 := fun k ↦ by
      simpa using (Fintype.mem_piFinset.mp hh) k
    have hsum_h : ∑ k : Fin d, a k.1 * |(h k : ℝ)| ^ (b k.1) ≤ (d : ℝ) * a (d - 1) := by
      calc ∑ k : Fin d, a k.1 * |(h k : ℝ)| ^ (b k.1)
          ≤ ∑ _k : Fin d, a (d - 1) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk_le : k.1 ≤ d - 1 := Nat.le_pred_of_lt k.2
            have ha_le : a k.1 ≤ a (d - 1) := hp.a_mono hk_le
            rcases hh_mem k with h0 | h1
            · simp [h0, Real.zero_rpow (hp.b_pos k.1).ne', ha_pos.le]
            · simp [h1, ha_le]
        _ = (d : ℝ) * a (d - 1) := by simp
    have hrhs_ge : ω₀ ^ ((d : ℝ) * a (d - 1)) ≤ (expKorobovWeight d ω₀ a b h ^ 2)⁻¹ := by
      rw [expKorobovWeight_inv_sq hp.ω₀_pos]
      exact rpow_le_rpow_of_le_one_of_le hp.ω₀_pos hp.ω₀_lt_one.le hsum_h
    have he_prod : Real.exp (-((1 + C₀) * (d : ℝ))) * e₀ ≤ 1 := by
      calc Real.exp (-((1 + C₀) * (d : ℝ))) * e₀
          ≤ Real.exp (-((1 + C₀) * (d : ℝ))) * Real.exp ((1 + C₀) * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left he₀_cube (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hlhs_le : 2 * ε * criVal ErrorCriterion.nor e₀ ≤
        (1 / 2 : ℝ) * ω₀ ^ ((d : ℝ) * a (d - 1) / 2) := by
      rw [criVal_nor]
      dsimp [ε]
      calc 2 * ((1 / 4 : ℝ) * Real.exp (-((1 + C₀) * (d : ℝ))) *
              ω₀ ^ ((d : ℝ) * a (d - 1) / 2)) * e₀
          = (1 / 2 : ℝ) * (Real.exp (-((1 + C₀) * (d : ℝ))) * e₀) *
              ω₀ ^ ((d : ℝ) * a (d - 1) / 2) := by ring
        _ ≤ (1 / 2 : ℝ) * 1 * ω₀ ^ ((d : ℝ) * a (d - 1) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_prod (by norm_num))
              (Real.rpow_pos_of_pos hp.ω₀_pos _).le
        _ = (1 / 2 : ℝ) * ω₀ ^ ((d : ℝ) * a (d - 1) / 2) := by ring
    have hlhs_sq : (2 * ε * criVal ErrorCriterion.nor e₀) ^ 2 ≤
        (1 / 4 : ℝ) * ω₀ ^ ((d : ℝ) * a (d - 1)) := by
      have hnonneg : 0 ≤ 2 * ε * criVal ErrorCriterion.nor e₀ := by
        rw [criVal_nor]
        exact mul_nonneg (mul_nonneg zero_le_two hε_pos.le) he₀_pos.le
      calc (2 * ε * criVal ErrorCriterion.nor e₀) ^ 2
          ≤ ((1 / 2 : ℝ) * ω₀ ^ ((d : ℝ) * a (d - 1) / 2)) ^ 2 :=
            pow_le_pow_left₀ hnonneg hlhs_le 2
        _ = (1 / 4 : ℝ) * (ω₀ ^ ((d : ℝ) * a (d - 1) / 2)) ^ 2 := by ring
        _ = (1 / 4 : ℝ) * ω₀ ^ ((d : ℝ) * a (d - 1)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp.ω₀_pos.le]
            congr 2
            ring
    have hω_pos : 0 < ω₀ ^ ((d : ℝ) * a (d - 1)) := Real.rpow_pos_of_pos hp.ω₀_pos _
    linarith
  have hgt_nat : F.card < 2 * expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε :=
    expKorobov_nWorstAll_gt_half_card_of_finset hp d hd ErrorCriterion.nor hε_pos F hF_ne hF_low
  rw [hF_card] at hgt_nat
  have hgt_real : (2 : ℝ) ^ d < 2 * (expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε : ℝ) := by
    exact_mod_cast hgt_nat
  have hlog_bound : 1 + Real.log ε⁻¹ ≤ C₁ * (d : ℝ) * (1 + a (d - 1)) := by
    have hinv_eq : ε⁻¹ = 4 * Real.exp ((1 + C₀) * (d : ℝ)) *
        (ω₀⁻¹) ^ ((d : ℝ) * a (d - 1) / 2) := by
      dsimp [ε]
      rw [mul_inv, mul_inv, Real.exp_neg, inv_inv,
        ← Real.inv_rpow hp.ω₀_pos.le]
      norm_num
    have hlog_eq : Real.log ε⁻¹ = Real.log 4 + (1 + C₀) * (d : ℝ) +
        ((d : ℝ) * a (d - 1) / 2) * Real.log ω₀⁻¹ := by
      rw [hinv_eq, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
        Real.log_rpow (inv_pos.mpr hp.ω₀_pos)]
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hterm1 : 1 + Real.log 4 + (1 + C₀) * (d : ℝ) ≤ (2 + Real.log 4 + C₀) * (d : ℝ) := by
      nlinarith
    have hterm2 : (2 + Real.log 4 + C₀) * (d : ℝ) ≤ C₁ * (d : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hd_pos.le
    have hterm3 : ((d : ℝ) * a (d - 1) / 2) * Real.log ω₀⁻¹ ≤
        C₁ * (d : ℝ) * a (d - 1) := by
      calc ((d : ℝ) * a (d - 1) / 2) * Real.log ω₀⁻¹
          = (Real.log ω₀⁻¹ / 2) * (d : ℝ) * a (d - 1) := by ring
        _ ≤ C₁ * (d : ℝ) * a (d - 1) := by
            gcongr
            exact le_max_right _ _
    linarith
  exact ⟨hε_pos, hε_lt1, hgt_real, hlog_bound⟩

/-- Normalized anisotropic box lower bound: for `d ≥ 1`, `M_Z ≥ initialErr`, and `R ≥ 1`,
setting `M_k = ⌊(R / (2 d a_k))^{1 / b_k}⌋` and `ε = (1 / (4 M_Z)) * ω₀^{R / 4}` gives
`0 < ε < 1` and `∏_{k < d} (M_k + 1) < 2 * n^{NOR}(ε, d)`. -/
theorem expKorobov_nWorstAll_nor_gt_half_card_of_box {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (d : ℕ) (hd : 1 ≤ d)
    {M_Z : ℝ}
    (hMZ :
      let _ := factExpKorobovPos hp d
      let _ := factExpKorobovSum hp d
      initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b)) ≤ M_Z)
    {R : ℝ} (hR : 1 ≤ R) :
    let _ := factExpKorobovPos hp d
    let _ := factExpKorobovSum hp d
    let M : Fin d → ℕ := fun k ↦ Nat.floor ((R / (2 * (d : ℝ) * a k.1)) ^ (b k.1)⁻¹)
    let ε : ℝ := (1 / (4 * M_Z)) * ω₀ ^ (R / 4)
    0 < ε ∧ ε < 1 ∧
      ∏ k : Fin d, ((M k : ℝ) + 1) <
        2 * (expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε : ℝ) := by
  intro _ _ M ε
  let e₀ := initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b))
  have he₀_ge1 : 1 ≤ e₀ := initialErr_expKorobov_ge_one hp d hd
  have hMZ_ge1 : 1 ≤ M_Z := he₀_ge1.trans hMZ
  have hMZ_pos : 0 < M_Z := lt_of_lt_of_le zero_lt_one hMZ_ge1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos hp.ω₀_pos _)
  have hε_lt1 : ε < 1 := by
    dsimp [ε]
    have h1 : 1 / (4 * M_Z) ≤ 1 / 4 := by
      rw [one_div, one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    have h2 : ω₀ ^ (R / 4) ≤ 1 := Real.rpow_le_one hp.ω₀_pos.le hp.ω₀_lt_one.le (by positivity)
    have hprod : (1 / (4 * M_Z)) * ω₀ ^ (R / 4) ≤ (1 / 4 : ℝ) * 1 :=
      mul_le_mul h1 h2 (Real.rpow_pos_of_pos hp.ω₀_pos _).le (by norm_num)
    linarith
  let F : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun k : Fin d ↦ Finset.Icc (0 : ℤ) (M k : ℤ)
  have hF_ne : F.Nonempty :=
    ⟨0, Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg _⟩⟩
  have hF_card : F.card = ∏ k : Fin d, (M k + 1) := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Int.card_Icc]
    omega
  have hF_low : ∀ h ∈ F, (2 * ε * criVal ErrorCriterion.nor e₀) ^ 2 <
      (expKorobovWeight d ω₀ a b h ^ 2)⁻¹ := by
    intro h hh
    have hh_mem : ∀ k : Fin d, 0 ≤ h k ∧ h k ≤ (M k : ℤ) := fun k ↦
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hh k)
    have hsum_h : ∑ k : Fin d, a k.1 * |(h k : ℝ)| ^ (b k.1) ≤ R / 2 := by
      calc ∑ k : Fin d, a k.1 * |(h k : ℝ)| ^ (b k.1)
          ≤ ∑ _k : Fin d, (R / (2 * (d : ℝ))) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk_nn : (0 : ℝ) ≤ (h k : ℝ) := by exact_mod_cast (hh_mem k).1
            have hk_le_M : |(h k : ℝ)| ≤ (M k : ℝ) := by
              rw [abs_of_nonneg hk_nn]
              exact_mod_cast (hh_mem k).2
            have ha_k : 0 < a k.1 := hp.a_pos k.1
            have hb_k : 0 < b k.1 := hp.b_pos k.1
            have hbase_nn : 0 ≤ R / (2 * (d : ℝ) * a k.1) := by positivity
            have hM_le : (M k : ℝ) ≤ (R / (2 * (d : ℝ) * a k.1)) ^ (b k.1)⁻¹ :=
              Nat.floor_le (Real.rpow_nonneg hbase_nn _)
            have hpow : |(h k : ℝ)| ^ (b k.1) ≤ R / (2 * (d : ℝ) * a k.1) := by
              calc |(h k : ℝ)| ^ (b k.1)
                  ≤ ((R / (2 * (d : ℝ) * a k.1)) ^ (b k.1)⁻¹) ^ (b k.1) :=
                    Real.rpow_le_rpow (abs_nonneg _) (hk_le_M.trans hM_le) hb_k.le
                _ = R / (2 * (d : ℝ) * a k.1) := Real.rpow_inv_rpow hbase_nn hb_k.ne'
            calc a k.1 * |(h k : ℝ)| ^ (b k.1)
                ≤ a k.1 * (R / (2 * (d : ℝ) * a k.1)) := mul_le_mul_of_nonneg_left hpow ha_k.le
              _ = R / (2 * (d : ℝ)) := by field_simp [ha_k.ne', hd_pos.ne']
        _ = R / 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            field_simp [hd_pos.ne']
    have hrhs_ge : ω₀ ^ (R / 2) ≤ (expKorobovWeight d ω₀ a b h ^ 2)⁻¹ := by
      rw [expKorobovWeight_inv_sq hp.ω₀_pos]
      exact rpow_le_rpow_of_le_one_of_le hp.ω₀_pos hp.ω₀_lt_one.le hsum_h
    have hlhs_le : 2 * ε * criVal ErrorCriterion.nor e₀ ≤ (1 / 2 : ℝ) * ω₀ ^ (R / 4) := by
      rw [criVal_nor]
      dsimp [ε]
      have he_div : e₀ / M_Z ≤ 1 := (div_le_one hMZ_pos).mpr hMZ
      calc 2 * ((1 / (4 * M_Z)) * ω₀ ^ (R / 4)) * e₀
          = (1 / 2 : ℝ) * (e₀ / M_Z) * ω₀ ^ (R / 4) := by
            field_simp [hMZ_pos.ne']
            ring
        _ ≤ (1 / 2 : ℝ) * 1 * ω₀ ^ (R / 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_div (by norm_num))
              (Real.rpow_pos_of_pos hp.ω₀_pos _).le
        _ = (1 / 2 : ℝ) * ω₀ ^ (R / 4) := by ring
    have hlhs_sq : (2 * ε * criVal ErrorCriterion.nor e₀) ^ 2 ≤
        (1 / 4 : ℝ) * ω₀ ^ (R / 2) := by
      have hnonneg : 0 ≤ 2 * ε * criVal ErrorCriterion.nor e₀ := by
        rw [criVal_nor]
        exact mul_nonneg (mul_nonneg zero_le_two hε_pos.le)
          (lt_of_lt_of_le zero_lt_one he₀_ge1).le
      calc (2 * ε * criVal ErrorCriterion.nor e₀) ^ 2
          ≤ ((1 / 2 : ℝ) * ω₀ ^ (R / 4)) ^ 2 := pow_le_pow_left₀ hnonneg hlhs_le 2
        _ = (1 / 4 : ℝ) * (ω₀ ^ (R / 4)) ^ 2 := by ring
        _ = (1 / 4 : ℝ) * ω₀ ^ (R / 2) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp.ω₀_pos.le]
            congr 2
            ring
    have hω_pos : 0 < ω₀ ^ (R / 2) := Real.rpow_pos_of_pos hp.ω₀_pos _
    linarith
  have hgt_nat : F.card < 2 * expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε :=
    expKorobov_nWorstAll_gt_half_card_of_finset hp d hd ErrorCriterion.nor hε_pos F hF_ne hF_low
  rw [hF_card] at hgt_nat
  have hgt_real : (∏ k : Fin d, ((M k : ℝ) + 1)) <
      2 * (expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε : ℝ) := by
    exact_mod_cast hgt_nat
  exact ⟨hε_pos, hε_lt1, hgt_real⟩

end CubeAndBoxLowerBounds

/-! ### 3. Anisotropic Coordinate-Cutoff Box Upper Bound Helper -/

section CutoffBoxHelper

/-- Coordinate-cutoff box complexity bound: splitting coordinates at `J` yields
`n^{ABS}(ε, d) ≤ 3^J ∏_{k < d, k < J} max 1 (R₀ / a 0)^{1 / b_k}`. -/
theorem expKorobov_cutoff_box_le {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) {b_star : ℝ} (hb_star : 0 < b_star)
    (hbi : ∀ i : ℕ, b_star ≤ b i)
    (d : ℕ) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {M_Z R₀ : ℝ} (hMZ_nn : 0 ≤ M_Z) (hR₀ : 0 < R₀) (J : ℕ)
    (htrace : ∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1)) ≤ M_Z)
    (hhead : M_Z * (2 * (1 + tailGeomConst ω₀ (a 0 / 2) b_star) *
      (J : ℝ) * ω₀ ^ (R₀ / 2)) ≤ ε ^ 2 / 2)
    (htail_J : M_Z * (2 * (1 + tailGeomConst ω₀ (a 0 / 2) b_star) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2)) ≤ ε ^ 2 / 2) :
    let _ := factExpKorobovPos hp d
    let _ := factExpKorobovSum hp d
    (expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε : ℝ) ≤
      (3 : ℝ) ^ J *
        ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J),
          (max 1 (R₀ / a 0)) ^ (b k.1)⁻¹ := by
  intro _ _
  let C' := tailGeomConst ω₀ (a 0 / 2) b_star
  have hC'_nn : 0 ≤ C' := tailGeomConst_nonneg hp.ω₀_pos _ _
  let M : Fin d → ℕ := fun k ↦
    if k.1 < J then Nat.floor ((R₀ / a k.1) ^ (b k.1)⁻¹) else 0
  have hsum_le :
      (∑ j : Fin d, 2 * (1 + C') * ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1))) ≤
        2 * (1 + C') * ((J : ℝ) * ω₀ ^ (R₀ / 2) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2)) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsplit : (∑ j : Fin d, ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1))) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < J),
          ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1))) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1),
          ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1))) := by
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d))
        (fun j : Fin d ↦ j.1 < J) (fun j ↦ ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1)))
      simpa [not_lt] using hpart.symm
    rw [hsplit]
    have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < J),
        ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1))) ≤ (J : ℝ) * ω₀ ^ (R₀ / 2) := by
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < J),
          ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1)) ≤ ω₀ ^ (R₀ / 2) := by
        intro j hj
        have hjlt : j.1 < J := (Finset.mem_filter.mp hj).2
        have ha_j : 0 < a j.1 := hp.a_pos j.1
        have hb_j : 0 < b j.1 := hp.b_pos j.1
        have hM_def : M j = Nat.floor ((R₀ / a j.1) ^ (b j.1)⁻¹) := ite_eq_left hjlt
        have hlt : (R₀ / a j.1) ^ (b j.1)⁻¹ < (M j : ℝ) + 1 := by
          rw [hM_def]
          exact Nat.lt_floor_add_one _
        have hpow_ge : R₀ / a j.1 ≤ (M j + 1 : ℝ) ^ (b j.1) := by
          calc R₀ / a j.1
              = ((R₀ / a j.1) ^ (b j.1)⁻¹) ^ (b j.1) :=
                (Real.rpow_inv_rpow (div_nonneg hR₀.le ha_j.le) hb_j.ne').symm
            _ ≤ (M j + 1 : ℝ) ^ (b j.1) :=
                Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hR₀.le ha_j.le) _) hlt.le hb_j.le
        have hexp_ge : R₀ / 2 ≤ (a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1) := by
          calc R₀ / 2
              = (a j.1 / 2) * (R₀ / a j.1) := by field_simp [ha_j.ne']
            _ ≤ (a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1) :=
                mul_le_mul_of_nonneg_left hpow_ge (half_pos ha_j).le
        exact rpow_le_rpow_of_le_one_of_le hp.ω₀_pos hp.ω₀_lt_one.le hexp_ge
      have hcard_le : (Finset.univ.filter (fun j : Fin d ↦ j.1 < J)).card ≤ J := by
        calc (Finset.univ.filter (fun j : Fin d ↦ j.1 < J)).card
            ≤ (Finset.range J).card :=
              Finset.card_le_card_of_injOn Fin.val
                (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
          _ = J := Finset.card_range J
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < J),
              ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1))
          ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < J), ω₀ ^ (R₀ / 2) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.univ.filter (fun j : Fin d ↦ j.1 < J)).card : ℝ) * ω₀ ^ (R₀ / 2) := by
            simp
        _ ≤ (J : ℝ) * ω₀ ^ (R₀ / 2) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le)
              (Real.rpow_pos_of_pos hp.ω₀_pos _).le
    have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1),
        ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1))) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjge : ¬ j.1 < J := not_lt.mpr (Finset.mem_filter.mp hj).2
      have hM_def : M j = 0 := ite_eq_right hjge
      simp [hM_def]
    linarith
  have hbox_tail :
      (∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1))) *
        (∑ j : Fin d, 2 * (1 + C') * ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1))) ≤
      (ε * criVal ErrorCriterion.abs
        (initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b)))) ^ 2 := by
    rw [criVal_abs, mul_one]
    have hsum_nn : 0 ≤ ∑ j : Fin d, 2 * (1 + C') *
        ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1)) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (Real.rpow_pos_of_pos hp.ω₀_pos _).le
    calc (∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1))) *
          (∑ j : Fin d, 2 * (1 + C') * ω₀ ^ ((a j.1 / 2) * (M j + 1 : ℝ) ^ (b j.1)))
        ≤ M_Z * (2 * (1 + C') * ((J : ℝ) * ω₀ ^ (R₀ / 2) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2))) :=
          mul_le_mul htrace hsum_le hsum_nn hMZ_nn
      _ = M_Z * (2 * (1 + C') * (J : ℝ) * ω₀ ^ (R₀ / 2)) +
          M_Z * (2 * (1 + C') *
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2)) := by ring
      _ ≤ ε ^ 2 / 2 + ε ^ 2 / 2 := add_le_add hhead htail_J
      _ = ε ^ 2 := add_halves _
  have hbox := expKorobov_box_upper_bound hp hb_star hbi d hd ErrorCriterion.abs hε M hbox_tail
  have hbox_real : (expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε : ℝ) ≤
      ∏ k : Fin d, (2 * (M k : ℝ) + 1) := by
    exact_mod_cast hbox
  let U : ℝ := max 1 (R₀ / a 0)
  have hU1 : 1 ≤ U := le_max_left _ _
  have hsplit_prod : (∏ k : Fin d, (2 * (M k : ℝ) + 1)) =
      (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J), (2 * (M k : ℝ) + 1)) *
      (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ J ≤ k.1), (2 * (M k : ℝ) + 1)) := by
    have hpart := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin d))
      (fun k : Fin d ↦ k.1 < J) (fun k ↦ (2 * (M k : ℝ) + 1))
    simpa [not_lt] using hpart.symm
  have htail_one : (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ J ≤ k.1),
      (2 * (M k : ℝ) + 1)) = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hkge : ¬ k.1 < J := not_lt.mpr (Finset.mem_filter.mp hk).2
    have hM_def : M k = 0 := ite_eq_right hkge
    simp [hM_def]
  have hhead_le : (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J),
      (2 * (M k : ℝ) + 1)) ≤
      (3 : ℝ) ^ J * ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J), U ^ (b k.1)⁻¹ := by
    have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J),
        (2 * (M k : ℝ) + 1) ≤ 3 * U ^ (b k.1)⁻¹ := by
      intro k hk
      have hklt : k.1 < J := (Finset.mem_filter.mp hk).2
      have hM_def : M k = Nat.floor ((R₀ / a k.1) ^ (b k.1)⁻¹) := ite_eq_left hklt
      rw [hM_def]
      have ha_k : 0 < a k.1 := hp.a_pos k.1
      have hle_U : R₀ / a k.1 ≤ U := by
        calc R₀ / a k.1
            ≤ R₀ / a 0 := div_le_div_of_nonneg_left hR₀.le hp.a_zero_pos (hp.a_mono (Nat.zero_le _))
          _ ≤ U := le_max_right _ _
      exact two_mul_floor_add_one_le (div_nonneg hR₀.le ha_k.le) (hp.b_pos k.1) hU1 hle_U
    have hprod_le : (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J),
        (2 * (M k : ℝ) + 1)) ≤
        ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J), (3 * U ^ (b k.1)⁻¹) :=
      prod_finset_le_prod_finset_of_nonneg _
        (fun k _ ↦ by positivity) hterm
    rw [Finset.prod_mul_distrib, Finset.prod_const] at hprod_le
    have hcard_le : (Finset.univ.filter (fun k : Fin d ↦ k.1 < J)).card ≤ J := by
      calc (Finset.univ.filter (fun k : Fin d ↦ k.1 < J)).card
          ≤ (Finset.range J).card :=
            Finset.card_le_card_of_injOn Fin.val
              (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
        _ = J := Finset.card_range J
    have h3_le : (3 : ℝ) ^ (Finset.univ.filter (fun k : Fin d ↦ k.1 < J)).card ≤ (3 : ℝ) ^ J :=
      pow_le_pow_right₀ (by norm_num) hcard_le
    refine hprod_le.trans (mul_le_mul_of_nonneg_right h3_le ?_)
    exact Finset.prod_nonneg fun k _ ↦ (Real.rpow_pos_of_pos (by linarith) _).le
  calc (expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε : ℝ)
      ≤ ∏ k : Fin d, (2 * (M k : ℝ) + 1) := hbox_real
    _ = (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J), (2 * (M k : ℝ) + 1)) * 1 := by
        rw [hsplit_prod, htail_one]
    _ = ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J), (2 * (M k : ℝ) + 1) := mul_one _
    _ ≤ (3 : ℝ) ^ J * ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J), U ^ (b k.1)⁻¹ :=
        hhead_le

end CutoffBoxHelper

/-! ### 4. Part 1: `EXP-SPT` and `EXP-PT` Characterization -/

section ExpSPTAndPT

/-- Equivalence between positive `EReal` `liminf` of `(ln a_j) / j` and an eventual linear lower
bound `c * j ≤ ln a_j` (`c > 0`). Using `EReal` ensures sequences with `(ln a_j) / j → ∞`
satisfy `0 < liminf`. -/
theorem expKorobov_liminf_log_div_pos_iff (a : ℕ → ℝ) :
    (0 : EReal) <
        Filter.liminf (fun j : ℕ ↦ ((Real.log (a j) / (j : ℝ) : ℝ) : EReal)) atTop ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop, c * (j : ℝ) ≤ Real.log (a j) := by
  constructor
  · intro hlim
    obtain ⟨c, hc0, hclim⟩ := EReal.exists_between_coe_real hlim
    have hc_pos : 0 < c := by exact_mod_cast hc0
    have hev_lt : ∀ᶠ j : ℕ in atTop,
        (c : EReal) < ((Real.log (a j) / (j : ℝ) : ℝ) : EReal) :=
      Filter.eventually_lt_of_lt_liminf hclim
    refine ⟨c, hc_pos, ?_⟩
    filter_upwards [hev_lt, Filter.eventually_ge_atTop 1] with j hcj hj1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hj1)
    have hlt_real : c < Real.log (a j) / (j : ℝ) := by exact_mod_cast hcj
    exact ((lt_div_iff₀ hj_pos).mp hlt_real).le
  · rintro ⟨c, hc_pos, hce⟩
    have hev_le : ∀ᶠ j : ℕ in atTop,
        (c : EReal) ≤ ((Real.log (a j) / (j : ℝ) : ℝ) : EReal) := by
      filter_upwards [hce, Filter.eventually_ge_atTop 1] with j hcj hj1
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hj1)
      have hle_real : c ≤ Real.log (a j) / (j : ℝ) := (le_div_iff₀ hj_pos).mpr hcj
      exact_mod_cast hle_real
    have hle_lim : (c : EReal) ≤
        Filter.liminf (fun j : ℕ ↦ ((Real.log (a j) / (j : ℝ) : ℝ) : EReal)) atTop :=
      Filter.le_liminf_of_le (by isBoundedDefault) hev_le
    have hc0 : (0 : EReal) < (c : EReal) := by exact_mod_cast hc_pos
    exact lt_of_lt_of_le hc0 hle_lim

private lemma expPT_nor_implies_linear_log {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b)
    (hpt :
      let nNor : ℕ → ℝ → ℕ := fun d ε ↦
        let _ := factExpKorobovPos hp d
        let _ := factExpKorobovSum hp d
        expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε
      IsExpPT nNor) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop, c * (j : ℝ) ≤ Real.log (a j) := by
  obtain ⟨C, p, q, hC, hp_nn, hq_nn, hbound⟩ := hpt
  obtain ⟨C₀, C₁, _, hC₁, hcube⟩ := expKorobov_nWorstAll_nor_gt_half_card_of_cube hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_dom : ∀ᶠ d : ℕ in atTop,
      Real.log (2 * C * C₁ ^ p) + (q + p) * Real.log (d : ℝ) ≤
        (Real.log 2 / 2) * (d : ℝ) := by
    have hcoeff : 0 < (Real.log 2 / 4) / (max 1 (q + p)) := by positivity
    have h_ev1 : ∀ᶠ d : ℕ in atTop,
        Real.log (d : ℝ) ≤ ((Real.log 2 / 4) / (max 1 (q + p))) * (d : ℝ) := by
      have hγ : (0 : ℝ) < 1 / 2 := by norm_num
      have h_sqrt : ∀ᶠ d : ℕ in atTop,
          2 * (d : ℝ) ^ (1 / 2 : ℝ) ≤ ((Real.log 2 / 4) / (max 1 (q + p))) * (d : ℝ) := by
        have h_lim := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
          tendsto_natCast_atTop_atTop
        filter_upwards [h_lim (Filter.eventually_ge_atTop (2 / ((Real.log 2 / 4) / max 1 (q + p)))),
          Filter.eventually_ge_atTop 1] with d hd hd1
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd1)
        have hsqrt_sq : (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) = (d : ℝ) := by
          rw [← Real.rpow_add hd_pos]
          norm_num
        dsimp [Function.comp] at hd
        have hc_pos : 0 < (Real.log 2 / 4) / max 1 (q + p) := hcoeff
        have hd' : 2 ≤ ((Real.log 2 / 4) / max 1 (q + p)) * (d : ℝ) ^ (1 / 2 : ℝ) :=
          (div_le_iff₀' hc_pos).mp hd
        calc 2 * (d : ℝ) ^ (1 / 2 : ℝ)
            ≤ (((Real.log 2 / 4) / max 1 (q + p)) * (d : ℝ) ^ (1 / 2 : ℝ)) *
                (d : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hd' (Real.rpow_pos_of_pos hd_pos _).le
          _ = ((Real.log 2 / 4) / max 1 (q + p)) *
                ((d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ = ((Real.log 2 / 4) / max 1 (q + p)) * (d : ℝ) := by rw [hsqrt_sq]
      filter_upwards [h_sqrt, Filter.eventually_ge_atTop 1] with d hd hd1
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd1)
      have hlog_le : Real.log (d : ℝ) ≤ 2 * (d : ℝ) ^ (1 / 2 : ℝ) := by
        simpa using expKorobov_log_le_inv_mul_rpow hd_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      exact hlog_le.trans hd
    have h_ev2 : ∀ᶠ d : ℕ in atTop,
        Real.log (2 * C * C₁ ^ p) ≤ (Real.log 2 / 4) * (d : ℝ) := by
      have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
      exact hnat.eventually_ge_atTop (Real.log (2 * C * C₁ ^ p) / (Real.log 2 / 4)) |>.mono
        fun d hd ↦ by
          calc Real.log (2 * C * C₁ ^ p)
              = (Real.log 2 / 4) * (Real.log (2 * C * C₁ ^ p) / (Real.log 2 / 4)) := by
                field_simp [hlog2.ne']
            _ ≤ (Real.log 2 / 4) * (d : ℝ) :=
                mul_le_mul_of_nonneg_left hd (by positivity)
    filter_upwards [h_ev1, h_ev2, Filter.eventually_ge_atTop 1] with d hd1 hd2 hd_ge1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd_ge1)
    have hqp : q + p ≤ max 1 (q + p) := le_max_right _ _
    have hmax_pos : 0 < max 1 (q + p) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmul : (q + p) * Real.log (d : ℝ) ≤ (Real.log 2 / 4) * (d : ℝ) := by
      calc (q + p) * Real.log (d : ℝ)
          ≤ max 1 (q + p) * Real.log (d : ℝ) :=
            mul_le_mul_of_nonneg_right hqp (Real.log_nonneg (Nat.one_le_cast.mpr hd_ge1))
        _ ≤ max 1 (q + p) * (((Real.log 2 / 4) / max 1 (q + p)) * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hd1 hmax_pos.le
        _ = (Real.log 2 / 4) * (d : ℝ) := by field_simp [hmax_pos.ne']
    linarith
  have hmain_ev : ∀ᶠ d : ℕ in atTop,
      (Real.log 2 / 2) * (d : ℝ) < p * Real.log (1 + a (d - 1)) := by
    filter_upwards [hlog_dom, Filter.eventually_ge_atTop 1] with d hdom hd
    let _ := factExpKorobovPos hp d
    let _ := factExpKorobovSum hp d
    obtain ⟨hε_pos, hε_lt1, h2d, hlogε⟩ := hcube d hd
    have hpt_d := hbound d _ hd hε_pos hε_lt1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
    have ha_nn : 0 ≤ 1 + a (d - 1) := by linarith [hp.a_pos (d - 1)]
    have ha_pos : 0 < 1 + a (d - 1) := by linarith [hp.a_pos (d - 1)]
    have hpow_le : (Real.log ((1 / 4 * Real.exp (-((1 + C₀) * (d : ℝ))) *
          ω₀ ^ ((d : ℝ) * a (d - 1) / 2))⁻¹) + 1) ^ p ≤
        (C₁ * (d : ℝ) * (1 + a (d - 1))) ^ p := by
      refine Real.rpow_le_rpow ?_ (by linarith) hp_nn
      have h1 : 1 ≤ ((1 / 4 : ℝ) * Real.exp (-((1 + C₀) * (d : ℝ))) *
          ω₀ ^ ((d : ℝ) * a (d - 1) / 2))⁻¹ := (one_le_inv₀ hε_pos).mpr hε_lt1.le
      linarith [Real.log_nonneg h1]
    have h2d_bound : (2 : ℝ) ^ d <
        (2 * C * C₁ ^ p) * (d : ℝ) ^ (q + p) * (1 + a (d - 1)) ^ p := by
      calc (2 : ℝ) ^ d
          < 2 * (expKorobovWorstAll ω₀ a b ErrorCriterion.nor d _ : ℝ) := h2d
        _ ≤ 2 * (C * (d : ℝ) ^ q * (Real.log ((1 / 4 * Real.exp (-((1 + C₀) * (d : ℝ))) *
              ω₀ ^ ((d : ℝ) * a (d - 1) / 2))⁻¹) + 1) ^ p) := by gcongr
        _ ≤ 2 * (C * (d : ℝ) ^ q * (C₁ * (d : ℝ) * (1 + a (d - 1))) ^ p) := by gcongr
        _ = (2 * C * C₁ ^ p) * (d : ℝ) ^ (q + p) * (1 + a (d - 1)) ^ p := by
            rw [Real.mul_rpow (by positivity) ha_nn, Real.mul_rpow hC₁.le hd_pos.le,
              Real.rpow_add hd_pos]
            ring
    have hlog_ineq : (d : ℝ) * Real.log 2 <
        Real.log (2 * C * C₁ ^ p) + (q + p) * Real.log (d : ℝ) + p * Real.log (1 + a (d - 1)) := by
      have hlhs : Real.log ((2 : ℝ) ^ d) = (d : ℝ) * Real.log 2 := by simp
      have hrhs : Real.log ((2 * C * C₁ ^ p) * (d : ℝ) ^ (q + p) * (1 + a (d - 1)) ^ p) =
          Real.log (2 * C * C₁ ^ p) + (q + p) * Real.log (d : ℝ) +
            p * Real.log (1 + a (d - 1)) := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_rpow hd_pos, Real.log_rpow ha_pos]
      rw [← hlhs, ← hrhs]
      exact Real.log_lt_log (by positivity) h2d_bound
    linarith
  have hp_pos : 0 < p := by
    by_contra hp_le0
    have hp0 : p = 0 := le_antisymm (not_lt.mp hp_le0) hp_nn
    obtain ⟨d, hd_ev, hd1⟩ := (hmain_ev.and (Filter.eventually_ge_atTop 1)).exists
    rw [hp0, zero_mul] at hd_ev
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd1)
    linarith [mul_pos (half_pos hlog2) hd_pos]
  let c' : ℝ := Real.log 2 / (2 * p)
  have hc'_pos : 0 < c' := by positivity
  have hlog1p_ev : ∀ᶠ d : ℕ in atTop, c' * (d : ℝ) ≤ Real.log (1 + a (d - 1)) := by
    filter_upwards [hmain_ev] with d hd
    have h1 : (Real.log 2 / 2) * (d : ℝ) ≤ p * Real.log (1 + a (d - 1)) := hd.le
    calc c' * (d : ℝ)
        = ((Real.log 2 / 2) * (d : ℝ)) / p := by dsimp [c']; ring
      _ ≤ (p * Real.log (1 + a (d - 1))) / p := div_le_div_of_nonneg_right h1 hp_pos.le
      _ = Real.log (1 + a (d - 1)) := by field_simp [hp_pos.ne']
  have ha_shift : ∀ᶠ d : ℕ in atTop, (c' / 2) * (d : ℝ) ≤ Real.log (a (d - 1)) := by
    have h_ev2 : ∀ᶠ d : ℕ in atTop, Real.log 2 ≤ (c' / 2) * (d : ℝ) := by
      exact (tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.log 2 / (c' / 2))).mono
        fun d hd ↦ by
          calc Real.log 2
              = (c' / 2) * (Real.log 2 / (c' / 2)) := by field_simp [hc'_pos.ne']
            _ ≤ (c' / 2) * (d : ℝ) := mul_le_mul_of_nonneg_left hd (by positivity)
    filter_upwards [hlog1p_ev, h_ev2, Filter.eventually_ge_atTop 1] with d hd1 hd2 hd_ge1
    have h1pa_ge2 : 2 ≤ 1 + a (d - 1) := by
      have hlog_ge : Real.log 2 ≤ Real.log (1 + a (d - 1)) := by linarith
      exact (Real.log_le_log_iff (by norm_num) (by linarith [hp.a_pos (d - 1)])).mp hlog_ge
    have ha_ge : (1 + a (d - 1)) / 2 ≤ a (d - 1) := by linarith
    have hlog_a : Real.log ((1 + a (d - 1)) / 2) ≤ Real.log (a (d - 1)) :=
      Real.log_le_log (by linarith [hp.a_pos (d - 1)]) ha_ge
    rw [Real.log_div (by linarith [hp.a_pos (d - 1)]) (by norm_num)] at hlog_a
    linarith
  refine ⟨c' / 2, half_pos hc'_pos, ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ha_shift
  refine Filter.eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩
  have hstep := hN (j + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hstep
  have hj_le : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
  calc (c' / 2) * (j : ℝ)
      ≤ (c' / 2) * ((j + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hj_le (half_pos hc'_pos).le
    _ ≤ Real.log (a j) := hstep

private lemma expPT_nor_implies_summable_b_inv {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b)
    (hpt :
      let nNor : ℕ → ℝ → ℕ := fun d ε ↦
        let _ := factExpKorobovPos hp d
        let _ := factExpKorobovSum hp d
        expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε
      IsExpPT nNor) :
    Summable fun j : ℕ ↦ (b j)⁻¹ := by
  obtain ⟨C, p, q, hC, hp_nn, _, hbound⟩ := hpt
  have hlogω : 0 < Real.log ω₀⁻¹ := Real.log_pos ((one_lt_inv₀ hp.ω₀_pos).mpr hp.ω₀_lt_one)
  refine summable_of_sum_range_le (c := p) (fun j ↦ inv_nonneg.mpr (hp.b_pos j).le) fun d ↦ ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simpa using hp_nn
  · have hd : 1 ≤ d := hd_pos
    let _ := factExpKorobovPos hp d
    let _ := factExpKorobovSum hp d
    let M_Z := initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b))
    have hMZ_ge1 : 1 ≤ M_Z := initialErr_expKorobov_ge_one hp d hd
    have hMZ_pos : 0 < M_Z := lt_of_lt_of_le zero_lt_one hMZ_ge1
    let S_d : ℝ := ∑ k : Fin d, (b k.1)⁻¹
    have hS_eq : S_d = ∑ j ∈ Finset.range d, (b j)⁻¹ :=
      Fin.sum_univ_eq_sum_range (fun j ↦ (b j)⁻¹) d
    rw [← hS_eq]
    by_contra hlt
    push Not at hlt
    have hdiff_pos : 0 < S_d - p := sub_pos.mpr hlt
    let c_d : ℝ := ∏ k : Fin d, (2 * (d : ℝ) * a k.1) ^ (-(b k.1)⁻¹)
    have hc_d_pos : 0 < c_d := Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos
      (mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hd_pos)) (hp.a_pos k.1)) _
    let K_d : ℝ := 2 * C * (d : ℝ) ^ q * (1 + Real.log ω₀⁻¹ / 4) ^ p
    have hK_d_pos : 0 < K_d := by positivity
    have hR_large : ∀ R : ℝ, max 1 (1 + Real.log (4 * M_Z)) ≤ R →
        c_d * R ^ S_d < K_d * R ^ p := by
      intro R hR_ge
      have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR_ge
      have hR_log : 1 + Real.log (4 * M_Z) ≤ R := le_trans (le_max_right _ _) hR_ge
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
      obtain ⟨hε_pos, hε_lt1, hbox⟩ :=
        expKorobov_nWorstAll_nor_gt_half_card_of_box hp d hd (le_refl M_Z) hR1
      let ε : ℝ := (1 / (4 * M_Z)) * ω₀ ^ (R / 4)
      have hε_inv : ε⁻¹ = 4 * M_Z * (ω₀⁻¹) ^ (R / 4) := by
        dsimp [ε]
        rw [mul_inv, one_div, inv_inv, ← Real.inv_rpow hp.ω₀_pos.le]
      have hlogε_le : Real.log ε⁻¹ + 1 ≤ (1 + Real.log ω₀⁻¹ / 4) * R := by
        have hlog_eq : Real.log ε⁻¹ = Real.log (4 * M_Z) + (R / 4) * Real.log ω₀⁻¹ := by
          rw [hε_inv, Real.log_mul (by positivity)
              (Real.rpow_pos_of_pos (inv_pos.mpr hp.ω₀_pos) _).ne',
            Real.log_rpow (inv_pos.mpr hp.ω₀_pos)]
        nlinarith
      have hlogε_nn : 0 ≤ Real.log ε⁻¹ + 1 := by
        have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr hε_lt1.le
        linarith [Real.log_nonneg h1]
      have hrhs : 2 * (expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε : ℝ) ≤ K_d * R ^ p := by
        have hpt_d := hbound d ε hd hε_pos hε_lt1
        calc 2 * (expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε : ℝ)
            ≤ 2 * (C * (d : ℝ) ^ q * (Real.log ε⁻¹ + 1) ^ p) := by gcongr
          _ ≤ 2 * (C * (d : ℝ) ^ q * ((1 + Real.log ω₀⁻¹ / 4) * R) ^ p) := by gcongr
          _ = K_d * R ^ p := by
              rw [Real.mul_rpow (by positivity) hR_pos.le]
              dsimp [K_d]
              ring
      have hlhs : c_d * R ^ S_d <
          ∏ k : Fin d, ((Nat.floor ((R / (2 * (d : ℝ) * a k.1)) ^ (b k.1)⁻¹) : ℝ) + 1) := by
        have hterm_lt : ∀ k : Fin d,
            (2 * (d : ℝ) * a k.1) ^ (-(b k.1)⁻¹) * R ^ (b k.1)⁻¹ <
              (Nat.floor ((R / (2 * (d : ℝ) * a k.1)) ^ (b k.1)⁻¹) : ℝ) + 1 := by
          intro k
          have hdak_pos : 0 < 2 * (d : ℝ) * a k.1 :=
            mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hd_pos)) (hp.a_pos k.1)
          have heq : (2 * (d : ℝ) * a k.1) ^ (-(b k.1)⁻¹) * R ^ (b k.1)⁻¹ =
              (R / (2 * (d : ℝ) * a k.1)) ^ (b k.1)⁻¹ := by
            rw [div_eq_mul_inv, Real.mul_rpow hR_pos.le (inv_nonneg.mpr hdak_pos.le),
              Real.inv_rpow hdak_pos.le, ← Real.rpow_neg hdak_pos.le, mul_comm]
          rw [heq]
          exact Nat.lt_floor_add_one _
        have hprod_eq : c_d * R ^ S_d =
            ∏ k : Fin d, ((2 * (d : ℝ) * a k.1) ^ (-(b k.1)⁻¹) * R ^ (b k.1)⁻¹) := by
          rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hR_pos]
        rw [hprod_eq]
        have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
        refine Finset.prod_lt_prod_of_nonempty₀ (fun k _ ↦ mul_pos
          (Real.rpow_pos_of_pos (mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hd_pos))
            (hp.a_pos k.1)) _)
          (Real.rpow_pos_of_pos hR_pos _)) (fun k _ ↦ hterm_lt k) Finset.univ_nonempty
      exact hlhs.trans (hbox.trans_le hrhs)
    obtain ⟨R, hR_ge, hR_big⟩ :=
      ((tendsto_rpow_atTop hdiff_pos).eventually_ge_atTop (K_d / c_d) |>.and
        (Filter.eventually_ge_atTop (max 1 (1 + Real.log (4 * M_Z))))).exists
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hR_big)
    have hmul : K_d / c_d * R ^ p ≤ R ^ (S_d - p) * R ^ p :=
      mul_le_mul_of_nonneg_right hR_ge (Real.rpow_pos_of_pos hR_pos p).le
    rw [← Real.rpow_add hR_pos, sub_add_cancel] at hmul
    have hmul2 : K_d * R ^ p ≤ c_d * R ^ S_d := by
      calc K_d * R ^ p
          = c_d * (K_d / c_d * R ^ p) := by field_simp [hc_d_pos.ne']
        _ ≤ c_d * R ^ S_d := mul_le_mul_of_nonneg_left hmul hc_d_pos.le
    linarith [hR_large R hR_big]

private lemma expSPT_abs_of_params {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b)
    (hb_sum : Summable fun j : ℕ ↦ (b j)⁻¹)
    {c : ℝ} (hc_pos : 0 < c) (hce : ∀ᶠ j : ℕ in atTop, c * (j : ℝ) ≤ Real.log (a j)) :
    let nAbs : ℕ → ℝ → ℕ := fun d ε ↦
      let _ := factExpKorobovPos hp d
      let _ := factExpKorobovSum hp d
      expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε
    IsExpSPT nAbs := by
  intro nAbs
  obtain ⟨b_star, hb_star, hbi⟩ := hp.b_pos_inf
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp hce
  let j₁ : ℕ := max 1 j₀
  have hj₁_exp : ∀ j : ℕ, j₁ ≤ j → Real.exp (c * (j : ℝ)) ≤ a j := by
    intro j hj
    have hj0 : j₀ ≤ j := le_trans (le_max_right _ _) hj
    have hlog := hj₀ j hj0
    rw [← Real.exp_le_exp] at hlog
    rwa [Real.exp_log (hp.a_pos j)] at hlog
  have ha_sum : Summable fun j : ℕ ↦ ω₀ ^ (a j) := by
    have hq_lt1 : ω₀ ^ c < 1 := Real.rpow_lt_one hp.ω₀_pos.le hp.ω₀_lt_one hc_pos
    have hgeom : Summable fun j : ℕ ↦ (ω₀ ^ c) ^ j :=
      summable_geometric_of_lt_one (Real.rpow_pos_of_pos hp.ω₀_pos c).le hq_lt1
    rw [← summable_nat_add_iff j₁]
    refine ((summable_nat_add_iff j₁).mpr hgeom).of_nonneg_of_le
      (fun _ ↦ (Real.rpow_pos_of_pos hp.ω₀_pos _).le) fun n ↦ ?_
    have hexp_ge : c * ((n + j₁ : ℕ) : ℝ) ≤ a (n + j₁) := by
      have h1 : 1 + c * ((n + j₁ : ℕ) : ℝ) ≤ Real.exp (c * ((n + j₁ : ℕ) : ℝ)) := by
        linarith [Real.add_one_le_exp (c * ((n + j₁ : ℕ) : ℝ))]
      linarith [hj₁_exp (n + j₁) (Nat.le_add_left j₁ n)]
    calc ω₀ ^ (a (n + j₁))
        ≤ ω₀ ^ (c * ((n + j₁ : ℕ) : ℝ)) :=
          rpow_le_rpow_of_le_one_of_le hp.ω₀_pos hp.ω₀_lt_one.le hexp_ge
      _ = (ω₀ ^ c) ^ (n + j₁) := by
          rw [← Real.rpow_natCast (ω₀ ^ c), ← Real.rpow_mul hp.ω₀_pos.le]
  let C₀ := tailGeomConst ω₀ (a 0) b_star
  let C' := tailGeomConst ω₀ (a 0 / 2) b_star
  let S_a : ℝ := ∑' j : ℕ, ω₀ ^ (a j)
  have hS_a_nn : 0 ≤ S_a := tsum_nonneg fun j ↦ (Real.rpow_pos_of_pos hp.ω₀_pos _).le
  let M_Z : ℝ := Real.exp (2 * (1 + C₀) * S_a)
  have hMZ_ge1 : 1 ≤ M_Z :=
    Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two
      (by linarith [tailGeomConst_nonneg hp.ω₀_pos (a 0) b_star])) hS_a_nn)
  have hMZ_pos : 0 < M_Z := lt_of_lt_of_le zero_lt_one hMZ_ge1
  have hC'_nn : 0 ≤ C' := tailGeomConst_nonneg hp.ω₀_pos _ _
  let q₀ : ℝ := ω₀ ^ (c / 2)
  have hq₀_pos : 0 < q₀ := Real.rpow_pos_of_pos hp.ω₀_pos _
  have hq₀_lt1 : q₀ < 1 := Real.rpow_lt_one hp.ω₀_pos.le hp.ω₀_lt_one (half_pos hc_pos)
  have hlogω : 0 < Real.log ω₀⁻¹ := Real.log_pos ((one_lt_inv₀ hp.ω₀_pos).mpr hp.ω₀_lt_one)
  let D₁ : ℝ := max 1 (4 * (1 + C') * M_Z * (1 - q₀)⁻¹)
  have hD₁_ge1 : 1 ≤ D₁ := le_max_left _ _
  let A₁ : ℝ := max 1 (2 * (2 + Real.log D₁) / Real.log ω₀⁻¹)
  have hA₁_ge1 : 1 ≤ A₁ := le_max_left _ _
  let J_const : ℝ := (j₁ : ℝ) + c⁻¹ * Real.log A₁ + 1
  have hJ_const_ge1 : 1 ≤ J_const := by
    have hj1_nn : (0 : ℝ) ≤ (j₁ : ℝ) := Nat.cast_nonneg j₁
    have hlogA₁ : 0 ≤ Real.log A₁ := Real.log_nonneg hA₁_ge1
    have hc_inv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc_pos.le
    nlinarith
  let C_J : ℝ := J_const + c⁻¹
  have hC_J_pos : 0 < C_J := by positivity
  let D₂ : ℝ := max 1 (4 * (1 + C') * M_Z * C_J)
  have hD₂_ge1 : 1 ≤ D₂ := le_max_left _ _
  let C_R : ℝ := 2 * (2 + Real.log D₂ + 1) / Real.log ω₀⁻¹
  have hC_R_pos : 0 < C_R := by
    have hlogD₂ : 0 ≤ Real.log D₂ := Real.log_nonneg hD₂_ge1
    positivity
  let B_sum : ℝ := ∑' j : ℕ, (b j)⁻¹
  have hB_nn : 0 ≤ B_sum := tsum_nonneg fun j ↦ inv_nonneg.mpr (hp.b_pos j).le
  let p_exp : ℝ := c⁻¹ * Real.log 3 + B_sum
  have hp_exp_nn : 0 ≤ p_exp := by
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    positivity
  let C_exp : ℝ := Real.exp (J_const * Real.log 3) * (max 1 (C_R / a 0)) ^ B_sum
  have hC_exp_pos : 0 < C_exp := by positivity
  refine ⟨C_exp, p_exp, hC_exp_pos, hp_exp_nn, fun d ε hd hε hε1 ↦ ?_⟩
  let L : ℝ := Real.log ε⁻¹ + 1
  have hL_ge1 : 1 ≤ L := by
    have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1.le
    linarith [Real.log_nonneg h1]
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  let J : ℕ := max j₁ (Nat.ceil (c⁻¹ * Real.log (A₁ * L)))
  have hJ_ge_j1 : j₁ ≤ J := le_max_left _ _
  have hJ_real_le : (J : ℝ) ≤ J_const + c⁻¹ * Real.log L := by
    have harg_ge1 : 1 ≤ A₁ * L := one_le_mul_of_one_le_of_one_le hA₁_ge1 hL_ge1
    have hceil_nn : 0 ≤ c⁻¹ * Real.log (A₁ * L) :=
      mul_nonneg (inv_nonneg.mpr hc_pos.le) (Real.log_nonneg harg_ge1)
    have hceil_lt : (Nat.ceil (c⁻¹ * Real.log (A₁ * L)) : ℝ) < c⁻¹ * Real.log (A₁ * L) + 1 :=
      Nat.ceil_lt_add_one hceil_nn
    have hlog_prod : Real.log (A₁ * L) = Real.log A₁ + Real.log L :=
      Real.log_mul (by linarith) hL_pos.ne'
    rcases max_choice j₁ (Nat.ceil (c⁻¹ * Real.log (A₁ * L))) with hJ1 | hJ2
    · dsimp [J]; rw [hJ1]
      have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
      have hlogA1 : 0 ≤ Real.log A₁ := Real.log_nonneg hA₁_ge1
      nlinarith [inv_nonneg.mpr hc_pos.le]
    · dsimp [J]; rw [hJ2]
      have hj1_nn : (0 : ℝ) ≤ (j₁ : ℝ) := Nat.cast_nonneg j₁
      calc (Nat.ceil (c⁻¹ * Real.log (A₁ * L)) : ℝ)
          ≤ c⁻¹ * (Real.log A₁ + Real.log L) + 1 := by
            rw [← hlog_prod]; exact hceil_lt.le
        _ = c⁻¹ * Real.log A₁ + 1 + c⁻¹ * Real.log L := by ring
        _ ≤ (j₁ : ℝ) + c⁻¹ * Real.log A₁ + 1 + c⁻¹ * Real.log L := by linarith
  have hJ_lin : (J : ℝ) ≤ C_J * L := by
    have hlogL_le : Real.log L ≤ L :=
      (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
    calc (J : ℝ)
        ≤ J_const + c⁻¹ * Real.log L := hJ_real_le
      _ ≤ J_const * L + c⁻¹ * L := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) hL_ge1
      _ = C_J * L := by dsimp [C_J]; ring
  let R₀ : ℝ := C_R * L
  have hR₀_pos : 0 < R₀ := mul_pos hC_R_pos hL_pos
  have htrace : ∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1)) ≤ M_Z := by
    refine (prod_univ_trace_le_exp_sum hp hb_star hbi d).trans (Real.exp_le_exp.mpr ?_)
    refine mul_le_mul_of_nonneg_left ?_
      (by linarith [tailGeomConst_nonneg hp.ω₀_pos (a 0) b_star])
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ω₀ ^ a j) d]
    exact ha_sum.sum_le_tsum (Finset.range d) fun j _ ↦ (Real.rpow_pos_of_pos hp.ω₀_pos _).le
  have hhead : M_Z * (2 * (1 + C') * (J : ℝ) * ω₀ ^ (R₀ / 2)) ≤ ε ^ 2 / 2 := by
    have hD2_le : 4 * (1 + C') * M_Z * (J : ℝ) ≤ D₂ * L := by
      calc 4 * (1 + C') * M_Z * (J : ℝ)
          ≤ 4 * (1 + C') * M_Z * (C_J * L) := by gcongr
        _ = (4 * (1 + C') * M_Z * C_J) * L := by ring
        _ ≤ D₂ * L := mul_le_mul_of_nonneg_right (le_max_right _ _) hL_pos.le
    have hlog_D2L : Real.log (D₂ * L) ≤ (Real.log D₂ + 1) * L := by
      rw [Real.log_mul (by linarith) hL_pos.ne']
      have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
      have hlogD2 : 0 ≤ Real.log D₂ := Real.log_nonneg hD₂_ge1
      nlinarith
    have hexp_ge : 2 * Real.log ε⁻¹ + Real.log (D₂ * L) ≤ (R₀ / 2) * Real.log ω₀⁻¹ := by
      have hR0_eq : (R₀ / 2) * Real.log ω₀⁻¹ = (2 + Real.log D₂ + 1) * L := by
        dsimp [R₀, C_R]
        calc (2 * (2 + Real.log D₂ + 1) / Real.log ω₀⁻¹ * L / 2) * Real.log ω₀⁻¹
            = ((2 + Real.log D₂ + 1) * L) * (Real.log ω₀⁻¹ / Real.log ω₀⁻¹) := by ring
          _ = (2 + Real.log D₂ + 1) * L := by rw [div_self hlogω.ne', mul_one]
      have hlogε_nn : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)
      nlinarith
    have hω_le : ω₀ ^ (R₀ / 2) ≤ ε ^ 2 / (D₂ * L) := by
      have h1 : ω₀ ^ (R₀ / 2) = Real.exp (-((R₀ / 2) * Real.log ω₀⁻¹)) := by
        rw [Real.rpow_def_of_pos hp.ω₀_pos, Real.log_inv]
        ring_nf
      have h2 : ε ^ 2 / (D₂ * L) = Real.exp (-(2 * Real.log ε⁻¹ + Real.log (D₂ * L))) := by
        have hε2 : ε ^ 2 = Real.exp (-(2 * Real.log ε⁻¹)) := by
          rw [Real.log_inv ε, mul_neg, neg_neg,
            show (2 : ℝ) * Real.log ε = ((2 : ℕ) : ℝ) * Real.log ε by norm_num,
            Real.exp_nat_mul, Real.exp_log hε]
        rw [hε2, div_eq_mul_inv, neg_add, Real.exp_add]
        congr 1
        rw [Real.exp_neg, Real.exp_log (mul_pos (by linarith) hL_pos)]
      rw [h1, h2]
      exact Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
    have hω_le2 : 4 * (1 + C') * M_Z * (J : ℝ) * ω₀ ^ (R₀ / 2) ≤ ε ^ 2 := by
      calc 4 * (1 + C') * M_Z * (J : ℝ) * ω₀ ^ (R₀ / 2)
          ≤ (D₂ * L) * (ε ^ 2 / (D₂ * L)) :=
            mul_le_mul hD2_le hω_le (Real.rpow_pos_of_pos hp.ω₀_pos _).le (by positivity)
        _ = ε ^ 2 := by field_simp [(by positivity : D₂ * L ≠ 0)]
    linarith
  have htail_J : M_Z * (2 * (1 + C') *
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2)) ≤ ε ^ 2 / 2 := by
    have hsum_tail_le :
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2) ≤
          ω₀ ^ (Real.exp (c * (J : ℝ)) / 2) * (1 - q₀)⁻¹ := by
      have hbij :
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2) ≤
            ∑ n ∈ Finset.range (d - J), ω₀ ^ (a (J + n) / 2) := by
        let s := (Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1)).image (fun j : Fin d ↦ j.1 - J)
        have hs_sub : s ⊆ Finset.range (d - J) := by
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
          exact Finset.mem_range.mpr (Nat.sub_lt_sub_right (Finset.mem_filter.mp hj).2 j.2)
        have h_eq2 : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2) =
            ∑ n ∈ s, ω₀ ^ (a (J + n) / 2) := by
          dsimp [s]
          rw [Finset.sum_image (f := fun n ↦ ω₀ ^ (a (J + n) / 2))]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjJ := (Finset.mem_filter.mp hj).2
            rw [Nat.add_sub_of_le hjJ]
          · intro x hx y hy hxy
            have hxJ : J ≤ x.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
            have hyJ : J ≤ y.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
            exact Fin.ext (by dsimp only at hxy; omega)
        rw [h_eq2]
        exact Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun n _ _ ↦
          (Real.rpow_pos_of_pos hp.ω₀_pos _).le
      have hterm_le : ∀ n : ℕ, ω₀ ^ (a (J + n) / 2) ≤
          ω₀ ^ (Real.exp (c * (J : ℝ)) / 2) * q₀ ^ n := fun n ↦ by
        have ha_ge : Real.exp (c * (J : ℝ)) + c * (n : ℝ) ≤ a (J + n) := by
          have hexp1 : Real.exp (c * ((J + n : ℕ) : ℝ)) ≤ a (J + n) :=
            hj₁_exp (J + n) (le_trans hJ_ge_j1 (Nat.le_add_right J n))
          have hadd : Real.exp (c * ((J + n : ℕ) : ℝ)) =
              Real.exp (c * (J : ℝ)) * Real.exp (c * (n : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring
          have h1 : 1 + c * (n : ℝ) ≤ Real.exp (c * (n : ℝ)) := by
            linarith [Real.add_one_le_exp (c * (n : ℝ))]
          have hJ_exp1 : 1 ≤ Real.exp (c * (J : ℝ)) :=
            Real.one_le_exp (mul_nonneg hc_pos.le (Nat.cast_nonneg J))
          have h2 : Real.exp (c * (J : ℝ)) * (1 + c * (n : ℝ)) ≥
              Real.exp (c * (J : ℝ)) + c * (n : ℝ) := by
            nlinarith [mul_nonneg hc_pos.le (Nat.cast_nonneg (α := ℝ) n)]
          have h3 : Real.exp (c * (J : ℝ)) * (1 + c * (n : ℝ)) ≤
              Real.exp (c * (J : ℝ)) * Real.exp (c * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          linarith
        have hdiv : Real.exp (c * (J : ℝ)) / 2 + (c / 2) * (n : ℝ) ≤ a (J + n) / 2 := by linarith
        calc ω₀ ^ (a (J + n) / 2)
            ≤ ω₀ ^ (Real.exp (c * (J : ℝ)) / 2 + (c / 2) * (n : ℝ)) :=
              rpow_le_rpow_of_le_one_of_le hp.ω₀_pos hp.ω₀_lt_one.le hdiv
          _ = ω₀ ^ (Real.exp (c * (J : ℝ)) / 2) * ω₀ ^ ((c / 2) * (n : ℝ)) :=
              Real.rpow_add hp.ω₀_pos _ _
          _ = ω₀ ^ (Real.exp (c * (J : ℝ)) / 2) * q₀ ^ n := by
              congr 1
              dsimp [q₀]
              rw [← Real.rpow_natCast (ω₀ ^ (c / 2)), ← Real.rpow_mul hp.ω₀_pos.le]
      have hgeom_sum : ∑ n ∈ Finset.range (d - J), q₀ ^ n ≤ (1 - q₀)⁻¹ := by
        have hs := summable_geometric_of_lt_one hq₀_pos.le hq₀_lt1
        calc ∑ n ∈ Finset.range (d - J), q₀ ^ n
            ≤ ∑' n : ℕ, q₀ ^ n := hs.sum_le_tsum _ fun n _ ↦ pow_nonneg hq₀_pos.le n
          _ = (1 - q₀)⁻¹ := tsum_geometric_of_lt_one hq₀_pos.le hq₀_lt1
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2)
          ≤ ∑ n ∈ Finset.range (d - J), ω₀ ^ (a (J + n) / 2) := hbij
        _ ≤ ∑ n ∈ Finset.range (d - J), ω₀ ^ (Real.exp (c * (J : ℝ)) / 2) * q₀ ^ n :=
            Finset.sum_le_sum fun n _ ↦ hterm_le n
        _ = ω₀ ^ (Real.exp (c * (J : ℝ)) / 2) * ∑ n ∈ Finset.range (d - J), q₀ ^ n := by
            rw [← Finset.mul_sum]
        _ ≤ ω₀ ^ (Real.exp (c * (J : ℝ)) / 2) * (1 - q₀)⁻¹ :=
            mul_le_mul_of_nonneg_left hgeom_sum (Real.rpow_pos_of_pos hp.ω₀_pos _).le
    have hexp_J_ge : A₁ * L ≤ Real.exp (c * (J : ℝ)) := by
      have hJ_ge_ceil : c⁻¹ * Real.log (A₁ * L) ≤ (J : ℝ) := by
        have h1 : c⁻¹ * Real.log (A₁ * L) ≤ (Nat.ceil (c⁻¹ * Real.log (A₁ * L)) : ℝ) :=
          Nat.le_ceil _
        have h2 : (Nat.ceil (c⁻¹ * Real.log (A₁ * L)) : ℝ) ≤ (J : ℝ) := by
          exact_mod_cast le_max_right j₁ _
        exact h1.trans h2
      have hcJ : Real.log (A₁ * L) ≤ c * (J : ℝ) := by
        calc Real.log (A₁ * L)
            = c * (c⁻¹ * Real.log (A₁ * L)) := by field_simp [hc_pos.ne']
          _ ≤ c * (J : ℝ) := mul_le_mul_of_nonneg_left hJ_ge_ceil hc_pos.le
      calc A₁ * L
          = Real.exp (Real.log (A₁ * L)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (c * (J : ℝ)) := Real.exp_le_exp.mpr hcJ
    have hlog_ge : 2 * Real.log ε⁻¹ + Real.log D₁ ≤
        (Real.exp (c * (J : ℝ)) / 2) * Real.log ω₀⁻¹ := by
      have h1 : 2 * Real.log ε⁻¹ + Real.log D₁ ≤ (2 + Real.log D₁) * L := by
        have hlogε_nn : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)
        have hlogD1 : 0 ≤ Real.log D₁ := Real.log_nonneg hD₁_ge1
        nlinarith
      have h2 : 2 + Real.log D₁ ≤ (A₁ / 2) * Real.log ω₀⁻¹ := by
        have hA1 : 2 * (2 + Real.log D₁) / Real.log ω₀⁻¹ ≤ A₁ := le_max_right _ _
        calc 2 + Real.log D₁
            = (2 + Real.log D₁) * (Real.log ω₀⁻¹ / Real.log ω₀⁻¹) := by
              rw [div_self hlogω.ne', mul_one]
          _ = ((2 * (2 + Real.log D₁) / Real.log ω₀⁻¹) / 2) * Real.log ω₀⁻¹ := by ring
          _ ≤ (A₁ / 2) * Real.log ω₀⁻¹ :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA1 zero_le_two) hlogω.le
      calc 2 * Real.log ε⁻¹ + Real.log D₁
          ≤ (2 + Real.log D₁) * L := h1
        _ ≤ ((A₁ / 2) * Real.log ω₀⁻¹) * L := mul_le_mul_of_nonneg_right h2 hL_pos.le
        _ = ((A₁ * L) / 2) * Real.log ω₀⁻¹ := by ring
        _ ≤ (Real.exp (c * (J : ℝ)) / 2) * Real.log ω₀⁻¹ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hexp_J_ge zero_le_two) hlogω.le
    have hω_J_le : ω₀ ^ (Real.exp (c * (J : ℝ)) / 2) ≤ ε ^ 2 / D₁ := by
      have h1 : ω₀ ^ (Real.exp (c * (J : ℝ)) / 2) =
          Real.exp (-((Real.exp (c * (J : ℝ)) / 2) * Real.log ω₀⁻¹)) := by
        rw [Real.rpow_def_of_pos hp.ω₀_pos, Real.log_inv]
        ring_nf
      have h2 : ε ^ 2 / D₁ = Real.exp (-(2 * Real.log ε⁻¹ + Real.log D₁)) := by
        have hε2 : ε ^ 2 = Real.exp (-(2 * Real.log ε⁻¹)) := by
          rw [Real.log_inv ε, mul_neg, neg_neg,
            show (2 : ℝ) * Real.log ε = ((2 : ℕ) : ℝ) * Real.log ε by norm_num,
            Real.exp_nat_mul, Real.exp_log hε]
        rw [hε2, div_eq_mul_inv, neg_add, Real.exp_add]
        congr 1
        rw [Real.exp_neg, Real.exp_log (lt_of_lt_of_le zero_lt_one hD₁_ge1)]
      rw [h1, h2]
      exact Real.exp_le_exp.mpr (neg_le_neg hlog_ge)
    have hD1_bound : 4 * (1 + C') * M_Z * (1 - q₀)⁻¹ ≤ D₁ := le_max_right _ _
    have hfinal : 4 * (1 + C') * M_Z *
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2) ≤ ε ^ 2 := by
      calc 4 * (1 + C') * M_Z *
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), ω₀ ^ (a j.1 / 2)
          ≤ 4 * (1 + C') * M_Z * (ω₀ ^ (Real.exp (c * (J : ℝ)) / 2) * (1 - q₀)⁻¹) :=
            mul_le_mul_of_nonneg_left hsum_tail_le (by positivity)
        _ = (4 * (1 + C') * M_Z * (1 - q₀)⁻¹) * ω₀ ^ (Real.exp (c * (J : ℝ)) / 2) := by ring
        _ ≤ D₁ * (ε ^ 2 / D₁) :=
            mul_le_mul hD1_bound hω_J_le (Real.rpow_pos_of_pos hp.ω₀_pos _).le (by linarith)
        _ = ε ^ 2 := by field_simp [(by linarith : D₁ ≠ 0)]
    linarith
  have hcut := expKorobov_cutoff_box_le hp hb_star hbi d hd hε hMZ_pos.le
    hR₀_pos J htrace hhead htail_J
  have hU1 : 1 ≤ max 1 (R₀ / a 0) := le_max_left _ _
  have hU_le : max 1 (R₀ / a 0) ≤ max 1 (C_R / a 0) * L := by
    refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hL_ge1) ?_
    calc R₀ / a 0
        = (C_R / a 0) * L := by dsimp [R₀]; ring
      _ ≤ max 1 (C_R / a 0) * L := mul_le_mul_of_nonneg_right (le_max_right _ _) hL_pos.le
  have hprod_U : (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J),
      (max 1 (R₀ / a 0)) ^ (b k.1)⁻¹) ≤ (max 1 (C_R / a 0)) ^ B_sum * L ^ B_sum := by
    have h1 : (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J),
        (max 1 (R₀ / a 0)) ^ (b k.1)⁻¹) =
        (max 1 (R₀ / a 0)) ^ (∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J), (b k.1)⁻¹) := by
      rw [Real.rpow_sum_of_pos (lt_of_lt_of_le zero_lt_one hU1)]
    have hsum_le_B : ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J), (b k.1)⁻¹ ≤ B_sum := by
      calc ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J), (b k.1)⁻¹
          ≤ ∑ k : Fin d, (b k.1)⁻¹ :=
            Finset.sum_le_univ_sum_of_nonneg fun k ↦ inv_nonneg.mpr (hp.b_pos k.1).le
        _ = ∑ j ∈ Finset.range d, (b j)⁻¹ := Fin.sum_univ_eq_sum_range (fun j ↦ (b j)⁻¹) d
        _ ≤ B_sum := hb_sum.sum_le_tsum (Finset.range d) fun j _ ↦ inv_nonneg.mpr (hp.b_pos j).le
    calc (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J), (max 1 (R₀ / a 0)) ^ (b k.1)⁻¹)
        = (max 1 (R₀ / a 0)) ^
            (∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J), (b k.1)⁻¹) := h1
      _ ≤ (max 1 (R₀ / a 0)) ^ B_sum :=
          Real.rpow_le_rpow_of_exponent_le hU1 hsum_le_B
      _ ≤ (max 1 (C_R / a 0) * L) ^ B_sum :=
          Real.rpow_le_rpow (by linarith) hU_le hB_nn
      _ = (max 1 (C_R / a 0)) ^ B_sum * L ^ B_sum :=
          Real.mul_rpow (by linarith [le_max_left 1 (C_R / a 0)]) hL_pos.le
  have h3J_le : (3 : ℝ) ^ J ≤ Real.exp (J_const * Real.log 3) * L ^ (c⁻¹ * Real.log 3) := by
    have h3_eq : (3 : ℝ) ^ J = Real.exp ((J : ℝ) * Real.log 3) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
    have h_exp_le : (J : ℝ) * Real.log 3 ≤
        J_const * Real.log 3 + (c⁻¹ * Real.log 3) * Real.log L := by
      have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      calc (J : ℝ) * Real.log 3
          ≤ (J_const + c⁻¹ * Real.log L) * Real.log 3 := mul_le_mul_of_nonneg_right hJ_real_le hlog3
        _ = J_const * Real.log 3 + (c⁻¹ * Real.log 3) * Real.log L := by ring
    calc (3 : ℝ) ^ J
        = Real.exp ((J : ℝ) * Real.log 3) := h3_eq
      _ ≤ Real.exp (J_const * Real.log 3 + (c⁻¹ * Real.log 3) * Real.log L) :=
          Real.exp_le_exp.mpr h_exp_le
      _ = Real.exp (J_const * Real.log 3) * Real.exp ((c⁻¹ * Real.log 3) * Real.log L) :=
          Real.exp_add _ _
      _ = Real.exp (J_const * Real.log 3) * L ^ (c⁻¹ * Real.log 3) := by
          rw [Real.rpow_def_of_pos hL_pos, mul_comm (Real.log L) (c⁻¹ * Real.log 3)]
  calc (nAbs d ε : ℝ)
      ≤ (3 : ℝ) ^ J *
          ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < J), (max 1 (R₀ / a 0)) ^ (b k.1)⁻¹ :=
        hcut
    _ ≤ (Real.exp (J_const * Real.log 3) * L ^ (c⁻¹ * Real.log 3)) *
          ((max 1 (C_R / a 0)) ^ B_sum * L ^ B_sum) :=
        mul_le_mul h3J_le hprod_U (Finset.prod_nonneg fun k _ ↦ by positivity) (by positivity)
    _ = C_exp * (L ^ (c⁻¹ * Real.log 3) * L ^ B_sum) := by dsimp [C_exp]; ring
    _ = C_exp * L ^ p_exp := by rw [← Real.rpow_add hL_pos]

/-- **Theorem 5.4 (Part 1) / Theorem 5.6 (Part 1)**: for `ExpKorobovSpace d ω₀ a b` under either
`ABS` or `NOR`, `EXP-SPT` and `EXP-PT` are all equivalent to
`Summable (fun j ↦ (b j)⁻¹)` together with `0 < liminf_{j → ∞} (ln a_j) / j` (equivalently
`∃ c > 0, ∀ᶠ j, c * j ≤ ln a_j`). -/
theorem expKorobov_expSPT_pt_iff {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) :
    let nAbs : ℕ → ℝ → ℕ := fun d ε ↦
      let _ := factExpKorobovPos hp d
      let _ := factExpKorobovSum hp d
      expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε
    let nNor : ℕ → ℝ → ℕ := fun d ε ↦
      let _ := factExpKorobovPos hp d
      let _ := factExpKorobovSum hp d
      expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε
    let P_c : Prop :=
      Summable (fun j : ℕ ↦ (b j)⁻¹) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop, c * (j : ℝ) ≤ Real.log (a j)
    let P_lim : Prop :=
      Summable (fun j : ℕ ↦ (b j)⁻¹) ∧
        (0 : EReal) <
          Filter.liminf (fun j : ℕ ↦ ((Real.log (a j) / (j : ℝ) : ℝ) : EReal)) atTop
    (IsExpSPT nAbs ↔ P_lim) ∧
    (IsExpSPT nNor ↔ P_lim) ∧
    (IsExpPT nAbs ↔ P_lim) ∧
    (IsExpPT nNor ↔ P_lim) ∧
    (P_lim ↔ P_c) := by
  intro nAbs nNor P_c P_lim
  have hlim_iff : P_lim ↔ P_c :=
    and_congr_right fun _ ↦ expKorobov_liminf_log_div_pos_iff a
  have hPc_to_SPTabs : P_c → IsExpSPT nAbs := fun ⟨hb_sum, c, hc_pos, hce⟩ ↦
    expSPT_abs_of_params hp hb_sum hc_pos hce
  have hSPTabs_to_SPTnor : IsExpSPT nAbs → IsExpSPT nNor := by
    rintro ⟨C, p, hC, hp_nn, hbound⟩
    refine ⟨C, p, hC, hp_nn, fun d ε hd hε hε1 ↦ ?_⟩
    let _ := factExpKorobovPos hp d
    let _ := factExpKorobovSum hp d
    exact (Nat.cast_le.mpr (expKorobovWorstAll_nor_le_abs hp d hd hε)).trans (hbound d ε hd hε hε1)
  have hSPTabs_to_PTabs : IsExpSPT nAbs → IsExpPT nAbs := by
    rintro ⟨C, p, hC, hp_nn, hbound⟩
    refine ⟨C, p, 0, hC, hp_nn, le_rfl, fun d ε hd hε hε1 ↦ ?_⟩
    simpa using hbound d ε hd hε hε1
  have hSPTnor_to_PTnor : IsExpSPT nNor → IsExpPT nNor := by
    rintro ⟨C, p, hC, hp_nn, hbound⟩
    refine ⟨C, p, 0, hC, hp_nn, le_rfl, fun d ε hd hε hε1 ↦ ?_⟩
    simpa using hbound d ε hd hε hε1
  have hPTabs_to_PTnor : IsExpPT nAbs → IsExpPT nNor := by
    rintro ⟨C, p, q, hC, hp_nn, hq_nn, hbound⟩
    refine ⟨C, p, q, hC, hp_nn, hq_nn, fun d ε hd hε hε1 ↦ ?_⟩
    let _ := factExpKorobovPos hp d
    let _ := factExpKorobovSum hp d
    exact (Nat.cast_le.mpr (expKorobovWorstAll_nor_le_abs hp d hd hε)).trans (hbound d ε hd hε hε1)
  have hPTnor_to_Pc : IsExpPT nNor → P_c := fun hpt ↦
    ⟨expPT_nor_implies_summable_b_inv hp hpt, expPT_nor_implies_linear_log hp hpt⟩
  refine ⟨?_, ?_, ?_, ?_, hlim_iff⟩
  · exact ⟨fun h ↦ hlim_iff.mpr (hPTnor_to_Pc (hPTabs_to_PTnor (hSPTabs_to_PTabs h))),
      fun h ↦ hPc_to_SPTabs (hlim_iff.mp h)⟩
  · exact ⟨fun h ↦ hlim_iff.mpr (hPTnor_to_Pc (hSPTnor_to_PTnor h)),
      fun h ↦ hSPTabs_to_SPTnor (hPc_to_SPTabs (hlim_iff.mp h))⟩
  · exact ⟨fun h ↦ hlim_iff.mpr (hPTnor_to_Pc (hPTabs_to_PTnor h)),
      fun h ↦ hSPTabs_to_PTabs (hPc_to_SPTabs (hlim_iff.mp h))⟩
  · exact ⟨fun h ↦ hlim_iff.mpr (hPTnor_to_Pc h),
      fun h ↦ hPTabs_to_PTnor (hSPTabs_to_PTabs (hPc_to_SPTabs (hlim_iff.mp h)))⟩

end ExpSPTAndPT


end Papers.arxiv_2304_14748
