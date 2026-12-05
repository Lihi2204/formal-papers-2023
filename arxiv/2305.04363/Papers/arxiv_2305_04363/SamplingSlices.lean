module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Itai Leigh, Artur Riazanov,
   Dmitry Sokolov, "Sampling and Certifying Symmetric Functions", arXiv:2305.04363,
   https://arxiv.org/abs/2305.04363. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_04363.Defs
import CslibFrontier.Foundations.Combinatorics.Hypergeometric.Miss
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_04363.RobustSunflower
import Papers.arxiv_2305_04363.SamplingGeneral
import Papers.arxiv_2305_04363.SamplingReduction
import Papers.arxiv_2305_04363.SamplingU1

/-!
# Sublinear-Weight Slice Sampling, Unions of Slices, and Theorem 1.2

Formalizes Sections 3.4, 3.5, and Theorem 1.2 of *"Sampling and Certifying Symmetric Functions"*
(`arXiv:2305.04363`) under standard Lean axioms.

## Main results

* `Papers.arxiv_2305_04363.sublinear_sampling_Uk_lower_bound`: Lemma 3.5
  (`sec:sublinear`, `random.tex:863`).
* `Papers.arxiv_2305_04363.dist_uniformSlice_weightUnion_le`: Proposition 3.6
  (`sec:moreover-of-thm-main`, `random.tex:903`).
* `Papers.arxiv_2305_04363.sampling_slices_main_sublinear`,
  `Papers.arxiv_2305_04363.sampling_slices_main_subpoly`,
  `Papers.arxiv_2305_04363.sampling_slices_main_union_max`,
  `Papers.arxiv_2305_04363.sampling_slices_main_union_min`: Theorem 1.2 (`thm:main`,
  `random.tex:250`).
-/

public section

namespace Papers.arxiv_2305_04363

open Cslib Cslib.BitString Cslib.Probability.PMF Finset
open scoped ENNReal Cslib.Probability.PMF

/-! ### Section 3.4: Sublinear Weights (Lemma 3.5) -/

/-- Each coordinate of `U_k^n` is `true` with probability `k / n`. -/
private theorem uniformSlice_coord_true_toReal {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (j : Fin n) :
    ((uniformSlice n k hkn).toOuterMeasure {y | y j = true}).toReal = (k : ℝ) / (n : ℝ) := by
  classical
  rw [uniformSlice_eq_uniformOfFinset, toOuterMeasure_uniformOfFinset_toReal, card_weightLayer]
  have hsame : ∀ j₁ j₂ : Fin n,
      ((weightLayer n k).filter fun y : BitString n => y j₁ = true).card =
      ((weightLayer n k).filter fun y : BitString n => y j₂ = true).card := by
    intro j₁ j₂
    let σ := Equiv.swap j₁ j₂
    refine Finset.card_bij (fun y _ => y ∘ σ) ?_ ?_ ?_
    · intro y hy
      have hy' := Finset.mem_filter.1 hy
      refine Finset.mem_filter.2 ⟨mem_weightLayer.2 ?_, ?_⟩
      · rw [weight_comp_equiv]; exact mem_weightLayer.1 hy'.1
      · simpa [σ] using hy'.2
    · intro y₁ _ y₂ _ heq
      funext i
      have := congrFun heq (σ.symm i)
      simpa using this
    · intro y hy
      have hy' := Finset.mem_filter.1 hy
      refine ⟨y ∘ σ, Finset.mem_filter.2 ⟨mem_weightLayer.2 ?_, ?_⟩, ?_⟩
      · rw [weight_comp_equiv]; exact mem_weightLayer.1 hy'.1
      · simpa [σ] using hy'.2
      · funext i; simp [σ]
  have hdouble :
      n * ((weightLayer n k).filter fun y : BitString n => y j = true).card = k * n.choose k := by
    calc n * ((weightLayer n k).filter fun y : BitString n => y j = true).card
        = ∑ j' : Fin n, ((weightLayer n k).filter fun y : BitString n => y j' = true).card := by
          rw [Finset.sum_congr rfl fun j' _ => hsame j' j, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
      _ = ∑ y ∈ weightLayer n k, weight y := by
          simp only [weight, Finset.card_filter]
          exact Finset.sum_comm
      _ = ∑ _y ∈ weightLayer n k, k :=
          Finset.sum_congr rfl fun y hy => mem_weightLayer.1 hy
      _ = k * n.choose k := by rw [Finset.sum_const, card_weightLayer, smul_eq_mul, mul_comm]
  have hdoubleR :
      (n : ℝ) * (((weightLayer n k).filter fun y : BitString n => y j = true).card : ℝ) =
      (k : ℝ) * (n.choose k : ℝ) := by exact_mod_cast hdouble
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hc_pos : (0 : ℝ) < n.choose k := Nat.cast_pos.2 (Nat.choose_pos hkn)
  have hfilt : (weightLayer n k).filter (fun y => y ∈ ({y : BitString n | y j = true} : Set _)) =
      (weightLayer n k).filter fun y : BitString n => y j = true := by ext y; simp
  rw [hfilt, div_eq_div_iff hc_pos.ne' hn_pos.ne']
  linarith

/-- Hypergeometric zero-tail for `U_k^n`: for any `T ⊆ Fin n`,
`Pr_{y ~ U_k^n}[∀ i ∈ T, y i = false] ≤ exp(-|T| * k / n)`. -/
private theorem uniformSlice_all_false_le_exp {n k : ℕ} (hkn : k ≤ n) (T : Finset (Fin n)) :
    ((uniformSlice n k hkn).toOuterMeasure {y | ∀ i ∈ T, y i = false}).toReal ≤
      Real.exp (-((T.card : ℝ) * (k : ℝ) / (n : ℝ))) := by
  classical
  rw [uniformSlice_eq_uniformOfFinset, toOuterMeasure_uniformOfFinset_toReal, card_weightLayer]
  have hcard_eq :
      ((weightLayer n k).filter
        (fun y => y ∈ ({y : BitString n | ∀ i ∈ T, y i = false} : Set _))).card =
      (n - T.card).choose k := by
    have hbij :
        ((weightLayer n k).filter
          (fun y => y ∈ ({y : BitString n | ∀ i ∈ T, y i = false} : Set _))).card =
        ((Finset.univ \ T).powersetCard k).card := by
      refine Finset.card_bij (fun y _ => Finset.univ.filter fun i => y i = true) ?_ ?_ ?_
      · intro y hy
        have hy' := Finset.mem_filter.1 hy
        refine Finset.mem_powersetCard.2 ⟨fun i hi => ?_, mem_weightLayer.1 hy'.1⟩
        refine Finset.mem_sdiff.2 ⟨Finset.mem_univ i, fun hiT => ?_⟩
        exact Bool.false_ne_true.symm ((Finset.mem_filter.1 hi).2.symm.trans (hy'.2 i hiT))
      · intro y₁ _ y₂ _ heq
        funext i
        have hiff : y₁ i = true ↔ y₂ i = true := by
          have := Finset.ext_iff.1 heq i
          simpa using this
        cases h1 : y₁ i <;> cases h2 : y₂ i <;> simp_all
      · intro A hA
        obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.1 hA
        let y : BitString n := fun i => decide (i ∈ A)
        have hsup : Finset.univ.filter (fun i : Fin n => y i = true) = A := by
          ext i; simp [y]
        refine ⟨y, Finset.mem_filter.2 ⟨mem_weightLayer.2 (by rwa [weight, hsup]), fun i hiT => ?_⟩,
          hsup⟩
        have hnotA : i ∉ A := fun hiA => (Finset.mem_sdiff.1 (hAsub hiA)).2 hiT
        simp [y, hnotA]
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T),
      Finset.card_univ, Fintype.card_fin]
  rw [hcard_eq]
  have hTle : T.card ≤ n := (Finset.card_le_univ T).trans_eq (Fintype.card_fin n)
  have hexp := choose_sub_le_choose_mul_exp hTle k
  have hc_pos : (0 : ℝ) < n.choose k := Nat.cast_pos.2 (Nat.choose_pos hkn)
  rw [div_le_iff₀ hc_pos]
  linarith

/-- **Lemma 3.5 (`sec:sublinear`, `random.tex:863`)**: For every `ε ∈ (0, 1)`, there exist
constants `τ > 0` and `C₀ > 0` such that whenever `1 ≤ k ≤ n` satisfies `C₀ * k ≤ n`, every
decision depth-`d` sampler `f` with `d ≤ τ * log(n / k) / log log(n / k)` produces a distribution
at statistical distance at least `1 - 2 * ε - 1 / (2 * n)` from `U_k^n`. -/
theorem sublinear_sampling_Uk_lower_bound (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (τ C₀ : ℝ), 0 < τ ∧ 0 < C₀ ∧
      ∀ (n k : ℕ), 1 ≤ k → ∀ (hkn : k ≤ n),
        C₀ * (k : ℝ) ≤ (n : ℝ) →
        ∀ (m d : ℕ) (f : BitString m → BitString n),
          HasDecisionDepth d f →
          (d : ℝ) ≤ τ * Real.log ((n : ℝ) / (k : ℝ)) /
            Real.log (Real.log ((n : ℝ) / (k : ℝ))) →
          1 - 2 * ε - 1 / (2 * (n : ℝ)) ≤ dist (sampledDist f) (uniformSlice n k hkn) := by
  classical
  let ε' : ℝ := ε / 2
  have hε'0 : 0 < ε' := by positivity
  have hε'half : ε' < 1 / 2 := by dsimp [ε']; linarith
  let K₀ : ℕ := Nat.ceil (8 / ε') + 1
  have hK₀_ge : 8 / ε' < (K₀ : ℝ) := by
    have : (Nat.ceil (8 / ε') : ℝ) < (K₀ : ℝ) := by dsimp [K₀]; push_cast; linarith
    linarith [Nat.le_ceil (8 / ε')]
  let t : ℕ := Nat.ceil (4 / (ε' ^ 2)) + 1
  have ht1 : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have ht_ge : 4 / (ε' ^ 2) < (t : ℝ) := by
    have : (Nat.ceil (4 / (ε' ^ 2)) : ℝ) < (t : ℝ) := by dsimp [t]; push_cast; linarith
    linarith [Nat.le_ceil (4 / (ε' ^ 2))]
  obtain ⟨τ₁, c₁, N₁, hτ₁, hc₁, hU1⟩ := decisionDepth_sampling_U1_lower_bound
  let Aconst : ℝ := 80 * sunflowerConst * (t : ℝ)
  have hA_pos : 0 < Aconst := by have := sunflowerConst_pos; positivity
  -- Choose `C₀` large enough for both small `k ≤ K₀` and large `k > K₀`.
  let R₁ : ℝ := Real.exp (Real.exp (max 4 (Real.log Aconst * 4)))
  let R₂ : ℝ := max (max (N₁ : ℝ) (K₀ : ℝ)) (max (4 / ε' + 1) ((1 / ε') ^ (1 / c₁) + 1))
  let R₃ : ℝ := max (4 * (t : ℝ) + 16) (Real.exp (Real.log (4 / ε') + 4))
  let C₀ : ℝ := max (max R₁ R₂) R₃
  have hC₀_pos : 0 < C₀ := by
    have : 0 < R₁ := Real.exp_pos _
    exact lt_of_lt_of_le this (le_trans (le_max_left _ _) (le_max_left _ _))
  let τ : ℝ := min (τ₁ / 6) (1 / 4)
  refine ⟨τ, C₀, lt_min (by positivity) (by norm_num), hC₀_pos,
    fun n k hk1 hkn hnk m d f hf hd => ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (lt_of_lt_of_le hk1 hkn)
  let r : ℝ := (n : ℝ) / (k : ℝ)
  have hr_ge_C₀ : C₀ ≤ r := (le_div_iff₀ hk_pos).2 hnk
  have hr_ge_R₁ : R₁ ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hr_ge_C₀)
  have hr_ge_R₂ : R₂ ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hr_ge_C₀)
  have hr_ge_R₃ : R₃ ≤ r := le_trans (le_max_right _ _) hr_ge_C₀
  have hlogr_ge_exp : Real.exp (max 4 (Real.log Aconst * 4)) ≤ Real.log r := by
    have h := Real.log_le_log (Real.exp_pos _) hr_ge_R₁
    rwa [Real.log_exp] at h
  have hloglogr_ge : max 4 (Real.log Aconst * 4) ≤ Real.log (Real.log r) := by
    have h := Real.log_le_log (Real.exp_pos _) hlogr_ge_exp
    rwa [Real.log_exp] at h
  have hloglogr_ge4 : (4 : ℝ) ≤ Real.log (Real.log r) := le_trans (le_max_left _ _) hloglogr_ge
  have hlogr_ge50 : (50 : ℝ) < Real.log r := by
    have he4 : (50 : ℝ) < Real.exp 4 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := by
        have hb := Real.exp_bound (x := 1) (n := 6) (by norm_num) (by norm_num)
        rw [abs_le] at hb
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
        norm_num at hb; linarith
      have h4 : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith
    have h4 : Real.exp 4 ≤ Real.exp (max 4 (Real.log Aconst * 4)) :=
      Real.exp_le_exp.2 (le_max_left _ _)
    linarith
  have hlogr_pos : 0 < Real.log r := by linarith
  have hloglogr_pos : 0 < Real.log (Real.log r) := by linarith
  -- Case split on `k ≤ K₀` vs `K₀ < k`.
  by_cases hksmall : k ≤ K₀
  · -- Small constant `k ≤ K₀`: use `sampling_Uk_via_U1_reduction` +
    -- `decisionDepth_sampling_U1_lower_bound`.
    obtain ⟨g, hg_dd, hg_dist⟩ := sampling_Uk_via_U1_reduction hk1 hkn hf
    let N : ℕ := n.choose k
    have hchoose := div_pow_le_choose_and_le_pow hk1 hkn
    have hN_ge_r : r ^ k ≤ (N : ℝ) := hchoose.1
    have hN_ge_r1 : r ≤ (N : ℝ) := by
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ k := pow_le_pow_right₀ (by
            have hR1 : (1 : ℝ) ≤ R₁ := Real.one_le_exp (by positivity)
            linarith only [hR1, hr_ge_R₁]) hk1
        _ ≤ (N : ℝ) := hN_ge_r
    have hN_ge_N₁ : N₁ ≤ N := by
      have h1 : (N₁ : ℝ) ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hr_ge_R₂)
      exact_mod_cast h1.trans hN_ge_r1
    have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN_ge_r1
    have hlogN_ge : (k : ℝ) * Real.log r ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (by positivity) hN_ge_r
      rwa [Real.log_pow] at h
    have hlogN_le : Real.log (N : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) := by
      have h := Real.log_le_log hN_pos hchoose.2
      rwa [Real.log_pow] at h
    have hk_le_r : (k : ℝ) ≤ r := by
      have h1 : (K₀ : ℝ) ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hr_ge_R₂)
      have h2 : (k : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hksmall
      linarith only [h1, h2]
    have hlogn_le_2logr : Real.log (n : ℝ) ≤ 2 * Real.log r := by
      have hn_eq : (n : ℝ) = r * (k : ℝ) := by dsimp [r]; field_simp [hk_pos.ne']
      rw [hn_eq, Real.log_mul (by positivity) hk_pos.ne']
      have := Real.log_le_log hk_pos hk_le_r
      linarith only [this]
    have hlogN_pos : 0 < Real.log (N : ℝ) := by
      have : 0 < (k : ℝ) * Real.log r := by positivity
      linarith only [this, hlogN_ge]
    have hloglogN_pos : 0 < Real.log (Real.log (N : ℝ)) := by
      have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hmul : (50 : ℝ) ≤ (k : ℝ) * Real.log r := by
        calc (50 : ℝ) = 1 * 50 := by norm_num
          _ ≤ (k : ℝ) * Real.log r := mul_le_mul hk1R hlogr_ge50.le (by norm_num) hk_pos.le
      exact Real.log_pos (by linarith only [hmul, hlogN_ge])
    have hloglogN_le : Real.log (Real.log (N : ℝ)) ≤ 3 * Real.log (Real.log r) := by
      have hlogk : Real.log (k : ℝ) ≤ Real.log (Real.log r) := by
        have hkK : (k : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hksmall
        have hK_le : (K₀ : ℝ) ≤ Real.log r := by
          have h1 : 8 / ε' ≤ 4 / (ε' ^ 2) := by
            rw [div_le_div_iff₀ hε'0 (by positivity)]
            have hmul : 8 * ε' ^ 2 ≤ 4 * ε' := by
              have : 2 * ε' ≤ 1 := by linarith only [hε'half]
              calc 8 * ε' ^ 2 = (4 * ε') * (2 * ε') := by ring
                _ ≤ (4 * ε') * 1 := mul_le_mul_of_nonneg_left this (by positivity)
                _ = 4 * ε' := by ring
            linarith only [hmul]
          have hKt : K₀ ≤ t := by
            dsimp [K₀, t]
            exact Nat.succ_le_succ (Nat.ceil_mono h1)
          have hKA : (K₀ : ℝ) ≤ Aconst := by
            have hKtR : (K₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast hKt
            have hB : sunflowerConst = 200 := sunflowerConst_eq
            dsimp [Aconst]; rw [hB]; linarith only [hKtR, hk_pos]
          have hA_le_logr : Aconst ≤ Real.log r := by
            have h1 : Real.log Aconst ≤ Real.log Aconst * 4 := by
              have hA1 : (1 : ℝ) ≤ Aconst := by
                have ht1R : (1 : ℝ) ≤ t := by exact_mod_cast ht1
                dsimp [Aconst]; rw [sunflowerConst_eq]; linarith only [ht1R]
              have hln := Real.log_nonneg hA1
              linarith only [hln]
            have h2 : Aconst = Real.exp (Real.log Aconst) := (Real.exp_log hA_pos).symm
            rw [h2]
            exact (Real.exp_le_exp.2 (h1.trans (le_max_right _ _))).trans hlogr_ge_exp
          exact hKA.trans hA_le_logr
        exact Real.log_le_log hk_pos (hkK.trans hK_le)
      have h2 : Real.log (Real.log (N : ℝ)) ≤
          Real.log ((k : ℝ) * (2 * Real.log r)) :=
        Real.log_le_log hlogN_pos
          (hlogN_le.trans (mul_le_mul_of_nonneg_left hlogn_le_2logr hk_pos.le))
      rw [Real.log_mul hk_pos.ne' (by positivity),
        Real.log_mul (by norm_num) hlogr_pos.ne'] at h2
      have hlog2_le : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith only [this]
      linarith only [h2, hlogk, hlog2_le, hloglogr_ge4]
    have hkd_le : ((k * d : ℕ) : ℝ) ≤
        τ₁ * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
      rw [Nat.cast_mul]
      have hτ_le : τ ≤ τ₁ / 6 := min_le_left _ _
      have hd1 : (d : ℝ) ≤ (τ₁ / 6) * Real.log r / Real.log (Real.log r) :=
        hd.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hτ_le hlogr_pos.le) hloglogr_pos.le)
      have h1 : (k : ℝ) * (d : ℝ) ≤
          (τ₁ * ((k : ℝ) * Real.log r)) / (3 * Real.log (Real.log r)) := by
        have hhalf : (τ₁ / 6) * Real.log r / Real.log (Real.log r) ≤
            (τ₁ / 3) * Real.log r / Real.log (Real.log r) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [hτ₁]) hlogr_pos.le) hloglogr_pos.le
        calc (k : ℝ) * (d : ℝ)
            ≤ (k : ℝ) * ((τ₁ / 3) * Real.log r / Real.log (Real.log r)) :=
              mul_le_mul_of_nonneg_left (hd1.trans hhalf) hk_pos.le
          _ = (τ₁ * ((k : ℝ) * Real.log r)) / (3 * Real.log (Real.log r)) := by ring
      have h2 : (τ₁ * ((k : ℝ) * Real.log r)) / (3 * Real.log (Real.log r)) ≤
          τ₁ * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlogN_ge hτ₁.le)
          hloglogN_pos hloglogN_le
      linarith only [h1, h2]
    have hmain := hU1 N (Nat.choose_pos hkn) hN_ge_N₁ m (k * d) g hg_dd hkd_le
    have herr_le : (N : ℝ) ^ (-c₁) ≤ ε := by
      have hr_pow : (1 / ε') ^ (1 / c₁) ≤ r :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr_ge_R₂) |> fun h => by linarith
      have hrc : 1 / ε' ≤ r ^ c₁ := by
        have := Real.rpow_le_rpow (by positivity) hr_pow hc₁.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hc₁.ne', Real.rpow_one] at this
      have hN_c : 1 / ε' ≤ (N : ℝ) ^ c₁ :=
        hrc.trans (Real.rpow_le_rpow (by positivity) hN_ge_r1 hc₁.le)
      have hN_inv : (N : ℝ) ^ (-c₁) ≤ ε' := by
        rw [Real.rpow_neg hN_pos.le, inv_le_comm₀ (by positivity) hε'0]
        simpa [one_div] using hN_c
      dsimp [ε'] at hN_inv; linarith
    rw [← hg_dist]
    have h2n_pos : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
    linarith
  -- Large `k > K₀`: restrict to first `ℓ = ⌊4 * n / (ε' * k)⌋` bits and apply Theorem 3.2!
  push Not at hksmall
  let ℓ : ℕ := Nat.floor (4 * r / ε')
  have hr_4 : 4 / ε' ≤ r :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr_ge_R₂) |> fun h => by linarith
  have hℓ_le_n : ℓ ≤ n / 2 := by
    have hk_gt : 8 / ε' < (k : ℝ) := lt_of_lt_of_le hK₀_ge (by exact_mod_cast hksmall.le)
    have hlt : 4 * r / ε' ≤ (n : ℝ) / 2 := by
      dsimp [r]
      have heq : 4 * ((n : ℝ) / (k : ℝ)) / ε' = (n : ℝ) * (4 / (ε' * (k : ℝ))) := by ring
      rw [heq]
      have hfrac : 4 / (ε' * (k : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_lt_iff₀ hε'0).1 hk_gt
        linarith only [this]
      calc (n : ℝ) * (4 / (ε' * (k : ℝ))) ≤ (n : ℝ) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hfrac hn_pos.le
        _ = (n : ℝ) / 2 := by ring
    have hfl : (ℓ : ℝ) ≤ (n : ℝ) / 2 := (Nat.floor_le (by positivity)).trans hlt
    have h2 : 2 * (ℓ : ℝ) ≤ (n : ℝ) := by linarith
    have hnat : 2 * ℓ ≤ n := by exact_mod_cast h2
    omega
  have hℓ_ge : 3 * r / ε' ≤ (ℓ : ℝ) := by
    have hfl := Nat.lt_floor_add_one (4 * r / ε')
    have hr1 : 1 ≤ r / ε' := by
      have : (1 : ℝ) ≤ r := by
        have : (4 : ℝ) / ε' ≥ 8 := by rw [ge_iff_le, le_div_iff₀ hε'0]; linarith only [hε'half]
        linarith only [hr_4, this]
      exact (one_le_div hε'0).2 (by linarith only [this, hε'half])
    have h43 : 4 * r / ε' = 3 * r / ε' + r / ε' := by ring
    linarith only [hfl, hr1, h43]
  have hℓ_ge_r : r ≤ (ℓ : ℝ) := by
    have : 1 ≤ 3 / ε' := (one_le_div hε'0).2 (by linarith)
    have h1 : r * 1 ≤ r * (3 / ε') := mul_le_mul_of_nonneg_left this (by positivity)
    linarith [show 3 * r / ε' = r * (3 / ε') by ring]
  have hℓ_le_4 : (ℓ : ℝ) ≤ 4 * r / ε' := Nat.floor_le (by positivity)
  have hℓ2 : 2 ≤ ℓ := by
    have : (2 : ℝ) ≤ r := by
      have : (4 : ℝ) / ε' ≥ 8 := by rw [ge_iff_le, le_div_iff₀ hε'0]; linarith
      linarith
    have : (2 : ℝ) ≤ (ℓ : ℝ) := this.trans hℓ_ge_r
    exact_mod_cast this
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.2 (by omega)
  have hℓ_gt_t : 4 * (t : ℝ) ≤ (ℓ : ℝ) := by
    have h1 : 4 * (t : ℝ) + 16 ≤ r := le_trans (le_max_left _ _) hr_ge_R₃
    linarith
  have htl : t ≤ ℓ := by
    have : (t : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  let proj : BitString n → BitString ℓ := fun y j => y ⟨j.val, by omega⟩
  let f' : BitString m → BitString ℓ := fun x => proj (f x)
  let F : PMF (BitString ℓ) := (uniformSlice n k hkn).map proj
  have hf'_dd : HasDecisionDepth d f' := by
    rw [hasDecisionDepth_iff] at hf ⊢
    intro j
    exact hf ⟨j.val, by omega⟩
  have hdist_mono : dist (sampledDist f') F ≤ dist (sampledDist f) (uniformSlice n k hkn) := by
    have h1 : sampledDist f' = (sampledDist f).map proj := by
      rw [sampledDist_eq_map, sampledDist_eq_map, PMF.map_comp]; rfl
    rw [h1]
    exact dist_map_le (sampledDist f) (uniformSlice n k hkn) proj
  -- Verify Hypothesis 1 of Theorem 3.2: `∀ T ⊆ Fin ℓ, |T| ≥ ℓ / 2 → Pr[F_T = 0^T] ≤ ε'`.
  have hF_zero : ∀ T : Finset (Fin ℓ), (ℓ : ℝ) / 2 ≤ (T.card : ℝ) →
      (F.toOuterMeasure {y | ∀ i ∈ T, y i = false}).toReal ≤ ε' := by
    intro T hT
    let emb : Fin ℓ ↪ Fin n := ⟨fun j => ⟨j.val, by omega⟩, fun a b h => Fin.ext (by simpa using h)⟩
    let T' : Finset (Fin n) := T.map emb
    have hT'_card : T'.card = T.card := Finset.card_map emb
    have hpre : proj ⁻¹' {y : BitString ℓ | ∀ i ∈ T, y i = false} =
        {y : BitString n | ∀ i ∈ T', y i = false} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, T', Finset.mem_map]
      constructor
      · rintro h _ ⟨i, hi, rfl⟩; exact h i hi
      · intro h i hi; exact h (emb i) ⟨i, hi, rfl⟩
    rw [show F = (uniformSlice n k hkn).map proj from rfl, PMF.toOuterMeasure_map_apply, hpre]
    have hexp := uniformSlice_all_false_le_exp hkn T'
    rw [hT'_card] at hexp
    have harg : 1 / ε' ≤ (T.card : ℝ) * (k : ℝ) / (n : ℝ) := by
      have h32 : (3 / 2 : ℝ) * r / ε' = (3 * r / ε') / 2 := by ring
      have h1 : (3 / 2 : ℝ) * r / ε' ≤ (T.card : ℝ) := by linarith only [hℓ_ge, hT, h32]
      have h2 : (3 / 2 : ℝ) * r / ε' * (k : ℝ) / (n : ℝ) = 3 / (2 * ε') := by
        dsimp [r]; field_simp [hk_pos.ne', hn_pos.ne', hε'0.ne']
      have h3 : (3 / 2 : ℝ) * r / ε' * (k : ℝ) / (n : ℝ) ≤ (T.card : ℝ) * (k : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hk_pos.le) hn_pos.le
      rw [h2] at h3
      have h4 : 1 / ε' ≤ 3 / (2 * ε') := by
        rw [div_le_div_iff₀ hε'0 (by positivity)]; linarith
      linarith
    have hexp2 : Real.exp (-((T.card : ℝ) * (k : ℝ) / (n : ℝ))) ≤ Real.exp (-(1 / ε')) :=
      Real.exp_le_exp.2 (by linarith)
    have hexp3 : Real.exp (-(1 / ε')) ≤ ε' := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hε'0, ← one_div]
      have hlt := Real.add_one_lt_exp (show (1 / ε') ≠ 0 by positivity)
      linarith only [hlt]
    exact hexp.trans (hexp2.trans hexp3)
  -- Verify Hypothesis 2 of Theorem 3.2: `Pr[t < weight F] ≤ ε'` via Markov.
  have hF_wt : (F.toOuterMeasure {y | t < weight y}).toReal ≤ ε' := by
    have hE : ∑ y : BitString ℓ, (F y).toReal * (weight y : ℝ) =
        (ℓ : ℝ) * ((k : ℝ) / (n : ℝ)) := by
      have h1 : ∑ y : BitString ℓ, (F y).toReal * (weight y : ℝ) =
          ∑ j : Fin ℓ, (F.toOuterMeasure {y | y j = true}).toReal := by
        simp only [weight_eq_sum_toNat, Nat.cast_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun y _ => by cases hy : y j <;> simp [hy]
      rw [h1]
      have hcoord : ∀ j : Fin ℓ,
          (F.toOuterMeasure {y | y j = true}).toReal = (k : ℝ) / (n : ℝ) := by
        intro j
        rw [show F = (uniformSlice n k hkn).map proj from rfl, PMF.toOuterMeasure_map_apply]
        exact uniformSlice_coord_true_toReal (lt_of_lt_of_le hk1 hkn) hkn ⟨j.val, by omega⟩
      rw [Finset.sum_congr rfl fun j _ => hcoord j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hmarkov : (t : ℝ) * (F.toOuterMeasure {y | t < weight y}).toReal ≤
        ∑ y : BitString ℓ, (F y).toReal * (weight y : ℝ) := by
      rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hw : t < weight y
      · simp only [Set.mem_ofPred_eq, hw, ↓reduceIte]
        have htw : (t : ℝ) ≤ (weight y : ℝ) := by exact_mod_cast hw.le
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left htw ENNReal.toReal_nonneg
      · simp only [Set.mem_ofPred_eq, hw, ↓reduceIte, mul_zero]
        positivity
    have hE_le : (ℓ : ℝ) * ((k : ℝ) / (n : ℝ)) ≤ 4 / ε' := by
      calc (ℓ : ℝ) * ((k : ℝ) / (n : ℝ))
          ≤ (4 * r / ε') * ((k : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hℓ_le_4 (by positivity)
        _ = 4 / ε' := by dsimp [r]; field_simp [hk_pos.ne', hn_pos.ne', hε'0.ne']
    have h4 : (4 / (ε' ^ 2)) * (F.toOuterMeasure {y | t < weight y}).toReal ≤ 4 / ε' := by
      calc (4 / (ε' ^ 2)) * (F.toOuterMeasure {y | t < weight y}).toReal
          ≤ (t : ℝ) * (F.toOuterMeasure {y | t < weight y}).toReal :=
            mul_le_mul_of_nonneg_right ht_ge.le ENNReal.toReal_nonneg
        _ ≤ 4 / ε' := hmarkov.trans (hE.symm ▸ hE_le)
    have hpos4 : (0 : ℝ) < 4 / (ε' ^ 2) := by positivity
    have := (le_div_iff₀' hpos4).2 h4
    have hdiv_eq : (4 / ε') / (4 / (ε' ^ 2)) = ε' := by field_simp [hε'0.ne']
    linarith
  -- Handle `d = 0` directly (constant output `y₀`), and `d ≥ 1` via Theorem 3.2!
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · have hconst : ∃ y₀ : BitString ℓ, ∀ x : BitString m, f' x = y₀ := by
      refine ⟨f' (fun _ => false), fun x => funext fun j => ?_⟩
      obtain ⟨tree, hcomp, hdep⟩ := hasDecisionDepth_iff.1 hf'_dd j
      cases tree with
      | leaf b => exact (hcomp x).symm.trans (hcomp (fun _ => false))
      | node _ _ _ => simp at hdep
    obtain ⟨y₀, hy₀⟩ := hconst
    have hpure : sampledDist f' = PMF.pure y₀ := by
      rw [sampledDist_eq_map]; ext z; rw [PMF.map_apply]
      by_cases hzy : z = y₀
      · subst hzy; simp only [hy₀, ↓reduceIte, PMF.pure_apply_self]
        exact (uniformOfFintype (BitString m)).tsum_coe
      · have hne : ∀ x : BitString m, z ≠ f' x := fun x => by rw [hy₀ x]; exact hzy
        simp [hne, PMF.pure_apply, hzy]
    have hFy₀ : (F y₀).toReal ≤ ε' := by
      by_cases hw : t < weight y₀
      · have hsub : ({y₀} : Set (BitString ℓ)) ⊆ {y | t < weight y} := by
          intro y hy; rw [Set.mem_singleton_iff.1 hy]; exact hw
        calc (F y₀).toReal = (F.toOuterMeasure {y₀}).toReal := by simp
          _ ≤ (F.toOuterMeasure {y | t < weight y}).toReal :=
              ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (F.toOuterMeasure.mono hsub)
          _ ≤ ε' := hF_wt
      · let T : Finset (Fin ℓ) := Finset.univ.filter fun j => y₀ j = false
        have hTcard : (ℓ : ℝ) / 2 ≤ (T.card : ℝ) := by
          have hadd := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin ℓ))) (fun j => y₀ j = true)
          have hf : (Finset.univ.filter fun j : Fin ℓ => ¬y₀ j = true) = T := by
            ext j; simp [T]
          rw [hf, Finset.card_univ, Fintype.card_fin] at hadd
          have hTnat : ℓ - t ≤ T.card := by
            have : weight y₀ ≤ t := Nat.le_of_not_lt hw
            change weight y₀ + T.card = ℓ at hadd
            omega
          have hTR : (ℓ : ℝ) - (t : ℝ) ≤ (T.card : ℝ) := by
            rw [← Nat.cast_sub htl]; exact_mod_cast hTnat
          linarith
        have hsub : ({y₀} : Set (BitString ℓ)) ⊆ {y | ∀ i ∈ T, y i = false} := by
          intro y hy i hi
          rw [Set.mem_singleton_iff.1 hy]
          exact (Finset.mem_filter.1 hi).2
        calc (F y₀).toReal = (F.toOuterMeasure {y₀}).toReal := by simp
          _ ≤ (F.toOuterMeasure {y | ∀ i ∈ T, y i = false}).toReal :=
              ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (F.toOuterMeasure.mono hsub)
          _ ≤ ε' := hF_zero T hTcard
    have hdist0 : 1 - ε' ≤ dist (sampledDist f') F := by
      rw [hpure, dist_pure_left]; linarith
    have h2n_pos : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
    dsimp [ε'] at hdist0
    linarith
  -- Now `1 ≤ d`: check `2 * d * t * (40 * B * t * log ℓ)^d ≤ ℓ` and invoke Theorem 3.2!
  have hlogℓ_le : Real.log (ℓ : ℝ) ≤ 2 * Real.log r := by
    have h1 : Real.log (ℓ : ℝ) ≤ Real.log (4 * r / ε') := Real.log_le_log hℓ_pos hℓ_le_4
    have h2 : Real.log (4 * r / ε') = Real.log (4 / ε') + Real.log r := by
      rw [show 4 * r / ε' = (4 / ε') * r by ring, Real.log_mul (by positivity) (by positivity)]
    have h3 : Real.log (4 / ε') ≤ Real.log r := by
      have hr_exp : Real.exp (Real.log (4 / ε') + 4) ≤ r := le_trans (le_max_right _ _) hr_ge_R₃
      have hl := Real.log_le_log (Real.exp_pos _) hr_exp
      rw [Real.log_exp] at hl; linarith
    linarith
  have hlogr_le_logℓ : Real.log r ≤ Real.log (ℓ : ℝ) := Real.log_le_log (by positivity) hℓ_ge_r
  have hcond : 2 * (d : ℝ) * (t : ℝ) * (40 * sunflowerConst * (t : ℝ) * Real.log (ℓ : ℝ)) ^ d ≤
      (ℓ : ℝ) := by
    have hbase : 40 * sunflowerConst * (t : ℝ) * Real.log (ℓ : ℝ) ≤ Aconst * Real.log r := by
      dsimp [Aconst]
      have hB := sunflowerConst_pos
      calc 40 * sunflowerConst * (t : ℝ) * Real.log (ℓ : ℝ)
          ≤ 40 * sunflowerConst * (t : ℝ) * (2 * Real.log r) :=
            mul_le_mul_of_nonneg_left hlogℓ_le (by positivity)
        _ = 80 * sunflowerConst * (t : ℝ) * Real.log r := by ring
    have hA1 : (1 : ℝ) ≤ Aconst := by
      have ht1R : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      dsimp [Aconst]; rw [sunflowerConst_eq]; linarith only [ht1R]
    have hAlog_gt : 1 < Aconst * Real.log r := by
      have h1 : (50 : ℝ) ≤ Aconst * Real.log r :=
        calc (50 : ℝ) = 1 * 50 := by norm_num
          _ ≤ Aconst * Real.log r := mul_le_mul hA1 hlogr_ge50.le (by norm_num) hA_pos.le
      linarith only [h1]
    have hd_le_14 : (d : ℝ) ≤ (1 / 4 : ℝ) * Real.log r / Real.log (Real.log r) :=
      hd.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hlogr_pos.le) hloglogr_pos.le)
    have h2dt_le : 2 * (d : ℝ) * (t : ℝ) ≤ (Aconst * Real.log r) ^ 2 := by
      have hd_le_log : (d : ℝ) ≤ Real.log r := by
        have hdiv := div_le_self hlogr_pos.le (by linarith only [hloglogr_ge4] :
          (1 : ℝ) ≤ Real.log (Real.log r))
        have h14 : (1 / 4 : ℝ) * Real.log r / Real.log (Real.log r) =
            (1 / 4 : ℝ) * (Real.log r / Real.log (Real.log r)) := by ring
        rw [h14] at hd_le_14
        linarith only [hd_le_14, hdiv, hlogr_pos]
      have h2t_le_A : 2 * (t : ℝ) ≤ Aconst := by
        have ht1R : (1 : ℝ) ≤ t := by exact_mod_cast ht1
        dsimp [Aconst]; rw [sunflowerConst_eq]; linarith only [ht1R]
      have h1 : 2 * (d : ℝ) * (t : ℝ) ≤ Aconst * Real.log r := by
        calc 2 * (d : ℝ) * (t : ℝ) = (2 * (t : ℝ)) * (d : ℝ) := by ring
          _ ≤ Aconst * Real.log r := mul_le_mul h2t_le_A hd_le_log (Nat.cast_nonneg d) hA_pos.le
      calc 2 * (d : ℝ) * (t : ℝ) ≤ Aconst * Real.log r := h1
        _ = (Aconst * Real.log r) * 1 := (mul_one _).symm
        _ ≤ (Aconst * Real.log r) * (Aconst * Real.log r) :=
            mul_le_mul_of_nonneg_left hAlog_gt.le (by positivity)
        _ = (Aconst * Real.log r) ^ 2 := (sq _).symm
    have hpow_le : 2 * (d : ℝ) * (t : ℝ) * (40 * sunflowerConst * (t : ℝ) * Real.log (ℓ : ℝ)) ^ d ≤
        (Aconst * Real.log r) ^ (d + 2) := by
      have hbase_nn : (0 : ℝ) ≤ 40 * sunflowerConst * (t : ℝ) * Real.log (ℓ : ℝ) := by
        have := sunflowerConst_pos
        have hlogℓ_nn : 0 ≤ Real.log (ℓ : ℝ) := by linarith only [hlogr_pos, hlogr_le_logℓ]
        positivity
      calc _ ≤ (Aconst * Real.log r) ^ 2 * (Aconst * Real.log r) ^ d :=
            mul_le_mul h2dt_le (pow_le_pow_left₀ hbase_nn hbase d) (by positivity) (by positivity)
        _ = (Aconst * Real.log r) ^ (d + 2) := by rw [← pow_add, add_comm]
    refine hpow_le.trans ?_
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (Aconst * Real.log r) ^ (d + 2)), Real.log_pow]
    have hlogA : Real.log (Aconst * Real.log r) ≤ (5 / 4 : ℝ) * Real.log (Real.log r) := by
      rw [Real.log_mul hA_pos.ne' hlogr_pos.ne']
      have hA4 : Real.log Aconst * 4 ≤ Real.log (Real.log r) :=
        le_trans (le_max_right _ _) hloglogr_ge
      linarith only [hA4]
    have hd2_le : ((d + 2 : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * Real.log r / Real.log (Real.log r) := by
      have hratio : (4 : ℝ) * Real.log (Real.log r) ≤ Real.log r := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hlogr_pos (by norm_num : (0 : ℝ) < 8))
        rw [Real.log_div hlogr_pos.ne' (by norm_num)] at h1
        have hlog8 : Real.log 8 ≤ 3 := by
          have : (8 : ℝ) ≤ Real.exp 3 := by
            have := Real.sum_le_exp_of_nonneg (x := (3 : ℝ)) (by norm_num) 3
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
            norm_num at this; linarith only [this]
          have h := Real.log_le_log (by norm_num) this
          rwa [Real.log_exp] at h
        linarith only [h1, hlog8, hlogr_ge50]
      have h2_le : (2 : ℝ) ≤ (1 / 2 : ℝ) * Real.log r / Real.log (Real.log r) := by
        rw [le_div_iff₀ hloglogr_pos]; linarith only [hratio]
      have hadd : (1 / 4 : ℝ) * Real.log r / Real.log (Real.log r) +
          (1 / 2 : ℝ) * Real.log r / Real.log (Real.log r) =
          (3 / 4 : ℝ) * Real.log r / Real.log (Real.log r) := by ring
      push_cast; linarith only [hd_le_14, h2_le, hadd]
    have hexp_le : ((d + 2 : ℕ) : ℝ) * Real.log (Aconst * Real.log r) ≤ Real.log r := by
      calc ((d + 2 : ℕ) : ℝ) * Real.log (Aconst * Real.log r)
          ≤ ((3 / 4 : ℝ) * Real.log r / Real.log (Real.log r)) *
              ((5 / 4 : ℝ) * Real.log (Real.log r)) :=
            mul_le_mul hd2_le hlogA (Real.log_nonneg hAlog_gt.le) (by positivity)
        _ = (15 / 16 : ℝ) * Real.log r := by field_simp [hloglogr_pos.ne']; ring
        _ ≤ Real.log r := by linarith only [hlogr_pos]
    calc Real.exp (((d + 2 : ℕ) : ℝ) * Real.log (Aconst * Real.log r))
        ≤ Real.exp (Real.log r) := Real.exp_le_exp.2 hexp_le
      _ = r := Real.exp_log (by positivity)
      _ ≤ (ℓ : ℝ) := hℓ_ge_r
  have hgen := dnf_sampling_general_lower_bound hℓ2 hd1 ht1 htl
    (HasDNFRep.of_hasDecisionDepth hf'_dd) ε' F hF_zero hF_wt hcond
  have hℓ_err : 1 / (2 * (ℓ : ℝ)) ≤ ε := by
    have h1 : 1 / (2 * (ℓ : ℝ)) ≤ ε' / (6 * r) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hℓ_ge (show (0 : ℝ) ≤ 2 * ε' by positivity)
      have hl : 2 * ε' * (3 * r / ε') = 6 * r := by field_simp [hε'0.ne']; ring
      linarith only [hmul, hl]
    have h2 : ε' / (6 * r) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have hr1 : (1 : ℝ) ≤ r := by
        have hR1 : (1 : ℝ) ≤ R₁ := Real.one_le_exp (by positivity)
        linarith only [hR1, hr_ge_R₁]
      have h6 : ε ≤ ε * (6 * r) := le_mul_of_one_le_right hε0.le (by linarith only [hr1])
      dsimp [ε']; linarith only [h6, hε0]
    linarith only [h1, h2]
  have h2n_pos : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
  dsimp [ε'] at hgen
  linarith only [hgen, hdist_mono, hℓ_err, h2n_pos]

/-! ### Section 3.5: Unions of Slices (Proposition 3.6) -/

/-- **Proposition 3.6 (`sec:moreover-of-thm-main`, `random.tex:903`)**: Whenever `2 * k ≤ n` and
`S ⊆ {0, 1, ..., k}` contains `k`, the uniform distribution on the `k`-slice is
`k / (n - 2k + 1)`-close to the uniform distribution on strings with weight in `S`. -/
theorem dist_uniformSlice_weightUnion_le {n k : ℕ} (h2k : 2 * k ≤ n)
    {S : Finset ℕ} (hSsub : S ⊆ Finset.range (k + 1)) (hkS : k ∈ S) :
    dist (uniformSlice n k (by omega))
        (uniformWeightUnion n S (weightUnion_nonempty hkS (by omega))) ≤
      (k : ℝ) / ((n : ℝ) - 2 * (k : ℝ) + 1) := by
  classical
  have hkn : k ≤ n := by omega
  have hsub : weightLayer n k ⊆ weightUnion n S := fun x hx =>
    mem_weightUnion.2 ((mem_weightLayer.1 hx).symm ▸ hkS)
  have hcard_le : (weightLayer n k).card ≤ (weightUnion n S).card := Finset.card_le_card hsub
  rw [uniformSlice_eq_uniformOfFinset, uniformWeightUnion_eq_uniformOfFinset,
    dist_uniformOfFinset_of_card_le (weightLayer_nonempty hkn)
      (weightUnion_nonempty hkS hkn) hcard_le]
  have hsdiff_eq : weightUnion n S \ weightLayer n k = weightUnion n (S.erase k) := by
    ext x
    simp only [Finset.mem_sdiff, mem_weightUnion, mem_weightLayer, Finset.mem_erase]
    tauto
  rw [hsdiff_eq, card_weightUnion, card_weightUnion]
  have hnum_le : (∑ i ∈ S.erase k, n.choose i) ≤ ∑ i ∈ Finset.range k, n.choose i := by
    refine Finset.sum_le_sum_of_subset fun i hi => ?_
    have hi' := Finset.mem_erase.1 hi
    have hir := Finset.mem_range.1 (hSsub hi'.2)
    exact Finset.mem_range.2 (by omega)
  have hden_ge : n.choose k ≤ ∑ i ∈ S, n.choose i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hkS
  have hc_pos : (0 : ℝ) < n.choose k := Nat.cast_pos.2 (Nat.choose_pos hkn)
  have hdist1 :
      ((∑ i ∈ S.erase k, n.choose i : ℕ) : ℝ) / ((∑ i ∈ S, n.choose i : ℕ) : ℝ) ≤
      (∑ i ∈ Finset.range k, (n.choose i : ℝ)) / (n.choose k : ℝ) := by
    have hnumR : ((∑ i ∈ S.erase k, n.choose i : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.range k, (n.choose i : ℝ) := by exact_mod_cast hnum_le
    have hdenR : (n.choose k : ℝ) ≤ ((∑ i ∈ S, n.choose i : ℕ) : ℝ) := by exact_mod_cast hden_ge
    exact div_le_div₀ (by positivity) hnumR hc_pos hdenR
  refine hdist1.trans ?_
  -- Let `q = k / (n - k + 1) < 1`; prove `C(n, i) ≤ q^(k - i) * C(n, k)` for all `i ≤ k`.
  let q : ℝ := (k : ℝ) / ((n : ℝ) - (k : ℝ) + 1)
  have hden_q : (0 : ℝ) < (n : ℝ) - (k : ℝ) + 1 := by
    have : (2 : ℝ) * k ≤ n := by exact_mod_cast h2k
    linarith
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt1 : q < 1 := by
    dsimp [q]
    rw [div_lt_one hden_q]
    have : (2 : ℝ) * k ≤ n := by exact_mod_cast h2k
    linarith
  have hratio : ∀ j : ℕ, j ≤ k → (n.choose (k - j) : ℝ) ≤ q ^ j * (n.choose k : ℝ) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hstep_nat : n.choose (k - (j + 1)) * (n - (k - (j + 1))) =
          (k - j) * n.choose (k - j) := by
        have h := Nat.choose_succ_right_eq n (k - (j + 1))
        have heq : k - (j + 1) + 1 = k - j := by omega
        rw [heq] at h
        linarith
      have hstepR : (n.choose (k - (j + 1)) : ℝ) * ((n - (k - (j + 1)) : ℕ) : ℝ) =
          ((k - j : ℕ) : ℝ) * (n.choose (k - j) : ℝ) := by exact_mod_cast hstep_nat
      have hden_ge_q : (n : ℝ) - (k : ℝ) + 1 ≤ ((n - (k - (j + 1)) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        have hj1 : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
        push_cast at hj1 ⊢; linarith
      have hnum_le_q : ((k - j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k j
      have hstep_le : (n.choose (k - (j + 1)) : ℝ) ≤ q * (n.choose (k - j) : ℝ) := by
        have h1 : (n.choose (k - (j + 1)) : ℝ) * ((n : ℝ) - (k : ℝ) + 1) ≤
            (k : ℝ) * (n.choose (k - j) : ℝ) := by
          calc _ ≤ (n.choose (k - (j + 1)) : ℝ) * ((n - (k - (j + 1)) : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hden_ge_q (Nat.cast_nonneg _)
            _ = ((k - j : ℕ) : ℝ) * (n.choose (k - j) : ℝ) := hstepR
            _ ≤ (k : ℝ) * (n.choose (k - j) : ℝ) :=
                mul_le_mul_of_nonneg_right hnum_le_q (Nat.cast_nonneg _)
        dsimp [q]
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_q]
        exact h1
      calc (n.choose (k - (j + 1)) : ℝ) ≤ q * (n.choose (k - j) : ℝ) := hstep_le
        _ ≤ q * (q ^ j * (n.choose k : ℝ)) := mul_le_mul_of_nonneg_left hprev hq_nn
        _ = q ^ (j + 1) * (n.choose k : ℝ) := by rw [pow_succ']; ring
  have hsum_q : ∑ i ∈ Finset.range k, (n.choose i : ℝ) ≤
      (∑ j ∈ Finset.range k, q ^ (j + 1)) * (n.choose k : ℝ) := by
    rw [Finset.sum_mul]
    have hbij : ∑ i ∈ Finset.range k, (n.choose i : ℝ) =
        ∑ j ∈ Finset.range k, (n.choose (k - (j + 1)) : ℝ) := by
      refine Finset.sum_bij (fun i _ => k - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        have := Finset.mem_range.1 hi₁; have := Finset.mem_range.1 hi₂; omega
      · intro j hj
        refine ⟨k - 1 - j, Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega), by
          have := Finset.mem_range.1 hj; omega⟩
      · intro i hi
        have := Finset.mem_range.1 hi
        congr 2; omega
    rw [hbij]
    exact Finset.sum_le_sum fun j hj => hratio (j + 1) (by have := Finset.mem_range.1 hj; omega)
  have hgeom : ∑ j ∈ Finset.range k, q ^ (j + 1) ≤ q / (1 - q) := by
    have h1 : (1 - q) * ∑ j ∈ Finset.range k, q ^ (j + 1) = q * (1 - q ^ k) := by
      have hg := geom_sum_mul q k
      have hfactor : ∑ j ∈ Finset.range k, q ^ (j + 1) = q * ∑ j ∈ Finset.range k, q ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
      rw [hfactor]
      nlinarith
    have hq_pow : 0 ≤ q ^ k := pow_nonneg hq_nn k
    rw [le_div_iff₀ (by linarith : 0 < 1 - q)]
    nlinarith
  have hq_simp : q / (1 - q) = (k : ℝ) / ((n : ℝ) - 2 * (k : ℝ) + 1) := by
    dsimp [q]
    have hden2 : (n : ℝ) - 2 * (k : ℝ) + 1 ≠ 0 := by
      have : (2 : ℝ) * k ≤ n := by exact_mod_cast h2k
      linarith
    field_simp [hden_q.ne', hden2]
    ring
  rw [div_le_iff₀ hc_pos, ← hq_simp]
  exact hsum_q.trans (mul_le_mul_of_nonneg_right hgeom hc_pos.le)

/-! ### Main Result: Theorem 1.2 (`thm:main`) -/

/-- **Theorem 1.2, Item 1 (`thm:main`, `random.tex:256`)**: For every `ε > 0`, there exist
constants `τ > 0` and `C₀ > 0` such that whenever `1 ≤ k ≤ n` satisfies `C₀ * k ≤ n`, every
decision depth-`d` sampler with `d ≤ τ * log(n / k) / log log(n / k)` produces a distribution at
statistical distance at least `1 - ε` from `U_k^n`. -/
theorem sampling_slices_main_sublinear (ε : ℝ) (hε : 0 < ε) :
    ∃ (τ C₀ : ℝ), 0 < τ ∧ 0 < C₀ ∧
      ∀ (n k : ℕ), 1 ≤ k → ∀ (hkn : k ≤ n),
        C₀ * (k : ℝ) ≤ (n : ℝ) →
        ∀ (m d : ℕ) (f : BitString m → BitString n),
          HasDecisionDepth d f →
          (d : ℝ) ≤ τ * Real.log ((n : ℝ) / (k : ℝ)) /
            Real.log (Real.log ((n : ℝ) / (k : ℝ))) →
          1 - ε ≤ dist (sampledDist f) (uniformSlice n k hkn) := by
  let ε₁ : ℝ := min (ε / 3) (1 / 2)
  have hε₁0 : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁1 : ε₁ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨τ, C₁, hτ, hC₁, hsub⟩ := sublinear_sampling_Uk_lower_bound ε₁ hε₁0 hε₁1
  refine ⟨τ, max C₁ (2 / ε), hτ, lt_of_lt_of_le hC₁ (le_max_left _ _),
    fun n k hk1 hkn hnk m d f hf hd => ?_⟩
  have h1 : C₁ * (k : ℝ) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg k)).trans hnk
  have h2 : (2 / ε) * (k : ℝ) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg k)).trans hnk
  have hmain := hsub n k hk1 hkn h1 m d f hf hd
  have h2n : 1 / (2 * (n : ℝ)) ≤ ε / 3 := by
    have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hn_ge : 2 / ε ≤ (n : ℝ) := by nlinarith
    have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn_ge
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := (div_le_iff₀ hε).1 hn_ge
    linarith
  have hε₁_le : ε₁ ≤ ε / 3 := min_le_left _ _
  linarith

/-- **Theorem 1.2, Item 2 (`thm:main`, `random.tex:257`)**: Combines the subpolynomial weight
regime `k ∈ [log n, 2^((log n)^(1 - ε))]` (`d ≤ τ * (log n)^ε`) and the small-weight regime
`1 ≤ k < log₂ n` (`d ≤ τ * (log n)^ε / log log n`) with a single universal constant `τ > 0` and
distance `1 - n^(-c * k)`. -/
theorem sampling_slices_main_subpoly :
    ∃ (τ c : ℝ), 0 < τ ∧ 0 < c ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
          (∀ (k : ℕ) (hk : k ≤ n),
            Real.log (n : ℝ) ≤ (k : ℝ) →
            (k : ℝ) ≤ (2 : ℝ) ^ (Real.log (n : ℝ)) ^ (1 - ε) →
            ∀ (m d : ℕ) (f : BitString m → BitString n),
              HasDecisionDepth d f →
              (d : ℝ) ≤ τ * (Real.log (n : ℝ)) ^ ε →
              1 - (n : ℝ) ^ (-c * (k : ℝ)) ≤ dist (sampledDist f) (uniformSlice n k hk)) ∧
          (∀ (k : ℕ), 1 ≤ k → ∀ (hkn : k ≤ n),
            (k : ℝ) < Real.log (n : ℝ) / Real.log 2 →
            ∀ (m d : ℕ) (f : BitString m → BitString n),
              HasDecisionDepth d f →
              (d : ℝ) ≤ τ * (Real.log (n : ℝ)) ^ ε / Real.log (Real.log (n : ℝ)) →
              1 - (n : ℝ) ^ (-c * (k : ℝ)) ≤ dist (sampledDist f) (uniformSlice n k hkn)) := by
  obtain ⟨τ₁, c₁, hτ₁, hc₁, hsub1⟩ := subpoly_sampling_Uk_lower_bound
  obtain ⟨τ₂, c₂, N₂, hτ₂, hc₂, hsub2⟩ := small_weight_sampling_Uk_lower_bound
  refine ⟨min τ₁ τ₂, min c₁ c₂, lt_min hτ₁ hτ₂, lt_min hc₁ hc₂, fun ε hε0 hε1 => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hsub1 ε hε0 hε1
  refine ⟨max (max N₁ N₂) 16, fun n hn => ⟨?_, ?_⟩⟩
  · intro k hk hklo hkhi m d f hf hd
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
    have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
    have hd1 : (d : ℝ) ≤ τ₁ * (Real.log (n : ℝ)) ^ ε :=
      hd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have hmain := hN₁ n hn1 k hk hklo hkhi m d f hf hd1
    have hpow : (n : ℝ) ^ (-c₁ * (k : ℝ)) ≤ (n : ℝ) ^ (-(min c₁ c₂) * (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg k))
    linarith
  · intro k hk1 hkn hklt m d f hf hd
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
    have hlogn_gt1 : (1 : ℝ) < Real.log (n : ℝ) := by
      have h1 : Real.exp 1 < (n : ℝ) := by
        have hexp1 : Real.exp 1 < 3 := by
          have hb := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num)
          rw [abs_le] at hb
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
          norm_num at hb; linarith
        have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
        linarith
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) h1
    have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
    have hrpow_le : (Real.log (n : ℝ)) ^ ε ≤ Real.log (n : ℝ) := by
      calc (Real.log (n : ℝ)) ^ ε ≤ (Real.log (n : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlogn_gt1.le hε1.le
        _ = Real.log (n : ℝ) := Real.rpow_one _
    have hd2 : (d : ℝ) ≤ τ₂ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
      refine hd.trans (div_le_div_of_nonneg_right ?_ hloglog_pos.le)
      exact mul_le_mul (min_le_right _ _) hrpow_le (by positivity) hτ₂.le
    have hmain := hsub2 n hn2 k hk1 hkn hklt m d f hf hd2
    have hpow : (n : ℝ) ^ (-c₂ * (k : ℝ)) ≤ (n : ℝ) ^ (-(min c₁ c₂) * (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg k))
    linarith

/-- **Theorem 1.2, "Moreover" part (`max S = k`, `random.tex:260`)**: Item 1 holds for any uniform
distribution `U_S^n` over a union of slices with `max S = k` (`S ⊆ {0, ..., k}`, `k ∈ S`,
`1 ≤ k`, `C₀ * k ≤ n`). -/
theorem sampling_slices_main_union_max (ε : ℝ) (hε : 0 < ε) :
    ∃ (τ C₀ : ℝ), 0 < τ ∧ 0 < C₀ ∧
      ∀ (n k : ℕ), 1 ≤ k → ∀ (hkn : k ≤ n),
        C₀ * (k : ℝ) ≤ (n : ℝ) →
        ∀ (S : Finset ℕ), S ⊆ Finset.range (k + 1) → ∀ (hkS : k ∈ S),
          ∀ (m d : ℕ) (f : BitString m → BitString n),
            HasDecisionDepth d f →
            (d : ℝ) ≤ τ * Real.log ((n : ℝ) / (k : ℝ)) /
              Real.log (Real.log ((n : ℝ) / (k : ℝ))) →
            1 - ε ≤
              dist (sampledDist f) (uniformWeightUnion n S (weightUnion_nonempty hkS hkn)) := by
  obtain ⟨τ, C₁, hτ, hC₁, hsub⟩ := sampling_slices_main_sublinear (ε / 2) (by positivity)
  let C₀ : ℝ := max C₁ (2 + 2 / ε)
  refine ⟨τ, C₀, hτ, lt_of_lt_of_le hC₁ (le_max_left _ _),
    fun n k hk1 hkn hnk S hSsub hkS m d f hf hd => ?_⟩
  have h1 : C₁ * (k : ℝ) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg k)).trans hnk
  have h2 : (2 + 2 / ε) * (k : ℝ) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg k)).trans hnk
  have h2k : 2 * k ≤ n := by
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : 2 * (k : ℝ) ≤ (n : ℝ) := by
      have : 0 ≤ (2 / ε) * (k : ℝ) := by positivity
      linarith
    exact_mod_cast this
  have hmain := hsub n k hk1 hkn h1 m d f hf hd
  have hprop := dist_uniformSlice_weightUnion_le h2k hSsub hkS
  have hclose : (k : ℝ) / ((n : ℝ) - 2 * (k : ℝ) + 1) ≤ ε / 2 := by
    have hden_pos : (0 : ℝ) < (n : ℝ) - 2 * (k : ℝ) + 1 := by
      have : (2 : ℝ) * k ≤ n := by exact_mod_cast h2k
      linarith
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
    have hmul : 2 * (k : ℝ) ≤ ε * ((n : ℝ) - 2 * (k : ℝ)) := by
      have hge : (2 / ε) * (k : ℝ) ≤ (n : ℝ) - 2 * (k : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_left hge hε.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hε.ne'] at this
    linarith
  have htri := dist_triangle (sampledDist f) (uniformWeightUnion n S (weightUnion_nonempty hkS hkn))
    (uniformSlice n k hkn)
  rw [dist_comm (uniformWeightUnion n S (weightUnion_nonempty hkS hkn))
    (uniformSlice n k hkn)] at htri
  linarith

/-- **Theorem 1.2, "Moreover" part (`min S = n - k`, `random.tex:261`)**: By flipping every output
bit (preserving decision depth), Item 1 also holds for any `U_S^n` with `min S = n - k`
(`S ⊆ {n - k, ..., n}`, `n - k ∈ S`, `1 ≤ k`, `C₀ * k ≤ n`). -/
theorem sampling_slices_main_union_min (ε : ℝ) (hε : 0 < ε) :
    ∃ (τ C₀ : ℝ), 0 < τ ∧ 0 < C₀ ∧
      ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
        C₀ * (k : ℝ) ≤ (n : ℝ) →
        ∀ (S : Finset ℕ), (∀ w ∈ S, n - k ≤ w ∧ w ≤ n) → ∀ (hminS : n - k ∈ S),
          ∀ (m d : ℕ) (f : BitString m → BitString n),
            HasDecisionDepth d f →
            (d : ℝ) ≤ τ * Real.log ((n : ℝ) / (k : ℝ)) /
              Real.log (Real.log ((n : ℝ) / (k : ℝ))) →
            1 - ε ≤
              dist (sampledDist f)
                (uniformWeightUnion n S (weightUnion_nonempty hminS (Nat.sub_le n k))) := by
  classical
  obtain ⟨τ, C₀, hτ, hC₀, hmax⟩ := sampling_slices_main_union_max ε hε
  refine ⟨τ, C₀, hτ, hC₀, fun n k hk1 hkn hnk S hSbounds hminS m d f hf hd => ?_⟩
  let S' : Finset ℕ := S.image (fun w => n - w)
  have hS'sub : S' ⊆ Finset.range (k + 1) := by
    intro w' hw'
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.1 hw'
    have ⟨hlo, hhi⟩ := hSbounds w hwS
    exact Finset.mem_range.2 (by omega)
  have hkS' : k ∈ S' := Finset.mem_image.2 ⟨n - k, hminS, by omega⟩
  let flip : BitString n ≃ BitString n :=
    { toFun := fun y j => !y j
      invFun := fun y j => !y j
      left_inv := fun y => funext fun j => Bool.not_not (y j)
      right_inv := fun y => funext fun j => Bool.not_not (y j) }
  have hflip_wt : ∀ y : BitString n, weight (flip y) = n - weight y := fun y => by
    simpa [flip] using weight_not y
  have hmap_f : sampledDist (fun x => flip (f x)) = (sampledDist f).map flip := by
    rw [sampledDist_eq_map, sampledDist_eq_map, PMF.map_comp]; rfl
  have hmap_U :
      (uniformWeightUnion n S (weightUnion_nonempty hminS (Nat.sub_le n k))).map flip =
      uniformWeightUnion n S' (weightUnion_nonempty hkS' hkn) := by
    ext z
    rw [PMF.map_apply, tsum_eq_single (flip z)]
    · have hmem_iff : ∀ w : BitString n, flip w ∈ weightUnion n S ↔ w ∈ weightUnion n S' := by
        intro w
        simp only [mem_weightUnion, hflip_wt, S', Finset.mem_image]
        have hwl : weight w ≤ n := weight_le_length w
        constructor
        · intro h
          exact ⟨n - weight w, h, by omega⟩
        · rintro ⟨m', hm'S, hm'w⟩
          have ⟨_, hhi⟩ := hSbounds m' hm'S
          have : n - weight w = m' := by omega
          rwa [this]
      have hcard_eq : (weightUnion n S).card = (weightUnion n S').card := by
        refine Finset.card_bij (fun y _ => flip y) ?_ ?_ ?_
        · intro y hy
          have h1 : flip (flip y) ∈ weightUnion n S := by simpa [flip] using hy
          exact (hmem_iff (flip y)).1 h1
        · intro y₁ _ y₂ _ heq; exact flip.injective heq
        · intro y hy
          exact ⟨flip y, (hmem_iff y).2 hy, flip.apply_symm_apply y⟩
      simp only [show flip (flip z) = z from flip.apply_symm_apply z, ↓reduceIte,
        uniformWeightUnion_eq_uniformOfFinset, uniformOfFinset_apply, hmem_iff z, hcard_eq]
      by_cases hz : z ∈ weightUnion n S' <;> simp [hz]
    · intro y hy
      have hne : z ≠ flip y := fun h => hy (by rw [h]; exact (flip.symm_apply_apply y).symm)
      simp [hne]
  have hmain := hmax n k hk1 hkn hnk S' hS'sub hkS' m d (fun x => flip (f x))
    (HasDecisionDepth.neg_outputs hf) hd
  have hle : dist (sampledDist (fun x => flip (f x)))
      (uniformWeightUnion n S' (weightUnion_nonempty hkS' hkn)) ≤
      dist (sampledDist f)
        (uniformWeightUnion n S (weightUnion_nonempty hminS (Nat.sub_le n k))) := by
    rw [hmap_f, ← hmap_U]
    exact dist_map_le _ _ flip
  exact hmain.trans hle

end Papers.arxiv_2305_04363
