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

public import Papers.arxiv_2304_14748.ProductTractabilityCore

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Product-Weight Lower Bounds and Khartov-Style Entropy Bound

Establishes the finite-level-set lower complexity bound, univariate log-probability coordinate
estimates, Khartov-type entropy lower bound, and the `ALG-PT` normalized lower bound for
abstract product-weight periodic spaces `PeriodicSobolevSpace d (ω d)`.

## Main declarations

* `Papers.arxiv_2304_14748.w_pos_of_prod`: strict positivity of univariate weight factors
  deduced from positive multivariate weights.
* `Papers.arxiv_2304_14748.prodWorstAll_err_le`: error attainment at `prodWorstAll`.
* `Papers.arxiv_2304_14748.product_nWorstAll_gt_half_card_of_finset`: level-set cardinality
  lower bound on `prodWorstAll`.
* `Papers.arxiv_2304_14748.prodProb`, `prodEntRV`, `prodProb_coord_props`: univariate Fourier
  probability distribution and log-probability moment bounds.
* `Papers.arxiv_2304_14748.product_entropy_lower_bound`, `stwt_nor_contra_of_entropy_sum`:
  Khartov-style entropy lower bound for `prodWorstAll ω ErrorCriterion.nor d (1 / 2)` and weak
  tractability contradiction helper.
* `Papers.arxiv_2304_14748.initialErr_sq_le_exp_sum_g`,
  `product_algPT_nor_liminf_gt_one`: initial-error exponential bound and `ALG-PT` lower bound.

## Source correspondence

From `main.tex` (`arXiv:2304.14748`, Section 5, Subsection 5.1):
* Entropy lower bound and polynomial-tractability lower bound supporting Theorem 5.1, Theorem 5.2,
  and weak tractability necessity arguments.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2304_14748

/-! ### 1. Positivity, Error Attainment, and Finite-Level-Set Lower Bound -/

section HelpersAndLevelSet

/-- Strict positivity `0 < w j m` of every univariate factor from positivity of `ω d h ^ 2` and
the product identity `(ω d h ^ 2)⁻¹ = ∏ j, w j.1 (h j)`. -/
theorem w_pos_of_prod (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [hω_pos : ∀ d, Fact (∀ h, 0 < ω d h ^ 2)]
    (w : ℕ → ℤ → ℝ) (hw_nn : ∀ j m, 0 ≤ w j m)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    (j : ℕ) (m : ℤ) :
    0 < w j m := by
  have hpos : 0 < (ω (j + 1) (fun _ ↦ m) ^ 2)⁻¹ := inv_pos.mpr ((hω_pos (j + 1)).out _)
  rw [hw_prod (j + 1) (fun _ ↦ m)] at hpos
  rcases eq_or_lt_of_le (hw_nn j m) with h0 | hgt
  · have hmem : (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)) ∈
        (Finset.univ : Finset (Fin (j + 1))) := Finset.mem_univ _
    have hprod0 : (∏ i : Fin (j + 1), w i.1 m) = 0 :=
      Finset.prod_eq_zero hmem (by simp [← h0])
    linarith
  · exact hgt

private lemma exists_prod_err_le (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)] [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    {d : ℕ} (hd : 1 ≤ d) (star : ErrorCriterion) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
      (periodicEmbeddingInfty d (ω d)) n InfoClass.all ≤
      ε * criVal star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) := by
  let e₀ : ℝ := initialErr ℂ (periodicEmbeddingInfty d (ω d))
  have hcri_pos : 0 < criVal star e₀ := by
    cases star with
    | abs => simp
    | nor => simp only [criVal_nor]; exact initialErr_periodicEmbeddingInfty_pos d hd (ω d)
  have hδ_pos : 0 < ε * criVal star e₀ := mul_pos hε hcri_pos
  let f := periodicEigenvalue d hd (ω d)
  have hsplit : ∀ m : ℕ, (∑ k ∈ Finset.range m, f k) + (∑' k : ℕ, if m ≤ k then f k else 0) =
      ∑' k : ℕ, f k := fun m ↦ by
    have hinj : (∑' k : ℕ, if m ≤ k + m then f (k + m) else 0) =
        ∑' k : ℕ, if m ≤ k then f k else 0 :=
      (add_left_injective m).tsum_eq (f := fun k ↦ if m ≤ k then f k else 0) fun k hk ↦ by
        rw [Function.mem_support] at hk
        have hmk : m ≤ k := by by_contra h; exact hk (ite_eq_right_iff.mpr fun h' ↦ absurd h' h)
        exact ⟨k - m, Nat.sub_add_cancel hmk⟩
    have hite : (∑' k : ℕ, if m ≤ k then f k else 0) = ∑' k : ℕ, f (k + m) :=
      hinj.symm.trans (tsum_congr fun k ↦
        ite_eq_left_iff.mpr fun h' ↦ absurd (Nat.le_add_left m k) h')
    rw [hite]; exact (summable_periodicEigenvalue d hd (ω d)).sum_add_tsum_nat_add m
  have hlim : Tendsto (fun m : ℕ ↦ ∑' k : ℕ, if m ≤ k then f k else 0) atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, f k)).sub
      (summable_periodicEigenvalue d hd (ω d)).hasSum.tendsto_sum_nat
    rw [sub_self] at hsub
    exact hsub.congr fun m ↦ by linarith [hsplit m]
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hlim (Iio_mem_nhds (sq_pos_of_pos hδ_pos)))
  refine ⟨m₀, ?_⟩
  rw [minWorstCaseErr_all_periodicEmbeddingInfty d hd (ω d) m₀, Real.sqrt_le_iff]
  exact ⟨hδ_pos.le, (hm₀ m₀ le_rfl).le⟩

/-- Error attainment at `prodWorstAll ω star d ε` for `1 ≤ d` and `0 < ε`. -/
theorem prodWorstAll_err_le (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)] [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    {d : ℕ} (hd : 1 ≤ d) (star : ErrorCriterion) {ε : ℝ} (hε : 0 < ε) :
    minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
        (periodicEmbeddingInfty d (ω d)) (prodWorstAll ω star d ε) InfoClass.all ≤
      ε * criVal star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) := by
  rw [prodWorstAll_def]
  exact err_infoComplexity_le (exists_prod_err_le ω hd star hε)

private lemma tsum_notMem_range_image_inv_sq_le (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)] [hω_sum : ∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    {d : ℕ} (hd : 1 ≤ d) (star : ErrorCriterion) {ε : ℝ} (hε : 0 < ε) :
    let n : ℕ := prodWorstAll ω star d ε
    let B : Finset (Fin d → ℤ) := (Finset.range n).image (periodicModeEquiv d hd (ω d))
    (Summable fun h : Fin d → ℤ ↦ if h ∉ B then (ω d h ^ 2)⁻¹ else 0) ∧
      (∑' h : Fin d → ℤ, if h ∉ B then (ω d h ^ 2)⁻¹ else 0) ≤
        (ε * criVal star (initialErr ℂ (periodicEmbeddingInfty d (ω d)))) ^ 2 := by
  let n : ℕ := prodWorstAll ω star d ε
  let e := periodicModeEquiv d hd (ω d)
  let B : Finset (Fin d → ℤ) := (Finset.range n).image e
  have htail_sum : Summable fun h : Fin d → ℤ ↦ if h ∉ B then (ω d h ^ 2)⁻¹ else 0 :=
    (hω_sum d).out.of_nonneg_of_le
      (fun h ↦ by split_ifs <;> first | exact le_rfl | exact inv_nonneg.mpr (sq_nonneg _))
      (fun h ↦ by split_ifs <;> first | exact le_rfl | exact inv_nonneg.mpr (sq_nonneg _))
  have herr_n := prodWorstAll_err_le ω hd star hε
  rw [minWorstCaseErr_all_periodicEmbeddingInfty d hd (ω d) n, Real.sqrt_le_iff] at herr_n
  have heigen_tail :
      (∑' h : Fin d → ℤ, if h ∉ B then (ω d h ^ 2)⁻¹ else 0) =
        ∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd (ω d) k else 0 := by
    rw [← e.tsum_eq (fun h ↦ if h ∉ B then (ω d h ^ 2)⁻¹ else 0)]
    refine tsum_congr fun k ↦ ?_
    have hmem_iff : e k ∈ B ↔ k < n := by
      simp only [B, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨m, hm, hme⟩ ↦ (e.injective hme) ▸ hm, fun hk ↦ ⟨k, hk, rfl⟩⟩
    by_cases hk : n ≤ k
    · have hnot : e k ∉ B := fun hm ↦ absurd (hmem_iff.mp hm) (not_lt.mpr hk)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnot h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk h), periodicEigenvalue_def]
    · have hin : e k ∈ B := hmem_iff.mpr (not_le.mp hk)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd hin h), ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
  exact ⟨htail_sum, heigen_tail ▸ herr_n.2⟩

/-- Level-set cardinality lower bound: if a nonempty finite frequency set `F` satisfies
`(2 * ε * criVal star e₀)^2 < (ω d h ^ 2)⁻¹` for every `h ∈ F`, then
`F.card < 2 * prodWorstAll ω star d ε`. -/
theorem product_nWorstAll_gt_half_card_of_finset (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)] [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    {d : ℕ} (hd : 1 ≤ d) (star : ErrorCriterion) {ε : ℝ} (hε : 0 < ε)
    (F : Finset (Fin d → ℤ)) (hF_ne : F.Nonempty)
    (hF_low : ∀ h ∈ F,
      (2 * ε * criVal star (initialErr ℂ (periodicEmbeddingInfty d (ω d)))) ^ 2 <
        (ω d h ^ 2)⁻¹) :
    F.card < 2 * prodWorstAll ω star d ε := by
  classical
  let e₀ := initialErr ℂ (periodicEmbeddingInfty d (ω d))
  have hcri_pos : 0 < criVal star e₀ := by
    cases star with
    | abs => simp
    | nor => simp only [criVal_nor]; exact initialErr_periodicEmbeddingInfty_pos d hd (ω d)
  let n : ℕ := prodWorstAll ω star d ε
  have herr_le : minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
      (periodicEmbeddingInfty d (ω d)) n InfoClass.all ≤ ε * criVal star e₀ :=
    prodWorstAll_err_le ω hd star hε
  by_contra hle
  push Not at hle
  have hF_pos : 0 < F.card := Finset.card_pos.mpr hF_ne
  have hn_lt : n < F.card := by omega
  let e := periodicModeEquiv d hd (ω d)
  let B : Finset (Fin d → ℤ) := (Finset.range n).image e
  have hB_card : B.card ≤ n := (Finset.card_image_le).trans (Finset.card_range n).le
  obtain ⟨hstar, hhstar_F, hhstar_notB⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (hB_card.trans_lt hn_lt)
  let kstar : ℕ := e.symm hstar
  have hkstar_ge : n ≤ kstar := by
    by_contra hlt
    push Not at hlt
    exact hhstar_notB (Finset.mem_image.mpr ⟨kstar, Finset.mem_range.mpr hlt, e.apply_symm_apply _⟩)
  have htail_ge :
      (ω d hstar ^ 2)⁻¹ ≤ ∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd (ω d) k else 0 := by
    have hsum_tail : Summable fun k : ℕ ↦ if n ≤ k then periodicEigenvalue d hd (ω d) k else 0 :=
      (summable_periodicEigenvalue d hd (ω d)).of_nonneg_of_le
        (fun k ↦ by split_ifs <;> simp [(periodicEigenvalue_pos d hd (ω d) k).le])
        (fun k ↦ by split_ifs <;> simp [(periodicEigenvalue_pos d hd (ω d) k).le])
    have heq :
        (ω d hstar ^ 2)⁻¹ = if n ≤ kstar then periodicEigenvalue d hd (ω d) kstar else 0 := by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkstar_ge h), periodicEigenvalue_def]
      dsimp [kstar]
      rw [e.apply_symm_apply]
    rw [heq]
    exact hsum_tail.le_tsum kstar fun k _ ↦ by
      split_ifs <;> simp [(periodicEigenvalue_pos d hd (ω d) k).le]
  have herr_sq :
      ∑' k : ℕ, (if n ≤ k then periodicEigenvalue d hd (ω d) k else 0) ≤
        (ε * criVal star e₀) ^ 2 := by
    rw [minWorstCaseErr_all_periodicEmbeddingInfty d hd (ω d) n, Real.sqrt_le_iff] at herr_le
    exact herr_le.2
  have hlow := hF_low hstar hhstar_F
  nlinarith [mul_pos hε hcri_pos]

end HelpersAndLevelSet

/-! ### 2. Single-Coordinate and Multivariate Product-Entropy Bounds -/

section EntropyBounds

private lemma C₀_ge_two_of_tau (w : ℕ → ℤ → ℝ) (g : ℕ → ℝ) (τ₀ C₀ : ℝ)
    (hg_pos : ∀ j, 0 < g j) (hw_nn : ∀ j m, 0 ≤ w j m) (hw0 : ∀ j, w j 0 = 1)
    (hw1 : ∀ j, w j 1 = g j) (hwm1 : ∀ j, w j (-1) = g j)
    (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j) (hτ0 : 0 < τ₀)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀) :
    2 ≤ C₀ := by
  have h1 := prodFactor_ge hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau le_rfl 0
  have h2 := prodFactor_le hg_pos hw_nn hw0 hw_le hτ0 hw_tau le_rfl 0
  have hg0_pos : 0 < g 0 ^ τ₀ := Real.rpow_pos_of_pos (hg_pos 0) τ₀
  nlinarith

private lemma rpow_mul_neg_log_le {u α : ℝ} (hu0 : 0 < u) (hα : 0 < α) :
    u ^ α * (-Real.log u) ≤ α⁻¹ := by
  have hinv_pos : 0 < (u⁻¹) ^ α := Real.rpow_pos_of_pos (inv_pos.mpr hu0) α
  have hlog : α * (-Real.log u) ≤ (u⁻¹) ^ α := by
    calc α * (-Real.log u) = α * Real.log u⁻¹ := by rw [Real.log_inv]
      _ = Real.log ((u⁻¹) ^ α) := (Real.log_rpow (inv_pos.mpr hu0) α).symm
      _ ≤ (u⁻¹) ^ α - 1 := Real.log_le_sub_one_of_pos hinv_pos
      _ ≤ (u⁻¹) ^ α := by linarith
  have hmul : α * (u ^ α * (-Real.log u)) ≤ u ^ α * (u⁻¹) ^ α := by
    calc α * (u ^ α * (-Real.log u)) = u ^ α * (α * (-Real.log u)) := by ring
      _ ≤ u ^ α * (u⁻¹) ^ α := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hu0.le α)
  have hcancel : u ^ α * (u⁻¹) ^ α = 1 := by
    rw [← Real.mul_rpow hu0.le (inv_pos.mpr hu0).le, mul_inv_cancel₀ hu0.ne', Real.one_rpow]
  rw [hcancel, ← mul_inv_cancel₀ hα.ne'] at hmul
  exact le_of_mul_le_mul_left hmul hα

private lemma rpow_mul_neg_log_sq_le {u α : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hα : 0 < α) :
    u ^ α * (-Real.log u) ^ 2 ≤ (2 / α) ^ 2 := by
  have hlog_nn : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu0.le hu1)
  have h1 : u ^ (α / 2) * (-Real.log u) ≤ (α / 2)⁻¹ :=
    rpow_mul_neg_log_le hu0 (half_pos hα)
  have h2 : (u ^ (α / 2) * (-Real.log u)) ^ 2 ≤ ((α / 2)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hu0.le _) hlog_nn) h1 2
  have hpow : (u ^ (α / 2)) ^ 2 = u ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    congr 1
    ring
  rw [mul_pow, hpow, inv_div] at h2
  exact h2

private lemma tsum_int_split_zero_local {f : ℤ → ℝ} (hf : Summable f) :
    ∑' m : ℤ, f m = f 0 + ∑' m : ℤ, (if m = 0 then (0 : ℝ) else f m) := by
  have h0 : Summable fun m : ℤ ↦ if m = 0 then f 0 else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ite_eq_right (by simpa using hm)
  have h1 : Summable fun m : ℤ ↦ if m = 0 then (0 : ℝ) else f m := by
    have heq : (fun m : ℤ ↦ if m = 0 then (0 : ℝ) else f m) =
        fun m ↦ f m - (if m = 0 then f 0 else 0) := funext fun m ↦ by
      split_ifs with hm <;> simp [hm]
    rw [heq]
    exact hf.sub h0
  have hsplit : (fun m : ℤ ↦ f m) =
      fun m ↦ (if m = 0 then f 0 else 0) + (if m = 0 then (0 : ℝ) else f m) :=
    funext fun m ↦ by split_ifs with hm <;> simp [hm]
  conv_lhs => rw [hsplit]
  rw [h0.tsum_add h1, tsum_ite_eq]

private lemma tsum_int_nonzero_split_le {f a b : ℤ → ℝ} (hf : Summable f) (hf_nn : ∀ m, 0 ≤ f m)
    (ha : Summable fun m ↦ if m = 0 then (0 : ℝ) else a m)
    (hb : Summable fun m ↦ if m = 0 then (0 : ℝ) else b m)
    {c₁ c₂ A B : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hA : (∑' m, if m = 0 then (0 : ℝ) else a m) ≤ A)
    (hB : (∑' m, if m = 0 then (0 : ℝ) else b m) ≤ B)
    (hpt : ∀ m, m ≠ 0 → f m ≤ c₁ * a m + c₂ * b m) :
    ∑' m : ℤ, f m ≤ f 0 + c₁ * A + c₂ * B := by
  rw [tsum_int_split_zero_local hf]
  have hf_ne : Summable fun m : ℤ ↦ if m = 0 then (0 : ℝ) else f m :=
    hf.of_nonneg_of_le (fun m ↦ by split_ifs <;> first | exact le_rfl | exact hf_nn m)
      (fun m ↦ by split_ifs <;> first | exact le_rfl | exact hf_nn m)
  have hle : (∑' m : ℤ, if m = 0 then (0 : ℝ) else f m) ≤ c₁ * A + c₂ * B := by
    calc (∑' m : ℤ, if m = 0 then (0 : ℝ) else f m)
        ≤ ∑' m : ℤ, (c₁ * (if m = 0 then (0 : ℝ) else a m) +
            c₂ * (if m = 0 then (0 : ℝ) else b m)) :=
          hf_ne.tsum_le_tsum (fun m ↦ by
            by_cases hm : m = 0
            · simp [hm]
            · simp only [hm, ↓reduceIte]; exact hpt m hm) ((ha.mul_left c₁).add (hb.mul_left c₂))
      _ = c₁ * (∑' m, if m = 0 then (0 : ℝ) else a m) +
            c₂ * (∑' m, if m = 0 then (0 : ℝ) else b m) := by
          rw [(ha.mul_left c₁).tsum_add (hb.mul_left c₂), tsum_mul_left, tsum_mul_left]
      _ ≤ c₁ * A + c₂ * B :=
          add_le_add (mul_le_mul_of_nonneg_left hA hc₁) (mul_le_mul_of_nonneg_left hB hc₂)
  linarith

/-- Univariate normalized Fourier-mode probability `P_j(m) := w_j(m) / Z_j(1)`. -/
noncomputable def prodProb (w : ℕ → ℤ → ℝ) (j : ℕ) (m : ℤ) : ℝ :=
  w j m / prodFactor w j 1

/-- Definitional unfolding of `prodProb`. -/
theorem prodProb_def (w : ℕ → ℤ → ℝ) (j : ℕ) (m : ℤ) :
    prodProb w j m = w j m / prodFactor w j 1 := by rfl

/-- Univariate log-probability random variable `X_j(m) := -Real.log (prodProb w j m)`. -/
noncomputable def prodEntRV (w : ℕ → ℤ → ℝ) (j : ℕ) (m : ℤ) : ℝ :=
  -Real.log (prodProb w j m)

/-- Definitional unfolding of `prodEntRV`. -/
theorem prodEntRV_def (w : ℕ → ℤ → ℝ) (j : ℕ) (m : ℤ) :
    prodEntRV w j m = -Real.log (prodProb w j m) := by rfl

private lemma summable_and_tsum_prod_abs (d : ℕ) (f : Fin d → ℤ → ℝ)
    (hf : ∀ j : Fin d, Summable fun m : ℤ ↦ |f j m|) :
    (Summable fun h : Fin d → ℤ ↦ |∏ j : Fin d, f j (h j)|) ∧
      (Summable fun h : Fin d → ℤ ↦ ∏ j : Fin d, f j (h j)) ∧
      ∑' h : Fin d → ℤ, (∏ j : Fin d, f j (h j)) = ∏ j : Fin d, ∑' m : ℤ, f j m := by
  induction d with
  | zero =>
    refine ⟨Summable.of_finite, Summable.of_finite, ?_⟩
    rw [tsum_fintype]
    simp
  | succ d ih =>
    let f' : Fin d → ℤ → ℝ := fun j m ↦ f j.succ m
    obtain ⟨ih_abs, ih_sum, ih_tsum⟩ := ih f' fun j ↦ hf j.succ
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
      Fin.consEquiv fun _ : Fin (d + 1) ↦ ℤ
    have hfactor : ∀ p : ℤ × (Fin d → ℤ),
        (∏ j : Fin (d + 1), f j (e p j)) = f 0 p.1 * ∏ j : Fin d, f' j (p.2 j) := by
      intro ⟨m, h'⟩
      rw [Fin.prod_univ_succ]
      simp [e, f']
    have hfactor_abs : ∀ p : ℤ × (Fin d → ℤ),
        |∏ j : Fin (d + 1), f j (e p j)| = |f 0 p.1| * |∏ j : Fin d, f' j (p.2 j)| := by
      intro p
      rw [hfactor p, abs_mul]
    have hprod_abs : Summable fun p : ℤ × (Fin d → ℤ) ↦
        |f 0 p.1| * |∏ j : Fin d, f' j (p.2 j)| :=
      Summable.mul_of_nonneg (hf 0) ih_abs (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    have hprod_sum : Summable fun p : ℤ × (Fin d → ℤ) ↦
        f 0 p.1 * ∏ j : Fin d, f' j (p.2 j) := by
      have habs_eq : (fun p : ℤ × (Fin d → ℤ) ↦ |f 0 p.1 * ∏ j : Fin d, f' j (p.2 j)|) =
          fun p ↦ |f 0 p.1| * |∏ j : Fin d, f' j (p.2 j)| := funext fun p ↦ abs_mul _ _
      exact (habs_eq ▸ hprod_abs).of_abs
    have hsum_abs_succ : Summable fun h : Fin (d + 1) → ℤ ↦ |∏ j : Fin (d + 1), f j (h j)| :=
      e.summable_iff.mp (hprod_abs.congr fun p ↦ (hfactor_abs p).symm)
    have hsum_succ : Summable fun h : Fin (d + 1) → ℤ ↦ ∏ j : Fin (d + 1), f j (h j) :=
      hsum_abs_succ.of_abs
    refine ⟨hsum_abs_succ, hsum_succ, ?_⟩
    rw [← e.tsum_eq, tsum_congr hfactor,
      ← ((hf 0).of_abs).tsum_mul_tsum ih_sum hprod_sum, ih_tsum, Fin.prod_univ_succ]

private lemma prodProb_nonzero_split {w : ℕ → ℤ → ℝ} {g : ℕ → ℝ} {τ₀ : ℝ}
    (hg_pos : ∀ j, 0 < g j) (hw_pos : ∀ j m, 0 < w j m)
    (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j)
    {j : ℕ} (hZ_pos : 0 < prodFactor w j 1) (hZ_gt1 : 1 < prodFactor w j 1)
    {L₀ : ℝ} (hlogZg_le : Real.log (prodFactor w j 1 / g j) ≤ L₀ * logPlus (g j)⁻¹)
    {m : ℤ} (hm : m ≠ 0) :
    let q := w j m / g j
    0 < q ∧ q ≤ 1 ∧ prodProb w j m ≤ g j * q ∧
      prodEntRV w j m ≤ L₀ * logPlus (g j)⁻¹ + (-Real.log q) ∧
      g j * q = w j m ∧ g j * q ^ τ₀ = g j ^ (1 - τ₀) * w j m ^ τ₀ := by
  let q : ℝ := w j m / g j
  have hq_pos : 0 < q := div_pos (hw_pos j m) (hg_pos j)
  have hq_le1 : q ≤ 1 := (div_le_one (hg_pos j)).mpr (hw_le j m hm)
  have hP_eq : prodProb w j m = (g j / prodFactor w j 1) * q := by
    rw [prodProb_def]
    dsimp [q]
    field_simp [(hg_pos j).ne', hZ_pos.ne']
  have hX_eq : prodEntRV w j m = Real.log (prodFactor w j 1 / g j) + (-Real.log q) := by
    rw [prodEntRV_def, hP_eq, Real.log_mul (div_pos (hg_pos j) hZ_pos).ne' hq_pos.ne', neg_add]
    congr 1
    rw [← Real.log_inv, inv_div]
  have hP_le : prodProb w j m ≤ g j * q := by
    rw [hP_eq]
    exact mul_le_mul_of_nonneg_right (div_le_self (hg_pos j).le hZ_gt1.le) hq_pos.le
  have hgq : g j * q = w j m := mul_div_cancel₀ _ (hg_pos j).ne'
  have hgqτ : g j * q ^ τ₀ = g j ^ (1 - τ₀) * w j m ^ τ₀ := by
    dsimp [q]
    rw [Real.div_rpow (hw_pos j m).le (hg_pos j).le]
    have hg_split : g j = g j ^ (1 - τ₀) * g j ^ τ₀ := by
      rw [← Real.rpow_add (hg_pos j), sub_add_cancel, Real.rpow_one]
    conv_lhs => lhs; rw [hg_split]
    field_simp [(Real.rpow_pos_of_pos (hg_pos j) τ₀).ne']
  exact ⟨hq_pos, hq_le1, hP_le, by linarith, hgq, hgqτ⟩

/-- Single-coordinate probability, entropy, and second-moment bounds for univariate factors
`prodProb w j` and `prodEntRV w j`. -/
theorem prodProb_coord_props (w : ℕ → ℤ → ℝ) (g : ℕ → ℝ) (τ₀ C₀ : ℝ)
    (hg0 : g 0 ≤ 1) (hg_anti : Antitone g) (hg_pos : ∀ j, 0 < g j)
    (hw_pos : ∀ j m, 0 < w j m) (hw0 : ∀ j, w j 0 = 1) (hw1 : ∀ j, w j 1 = g j)
    (hwm1 : ∀ j, w j (-1) = g j) (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j)
    (hτ0 : 0 < τ₀) (hτ1 : τ₀ < 1)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀) :
    let c₁ : ℝ := 2 / (3 * (1 + C₀))
    let L₀ : ℝ := Real.log (1 + C₀) + 1
    let C₁ : ℝ := C₀ * (1 + L₀ + (1 - τ₀)⁻¹)
    let C₂ : ℝ := C₀ ^ 2 + 2 * C₀ * (L₀ ^ 2 + (2 / (1 - τ₀)) ^ 2)
    0 < c₁ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 2 ≤ C₀ ∧
      ∀ j : ℕ,
        (∀ m : ℤ, 0 < prodProb w j m ∧ prodProb w j m < 1 ∧ 0 < prodEntRV w j m) ∧
        1 + 2 * g j ≤ prodFactor w j 1 ∧
        prodFactor w j 1 ≤ 1 + C₀ * g j ∧
        (Summable (prodProb w j) ∧ ∑' m : ℤ, prodProb w j m = 1) ∧
        Summable (fun m : ℤ ↦ prodProb w j m * prodEntRV w j m) ∧
        Summable (fun m : ℤ ↦ prodProb w j m * prodEntRV w j m ^ 2) ∧
        c₁ * g j * logPlus (g j)⁻¹ ≤ ∑' m : ℤ, prodProb w j m * prodEntRV w j m ∧
        ∑' m : ℤ, prodProb w j m * prodEntRV w j m ≤ C₁ * g j * logPlus (g j)⁻¹ ∧
        ∑' m : ℤ, prodProb w j m * prodEntRV w j m ^ 2 ≤ C₂ * g j * logPlus (g j)⁻¹ ^ 2 := by
  have hw_nn : ∀ j m, 0 ≤ w j m := fun j m ↦ (hw_pos j m).le
  have hC₀_ge2 : 2 ≤ C₀ :=
    C₀_ge_two_of_tau w g τ₀ C₀ hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau
  have hC₀_pos : 0 < C₀ := by linarith
  have h1τ₀ : 0 < 1 - τ₀ := sub_pos.mpr hτ1
  have hL₀_ge1 : 1 ≤ Real.log (1 + C₀) + 1 := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + C₀)]
  let c₁ : ℝ := 2 / (3 * (1 + C₀))
  let L₀ : ℝ := Real.log (1 + C₀) + 1
  let C₁ : ℝ := C₀ * (1 + L₀ + (1 - τ₀)⁻¹)
  let C₂ : ℝ := C₀ ^ 2 + 2 * C₀ * (L₀ ^ 2 + (2 / (1 - τ₀)) ^ 2)
  have hc₁_pos : 0 < c₁ := by positivity
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨hc₁_pos, hC₁_pos, hC₂_pos, hC₀_ge2, fun j ↦ ?_⟩
  have hg_le1 : g j ≤ 1 := (hg_anti (Nat.zero_le j)).trans hg0
  have hZ_ge : 1 + 2 * g j ≤ prodFactor w j 1 := by
    simpa only [Real.rpow_one] using
      prodFactor_ge hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau hτ1.le j
  have hZ_le : prodFactor w j 1 ≤ 1 + C₀ * g j := by
    simpa only [Real.rpow_one] using
      prodFactor_le hg_pos hw_nn hw0 hw_le hτ0 hw_tau hτ1.le j
  have hZ_pos : 0 < prodFactor w j 1 := by linarith [hg_pos j]
  have hZ_gt1 : 1 < prodFactor w j 1 := by linarith [hg_pos j]
  have hZ_le_C₀ : prodFactor w j 1 ≤ 1 + C₀ := by nlinarith
  have hsum_w : Summable fun m : ℤ ↦ w j m := by
    simpa only [Real.rpow_one] using
      (prodFactor_summable hg_pos hw_nn hw0 hw_le hτ0 hw_tau hτ1.le j).1
  have htail_w : (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m) ≤ C₀ * g j := by
    simpa only [Real.rpow_one] using
      (prodFactor_summable hg_pos hw_nn hw0 hw_le hτ0 hw_tau hτ1.le j).2
  have hsum_w_ne : Summable fun m : ℤ ↦ if m = 0 then (0 : ℝ) else w j m :=
    hsum_w.of_nonneg_of_le (fun m ↦ by split_ifs <;> simp [hw_nn j m])
      (fun m ↦ by split_ifs <;> simp [hw_nn j m])
  have hsum_wτ_ne : Summable fun m : ℤ ↦ if m = 0 then (0 : ℝ) else w j m ^ τ₀ :=
    (hw_tau j).1.of_nonneg_of_le
      (fun m ↦ by split_ifs <;> simp [Real.rpow_nonneg (hw_nn j m) τ₀])
      (fun m ↦ by split_ifs <;> simp [Real.rpow_nonneg (hw_nn j m) τ₀])
  have hP_bounds : ∀ m : ℤ,
      0 < prodProb w j m ∧ prodProb w j m < 1 ∧ 0 < prodEntRV w j m := fun m ↦ by
    have hwm_le1 : w j m ≤ 1 := by
      by_cases hm : m = 0
      · simp [hm, hw0 j]
      · exact (hw_le j m hm).trans hg_le1
    have hP_pos : 0 < prodProb w j m := div_pos (hw_pos j m) hZ_pos
    have hP_lt1 : prodProb w j m < 1 := (div_lt_one hZ_pos).mpr (lt_of_le_of_lt hwm_le1 hZ_gt1)
    exact ⟨hP_pos, hP_lt1, neg_pos.mpr (Real.log_neg hP_pos hP_lt1)⟩
  have hP_sum : Summable (prodProb w j) := hsum_w.div_const (prodFactor w j 1)
  have hP_tsum : ∑' m : ℤ, prodProb w j m = 1 := by
    have hZ_eq : prodFactor w j 1 = ∑' m : ℤ, w j m := by
      rw [prodFactor_def]; simp only [Real.rpow_one]
    rw [show prodProb w j = fun m ↦ w j m / prodFactor w j 1 from funext (prodProb_def w j),
      tsum_div_const, ← hZ_eq, div_self hZ_pos.ne']
  have hlogZg_le : Real.log (prodFactor w j 1 / g j) ≤ L₀ * logPlus (g j)⁻¹ := by
    have hdiv_le : prodFactor w j 1 / g j ≤ (1 + C₀) * (g j)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hZ_le_C₀ (inv_nonneg.mpr (hg_pos j).le)
    have h1 : Real.log (prodFactor w j 1 / g j) ≤ Real.log (1 + C₀) + Real.log (g j)⁻¹ :=
      (Real.log_le_log (div_pos hZ_pos (hg_pos j)) hdiv_le).trans_eq
        (Real.log_mul (by linarith) (inv_pos.mpr (hg_pos j)).ne')
    have hlp1 := one_le_logPlus (g j)⁻¹
    have hlp2 := log_le_logPlus (g j)⁻¹
    have hlogC : 0 ≤ Real.log (1 + C₀) := Real.log_nonneg (by linarith)
    calc Real.log (prodFactor w j 1 / g j)
        ≤ Real.log (1 + C₀) + Real.log (g j)⁻¹ := h1
      _ ≤ Real.log (1 + C₀) * logPlus (g j)⁻¹ + 1 * logPlus (g j)⁻¹ :=
          add_le_add (le_mul_of_one_le_right hlogC hlp1) (by linarith)
      _ = L₀ * logPlus (g j)⁻¹ := by dsimp [L₀]; ring
  have hlogZ_le : Real.log (prodFactor w j 1) ≤ C₀ * g j :=
    (Real.log_le_sub_one_of_pos hZ_pos).trans (by linarith)
  have hX0_eq : prodEntRV w j 0 = Real.log (prodFactor w j 1) := by
    rw [prodEntRV_def, prodProb_def, hw0 j, one_div, Real.log_inv, neg_neg]
  have hPX_0_le : prodProb w j 0 * prodEntRV w j 0 ≤ C₀ * g j * logPlus (g j)⁻¹ :=
    calc prodProb w j 0 * prodEntRV w j 0
        ≤ 1 * prodEntRV w j 0 :=
          mul_le_mul_of_nonneg_right (hP_bounds 0).2.1.le (hP_bounds 0).2.2.le
      _ = Real.log (prodFactor w j 1) := by rw [one_mul, hX0_eq]
      _ ≤ C₀ * g j := hlogZ_le
      _ ≤ C₀ * g j * logPlus (g j)⁻¹ :=
          le_mul_of_one_le_right (mul_nonneg hC₀_pos.le (hg_pos j).le) (one_le_logPlus _)
  have hPX2_0_le : prodProb w j 0 * prodEntRV w j 0 ^ 2 ≤
      C₀ ^ 2 * g j * logPlus (g j)⁻¹ ^ 2 := by
    have hlp2_ge1 : 1 ≤ logPlus (g j)⁻¹ ^ 2 := by nlinarith [one_le_logPlus (g j)⁻¹]
    calc prodProb w j 0 * prodEntRV w j 0 ^ 2
        ≤ 1 * (C₀ * g j) ^ 2 :=
          mul_le_mul (hP_bounds 0).2.1.le
            (pow_le_pow_left₀ (hP_bounds 0).2.2.le (hX0_eq ▸ hlogZ_le) 2)
            (sq_nonneg _) zero_le_one
      _ = C₀ ^ 2 * g j * g j := by ring
      _ ≤ C₀ ^ 2 * g j * 1 :=
          mul_le_mul_of_nonneg_left hg_le1 (mul_nonneg (sq_nonneg C₀) (hg_pos j).le)
      _ ≤ C₀ ^ 2 * g j * logPlus (g j)⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left hlp2_ge1 (mul_nonneg (sq_nonneg C₀) (hg_pos j).le)
  have hpt_PX : ∀ m : ℤ, m ≠ 0 → prodProb w j m * prodEntRV w j m ≤
      L₀ * logPlus (g j)⁻¹ * w j m + (1 - τ₀)⁻¹ * g j ^ (1 - τ₀) * w j m ^ τ₀ := fun m hm ↦ by
    obtain ⟨hq_pos, _, hP_le, hX_le, hgq, hgqτ⟩ :=
      prodProb_nonzero_split (τ₀ := τ₀) hg_pos hw_pos hw_le hZ_pos hZ_gt1 hlogZg_le hm
    set q := w j m / g j
    have hq_split : q = q ^ τ₀ * q ^ (1 - τ₀) := by
      rw [← Real.rpow_add hq_pos, add_sub_cancel, Real.rpow_one]
    have hmul := mul_le_mul hP_le hX_le (hP_bounds m).2.2.le (mul_nonneg (hg_pos j).le hq_pos.le)
    rw [show (g j * q) * (L₀ * logPlus (g j)⁻¹ + (-Real.log q)) =
        L₀ * logPlus (g j)⁻¹ * (g j * q) + (g j * q ^ τ₀) * (q ^ (1 - τ₀) * (-Real.log q)) by
      conv_lhs => rw [mul_add]; arg 2; lhs; rhs; rw [hq_split]
      ring, hgq, hgqτ] at hmul
    exact hmul.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (rpow_mul_neg_log_le hq_pos h1τ₀)
      (mul_nonneg (Real.rpow_nonneg (hg_pos j).le _)
        (Real.rpow_nonneg (hw_pos j m).le _))) |>.trans_eq (by ring))
  have hpt_PX2 : ∀ m : ℤ, m ≠ 0 → prodProb w j m * prodEntRV w j m ^ 2 ≤
      2 * L₀ ^ 2 * logPlus (g j)⁻¹ ^ 2 * w j m +
        2 * (2 / (1 - τ₀)) ^ 2 * g j ^ (1 - τ₀) * w j m ^ τ₀ := fun m hm ↦ by
    obtain ⟨hq_pos, hq_le1, hP_le, hX_le, hgq, hgqτ⟩ :=
      prodProb_nonzero_split (τ₀ := τ₀) hg_pos hw_pos hw_le hZ_pos hZ_gt1 hlogZg_le hm
    set q := w j m / g j
    have hX_sq : prodEntRV w j m ^ 2 ≤
        2 * (L₀ * logPlus (g j)⁻¹) ^ 2 + 2 * (-Real.log q) ^ 2 :=
      (pow_le_pow_left₀ (hP_bounds m).2.2.le hX_le 2).trans
        (by nlinarith [sq_nonneg (L₀ * logPlus (g j)⁻¹ - (-Real.log q))])
    have hq_split : q = q ^ τ₀ * q ^ (1 - τ₀) := by
      rw [← Real.rpow_add hq_pos, add_sub_cancel, Real.rpow_one]
    have hmul := mul_le_mul hP_le hX_sq (sq_nonneg _) (mul_nonneg (hg_pos j).le hq_pos.le)
    rw [show (g j * q) * (2 * (L₀ * logPlus (g j)⁻¹) ^ 2 + 2 * (-Real.log q) ^ 2) =
        2 * L₀ ^ 2 * logPlus (g j)⁻¹ ^ 2 * (g j * q) +
          2 * (g j * q ^ τ₀) * (q ^ (1 - τ₀) * (-Real.log q) ^ 2) by
      conv_lhs => rw [mul_add]; arg 2; lhs; rhs; rw [hq_split]
      ring, hgq, hgqτ] at hmul
    exact hmul.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (rpow_mul_neg_log_sq_le hq_pos hq_le1 h1τ₀) (mul_nonneg zero_le_two (mul_nonneg
        (Real.rpow_nonneg (hg_pos j).le _) (Real.rpow_nonneg (hw_pos j m).le _)))) |>.trans_eq
      (by ring))
  have hsum_zero : ∀ c : ℝ, Summable fun m : ℤ ↦ if m = 0 then c else 0 := fun _ ↦
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ite_eq_right (by simpa using hm)
  have hsum_PX : Summable fun m : ℤ ↦ prodProb w j m * prodEntRV w j m := by
    refine (((hsum_zero (C₀ * g j * logPlus (g j)⁻¹)).add
      (hsum_w_ne.mul_left (L₀ * logPlus (g j)⁻¹))).add
      (hsum_wτ_ne.mul_left ((1 - τ₀)⁻¹ * g j ^ (1 - τ₀)))).of_nonneg_of_le
      (fun m ↦ mul_nonneg (hP_bounds m).1.le (hP_bounds m).2.2.le) fun m ↦ ?_
    by_cases hm : m = 0
    · subst hm; simp [hPX_0_le]
    · simp only [hm, ↓reduceIte, zero_add]; exact hpt_PX m hm
  have hsum_PX2 : Summable fun m : ℤ ↦ prodProb w j m * prodEntRV w j m ^ 2 := by
    refine (((hsum_zero (C₀ ^ 2 * g j * logPlus (g j)⁻¹ ^ 2)).add
      (hsum_w_ne.mul_left (2 * L₀ ^ 2 * logPlus (g j)⁻¹ ^ 2))).add
      (hsum_wτ_ne.mul_left (2 * (2 / (1 - τ₀)) ^ 2 * g j ^ (1 - τ₀)))).of_nonneg_of_le
      (fun m ↦ mul_nonneg (hP_bounds m).1.le (sq_nonneg _)) fun m ↦ ?_
    by_cases hm : m = 0
    · subst hm; simp [hPX2_0_le]
    · simp only [hm, ↓reduceIte, zero_add]; exact hpt_PX2 m hm
  have hlow : c₁ * g j * logPlus (g j)⁻¹ ≤ ∑' m : ℤ, prodProb w j m * prodEntRV w j m := by
    let s01 : Finset ℤ := {0, 1}
    have h01 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
    have hs : ∑ m ∈ s01, prodProb w j m * prodEntRV w j m ≤
        ∑' m : ℤ, prodProb w j m * prodEntRV w j m :=
      hsum_PX.sum_le_tsum s01 fun m _ ↦ mul_nonneg (hP_bounds m).1.le (hP_bounds m).2.2.le
    rw [Finset.sum_insert h01, Finset.sum_singleton] at hs
    have hterm0 : c₁ * g j ≤ prodProb w j 0 * prodEntRV w j 0 := by
      have hP0_ge : (1 + C₀)⁻¹ ≤ prodProb w j 0 := by
        rw [prodProb_def, hw0 j, one_div]
        exact inv_anti₀ hZ_pos hZ_le_C₀
      have hX0_ge : (2 / 3) * g j ≤ prodEntRV w j 0 := by
        have h12 : (2 * g j) / (1 + 2 * g j) ≤ Real.log (1 + 2 * g j) := by
          have hlog_inv := Real.log_le_sub_one_of_pos
            (inv_pos.mpr (by linarith [hg_pos j] : 0 < 1 + 2 * g j))
          rw [Real.log_inv] at hlog_inv
          have hsub : 1 - (1 + 2 * g j)⁻¹ = (2 * g j) / (1 + 2 * g j) := by
            field_simp [show 1 + 2 * g j ≠ 0 by linarith [hg_pos j]]; ring
          linarith
        have h23 : (2 / 3) * g j ≤ (2 * g j) / (1 + 2 * g j) := by
          rw [show (2 / 3) * g j = (2 * g j) / 3 by ring]
          exact div_le_div_of_nonneg_left (by linarith [hg_pos j])
            (by linarith [hg_pos j]) (by linarith)
        rw [hX0_eq]
        exact h23.trans (h12.trans (Real.log_le_log (by linarith [hg_pos j]) hZ_ge))
      have hc₁_eq : c₁ * g j = (1 + C₀)⁻¹ * ((2 / 3) * g j) := by
        dsimp [c₁]; field_simp [show (1 + C₀) ≠ 0 by linarith]
      rw [hc₁_eq]
      exact mul_le_mul hP0_ge hX0_ge (mul_nonneg (by norm_num) (hg_pos j).le)
        (hP_bounds 0).1.le
    have hterm1 : (1 + C₀)⁻¹ * g j * Real.log (g j)⁻¹ ≤ prodProb w j 1 * prodEntRV w j 1 := by
      have hP1_ge : (1 + C₀)⁻¹ * g j ≤ prodProb w j 1 := by
        rw [prodProb_def, hw1 j, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hZ_pos hZ_le_C₀) (hg_pos j).le
      have hX1_ge : Real.log (g j)⁻¹ ≤ prodEntRV w j 1 := by
        rw [prodEntRV_def, prodProb_def, hw1 j, ← Real.log_inv, inv_div]
        exact Real.log_le_log (inv_pos.mpr (hg_pos j))
          ((inv_eq_one_div (g j)).symm ▸ div_le_div_of_nonneg_right hZ_gt1.le (hg_pos j).le)
      have hlog_nn : 0 ≤ Real.log (g j)⁻¹ :=
        Real.log_nonneg ((one_le_inv₀ (hg_pos j)).mpr hg_le1)
      exact (mul_le_mul_of_nonneg_right hP1_ge hlog_nn).trans
        (mul_le_mul_of_nonneg_left hX1_ge (hP_bounds 1).1.le)
    have hc₁_le : c₁ ≤ (1 + C₀)⁻¹ := by
      dsimp [c₁]
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hmax : c₁ * g j * logPlus (g j)⁻¹ ≤
        c₁ * g j + (1 + C₀)⁻¹ * g j * Real.log (g j)⁻¹ := by
      rw [logPlus_def]
      rcases max_cases (1 : ℝ) (Real.log (g j)⁻¹) with ⟨hmax1, _⟩ | ⟨hmax2, _⟩
      · rw [hmax1, mul_one]
        have hnn : 0 ≤ (1 + C₀)⁻¹ * g j * Real.log (g j)⁻¹ :=
          mul_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (hg_pos j).le)
            (Real.log_nonneg ((one_le_inv₀ (hg_pos j)).mpr hg_le1))
        linarith
      · rw [hmax2]
        have h1 : c₁ * g j * Real.log (g j)⁻¹ ≤ (1 + C₀)⁻¹ * g j * Real.log (g j)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₁_le (hg_pos j).le)
            (Real.log_nonneg ((one_le_inv₀ (hg_pos j)).mpr hg_le1))
        linarith [mul_pos hc₁_pos (hg_pos j)]
    exact hmax.trans ((add_le_add hterm0 hterm1).trans hs)
  have hg_τ : g j ^ (1 - τ₀) * (C₀ * g j ^ τ₀) = C₀ * g j := by
    calc g j ^ (1 - τ₀) * (C₀ * g j ^ τ₀) = C₀ * (g j ^ (1 - τ₀) * g j ^ τ₀) := by ring
      _ = C₀ * g j := by rw [← Real.rpow_add (hg_pos j), sub_add_cancel, Real.rpow_one]
  have hupp1 : ∑' m : ℤ, prodProb w j m * prodEntRV w j m ≤ C₁ * g j * logPlus (g j)⁻¹ := by
    have hsplit1 := tsum_int_nonzero_split_le hsum_PX
      (fun m ↦ mul_nonneg (hP_bounds m).1.le (hP_bounds m).2.2.le)
      hsum_w_ne hsum_wτ_ne (mul_nonneg (by linarith) (logPlus_pos _).le)
      (mul_nonneg (inv_nonneg.mpr h1τ₀.le) (Real.rpow_nonneg (hg_pos j).le _))
      htail_w (hw_tau j).2 hpt_PX
    have h1_le : (1 - τ₀)⁻¹ * C₀ * g j ≤ (1 - τ₀)⁻¹ * C₀ * g j * logPlus (g j)⁻¹ :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg (inv_nonneg.mpr h1τ₀.le) hC₀_pos.le)
        (hg_pos j).le) (one_le_logPlus _)
    have hC1_eq : C₁ * g j * logPlus (g j)⁻¹ =
        C₀ * g j * logPlus (g j)⁻¹ + L₀ * logPlus (g j)⁻¹ * (C₀ * g j) +
          (1 - τ₀)⁻¹ * C₀ * g j * logPlus (g j)⁻¹ := by dsimp [C₁]; ring
    rw [mul_assoc (1 - τ₀)⁻¹ _ _, hg_τ] at hsplit1
    linarith
  have hupp2 :
      ∑' m : ℤ, prodProb w j m * prodEntRV w j m ^ 2 ≤ C₂ * g j * logPlus (g j)⁻¹ ^ 2 := by
    have hsplit2 := tsum_int_nonzero_split_le hsum_PX2
      (fun m ↦ mul_nonneg (hP_bounds m).1.le (sq_nonneg _))
      hsum_w_ne hsum_wτ_ne
      (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg L₀)) (sq_nonneg _))
      (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Real.rpow_nonneg (hg_pos j).le _))
      htail_w (hw_tau j).2 hpt_PX2
    have hlp2_ge1 : 1 ≤ logPlus (g j)⁻¹ ^ 2 := by nlinarith [one_le_logPlus (g j)⁻¹]
    have h2_le : 2 * (2 / (1 - τ₀)) ^ 2 * C₀ * g j ≤
        2 * (2 / (1 - τ₀)) ^ 2 * C₀ * g j * logPlus (g j)⁻¹ ^ 2 :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
        hC₀_pos.le) (hg_pos j).le) hlp2_ge1
    have hC2_eq : C₂ * g j * logPlus (g j)⁻¹ ^ 2 =
        C₀ ^ 2 * g j * logPlus (g j)⁻¹ ^ 2 + 2 * L₀ ^ 2 * logPlus (g j)⁻¹ ^ 2 * (C₀ * g j) +
          2 * (2 / (1 - τ₀)) ^ 2 * C₀ * g j * logPlus (g j)⁻¹ ^ 2 := by dsimp [C₂]; ring
    rw [mul_assoc (2 * (2 / (1 - τ₀)) ^ 2) _ _, hg_τ] at hsplit2
    linarith
  exact ⟨hP_bounds, hZ_ge, hZ_le, ⟨hP_sum, hP_tsum⟩, hsum_PX, hsum_PX2, hlow, hupp1, hupp2⟩

/-- **Khartov-type entropy lower bound** for product-weight periodic spaces: there exist
constants `K_lo, c_ent, C_ent > 0` (independent of `d`) such that for all `d ≥ 1`, either
`∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ ≤ K_lo * logPlus d`, or
`c_ent * (∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹) - C_ent ≤ log (prodWorstAll ω nor d (1/2))`. -/
theorem product_entropy_lower_bound (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [hω_pos : ∀ d, Fact (∀ h, 0 < ω d h ^ 2)]
    [hω_sum : ∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (w : ℕ → ℤ → ℝ) (g : ℕ → ℝ) (τ₀ C₀ : ℝ)
    (hg0 : g 0 ≤ 1) (hg_anti : Antitone g) (hg_pos : ∀ j, 0 < g j)
    (hw_nn : ∀ j m, 0 ≤ w j m) (hw0 : ∀ j, w j 0 = 1) (hw1 : ∀ j, w j 1 = g j)
    (hwm1 : ∀ j, w j (-1) = g j) (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j)
    (hτ0 : 0 < τ₀) (hτ1 : τ₀ < 1)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j)) :
    ∃ K_lo c_ent C_ent : ℝ, 0 < K_lo ∧ 0 < c_ent ∧ 0 < C_ent ∧
      ∀ d : ℕ, 1 ≤ d →
        ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ ≤ K_lo * logPlus (d : ℝ) ∨
          c_ent * (∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹) - C_ent ≤
            Real.log (prodWorstAll ω ErrorCriterion.nor d (1 / 2) : ℝ) := by
  classical
  have hw_pos : ∀ j m, 0 < w j m := w_pos_of_prod ω w hw_nn hw_prod
  obtain ⟨hc₁_pos, _, hC₂_pos, _, hcoord⟩ :=
    prodProb_coord_props w g τ₀ C₀ hg0 hg_anti hg_pos hw_pos hw0 hw1 hwm1 hw_le hτ0 hτ1 hw_tau
  let c₁ : ℝ := 2 / (3 * (1 + C₀))
  let L₀ : ℝ := Real.log (1 + C₀) + 1
  let C₂ : ℝ := C₀ ^ 2 + 2 * C₀ * (L₀ ^ 2 + (2 / (1 - τ₀)) ^ 2)
  let A : ℝ := 4 * C₂ / c₁
  let K_lo : ℝ := 8 * A / c₁ + 3
  let c_ent : ℝ := c₁ / 2
  let C_ent : ℝ := 3 * c₁ / 2 + Real.log 4
  have hA_pos : 0 < A := by positivity
  have hK_lo_pos : 0 < K_lo := by positivity
  have hc_ent_pos : 0 < c_ent := by positivity
  have hC_ent_pos : 0 < C_ent :=
    add_pos (div_pos (mul_pos (by norm_num) hc₁_pos) zero_lt_two) (Real.log_pos (by norm_num))
  refine ⟨K_lo, c_ent, C_ent, hK_lo_pos, hc_ent_pos, hC_ent_pos, fun d hd ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let I : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ (d : ℝ) ^ (-4 : ℝ) ≤ g j.1)
  let μ : ℕ → ℝ := fun j ↦ ∑' m : ℤ, prodProb w j m * prodEntRV w j m
  let μ_I : ℝ := ∑ j ∈ I, μ j.1
  have hnotI_sum : ∑ j ∈ Finset.univ \ I, g j.1 * logPlus (g j.1)⁻¹ ≤ 3 := by
    have hterm : ∀ j ∈ Finset.univ \ I, g j.1 * logPlus (g j.1)⁻¹ ≤ 3 * (d : ℝ) ^ (-2 : ℝ) := by
      intro j hj
      have hj_lt : g j.1 < (d : ℝ) ^ (-4 : ℝ) := by
        simpa [I, not_le] using (Finset.mem_sdiff.mp hj).2
      have hhalf : g j.1 ^ (1 / 2 : ℝ) * logPlus (g j.1)⁻¹ ≤ 3 :=
        (rpow_mul_logPlus_inv_le (hg_pos j.1) ((hg_anti (Nat.zero_le j.1)).trans hg0)
          (by norm_num : (0 : ℝ) < 1 / 2)).trans_eq (by norm_num)
      have hhalf_le : g j.1 ^ (1 / 2 : ℝ) ≤ (d : ℝ) ^ (-2 : ℝ) :=
        (Real.rpow_le_rpow (hg_pos j.1).le hj_lt.le (by norm_num)).trans_eq
          (by rw [← Real.rpow_mul hd_pos.le]; norm_num)
      have hsplit : g j.1 * logPlus (g j.1)⁻¹ =
          g j.1 ^ (1 / 2 : ℝ) * (g j.1 ^ (1 / 2 : ℝ) * logPlus (g j.1)⁻¹) := by
        rw [← mul_assoc, ← Real.rpow_add (hg_pos j.1)]; norm_num
      rw [hsplit]
      exact (mul_le_mul hhalf_le hhalf (mul_nonneg (Real.rpow_nonneg (hg_pos j.1).le _)
        (logPlus_pos _).le) (Real.rpow_nonneg hd_pos.le _)).trans_eq (mul_comm _ 3)
    have hcard : ((Finset.univ \ I).card : ℝ) ≤ (d : ℝ) := by
      simpa using (Nat.cast_le.mpr (Finset.card_le_univ (Finset.univ \ I)) :
        ((Finset.univ \ I).card : ℝ) ≤ _)
    have hpow : (d : ℝ) * (d : ℝ) ^ (-2 : ℝ) ≤ 1 := by
      rw [show (d : ℝ) * (d : ℝ) ^ (-2 : ℝ) = (d : ℝ) ^ (-1 : ℝ) by
        conv_lhs => lhs; rw [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hd_pos]; norm_num, Real.rpow_neg hd_pos.le, Real.rpow_one]
      exact inv_le_one_of_one_le₀ hd_ge1
    calc ∑ j ∈ Finset.univ \ I, g j.1 * logPlus (g j.1)⁻¹
        ≤ ∑ _j ∈ Finset.univ \ I, 3 * (d : ℝ) ^ (-2 : ℝ) := Finset.sum_le_sum hterm
      _ = 3 * (((Finset.univ \ I).card : ℝ) * (d : ℝ) ^ (-2 : ℝ)) := by simp; ring
      _ ≤ 3 * ((d : ℝ) * (d : ℝ) ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hd_pos.le _)) (by norm_num)
      _ ≤ 3 := by linarith
  have hc₁_ne : c₁ ≠ 0 := hc₁_pos.ne'
  have hsum_all_le : ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ ≤ c₁⁻¹ * μ_I + 3 := by
    have hI_split : ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ =
        (∑ j ∈ I, g j.1 * logPlus (g j.1)⁻¹) + ∑ j ∈ Finset.univ \ I, g j.1 * logPlus (g j.1)⁻¹ :=
      (Finset.sum_sdiff (Finset.subset_univ I)).symm.trans (add_comm _ _)
    have hI_le : ∑ j ∈ I, g j.1 * logPlus (g j.1)⁻¹ ≤ c₁⁻¹ * μ_I := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : c₁ * (g j.1 * logPlus (g j.1)⁻¹) ≤ μ j.1 := by
        simpa only [mul_assoc] using (hcoord j.1).2.2.2.2.2.2.1
      rw [show g j.1 * logPlus (g j.1)⁻¹ = c₁⁻¹ * (c₁ * (g j.1 * logPlus (g j.1)⁻¹)) by
        rw [← mul_assoc, inv_mul_cancel₀ hc₁_ne, one_mul]]
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₁_pos.le)
    linarith
  by_cases hμ_small : μ_I < 8 * A * logPlus (d : ℝ)
  · left; have h1 := one_le_logPlus (d : ℝ)
    calc ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ ≤ c₁⁻¹ * μ_I + 3 := hsum_all_le
      _ ≤ c₁⁻¹ * (8 * A * logPlus (d : ℝ)) + 3 * logPlus (d : ℝ) := by
          nlinarith [inv_pos.mpr hc₁_pos]
      _ = K_lo * logPlus (d : ℝ) := by dsimp [K_lo]; ring
  · right; push Not at hμ_small
    have hμ_pos : 0 < μ_I :=
      lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hA_pos) (logPlus_pos (d : ℝ))) hμ_small
    let P : (Fin d → ℤ) → ℝ := fun h ↦ ∏ j : Fin d, prodProb w j.1 (h j)
    let S_I : (Fin d → ℤ) → ℝ := fun h ↦ ∑ j ∈ I, prodEntRV w j.1 (h j)
    let Y : ℕ → ℤ → ℝ := fun j m ↦ prodEntRV w j m - μ j
    have hP_pos : ∀ h : Fin d → ℤ, 0 < P h := fun h ↦
      Finset.prod_pos fun j _ ↦ (hcoord j.1).1 (h j) |>.1
    have hP_sum_and_tsum : Summable P ∧ ∑' h : Fin d → ℤ, P h = 1 := by
      have habs : ∀ j : Fin d, Summable fun m : ℤ ↦ |prodProb w j.1 m| := fun j ↦
        ((hcoord j.1).2.2.2.1.1).congr fun m ↦ (abs_of_nonneg ((hcoord j.1).1 m).1.le).symm
      obtain ⟨_, hsum_P, htsum_P⟩ := summable_and_tsum_prod_abs d (fun j m ↦ prodProb w j.1 m) habs
      exact ⟨hsum_P, htsum_P.trans (Finset.prod_eq_one fun j _ ↦ (hcoord j.1).2.2.2.1.2)⟩
    have hlogPlus_I : ∀ j ∈ I, logPlus (g j.1)⁻¹ ≤ 4 * logPlus (d : ℝ) := fun j hj ↦ by
      have hginv : (g j.1)⁻¹ ≤ (d : ℝ) ^ (4 : ℝ) := by
        rw [← inv_inv ((d : ℝ) ^ (4 : ℝ)), ← Real.rpow_neg hd_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hd_pos _) (Finset.mem_filter.mp hj).2
      have hlog_le : Real.log (g j.1)⁻¹ ≤ 4 * Real.log (d : ℝ) :=
        (Real.log_le_log (inv_pos.mpr (hg_pos j.1)) hginv).trans_eq (Real.log_rpow hd_pos 4)
      rw [logPlus_def]
      exact max_le (by linarith [one_le_logPlus (d : ℝ)]) (by linarith [log_le_logPlus (d : ℝ)])
    have hY_mean : ∀ j : ℕ,
        (Summable fun m : ℤ ↦ |prodProb w j m * Y j m|) ∧ ∑' m : ℤ, prodProb w j m * Y j m = 0 :=
      fun j ↦ by
      have hμ_nn : 0 ≤ μ j :=
        tsum_nonneg fun m ↦ mul_nonneg ((hcoord j).1 m).1.le ((hcoord j).1 m).2.2.le
      have hsum_abs : Summable fun m : ℤ ↦ |prodProb w j m * Y j m| := by
        refine (((hcoord j).2.2.2.2.1).add ((hcoord j).2.2.2.1.1.mul_right (μ j))).of_nonneg_of_le
          (fun _ ↦ abs_nonneg _) fun m ↦ ?_
        dsimp [Y]; rw [mul_sub, abs_sub_le_iff]
        have h1 : 0 ≤ prodProb w j m * prodEntRV w j m :=
          mul_nonneg ((hcoord j).1 m).1.le ((hcoord j).1 m).2.2.le
        have h2 : 0 ≤ prodProb w j m * μ j := mul_nonneg ((hcoord j).1 m).1.le hμ_nn
        constructor <;> linarith
      have heq : (fun m : ℤ ↦ prodProb w j m * Y j m) =
          fun m ↦ prodProb w j m * prodEntRV w j m - prodProb w j m * μ j :=
        funext fun m ↦ by dsimp [Y]; ring
      exact ⟨hsum_abs, by
        rw [heq, (hcoord j).2.2.2.2.1.tsum_sub ((hcoord j).2.2.2.1.1.mul_right (μ j)),
          tsum_mul_right, (hcoord j).2.2.2.1.2, one_mul, sub_self]⟩
    have hY2_bound : ∀ j : ℕ,
        (Summable fun m : ℤ ↦ |prodProb w j m * Y j m ^ 2|) ∧
          ∑' m : ℤ, prodProb w j m * Y j m ^ 2 ≤ C₂ * g j * logPlus (g j)⁻¹ ^ 2 := fun j ↦ by
      have hsum_Pμ := (hcoord j).2.2.2.1.1.mul_right (μ j ^ 2)
      have hsum_2μPX := (hcoord j).2.2.2.2.1.mul_left (2 * μ j)
      have heq : (fun m : ℤ ↦ prodProb w j m * Y j m ^ 2) = fun m ↦
          prodProb w j m * prodEntRV w j m ^ 2 - 2 * μ j * (prodProb w j m * prodEntRV w j m) +
            prodProb w j m * μ j ^ 2 := funext fun m ↦ by dsimp [Y]; ring
      have hsum_Y2 : Summable fun m : ℤ ↦ prodProb w j m * Y j m ^ 2 :=
        heq ▸ ((hcoord j).2.2.2.2.2.1.sub hsum_2μPX).add hsum_Pμ
      have htsum_eq : ∑' m : ℤ, prodProb w j m * Y j m ^ 2 =
          (∑' m : ℤ, prodProb w j m * prodEntRV w j m ^ 2) - μ j ^ 2 := by
        rw [heq, ((hcoord j).2.2.2.2.2.1.sub hsum_2μPX).tsum_add hsum_Pμ,
          (hcoord j).2.2.2.2.2.1.tsum_sub hsum_2μPX, tsum_mul_left, tsum_mul_right,
          (hcoord j).2.2.2.1.2, one_mul]
        change (∑' m : ℤ, prodProb w j m * prodEntRV w j m ^ 2) - 2 * μ j * μ j + μ j ^ 2 = _
        ring
      refine ⟨hsum_Y2.congr fun m ↦
        (abs_of_nonneg (mul_nonneg ((hcoord j).1 m).1.le (sq_nonneg _))).symm, ?_⟩
      rw [htsum_eq]; linarith [(hcoord j).2.2.2.2.2.2.2.2, sq_nonneg (μ j)]
    have hterm_var : ∀ i k : Fin d,
        (Summable fun h : Fin d → ℤ ↦ P h * (Y i.1 (h i) * Y k.1 (h k))) ∧
          ∑' h : Fin d → ℤ, P h * (Y i.1 (h i) * Y k.1 (h k)) =
            if i = k then ∑' m : ℤ, prodProb w i.1 m * Y i.1 m ^ 2 else 0 := fun i k ↦ by
      by_cases hik : i = k
      · subst hik
        let f : Fin d → ℤ → ℝ := fun j m ↦
          if j = i then prodProb w i.1 m * Y i.1 m ^ 2 else prodProb w j.1 m
        have hf_abs : ∀ j : Fin d, Summable fun m : ℤ ↦ |f j m| := fun j ↦ by
          dsimp [f]; split_ifs
          · exact (hY2_bound i.1).1
          · exact ((hcoord j.1).2.2.2.1.1).congr fun m ↦
              (abs_of_nonneg ((hcoord j.1).1 m).1.le).symm
        obtain ⟨_, hsum_f, htsum_f⟩ := summable_and_tsum_prod_abs d f hf_abs
        have heq : (fun h : Fin d → ℤ ↦ P h * (Y i.1 (h i) * Y i.1 (h i))) =
            fun h : Fin d → ℤ ↦ ∏ j : Fin d, f j (h j) := funext fun h ↦ by
          have hrest : (∏ j ∈ Finset.univ.erase i, prodProb w j.1 (h j)) =
              ∏ j ∈ Finset.univ.erase i, f j (h j) := Finset.prod_congr rfl fun j hj ↦ by
            dsimp only [f]
            exact (ite_eq_right_iff.mpr fun hji ↦ absurd hji (Finset.mem_erase.mp hj).1).symm
          have hfi : f i (h i) = prodProb w i.1 (h i) * Y i.1 (h i) ^ 2 := by
            dsimp only [f]; exact ite_eq_left_iff.mpr fun nh ↦ absurd rfl nh
          dsimp [P]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (h j)) (Finset.mem_univ i),
            ← hrest, hfi]; ring
        rw [heq, ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh)]
        refine ⟨hsum_f, htsum_f.trans ?_⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin d ↦ ∑' m : ℤ, f j m)
          (Finset.mem_univ i)]
        have hrest : (∏ j ∈ Finset.univ.erase i, ∑' m : ℤ, f j m) = 1 :=
          Finset.prod_eq_one fun j hj ↦ (tsum_congr fun m ↦ by
            dsimp only [f]; exact ite_eq_right_iff.mpr fun hji ↦
              absurd hji (Finset.mem_erase.mp hj).1).trans (hcoord j.1).2.2.2.1.2
        have hfi_sum : (∑' m : ℤ, f i m) = ∑' m : ℤ, prodProb w i.1 m * Y i.1 m ^ 2 :=
          tsum_congr fun m ↦ by dsimp only [f]; exact ite_eq_left_iff.mpr fun nh ↦ absurd rfl nh
        rw [hrest, hfi_sum, mul_one]
      · let f : Fin d → ℤ → ℝ := fun j m ↦ if j = i then prodProb w i.1 m * Y i.1 m
          else if j = k then prodProb w k.1 m * Y k.1 m else prodProb w j.1 m
        have hf_abs : ∀ j : Fin d, Summable fun m : ℤ ↦ |f j m| := fun j ↦ by
          dsimp [f]; split_ifs
          · exact (hY_mean i.1).1
          · exact (hY_mean k.1).1
          · exact ((hcoord j.1).2.2.2.1.1).congr fun m ↦
              (abs_of_nonneg ((hcoord j.1).1 m).1.le).symm
        obtain ⟨_, hsum_f, htsum_f⟩ := summable_and_tsum_prod_abs d f hf_abs
        have heq : (fun h : Fin d → ℤ ↦ P h * (Y i.1 (h i) * Y k.1 (h k))) =
            fun h : Fin d → ℤ ↦ ∏ j : Fin d, f j (h j) := funext fun h ↦ by
          have hk_er : k ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
          have hrest : (∏ j ∈ (Finset.univ.erase i).erase k, prodProb w j.1 (h j)) =
              ∏ j ∈ (Finset.univ.erase i).erase k, f j (h j) := Finset.prod_congr rfl fun j hj ↦ by
            have hjk := (Finset.mem_erase.mp hj).1
            have hji := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            dsimp only [f]; rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hji),
              ite_eq_right_iff.mpr (fun h' ↦ absurd h' hjk)]
          have hfi : f i (h i) = prodProb w i.1 (h i) * Y i.1 (h i) := by
            dsimp only [f]; exact ite_eq_left_iff.mpr fun nh ↦ absurd rfl nh
          have hfk : f k (h k) = prodProb w k.1 (h k) * Y k.1 (h k) := by
            dsimp only [f]; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' (Ne.symm hik),
              ite_eq_left_iff.mpr fun nh ↦ absurd rfl nh]
          dsimp [P]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) _ hk_er,
            ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (h j)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) (fun j ↦ f j (h j)) hk_er,
            ← hrest, hfi, hfk]; ring
        rw [heq, ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]
        refine ⟨hsum_f, htsum_f.trans (Finset.prod_eq_zero (Finset.mem_univ i) ?_)⟩
        exact (tsum_congr fun m ↦ by
          dsimp only [f]; exact ite_eq_left_iff.mpr fun nh ↦ absurd rfl nh).trans (hY_mean i.1).2
    have hvar_eq : (fun h : Fin d → ℤ ↦ P h * (S_I h - μ_I) ^ 2) =
        fun h ↦ ∑ i ∈ I, ∑ k ∈ I, P h * (Y i.1 (h i) * Y k.1 (h k)) := funext fun h ↦ by
      have hdiff : S_I h - μ_I = ∑ i ∈ I, Y i.1 (h i) := by
        dsimp [S_I, μ_I, Y]; rw [Finset.sum_sub_distrib]
      rw [hdiff, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hvar_sum_sq : Summable fun h : Fin d → ℤ ↦ P h * (S_I h - μ_I) ^ 2 :=
      hvar_eq ▸ summable_sum fun i _ ↦ summable_sum fun k _ ↦ (hterm_var i k).1
    have hvar_le : ∑' h : Fin d → ℤ, P h * (S_I h - μ_I) ^ 2 ≤ A * logPlus (d : ℝ) * μ_I := by
      rw [hvar_eq, Summable.tsum_finsetSum fun i _ ↦ summable_sum fun k _ ↦ (hterm_var i k).1]
      have hrow : ∀ i ∈ I, (∑' h : Fin d → ℤ, ∑ k ∈ I, P h * (Y i.1 (h i) * Y k.1 (h k))) =
          ∑' m : ℤ, prodProb w i.1 m * Y i.1 m ^ 2 := fun i hi ↦ by
        rw [Summable.tsum_finsetSum fun k _ ↦ (hterm_var i k).1,
          Finset.sum_congr rfl fun k _ ↦ (hterm_var i k).2, Finset.sum_ite_eq,
          ite_eq_left_iff.mpr fun nh ↦ absurd hi nh]
      rw [Finset.sum_congr rfl hrow]
      calc ∑ i ∈ I, ∑' m : ℤ, prodProb w i.1 m * Y i.1 m ^ 2
          ≤ ∑ i ∈ I, C₂ * g i.1 * logPlus (g i.1)⁻¹ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ (hY2_bound i.1).2
        _ ≤ ∑ i ∈ I, A * logPlus (d : ℝ) * μ i.1 := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have h1' : g i.1 * logPlus (g i.1)⁻¹ ≤ c₁⁻¹ * μ i.1 := by
              rw [show g i.1 * logPlus (g i.1)⁻¹ = c₁⁻¹ * (c₁ * (g i.1 * logPlus (g i.1)⁻¹)) by
                rw [← mul_assoc, inv_mul_cancel₀ hc₁_ne, one_mul]]
              exact mul_le_mul_of_nonneg_left
                (by simpa only [mul_assoc] using (hcoord i.1).2.2.2.2.2.2.1)
                (inv_nonneg.mpr hc₁_pos.le)
            calc C₂ * g i.1 * logPlus (g i.1)⁻¹ ^ 2
                = (C₂ * logPlus (g i.1)⁻¹) * (g i.1 * logPlus (g i.1)⁻¹) := by ring
              _ ≤ (C₂ * (4 * logPlus (d : ℝ))) * (c₁⁻¹ * μ i.1) := mul_le_mul
                  (mul_le_mul_of_nonneg_left (hlogPlus_I i hi) hC₂_pos.le) h1'
                  (mul_nonneg (hg_pos i.1).le (logPlus_pos _).le)
                  (mul_nonneg hC₂_pos.le (mul_nonneg (by norm_num) (logPlus_pos _).le))
              _ = A * logPlus (d : ℝ) * μ i.1 := by dsimp [A]; ring
        _ = A * logPlus (d : ℝ) * μ_I := (Finset.mul_sum _ _ _).symm
    have hcheb : ∑' h : Fin d → ℤ, (if S_I h < μ_I / 2 then P h else 0) ≤ 1 / 2 := by
      have hsum_ev : Summable fun h : Fin d → ℤ ↦ if S_I h < μ_I / 2 then P h else 0 :=
        hP_sum_and_tsum.1.of_nonneg_of_le
          (fun h ↦ by split_ifs <;> first | exact le_rfl | exact (hP_pos h).le)
          (fun h ↦ by split_ifs <;> first | exact le_rfl | exact (hP_pos h).le)
      have hpt : ∀ h : Fin d → ℤ, (if S_I h < μ_I / 2 then P h else 0) ≤
          (4 / μ_I ^ 2) * (P h * (S_I h - μ_I) ^ 2) := fun h ↦ by
        by_cases hlt : S_I h < μ_I / 2
        · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hlt nh]
          have hsq : μ_I ^ 2 / 4 ≤ (S_I h - μ_I) ^ 2 := by nlinarith
          calc P h = (4 / μ_I ^ 2) * (P h * (μ_I ^ 2 / 4)) := by field_simp [hμ_pos.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (hP_pos h).le)
                (by positivity)
        · rw [ite_eq_right_iff.mpr fun hh ↦ absurd hh hlt]; positivity [hP_pos h]
      calc ∑' h : Fin d → ℤ, (if S_I h < μ_I / 2 then P h else 0)
          ≤ ∑' h : Fin d → ℤ, (4 / μ_I ^ 2) * (P h * (S_I h - μ_I) ^ 2) :=
            hsum_ev.tsum_le_tsum hpt (hvar_sum_sq.mul_left _)
        _ = (4 / μ_I ^ 2) * ∑' h : Fin d → ℤ, P h * (S_I h - μ_I) ^ 2 := tsum_mul_left
        _ ≤ (4 / μ_I ^ 2) * (A * logPlus (d : ℝ) * μ_I) :=
            mul_le_mul_of_nonneg_left hvar_le (by positivity)
        _ = (4 * A * logPlus (d : ℝ)) / μ_I := by field_simp [hμ_pos.ne']
        _ ≤ 1 / 2 := by rw [div_le_iff₀ hμ_pos]; linarith
    let n : ℕ := prodWorstAll ω ErrorCriterion.nor d (1 / 2)
    let e := periodicModeEquiv d hd (ω d)
    let B : Finset (Fin d → ℤ) := (Finset.range n).image e
    let e₀ : ℝ := initialErr ℂ (periodicEmbeddingInfty d (ω d))
    have he₀_pos : 0 < e₀ := initialErr_periodicEmbeddingInfty_pos d hd (ω d)
    have he₀_sq : e₀ ^ 2 = ∏ j : Fin d, prodFactor w j.1 1 := by
      dsimp [e₀]; rw [initialErr_periodicEmbeddingInfty d hd,
        Real.sq_sqrt (tsum_nonneg fun h ↦ inv_nonneg.mpr ((hω_pos d).out h).le)]
      simpa only [Real.rpow_one] using
        (tsum_prod_rpow_eq hg_pos hw_nn hw0 hw_le hτ0 hw_tau hw_prod hτ1.le d).2
    have hP_eq_ω : ∀ h : Fin d → ℤ, P h = (ω d h ^ 2)⁻¹ / e₀ ^ 2 := fun h ↦ by
      dsimp [P]; simp_rw [prodProb_def]; rw [Finset.prod_div_distrib, ← hw_prod d h, he₀_sq]
    have htail_B : ∑' h : Fin d → ℤ, (if h ∉ B then P h else 0) ≤ 1 / 4 := by
      have htail_raw := (tsum_notMem_range_image_inv_sq_le ω hd ErrorCriterion.nor
        (by norm_num : (0 : ℝ) < 1 / 2)).2
      rw [criVal_nor] at htail_raw
      have hdiv_eq : (∑' h : Fin d → ℤ, if h ∉ B then P h else 0) =
          (∑' h : Fin d → ℤ, if h ∉ B then (ω d h ^ 2)⁻¹ else 0) / e₀ ^ 2 := by
        rw [← tsum_div_const]
        exact tsum_congr fun h ↦ by by_cases hh : h ∈ B <;> simp [hh, hP_eq_ω h]
      rw [hdiv_eq, div_le_iff₀ (sq_pos_of_pos he₀_pos)]; nlinarith [htail_raw]
    have hsum_split : (∑ h ∈ B, P h) + ∑' h : Fin d → ℤ, (if h ∉ B then P h else 0) = 1 := by
      have hP_notB : Summable fun h : Fin d → ℤ ↦ if h ∉ B then P h else 0 :=
        hP_sum_and_tsum.1.of_nonneg_of_le
          (fun h ↦ by split_ifs <;> first | exact le_rfl | exact (hP_pos h).le)
          (fun h ↦ by split_ifs <;> first | exact le_rfl | exact (hP_pos h).le)
      have hP_inB : Summable fun h : Fin d → ℤ ↦ if h ∈ B then P h else 0 :=
        hP_sum_and_tsum.1.of_nonneg_of_le
          (fun h ↦ by split_ifs <;> first | exact le_rfl | exact (hP_pos h).le)
          (fun h ↦ by split_ifs <;> first | exact le_rfl | exact (hP_pos h).le)
      have hsum_eq : (∑ h ∈ B, P h) = ∑' h : Fin d → ℤ, if h ∈ B then P h else 0 := by
        rw [tsum_eq_sum (s := B) fun h hh ↦ ite_eq_right_iff.mpr fun hm ↦ absurd hm hh]
        exact Finset.sum_congr rfl fun h hh ↦ (ite_eq_left_iff.mpr fun nh ↦ absurd hh nh).symm
      have htot : (∑' h : Fin d → ℤ, if h ∈ B then P h else 0) +
          (∑' h : Fin d → ℤ, if h ∉ B then P h else 0) = 1 := by
        rw [← hP_inB.tsum_add hP_notB, show (fun h : Fin d → ℤ ↦
          (if h ∈ B then P h else 0) + (if h ∉ B then P h else 0)) = P from
          funext fun h ↦ by by_cases hh : h ∈ B <;> simp [hh], hP_sum_and_tsum.2]
      linarith
    let B_hi : Finset (Fin d → ℤ) := B.filter (fun h ↦ μ_I / 2 ≤ S_I h)
    let B_lo : Finset (Fin d → ℤ) := B.filter (fun h ↦ S_I h < μ_I / 2)
    have hB_split : (∑ h ∈ B_hi, P h) + ∑ h ∈ B_lo, P h = ∑ h ∈ B, P h := by
      rw [show B_lo = B.filter (fun h ↦ ¬ μ_I / 2 ≤ S_I h) by ext h; simp [B_lo, not_le]]
      exact Finset.sum_filter_add_sum_filter_not B (fun h ↦ μ_I / 2 ≤ S_I h) P
    have hBlo_le : ∑ h ∈ B_lo, P h ≤ 1 / 2 := by
      have hsum_ev : Summable fun h : Fin d → ℤ ↦ if S_I h < μ_I / 2 then P h else 0 :=
        hP_sum_and_tsum.1.of_nonneg_of_le
          (fun h ↦ by split_ifs <;> first | exact le_rfl | exact (hP_pos h).le)
          (fun h ↦ by split_ifs <;> first | exact le_rfl | exact (hP_pos h).le)
      calc ∑ h ∈ B_lo, P h = ∑ h ∈ B_lo, (if S_I h < μ_I / 2 then P h else 0) :=
            Finset.sum_congr rfl fun h hh ↦
              (ite_eq_left_iff.mpr fun nh ↦ absurd (Finset.mem_filter.mp hh).2 nh).symm
        _ ≤ ∑' h : Fin d → ℤ, (if S_I h < μ_I / 2 then P h else 0) := hsum_ev.sum_le_tsum B_lo
            fun h _ ↦ by split_ifs <;> first | exact le_rfl | exact (hP_pos h).le
        _ ≤ 1 / 2 := hcheb
    have hPh_le : ∀ h ∈ B_hi, P h ≤ Real.exp (-μ_I / 2) := fun h hh ↦ by
      have hSI_ge : μ_I / 2 ≤ S_I h := (Finset.mem_filter.mp hh).2
      have hP_le_I : P h ≤ ∏ j ∈ I, prodProb w j.1 (h j) := by
        dsimp [P]; rw [← Finset.prod_sdiff (Finset.subset_univ I)]
        have hsdiff : ∏ j ∈ Finset.univ \ I, prodProb w j.1 (h j) ≤ 1 :=
          (finset_prod_le_prod_of_nonneg (Finset.univ \ I) (fun j _ ↦ ((hcoord j.1).1 (h j)).1.le)
            (fun j _ ↦ ((hcoord j.1).1 (h j)).2.1.le)).trans_eq Finset.prod_const_one
        exact (mul_le_mul_of_nonneg_right hsdiff
          (Finset.prod_nonneg fun j _ ↦ ((hcoord j.1).1 (h j)).1.le)).trans_eq (one_mul _)
      have hprod_eq_exp : ∏ j ∈ I, prodProb w j.1 (h j) = Real.exp (-S_I h) := by
        rw [← Real.exp_log (Finset.prod_pos fun j _ ↦ ((hcoord j.1).1 (h j)).1),
          Real.log_prod fun j _ ↦ ((hcoord j.1).1 (h j)).1.ne']
        congr 1; dsimp [S_I]; simp_rw [prodEntRV_def]; simp [Finset.sum_neg_distrib]
      exact (hprod_eq_exp ▸ hP_le_I).trans (Real.exp_le_exp.mpr (by linarith))
    have hcard_bound : 1 / 4 ≤ (n : ℝ) * Real.exp (-μ_I / 2) := calc
      1 / 4 ≤ ∑ h ∈ B_hi, P h := by linarith
      _ ≤ ∑ _h ∈ B_hi, Real.exp (-μ_I / 2) := Finset.sum_le_sum hPh_le
      _ = (B_hi.card : ℝ) * Real.exp (-μ_I / 2) := by simp
      _ ≤ (n : ℝ) * Real.exp (-μ_I / 2) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          ((Finset.card_filter_le _ _).trans
            ((Finset.card_image_le).trans (Finset.card_range n).le))) (Real.exp_pos _).le
    have hn_ge_exp : (1 / 4 : ℝ) * Real.exp (μ_I / 2) ≤ (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hcard_bound (Real.exp_pos (μ_I / 2)).le
      have hexp_mul : Real.exp (-μ_I / 2) * Real.exp (μ_I / 2) = 1 := by
        rw [← Real.exp_add, show -μ_I / 2 + μ_I / 2 = 0 by ring, Real.exp_zero]
      linarith [show (n : ℝ) * Real.exp (-μ_I / 2) * Real.exp (μ_I / 2) = (n : ℝ) by
        rw [mul_assoc, hexp_mul, mul_one]]
    have hlog_n : μ_I / 2 - Real.log 4 ≤ Real.log (n : ℝ) := by
      have hlog := Real.log_le_log (by positivity) hn_ge_exp
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
        show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog
      linarith
    have hμ_ge_all : c₁ * (∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹) - 3 * c₁ ≤ μ_I := by
      have hcc : c₁ * (c₁⁻¹ * μ_I + 3) = μ_I + 3 * c₁ := by
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hc₁_ne, one_mul]; ring
      linarith [mul_le_mul_of_nonneg_left hsum_all_le hc₁_pos.le, hcc]
    dsimp only [n, c_ent, C_ent] at hlog_n ⊢; linarith [hlog_n, hμ_ge_all]

end EntropyBounds

/-! ### 3. Weak-Tractability Entropy Contradiction and `ALG-PT` Normalized Lower Bound -/

section LowerBoundsPTAndSTWT

/-- Contradiction helper deriving a violation of `ALG-(s, t)-WT` at `ε = 1 / 2` from
`product_entropy_lower_bound` when `∑_{j < d} g_j ln_+(1 / g_j)` dominates both `logPlus d` and
`2^s + d^t`. -/
theorem stwt_nor_contra_of_entropy_sum (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)] [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (g : ℕ → ℝ) {K_lo c_ent C_ent s t δ : ℝ}
    (hent : ∀ d : ℕ, 1 ≤ d →
      ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ ≤ K_lo * logPlus (d : ℝ) ∨
        c_ent * (∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹) - C_ent ≤
          Real.log (prodWorstAll ω ErrorCriterion.nor d (1 / 2) : ℝ))
    {d : ℕ} (hd : 1 ≤ d)
    (hnot_first : K_lo * logPlus (d : ℝ) < ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹)
    (hM_ap : |Real.log (prodWorstAll ω ErrorCriterion.nor d (1 / 2) : ℝ) /
      ((1 / 2 : ℝ)⁻¹ ^ s + (d : ℝ) ^ t)| < δ)
    (hbig : δ * ((1 / 2 : ℝ)⁻¹ ^ s + (d : ℝ) ^ t) + C_ent ≤
      c_ent * ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹) :
    False := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  have hden_pos : 0 < (1 / 2 : ℝ)⁻¹ ^ s + (d : ℝ) ^ t := by positivity
  have hright : c_ent * ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ - C_ent ≤
      Real.log (prodWorstAll ω ErrorCriterion.nor d (1 / 2) : ℝ) :=
    (hent d hd).resolve_left (not_le_of_gt hnot_first)
  have hlog_ub : Real.log (prodWorstAll ω ErrorCriterion.nor d (1 / 2) : ℝ) <
      δ * ((1 / 2 : ℝ)⁻¹ ^ s + (d : ℝ) ^ t) :=
    (div_lt_iff₀ hden_pos).mp ((le_abs_self _).trans_lt hM_ap)
  linarith

private lemma choose_ge_div_pow_factorial {d m : ℕ} (hdm : 2 * m ≤ d) :
    (d : ℝ) ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ)) ≤ (d.choose m : ℝ) := by
  have hcast : (m.factorial : ℝ) * (d.choose m : ℝ) =
      ∏ i ∈ Finset.range m, ((d - i : ℕ) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_prod_range d m ▸
      Nat.descFactorial_eq_factorial_mul_choose d m).symm
  have hprod_ge : (d : ℝ) ^ m ≤ (2 : ℝ) ^ m * ∏ i ∈ Finset.range m, ((d - i : ℕ) : ℝ) := by
    rw [show (d : ℝ) ^ m = ∏ _i ∈ Finset.range m, (d : ℝ) by simp,
      show (2 : ℝ) ^ m = ∏ _i ∈ Finset.range m, (2 : ℝ) by simp, ← Finset.prod_mul_distrib]
    refine finset_prod_le_prod_of_nonneg (Finset.range m) (fun _ _ ↦ Nat.cast_nonneg d)
      fun i hi ↦ ?_
    have him := Finset.mem_range.mp hi
    exact_mod_cast (by omega : d ≤ 2 * (d - i))
  rw [div_le_iff₀ (by positivity)]
  calc (d : ℝ) ^ m ≤ (2 : ℝ) ^ m * ∏ i ∈ Finset.range m, ((d - i : ℕ) : ℝ) := hprod_ge
    _ = (2 : ℝ) ^ m * ((m.factorial : ℝ) * (d.choose m : ℝ)) := by rw [hcast]
    _ = _ := by ring

/-- Exponential trace upper bound on the squared initial error `e_0^2 ≤ exp(C₀ ∑_{j<d} g_j)`. -/
theorem initialErr_sq_le_exp_sum_g (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [hω_pos : ∀ d, Fact (∀ h, 0 < ω d h ^ 2)] [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (w : ℕ → ℤ → ℝ) (g : ℕ → ℝ) (τ₀ C₀ : ℝ)
    (hg_pos : ∀ j, 0 < g j) (hw_nn : ∀ j m, 0 ≤ w j m) (hw0 : ∀ j, w j 0 = 1)
    (hw1 : ∀ j, w j 1 = g j) (hwm1 : ∀ j, w j (-1) = g j)
    (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j) (hτ0 : 0 < τ₀) (hτ1 : τ₀ < 1)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    {d : ℕ} (hd : 1 ≤ d) :
    initialErr ℂ (periodicEmbeddingInfty d (ω d)) ^ 2 ≤ Real.exp (C₀ * ∑ j : Fin d, g j.1) := by
  have he₀_sq : initialErr ℂ (periodicEmbeddingInfty d (ω d)) ^ 2 =
      ∏ j : Fin d, prodFactor w j.1 1 := by
    rw [initialErr_periodicEmbeddingInfty d hd,
      Real.sq_sqrt (tsum_nonneg fun h ↦ inv_nonneg.mpr ((hω_pos d).out h).le)]
    simpa only [Real.rpow_one] using
      (tsum_prod_rpow_eq hg_pos hw_nn hw0 hw_le hτ0 hw_tau hw_prod hτ1.le d).2
  have hfac_le : ∀ j : Fin d, prodFactor w j.1 1 ≤ Real.exp (C₀ * g j.1) := fun j ↦ by
    have h1 := prodFactor_le hg_pos hw_nn hw0 hw_le hτ0 hw_tau hτ1.le j.1
    rw [Real.rpow_one] at h1
    exact h1.trans (add_comm 1 (C₀ * g j.1) ▸ Real.add_one_le_exp (C₀ * g j.1))
  have hfac_nn : ∀ j : Fin d, 0 ≤ prodFactor w j.1 1 := fun j ↦ by
    linarith [prodFactor_ge hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau hτ1.le j.1,
      Real.rpow_pos_of_pos (hg_pos j.1) 1]
  rw [he₀_sq]
  calc ∏ j : Fin d, prodFactor w j.1 1
      ≤ ∏ j : Fin d, Real.exp (C₀ * g j.1) :=
        finset_prod_le_prod_of_nonneg Finset.univ (fun j _ ↦ hfac_nn j) (fun j _ ↦ hfac_le j)
    _ = Real.exp (∑ j : Fin d, C₀ * g j.1) := (Real.exp_sum Finset.univ _).symm
    _ = Real.exp (C₀ * ∑ j : Fin d, g j.1) := by rw [← Finset.mul_sum]

/-- Lower bound for `ALG-PT` under `ErrorCriterion.nor`: polynomial tractability together with
a logarithmic `g_j ln_+(1 / g_j)` growth bound implies
`1 < liminf_{j → ∞} ln(1 / g_j) / ln j`. -/
theorem product_algPT_nor_liminf_gt_one (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [hω_pos : ∀ d, Fact (∀ h, 0 < ω d h ^ 2)] [hω_sum : ∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (w : ℕ → ℤ → ℝ) (g : ℕ → ℝ) (τ₀ C₀ : ℝ)
    (hg0 : g 0 ≤ 1) (hg_anti : Antitone g) (hg_pos : ∀ j, 0 < g j)
    (hw_nn : ∀ j m, 0 ≤ w j m) (hw0 : ∀ j, w j 0 = 1) (hw1 : ∀ j, w j 1 = g j)
    (hwm1 : ∀ j, w j (-1) = g j) (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j)
    (hτ0 : 0 < τ₀) (hτ1 : τ₀ < 1)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    (hpt : IsAlgPT (prodWorstAll ω ErrorCriterion.nor))
    (hqpt : ∃ K₀ : ℝ, ∀ d : ℕ,
      (1 / logPlus (d : ℝ)) * ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ ≤ K₀) :
    (1 : EReal) <
      Filter.liminf (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop := by
  have hw_pos := w_pos_of_prod ω w hw_nn hw_prod
  obtain ⟨_, _, _, hC₀_ge2, _⟩ :=
    prodProb_coord_props w g τ₀ C₀ hg0 hg_anti hg_pos hw_pos hw0 hw1 hwm1 hw_le hτ0 hτ1 hw_tau
  have hC₀_pos : 0 < C₀ := by linarith
  obtain ⟨C, p, q, hC, hp, hq, hbd⟩ := hpt
  obtain ⟨K₀, hK₀⟩ := hqpt
  let K : ℝ := max 0 K₀
  have hK_nn : 0 ≤ K := le_max_left _ _
  have hsum_g_le : ∀ d : ℕ, ∑ j : Fin d, g j.1 ≤ K * logPlus (d : ℝ) := fun d ↦ by
    have hk := hK₀ d
    rw [one_div, inv_mul_le_iff₀ (logPlus_pos (d : ℝ)), mul_comm (logPlus (d : ℝ)) K₀] at hk
    calc ∑ j : Fin d, g j.1
        ≤ ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ := Finset.sum_le_sum fun j _ ↦
          le_mul_of_one_le_right (hg_pos j.1).le (one_le_logPlus _)
      _ ≤ K * logPlus (d : ℝ) := hk.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (logPlus_pos _).le)
  by_contra hnot; push Not at hnot
  let m : ℕ := Nat.ceil (q + (p / 2) * (C₀ * K) + 1) + 1
  have hm2 : 2 ≤ m := by
    have : 1 ≤ Nat.ceil (q + (p / 2) * (C₀ * K) + 1) := Nat.ceil_pos.mpr (by positivity)
    omega
  have hm_gt : q + (p / 2) * (C₀ * K) + 1 < (m : ℝ) := by
    have := Nat.le_ceil (q + (p / 2) * (C₀ * K) + 1); dsimp [m]; push_cast; linarith
  let α : ℝ := 1 + 1 / ((m : ℝ) * (p + 1))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hα_gt1 : 1 < α := by dsimp [α]; exact lt_add_of_pos_right 1 (by positivity)
  have hα_pos : 0 < α := by linarith
  have hfreq := (Filter.frequently_lt_of_liminf_lt (h := lt_of_le_of_lt hnot
    (EReal.coe_lt_coe_iff.mpr hα_gt1))).and_eventually (Filter.eventually_ge_atTop 3)
  let c_m : ℝ := 2 * (2 : ℝ) ^ m * (m.factorial : ℝ)
  have hcm_ge16 : 16 ≤ c_m := by
    have h2m : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast (show 2 ^ 2 ≤ 2 ^ m from Nat.pow_le_pow_right (by norm_num) hm2)
    have hfact : (2 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hm2
    dsimp [c_m]; nlinarith
  have hcm_pos : 0 < c_m := by linarith
  let C' : ℝ := C * (2 * Real.sqrt c_m) ^ p
  have hC'_pos : 0 < C' := by positivity
  let d₀ : ℕ := max (max 3 (2 * m)) (Nat.ceil ((c_m * C') ^ 2) + 1)
  obtain ⟨j₀, hj₀_ge, hj₀_lt, hj₀_ge3⟩ := Filter.frequently_atTop.mp hfreq d₀
  let d : ℕ := j₀ + 1
  have hd : 1 ≤ d := by omega
  have hdm : 2 * m ≤ d := by
    have : 2 * m ≤ d₀ := le_trans (le_max_right 3 (2 * m)) (le_max_left _ _)
    omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hj₀_pos : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast (by omega : 0 < j₀)
  have hg_j₀_gt : (j₀ : ℝ) ^ (-α) < g j₀ := by
    have h1 : Real.log (g j₀)⁻¹ < α * Real.log (j₀ : ℝ) :=
      (div_lt_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < j₀)))).mp
        (EReal.coe_lt_coe_iff.mp hj₀_lt)
    rw [Real.log_inv] at h1
    have h2 := Real.exp_lt_exp.mpr (by linarith : -α * Real.log (j₀ : ℝ) < Real.log (g j₀))
    rwa [Real.exp_log (hg_pos j₀), mul_comm, ← Real.rpow_def_of_pos hj₀_pos] at h2
  have hg_coord_ge : ∀ j : Fin d, (d : ℝ) ^ (-α) ≤ g j.1 := fun j ↦ by
    have hpow_le : (d : ℝ) ^ (-α) ≤ (j₀ : ℝ) ^ (-α) := by
      rw [Real.rpow_neg hd_pos.le, Real.rpow_neg hj₀_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hj₀_pos α)
        (Real.rpow_le_rpow hj₀_pos.le (by exact_mod_cast (by omega : j₀ ≤ d)) hα_pos.le)
    exact hpow_le.trans (hg_j₀_gt.le.trans (hg_anti (by omega : j.1 ≤ j₀)))
  let e₀ : ℝ := initialErr ℂ (periodicEmbeddingInfty d (ω d))
  have he₀_ge1 : 1 ≤ e₀ := product_initialErr_ge_one ω w hw0 hw_prod hd
  have he₀_pos : 0 < e₀ := by linarith
  have he₀_le : e₀ ≤ (d : ℝ) ^ (C₀ * K / 2) := by
    have hexp3 : Real.exp 1 < (d : ℝ) :=
      (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le
        (by exact_mod_cast (by omega : 3 ≤ d))
    have hlogd_ge1 : 1 ≤ Real.log (d : ℝ) := by
      simpa only [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 1) hexp3).le
    have he₀_sq : e₀ ^ 2 ≤ (d : ℝ) ^ (C₀ * K) := calc
      e₀ ^ 2 ≤ Real.exp (C₀ * ∑ j : Fin d, g j.1) :=
          initialErr_sq_le_exp_sum_g ω w g τ₀ C₀ hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hτ1
            hw_tau hw_prod hd
      _ ≤ Real.exp (C₀ * (K * logPlus (d : ℝ))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsum_g_le d) hC₀_pos.le)
      _ = Real.exp (Real.log (d : ℝ) * (C₀ * K)) := by
          rw [logPlus_def, max_eq_right hlogd_ge1]; ring_nf
      _ = (d : ℝ) ^ (C₀ * K) := (Real.rpow_def_of_pos hd_pos _).symm
    calc e₀ = Real.sqrt (e₀ ^ 2) := (Real.sqrt_sq he₀_pos.le).symm
      _ ≤ Real.sqrt ((d : ℝ) ^ (C₀ * K)) := Real.sqrt_le_sqrt he₀_sq
      _ = (d : ℝ) ^ (C₀ * K / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le]; congr 1; ring
  let ε : ℝ := (1 / (2 * Real.sqrt c_m * e₀)) * (d : ℝ) ^ (-((α - 1) * (m : ℝ) / 2))
  have hsqrt_cm_ge4 : 4 ≤ Real.sqrt c_m :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm ▸ Real.sqrt_le_sqrt (by linarith)
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := by
    have hpow_le : (d : ℝ) ^ (-((α - 1) * (m : ℝ) / 2)) ≤ 1 := by
      rw [Real.rpow_neg hd_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hd_ge1 (by positivity))
    exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_lt
      (by rw [mul_one]; exact (div_lt_one (by positivity)).mpr (by nlinarith))
  let injMap : Finset (Fin d) → (Fin d → ℤ) := fun S j ↦ if j ∈ S then (1 : ℤ) else 0
  have hinj : Function.Injective injMap := fun S₁ S₂ hS ↦ by
    ext j; have hj := congrFun hS j; dsimp [injMap] at hj
    by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp [h1, h2] at hj ⊢
  let F : Finset (Fin d → ℤ) := (Finset.univ.powersetCard m).image injMap
  have hF_lb : (d : ℝ) ^ m / (c_m / 2) ≤ (F.card : ℝ) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, show c_m / 2 = (2 : ℝ) ^ m * (m.factorial : ℝ) by dsimp [c_m]; ring]
    exact choose_ge_div_pow_factorial hdm
  let n : ℕ := prodWorstAll ω ErrorCriterion.nor d ε
  have hn_gt : (d : ℝ) ^ m / c_m < (n : ℝ) := by
    by_contra hnot_n; push Not at hnot_n
    let B : Finset (Fin d → ℤ) := (Finset.range n).image (periodicModeEquiv d hd (ω d))
    have hB_card : B.card ≤ n := (Finset.card_image_le).trans (Finset.card_range n).le
    have hFB_card : F.card ≤ 2 * (F \ B).card := by
      have hsplit := Finset.card_sdiff_add_card_inter F B
      have hinter : (F ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      have h2n_le : 2 * n ≤ F.card := (Nat.cast_le (α := ℝ)).mp (by
        push_cast; linarith [hF_lb, show (d : ℝ) ^ m / (c_m / 2) = 2 * ((d : ℝ) ^ m / c_m) by ring])
      omega
    have hFB_real : (d : ℝ) ^ m / c_m ≤ ((F \ B).card : ℝ) := by
      have h2 : (F.card : ℝ) ≤ 2 * ((F \ B).card : ℝ) := by exact_mod_cast hFB_card
      linarith [hF_lb, show ((d : ℝ) ^ m / (c_m / 2)) / 2 = (d : ℝ) ^ m / c_m by ring]
    have hmem_val : ∀ h ∈ F \ B, (d : ℝ) ^ (-(α * (m : ℝ))) ≤ (ω d h ^ 2)⁻¹ := fun h hh ↦ by
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hh).1
      rw [hw_prod d (injMap S)]
      have h1 : (∏ j ∈ S, w j.1 (injMap S j)) = ∏ j ∈ S, g j.1 := Finset.prod_congr rfl fun j hj ↦
        by dsimp [injMap]; rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hj nh), hw1 j.1]
      have h2 : (∏ j ∈ Finset.univ \ S, w j.1 (injMap S j)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          dsimp [injMap]
          rw [ite_eq_right_iff.mpr (fun hin ↦ absurd hin (Finset.mem_sdiff.mp hj).2), hw0 j.1]
      rw [← Finset.prod_sdiff (Finset.subset_univ S), h2, h1, one_mul]
      have hpow_S : (∏ _j ∈ S, (d : ℝ) ^ (-α)) = (d : ℝ) ^ (-(α * (m : ℝ))) := by
        rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2, ← Real.rpow_natCast,
          ← Real.rpow_mul hd_pos.le]; congr 1; ring
      exact hpow_S ▸ finset_prod_le_prod_of_nonneg S
        (fun _ _ ↦ (Real.rpow_pos_of_pos hd_pos _).le) fun j _ ↦ hg_coord_ge j
    have hε_sq : 4 * (ε * e₀) ^ 2 = ((d : ℝ) ^ m / c_m) * (d : ℝ) ^ (-(α * (m : ℝ))) := by
      have hd_pow : ((d : ℝ) ^ (-((α - 1) * (m : ℝ) / 2))) ^ 2 =
          (d : ℝ) ^ m * (d : ℝ) ^ (-(α * (m : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, ← Real.rpow_natCast,
          ← Real.rpow_add hd_pos]; congr 1; ring
      calc 4 * (ε * e₀) ^ 2
          = (1 / Real.sqrt c_m ^ 2) * ((d : ℝ) ^ (-((α - 1) * (m : ℝ) / 2))) ^ 2 := by
            dsimp [ε]; field_simp [he₀_pos.ne']; ring
        _ = ((d : ℝ) ^ m / c_m) * (d : ℝ) ^ (-(α * (m : ℝ))) := by
            rw [Real.sq_sqrt hcm_pos.le, hd_pow]; ring
    have hsum_FB_ge : 4 * (ε * e₀) ^ 2 ≤ ∑ h ∈ F \ B, (ω d h ^ 2)⁻¹ := calc
      4 * (ε * e₀) ^ 2 = ((d : ℝ) ^ m / c_m) * (d : ℝ) ^ (-(α * (m : ℝ))) := hε_sq
      _ ≤ ((F \ B).card : ℝ) * (d : ℝ) ^ (-(α * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hFB_real (Real.rpow_nonneg hd_pos.le _)
      _ = ∑ _h ∈ F \ B, (d : ℝ) ^ (-(α * (m : ℝ))) := by simp
      _ ≤ ∑ h ∈ F \ B, (ω d h ^ 2)⁻¹ := Finset.sum_le_sum hmem_val
    obtain ⟨htail_sum, htail_tsum⟩ :=
      tsum_notMem_range_image_inv_sq_le ω hd ErrorCriterion.nor hε_pos
    rw [criVal_nor] at htail_tsum
    have htail_le : ∑ h ∈ F \ B, (ω d h ^ 2)⁻¹ ≤ (ε * e₀) ^ 2 := calc
      ∑ h ∈ F \ B, (ω d h ^ 2)⁻¹ = ∑ h ∈ F \ B, if h ∉ B then (ω d h ^ 2)⁻¹ else 0 :=
          Finset.sum_congr rfl fun h hh ↦
            (ite_eq_left_iff.mpr fun nh ↦ absurd (Finset.mem_sdiff.mp hh).2 nh).symm
      _ ≤ ∑' h : Fin d → ℤ, if h ∉ B then (ω d h ^ 2)⁻¹ else 0 := htail_sum.sum_le_tsum (F \ B)
          fun h _ ↦ by split_ifs <;> first | exact le_rfl | exact inv_nonneg.mpr (sq_nonneg _)
      _ ≤ (ε * e₀) ^ 2 := htail_tsum
    linarith [sq_pos_of_pos (mul_pos hε_pos he₀_pos)]
  let E : ℝ := q + p * (C₀ * K / 2 + (α - 1) * (m : ℝ) / 2)
  have hn_ub : (n : ℝ) ≤ C' * (d : ℝ) ^ E := by
    have hε_inv_le : ε⁻¹ ≤ 2 * Real.sqrt c_m *
        (d : ℝ) ^ (C₀ * K / 2 + (α - 1) * (m : ℝ) / 2) := by
      have hinv : ε⁻¹ = 2 * Real.sqrt c_m * e₀ * (d : ℝ) ^ ((α - 1) * (m : ℝ) / 2) := by
        dsimp [ε]; rw [mul_inv, inv_div, div_one, ← Real.rpow_neg hd_pos.le, neg_neg]
      rw [hinv, Real.rpow_add hd_pos]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he₀_le (by positivity))
        (Real.rpow_nonneg hd_pos.le _)).trans_eq (by ring)
    have hε_pow_le : ε⁻¹ ^ p ≤ (2 * Real.sqrt c_m) ^ p *
        (d : ℝ) ^ (p * (C₀ * K / 2 + (α - 1) * (m : ℝ) / 2)) :=
      (Real.rpow_le_rpow (inv_nonneg.mpr hε_pos.le) hε_inv_le hp).trans_eq (by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hd_pos.le _),
          ← Real.rpow_mul hd_pos.le, mul_comm p _])
    calc (n : ℝ) ≤ C * (d : ℝ) ^ q * ε⁻¹ ^ p := hbd d ε hd hε_pos hε_lt1
      _ ≤ C * (d : ℝ) ^ q *
            ((2 * Real.sqrt c_m) ^ p * (d : ℝ) ^ (p * (C₀ * K / 2 + (α - 1) * (m : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hε_pow_le (by positivity)
      _ = C' * (d : ℝ) ^ E := by
          rw [show C * (d : ℝ) ^ q * ((2 * Real.sqrt c_m) ^ p *
              (d : ℝ) ^ (p * (C₀ * K / 2 + (α - 1) * (m : ℝ) / 2))) =
              C' * ((d : ℝ) ^ q * (d : ℝ) ^ (p * (C₀ * K / 2 + (α - 1) * (m : ℝ) / 2))) by
            dsimp [C']; ring, ← Real.rpow_add hd_pos]
  have hE_lt : 1 / 2 < (m : ℝ) - E := by
    have hsmall : p * ((α - 1) * (m : ℝ) / 2) < 1 / 2 := by
      have heq : (α - 1) * (m : ℝ) / 2 = 1 / (2 * (p + 1)) := by
        dsimp [α]; field_simp [hm_pos.ne', show p + 1 ≠ 0 by linarith]; ring
      rw [heq, mul_one_div, div_lt_iff₀ (by linarith : 0 < 2 * (p + 1))]; linarith
    have hE_eq : E = q + (p / 2) * (C₀ * K) + p * ((α - 1) * (m : ℝ) / 2) := by dsimp [E]; ring
    linarith
  have hpow_lt : (d : ℝ) ^ (1 / 2 : ℝ) < c_m * C' := by
    have h1 : (d : ℝ) ^ (m : ℝ) < (c_m * C') * (d : ℝ) ^ E := by
      rw [Real.rpow_natCast]
      have hmul := mul_lt_mul_of_pos_left (hn_gt.trans_le hn_ub) hcm_pos
      rw [mul_div_cancel₀ _ hcm_pos.ne'] at hmul; linarith
    exact (Real.rpow_le_rpow_of_exponent_le hd_ge1 hE_lt.le).trans_lt
      (by rwa [Real.rpow_sub hd_pos, div_lt_iff₀ (Real.rpow_pos_of_pos hd_pos E)])
  have hd_gt_sq : (c_m * C') ^ 2 < (d : ℝ) := by
    have hceil : (c_m * C') ^ 2 ≤ (Nat.ceil ((c_m * C') ^ 2) : ℝ) := Nat.le_ceil _
    have hd_ge_ceil : Nat.ceil ((c_m * C') ^ 2) + 1 ≤ d₀ := le_max_right _ _
    have : (Nat.ceil ((c_m * C') ^ 2) : ℝ) + 1 ≤ (d : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((c_m * C') ^ 2) + 1 ≤ d)
    linarith
  linarith [Real.lt_sqrt_of_sq_lt hd_gt_sq |>.trans_eq (Real.sqrt_eq_rpow (d : ℝ))]

end LowerBoundsPTAndSTWT

end Papers.arxiv_2304_14748
