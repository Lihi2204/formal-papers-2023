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
public import Papers.arxiv_2304_14748.ProductTractabilityLower

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tractability Characterizations for Abstract Product-Weight Periodic Spaces

Establishes the complete algebraic tractability characterizations (`ALG-QPT`, `ALG-SPT`, `ALG-PT`,
`ALG-UWT`, `ALG-(s, t)-WT` for `t > 1`, `t = 1` / `ALG-WT`, and `0 < t < 1`) for abstract
product-weight periodic smoothness spaces `PeriodicSobolevSpace d (ω d)`.

## Main declarations

* `Papers.arxiv_2304_14748.product_algQPT_nor_iff`: `ALG-QPT` characterization under `nor`.
* `Papers.arxiv_2304_14748.product_algSPT_pt_iff`: `ALG-SPT` and `ALG-PT` equivalences under
  `abs` and `nor`.
* `Papers.arxiv_2304_14748.product_algUWT_iff`: `ALG-UWT` characterization under `abs`/`nor`.
* `Papers.arxiv_2304_14748.product_algSTWT_gt_one`: unconditional `ALG-(s, t)-WT` for `t > 1`.
* `Papers.arxiv_2304_14748.product_algWT_iff`: `ALG-(s, 1)-WT` and `ALG-WT` characterization.
* `Papers.arxiv_2304_14748.product_algSTWT_lt_one_iff`: `ALG-(s, t)-WT` for `0 < t < 1`.

## Source correspondence

From `main.tex` (`arXiv:2304.14748`, Section 5, Subsection 5.1):
* Abstract product-weight tractability engine supporting Theorems 5.1, 5.2, and Remark 5.3.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2304_14748

/-! ### 1. Shared Complexity Reductions and Trace-Logarithm Upper Bounds -/

section SharedHelpers

private lemma isAlgSPT_nor_of_abs (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)] [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (w : ℕ → ℤ → ℝ) (hw0 : ∀ j, w j 0 = 1)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    (h : IsAlgSPT (prodWorstAll ω ErrorCriterion.abs)) :
    IsAlgSPT (prodWorstAll ω ErrorCriterion.nor) :=
  let ⟨C, p, hC, hp, hbd⟩ := h
  ⟨C, p, hC, hp, fun d ε hd hε hε1 ↦
    (Nat.cast_le.mpr (product_nor_le_abs ω w hw0 hw_prod hd hε)).trans (hbd d ε hd hε hε1)⟩

private lemma isAlgPT_nor_of_abs (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)] [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (w : ℕ → ℤ → ℝ) (hw0 : ∀ j, w j 0 = 1)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    (h : IsAlgPT (prodWorstAll ω ErrorCriterion.abs)) :
    IsAlgPT (prodWorstAll ω ErrorCriterion.nor) :=
  let ⟨C, p, q, hC, hp, hq, hbd⟩ := h
  ⟨C, p, q, hC, hp, hq, fun d ε hd hε hε1 ↦
    (Nat.cast_le.mpr (product_nor_le_abs ω w hw0 hw_prod hd hε)).trans (hbd d ε hd hε hε1)⟩

private lemma isAlgPT_of_isAlgSPT (nComp : ℕ → ℝ → ℕ) (h : IsAlgSPT nComp) : IsAlgPT nComp :=
  let ⟨C, p, hC, hp, hbd⟩ := h
  ⟨C, p, 0, hC, hp, le_rfl, fun d ε hd hε hε1 ↦ by
    simpa only [Real.rpow_zero, mul_one] using hbd d ε hd hε hε1⟩

private lemma isAlgQPT_of_isAlgPT (nComp : ℕ → ℝ → ℕ) (h : IsAlgPT nComp) : IsAlgQPT nComp := by
  obtain ⟨C, p, q, hC, hp, hq, hbd⟩ := h
  refine ⟨C, max q p, hC, le_max_of_le_left hq, fun d ε hd hε hε1 ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hld : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hlε : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_lt_inv₀ hε).mpr hε1).le
  have hsum : q * Real.log (d : ℝ) + p * Real.log ε⁻¹ ≤
      max q p * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹) := by
    have h1 : q * Real.log (d : ℝ) + p * Real.log ε⁻¹ ≤
        max q p * (Real.log (d : ℝ) + Real.log ε⁻¹) := by
      linarith [mul_le_mul_of_nonneg_right (le_max_left q p) hld,
        mul_le_mul_of_nonneg_right (le_max_right q p) hlε]
    exact h1.trans ((mul_le_mul_of_nonneg_left (by nlinarith :
      Real.log (d : ℝ) + Real.log ε⁻¹ ≤ (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹))
      (le_max_of_le_left hq)).trans_eq (mul_assoc _ _ _).symm)
  have hpow : (d : ℝ) ^ q * ε⁻¹ ^ p = Real.exp (q * Real.log (d : ℝ) + p * Real.log ε⁻¹) := by
    rw [Real.rpow_def_of_pos hd_pos, Real.rpow_def_of_pos (inv_pos.mpr hε), ← Real.exp_add]; ring_nf
  calc (nComp d ε : ℝ) ≤ C * (d : ℝ) ^ q * ε⁻¹ ^ p := hbd d ε hd hε hε1
    _ = C * Real.exp (q * Real.log (d : ℝ) + p * Real.log ε⁻¹) := by rw [mul_assoc, hpow]
    _ ≤ C * Real.exp (max q p * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hC.le

private lemma product_log_nAbs_le_of_rpow (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)] [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (w : ℕ → ℤ → ℝ) (g : ℕ → ℝ) (τ₀ C₀ : ℝ)
    (hg_pos : ∀ j, 0 < g j) (hw_nn : ∀ j m, 0 ≤ w j m) (hw0 : ∀ j, w j 0 = 1)
    (hw1 : ∀ j, w j 1 = g j) (hwm1 : ∀ j, w j (-1) = g j)
    (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j) (hτ0 : 0 < τ₀)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ_ge : τ₀ ≤ τ) (hτ_lt : τ < 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Real.log (prodWorstAll ω ErrorCriterion.abs d ε : ℝ) ≤
      ((2 * τ) / (1 - τ)) * Real.log ε⁻¹ + (1 - τ)⁻¹ * ∑ j : Fin d, C₀ * g j.1 ^ τ := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ_lt
  have hinfo := product_infoComplexity_le_of_rpow_trace ω w g τ₀ C₀ hg_pos hw_nn hw0 hw_le
    hτ0 hw_tau hw_prod hd hτ_ge hτ_lt ErrorCriterion.abs hε
  rw [criVal_abs, Real.one_rpow, mul_one] at hinfo
  have hn1 : (1 : ℝ) ≤ (prodWorstAll ω ErrorCriterion.abs d ε : ℝ) :=
    Nat.one_le_cast.mpr (one_le_prodWorstAll ω w hw0 hw_prod ErrorCriterion.abs hd hε hε1)
  have hZ_pos : ∀ j : Fin d, 0 < prodFactor w j.1 τ := fun j ↦ by
    linarith [prodFactor_ge hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau hτ_ge j.1,
      Real.rpow_pos_of_pos (hg_pos j.1) τ]
  have hlog_prod : Real.log (∏ j : Fin d, prodFactor w j.1 τ) ≤ ∑ j : Fin d, C₀ * g j.1 ^ τ := by
    rw [Real.log_prod fun j _ ↦ (hZ_pos j).ne']
    exact Finset.sum_le_sum fun j _ ↦ by
      linarith [Real.log_le_sub_one_of_pos (hZ_pos j),
        prodFactor_le hg_pos hw_nn hw0 hw_le hτ0 hw_tau hτ_ge j.1]
  have hZ_exp : (∏ j : Fin d, prodFactor w j.1 τ) ^ (1 / (1 - τ)) ≤
      Real.exp ((1 - τ)⁻¹ * ∑ j : Fin d, C₀ * g j.1 ^ τ) := by
    rw [Real.rpow_def_of_pos (Finset.prod_pos fun j _ ↦ hZ_pos j), Real.exp_le_exp,
      one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left hlog_prod (inv_nonneg.mpr h1τ.le)
  have hcomb : (prodWorstAll ω ErrorCriterion.abs d ε : ℝ) ≤
      Real.exp (((2 * τ) / (1 - τ)) * Real.log ε⁻¹ +
        (1 - τ)⁻¹ * ∑ j : Fin d, C₀ * g j.1 ^ τ) := by
    rw [Real.exp_add, show Real.exp (((2 * τ) / (1 - τ)) * Real.log ε⁻¹) =
      ε ^ (-(2 * τ) / (1 - τ)) by rw [Real.rpow_def_of_pos hε, Real.log_inv]; congr 1; ring]
    exact hinfo.trans (mul_le_mul_of_nonneg_left hZ_exp (Real.rpow_nonneg hε.le _))
  exact (Real.log_le_log (by linarith) hcomb).trans_eq (Real.log_exp _)

private lemma logPlus_le_one_add_inv_mul_rpow {x p : ℝ} (hx : 1 ≤ x) (hp : 0 < p) :
    logPlus x ≤ (1 + p⁻¹) * x ^ p := by
  rw [logPlus_def]
  exact max_le (one_le_mul_of_one_le_of_one_le (by linarith [inv_pos.mpr hp])
    (Real.one_le_rpow hx hp.le)) ((log_le_inv_mul_rpow hx hp).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) p)))

private lemma abs_div_stwt_lt_of_log_lt (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)] [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (w : ℕ → ℤ → ℝ) (hw0 : ∀ j, w j 0 = 1)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    {d : ℕ} (hd : 1 ≤ d) {ε α β bound : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hlog : Real.log (prodWorstAll ω ErrorCriterion.abs d ε : ℝ) <
      bound * (ε⁻¹ ^ α + (d : ℝ) ^ β)) :
    |Real.log (prodWorstAll ω ErrorCriterion.abs d ε : ℝ) / (ε⁻¹ ^ α + (d : ℝ) ^ β)| < bound := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog_nn : 0 ≤ Real.log (prodWorstAll ω ErrorCriterion.abs d ε : ℝ) := Real.log_nonneg
    (Nat.one_le_cast.mpr (one_le_prodWorstAll ω w hw0 hw_prod ErrorCriterion.abs hd hε hε1))
  have hden_pos : 0 < ε⁻¹ ^ α + (d : ℝ) ^ β := by positivity
  rwa [abs_of_nonneg (div_nonneg hlog_nn hden_pos.le), div_lt_iff₀ hden_pos]

private lemma sum_ite_lt_le (d J : ℕ) :
    ∑ j ∈ Finset.range d, (if j < J then (1 : ℝ) else 0) ≤ (J : ℝ) := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (s := (Finset.range d).filter (· < J))
    (t := Finset.range J) (fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
    fun _ _ _ ↦ zero_le_one).trans_eq (by simp)

private lemma sum_ite_ge_one_rpow_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (d : ℕ) :
    ∑ j ∈ Finset.range d, (if 1 ≤ j then (j : ℝ) ^ (-r) else 0) ≤
      (1 - r)⁻¹ * (d : ℝ) ^ (1 - r) := by
  have hIco : Finset.Ico 1 d = (Finset.range d).filter (1 ≤ ·) := by
    ext j; simp [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range, and_comm]
  rw [← Finset.sum_filter, ← hIco]; exact sum_Ico_rpow_neg_le hr0 hr1 d

private lemma prod_C₀_pos (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)] (w : ℕ → ℤ → ℝ) (g : ℕ → ℝ) (τ₀ C₀ : ℝ)
    (hg_pos : ∀ j, 0 < g j) (hw_nn : ∀ j m, 0 ≤ w j m) (hw0 : ∀ j, w j 0 = 1)
    (hw1 : ∀ j, w j 1 = g j) (hwm1 : ∀ j, w j (-1) = g j) (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j)
    (hτ0 : 0 < τ₀)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j)) : 0 < C₀ := by
  have _ := w_pos_of_prod ω w hw_nn hw_prod
  have hge := prodFactor_ge hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau le_rfl 0
  have hle := prodFactor_le hg_pos hw_nn hw0 hw_le hτ0 hw_tau le_rfl 0
  nlinarith [Real.rpow_pos_of_pos (hg_pos 0) τ₀]

private lemma le_rpow_neg_of_log_inv_ge {x y α : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : α * Real.log y ≤ Real.log x⁻¹) : x ≤ y ^ (-α) := by
  have h2 := Real.exp_le_exp.mpr
    (by rw [Real.log_inv] at h; linarith : Real.log x ≤ -α * Real.log y)
  rwa [Real.exp_log hx, mul_comm, ← Real.rpow_def_of_pos hy] at h2

private lemma stwt_nor_contra_of_rpow_sum (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)] [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (w : ℕ → ℤ → ℝ) (g : ℕ → ℝ) (τ₀ C₀ : ℝ)
    (hg0 : g 0 ≤ 1) (hg_anti : Antitone g) (hg_pos : ∀ j, 0 < g j)
    (hw_nn : ∀ j m, 0 ≤ w j m) (hw0 : ∀ j, w j 0 = 1) (hw1 : ∀ j, w j 1 = g j)
    (hwm1 : ∀ j, w j (-1) = g j) (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j)
    (hτ0 : 0 < τ₀) (hτ1 : τ₀ < 1)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    {s' t c' : ℝ} (ht0 : 0 < t) (hc' : 0 < c')
    (hstwt : IsAlgSTWT (prodWorstAll ω ErrorCriterion.nor) s' t)
    (hdom : ∀ d₀ : ℕ, ∃ d : ℕ, d₀ ≤ d ∧
      c' * (d : ℝ) ^ t ≤ ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹) : False := by
  obtain ⟨K_lo, c_ent, C_ent, hK_lo, hc_ent, _, hent⟩ :=
    product_entropy_lower_bound ω w g τ₀ C₀ hg0 hg_anti hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0
      hτ1 hw_tau hw_prod
  let δ : ℝ := (c_ent * c') / 2
  obtain ⟨M, hM⟩ := hstwt δ (by positivity)
  let B₁ : ℝ := K_lo * (1 + (t / 2)⁻¹) / c' + 1
  let B₂ : ℝ := (2 : ℝ) ^ s' + 2 * C_ent / (c_ent * c')
  let d₀ : ℕ := max 1 (max (Nat.ceil M) (max (Nat.ceil (B₁ ^ (2 / t)) + 1)
    (Nat.ceil (B₂ ^ t⁻¹) + 1)))
  obtain ⟨d, hd₀, hsum_ge⟩ := hdom d₀
  have hd : 1 ≤ d := (le_max_left _ _).trans hd₀
  have hn₁_le : Nat.ceil M ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd₀
  have hn₂_le : Nat.ceil (B₁ ^ (2 / t)) + 1 ≤ d :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hd₀
  have hn₃_le : Nat.ceil (B₂ ^ t⁻¹) + 1 ≤ d :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hd₀
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnot_first : K_lo * logPlus (d : ℝ) < ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ := by
    have hbd1 : B₁ ^ (2 / t) < (d : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : Nat.ceil (B₁ ^ (2 / t)) < d))
    have hpow_gt : K_lo * (1 + (t / 2)⁻¹) / c' < (d : ℝ) ^ (t / 2) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hbd1 (half_pos ht0)
      rw [← Real.rpow_mul (by positivity),
        show (2 / t) * (t / 2) = 1 by field_simp [ht0.ne'], Real.rpow_one] at h1
      dsimp [B₁] at h1; linarith
    have hmul1 : K_lo * (1 + (t / 2)⁻¹) < c' * (d : ℝ) ^ (t / 2) :=
      (div_lt_iff₀ hc').mp hpow_gt |>.trans_eq (mul_comm _ _)
    have hdt2 : (d : ℝ) ^ (t / 2) * (d : ℝ) ^ (t / 2) = (d : ℝ) ^ t := by
      rw [← Real.rpow_add hd_pos]; congr 1; ring
    have hmul2 : K_lo * ((1 + (t / 2)⁻¹) * (d : ℝ) ^ (t / 2)) < c' * (d : ℝ) ^ t := calc
      K_lo * ((1 + (t / 2)⁻¹) * (d : ℝ) ^ (t / 2))
          = (K_lo * (1 + (t / 2)⁻¹)) * (d : ℝ) ^ (t / 2) := by ring
      _ < (c' * (d : ℝ) ^ (t / 2)) * (d : ℝ) ^ (t / 2) :=
          mul_lt_mul_of_pos_right hmul1 (Real.rpow_pos_of_pos hd_pos _)
      _ = c' * (d : ℝ) ^ t := by rw [mul_assoc, ← Real.rpow_add hd_pos, add_halves]
    linarith [mul_le_mul_of_nonneg_left
      (logPlus_le_one_add_inv_mul_rpow hd_ge1 (half_pos ht0)) hK_lo.le]
  have hM_ap : |Real.log (prodWorstAll ω ErrorCriterion.nor d (1 / 2) : ℝ) /
      ((1 / 2 : ℝ)⁻¹ ^ s' + (d : ℝ) ^ t)| < δ :=
    hM d (1 / 2) hd (by norm_num) (by norm_num)
      (by have : (Nat.ceil M : ℝ) ≤ (d : ℝ) := by exact_mod_cast hn₁_le
          linarith [Nat.le_ceil M])
  have hbig : δ * ((1 / 2 : ℝ)⁻¹ ^ s' + (d : ℝ) ^ t) + C_ent ≤
      c_ent * ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ := by
    have hd_pow : B₂ ≤ (d : ℝ) ^ t := by
      have hbd2 : B₂ ^ t⁻¹ ≤ (d : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (B₂ ^ t⁻¹) ≤ d))
      have h1 := Real.rpow_le_rpow (by positivity) hbd2 ht0.le
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ ht0.ne', Real.rpow_one] at h1
    have hmul := mul_le_mul_of_nonneg_left hd_pow (by positivity : 0 ≤ (c_ent * c') / 2)
    rw [show (c_ent * c' / 2) * B₂ = (c_ent * c' / 2) * (2 : ℝ) ^ s' + C_ent by
      dsimp [B₂]; field_simp [hc_ent.ne', hc'.ne']] at hmul
    rw [show (1 / 2 : ℝ)⁻¹ ^ s' = (2 : ℝ) ^ s' by norm_num]
    have hsum_c := mul_le_mul_of_nonneg_left hsum_ge hc_ent.le
    dsimp [δ]; linarith
  exact stwt_nor_contra_of_entropy_sum ω g hent hd hnot_first hM_ap hbig

private lemma algSTWT_lt_one_tail_coord {g : ℕ → ℝ} {C₀ M_η δ t κ δ' τ η : ℝ} {d j : ℕ}
    (hC₀_pos : 0 < C₀) (hM_η_pos : 0 < M_η) (ht0 : 0 < t) (ht1 : t < 1)
    (hκ_pos : 0 < κ) (hκ_lt1 : κ < 1) (hκ_eq : κ = t * (1 - t) / 2)
    (hδ'_le : δ' ≤ ((δ / 3) * t) / (M_η * C₀ * Real.exp 1 * κ⁻¹)) (hδ'_le1 : δ' ≤ 1)
    (hg_pos : 0 < g j) (hd : 1 ≤ d) (hj1 : 1 ≤ j) (hη_pos : 0 < η) (hη_lt1 : η < 1)
    (hτ_eq : τ = 1 - η) (hη_inv_le : η⁻¹ ≤ M_η * logPlus (d : ℝ))
    (h4ηlp : 4 * η * logPlus (d : ℝ) ≤ 1) (ha : (d : ℝ) ^ (-4 : ℝ) ≤ g j)
    (hj_ceil : (d : ℝ) ^ (t / 2) ≤ (j : ℝ))
    (hJ_bd : (j : ℝ) ^ (1 - t) * g j * logPlus (g j)⁻¹ ≤ δ') :
    η⁻¹ * (C₀ * g j ^ τ) ≤ ((δ / 3) * t) * (j : ℝ) ^ (-(1 - t)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hg_pow_j : g j ≤ (j : ℝ) ^ (-(1 - t)) := by
    have h1 : (j : ℝ) ^ (1 - t) * g j ≤ 1 :=
      (le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hj_pos.le _) hg_pos.le)
        (one_le_logPlus _)).trans (hJ_bd.trans hδ'_le1)
    rw [Real.rpow_neg hj_pos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hj_pos _)]; linarith
  have hg_pow_d : g j ≤ (d : ℝ) ^ (-κ) := calc
    g j ≤ (j : ℝ) ^ (-(1 - t)) := hg_pow_j
    _ ≤ ((d : ℝ) ^ (t / 2)) ^ (-(1 - t)) := by
        rw [Real.rpow_neg hj_pos.le, Real.rpow_neg (Real.rpow_nonneg hd_pos.le _)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hd_pos _) _)
          (Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _) hj_ceil h1t.le)
    _ = (d : ℝ) ^ (-κ) := by rw [← Real.rpow_mul hd_pos.le, hκ_eq]; congr 1; ring
  have hlp_d_le : logPlus (d : ℝ) ≤ κ⁻¹ * logPlus (g j)⁻¹ := by
    rw [Real.rpow_neg hd_pos.le] at hg_pow_d
    have hlog_d : κ * Real.log (d : ℝ) ≤ Real.log (g j)⁻¹ := by
      rw [← Real.log_rpow hd_pos κ]
      exact Real.log_le_log (Real.rpow_pos_of_pos hd_pos _)
        ((le_inv_comm₀ hg_pos (Real.rpow_pos_of_pos hd_pos _)).mp hg_pow_d)
    have hlog_d' : Real.log (d : ℝ) ≤ κ⁻¹ * logPlus (g j)⁻¹ := calc
      Real.log (d : ℝ) = κ⁻¹ * (κ * Real.log (d : ℝ)) := by field_simp [hκ_pos.ne']
      _ ≤ κ⁻¹ * Real.log (g j)⁻¹ := mul_le_mul_of_nonneg_left hlog_d (inv_nonneg.mpr hκ_pos.le)
      _ ≤ κ⁻¹ * logPlus (g j)⁻¹ :=
          mul_le_mul_of_nonneg_left (log_le_logPlus _) (inv_nonneg.mpr hκ_pos.le)
    rw [logPlus_def]
    exact max_le (((one_le_inv₀ hκ_pos).mpr hκ_lt1.le).trans
      (le_mul_of_one_le_right (inv_nonneg.mpr hκ_pos.le) (one_le_logPlus _))) hlog_d'
  have hgτ_exp : g j ^ τ ≤ Real.exp 1 * g j := by
    rw [Real.rpow_neg hd_pos.le] at ha
    have hneg_η : g j ^ (-η) ≤ Real.exp 1 := by
      rw [Real.rpow_neg hg_pos.le, ← Real.inv_rpow hg_pos.le]
      calc (g j)⁻¹ ^ η ≤ ((d : ℝ) ^ (4 : ℝ)) ^ η :=
            Real.rpow_le_rpow (inv_nonneg.mpr hg_pos.le)
              (inv_le_of_inv_le₀ (Real.rpow_pos_of_pos hd_pos _) ha) hη_pos.le
        _ = Real.exp (4 * η * Real.log (d : ℝ)) := by
            rw [← Real.rpow_mul hd_pos.le, Real.rpow_def_of_pos hd_pos]; congr 1; ring
        _ ≤ Real.exp (4 * η * logPlus (d : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (log_le_logPlus _) (by positivity))
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr h4ηlp
    calc g j ^ τ = g j * g j ^ (-η) := by
          rw [hτ_eq, sub_eq_add_neg]; exact Real.rpow_one_add' hg_pos.le (by linarith)
      _ ≤ Real.exp 1 * g j := by linarith [mul_le_mul_of_nonneg_left hneg_η hg_pos.le]
  have hcoef_le :
      (M_η * C₀ * Real.exp 1 * κ⁻¹) * ((j : ℝ) ^ (1 - t) * g j * logPlus (g j)⁻¹) ≤ (δ / 3) * t :=
    (mul_le_mul_of_nonneg_left (hJ_bd.trans hδ'_le) (by positivity)).trans_eq (by
      field_simp [hM_η_pos.ne', hC₀_pos.ne', (Real.exp_pos 1).ne', (inv_ne_zero hκ_pos.ne')])
  have hcancel : (j : ℝ) ^ (1 - t) * (j : ℝ) ^ (-(1 - t)) = 1 := by
    rw [← Real.rpow_add hj_pos, add_neg_cancel, Real.rpow_zero]
  calc η⁻¹ * (C₀ * g j ^ τ)
      ≤ (M_η * logPlus (d : ℝ)) * (C₀ * (Real.exp 1 * g j)) :=
        mul_le_mul hη_inv_le (mul_le_mul_of_nonneg_left hgτ_exp hC₀_pos.le)
          (mul_nonneg hC₀_pos.le (Real.rpow_nonneg hg_pos.le _))
          (mul_nonneg hM_η_pos.le (logPlus_pos _).le)
    _ ≤ (M_η * C₀ * Real.exp 1) * (g j * (κ⁻¹ * logPlus (g j)⁻¹)) := by
        rw [show (M_η * logPlus (d : ℝ)) * (C₀ * (Real.exp 1 * g j)) =
          (M_η * C₀ * Real.exp 1) * (g j * logPlus (d : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlp_d_le hg_pos.le)
          (by positivity)
    _ = (M_η * C₀ * Real.exp 1 * κ⁻¹) * (g j * logPlus (g j)⁻¹) *
          ((j : ℝ) ^ (1 - t) * (j : ℝ) ^ (-(1 - t))) := by rw [hcancel, mul_one]; ring
    _ = (M_η * C₀ * Real.exp 1 * κ⁻¹) * ((j : ℝ) ^ (1 - t) * g j * logPlus (g j)⁻¹) *
          (j : ℝ) ^ (-(1 - t)) := by ring
    _ ≤ ((δ / 3) * t) * (j : ℝ) ^ (-(1 - t)) :=
        mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg hj_pos.le _)

end SharedHelpers

/-! ### 2. `ALG-QPT` Characterization Under `nor` -/

section AlgQPT

private lemma algQPT_coord_ratio (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)] (w : ℕ → ℤ → ℝ) (g : ℕ → ℝ) (τ₀ C₀ : ℝ)
    (hg0 : g 0 ≤ 1) (hg_anti : Antitone g) (hg_pos : ∀ j, 0 < g j)
    (hw_nn : ∀ j m, 0 ≤ w j m) (hw0 : ∀ j, w j 0 = 1) (hw1 : ∀ j, w j 1 = g j)
    (hwm1 : ∀ j, w j (-1) = g j) (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j)
    (hτ0 : 0 < τ₀) (hτ1 : τ₀ < 1)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη_pos : 0 < η)
    (hη_le_a : η ≤ (1 - τ₀) / (8 * logPlus (d : ℝ)))
    (hη_le_b : η ≤ 1 / (2 * Real.log (1 + C₀))) (j : ℕ) :
    prodFactor w j (1 - η) / prodFactor w j 1 ^ (1 - η) ≤
      Real.exp (Real.exp 1 * η * (C₀ * (1 + (Real.log (1 + C₀) + 1) + (1 - τ₀)⁻¹)) *
        g j * logPlus (g j)⁻¹ + C₀ * (d : ℝ) ^ (-7 : ℝ)) := by
  have hw_pos := w_pos_of_prod ω w hw_nn hw_prod
  obtain ⟨_, _, _, _, hcoord⟩ :=
    prodProb_coord_props w g τ₀ C₀ hg0 hg_anti hg_pos hw_pos hw0 hw1 hwm1 hw_le hτ0 hτ1 hw_tau
  have hC₀_pos := prod_C₀_pos ω w g τ₀ C₀ hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau hw_prod
  have hlogC₀_pos : 0 < Real.log (1 + C₀) := Real.log_pos (by linarith)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let τ : ℝ := 1 - η
  let C₁ : ℝ := C₀ * (1 + (Real.log (1 + C₀) + 1) + (1 - τ₀)⁻¹)
  have hη_lt_1τ₀ : η < 1 - τ₀ := lt_of_le_of_lt hη_le_a
    ((div_lt_iff₀ (mul_pos (by norm_num) (logPlus_pos (d : ℝ)))).mpr
      (by nlinarith [one_le_logPlus (d : ℝ)]))
  have hτ_ge : τ₀ ≤ τ := by dsimp [τ]; linarith
  have hgap_ge : 7 * logPlus (d : ℝ) ≤ (1 - η - τ₀) / η := by
    have h1 : 8 * logPlus (d : ℝ) ≤ (1 - τ₀) / η := (le_div_iff₀ hη_pos).mpr
      ((mul_comm η (8 * logPlus (d : ℝ))) ▸
        ((le_div_iff₀ (mul_pos (by norm_num) (logPlus_pos (d : ℝ)))).mp hη_le_a))
    calc 7 * logPlus (d : ℝ) = 8 * logPlus (d : ℝ) - logPlus (d : ℝ) := by ring
      _ ≤ (1 - τ₀) / η - 1 := by linarith [one_le_logPlus (d : ℝ)]
      _ = (1 - η - τ₀) / η := by field_simp [hη_pos.ne']; ring
  have hP_sum := (hcoord j).2.2.2.1.1
  have hZj1_nn : 0 ≤ prodFactor w j 1 := by linarith [(hcoord j).2.1, hg_pos j]
  have hPτ_sum : Summable fun m : ℤ ↦ prodProb w j m ^ τ :=
    ((prodFactor_summable hg_pos hw_nn hw0 hw_le hτ0 hw_tau hτ_ge j).1.div_const
      (prodFactor w j 1 ^ τ)).congr fun m ↦ by
        rw [prodProb_def, Real.div_rpow (hw_nn j m) hZj1_nn]
  have hratio_eq : prodFactor w j τ / prodFactor w j 1 ^ τ =
      1 + ∑' m : ℤ, (prodProb w j m ^ τ - prodProb w j m) := by
    have h1 : prodFactor w j τ / prodFactor w j 1 ^ τ = ∑' m : ℤ, prodProb w j m ^ τ := by
      rw [prodFactor_def, ← tsum_div_const]
      exact tsum_congr fun m ↦ by rw [prodProb_def, Real.div_rpow (hw_nn j m) hZj1_nn]
    rw [h1, ← (hcoord j).2.2.2.1.2, ← hP_sum.tsum_add (hPτ_sum.sub hP_sum)]
    exact tsum_congr fun m ↦ by ring
  have hsplit_dom : ∀ m : ℤ, prodProb w j m ^ τ - prodProb w j m ≤
      Real.exp 1 * η * (prodProb w j m * prodEntRV w j m) +
        (d : ℝ) ^ (-7 : ℝ) * (if m = 0 then (0 : ℝ) else w j m ^ τ₀) := fun m ↦ by
    have hPm := (hcoord j).1 m
    by_cases hm_big : Real.exp (-1 / η) ≤ prodProb w j m
    · have hlog_le : -η * Real.log (prodProb w j m) ≤ 1 := by
        have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log (Real.exp_pos _) hm_big) hη_pos.le
        rw [Real.log_exp, show η * (-1 / η) = -1 by field_simp [hη_pos.ne']] at h2
        linarith
      have hlog_nn : 0 ≤ -η * Real.log (prodProb w j m) := by
        rw [neg_mul, ← mul_neg]
        exact mul_nonneg hη_pos.le (neg_nonneg.mpr (Real.log_nonpos hPm.1.le hPm.2.1.le))
      have hsub : prodProb w j m ^ τ - prodProb w j m =
          prodProb w j m * (Real.exp (-η * Real.log (prodProb w j m)) - 1) := by
        have hpow : prodProb w j m ^ τ = prodProb w j m * prodProb w j m ^ (-η) := by
          rw [show τ = 1 + (-η) by dsimp [τ]; ring,
            Real.rpow_one_add' hPm.1.le (by linarith [hη_pos] : 1 + (-η) ≠ 0)]
        rw [hpow, Real.rpow_def_of_pos hPm.1, mul_comm (Real.log (prodProb w j m)) (-η)]; ring
      have hterm1 : prodProb w j m ^ τ - prodProb w j m ≤
          Real.exp 1 * η * (prodProb w j m * prodEntRV w j m) := by
        rw [hsub]
        calc _ ≤ prodProb w j m * (Real.exp 1 * (-η * Real.log (prodProb w j m))) :=
              mul_le_mul_of_nonneg_left (exp_sub_one_le_exp_one_mul hlog_nn hlog_le) hPm.1.le
          _ = Real.exp 1 * η * (prodProb w j m * prodEntRV w j m) := by rw [prodEntRV_def]; ring
      have hterm2 : 0 ≤ (d : ℝ) ^ (-7 : ℝ) * (if m = 0 then (0 : ℝ) else w j m ^ τ₀) :=
        mul_nonneg (Real.rpow_nonneg hd_pos.le _)
          (by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hw_nn j m) _])
      linarith
    · push Not at hm_big
      have hm0 : m ≠ 0 := by
        intro hm_eq; subst hm_eq
        have hP0_ge : (1 + C₀)⁻¹ ≤ prodProb w j 0 := by
          rw [prodProb_def, hw0 j, one_div]
          exact inv_anti₀ (by linarith [(hcoord j).2.1, hg_pos j])
            (by nlinarith [(hcoord j).2.2.1, (hg_anti (Nat.zero_le j)).trans hg0])
        have hexp_le : Real.exp (-1 / η) ≤ (1 + C₀)⁻¹ := by
          have hb := (le_div_iff₀ (by positivity : 0 < 2 * Real.log (1 + C₀))).mp hη_le_b
          have hc : 2 * Real.log (1 + C₀) ≤ 1 / η := (le_div_iff₀ hη_pos).mpr (by linarith)
          have hneg : (-1 : ℝ) / η ≤ -Real.log (1 + C₀) := by rw [neg_div]; linarith [hlogC₀_pos]
          calc Real.exp (-1 / η) ≤ Real.exp (-Real.log (1 + C₀)) := Real.exp_le_exp.mpr hneg
            _ = (1 + C₀)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by linarith)]
        linarith
      have hexp_gap : Real.exp (-1 / η) ^ (1 - η - τ₀) ≤ (d : ℝ) ^ (-7 : ℝ) := by
        rw [← Real.exp_mul]
        have hmul_le : (-1 / η) * (1 - η - τ₀) ≤ -7 * Real.log (d : ℝ) := by
          rw [show (-1 / η) * (1 - η - τ₀) = -((1 - η - τ₀) / η) by ring]
          linarith [hgap_ge, log_le_logPlus (d : ℝ)]
        exact (Real.exp_le_exp.mpr hmul_le).trans_eq
          (by rw [Real.rpow_def_of_pos hd_pos, mul_comm])
      have hP_τ_le : prodProb w j m ^ τ ≤ (d : ℝ) ^ (-7 : ℝ) * w j m ^ τ₀ := by
        have hτ_split : prodProb w j m ^ τ =
            prodProb w j m ^ τ₀ * prodProb w j m ^ (1 - η - τ₀) := by
          rw [← Real.rpow_add hPm.1]; congr 1; dsimp [τ]; ring
        have hP_τ₀_le : prodProb w j m ^ τ₀ ≤ w j m ^ τ₀ := by
          rw [prodProb_def]
          exact Real.rpow_le_rpow (div_nonneg (hw_nn j m) hZj1_nn)
            (div_le_self (hw_nn j m) (by linarith [(hcoord j).2.1, hg_pos j])) hτ0.le
        rw [hτ_split, mul_comm ((d : ℝ) ^ (-7 : ℝ))]
        exact mul_le_mul hP_τ₀_le
          ((Real.rpow_le_rpow hPm.1.le hm_big.le (by linarith [hη_lt_1τ₀])).trans hexp_gap)
          (Real.rpow_nonneg hPm.1.le _) (Real.rpow_nonneg (hw_nn j m) τ₀)
      have hterm1_nn : 0 ≤ Real.exp 1 * η * (prodProb w j m * prodEntRV w j m) :=
        mul_nonneg (mul_nonneg (Real.exp_pos 1).le hη_pos.le) (mul_nonneg hPm.1.le hPm.2.2.le)
      simp only [hm0, ↓reduceIte]; linarith [hPm.1]
  have hsum_wτ_ne : Summable fun m : ℤ ↦ if m = 0 then (0 : ℝ) else w j m ^ τ₀ :=
    (hw_tau j).1.of_nonneg_of_le
      (fun m ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hw_nn j m) _])
      (fun m ↦ by split_ifs <;> [exact Real.rpow_nonneg (hw_nn j m) _; exact le_rfl])
  have hgτ_le1 : g j ^ τ₀ ≤ 1 :=
    Real.rpow_le_one (hg_pos j).le ((hg_anti (Nat.zero_le j)).trans hg0) hτ0.le
  have hsum_bound : (∑' m : ℤ, (prodProb w j m ^ τ - prodProb w j m)) ≤
      Real.exp 1 * η * C₁ * g j * logPlus (g j)⁻¹ + C₀ * (d : ℝ) ^ (-7 : ℝ) := by
    calc _ ≤ ∑' m : ℤ, (Real.exp 1 * η * (prodProb w j m * prodEntRV w j m) +
            (d : ℝ) ^ (-7 : ℝ) * (if m = 0 then (0 : ℝ) else w j m ^ τ₀)) :=
          (hPτ_sum.sub hP_sum).tsum_le_tsum hsplit_dom
            (((hcoord j).2.2.2.2.1.mul_left _).add (hsum_wτ_ne.mul_left _))
      _ = Real.exp 1 * η * (∑' m : ℤ, prodProb w j m * prodEntRV w j m) +
            (d : ℝ) ^ (-7 : ℝ) * ∑' m : ℤ, (if m = 0 then (0 : ℝ) else w j m ^ τ₀) := by
          rw [((hcoord j).2.2.2.2.1.mul_left _).tsum_add (hsum_wτ_ne.mul_left _),
            tsum_mul_left, tsum_mul_left]
      _ ≤ Real.exp 1 * η * (C₁ * g j * logPlus (g j)⁻¹) + (d : ℝ) ^ (-7 : ℝ) * (C₀ * 1) :=
          add_le_add (mul_le_mul_of_nonneg_left (hcoord j).2.2.2.2.2.2.2.1 (by positivity))
            (mul_le_mul_of_nonneg_left
              ((hw_tau j).2.trans (mul_le_mul_of_nonneg_left hgτ_le1 hC₀_pos.le))
              (Real.rpow_nonneg hd_pos.le _))
      _ = Real.exp 1 * η * C₁ * g j * logPlus (g j)⁻¹ + C₀ * (d : ℝ) ^ (-7 : ℝ) := by ring
  rw [hratio_eq]
  linarith [hsum_bound, Real.add_one_le_exp
    (Real.exp 1 * η * C₁ * g j * logPlus (g j)⁻¹ + C₀ * (d : ℝ) ^ (-7 : ℝ))]

/-- Characterization of `ALG-QPT` under `ErrorCriterion.nor` for abstract product-weight
periodic spaces: `IsAlgQPT (prodWorstAll ω ErrorCriterion.nor)` holds iff
`sup_d (1 / logPlus d) ∑_{j < d} g_j logPlus(g_j⁻¹) < ∞`. -/
theorem product_algQPT_nor_iff (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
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
    IsAlgQPT (prodWorstAll ω ErrorCriterion.nor) ↔
      ∃ K : ℝ, ∀ d : ℕ,
        (1 / logPlus (d : ℝ)) * ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ ≤ K := by
  have hC₀_pos := prod_C₀_pos ω w g τ₀ C₀ hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau hw_prod
  let C₁ : ℝ := C₀ * (1 + (Real.log (1 + C₀) + 1) + (1 - τ₀)⁻¹)
  have h1τ₀ : 0 < 1 - τ₀ := sub_pos.mpr hτ1
  have hlogC₀_pos : 0 < Real.log (1 + C₀) := Real.log_pos (by linarith)
  have hC₁_pos : 0 < C₁ := by positivity
  constructor
  · rintro ⟨C, t, hC, ht, hqpt⟩
    obtain ⟨K_lo, c_ent, C_ent, hK_lo, hc_ent, hC_ent, hent⟩ :=
      product_entropy_lower_bound ω w g τ₀ C₀ hg0 hg_anti hg_pos hw_nn hw0 hw1 hwm1 hw_le
        hτ0 hτ1 hw_tau hw_prod
    let C' : ℝ := max 0 (Real.log C)
    refine ⟨max K_lo ((C_ent + C' + 2 * t * (1 + Real.log 2)) / c_ent), fun d ↦ ?_⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [Fin.sum_univ_zero, mul_zero]; exact le_trans hK_lo.le (le_max_left _ _)
    · rw [one_div, inv_mul_le_iff₀ (logPlus_pos (d : ℝ)), mul_comm (logPlus (d : ℝ))]
      rcases hent d hd with hleft | hright
      · exact hleft.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (logPlus_pos _).le)
      · have hn1 : (1 : ℝ) ≤ (prodWorstAll ω ErrorCriterion.nor d (1 / 2) : ℝ) :=
          Nat.one_le_cast.mpr
            (one_le_prodWorstAll ω w hw0 hw_prod ErrorCriterion.nor hd (by norm_num) (by norm_num))
        have hlog_n : Real.log (prodWorstAll ω ErrorCriterion.nor d (1 / 2) : ℝ) ≤
            Real.log C + t * (1 + Real.log (d : ℝ)) * (1 + Real.log 2) := by
          have h1 := Real.log_le_log (by linarith) (hqpt d (1 / 2) hd (by norm_num) (by norm_num))
          rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at h1; simpa using h1
        have h1logd : 1 + Real.log (d : ℝ) ≤ 2 * logPlus (d : ℝ) := by
          linarith [one_le_logPlus (d : ℝ), log_le_logPlus (d : ℝ)]
        have hlog2_nn : 0 ≤ 1 + Real.log 2 := by
          linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
        have ht_le : t * (1 + Real.log (d : ℝ)) * (1 + Real.log 2) ≤
            2 * t * (1 + Real.log 2) * logPlus (d : ℝ) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1logd ht) hlog2_nn).trans_eq
            (by ring)
        have hC_le : C_ent + Real.log C ≤ (C_ent + C') * logPlus (d : ℝ) :=
          (add_le_add le_rfl (le_max_right 0 (Real.log C))).trans
            (le_mul_of_one_le_right (add_nonneg hC_ent.le (le_max_left _ _)) (one_le_logPlus _))
        have hdiv : ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ ≤
            ((C_ent + C' + 2 * t * (1 + Real.log 2)) / c_ent) * logPlus (d : ℝ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc_ent, mul_comm _ c_ent]; linarith
        exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (logPlus_pos _).le)
  · rintro ⟨K₀, hK₀⟩
    let K : ℝ := max 0 K₀
    have hK_nn : 0 ≤ K := le_max_left _ _
    have hK : ∀ d : ℕ, ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ ≤ K * logPlus (d : ℝ) := fun d ↦ by
      have h := hK₀ d
      rw [one_div, inv_mul_le_iff₀ (logPlus_pos (d : ℝ)), mul_comm (logPlus (d : ℝ)) K₀] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (logPlus_pos _).le)
    let M_η : ℝ := 8 / (1 - τ₀) + 2 * Real.log (1 + C₀)
    have hM_η_pos : 0 < M_η := by positivity
    let t : ℝ := 2 * M_η + Real.exp 1 * C₁ * K + C₀ * M_η
    refine ⟨1, t, zero_lt_one, by positivity, fun d ε hd hε hε1 ↦ ?_⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlp_ge1 : 1 ≤ logPlus (d : ℝ) := one_le_logPlus _
    have hlp_pos : 0 < logPlus (d : ℝ) := logPlus_pos _
    let η : ℝ := min ((1 - τ₀) / (8 * logPlus (d : ℝ))) (1 / (2 * Real.log (1 + C₀)))
    let τ : ℝ := 1 - η
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hη_le_a : η ≤ (1 - τ₀) / (8 * logPlus (d : ℝ)) := min_le_left _ _
    have hη_le_b : η ≤ 1 / (2 * Real.log (1 + C₀)) := min_le_right _ _
    have hτ_ge : τ₀ ≤ τ := by
      have : η < 1 - τ₀ := lt_of_le_of_lt hη_le_a ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
      dsimp [τ]; linarith
    have hτ_lt : τ < 1 := by dsimp [τ]; linarith
    have hη_inv_le : η⁻¹ ≤ M_η * logPlus (d : ℝ) := by
      rcases le_total ((1 - τ₀) / (8 * logPlus (d : ℝ))) (1 / (2 * Real.log (1 + C₀))) with
        hle | hle
      · rw [show η = (1 - τ₀) / (8 * logPlus (d : ℝ)) from min_eq_left hle, inv_div]
        exact (mul_le_mul_of_nonneg_right
          (show 8 / (1 - τ₀) ≤ M_η by dsimp [M_η]; linarith) hlp_pos.le).trans_eq' (by ring)
      · rw [show η = 1 / (2 * Real.log (1 + C₀)) from min_eq_right hle, one_div, inv_inv]
        exact (show 2 * Real.log (1 + C₀) ≤ M_η by
          dsimp [M_η]; linarith [show 0 < 8 / (1 - τ₀) by positivity]).trans
          (le_mul_of_one_le_right hM_η_pos.le hlp_ge1)
    have hinfo := product_infoComplexity_le_of_rpow_trace ω w g τ₀ C₀ hg_pos hw_nn hw0 hw_le
      hτ0 hw_tau hw_prod hd hτ_ge hτ_lt ErrorCriterion.nor hε
    rw [show 1 - τ = η by dsimp [τ]; ring, criVal_nor] at hinfo
    let e₀ : ℝ := initialErr ℂ (periodicEmbeddingInfty d (ω d))
    have he₀_pos : 0 < e₀ := initialErr_periodicEmbeddingInfty_pos d hd (ω d)
    have he₀_sq : e₀ ^ 2 = ∏ j : Fin d, prodFactor w j.1 1 := by
      dsimp [e₀]; rw [initialErr_periodicEmbeddingInfty d hd,
        Real.sq_sqrt (tsum_nonneg fun h ↦ inv_nonneg.mpr ((hω_pos d).out h).le)]
      simpa only [Real.rpow_one] using
        (tsum_prod_rpow_eq hg_pos hw_nn hw0 hw_le hτ0 hw_tau hw_prod hτ1.le d).2
    have hZ_pos : ∀ j : Fin d, 0 < prodFactor w j.1 1 := fun j ↦ by
      have hge := prodFactor_ge hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau hτ1.le j.1
      rw [Real.rpow_one] at hge; linarith [hg_pos j.1]
    have hZτ_pos : ∀ j : Fin d, 0 < prodFactor w j.1 τ := fun j ↦ by
      linarith [prodFactor_ge hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau hτ_ge j.1,
        Real.rpow_pos_of_pos (hg_pos j.1) τ]
    have he₀_rpow : e₀ ^ (-(2 * τ) / η) =
        (∏ j : Fin d, prodFactor w j.1 1 ^ τ) ^ (-(1 / η)) := by
      have hprod_nn : 0 ≤ ∏ j : Fin d, prodFactor w j.1 1 :=
        Finset.prod_nonneg fun j _ ↦ (hZ_pos j).le
      have he₀_eq : e₀ = (∏ j : Fin d, prodFactor w j.1 1) ^ (1 / 2 : ℝ) := by
        rw [← he₀_sq, ← Real.rpow_natCast, ← Real.rpow_mul he₀_pos.le]; norm_num
      rw [he₀_eq, ← Real.rpow_mul hprod_nn,
        show (1 / 2 : ℝ) * (-(2 * τ) / η) = τ * -(1 / η) by ring,
        Real.rpow_mul hprod_nn, finset_prod_rpow Finset.univ (fun j _ ↦ (hZ_pos j).le) τ]
    have hprod_ratio :
        e₀ ^ (-(2 * τ) / η) * (∏ j : Fin d, prodFactor w j.1 τ) ^ (1 / η) =
          ∏ j : Fin d, (prodFactor w j.1 τ / prodFactor w j.1 1 ^ τ) ^ (1 / η) := by
      rw [he₀_rpow, Real.rpow_neg (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hZ_pos j).le _),
        mul_comm, ← div_eq_mul_inv,
        ← Real.div_rpow (Finset.prod_nonneg fun j _ ↦ (hZτ_pos j).le)
          (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hZ_pos j).le _),
        ← Finset.prod_div_distrib, finset_prod_rpow Finset.univ
          (fun j _ ↦ div_nonneg (hZτ_pos j).le (Real.rpow_nonneg (hZ_pos j).le _)) (1 / η)]
    have hprod_le : ∏ j : Fin d, (prodFactor w j.1 τ / prodFactor w j.1 1 ^ τ) ^ (1 / η) ≤
        Real.exp ((Real.exp 1 * C₁ * K + C₀ * M_η) * logPlus (d : ℝ)) := by
      have hfac_rpow : ∀ j : Fin d,
          (prodFactor w j.1 τ / prodFactor w j.1 1 ^ τ) ^ (1 / η) ≤
            Real.exp (Real.exp 1 * C₁ * (g j.1 * logPlus (g j.1)⁻¹) +
              η⁻¹ * C₀ * (d : ℝ) ^ (-7 : ℝ)) := fun j ↦ by
        have h1 := Real.rpow_le_rpow
          (div_nonneg (hZτ_pos j).le (Real.rpow_nonneg (hZ_pos j).le _))
          (algQPT_coord_ratio ω w g τ₀ C₀ hg0 hg_anti hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hτ1
            hw_tau hw_prod hd hη_pos hη_le_a hη_le_b j.1) (by positivity : 0 ≤ 1 / η)
        rw [← Real.exp_mul] at h1
        exact (show (Real.exp 1 * η * C₁ * g j.1 * logPlus (g j.1)⁻¹ +
          C₀ * (d : ℝ) ^ (-7 : ℝ)) * (1 / η) = Real.exp 1 * C₁ * (g j.1 * logPlus (g j.1)⁻¹) +
          η⁻¹ * C₀ * (d : ℝ) ^ (-7 : ℝ) by field_simp [hη_pos.ne']) ▸ h1
      have hprod_exp := (finset_prod_le_prod_of_nonneg Finset.univ
        (fun j _ ↦ Real.rpow_nonneg
          (div_nonneg (hZτ_pos j).le (Real.rpow_nonneg (hZ_pos j).le _)) _)
        fun j _ ↦ hfac_rpow j).trans_eq (Real.exp_sum Finset.univ _).symm
      have hsum_le : ∑ j : Fin d, (Real.exp 1 * C₁ * (g j.1 * logPlus (g j.1)⁻¹) +
            η⁻¹ * C₀ * (d : ℝ) ^ (-7 : ℝ)) ≤
          (Real.exp 1 * C₁ * K + C₀ * M_η) * logPlus (d : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have h1 := mul_le_mul_of_nonneg_left (hK d) (mul_nonneg (Real.exp_pos 1).le hC₁_pos.le)
        have hd_pow_le : (d : ℝ) * (d : ℝ) ^ (-7 : ℝ) ≤ 1 := by
          rw [show (d : ℝ) * (d : ℝ) ^ (-7 : ℝ) = (d : ℝ) ^ (-6 : ℝ) by
            conv_lhs => lhs; rw [← Real.rpow_one (d : ℝ)]
            rw [← Real.rpow_add hd_pos]; norm_num, Real.rpow_neg hd_pos.le]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow hd_ge1 (by norm_num))
        have h2 : (d : ℝ) * (η⁻¹ * C₀ * (d : ℝ) ^ (-7 : ℝ)) ≤ C₀ * M_η * logPlus (d : ℝ) := by
          calc _ = (η⁻¹ * C₀) * ((d : ℝ) * (d : ℝ) ^ (-7 : ℝ)) := by ring
            _ ≤ (M_η * logPlus (d : ℝ) * C₀) * 1 := mul_le_mul
                (mul_le_mul_of_nonneg_right hη_inv_le hC₀_pos.le) hd_pow_le (by positivity)
                (by positivity)
            _ = C₀ * M_η * logPlus (d : ℝ) := by ring
        linarith
      exact hprod_exp.trans (Real.exp_le_exp.mpr hsum_le)
    have hε_eq : ε ^ (-(2 * τ) / η) = Real.exp ((2 * τ / η) * Real.log ε⁻¹) := by
      rw [Real.rpow_def_of_pos hε, Real.log_inv]; congr 1; ring
    have hlp_le : logPlus (d : ℝ) ≤ 1 + Real.log (d : ℝ) := by
      rw [logPlus_def]; exact max_le (by linarith [Real.log_nonneg hd_ge1]) (by linarith)
    have hexp_total :
        (2 * τ / η) * Real.log ε⁻¹ + (Real.exp 1 * C₁ * K + C₀ * M_η) * logPlus (d : ℝ) ≤
          t * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹) := by
      have h1 : 2 * τ / η ≤ 2 * M_η * logPlus (d : ℝ) := by
        rw [div_eq_mul_inv]
        exact (mul_le_mul (by dsimp [τ]; linarith : 2 * τ ≤ 2) hη_inv_le
          (inv_nonneg.mpr hη_pos.le) zero_le_two).trans_eq (by ring)
      have hlog_ε_nn : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)
      have hterm1 : (2 * τ / η) * Real.log ε⁻¹ ≤
          (2 * M_η) * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹) := calc
        _ ≤ (2 * M_η * logPlus (d : ℝ)) * (1 + Real.log ε⁻¹) :=
            mul_le_mul h1 (by linarith) hlog_ε_nn (mul_nonneg (by positivity) hlp_pos.le)
        _ ≤ (2 * M_η * (1 + Real.log (d : ℝ))) * (1 + Real.log ε⁻¹) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlp_le (by positivity)) (by linarith)
        _ = (2 * M_η) * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹) := by ring
      have hck_nn : 0 ≤ Real.exp 1 * C₁ * K + C₀ * M_η := by positivity
      have hterm2 : (Real.exp 1 * C₁ * K + C₀ * M_η) * logPlus (d : ℝ) ≤
          (Real.exp 1 * C₁ * K + C₀ * M_η) * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹) :=
        (mul_le_mul_of_nonneg_left hlp_le hck_nn).trans (le_mul_of_one_le_right
          (mul_nonneg hck_nn (by linarith [Real.log_nonneg hd_ge1])) (by linarith))
      linarith [show (2 * M_η) * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹) +
        (Real.exp 1 * C₁ * K + C₀ * M_η) * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹) =
        t * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹) by dsimp [t]; ring]
    calc (prodWorstAll ω ErrorCriterion.nor d ε : ℝ)
        ≤ ε ^ (-(2 * τ) / η) *
            (e₀ ^ (-(2 * τ) / η) * (∏ j : Fin d, prodFactor w j.1 τ) ^ (1 / η)) := by linarith
      _ = ε ^ (-(2 * τ) / η) *
            ∏ j : Fin d, (prodFactor w j.1 τ / prodFactor w j.1 1 ^ τ) ^ (1 / η) := by
          rw [hprod_ratio]
      _ ≤ Real.exp ((2 * τ / η) * Real.log ε⁻¹ +
            (Real.exp 1 * C₁ * K + C₀ * M_η) * logPlus (d : ℝ)) := by
          rw [hε_eq, Real.exp_add]; exact mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ ≤ 1 * Real.exp (t * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹)) := by
          rw [one_mul]; exact Real.exp_le_exp.mpr hexp_total

end AlgQPT

/-! ### 3. `ALG-SPT` and `ALG-PT` Characterizations Under `abs` and `nor` -/

section AlgSPTPT

/-- Characterization of `ALG-SPT` and `ALG-PT` under `ErrorCriterion.abs` and
`ErrorCriterion.nor` for abstract product-weight periodic spaces. -/
theorem product_algSPT_pt_iff (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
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
    (IsAlgSPT (prodWorstAll ω ErrorCriterion.abs) ↔
      (1 : EReal) <
        Filter.liminf (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
    (IsAlgSPT (prodWorstAll ω ErrorCriterion.nor) ↔
      (1 : EReal) <
        Filter.liminf (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
    (IsAlgPT (prodWorstAll ω ErrorCriterion.abs) ↔
      (1 : EReal) <
        Filter.liminf (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
    (IsAlgPT (prodWorstAll ω ErrorCriterion.nor) ↔
      (1 : EReal) <
        Filter.liminf (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) := by
  have hC₀_pos := prod_C₀_pos ω w g τ₀ C₀ hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau hw_prod
  have hSPT_of_lim : ((1 : EReal) < Filter.liminf
      (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) →
      IsAlgSPT (prodWorstAll ω ErrorCriterion.abs) := by
    intro hlim
    obtain ⟨α, hα, hev⟩ := (ereal_one_lt_liminf_log_div_iff g).mp hlim
    let τ : ℝ := max τ₀ ((1 + α⁻¹) / 2)
    have hα_pos : 0 < α := by linarith
    have hτ_ge : τ₀ ≤ τ := le_max_left _ _
    have hτ_lt : τ < 1 := max_lt hτ1 (by linarith [inv_lt_one_of_one_lt₀ hα])
    have hτ_pos : 0 < τ := lt_of_lt_of_le hτ0 hτ_ge
    have hατ : 1 < α * τ := by
      have hmul := mul_le_mul_of_nonneg_left (le_max_right τ₀ ((1 + α⁻¹) / 2)) hα_pos.le
      rw [show α * ((1 + α⁻¹) / 2) = (α + 1) / 2 by field_simp [hα_pos.ne']] at hmul; linarith
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop 2))
    have hsum_tail : Summable fun k : ℕ ↦ ((k + J : ℕ) : ℝ) ^ (-(α * τ)) :=
      ((summable_nat_add_iff J).mpr ((Real.summable_nat_rpow_inv (p := α * τ)).mpr hατ)).congr
        fun k ↦ (Real.rpow_neg (Nat.cast_nonneg _) _).symm
    have hsum_gτ : Summable fun j : ℕ ↦ g j ^ τ := by
      refine (summable_nat_add_iff J).mp (hsum_tail.of_nonneg_of_le
        (fun k ↦ Real.rpow_nonneg (hg_pos _).le τ) fun k ↦ ?_)
      have hkj := hJ (k + J) (Nat.le_add_left J k)
      have hkj_pos : (0 : ℝ) < ((k + J : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + J)
      calc g (k + J) ^ τ ≤ (((k + J : ℕ) : ℝ) ^ (-α)) ^ τ := Real.rpow_le_rpow (hg_pos _).le
            (le_rpow_neg_of_log_inv_ge (hg_pos (k + J)) hkj_pos hkj.1) hτ_pos.le
        _ = ((k + J : ℕ) : ℝ) ^ (-(α * τ)) := by rw [← Real.rpow_mul hkj_pos.le]; congr 1; ring
    let S_g : ℝ := ∑' j : ℕ, g j ^ τ
    let C : ℝ := Real.exp (C₀ * S_g / (1 - τ))
    let p : ℝ := (2 * τ) / (1 - τ)
    refine ⟨C, p, Real.exp_pos _, by positivity, fun d ε hd hε hε1 ↦ ?_⟩
    have hinfo := product_infoComplexity_le_of_rpow_trace ω w g τ₀ C₀ hg_pos hw_nn hw0 hw_le
      hτ0 hw_tau hw_prod hd hτ_ge hτ_lt ErrorCriterion.abs hε
    rw [criVal_abs, Real.one_rpow, mul_one] at hinfo
    have hZ_pos : ∀ j : Fin d, 0 < prodFactor w j.1 τ := fun j ↦ by
      linarith [prodFactor_ge hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau hτ_ge j.1,
        Real.rpow_pos_of_pos (hg_pos j.1) τ]
    have hsum_fin : ∑ j : Fin d, g j.1 ^ τ ≤ S_g := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ g k ^ τ) d]
      exact hsum_gτ.sum_le_tsum (Finset.range d) fun k _ ↦ Real.rpow_nonneg (hg_pos k).le τ
    have hprod_le : ∏ j : Fin d, prodFactor w j.1 τ ≤ Real.exp (C₀ * S_g) := calc
      _ ≤ ∏ j : Fin d, Real.exp (C₀ * g j.1 ^ τ) :=
          finset_prod_le_prod_of_nonneg Finset.univ (fun j _ ↦ (hZ_pos j).le) fun j _ ↦ by
            linarith [prodFactor_le hg_pos hw_nn hw0 hw_le hτ0 hw_tau hτ_ge j.1,
              Real.add_one_le_exp (C₀ * g j.1 ^ τ)]
      _ = Real.exp (C₀ * ∑ j : Fin d, g j.1 ^ τ) := by
          rw [← Real.exp_sum Finset.univ, ← Finset.mul_sum]
      _ ≤ Real.exp (C₀ * S_g) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_fin hC₀_pos.le)
    have hprod_rpow : (∏ j : Fin d, prodFactor w j.1 τ) ^ (1 / (1 - τ)) ≤ C :=
      (Real.rpow_le_rpow (Finset.prod_nonneg fun j _ ↦ (hZ_pos j).le) hprod_le
        (by positivity)).trans_eq (by rw [← Real.exp_mul]; dsimp [C]; congr 1; ring)
    have hε_eq : ε ^ (-p) = ε⁻¹ ^ p := by rw [Real.rpow_neg hε.le, Real.inv_rpow hε.le]
    calc (prodWorstAll ω ErrorCriterion.abs d ε : ℝ)
        ≤ ε ^ (-(2 * τ) / (1 - τ)) * (∏ j : Fin d, prodFactor w j.1 τ) ^ (1 / (1 - τ)) := hinfo
      _ = (∏ j : Fin d, prodFactor w j.1 τ) ^ (1 / (1 - τ)) * ε⁻¹ ^ p := by
          rw [show -(2 * τ) / (1 - τ) = -p by dsimp [p]; ring, hε_eq, mul_comm]
      _ ≤ C * ε⁻¹ ^ p := mul_le_mul_of_nonneg_right hprod_rpow (by positivity)
  have hlim_of_PT : IsAlgPT (prodWorstAll ω ErrorCriterion.nor) → ((1 : EReal) < Filter.liminf
      (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) := fun hpt ↦
    product_algPT_nor_liminf_gt_one ω w g τ₀ C₀ hg0 hg_anti hg_pos hw_nn hw0 hw1 hwm1 hw_le
      hτ0 hτ1 hw_tau hw_prod hpt ((product_algQPT_nor_iff ω w g τ₀ C₀ hg0 hg_anti hg_pos hw_nn
        hw0 hw1 hwm1 hw_le hτ0 hτ1 hw_tau hw_prod).mp (isAlgQPT_of_isAlgPT _ hpt))
  have hSPT_nor : IsAlgSPT (prodWorstAll ω ErrorCriterion.nor) ↔ (1 : EReal) <
      Filter.liminf (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop :=
    ⟨fun h ↦ hlim_of_PT (isAlgPT_of_isAlgSPT _ h),
      fun h ↦ isAlgSPT_nor_of_abs ω w hw0 hw_prod (hSPT_of_lim h)⟩
  exact ⟨⟨fun h ↦ hlim_of_PT (isAlgPT_of_isAlgSPT _ (isAlgSPT_nor_of_abs ω w hw0 hw_prod h)),
      hSPT_of_lim⟩, hSPT_nor,
    ⟨fun h ↦ hlim_of_PT (isAlgPT_nor_of_abs ω w hw0 hw_prod h),
      fun h ↦ isAlgPT_of_isAlgSPT _ (hSPT_of_lim h)⟩,
    ⟨hlim_of_PT, fun h ↦ isAlgPT_of_isAlgSPT _ (hSPT_nor.mpr h)⟩⟩

end AlgSPTPT

/-! ### 4. `ALG-UWT` Characterization Under `abs` and `nor` -/

section AlgUWT

/-- Characterization of `ALG-UWT` under `ErrorCriterion.abs` and `ErrorCriterion.nor` for
abstract product-weight periodic spaces: `IsAlgUWT` holds iff
`1 ≤ liminf_{j → ∞} ln(1 / g_j) / ln j`. -/
theorem product_algUWT_iff (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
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
    (IsAlgUWT (prodWorstAll ω ErrorCriterion.abs) ↔
      (1 : EReal) ≤
        Filter.liminf (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
    (IsAlgUWT (prodWorstAll ω ErrorCriterion.nor) ↔
      (1 : EReal) ≤
        Filter.liminf (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) := by
  have hC₀_pos := prod_C₀_pos ω w g τ₀ C₀ hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau hw_prod
  have hUWT_abs_of_lim :
      ((1 : EReal) ≤ Filter.liminf
        (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) →
      IsAlgUWT (prodWorstAll ω ErrorCriterion.abs) := by
    intro hlim α β hα hβ
    let β' : ℝ := min (1 / 2) (β / 2)
    let α₀ : ℝ := 1 - β' / 2
    let τ : ℝ := max τ₀ (1 - β' / 2)
    let r : ℝ := τ * α₀
    have hβ'_pos : 0 < β' := lt_min (by norm_num) (half_pos hβ)
    have hα₀_pos : 0 < α₀ := by dsimp [α₀]; linarith [min_le_left (1 / 2 : ℝ) (β / 2)]
    have hα₀_lt1 : α₀ < 1 := by dsimp [α₀]; linarith
    have hτ_ge : τ₀ ≤ τ := le_max_left _ _
    have hτ_lt : τ < 1 := max_lt hτ1 hα₀_lt1
    have hτ_pos : 0 < τ := lt_of_lt_of_le hτ0 hτ_ge
    have h1τ : 0 < 1 - τ := sub_pos.mpr hτ_lt
    have hr_gt : 1 - β' < r := by
      have h1 : α₀ * α₀ ≤ τ * α₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hα₀_pos.le
      have h2 : 1 - β' < α₀ * α₀ := by dsimp [α₀]; nlinarith [sq_pos_of_pos (half_pos hβ'_pos)]
      exact h2.trans_le h1
    have hr_pos : 0 < r := by linarith [min_le_left (1 / 2 : ℝ) (β / 2)]
    have hr_lt1 : r < 1 := by
      have h1 := mul_lt_mul' hτ_lt.le hα₀_lt1 hα₀_pos.le zero_lt_one; linarith
    have h1r_lt_β : 1 - r < β := by
      linarith [lt_of_le_of_lt (min_le_right (1 / 2 : ℝ) (β / 2)) (half_lt_self hβ)]
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
      (((ereal_one_le_liminf_log_div_iff g).mp hlim α₀ hα₀_lt1).and (Filter.eventually_ge_atTop 1))
    let c₁ : ℝ := ((2 * τ) / (1 - τ)) * (α / 2)⁻¹
    let c₂ : ℝ := (1 - τ)⁻¹ * C₀ * (1 - r)⁻¹
    let c₃ : ℝ := (1 - τ)⁻¹ * C₀ * (J : ℝ)
    intro δ hδ
    obtain ⟨M, hM⟩ := stwt_ratio_lt_of_bound (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
      (by positivity) (by positivity) (by positivity) (half_pos hα) (half_lt_self hα)
      (sub_pos.mpr hr_lt1) h1r_lt_β δ hδ
    refine ⟨M, fun d ε hd hε hε1 hlarge ↦ abs_div_stwt_lt_of_log_lt ω w hw0 hw_prod hd hε hε1 ?_⟩
    have hlog_ub := product_log_nAbs_le_of_rpow ω w g τ₀ C₀ hg_pos hw_nn hw0 hw1 hwm1 hw_le
      hτ0 hw_tau hw_prod hd hτ_ge hτ_lt hε hε1
    have hlog_ε := log_le_inv_mul_rpow ((one_le_inv₀ hε).mpr hε1.le) (half_pos hα)
    have hsum_gτ : ∑ j : Fin d, g j.1 ^ τ ≤ (J : ℝ) + (1 - r)⁻¹ * (d : ℝ) ^ (1 - r) := by
      have hterm_le : ∀ j : ℕ, g j ^ τ ≤
          (if j < J then (1 : ℝ) else 0) + (if 1 ≤ j then (j : ℝ) ^ (-r) else 0) := fun j ↦ by
        by_cases hj : j < J
        · have hnn : 0 ≤ if 1 ≤ j then (j : ℝ) ^ (-r) else 0 := by
            split_ifs <;> [exact Real.rpow_nonneg (Nat.cast_nonneg _) _; exact le_rfl]
          have hg1 := Real.rpow_le_one (hg_pos j).le ((hg_anti (Nat.zero_le j)).trans hg0) hτ_pos.le
          rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hj nh)]; linarith
        · have hj_spec := hJ j (not_lt.mp hj)
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_spec.2
          have hgτ_pow : g j ^ τ ≤ (j : ℝ) ^ (-r) := calc
            g j ^ τ ≤ ((j : ℝ) ^ (-α₀)) ^ τ := Real.rpow_le_rpow (hg_pos j).le
              (le_rpow_neg_of_log_inv_ge (hg_pos j) hj_pos hj_spec.1) hτ_pos.le
            _ = (j : ℝ) ^ (-r) := by rw [← Real.rpow_mul hj_pos.le]; dsimp [r]; congr 1; ring
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
            ite_eq_left_iff.mpr (fun h ↦ absurd hj_spec.2 h), zero_add]; exact hgτ_pow
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ g j ^ τ) d]
      refine (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans ?_
      rw [Finset.sum_add_distrib]
      exact add_le_add (sum_ite_lt_le d J) (sum_ite_ge_one_rpow_le hr_pos hr_lt1 d)
    have hsum_C₀ : ∑ j : Fin d, C₀ * g j.1 ^ τ ≤
        C₀ * (J : ℝ) + C₀ * (1 - r)⁻¹ * (d : ℝ) ^ (1 - r) := by
      rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hsum_gτ hC₀_pos.le).trans_eq (by ring)
    have hpart1 : ((2 * τ) / (1 - τ)) * Real.log ε⁻¹ ≤ c₁ * ε⁻¹ ^ (α / 2) :=
      (mul_le_mul_of_nonneg_left hlog_ε (by positivity)).trans_eq (by dsimp [c₁]; ring)
    have hpart2 : (1 - τ)⁻¹ * ∑ j : Fin d, C₀ * g j.1 ^ τ ≤ c₂ * (d : ℝ) ^ (1 - r) + c₃ :=
      (mul_le_mul_of_nonneg_left hsum_C₀ (inv_nonneg.mpr h1τ.le)).trans_eq (by dsimp [c₂, c₃]; ring)
    exact (by linarith : Real.log (prodWorstAll ω ErrorCriterion.abs d ε : ℝ) ≤
      c₁ * ε⁻¹ ^ (α / 2) + c₂ * (d : ℝ) ^ (1 - r) + c₃).trans_lt (hM d ε hd hε hε1 hlarge)
  have hlim_of_UWT : IsAlgUWT (prodWorstAll ω ErrorCriterion.nor) →
      ((1 : EReal) ≤ Filter.liminf
        (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop) := by
    intro huwt; by_contra hnot
    rw [ereal_one_le_liminf_log_div_iff] at hnot; push Not at hnot
    obtain ⟨α, hα_lt1, hfreq0⟩ := hnot
    let α' : ℝ := max (1 / 2) α
    let β : ℝ := (1 - α') / 2
    have hα'_lt1 : α' < 1 := max_lt (by norm_num) hα_lt1
    have hα'_pos : 0 < α' := by linarith [le_max_left (1 / 2 : ℝ) α]
    have hβ_pos : 0 < β := by dsimp [β]; linarith
    have hfreq1 : ∃ᶠ j : ℕ in atTop, Real.log (g j)⁻¹ < α * Real.log (j : ℝ) := by
      simpa [Filter.Frequently] using hfreq0
    refine stwt_nor_contra_of_rpow_sum ω w g τ₀ C₀ hg0 hg_anti hg_pos hw_nn hw0 hw1 hwm1 hw_le
      hτ0 hτ1 hw_tau hw_prod hβ_pos zero_lt_one (huwt 1 β zero_lt_one hβ_pos) fun d₀ ↦ ?_
    obtain ⟨j₀, hj₀_ge, hj₀_lt⟩ := Filter.frequently_atTop.mp hfreq1 (max 2 d₀)
    let d : ℕ := j₀ + 1
    have hj₀_2 : 2 ≤ j₀ := (le_max_left 2 d₀).trans hj₀_ge
    have hd : 1 ≤ d := by omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hj₀_pos : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast (by omega : 0 < j₀)
    have hlog_j₀_nn : 0 ≤ Real.log (j₀ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j₀))
    have hg_j₀_gt : (j₀ : ℝ) ^ (-α') < g j₀ := by
      have h1 : Real.log (g j₀)⁻¹ < α' * Real.log (j₀ : ℝ) :=
        hj₀_lt.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_j₀_nn)
      rw [Real.log_inv] at h1
      have h2 := Real.exp_lt_exp.mpr (by linarith : -α' * Real.log (j₀ : ℝ) < Real.log (g j₀))
      rwa [Real.exp_log (hg_pos j₀), mul_comm, ← Real.rpow_def_of_pos hj₀_pos] at h2
    have hg_coord_ge : ∀ j : Fin d, (d : ℝ) ^ (-α') ≤ g j.1 := fun j ↦ by
      have hpow_le : (d : ℝ) ^ (-α') ≤ (j₀ : ℝ) ^ (-α') := by
        rw [Real.rpow_neg hd_pos.le, Real.rpow_neg hj₀_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hj₀_pos α')
          (Real.rpow_le_rpow hj₀_pos.le (by exact_mod_cast (by omega : j₀ ≤ d)) hα'_pos.le)
      exact hpow_le.trans (hg_j₀_gt.le.trans (hg_anti (by omega : j.1 ≤ j₀)))
    have hsum_ge : (d : ℝ) ^ (1 - α') ≤ ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ := calc
      (d : ℝ) ^ (1 - α') = (d : ℝ) * (d : ℝ) ^ (-α') := by
          conv_lhs => rw [show 1 - α' = 1 + (-α') by ring, Real.rpow_add hd_pos, Real.rpow_one]
      _ = ∑ _j : Fin d, (d : ℝ) ^ (-α') := by simp
      _ ≤ ∑ j : Fin d, g j.1 := Finset.sum_le_sum fun j _ ↦ hg_coord_ge j
      _ ≤ ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ :=
          Finset.sum_le_sum fun j _ ↦ le_mul_of_one_le_right (hg_pos j.1).le (one_le_logPlus _)
    have hd_β_le : (d : ℝ) ^ β ≤ (d : ℝ) ^ (1 - α') := by
      rw [show (d : ℝ) ^ (1 - α') = (d : ℝ) ^ β * (d : ℝ) ^ β by
        rw [← Real.rpow_add hd_pos]; dsimp [β]; congr 1; ring]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hd_pos.le _)
        (Real.one_le_rpow (by exact_mod_cast hd) hβ_pos.le)
    exact ⟨d, (le_max_right 2 d₀).trans (hj₀_ge.trans (Nat.le_succ j₀)),
      (one_mul ((d : ℝ) ^ β)).symm ▸ hd_β_le.trans hsum_ge⟩
  exact ⟨⟨fun h ↦ hlim_of_UWT fun α β hα hβ ↦ algSTWT_nor_of_abs ω w hw0 hw_prod (h α β hα hβ),
      hUWT_abs_of_lim⟩,
    ⟨hlim_of_UWT, fun h α β hα hβ ↦
      algSTWT_nor_of_abs ω w hw0 hw_prod (hUWT_abs_of_lim h α β hα hβ)⟩⟩

end AlgUWT

/-! ### 5. Unconditional `ALG-(s, t)-WT` for `t > 1` -/

section AlgSTWTGtOne

/-- Unconditional `ALG-(s, t)-WT` for `s > 0` and `t > 1` on abstract product-weight periodic
spaces under both `ErrorCriterion.abs` and `ErrorCriterion.nor`. -/
theorem product_algSTWT_gt_one (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [hω_pos : ∀ d, Fact (∀ h, 0 < ω d h ^ 2)]
    [hω_sum : ∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (w : ℕ → ℤ → ℝ) (g : ℕ → ℝ) (τ₀ C₀ : ℝ)
    (hg0 : g 0 ≤ 1) (hg_anti : Antitone g) (hg_pos : ∀ j, 0 < g j)
    (hw_nn : ∀ j m, 0 ≤ w j m) (hw0 : ∀ j, w j 0 = 1) (hw1 : ∀ j, w j 1 = g j)
    (hwm1 : ∀ j, w j (-1) = g j) (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j)
    (hτ0 : 0 < τ₀) (hτ1 : τ₀ < 1)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    (star : ErrorCriterion) {s t : ℝ} (hs : 0 < s) (ht : 1 < t) :
    IsAlgSTWT (prodWorstAll ω star) s t := by
  have hC₀_pos := prod_C₀_pos ω w g τ₀ C₀ hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau hw_prod
  have h1τ₀ : 0 < 1 - τ₀ := sub_pos.mpr hτ1
  have habs : IsAlgSTWT (prodWorstAll ω ErrorCriterion.abs) s t := by
    let c₁ : ℝ := ((2 * τ₀) / (1 - τ₀)) * (s / 2)⁻¹
    let c₂ : ℝ := (1 - τ₀)⁻¹ * C₀
    intro δ hδ
    obtain ⟨M, hM⟩ := stwt_ratio_lt_of_bound (c₁ := c₁) (c₂ := c₂) (c₃ := 0)
      (by positivity) (by positivity) le_rfl (half_pos hs) (half_lt_self hs) zero_lt_one ht δ hδ
    refine ⟨M, fun d ε hd hε hε1 hlarge ↦ abs_div_stwt_lt_of_log_lt ω w hw0 hw_prod hd hε hε1 ?_⟩
    have hlog_ub := product_log_nAbs_le_of_rpow ω w g τ₀ C₀ hg_pos hw_nn hw0 hw1 hwm1 hw_le
      hτ0 hw_tau hw_prod hd le_rfl hτ1 hε hε1
    have hlog_ε := log_le_inv_mul_rpow ((one_le_inv₀ hε).mpr hε1.le) (half_pos hs)
    have hsum_g : ∑ j : Fin d, C₀ * g j.1 ^ τ₀ ≤ C₀ * (d : ℝ) ^ (1 : ℝ) := calc
      _ ≤ ∑ _j : Fin d, C₀ := Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right hC₀_pos.le
        (Real.rpow_le_one (hg_pos j.1).le ((hg_anti (Nat.zero_le j.1)).trans hg0) hτ0.le)
      _ = C₀ * (d : ℝ) ^ (1 : ℝ) := by simp [Real.rpow_one]; ring
    have hpart1 : ((2 * τ₀) / (1 - τ₀)) * Real.log ε⁻¹ ≤ c₁ * ε⁻¹ ^ (s / 2) :=
      (mul_le_mul_of_nonneg_left hlog_ε (by positivity)).trans_eq (by dsimp [c₁]; ring)
    have hpart2 : (1 - τ₀)⁻¹ * ∑ j : Fin d, C₀ * g j.1 ^ τ₀ ≤ c₂ * (d : ℝ) ^ (1 : ℝ) :=
      (mul_le_mul_of_nonneg_left hsum_g (inv_nonneg.mpr h1τ₀.le)).trans_eq (by dsimp [c₂]; ring)
    exact (by linarith : Real.log (prodWorstAll ω ErrorCriterion.abs d ε : ℝ) ≤
      c₁ * ε⁻¹ ^ (s / 2) + c₂ * (d : ℝ) ^ (1 : ℝ) + 0).trans_lt (hM d ε hd hε hε1 hlarge)
  cases star with
  | abs => exact habs
  | nor => exact algSTWT_nor_of_abs ω w hw0 hw_prod habs

end AlgSTWTGtOne

/-! ### 6. `ALG-WT` and `ALG-(s, 1)-WT` Characterization -/

section AlgWT

/-- Characterization of `ALG-(s, 1)-WT` (`s > 0`) and `ALG-WT` under `ErrorCriterion.abs` and
`ErrorCriterion.nor`: tractability holds iff `g j → 0`. -/
theorem product_algWT_iff (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [hω_pos : ∀ d, Fact (∀ h, 0 < ω d h ^ 2)]
    [hω_sum : ∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (w : ℕ → ℤ → ℝ) (g : ℕ → ℝ) (τ₀ C₀ : ℝ)
    (hg0 : g 0 ≤ 1) (hg_anti : Antitone g) (hg_pos : ∀ j, 0 < g j)
    (hw_nn : ∀ j m, 0 ≤ w j m) (hw0 : ∀ j, w j 0 = 1) (hw1 : ∀ j, w j 1 = g j)
    (hwm1 : ∀ j, w j (-1) = g j) (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j)
    (hτ0 : 0 < τ₀) (hτ1 : τ₀ < 1)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    {s : ℝ} (hs : 0 < s) :
    (IsAlgSTWT (prodWorstAll ω ErrorCriterion.abs) s 1 ↔ Tendsto g atTop (𝓝 0)) ∧
    (IsAlgWT (prodWorstAll ω ErrorCriterion.abs) ↔ Tendsto g atTop (𝓝 0)) ∧
    (IsAlgSTWT (prodWorstAll ω ErrorCriterion.nor) s 1 ↔ Tendsto g atTop (𝓝 0)) ∧
    (IsAlgWT (prodWorstAll ω ErrorCriterion.nor) ↔ Tendsto g atTop (𝓝 0)) := by
  have hC₀_pos := prod_C₀_pos ω w g τ₀ C₀ hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau hw_prod
  have h1τ₀ : 0 < 1 - τ₀ := sub_pos.mpr hτ1
  have habs_of_lim : Tendsto g atTop (𝓝 0) →
      ∀ {s' : ℝ}, 0 < s' → IsAlgSTWT (prodWorstAll ω ErrorCriterion.abs) s' 1 := by
    intro hlim s' hs' δ hδ
    let η : ℝ := (δ / 3) * (1 - τ₀) / C₀
    have hη_pos : 0 < η := by positivity
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hlim (η ^ τ₀⁻¹) (Real.rpow_pos_of_pos hη_pos _)
    have hJ_bd : ∀ j, J ≤ j → g j ^ τ₀ ≤ η := fun j hj ↦ by
      have h1 : g j < η ^ τ₀⁻¹ := by
        simpa only [Real.dist_eq, sub_zero, abs_of_pos (hg_pos j)] using hJ j hj
      calc g j ^ τ₀ ≤ (η ^ τ₀⁻¹) ^ τ₀ := Real.rpow_le_rpow (hg_pos j).le h1.le hτ0.le
        _ = η := by rw [← Real.rpow_mul hη_pos.le, inv_mul_cancel₀ hτ0.ne', Real.rpow_one]
    let c₁ : ℝ := ((2 * τ₀) / (1 - τ₀)) * (s' / 2)⁻¹
    let c₃ : ℝ := (1 - τ₀)⁻¹ * C₀ * (J : ℝ)
    obtain ⟨M, hM⟩ := stwt_ratio_lt_of_bound (c₁ := c₁) (c₂ := 0) (c₃ := c₃)
      (by positivity) le_rfl (by positivity) (half_pos hs') (half_lt_self hs')
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (δ / 3) (by positivity)
    refine ⟨M, fun d ε hd hε hε1 hlarge ↦ abs_div_stwt_lt_of_log_lt ω w hw0 hw_prod hd hε hε1 ?_⟩
    have hlog_ub := product_log_nAbs_le_of_rpow ω w g τ₀ C₀ hg_pos hw_nn hw0 hw1 hwm1 hw_le
      hτ0 hw_tau hw_prod hd le_rfl hτ1 hε hε1
    have hlog_ε := log_le_inv_mul_rpow ((one_le_inv₀ hε).mpr hε1.le) (half_pos hs')
    have hsum_gτ : ∑ j : Fin d, g j.1 ^ τ₀ ≤ (J : ℝ) + η * (d : ℝ) := by
      have hterm : ∀ j : ℕ, g j ^ τ₀ ≤ (if j < J then (1 : ℝ) else 0) + η := fun j ↦ by
        by_cases hj : j < J
        · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hj nh]
          linarith [Real.rpow_le_one (hg_pos j).le ((hg_anti (Nat.zero_le j)).trans hg0) hτ0.le]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, zero_add]; exact hJ_bd j (not_lt.mp hj)
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ g j ^ τ₀) d]
      refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith [sum_ite_lt_le d J]
    have hpart1 : ((2 * τ₀) / (1 - τ₀)) * Real.log ε⁻¹ ≤ c₁ * ε⁻¹ ^ (s' / 2) :=
      (mul_le_mul_of_nonneg_left hlog_ε (by positivity)).trans_eq (by dsimp [c₁]; ring)
    have hpart2 : (1 - τ₀)⁻¹ * ∑ j : Fin d, C₀ * g j.1 ^ τ₀ ≤ c₃ + (δ / 3) * (d : ℝ) := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_gτ hC₀_pos.le)
        (inv_nonneg.mpr h1τ₀.le)).trans_eq (by dsimp [c₃, η]; field_simp [h1τ₀.ne', hC₀_pos.ne'])
    have hsub1 := hM d ε hd hε hε1 hlarge
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hden_pos : 0 < ε⁻¹ ^ s' + (d : ℝ) ^ (1 : ℝ) := by positivity
    have hsub2 : (δ / 3) * (d : ℝ) ≤ (δ / 3) * (ε⁻¹ ^ s' + (d : ℝ) ^ (1 : ℝ)) := by
      rw [Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    calc Real.log (prodWorstAll ω ErrorCriterion.abs d ε : ℝ)
        ≤ c₁ * ε⁻¹ ^ (s' / 2) + 0 * (d : ℝ) ^ (1 / 2 : ℝ) + c₃ + (δ / 3) * (d : ℝ) := by linarith
      _ < (δ / 3) * (ε⁻¹ ^ s' + (d : ℝ) ^ (1 : ℝ)) +
            (δ / 3) * (ε⁻¹ ^ s' + (d : ℝ) ^ (1 : ℝ)) := add_lt_add_of_lt_of_le hsub1 hsub2
      _ = ((2 / 3 : ℝ) * δ) * (ε⁻¹ ^ s' + (d : ℝ) ^ (1 : ℝ)) := by ring
      _ < δ * (ε⁻¹ ^ s' + (d : ℝ) ^ (1 : ℝ)) := mul_lt_mul_of_pos_right (by linarith) hden_pos
  have hlim_of_nor : ∀ {s' : ℝ}, 0 < s' →
      IsAlgSTWT (prodWorstAll ω ErrorCriterion.nor) s' 1 → Tendsto g atTop (𝓝 0) := by
    intro s' _ hstwt; by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨c, hc_pos, hfreq⟩ := hnot
    have hc_le_all : ∀ i : ℕ, c ≤ g i := fun i ↦ by
      obtain ⟨j, hij, hj⟩ := hfreq i
      rw [Real.dist_eq, sub_zero, abs_of_pos (hg_pos j)] at hj; exact hj.trans (hg_anti hij)
    refine stwt_nor_contra_of_rpow_sum ω w g τ₀ C₀ hg0 hg_anti hg_pos hw_nn hw0 hw1 hwm1 hw_le
      hτ0 hτ1 hw_tau hw_prod zero_lt_one hc_pos hstwt fun d₀ ↦ ⟨max 1 d₀, le_max_right _ _, ?_⟩
    calc c * ((max 1 d₀ : ℕ) : ℝ) ^ (1 : ℝ) = ∑ _j : Fin (max 1 d₀), c := by
          simp [Real.rpow_one, mul_comm]
      _ ≤ ∑ j : Fin (max 1 d₀), g j.1 := Finset.sum_le_sum fun j _ ↦ hc_le_all j.1
      _ ≤ ∑ j : Fin (max 1 d₀), g j.1 * logPlus (g j.1)⁻¹ := Finset.sum_le_sum fun j _ ↦
          le_mul_of_one_le_right (hg_pos j.1).le (one_le_logPlus _)
  exact ⟨⟨fun h ↦ hlim_of_nor hs (algSTWT_nor_of_abs ω w hw0 hw_prod h), fun h ↦ habs_of_lim h hs⟩,
    ⟨fun h ↦ hlim_of_nor zero_lt_one (algSTWT_nor_of_abs ω w hw0 hw_prod h),
      fun h ↦ habs_of_lim h zero_lt_one⟩,
    ⟨hlim_of_nor hs, fun h ↦ algSTWT_nor_of_abs ω w hw0 hw_prod (habs_of_lim h hs)⟩,
    ⟨hlim_of_nor zero_lt_one,
      fun h ↦ algSTWT_nor_of_abs ω w hw0 hw_prod (habs_of_lim h zero_lt_one)⟩⟩

end AlgWT

/-! ### 7. `ALG-(s, t)-WT` Characterization for `0 < t < 1` -/

section AlgSTWTLtOne

/-- Characterization of `ALG-(s, t)-WT` for `s > 0` and `0 < t < 1` under `ErrorCriterion.abs`
and `ErrorCriterion.nor`: tractability holds iff `j^(1 - t) * g j * logPlus (g j)⁻¹ → 0`. -/
theorem product_algSTWT_lt_one_iff (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [hω_pos : ∀ d, Fact (∀ h, 0 < ω d h ^ 2)]
    [hω_sum : ∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (w : ℕ → ℤ → ℝ) (g : ℕ → ℝ) (τ₀ C₀ : ℝ)
    (hg0 : g 0 ≤ 1) (hg_anti : Antitone g) (hg_pos : ∀ j, 0 < g j)
    (hw_nn : ∀ j m, 0 ≤ w j m) (hw0 : ∀ j, w j 0 = 1) (hw1 : ∀ j, w j 1 = g j)
    (hwm1 : ∀ j, w j (-1) = g j) (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j)
    (hτ0 : 0 < τ₀) (hτ1 : τ₀ < 1)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    {s t : ℝ} (hs : 0 < s) (ht0 : 0 < t) (ht1 : t < 1) :
    (IsAlgSTWT (prodWorstAll ω ErrorCriterion.abs) s t ↔
      Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 - t) * g j * logPlus (g j)⁻¹) atTop (𝓝 0)) ∧
    (IsAlgSTWT (prodWorstAll ω ErrorCriterion.nor) s t ↔
      Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 - t) * g j * logPlus (g j)⁻¹) atTop (𝓝 0)) := by
  have hC₀_pos := prod_C₀_pos ω w g τ₀ C₀ hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau hw_prod
  have h1τ₀ : 0 < 1 - τ₀ := sub_pos.mpr hτ1
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have habs_of_lim :
      Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 - t) * g j * logPlus (g j)⁻¹) atTop (𝓝 0) →
      IsAlgSTWT (prodWorstAll ω ErrorCriterion.abs) s t := by
    intro hlim δ hδ
    let M_η : ℝ := 4 / (1 - τ₀) + 4
    have hM_η_pos : 0 < M_η := by positivity
    let κ : ℝ := t * (1 - t) / 2
    have hκ_pos : 0 < κ := by positivity
    have hκ_lt1 : κ < 1 := by dsimp [κ]; nlinarith
    let δ' : ℝ := min 1 (((δ / 3) * t) / (M_η * C₀ * Real.exp 1 * κ⁻¹))
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hlim δ' (lt_min zero_lt_one (by positivity))
    have hJ_bd : ∀ j, J ≤ j → (j : ℝ) ^ (1 - t) * g j * logPlus (g j)⁻¹ ≤ δ' := fun j hj ↦ by
      have hnn : 0 ≤ (j : ℝ) ^ (1 - t) * g j * logPlus (g j)⁻¹ :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hg_pos j).le)
          (logPlus_pos _).le
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using (hJ j hj).le
    let J₀ : ℕ := max 2 J
    let c_a : ℝ := 2 * M_η * (1 + (t / 4)⁻¹) * (s / 4)⁻¹ / 2
    let c_b : ℝ := c_a + M_η * C₀ * (1 + (t / 4)⁻¹) * ((J₀ : ℝ) + 2)
    let c_3 : ℝ := 2 * M_η * C₀
    obtain ⟨M, hM⟩ := stwt_ratio_lt_of_bound (c₁ := c_a) (c₂ := c_b) (c₃ := c_3)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (by linarith : s / 2 < s) (by positivity) (by linarith : 3 * t / 4 < t) (δ / 2) (half_pos hδ)
    refine ⟨M, fun d ε hd hε hε1 hlarge ↦ abs_div_stwt_lt_of_log_lt ω w hw0 hw_prod hd hε hε1 ?_⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlp_pos : 0 < logPlus (d : ℝ) := logPlus_pos _
    have hlp_ge1 : 1 ≤ logPlus (d : ℝ) := one_le_logPlus _
    let η : ℝ := min ((1 - τ₀) / 4) (1 / (4 * logPlus (d : ℝ)))
    let τ : ℝ := 1 - η
    have hη_le_a : η ≤ (1 - τ₀) / 4 := min_le_left _ _
    have hη_le_b : η ≤ 1 / (4 * logPlus (d : ℝ)) := min_le_right _ _
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hη_lt1 : η < 1 := lt_of_le_of_lt hη_le_b (by rw [div_lt_one (by positivity)]; linarith)
    have hη_inv_le : η⁻¹ ≤ M_η * logPlus (d : ℝ) := by
      rcases le_total ((1 - τ₀) / 4) (1 / (4 * logPlus (d : ℝ))) with hle | hle
      · rw [show η = (1 - τ₀) / 4 from min_eq_left hle, inv_div]
        exact (show 4 / (1 - τ₀) ≤ M_η by dsimp [M_η]; linarith).trans
          (le_mul_of_one_le_right hM_η_pos.le hlp_ge1)
      · rw [show η = 1 / (4 * logPlus (d : ℝ)) from min_eq_right hle, one_div, inv_inv]
        exact mul_le_mul_of_nonneg_right
          (by dsimp [M_η]; linarith [show 0 < 4 / (1 - τ₀) by positivity]) hlp_pos.le
    have h4ηlp : 4 * η * logPlus (d : ℝ) ≤ 1 := by
      have h := (le_div_iff₀ (by positivity : 0 < 4 * logPlus (d : ℝ))).mp hη_le_b; linarith
    have hτ_ge : τ₀ ≤ τ := by dsimp [τ]; linarith
    have hτ_lt : τ < 1 := by dsimp [τ]; linarith
    have hlog_ub := product_log_nAbs_le_of_rpow ω w g τ₀ C₀ hg_pos hw_nn hw0 hw1 hwm1 hw_le
      hτ0 hw_tau hw_prod hd hτ_ge hτ_lt hε hε1
    rw [show 1 - τ = η by dsimp [τ]; ring] at hlog_ub
    have hlp_t4 := logPlus_le_one_add_inv_mul_rpow hd_ge1 (by positivity : 0 < t / 4)
    have hpart_ε : ((2 * τ) / η) * Real.log ε⁻¹ ≤
        c_a * ε⁻¹ ^ (s / 2) + c_a * (d : ℝ) ^ (3 * t / 4) := by
      have hlog_ε := log_le_inv_mul_rpow ((one_le_inv₀ hε).mpr hε1.le) (by positivity : 0 < s / 4)
      have hmul1 : (2 * τ) / η ≤ 2 * M_η * (1 + (t / 4)⁻¹) * (d : ℝ) ^ (t / 4) := by
        rw [div_eq_mul_inv]
        exact (mul_le_mul (by linarith)
          (hη_inv_le.trans (mul_le_mul_of_nonneg_left hlp_t4 hM_η_pos.le))
          (inv_nonneg.mpr hη_pos.le) zero_le_two).trans_eq (by ring)
      have hxy : (d : ℝ) ^ (t / 4) * ε⁻¹ ^ (s / 4) ≤
          (ε⁻¹ ^ (s / 2) + (d : ℝ) ^ (3 * t / 4)) / 2 := by
        have hsq := two_mul_le_add_sq ((d : ℝ) ^ (t / 4)) (ε⁻¹ ^ (s / 4))
        have hdt : ((d : ℝ) ^ (t / 4)) ^ 2 = (d : ℝ) ^ (t / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; ring
        have hεs : (ε⁻¹ ^ (s / 4)) ^ 2 = ε⁻¹ ^ (s / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hε.le)]; congr 1; ring
        have hdt_le : (d : ℝ) ^ (t / 2) ≤ (d : ℝ) ^ (3 * t / 4) :=
          Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)
        rw [hdt, hεs] at hsq; linarith
      calc ((2 * τ) / η) * Real.log ε⁻¹
          ≤ (2 * M_η * (1 + (t / 4)⁻¹) * (d : ℝ) ^ (t / 4)) * ((s / 4)⁻¹ * ε⁻¹ ^ (s / 4)) :=
            mul_le_mul hmul1 hlog_ε (Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)) (by positivity)
        _ = (2 * M_η * (1 + (t / 4)⁻¹) * (s / 4)⁻¹) * ((d : ℝ) ^ (t / 4) * ε⁻¹ ^ (s / 4)) :=
            by ring
        _ ≤ c_a * ε⁻¹ ^ (s / 2) + c_a * (d : ℝ) ^ (3 * t / 4) :=
            (mul_le_mul_of_nonneg_left hxy (by positivity)).trans_eq (by dsimp [c_a]; ring)
    let J_d : ℕ := max J₀ (Nat.ceil ((d : ℝ) ^ (t / 2)))
    have hτ_ge_34 : 3 / 4 ≤ τ := by
      dsimp [τ]; linarith [hη_le_b,
        show 1 / (4 * logPlus (d : ℝ)) ≤ 1 / 4 by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith]
    have hg_le1 : ∀ j : ℕ, g j ^ τ ≤ 1 := fun j ↦
      Real.rpow_le_one (hg_pos j).le ((hg_anti (Nat.zero_le j)).trans hg0) (by linarith)
    have hpt_j : ∀ j : ℕ, η⁻¹ * (C₀ * g j ^ τ) ≤
        (if g j < (d : ℝ) ^ (-4 : ℝ) then c_3 * (d : ℝ) ^ (-2 : ℝ) else 0) +
        (if j < J_d then M_η * C₀ * (1 + (t / 4)⁻¹) * (d : ℝ) ^ (t / 4) else 0) +
        (if 1 ≤ j then ((δ / 3) * t) * (j : ℝ) ^ (-(1 - t)) else 0) := fun j ↦ by
      have ha_nn : 0 ≤ if g j < (d : ℝ) ^ (-4 : ℝ) then c_3 * (d : ℝ) ^ (-2 : ℝ) else 0 :=
        ite_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hd_pos.le _)) le_rfl
      have hb_nn : 0 ≤ if j < J_d then M_η * C₀ * (1 + (t / 4)⁻¹) * (d : ℝ) ^ (t / 4) else 0 :=
        ite_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hd_pos.le _)) le_rfl
      have hc_nn : 0 ≤ if 1 ≤ j then ((δ / 3) * t) * (j : ℝ) ^ (-(1 - t)) else 0 :=
        ite_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) le_rfl
      have hgτ_nn : 0 ≤ C₀ * g j ^ τ := mul_nonneg hC₀_pos.le (Real.rpow_nonneg (hg_pos j).le _)
      by_cases ha : g j < (d : ℝ) ^ (-4 : ℝ)
      · have h34 : g j ^ τ ≤ (d : ℝ) ^ (-3 : ℝ) := by
          have hd4_le1 : (d : ℝ) ^ (-4 : ℝ) ≤ 1 := by
            rw [Real.rpow_neg hd_pos.le]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow hd_ge1 (by norm_num))
          calc g j ^ τ ≤ ((d : ℝ) ^ (-4 : ℝ)) ^ τ :=
                Real.rpow_le_rpow (hg_pos j).le ha.le (by linarith)
            _ ≤ ((d : ℝ) ^ (-4 : ℝ)) ^ (3 / 4 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (Real.rpow_pos_of_pos hd_pos _) hd4_le1 hτ_ge_34
            _ = (d : ℝ) ^ (-3 : ℝ) := by rw [← Real.rpow_mul hd_pos.le]; norm_num
        have hlp_d : logPlus (d : ℝ) ≤ 2 * (d : ℝ) := by
          have h := logPlus_le_one_add_inv_mul_rpow hd_ge1 zero_lt_one
          rw [Real.rpow_one] at h; linarith
        have hbd_a : η⁻¹ * (C₀ * g j ^ τ) ≤ c_3 * (d : ℝ) ^ (-2 : ℝ) := calc
          η⁻¹ * (C₀ * g j ^ τ) ≤ (M_η * (2 * (d : ℝ))) * (C₀ * (d : ℝ) ^ (-3 : ℝ)) :=
            mul_le_mul (hη_inv_le.trans (mul_le_mul_of_nonneg_left hlp_d hM_η_pos.le))
              (mul_le_mul_of_nonneg_left h34 hC₀_pos.le) hgτ_nn (by positivity)
          _ = c_3 * ((d : ℝ) * (d : ℝ) ^ (-3 : ℝ)) := by dsimp [c_3]; ring
          _ = c_3 * (d : ℝ) ^ (-2 : ℝ) := by
              congr 1; conv_lhs => lhs; rw [← Real.rpow_one (d : ℝ)]
              rw [← Real.rpow_add hd_pos]; norm_num
        rw [ite_eq_left_iff.mpr (fun nh ↦ absurd ha nh)]; linarith
      · by_cases hb : j < J_d
        · have hbd_b : η⁻¹ * (C₀ * g j ^ τ) ≤ M_η * C₀ * (1 + (t / 4)⁻¹) * (d : ℝ) ^ (t / 4) :=
            (mul_le_mul (hη_inv_le.trans (mul_le_mul_of_nonneg_left hlp_t4 hM_η_pos.le))
              (mul_le_mul_of_nonneg_left (hg_le1 j) hC₀_pos.le) hgτ_nn (by positivity)).trans_eq
                (by ring)
          rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hb nh)]; linarith
        · push Not at ha hb
          have hj_ge_J₀ : J₀ ≤ j := (le_max_left _ _).trans hb
          have hj_ge_1 : 1 ≤ j := by dsimp [J₀] at hj_ge_J₀; omega
          have hj_ceil : (d : ℝ) ^ (t / 2) ≤ (j : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hb))
          have hbd_c := algSTWT_lt_one_tail_coord hC₀_pos hM_η_pos ht0 ht1 hκ_pos hκ_lt1 rfl
            (min_le_right _ _) (min_le_left _ _) (hg_pos j) hd hj_ge_1 hη_pos hη_lt1 rfl
            hη_inv_le h4ηlp ha hj_ceil (hJ_bd j ((le_max_right 2 J).trans hj_ge_J₀))
          rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hj_ge_1 nh)]; linarith
    have hsum_split : η⁻¹ * ∑ j : Fin d, C₀ * g j.1 ^ τ ≤
        c_3 + M_η * C₀ * (1 + (t / 4)⁻¹) * ((J₀ : ℝ) + 2) * (d : ℝ) ^ (3 * t / 4) +
          (δ / 3) * (d : ℝ) ^ t := by
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ η⁻¹ * (C₀ * g j ^ τ)) d]
      have hS := Finset.sum_le_sum (s := Finset.range d) fun j _ ↦ hpt_j j
      simp only [Finset.sum_add_distrib] at hS
      have hSa : (∑ j ∈ Finset.range d,
          if g j < (d : ℝ) ^ (-4 : ℝ) then c_3 * (d : ℝ) ^ (-2 : ℝ) else 0) ≤ c_3 := by
        have hd_m2 : (d : ℝ) * (d : ℝ) ^ (-2 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg hd_pos.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          calc (d : ℝ) * ((d : ℝ) ^ 2)⁻¹ = (d : ℝ)⁻¹ := by field_simp [hd_pos.ne']
            _ ≤ 1 := inv_le_one_of_one_le₀ hd_ge1
        have hs : (∑ j ∈ Finset.range d,
            if g j < (d : ℝ) ^ (-4 : ℝ) then c_3 * (d : ℝ) ^ (-2 : ℝ) else 0) ≤
            (d : ℝ) * (c_3 * (d : ℝ) ^ (-2 : ℝ)) := by
          refine (Finset.sum_le_sum (s := Finset.range d) fun _ _ ↦ ?_).trans_eq
            (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (by positivity) (Real.rpow_nonneg hd_pos.le _)
        exact hs.trans ((by ring : (d : ℝ) * (c_3 * (d : ℝ) ^ (-2 : ℝ)) =
          c_3 * ((d : ℝ) * (d : ℝ) ^ (-2 : ℝ))).symm ▸
            (mul_le_mul_of_nonneg_left hd_m2 (by positivity)).trans_eq (mul_one _))
      have hSb : (∑ j ∈ Finset.range d,
          if j < J_d then M_η * C₀ * (1 + (t / 4)⁻¹) * (d : ℝ) ^ (t / 4) else 0) ≤
          M_η * C₀ * (1 + (t / 4)⁻¹) * ((J₀ : ℝ) + 2) * (d : ℝ) ^ (3 * t / 4) := by
        have hmul_eq : ∑ j ∈ Finset.range d,
            (if j < J_d then M_η * C₀ * (1 + (t / 4)⁻¹) * (d : ℝ) ^ (t / 4) else 0) =
            (M_η * C₀ * (1 + (t / 4)⁻¹) * (d : ℝ) ^ (t / 4)) *
              ∑ j ∈ Finset.range d, (if j < J_d then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
        have hJd_le : (J_d : ℝ) ≤ ((J₀ : ℝ) + 2) * (d : ℝ) ^ (t / 2) := by
          have hceil := (Nat.ceil_lt_add_one (Real.rpow_nonneg hd_pos.le (t / 2))).le
          have hcast : (J_d : ℝ) ≤ (J₀ : ℝ) + (Nat.ceil ((d : ℝ) ^ (t / 2)) : ℝ) := by
            exact_mod_cast (Nat.max_le.mpr ⟨by omega, by omega⟩ :
              J_d ≤ J₀ + Nat.ceil ((d : ℝ) ^ (t / 2)))
          have hdt_ge1 : 1 ≤ (d : ℝ) ^ (t / 2) := Real.one_le_rpow hd_ge1 (by positivity)
          nlinarith
        have hdt_eq : (d : ℝ) ^ (t / 2) * (d : ℝ) ^ (t / 4) = (d : ℝ) ^ (3 * t / 4) := by
          rw [← Real.rpow_add hd_pos]; congr 1; ring
        rw [hmul_eq]
        refine (mul_le_mul_of_nonneg_left ((sum_ite_lt_le d J_d).trans hJd_le)
          (by positivity)).trans_eq ?_
        calc M_η * C₀ * (1 + (t / 4)⁻¹) * (d : ℝ) ^ (t / 4) * (((J₀ : ℝ) + 2) * (d : ℝ) ^ (t / 2))
            = M_η * C₀ * (1 + (t / 4)⁻¹) * ((J₀ : ℝ) + 2) *
                ((d : ℝ) ^ (t / 2) * (d : ℝ) ^ (t / 4)) := by ring
          _ = M_η * C₀ * (1 + (t / 4)⁻¹) * ((J₀ : ℝ) + 2) * (d : ℝ) ^ (3 * t / 4) := by
              rw [hdt_eq]
      have hSc : (∑ j ∈ Finset.range d,
          if 1 ≤ j then ((δ / 3) * t) * (j : ℝ) ^ (-(1 - t)) else 0) ≤ (δ / 3) * (d : ℝ) ^ t := by
        have hmul_eq : ∑ j ∈ Finset.range d,
            (if 1 ≤ j then ((δ / 3) * t) * (j : ℝ) ^ (-(1 - t)) else 0) =
            ((δ / 3) * t) * ∑ j ∈ Finset.range d, (if 1 ≤ j then (j : ℝ) ^ (-(1 - t)) else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
        have hsum_ico := sum_ite_ge_one_rpow_le h1t (by linarith : 1 - t < 1) d
        rw [show 1 - (1 - t) = t by ring] at hsum_ico; rw [hmul_eq]
        exact (mul_le_mul_of_nonneg_left hsum_ico (by positivity)).trans_eq
          (by field_simp [ht0.ne'])
      linarith
    have hsub1 := hM d ε hd hε hε1 hlarge
    have hsub2 : (δ / 3) * (d : ℝ) ^ t ≤ (δ / 3) * (ε⁻¹ ^ s + (d : ℝ) ^ t) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    have hden_pos : 0 < ε⁻¹ ^ s + (d : ℝ) ^ t := by positivity
    calc Real.log (prodWorstAll ω ErrorCriterion.abs d ε : ℝ)
        ≤ c_a * ε⁻¹ ^ (s / 2) + c_b * (d : ℝ) ^ (3 * t / 4) + c_3 + (δ / 3) * (d : ℝ) ^ t := by
          dsimp [c_b]; linarith
      _ < (δ / 2) * (ε⁻¹ ^ s + (d : ℝ) ^ t) + (δ / 3) * (ε⁻¹ ^ s + (d : ℝ) ^ t) :=
          add_lt_add_of_lt_of_le hsub1 hsub2
      _ = ((5 / 6 : ℝ) * δ) * (ε⁻¹ ^ s + (d : ℝ) ^ t) := by ring
      _ < δ * (ε⁻¹ ^ s + (d : ℝ) ^ t) := mul_lt_mul_of_pos_right (by linarith) hden_pos
  have hlim_of_nor : IsAlgSTWT (prodWorstAll ω ErrorCriterion.nor) s t →
      Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 - t) * g j * logPlus (g j)⁻¹) atTop (𝓝 0) := by
    intro hstwt; by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨c, hc_pos, hfreq⟩ := hnot
    refine stwt_nor_contra_of_rpow_sum ω w g τ₀ C₀ hg0 hg_anti hg_pos hw_nn hw0 hw1 hwm1 hw_le
      hτ0 hτ1 hw_tau hw_prod ht0 (half_pos hc_pos) hstwt fun d₀ ↦ ?_
    obtain ⟨j₀, hj₀_ge, hj₀_dist⟩ := hfreq (max 1 d₀)
    have hj₀_1 : 1 ≤ j₀ := (le_max_left 1 d₀).trans hj₀_ge
    have hnn : 0 ≤ (j₀ : ℝ) ^ (1 - t) * g j₀ * logPlus (g j₀)⁻¹ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hg_pos j₀).le)
        (logPlus_pos _).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hj₀_dist
    let d : ℕ := j₀ + 1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hj₀_pos : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast hj₀_1
    have hdt_le : (d : ℝ) ^ t ≤ 2 * (j₀ : ℝ) ^ t := calc
      (d : ℝ) ^ t ≤ (2 * (j₀ : ℝ)) ^ t :=
          Real.rpow_le_rpow hd_pos.le (by exact_mod_cast (by omega : d ≤ 2 * j₀)) ht0.le
      _ = (2 : ℝ) ^ t * (j₀ : ℝ) ^ t := Real.mul_rpow zero_le_two hj₀_pos.le
      _ ≤ 2 * (j₀ : ℝ) ^ t := mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le one_le_two ht1.le).trans_eq (Real.rpow_one 2))
          (Real.rpow_nonneg hj₀_pos.le _)
    have h1 : (j₀ : ℝ) ^ (1 - t) * (j₀ : ℝ) ^ t = (j₀ : ℝ) := by
      rw [← Real.rpow_add hj₀_pos, sub_add_cancel, Real.rpow_one]
    refine ⟨d, (le_max_right 1 d₀).trans (hj₀_ge.trans (Nat.le_succ j₀)), ?_⟩
    calc (c / 2) * (d : ℝ) ^ t ≤ c * (j₀ : ℝ) ^ t := by nlinarith
      _ ≤ ((j₀ : ℝ) ^ (1 - t) * g j₀ * logPlus (g j₀)⁻¹) * (j₀ : ℝ) ^ t :=
          mul_le_mul_of_nonneg_right hj₀_dist (Real.rpow_nonneg hj₀_pos.le _)
      _ = (j₀ : ℝ) * (g j₀ * logPlus (g j₀)⁻¹) := by (conv_rhs => rw [← h1]); ring
      _ ≤ ∑ _j : Fin d, g j₀ * logPlus (g j₀)⁻¹ := by
          simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j₀ ≤ d))
            (mul_nonneg (hg_pos j₀).le (logPlus_pos _).le)
      _ ≤ ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ := Finset.sum_le_sum fun j _ ↦
          mul_logPlus_inv_mono ⟨hg_pos j₀, (hg_anti (Nat.zero_le j₀)).trans hg0⟩
            ⟨hg_pos j.1, (hg_anti (Nat.zero_le j.1)).trans hg0⟩ (hg_anti (by omega : j.1 ≤ j₀))
  exact ⟨⟨fun h ↦ hlim_of_nor (algSTWT_nor_of_abs ω w hw0 hw_prod h), habs_of_lim⟩,
    ⟨hlim_of_nor, fun h ↦ algSTWT_nor_of_abs ω w hw0 hw_prod (habs_of_lim h)⟩⟩

end AlgSTWTLtOne

end Papers.arxiv_2304_14748
