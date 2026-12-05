module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01547.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Mixture Betting Strategy, Regret Bounds, and Orabona–Jun CS (arXiv:2310.01547, §2.3)

Formalizes the uniform continuous mixture betting strategy from Shekhar and Ramdas (2023):
- Positivity, interior bounds (`mixtureBet_mem_Ioo`), predictability
  (`stronglyMeasurable_mixtureBet`), and exact telescoping `bettingWealth_mixtureBet_eq`.
- Uniform Beta-integral regret bound `bettingRegret ≤ log (n + 1)` (`≤ log n + 2` for `n ≥ 1`,
  and `≤ 1.8 log n` for `n ≥ 13`), `IsNoRegret` (bet feasibility, positive wealth, and
  sublinear regret), and time-uniform CS validity of `mixtureWealthExt` and `orabonaJunCS`.
- Refutation of the literal `λ_1 = 0` initialization (`mixtureBetZeroInit`) for uniform regret.

## Source correspondence

* `def:mixture-method`: `mixtureWealth_pos`, `mixtureBet_mem_Ioo`,
  `stronglyMeasurable_mixtureBet`, `bettingWealth_mixtureBet_eq`,
  `bettingRegret_mixtureBet_le_log_succ`, `bettingRegret_mixtureBet_le_log_add_two`,
  `bettingRegret_mixtureBet_le_const_mul_log`, `isNoRegret_mixtureBet`,
  `mixtureWealthExt_cs_valid`.
* `eq:orabona-jun`: `orabonaJunCS_cs_valid`.

## Formalization notes

* `def:mixture-method` (`newMain.tex:227-232`): literal `λ_1(m) = 0` (`mixtureBetZeroInit`) drops
  the round-1 contribution and violates `R_n(m) ≤ 1.8 log n` (and `≤ log n + 2`) at small `m`
  (`not_uniform_regret_mixtureBetZeroInit`). Evaluating the uniform mixture from round `t = 0`
  yields `R_n(m) ≤ log (n + 1)`.
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory Filter Finset

namespace Papers.arxiv_2310_01547

private lemma beta_intervalIntegral (k m : ℕ) :
    ∫ p in (0 : ℝ)..1, p ^ k * (1 - p) ^ m = ((k + m + 1 : ℝ) * Nat.choose (k + m) k)⁻¹ := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero, one_mul, zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hcomp : (∫ p in (0 : ℝ)..1, (1 - p) ^ m) = ∫ u in (0 : ℝ)..1, u ^ m := by
      simpa using intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ u ^ m) (1 : ℝ) (a := 0) (b := 1)
    rw [hcomp, integral_pow]
    simp
  | succ k ih =>
    let u : ℝ → ℝ := fun p ↦ p ^ (k + 1)
    let u' : ℝ → ℝ := fun p ↦ (k + 1 : ℝ) * p ^ k
    let v : ℝ → ℝ := fun p ↦ -(1 - p) ^ (m + 1) / (m + 1 : ℝ)
    let v' : ℝ → ℝ := fun p ↦ (1 - p) ^ m
    have hu : ∀ p ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' p) p := fun p _ ↦ by
      simpa [u, u'] using hasDerivAt_pow (k + 1) p
    have hv : ∀ p ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' p) p := fun p _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) p := by
        simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
      have h2 := ((h1.pow (m + 1)).neg).div_const ((m + 1 : ℝ))
      convert h2 using 1
      dsimp [v']
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hm1]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hbd : u 1 * v 1 - u 0 * v 0 = 0 := by simp [u, v]
    rw [hbd, zero_sub] at hibp
    have heq_l : (∫ x in (0 : ℝ)..1, u x * v' x) = ∫ p in (0 : ℝ)..1, p ^ (k + 1) * (1 - p) ^ m :=
      rfl
    have heq_r : (∫ x in (0 : ℝ)..1, u' x * v x) =
        -((k + 1 : ℝ) / (m + 1 : ℝ)) * ∫ p in (0 : ℝ)..1, p ^ k * (1 - p) ^ (m + 1) := by
      have hfn : (fun x : ℝ ↦ u' x * v x) =
          fun x ↦ -((k + 1 : ℝ) / (m + 1 : ℝ)) * (x ^ k * (1 - x) ^ (m + 1)) := by
        ext x; dsimp [u', v]; ring
      rw [hfn, intervalIntegral.integral_const_mul]
    rw [heq_l, heq_r, ih (m + 1)] at hibp
    rw [hibp]
    have hch : (k + 1 + m).choose (k + 1) * (k + 1) = (k + 1 + m).choose k * (m + 1) := by
      simpa [show k + 1 + m - k = m + 1 by omega] using
        Nat.choose_succ_right_eq (k + 1 + m) k
    have hch_r : ((Nat.choose (k + 1 + m) (k + 1) : ℝ)) * ((k : ℝ) + 1) =
        ((Nat.choose (k + 1 + m) k : ℝ)) * ((m : ℝ) + 1) := by
      exact_mod_cast hch
    have hpos_c : (0 : ℝ) < Nat.choose (k + 1 + m) (k + 1) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpos_ck : (0 : ℝ) < Nat.choose (k + 1 + m) k :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpos_m : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hpos_km' : (0 : ℝ) < (k : ℝ) + ((m : ℝ) + 1) + 1 := by positivity
    have hpos_km'' : (0 : ℝ) < (k : ℝ) + 1 + (m : ℝ) + 1 := by positivity
    rw [show k + (m + 1) = k + 1 + m by omega]
    push_cast
    field_simp [hpos_c.ne', hpos_ck.ne', hpos_m.ne', hpos_km'.ne', hpos_km''.ne']
    nlinarith [hch_r]

private lemma mixture_change_var_factor {m x l : ℝ} (hm0 : m ≠ 0) (hm1 : 1 - m ≠ 0) :
    let p := m + l * m * (1 - m)
    1 + l * (x - m) = p * (1 + (x - m) / m) + (1 - p) * (1 - (x - m) / (1 - m)) := by
  intro p
  dsimp [p]
  field_simp [hm0, hm1]
  ring

private lemma mixtureWealth_eq_integral_ktIntegrand {Ω : Type*} (X : ℕ → Ω → ℝ) {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (t : ℕ) (ω : Ω) :
    mixtureWealth X m t ω =
      ∫ p in (0 : ℝ)..1,
        ProbabilityTheory.ktIntegrand m (1 - m) (fun i ↦ X i ω - m) t p := by
  have hm0 : 0 < m := hm.1
  have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
  have hlen : (1 - m)⁻¹ + m⁻¹ = (m * (1 - m))⁻¹ := by
    field_simp [hm0.ne', hm1.ne']; ring
  have hcomp := intervalIntegral.integral_comp_mul_add
    (fun p : ℝ ↦ ProbabilityTheory.ktIntegrand m (1 - m) (fun i ↦ X i ω - m) t p)
    (a := -(1 - m)⁻¹) (b := m⁻¹) (mul_pos hm0 hm1).ne' m
  have hlo : m * (1 - m) * (-(1 - m)⁻¹) + m = 0 := by field_simp [hm1.ne']; ring
  have hhi : m * (1 - m) * m⁻¹ + m = 1 := by field_simp [hm0.ne']; ring
  rw [hlo, hhi] at hcomp
  have hprod_eq : ∀ l : ℝ,
      (∏ i ∈ Finset.range t, (1 + l * (X i ω - m))) =
        ProbabilityTheory.ktIntegrand m (1 - m) (fun i ↦ X i ω - m) t
          (m * (1 - m) * l + m) := fun l ↦ by
    rw [ProbabilityTheory.ktIntegrand_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have heq := mixture_change_var_factor (x := X i ω) (l := l) hm0.ne' hm1.ne'
    dsimp only at heq
    rwa [show m + l * m * (1 - m) = m * (1 - m) * l + m by ring] at heq
  rw [mixtureWealth_def, hlen]
  simp_rw [hprod_eq]
  rw [hcomp, smul_eq_mul, inv_eq_one_div, div_eq_mul_inv, inv_div]
  have hm01 : m * (1 - m) ≠ 0 := (mul_pos hm0 hm1).ne'
  field_simp [hm01]

private lemma mixture_num_eq_integral_ktIntegrand {Ω : Type*} (X : ℕ → Ω → ℝ) {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (t : ℕ) (ω : Ω) :
    (∫ l in (-(1 - m)⁻¹)..(m⁻¹), l * ∏ i ∈ Finset.range t, (1 + l * (X i ω - m))) /
        ((1 - m)⁻¹ + m⁻¹) =
      ∫ p in (0 : ℝ)..1,
        ((p - m) / (m * (1 - m))) *
          ProbabilityTheory.ktIntegrand m (1 - m) (fun i ↦ X i ω - m) t p := by
  have hm0 : 0 < m := hm.1
  have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
  have hlen : (1 - m)⁻¹ + m⁻¹ = (m * (1 - m))⁻¹ := by
    field_simp [hm0.ne', hm1.ne']; ring
  have hcomp := intervalIntegral.integral_comp_mul_add
    (fun p : ℝ ↦ ((p - m) / (m * (1 - m))) *
      ProbabilityTheory.ktIntegrand m (1 - m) (fun i ↦ X i ω - m) t p)
    (a := -(1 - m)⁻¹) (b := m⁻¹) (mul_pos hm0 hm1).ne' m
  have hlo : m * (1 - m) * (-(1 - m)⁻¹) + m = 0 := by field_simp [hm1.ne']; ring
  have hhi : m * (1 - m) * m⁻¹ + m = 1 := by field_simp [hm0.ne']; ring
  rw [hlo, hhi] at hcomp
  have hfn_eq : ∀ l : ℝ,
      l * (∏ i ∈ Finset.range t, (1 + l * (X i ω - m))) =
        ((m * (1 - m) * l + m - m) / (m * (1 - m))) *
          ProbabilityTheory.ktIntegrand m (1 - m) (fun i ↦ X i ω - m) t
            (m * (1 - m) * l + m) := fun l ↦ by
    have h1 : (m * (1 - m) * l + m - m) / (m * (1 - m)) = l := by
      field_simp [hm0.ne', hm1.ne']; ring
    rw [h1]
    congr 1
    rw [ProbabilityTheory.ktIntegrand_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have heq := mixture_change_var_factor (x := X i ω) (l := l) hm0.ne' hm1.ne'
    dsimp only at heq
    rwa [show m + l * m * (1 - m) = m * (1 - m) * l + m by ring] at heq
  rw [hlen]
  simp_rw [hfn_eq]
  rw [hcomp, smul_eq_mul, inv_eq_one_div, div_eq_mul_inv, inv_div]
  have hm01 : m * (1 - m) ≠ 0 := (mul_pos hm0 hm1).ne'
  field_simp [hm01]

private lemma mixture_powerset_coeff_nonneg {Ω : Type*} {X : ℕ → Ω → ℝ} {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) {t : ℕ} {ω : Ω} (hX : ∀ i < t, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset ℕ) (hs : s ∈ (Finset.range t).powerset) :
    0 ≤ (∏ i ∈ s, (1 + (X i ω - m) / m)) *
      ∏ i ∈ Finset.range t \ s, (1 - (X i ω - m) / (1 - m)) := by
  have hm0 : 0 < m := hm.1
  have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
  have hs_sub := Finset.mem_powerset.mp hs
  refine mul_nonneg (Finset.prod_nonneg fun i hi ↦ ?_) (Finset.prod_nonneg fun i hi ↦ ?_)
  · have hxi := hX i (Finset.mem_range.mp (hs_sub hi))
    have heq : 1 + (X i ω - m) / m = X i ω / m := by field_simp [hm0.ne']; ring
    rw [heq]
    exact div_nonneg hxi.1 hm0.le
  · have hxi := hX i (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1)
    have heq : 1 - (X i ω - m) / (1 - m) = (1 - X i ω) / (1 - m) := by
      field_simp [hm1.ne']; ring
    rw [heq]
    exact div_nonneg (sub_nonneg.mpr hxi.2) hm1.le

/-- Positivity of `mixtureWealth` on `(0, 1)` when `X_i ∈ [0, 1]`. -/
theorem mixtureWealth_pos {Ω : Type*} (X : ℕ → Ω → ℝ) {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℕ} {ω : Ω} (hX : ∀ i < t, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    0 < mixtureWealth X m t ω := by
  rw [mixtureWealth_eq_integral_ktIntegrand X hm t ω]
  have hm0 : 0 < m := hm.1
  have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
  let f : ℝ → ℝ := ProbabilityTheory.ktIntegrand m (1 - m) (fun i ↦ X i ω - m) t
  have hcont : Continuous f :=
    ProbabilityTheory.continuous_ktIntegrand m (1 - m) (fun i ↦ X i ω - m) t
  have hnn : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f p := fun p hp ↦ by
    dsimp [f]
    rw [ProbabilityTheory.ktIntegrand_def]
    refine Finset.prod_nonneg fun i hi ↦ ?_
    have hxi := hX i (Finset.mem_range.mp hi)
    have h1 : 1 + (X i ω - m) / m = X i ω / m := by field_simp [hm0.ne']; ring
    have h2 : 1 - (X i ω - m) / (1 - m) = (1 - X i ω) / (1 - m) := by
      field_simp [hm1.ne']; ring
    rw [h1, h2]
    exact add_nonneg (mul_nonneg hp.1 (div_nonneg hxi.1 hm0.le))
      (mul_nonneg (sub_nonneg.mpr hp.2) (div_nonneg (sub_nonneg.mpr hxi.2) hm1.le))
  have hpos_m : 0 < f m := by
    dsimp [f]
    rw [ProbabilityTheory.ktIntegrand_def]
    refine Finset.prod_pos fun i _ ↦ ?_
    have heq : m * (1 + (X i ω - m) / m) + (1 - m) * (1 - (X i ω - m) / (1 - m)) = 1 := by
      field_simp [hm0.ne', hm1.ne']; ring
    linarith
  exact intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
    (fun p hp ↦ hnn p (Set.Ioc_subset_Icc_self hp)) ⟨m, Set.Ioo_subset_Icc_self hm, hpos_m⟩

/-- Every uniform mixture bet `mixtureBet X m t ω` lies strictly inside `(-1/(1 - m), 1/m)`
(`def:mixture-method`). -/
theorem mixtureBet_mem_Ioo {Ω : Type*} (X : ℕ → Ω → ℝ) {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℕ} {ω : Ω} (hX : ∀ i < t, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    mixtureBet X m t ω ∈ Set.Ioo (-(1 - m)⁻¹) m⁻¹ := by
  have hm0 : 0 < m := hm.1
  have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
  have hden_pos : 0 < mixtureWealth X m t ω := mixtureWealth_pos X hm hX
  have hlen_pos : 0 < (1 - m)⁻¹ + m⁻¹ := by positivity
  have hden_int :
      0 < ∫ l in (-(1 - m)⁻¹)..(m⁻¹), ∏ i ∈ Finset.range t, (1 + l * (X i ω - m)) := by
    rwa [mixtureWealth_def, div_pos_iff_of_pos_right hlen_pos] at hden_pos
  have hlo_lt_hi : -(1 - m)⁻¹ < m⁻¹ := by linarith [inv_pos.mpr hm0, inv_pos.mpr hm1]
  let w : ℝ → ℝ := fun l ↦ ∏ i ∈ Finset.range t, (1 + l * (X i ω - m))
  have hcont_w : Continuous w := by dsimp [w]; fun_prop
  have hnn_w : ∀ l ∈ Set.Icc (-(1 - m)⁻¹) m⁻¹, 0 ≤ w l := fun l hl ↦ by
    refine Finset.prod_nonneg fun i hi ↦ ?_
    have hxi := hX i (Finset.mem_range.mp hi)
    rcases le_total (X i ω - m) 0 with hneg | hnonneg
    · have : l * (X i ω - m) ≥ m⁻¹ * (X i ω - m) := mul_le_mul_of_nonpos_right hl.2 hneg
      have hm_le : -m ≤ X i ω - m := by linarith [hxi.1]
      have : -1 ≤ m⁻¹ * (X i ω - m) := by
        calc (-1 : ℝ) = m⁻¹ * (-m) := by field_simp [hm0.ne']
          _ ≤ m⁻¹ * (X i ω - m) := mul_le_mul_of_nonneg_left hm_le (inv_pos.mpr hm0).le
      linarith
    · have : l * (X i ω - m) ≥ -(1 - m)⁻¹ * (X i ω - m) :=
        mul_le_mul_of_nonneg_right hl.1 hnonneg
      have hm_le : X i ω - m ≤ 1 - m := by linarith [hxi.2]
      have : -1 ≤ -(1 - m)⁻¹ * (X i ω - m) := by
        calc (-1 : ℝ) = -(1 - m)⁻¹ * (1 - m) := by field_simp [hm1.ne']
          _ ≤ -(1 - m)⁻¹ * (X i ω - m) := by nlinarith [inv_pos.mpr hm1]
      linarith
  have hpos0 : 0 < w 0 := by simp [w]
  have hpos_left : 0 < ∫ l in (-(1 - m)⁻¹)..m⁻¹, (l + (1 - m)⁻¹) * w l := by
    refine intervalIntegral.integral_pos hlo_lt_hi
      ((continuous_id.add continuous_const).mul hcont_w).continuousOn (fun l hl ↦ ?_)
      ⟨0, ⟨by linarith [inv_pos.mpr hm1], (inv_pos.mpr hm0).le⟩, ?_⟩
    · exact mul_nonneg (by linarith [hl.1]) (hnn_w l (Set.Ioc_subset_Icc_self hl))
    · exact mul_pos (by linarith [inv_pos.mpr hm1]) hpos0
  have hpos_right : 0 < ∫ l in (-(1 - m)⁻¹)..m⁻¹, (m⁻¹ - l) * w l := by
    refine intervalIntegral.integral_pos hlo_lt_hi
      ((continuous_const.sub continuous_id).mul hcont_w).continuousOn (fun l hl ↦ ?_)
      ⟨0, ⟨by linarith [inv_pos.mpr hm1], (inv_pos.mpr hm0).le⟩, ?_⟩
    · exact mul_nonneg (by linarith [hl.2]) (hnn_w l (Set.Ioc_subset_Icc_self hl))
    · simpa using mul_pos (inv_pos.mpr hm0) hpos0
  have hint_lw : IntervalIntegrable (fun l ↦ l * w l) volume (-(1 - m)⁻¹) m⁻¹ :=
    (continuous_id.mul hcont_w).intervalIntegrable _ _
  have hint_w : IntervalIntegrable w volume (-(1 - m)⁻¹) m⁻¹ := hcont_w.intervalIntegrable _ _
  have hlin_left : (∫ l in (-(1 - m)⁻¹)..m⁻¹, (l + (1 - m)⁻¹) * w l) =
      (∫ l in (-(1 - m)⁻¹)..m⁻¹, l * w l) + (1 - m)⁻¹ * ∫ l in (-(1 - m)⁻¹)..m⁻¹, w l := by
    have hfn : (fun l ↦ (l + (1 - m)⁻¹) * w l) = fun l ↦ l * w l + (1 - m)⁻¹ * w l := by
      ext l; ring
    rw [hfn, intervalIntegral.integral_add hint_lw (hint_w.const_mul _),
      intervalIntegral.integral_const_mul]
  have hlin_right : (∫ l in (-(1 - m)⁻¹)..m⁻¹, (m⁻¹ - l) * w l) =
      m⁻¹ * (∫ l in (-(1 - m)⁻¹)..m⁻¹, w l) - ∫ l in (-(1 - m)⁻¹)..m⁻¹, l * w l := by
    have hfn : (fun l ↦ (m⁻¹ - l) * w l) = fun l ↦ m⁻¹ * w l - l * w l := by ext l; ring
    rw [hfn, intervalIntegral.integral_sub (hint_w.const_mul _) hint_lw,
      intervalIntegral.integral_const_mul]
  rw [mixtureBet_def]
  change (∫ l in (-(1 - m)⁻¹)..m⁻¹, l * w l) / (∫ l in (-(1 - m)⁻¹)..m⁻¹, w l) ∈ _
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden_int]; linarith
  · rw [div_lt_iff₀ hden_int]; linarith

private lemma mixtureWealth_eq_sum_powerset {Ω : Type*} (X : ℕ → Ω → ℝ) {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (t : ℕ) (ω : Ω) :
    mixtureWealth X m t ω =
      ∑ s ∈ (Finset.range t).powerset,
        ((∏ i ∈ s, (1 + (X i ω - m) / m)) *
          ∏ i ∈ Finset.range t \ s, (1 - (X i ω - m) / (1 - m))) *
          (((t + 1 : ℝ) * Nat.choose t s.card)⁻¹) := by
  rw [mixtureWealth_eq_integral_ktIntegrand X hm t ω]
  simp_rw [ProbabilityTheory.ktIntegrand_eq_sum_powerset]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have hcard : s.card ≤ t := by simpa using Finset.card_le_card (Finset.mem_powerset.mp hs)
    have hbeta := beta_intervalIntegral s.card (t - s.card)
    rw [Nat.add_sub_of_le hcard] at hbeta
    rw [hbeta]
    have ht_eq : ((s.card : ℝ) + ((t - s.card : ℕ) : ℝ) + 1) = (t : ℝ) + 1 := by
      exact_mod_cast congrArg (· + 1) (Nat.add_sub_of_le hcard)
    rw [ht_eq]
  · intro s _
    exact (continuous_const.mul
      ((continuous_pow s.card).mul ((continuous_const.sub continuous_id).pow (t - s.card))))
        |>.intervalIntegrable (μ := volume) 0 1

private lemma measurable_mixtureWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (t : ℕ) :
    Measurable[ProbabilityTheory.prefixFiltration X hX t] (mixtureWealth X m t) := by
  set ℱ := ProbabilityTheory.prefixFiltration X hX
  have hX_lt : ∀ i < t, Measurable[ℱ t] (X i) := fun i hi ↦
    (ProbabilityTheory.measurable_prefixFiltration_succ X hX i).mono (ℱ.mono hi) le_rfl
  have hfn : mixtureWealth X m t = fun ω ↦ ∑ s ∈ (Finset.range t).powerset,
      ((∏ i ∈ s, (1 + (X i ω - m) / m)) *
        ∏ i ∈ Finset.range t \ s, (1 - (X i ω - m) / (1 - m))) *
        (((t + 1 : ℝ) * Nat.choose t s.card)⁻¹) := by
    ext ω; exact mixtureWealth_eq_sum_powerset X hm t ω
  rw [hfn]
  refine Finset.measurable_sum _ fun s hs ↦ ?_
  have hs_sub := Finset.mem_powerset.mp hs
  refine Measurable.mul_const (Measurable.mul ?_ ?_) _
  · refine Finset.measurable_prod _ fun i hi ↦ ?_
    exact measurable_const.add
      (((hX_lt i (Finset.mem_range.mp (hs_sub hi))).sub_const m).div_const m)
  · refine Finset.measurable_prod _ fun i hi ↦ ?_
    exact measurable_const.sub
      (((hX_lt i (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1)).sub_const m).div_const _)

/-- Predictability of `mixtureBet X m t` with respect to `prefixFiltration X hX t`. -/
theorem stronglyMeasurable_mixtureBet {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (t : ℕ) :
    StronglyMeasurable[ProbabilityTheory.prefixFiltration X hX t] (mixtureBet X m t) := by
  set ℱ := ProbabilityTheory.prefixFiltration X hX
  have hX_lt : ∀ i < t, Measurable[ℱ t] (X i) := fun i hi ↦
    (ProbabilityTheory.measurable_prefixFiltration_succ X hX i).mono (ℱ.mono hi) le_rfl
  have hden_meas := measurable_mixtureWealth hX hm t
  have hnum_meas : Measurable[ℱ t] (fun ω ↦
      (∫ l in (-(1 - m)⁻¹)..(m⁻¹), l * ∏ i ∈ Finset.range t, (1 + l * (X i ω - m))) /
        ((1 - m)⁻¹ + m⁻¹)) := by
    have heq : (fun ω ↦
        (∫ l in (-(1 - m)⁻¹)..(m⁻¹), l * ∏ i ∈ Finset.range t, (1 + l * (X i ω - m))) /
          ((1 - m)⁻¹ + m⁻¹)) =
        fun ω ↦ ∑ s ∈ (Finset.range t).powerset,
          ((∏ i ∈ s, (1 + (X i ω - m) / m)) *
            ∏ i ∈ Finset.range t \ s, (1 - (X i ω - m) / (1 - m))) *
            (∫ p in (0 : ℝ)..1, ((p - m) / (m * (1 - m))) *
              (p ^ s.card * (1 - p) ^ (t - s.card))) := by
      ext ω
      rw [mixture_num_eq_integral_ktIntegrand X hm t ω]
      simp_rw [ProbabilityTheory.ktIntegrand_eq_sum_powerset, Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hfn : (fun p : ℝ ↦ ((p - m) / (m * (1 - m))) *
            (((∏ i ∈ s, (1 + (X i ω - m) / m)) *
              ∏ i ∈ Finset.range t \ s, (1 - (X i ω - m) / (1 - m))) *
              (p ^ s.card * (1 - p) ^ (t - s.card)))) =
            fun p : ℝ ↦ ((∏ i ∈ s, (1 + (X i ω - m) / m)) *
              ∏ i ∈ Finset.range t \ s, (1 - (X i ω - m) / (1 - m))) *
              (((p - m) / (m * (1 - m))) * (p ^ s.card * (1 - p) ^ (t - s.card))) := by
          ext p; ring
        rw [hfn, intervalIntegral.integral_const_mul]
      · intro s _
        have hcont : Continuous (fun p : ℝ ↦ ((p - m) / (m * (1 - m))) *
            (((∏ i ∈ s, (1 + (X i ω - m) / m)) *
              ∏ i ∈ Finset.range t \ s, (1 - (X i ω - m) / (1 - m))) *
              (p ^ s.card * (1 - p) ^ (t - s.card)))) := by fun_prop
        exact hcont.intervalIntegrable 0 1
    rw [heq]
    refine Finset.measurable_sum _ fun s hs ↦ ?_
    have hs_sub := Finset.mem_powerset.mp hs
    refine Measurable.mul_const (Measurable.mul ?_ ?_) _
    · refine Finset.measurable_prod _ fun i hi ↦ ?_
      exact measurable_const.add
        (((hX_lt i (Finset.mem_range.mp (hs_sub hi))).sub_const m).div_const m)
    · refine Finset.measurable_prod _ fun i hi ↦ ?_
      exact measurable_const.sub
        (((hX_lt i (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1)).sub_const m).div_const _)
  have hbet_eq : mixtureBet X m t = fun ω ↦
      ((∫ l in (-(1 - m)⁻¹)..(m⁻¹), l * ∏ i ∈ Finset.range t, (1 + l * (X i ω - m))) /
        ((1 - m)⁻¹ + m⁻¹)) / mixtureWealth X m t ω := by
    ext ω
    have hlen : (1 - m)⁻¹ + m⁻¹ ≠ 0 := by
      have hm0 := hm.1
      have hm1 := sub_pos.mpr hm.2
      positivity
    rw [mixtureBet_def, mixtureWealth_def, div_div_div_cancel_right₀ hlen]
  rw [hbet_eq]
  exact (hnum_meas.div hden_meas).stronglyMeasurable

/-- Exact telescoping identity: `bettingWealth X (mixtureBet X) m n ω = mixtureWealth X m n ω`
for `m ∈ (0, 1)` when `X_i ∈ [0, 1]`. -/
theorem bettingWealth_mixtureBet_eq {Ω : Type*} (X : ℕ → Ω → ℝ) {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} {ω : Ω} (hX : ∀ i < n, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    bettingWealth X (mixtureBet X) m n ω = mixtureWealth X m n ω := by
  have hm0 : 0 < m := hm.1
  have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
  have hlen : (1 - m)⁻¹ + m⁻¹ ≠ 0 := by positivity
  induction n with
  | zero =>
    rw [bettingWealth_zero, mixtureWealth_def]
    simp only [Finset.range_zero, Finset.prod_empty, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, sub_neg_eq_add]
    have hpos : (0 : ℝ) < m⁻¹ + (1 - m)⁻¹ := by positivity
    rw [add_comm ((1 - m)⁻¹) m⁻¹]
    exact (div_self hpos.ne').symm
  | succ k ih =>
    have hk_X : ∀ i < k, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ hX i (Nat.lt_succ_of_lt hi)
    have hden_pos : 0 < mixtureWealth X m k ω := mixtureWealth_pos X hm hk_X
    have hden_int_ne : (∫ l in (-(1 - m)⁻¹)..(m⁻¹),
        ∏ i ∈ Finset.range k, (1 + l * (X i ω - m))) ≠ 0 := by
      rw [mixtureWealth_def] at hden_pos
      intro h0
      rw [h0, zero_div] at hden_pos
      exact lt_irrefl 0 hden_pos
    rw [bettingWealth_succ, ih hk_X, mixtureWealth_def, mixtureWealth_def, mixtureBet_def]
    let w : ℝ → ℝ := fun l ↦ ∏ i ∈ Finset.range k, (1 + l * (X i ω - m))
    have hden_w : (∫ l in (-(1 - m)⁻¹)..(m⁻¹), w l) ≠ 0 := hden_int_ne
    have hcont_w : Continuous w := by dsimp [w]; fun_prop
    have hint_w : IntervalIntegrable w volume (-(1 - m)⁻¹) m⁻¹ := hcont_w.intervalIntegrable _ _
    have hint_lw : IntervalIntegrable (fun l ↦ l * w l) volume (-(1 - m)⁻¹) m⁻¹ :=
      (continuous_id.mul hcont_w).intervalIntegrable _ _
    have hprod_succ : ∀ l : ℝ,
        (∏ i ∈ Finset.range (k + 1), (1 + l * (X i ω - m))) =
          w l + (X k ω - m) * (l * w l) := fun l ↦ by
      rw [Finset.prod_range_succ]; dsimp [w]; ring
    simp_rw [hprod_succ]
    rw [intervalIntegral.integral_add hint_w (hint_lw.const_mul _),
      intervalIntegral.integral_const_mul]
    change ((∫ l in (-(1 - m)⁻¹)..m⁻¹, w l) / ((1 - m)⁻¹ + m⁻¹)) *
        (1 + ((∫ l in (-(1 - m)⁻¹)..m⁻¹, l * w l) / ∫ l in (-(1 - m)⁻¹)..m⁻¹, w l) *
          (X k ω - m)) =
      ((∫ l in (-(1 - m)⁻¹)..m⁻¹, w l) +
        (X k ω - m) * ∫ l in (-(1 - m)⁻¹)..m⁻¹, l * w l) / ((1 - m)⁻¹ + m⁻¹)
    field_simp [hlen, hden_w]

private lemma ktIntegrand_le_succ_mul_mixtureWealth {Ω : Type*} (X : ℕ → Ω → ℝ) {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) {ω : Ω} (hX : ∀ i < n, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.ktIntegrand m (1 - m) (fun i ↦ X i ω - m) n p ≤
      ((n : ℝ) + 1) * mixtureWealth X m n ω := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [ProbabilityTheory.ktIntegrand_eq_sum_powerset, mixtureWealth_eq_sum_powerset X hm n ω,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hc_nn := mixture_powerset_coeff_nonneg hm hX s hs
  have hcard : s.card ≤ n := by simpa using Finset.card_le_card (Finset.mem_powerset.mp hs)
  have hbinom : (Nat.choose n s.card : ℝ) * (p ^ s.card * (1 - p) ^ (n - s.card)) ≤ 1 := by
    have hsum_bin := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at hsum_bin
    have hmem : s.card ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hcard)
    have hterm := Finset.single_le_sum (f := fun k ↦ p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ))
      (fun k _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hp.1 k) (pow_nonneg (sub_nonneg.mpr hp.2) _))
        (Nat.cast_nonneg _)) hmem
    linarith [hsum_bin]
  have hch_pos : (0 : ℝ) < Nat.choose n s.card := Nat.cast_pos.mpr (Nat.choose_pos hcard)
  have hterm_le : p ^ s.card * (1 - p) ^ (n - s.card) ≤
      ((n : ℝ) + 1) * (((n + 1 : ℝ) * Nat.choose n s.card)⁻¹) := by
    calc p ^ s.card * (1 - p) ^ (n - s.card)
        ≤ (Nat.choose n s.card : ℝ)⁻¹ := by
          rw [← one_div, le_div_iff₀ hch_pos]
          linarith
      _ = ((n : ℝ) + 1) * (((n + 1 : ℝ) * Nat.choose n s.card)⁻¹) := by
          field_simp [hn1_pos.ne', hch_pos.ne']
  calc ((∏ i ∈ s, (1 + (X i ω - m) / m)) *
          ∏ i ∈ Finset.range n \ s, (1 - (X i ω - m) / (1 - m))) *
        (p ^ s.card * (1 - p) ^ (n - s.card))
      ≤ ((∏ i ∈ s, (1 + (X i ω - m) / m)) *
          ∏ i ∈ Finset.range n \ s, (1 - (X i ω - m) / (1 - m))) *
        (((n : ℝ) + 1) * (((n + 1 : ℝ) * Nat.choose n s.card)⁻¹)) :=
        mul_le_mul_of_nonneg_left hterm_le hc_nn
    _ = ((n : ℝ) + 1) * (((∏ i ∈ s, (1 + (X i ω - m) / m)) *
          ∏ i ∈ Finset.range n \ s, (1 - (X i ω - m) / (1 - m))) *
          (((n + 1 : ℝ) * Nat.choose n s.card)⁻¹)) := by ring

/-- Uniform regret bound for `mixtureBet`: `R_n(m) ≤ log(n + 1)` for all `m ∈ (0, 1)` and
all `[0, 1]`-valued observations (`def:mixture-method`). -/
theorem bettingRegret_mixtureBet_le_log_succ {Ω : Type*} (X : ℕ → Ω → ℝ) {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) {ω : Ω} (hX : ∀ i < n, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    bettingRegret X (mixtureBet X) m n ω ≤ Real.log ((n : ℝ) + 1) := by
  have hm0 : 0 < m := hm.1
  have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
  have hmix_pos : 0 < mixtureWealth X m n ω := mixtureWealth_pos X hm hX
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hm01 : 0 ≤ m * (1 - m) := (mul_pos hm0 hm1).le
  have hprod_le : ∀ l ∈ Set.Icc (-(1 - m)⁻¹) m⁻¹,
      ∏ t ∈ Finset.range n, (1 + l * (X t ω - m)) ≤ ((n : ℝ) + 1) * mixtureWealth X m n ω := by
    intro l hl
    set p : ℝ := m + l * m * (1 - m)
    have hp0 : 0 ≤ p := by
      have : -(1 - m)⁻¹ * m * (1 - m) ≤ l * m * (1 - m) := by nlinarith [hl.1, hm01]
      have hcalc : m + -(1 - m)⁻¹ * m * (1 - m) = 0 := by field_simp [hm1.ne']; ring
      linarith
    have hp1 : p ≤ 1 := by
      have : l * m * (1 - m) ≤ m⁻¹ * m * (1 - m) := by nlinarith [hl.2, hm01]
      have hcalc : m + m⁻¹ * m * (1 - m) = 1 := by field_simp [hm0.ne']; ring
      linarith
    have hkt_eq : (∏ t ∈ Finset.range n, (1 + l * (X t ω - m))) =
        ProbabilityTheory.ktIntegrand m (1 - m) (fun i ↦ X i ω - m) n p := by
      rw [ProbabilityTheory.ktIntegrand_def]
      exact Finset.prod_congr rfl fun i _ ↦ mixture_change_var_factor hm0.ne' hm1.ne'
    rw [hkt_eq]
    exact ktIntegrand_le_succ_mul_mixtureWealth X hm n hX ⟨hp0, hp1⟩
  have hone_le : 1 ≤ ((n : ℝ) + 1) * mixtureWealth X m n ω := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-(1 - m)⁻¹) m⁻¹ :=
      ⟨by linarith [inv_pos.mpr hm1], (inv_pos.mpr hm0).le⟩
    simpa using hprod_le 0 h0_mem
  have hlog_bd : ∀ l ∈ Set.Icc (-(1 - m)⁻¹) m⁻¹,
      Real.log (∏ t ∈ Finset.range n, (1 + l * (X t ω - m))) ≤
        Real.log ((n : ℝ) + 1) + Real.log (mixtureWealth X m n ω) := by
    intro l hl
    have hle := hprod_le l hl
    rcases le_total (∏ t ∈ Finset.range n, (1 + l * (X t ω - m))) 0 with hp_le0 | hp_nn
    · have hp0 : ∏ t ∈ Finset.range n, (1 + l * (X t ω - m)) = 0 := by
        refine le_antisymm hp_le0 (Finset.prod_nonneg fun t ht ↦ ?_)
        have hxi := hX t (Finset.mem_range.mp ht)
        rcases le_total (X t ω - m) 0 with hneg | hpos
        · have h1 : m⁻¹ * (X t ω - m) ≤ l * (X t ω - m) := mul_le_mul_of_nonpos_right hl.2 hneg
          have h2 : m⁻¹ * (-m) ≤ m⁻¹ * (X t ω - m) :=
            mul_le_mul_of_nonneg_left (by linarith [hxi.1]) (inv_pos.mpr hm0).le
          have h3 : m⁻¹ * (-m) = -1 := by field_simp [hm0.ne']
          linarith
        · have h1 : -(1 - m)⁻¹ * (X t ω - m) ≤ l * (X t ω - m) :=
            mul_le_mul_of_nonneg_right hl.1 hpos
          have h2 : -(1 - m)⁻¹ * (1 - m) ≤ -(1 - m)⁻¹ * (X t ω - m) := by
            nlinarith [inv_pos.mpr hm1, hxi.2]
          have h3 : -(1 - m)⁻¹ * (1 - m) = -1 := by field_simp [hm1.ne']
          linarith
      rw [hp0, Real.log_zero, ← Real.log_mul hn1_pos.ne' hmix_pos.ne']
      exact Real.log_nonneg hone_le
    · rcases hp_nn.lt_or_eq with hp_pos | hp0
      · rw [← Real.log_mul hn1_pos.ne' hmix_pos.ne']
        exact Real.log_le_log hp_pos hle
      · rw [← hp0, Real.log_zero, ← Real.log_mul hn1_pos.ne' hmix_pos.ne']
        exact Real.log_nonneg hone_le
  rw [bettingRegret_def, bettingWealth_mixtureBet_eq X hm hX]
  have hne : ((fun l : ℝ ↦ Real.log (∏ t ∈ Finset.range n, (1 + l * (X t ω - m)))) ''
      Set.Icc (-(1 - m)⁻¹) m⁻¹).Nonempty :=
    ⟨0, 0, ⟨by linarith [inv_pos.mpr hm1], (inv_pos.mpr hm0).le⟩, by simp⟩
  have hsup : sSup ((fun l : ℝ ↦ Real.log (∏ t ∈ Finset.range n, (1 + l * (X t ω - m)))) ''
      Set.Icc (-(1 - m)⁻¹) m⁻¹) ≤
      Real.log ((n : ℝ) + 1) + Real.log (mixtureWealth X m n ω) := by
    refine csSup_le hne ?_
    rintro _ ⟨l, hl, rfl⟩
    exact hlog_bd l hl
  linarith

/-- Uniform `log n + 2` regret bound for `mixtureBet` (`n ≥ 1`, `def:mixture-method`). -/
theorem bettingRegret_mixtureBet_le_log_add_two {Ω : Type*} (X : ℕ → Ω → ℝ) {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hX : ∀ i < n, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    bettingRegret X (mixtureBet X) m n ω ≤ Real.log n + 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : Real.log ((n : ℝ) + 1) ≤ Real.log n + Real.log 2 := by
    rw [← Real.log_mul hn_pos.ne' two_ne_zero]
    exact Real.log_le_log (by positivity)
      (by linarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn])
  have h2 : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  exact (bettingRegret_mixtureBet_le_log_succ X hm n hX).trans (by linarith)

/-- Uniform `1.8 * log n` regret bound for `mixtureBet` for all `n ≥ 13`
(`def:mixture-method`). -/
theorem bettingRegret_mixtureBet_le_const_mul_log {Ω : Type*} (X : ℕ → Ω → ℝ) {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 13 ≤ n) {ω : Ω}
    (hX : ∀ i < n, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    bettingRegret X (mixtureBet X) m n ω ≤ (9 / 5 : ℝ) * Real.log n := by
  have hreg := bettingRegret_mixtureBet_le_log_add_two X hm (by omega) hX
  have hn13 : (13 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : Real.exp (5 / 2 : ℝ) < 13 := by
    have he := Real.exp_one_lt_d9
    have hpow : Real.exp (5 / 2 : ℝ) = Real.exp 1 ^ 2 * Real.sqrt (Real.exp 1) := by
      rw [show (5 / 2 : ℝ) = (2 : ℕ) * 1 + 1 / 2 by norm_num, Real.exp_add, Real.exp_nat_mul,
        Real.exp_half]
    have hsqrt : Real.sqrt (Real.exp 1) < (165 : ℝ) / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hsq : Real.exp 1 ^ 2 < (27182818286 / 10000000000 : ℝ) ^ 2 := by
      have he' : Real.exp 1 < 27182818286 / 10000000000 := by linarith
      exact pow_lt_pow_left₀ he' (Real.exp_pos 1).le two_ne_zero
    rw [hpow]
    nlinarith [Real.exp_pos 1, Real.sqrt_nonneg (Real.exp 1)]
  have hlog_ge : (5 / 2 : ℝ) ≤ Real.log n := by
    have h25 : 5 / 2 < Real.log 13 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    exact h25.le.trans (Real.log_le_log (by norm_num) hn13)
  linarith

/-- The uniform continuous mixture strategy is no-regret (`IsNoRegret`). -/
theorem isNoRegret_mixtureBet {Ω : Type*} (X : ℕ → Ω → ℝ) :
    IsNoRegret X (mixtureBet X) (fun n _ ↦ Real.log ((n : ℝ) + 1)) := by
  rw [isNoRegret_iff]
  refine ⟨fun m _ ↦ ?_, fun m hm n ω hX ↦
    ⟨fun t ht ↦ Set.Ioo_subset_Icc_self (mixtureBet_mem_Ioo X hm fun i hi ↦ hX i (hi.trans ht)),
      by rw [bettingWealth_mixtureBet_eq X hm hX]; exact mixtureWealth_pos X hm hX,
      bettingRegret_mixtureBet_le_log_succ X hm n hX⟩⟩
  have h1 : Tendsto (fun x : ℝ ↦ Real.log (x + 1) / x) atTop (𝓝 0) := by
    have hsq : ∀ᶠ x : ℝ in atTop, ‖Real.log (x + 1) / x‖ ≤ 2 / Real.sqrt x := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hx1 : 1 ≤ x + 1 := by linarith
      have hlog_nn : 0 ≤ Real.log (x + 1) := Real.log_nonneg hx1
      have hrt_le : Real.log (x + 1) ≤ 2 * Real.sqrt x := by
        have hsqrt1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < x + 1))
        have hlog2 : Real.log (x + 1) = 2 * Real.log (Real.sqrt (x + 1)) := by
          have h2 := Real.log_pow (Real.sqrt (x + 1)) 2
          rw [Real.sq_sqrt (by linarith : 0 ≤ x + 1)] at h2
          simpa using h2
        have hsub : Real.sqrt (x + 1) - 1 ≤ Real.sqrt x := by
          have hs_sq : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
          have hrt_sq : (Real.sqrt x + 1) ^ 2 = x + 1 + 2 * Real.sqrt x := by
            rw [add_sq, Real.sq_sqrt hx_pos.le]; ring
          have hle_sq : Real.sqrt (x + 1) ^ 2 ≤ (Real.sqrt x + 1) ^ 2 := by
            linarith [Real.sqrt_nonneg x]
          nlinarith [Real.sqrt_nonneg (x + 1), Real.sqrt_nonneg x]
        linarith
      rw [Real.norm_of_nonneg (div_nonneg hlog_nn hx_pos.le)]
      calc Real.log (x + 1) / x ≤ (2 * Real.sqrt x) / x :=
            div_le_div_of_nonneg_right hrt_le hx_pos.le
        _ = 2 / Real.sqrt x := by
            have hrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
            rw [div_eq_div_iff hx_pos.ne' hrt_ne, mul_assoc, Real.mul_self_sqrt hx_pos.le]
    have hzero : Tendsto (fun x : ℝ ↦ 2 / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hsq hzero)
  exact h1.comp tendsto_natCast_atTop_atTop

/-- Boundary-extended uniform mixture betting wealth defines a valid time-uniform `(1 - α)`
confidence sequence on `[0, 1]` for all `0 < α < 1` (`def:mixture-method`, `def:betting-CS-def`).
-/
theorem mixtureWealthExt_cs_valid {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hcond : ∀ k, P[X k | ProbabilityTheory.prefixFiltration X hX k] =ᵐ[P] fun _ ↦ ∫ ω, X 0 ω ∂P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let μ := ∫ x, X 0 x ∂P
    let C := ProbabilityTheory.runningIntersection (bettingCIExt (mixtureWealthExt X) α)
    (∀ m n, MeasurableSet[ProbabilityTheory.prefixFiltration X hX n] {ω | m ∈ C n ω}) ∧
      P.real {ω | ∃ n : ℕ, μ ∉ C n ω} ≤ α := by
  intro μ C
  set ℱ := ProbabilityTheory.prefixFiltration X hX
  have hX_int : ∀ k, Integrable (X k) P := fun k ↦
    Integrable.of_bound (hX k).aestronglyMeasurable 1
      ((hX01 k).mono fun ω hω ↦ by rw [Real.norm_of_nonneg hω.1]; exact hω.2)
  have hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ := fun k ↦ by
    have h1 := integral_condExp (ℱ.le k) (f := X k) (μ := P)
    have h2 : ∫ ω, (P[X k | ℱ k]) ω ∂P = ∫ _ω, μ ∂P := integral_congr_ae (hcond k)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h2
    exact h1.symm.trans h2
  have hμ_mem : μ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg_of_ae ((hX01 0).mono fun ω hω ↦ hω.1), ?_⟩
    calc μ ≤ ∫ _ω, (1 : ℝ) ∂P :=
          integral_mono_ae (hX_int 0) (integrable_const 1) ((hX01 0).mono fun ω hω ↦ hω.2)
      _ = 1 := by simp
  have h1lt : (1 : ℝ≥0∞) < ENNReal.ofReal (1 / α) :=
    ENNReal.one_lt_ofReal.mpr (one_lt_one_div hα0 hα1)
  have hmeas_base :
      ∀ m n, MeasurableSet[ℱ n] {ω | m ∈ bettingCIExt (mixtureWealthExt X) α n ω} := by
    intro m n
    by_cases hm : m ∈ Set.Icc (0 : ℝ) 1
    · rcases eq_or_ne m 0 with rfl | hm0
      · have heq : {ω | (0 : ℝ) ∈ bettingCIExt (mixtureWealthExt X) α n ω} =
            ⋂ i ∈ Finset.range n, {ω | X i ω = 0} := by
          ext ω
          simp only [mem_bettingCIExt_iff, hm, true_and, mixtureWealthExt_def, ↓reduceIte,
            Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
          split_ifs with hall
          · exact iff_of_true h1lt hall
          · exact iff_of_false not_top_lt hall
        rw [heq]
        refine MeasurableSet.biInter (Set.to_countable _) fun i hi ↦ ?_
        have hi_meas : Measurable[ℱ n] (X i) :=
          (ProbabilityTheory.measurable_prefixFiltration_succ X hX i).mono
            (ℱ.mono (Finset.mem_range.mp hi)) le_rfl
        exact hi_meas (measurableSet_singleton 0)
      · rcases eq_or_ne m 1 with rfl | hm1
        · have heq : {ω | (1 : ℝ) ∈ bettingCIExt (mixtureWealthExt X) α n ω} =
              ⋂ i ∈ Finset.range n, {ω | X i ω = 1} := by
            ext ω
            simp only [mem_bettingCIExt_iff, hm, true_and, mixtureWealthExt_def,
              one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
            split_ifs with hall
            · exact iff_of_true h1lt hall
            · exact iff_of_false not_top_lt hall
          rw [heq]
          refine MeasurableSet.biInter (Set.to_countable _) fun i hi ↦ ?_
          have hi_meas : Measurable[ℱ n] (X i) :=
            (ProbabilityTheory.measurable_prefixFiltration_succ X hX i).mono
              (ℱ.mono (Finset.mem_range.mp hi)) le_rfl
          exact hi_meas (measurableSet_singleton 1)
        · have hmIoo : m ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hm.1 hm0.symm, lt_of_le_of_ne hm.2 hm1⟩
          have heq : {ω | m ∈ bettingCIExt (mixtureWealthExt X) α n ω} =
              {ω | mixtureWealth X m n ω < 1 / α} := by
            ext ω
            simp only [mem_bettingCIExt_iff, hm, true_and,
              mixtureWealthExt_of_mem_Ioo X hmIoo n ω, Set.mem_ofPred_eq,
              ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hα0)]
          rw [heq]
          exact measurableSet_lt (measurable_mixtureWealth hX hmIoo n) measurable_const
    · have heq : {ω | m ∈ bettingCIExt (mixtureWealthExt X) α n ω} = ∅ := by ext ω; simp [hm]
      rw [heq]
      exact @MeasurableSet.empty Ω (ℱ n)
  refine ⟨fun m n ↦ ?_, ?_⟩
  · have heq : {ω | m ∈ C n ω} = ⋂ k ≤ n, {ω | m ∈ bettingCIExt (mixtureWealthExt X) α k ω} := by
      ext ω; simp [C, ProbabilityTheory.mem_runningIntersection_iff]
    rw [heq]
    exact MeasurableSet.biInter (Set.to_countable _) fun k hk ↦ ℱ.mono hk _ (hmeas_base m k)
  · rcases eq_or_ne μ 0 with hμ0 | hμ0
    · have hae0 : ∀ᵐ ω ∂P, ∀ k : ℕ, X k ω = 0 := by
        rw [ae_all_iff]
        intro k
        exact (integral_eq_zero_iff_of_nonneg_ae ((hX01 k).mono fun ω hω ↦ hω.1) (hX_int k)).mp
          ((hX_mean k).trans hμ0)
      have hzero : P {ω | ∃ n : ℕ, μ ∉ C n ω} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae0)
        intro hall
        rcases hω with ⟨n, hn⟩
        apply hn
        dsimp only [C]
        rw [ProbabilityTheory.mem_runningIntersection_iff]
        intro k _
        simp only [mem_bettingCIExt_iff, hμ0, Set.mem_Icc, le_refl, zero_le_one, and_self,
          true_and, mixtureWealthExt_def, ↓reduceIte]
        split_ifs with h
        · exact h1lt
        · exact False.elim (h fun i _ ↦ hall i)
      simp [measureReal_def, hzero, hα0.le]
    · rcases eq_or_ne μ 1 with hμ1 | hμ1
      · have hae1 : ∀ᵐ ω ∂P, ∀ k : ℕ, X k ω = 1 := by
          rw [ae_all_iff]
          intro k
          have h1sub : ∫ ω, (1 - X k ω) ∂P = 0 := by
            rw [integral_sub (integrable_const 1) (hX_int k), integral_const, probReal_univ,
              smul_eq_mul, one_mul, hX_mean k, hμ1, sub_self]
          have hnn : 0 ≤ᵐ[P] fun ω ↦ 1 - X k ω :=
            (hX01 k).mono fun ω hω ↦ sub_nonneg.mpr hω.2
          filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn
            ((integrable_const 1).sub (hX_int k))).mp h1sub] with ω hω
          exact sub_eq_zero.mp hω |>.symm
        have hzero : P {ω | ∃ n : ℕ, μ ∉ C n ω} = 0 := by
          refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae1)
          intro hall
          rcases hω with ⟨n, hn⟩
          apply hn
          dsimp only [C]
          rw [ProbabilityTheory.mem_runningIntersection_iff]
          intro k _
          simp only [mem_bettingCIExt_iff, hμ1, Set.mem_Icc, zero_le_one, le_refl, and_self,
            true_and, mixtureWealthExt_def, one_ne_zero, ↓reduceIte]
          split_ifs with h
          · exact h1lt
          · exact False.elim (h fun i _ ↦ hall i)
        simp [measureReal_def, hzero, hα0.le]
      · have hμ_Ioo : μ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hμ_mem.1 hμ0.symm, lt_of_le_of_ne hμ_mem.2 hμ1⟩
        have hX_sm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n) := fun n ↦
          (ProbabilityTheory.measurable_prefixFiltration_succ X hX n).stronglyMeasurable
        have hfac_nn : ∀ n, 0 ≤ᵐ[P] fun ω ↦
            1 + mixtureBet X μ n ω * (X n ω - μ) := fun n ↦ by
          have hae_all : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hX01
          filter_upwards [hae_all] with ω hω
          simp only [Pi.zero_apply]
          have hbet := mixtureBet_mem_Ioo X hμ_Ioo (t := n) (fun i _ ↦ hω i)
          rcases le_total (X n ω - μ) 0 with hneg | hnonneg
          · have h1 : μ⁻¹ * (X n ω - μ) ≤ mixtureBet X μ n ω * (X n ω - μ) :=
              mul_le_mul_of_nonpos_right hbet.2.le hneg
            have h2 : μ⁻¹ * (-μ) ≤ μ⁻¹ * (X n ω - μ) :=
              mul_le_mul_of_nonneg_left (by linarith [(hω n).1]) (inv_pos.mpr hμ_Ioo.1).le
            have h3 : μ⁻¹ * (-μ) = -1 := by field_simp [hμ_Ioo.1.ne']
            linarith
          · have h1 : -(1 - μ)⁻¹ * (X n ω - μ) ≤ mixtureBet X μ n ω * (X n ω - μ) :=
              mul_le_mul_of_nonneg_right hbet.1.le hnonneg
            have hm1_pos : 0 < 1 - μ := sub_pos.mpr hμ_Ioo.2
            have h2 : -(1 - μ)⁻¹ * (1 - μ) ≤ -(1 - μ)⁻¹ * (X n ω - μ) := by
              nlinarith [inv_pos.mpr hm1_pos, (hω n).2]
            have h3 : -(1 - μ)⁻¹ * (1 - μ) = -1 := by field_simp [hm1_pos.ne']
            linarith
        have heproc : ProbabilityTheory.IsEProcess (bettingWealth X (mixtureBet X) μ) ℱ P := by
          have hbw : bettingWealth X (mixtureBet X) μ =
              ProbabilityTheory.bettingWealthProcess X (mixtureBet X μ) μ := by
            ext n ω; exact bettingWealth_def X (mixtureBet X) μ n ω
          rw [hbw]
          exact ProbabilityTheory.isEProcess_bettingWealthProcess_of_condExp_eq hX_sm hX_int
            (stronglyMeasurable_mixtureBet hX hμ_Ioo) hfac_nn hcond
        have hae_all : ∀ᵐ ω ∂P, ∀ k : ℕ, X k ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hX01
        have hsub : {ω | ∃ n : ℕ, μ ∉ C n ω} ⊆
            {ω | ∃ n : ℕ, 1 / α ≤ bettingWealth X (mixtureBet X) μ n ω} ∪
              {ω | ¬ ∀ k : ℕ, X k ω ∈ Set.Icc (0 : ℝ) 1} := by
          rintro ω ⟨n, hn⟩
          by_cases hall : ∀ k : ℕ, X k ω ∈ Set.Icc (0 : ℝ) 1
          · refine Or.inl ?_
            dsimp only [C] at hn
            rw [ProbabilityTheory.mem_runningIntersection_iff] at hn
            push Not at hn
            rcases hn with ⟨k, _, hk⟩
            refine ⟨k, ?_⟩
            simp only [mem_bettingCIExt_iff, hμ_mem, true_and,
              mixtureWealthExt_of_mem_Ioo X hμ_Ioo k ω, not_lt] at hk
            rw [bettingWealth_mixtureBet_eq X hμ_Ioo (fun i _ ↦ hall i)]
            exact (ENNReal.ofReal_le_ofReal_iff (mixtureWealth_pos X hμ_Ioo
              (fun i _ ↦ hall i)).le).mp hk
          · exact Or.inr hall
        have hnull : P {ω | ¬ ∀ k : ℕ, X k ω ∈ Set.Icc (0 : ℝ) 1} = 0 := ae_iff.mp hae_all
        calc P.real {ω | ∃ n : ℕ, μ ∉ C n ω}
            ≤ P.real ({ω | ∃ n : ℕ, 1 / α ≤ bettingWealth X (mixtureBet X) μ n ω} ∪
                {ω | ¬ ∀ k : ℕ, X k ω ∈ Set.Icc (0 : ℝ) 1}) :=
              measureReal_mono hsub (measure_ne_top P _)
          _ ≤ P.real {ω | ∃ n : ℕ, 1 / α ≤ bettingWealth X (mixtureBet X) μ n ω} +
                P.real {ω | ¬ ∀ k : ℕ, X k ω ∈ Set.Icc (0 : ℝ) 1} := measureReal_union_le _ _
          _ = P.real {ω | ∃ n : ℕ, 1 / α ≤ bettingWealth X (mixtureBet X) μ n ω} := by
              simp only [measureReal_def, hnull, ENNReal.toReal_zero, add_zero]
          _ ≤ α := heproc.measureReal_exists_one_div_le hα0

private lemma continuous_le_iSup_rat_Ici {f : ℝ → ℝ≥0∞} (hf : Continuous f) {a r : ℝ}
    (har : a ≤ r) : f r ≤ ⨆ q : {q : ℚ // a ≤ (q : ℝ)}, f q.1 := by
  by_contra! hlt
  have hopen : IsOpen {x : ℝ | (⨆ q : {q : ℚ // a ≤ (q : ℝ)}, f q.1) < f x} :=
    isOpen_Ioi.preimage hf
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen r hlt
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < r + ε by linarith)
  have hq_ge : a ≤ (q : ℝ) := har.trans hq1.le
  have hdist : dist (q : ℝ) r < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]
    linarith
  have hlt_q : (⨆ q' : {q' : ℚ // a ≤ (q' : ℝ)}, f q'.1) < f q := hball hdist
  exact (le_iSup (fun q' : {q' : ℚ // a ≤ (q' : ℝ)} ↦ f q'.1) ⟨q, hq_ge⟩).not_gt hlt_q

private lemma continuous_le_iSup_rat_Iic {f : ℝ → ℝ≥0∞} (hf : Continuous f) {b r : ℝ}
    (hrb : r ≤ b) : f r ≤ ⨆ q : {q : ℚ // (q : ℝ) ≤ b}, f q.1 := by
  by_contra! hlt
  have hopen : IsOpen {x : ℝ | (⨆ q : {q : ℚ // (q : ℝ) ≤ b}, f q.1) < f x} :=
    isOpen_Ioi.preimage hf
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen r hlt
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r - ε < r by linarith)
  have hq_le : (q : ℝ) ≤ b := hq2.le.trans hrb
  have hdist : dist (q : ℝ) r < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq2)]
    linarith
  have hlt_q : (⨆ q' : {q' : ℚ // (q' : ℝ) ≤ b}, f q'.1) < f q := hball hdist
  exact (le_iSup (fun q' : {q' : ℚ // (q' : ℝ) ≤ b} ↦ f q'.1) ⟨q, hq_le⟩).not_gt hlt_q

private lemma continuous_le_iSup_rat_Icc {f : ℝ → ℝ≥0∞} (hf : Continuous f) {a b r : ℝ}
    (hab : a < b) (hr : r ∈ Set.Icc a b) :
    f r ≤ ⨆ q : {q : ℚ // a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b}, f q.1 := by
  by_contra! hlt
  have hopen : IsOpen {x : ℝ | (⨆ q : {q : ℚ // a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b}, f q.1) < f x} :=
    isOpen_Ioi.preimage hf
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen r hlt
  have hlt_ab : max a (r - ε) < min b (r + ε) :=
    lt_min (max_lt hab (by linarith [hr.2])) (max_lt (by linarith [hr.1]) (by linarith))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt_ab
  have hq_mem : a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b :=
    ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩
  have hdist : dist (q : ℝ) r < ε := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right _ _).trans_lt hq1],
      by linarith [hq2.trans_le (min_le_right _ _)]⟩
  have hlt_q : (⨆ q' : {q' : ℚ // a ≤ (q' : ℝ) ∧ (q' : ℝ) ≤ b}, f q'.1) < f q := hball hdist
  exact (le_iSup (fun q' : {q' : ℚ // a ≤ (q' : ℝ) ∧ (q' : ℝ) ≤ b} ↦ f q'.1)
    ⟨q, hq_mem⟩).not_gt hlt_q

private lemma measurable_coinOptimalWealth_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    Measurable[ProbabilityTheory.prefixFiltration X hX n]
      (fun ω ↦ ProbabilityTheory.coinOptimalWealth m (1 - m) (fun t ↦ X t ω - m) n) := by
  set ℱ := ProbabilityTheory.prefixFiltration X hX
  have hX_lt : ∀ t < n, Measurable[ℱ n] (X t) := fun t ht ↦
    (ProbabilityTheory.measurable_prefixFiltration_succ X hX t).mono (ℱ.mono ht) le_rfl
  have hmeas_real : ∀ r : ℝ, Measurable[ℱ n]
      (fun ω ↦ ProbabilityTheory.coinWealth (fun _ ↦ (r : EReal)) (fun t ↦ X t ω - m) n) := by
    intro r
    have heq : (fun ω ↦
        ProbabilityTheory.coinWealth (fun _ ↦ (r : EReal)) (fun t ↦ X t ω - m) n) =
        fun ω ↦ ∏ t ∈ Finset.range n, ENNReal.ofReal (1 + r * (X t ω - m)) := by
      ext ω
      rw [ProbabilityTheory.coinWealth_def]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [ProbabilityTheory.coinFactor_coe]
    rw [heq]
    refine Finset.measurable_prod _ fun t ht ↦ ?_
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.add
        (measurable_const.mul ((hX_lt t (Finset.mem_range.mp ht)).sub_const m)))
  have hcont : ∀ (c : ℕ → ℝ),
      Continuous (fun r : ℝ ↦ ProbabilityTheory.coinWealth (fun _ ↦ (r : EReal)) c n) := by
    intro c
    have heq : (fun r : ℝ ↦ ProbabilityTheory.coinWealth (fun _ ↦ (r : EReal)) c n) =
        fun r ↦ ENNReal.ofReal (∏ t ∈ Finset.range n, max 0 (1 + r * c t)) := by
      ext r
      rw [ProbabilityTheory.coinWealth_def,
        ENNReal.ofReal_prod_of_nonneg (fun t _ ↦ le_max_left 0 _)]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [ProbabilityTheory.coinFactor_coe]
      rcases le_total 0 (1 + r * c t) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr h]
    rw [heq]
    exact ENNReal.continuous_ofReal.comp
      (continuous_finsetProd _ fun t _ ↦
        continuous_const.max (continuous_const.add (continuous_id.mul continuous_const)))
  rcases eq_or_ne m 0 with rfl | hm0
  · have heq : (fun ω ↦ ProbabilityTheory.coinOptimalWealth 0 (1 - 0) (fun t ↦ X t ω - 0) n) =
        fun ω ↦ ProbabilityTheory.coinWealth (fun _ ↦ (⊤ : EReal)) (fun t ↦ X t ω - 0) n ⊔
          ⨆ q : {q : ℚ // (-1 : ℝ) ≤ (q : ℝ)},
            ProbabilityTheory.coinWealth (fun _ ↦ ((q.1 : ℝ) : EReal)) (fun t ↦ X t ω - 0) n := by
      ext ω
      rw [ProbabilityTheory.coinOptimalWealth_def]
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun α hα ↦ ?_
        rw [ProbabilityTheory.coinBetDomain_def] at hα
        simp only [sub_zero, one_ne_zero, ↓reduceIte, div_one, Set.mem_Icc] at hα
        cases α with
        | top => exact le_sup_left
        | bot =>
          exfalso
          have hbot : ((-1 : ℝ) : EReal) ≤ (⊥ : EReal) := hα.1
          exact not_le_of_gt (EReal.bot_lt_coe (-1)) hbot
        | coe r =>
          have hr : (-1 : ℝ) ≤ r := by exact_mod_cast hα.1
          exact le_trans (continuous_le_iSup_rat_Ici (hcont _) hr) le_sup_right
      · refine sup_le ?_ (iSup_le fun q ↦ ?_)
        · refine ProbabilityTheory.coinWealth_le_coinOptimalWealth ?_ _ _
          rw [ProbabilityTheory.coinBetDomain_def]
          simp
        · refine ProbabilityTheory.coinWealth_le_coinOptimalWealth ?_ _ _
          rw [ProbabilityTheory.coinBetDomain_def]
          simp only [sub_zero, one_ne_zero, ↓reduceIte, div_one, Set.mem_Icc, le_top, and_true]
          exact_mod_cast q.2
    rw [heq]
    have hmeas_top : Measurable[ℱ n]
        (fun ω ↦ ProbabilityTheory.coinWealth (fun _ ↦ (⊤ : EReal)) (fun t ↦ X t ω - 0) n) := by
      have heq_top : (fun ω ↦ ProbabilityTheory.coinWealth (fun _ ↦ (⊤ : EReal))
          (fun t ↦ X t ω - 0) n) = fun ω ↦ ∏ t ∈ Finset.range n,
            if 0 < X t ω then (⊤ : ℝ≥0∞) else if X t ω = 0 then 1 else 0 := by
        ext ω
        rw [ProbabilityTheory.coinWealth_def]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [sub_zero, ProbabilityTheory.coinFactor_top]
      rw [heq_top]
      refine Finset.measurable_prod _ fun t ht ↦ ?_
      have ht_m := hX_lt t (Finset.mem_range.mp ht)
      have hpos_m : MeasurableSet[ℱ n] {ω | 0 < X t ω} :=
        measurableSet_lt measurable_const ht_m
      have heq0_m : MeasurableSet[ℱ n] {ω | X t ω = 0} := ht_m (measurableSet_singleton 0)
      exact Measurable.ite hpos_m measurable_const
        (Measurable.ite heq0_m measurable_const measurable_const)
    exact hmeas_top.sup (Measurable.iSup fun q ↦ hmeas_real q.1)
  · rcases eq_or_ne m 1 with rfl | hm1
    · have heq : (fun ω ↦ ProbabilityTheory.coinOptimalWealth 1 (1 - 1) (fun t ↦ X t ω - 1) n) =
          fun ω ↦ ProbabilityTheory.coinWealth (fun _ ↦ (⊥ : EReal)) (fun t ↦ X t ω - 1) n ⊔
            ⨆ q : {q : ℚ // (q : ℝ) ≤ 1},
              ProbabilityTheory.coinWealth
                (fun _ ↦ ((q.1 : ℝ) : EReal)) (fun t ↦ X t ω - 1) n := by
        ext ω
        rw [ProbabilityTheory.coinOptimalWealth_def]
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun α hα ↦ ?_
          rw [ProbabilityTheory.coinBetDomain_def] at hα
          simp only [sub_self, one_ne_zero, ↓reduceIte, div_one, Set.mem_Icc] at hα
          cases α with
          | top =>
            exfalso
            have htop : (⊤ : EReal) ≤ ((1 : ℝ) : EReal) := hα.2
            exact not_le_of_gt (EReal.coe_lt_top 1) htop
          | bot => exact le_sup_left
          | coe r =>
            have hr : r ≤ 1 := by exact_mod_cast hα.2
            exact le_trans (continuous_le_iSup_rat_Iic (hcont _) hr) le_sup_right
        · refine sup_le ?_ (iSup_le fun q ↦ ?_)
          · refine ProbabilityTheory.coinWealth_le_coinOptimalWealth ?_ _ _
            rw [ProbabilityTheory.coinBetDomain_def]
            simp
          · refine ProbabilityTheory.coinWealth_le_coinOptimalWealth ?_ _ _
            rw [ProbabilityTheory.coinBetDomain_def]
            simp only [sub_self, one_ne_zero, ↓reduceIte, div_one, Set.mem_Icc, bot_le, true_and]
            exact_mod_cast q.2
      rw [heq]
      have hmeas_bot : Measurable[ℱ n]
          (fun ω ↦ ProbabilityTheory.coinWealth (fun _ ↦ (⊥ : EReal)) (fun t ↦ X t ω - 1) n) := by
        have heq_bot : (fun ω ↦ ProbabilityTheory.coinWealth (fun _ ↦ (⊥ : EReal))
            (fun t ↦ X t ω - 1) n) = fun ω ↦ ∏ t ∈ Finset.range n,
              if X t ω - 1 < 0 then (⊤ : ℝ≥0∞) else if X t ω - 1 = 0 then 1 else 0 := by
          ext ω
          rw [ProbabilityTheory.coinWealth_def]
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          rw [ProbabilityTheory.coinFactor_bot]
        rw [heq_bot]
        refine Finset.measurable_prod _ fun t ht ↦ ?_
        have ht_m := (hX_lt t (Finset.mem_range.mp ht)).sub_const 1
        have hlt0_m : MeasurableSet[ℱ n] {ω | X t ω - 1 < 0} :=
          measurableSet_lt ht_m measurable_const
        have heq0_m : MeasurableSet[ℱ n] {ω | X t ω - 1 = 0} := ht_m (measurableSet_singleton 0)
        exact Measurable.ite hlt0_m measurable_const
          (Measurable.ite heq0_m measurable_const measurable_const)
      exact hmeas_bot.sup (Measurable.iSup fun q ↦ hmeas_real q.1)
    · have hm0_pos : 0 < m := lt_of_le_of_ne hm.1 hm0.symm
      have hm1_pos : 0 < 1 - m := sub_pos.mpr (lt_of_le_of_ne hm.2 hm1)
      have hlo_lt_hi : -(1 / (1 - m)) < 1 / m := by
        linarith [one_div_pos.mpr hm0_pos, one_div_pos.mpr hm1_pos]
      have heq : (fun ω ↦ ProbabilityTheory.coinOptimalWealth m (1 - m) (fun t ↦ X t ω - m) n) =
          fun ω ↦ ⨆ q : {q : ℚ // -(1 / (1 - m)) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 / m},
            ProbabilityTheory.coinWealth (fun _ ↦ ((q.1 : ℝ) : EReal)) (fun t ↦ X t ω - m) n := by
        ext ω
        rw [ProbabilityTheory.coinOptimalWealth_def]
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun α hα ↦ ?_
          obtain ⟨r, rfl, hr⟩ :=
            (ProbabilityTheory.mem_coinBetDomain_iff_of_pos hm0_pos hm1_pos).mp hα
          exact continuous_le_iSup_rat_Icc (hcont _) hlo_lt_hi hr
        · refine iSup_le fun q ↦ ?_
          refine ProbabilityTheory.coinWealth_le_coinOptimalWealth ?_ _ _
          exact
            (ProbabilityTheory.mem_coinBetDomain_iff_of_pos hm0_pos hm1_pos).mpr ⟨q.1, rfl, q.2⟩
      rw [heq]
      exact Measurable.iSup fun q ↦ hmeas_real q.1

/-- Orabona–Jun (2021) regret-based confidence sequence `orabonaJunCS` is a valid time-uniform
`(1 - α)` confidence sequence whenever `exp (r n) ≥ n + 1` (eq. (19)). -/
theorem orabonaJunCS_cs_valid {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hcond : ∀ k, P[X k | ProbabilityTheory.prefixFiltration X hX k] =ᵐ[P] fun _ ↦ ∫ ω, X 0 ω ∂P)
    {r : ℕ → ℝ} (hr : ∀ n : ℕ, ((n : ℝ) + 1) ≤ Real.exp (r n)) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    let μ := ∫ x, X 0 x ∂P
    let C := ProbabilityTheory.runningIntersection (orabonaJunCS X r α)
    (∀ m n, MeasurableSet[ProbabilityTheory.prefixFiltration X hX n] {ω | m ∈ C n ω}) ∧
      P.real {ω | ∃ n : ℕ, μ ∉ C n ω} ≤ α := by
  intro μ C
  set ℱ := ProbabilityTheory.prefixFiltration X hX
  have hmeas_base : ∀ m n, MeasurableSet[ℱ n] {ω | m ∈ orabonaJunCS X r α n ω} := by
    intro m n
    by_cases hm : m ∈ Set.Icc (0 : ℝ) 1
    · have heq : {ω | m ∈ orabonaJunCS X r α n ω} =
          {ω | ProbabilityTheory.coinOptimalWealth m (1 - m) (fun t ↦ X t ω - m) n <
            ENNReal.ofReal (Real.exp (Real.log (1 / α) + r n))} := by
        ext ω
        simp only [orabonaJunCS_def, Set.mem_ofPred_eq]
        exact and_iff_right hm
      rw [heq]
      exact measurableSet_lt (measurable_coinOptimalWealth_sub hX hm n) measurable_const
    · have heq : {ω | m ∈ orabonaJunCS X r α n ω} = ∅ := by
        ext ω
        simp only [orabonaJunCS_def, Set.mem_ofPred_eq]
        exact iff_of_false (fun h ↦ hm h.1) id
      rw [heq]
      exact @MeasurableSet.empty Ω (ℱ n)
  refine ⟨fun m n ↦ ?_, ?_⟩
  · have heq : {ω | m ∈ C n ω} = ⋂ k ≤ n, {ω | m ∈ orabonaJunCS X r α k ω} := by
      ext ω; simp [C, ProbabilityTheory.mem_runningIntersection_iff]
    rw [heq]
    exact MeasurableSet.biInter (Set.to_countable _) fun k hk ↦ ℱ.mono hk _ (hmeas_base m k)
  · have hmix := mixtureWealthExt_cs_valid hX hX01 hcond hα0 hα1
    have hsub_base : ∀ n ω, (∀ i < n, X i ω ∈ Set.Icc (0 : ℝ) 1) →
        bettingCIExt (mixtureWealthExt X) α n ω ⊆ orabonaJunCS X r α n ω := by
      intro n ω hX_ω m hm_mix
      rw [mem_bettingCIExt_iff] at hm_mix
      rcases hm_mix with ⟨hm_Icc, hwealth_lt⟩
      rw [orabonaJunCS_def]
      refine ⟨hm_Icc, ?_⟩
      have hexp_ge_one : (1 : ℝ) ≤ Real.exp (r n) :=
        le_trans (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) (hr n)
      have h1α_gt_one : 1 < 1 / α := one_lt_one_div hα0 hα1
      have hthr_gt_one : 1 < ENNReal.ofReal (Real.exp (Real.log (1 / α) + r n)) := by
        rw [ENNReal.one_lt_ofReal, Real.exp_add, Real.exp_log (one_div_pos.mpr hα0)]
        nlinarith [Real.exp_pos (r n)]
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [mixtureWealthExt_def] at hwealth_lt
        simp only [↓reduceIte] at hwealth_lt
        split_ifs at hwealth_lt with hall
        · have hzero : ∀ t < n, X t ω - 0 = 0 := fun t ht ↦ by simp [hall t ht]
          have h01 : (1 : ℝ) - 0 = 1 := sub_zero 1
          rw [h01, ProbabilityTheory.coinOptimalWealth_eq_one_of_zero le_rfl zero_le_one hzero]
          exact hthr_gt_one
        · exact False.elim (not_top_lt hwealth_lt)
      · rcases eq_or_ne m 1 with rfl | hm1
        · rw [mixtureWealthExt_def] at hwealth_lt
          simp only [one_ne_zero, ↓reduceIte] at hwealth_lt
          split_ifs at hwealth_lt with hall
          · have hzero : ∀ t < n, X t ω - 1 = 0 := fun t ht ↦ by simp [hall t ht]
            have h11 : (1 : ℝ) - 1 = 0 := sub_self 1
            rw [h11, ProbabilityTheory.coinOptimalWealth_eq_one_of_zero zero_le_one le_rfl hzero]
            exact hthr_gt_one
          · exact False.elim (not_top_lt hwealth_lt)
        · have hmIoo : m ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hm_Icc.1 hm0.symm, lt_of_le_of_ne hm_Icc.2 hm1⟩
          rw [mixtureWealthExt_of_mem_Ioo X hmIoo n ω] at hwealth_lt
          have hmix_lt : mixtureWealth X m n ω < 1 / α :=
            (ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hα0)).mp hwealth_lt
          have hc : ∀ t < n, X t ω - m ∈ Set.Icc (-m) (1 - m) := fun t ht ↦
            ⟨by linarith [(hX_ω t ht).1], by linarith [(hX_ω t ht).2]⟩
          rw [ProbabilityTheory.coinOptimalWealth_eq_iSup_ktIntegrand
            hmIoo.1 (sub_pos.mpr hmIoo.2) hc]
          have hle : (⨆ p ∈ Set.Icc (0 : ℝ) 1,
              ENNReal.ofReal (ProbabilityTheory.ktIntegrand m (1 - m) (fun t ↦ X t ω - m) n p)) ≤
              ENNReal.ofReal (((n : ℝ) + 1) * mixtureWealth X m n ω) := by
            refine iSup₂_le fun p hp ↦ ENNReal.ofReal_le_ofReal ?_
            exact ktIntegrand_le_succ_mul_mixtureWealth X hmIoo n hX_ω hp
          refine lt_of_le_of_lt hle ?_
          rw [ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_add,
            Real.exp_log (one_div_pos.mpr hα0)]
          have hmix_pos := mixtureWealth_pos X hmIoo hX_ω
          calc ((n : ℝ) + 1) * mixtureWealth X m n ω
              ≤ Real.exp (r n) * mixtureWealth X m n ω :=
                mul_le_mul_of_nonneg_right (hr n) hmix_pos.le
            _ < Real.exp (r n) * (1 / α) :=
                mul_lt_mul_of_pos_left hmix_lt (Real.exp_pos _)
            _ = (1 / α) * Real.exp (r n) := mul_comm _ _
    set C_mix := ProbabilityTheory.runningIntersection (bettingCIExt (mixtureWealthExt X) α)
    have hae_all : ∀ᵐ ω ∂P, ∀ k : ℕ, X k ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hX01
    have hsub : {ω | ∃ n : ℕ, μ ∉ C n ω} ⊆
        {ω | ∃ n : ℕ, μ ∉ C_mix n ω} ∪ {ω | ¬ ∀ k : ℕ, X k ω ∈ Set.Icc (0 : ℝ) 1} := by
      rintro ω ⟨n, hn⟩
      by_cases hall : ∀ k : ℕ, X k ω ∈ Set.Icc (0 : ℝ) 1
      · refine Or.inl ⟨n, fun hmem ↦ hn ?_⟩
        dsimp only [C]
        rw [ProbabilityTheory.mem_runningIntersection_iff]
        dsimp only [C_mix] at hmem
        rw [ProbabilityTheory.mem_runningIntersection_iff] at hmem
        intro k hk
        exact hsub_base k ω (fun i _ ↦ hall i) (hmem k hk)
      · exact Or.inr hall
    have hnull : P {ω | ¬ ∀ k : ℕ, X k ω ∈ Set.Icc (0 : ℝ) 1} = 0 := ae_iff.mp hae_all
    calc P.real {ω | ∃ n : ℕ, μ ∉ C n ω}
        ≤ P.real ({ω | ∃ n : ℕ, μ ∉ C_mix n ω} ∪ {ω | ¬ ∀ k : ℕ, X k ω ∈ Set.Icc (0 : ℝ) 1}) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ P.real {ω | ∃ n : ℕ, μ ∉ C_mix n ω} +
            P.real {ω | ¬ ∀ k : ℕ, X k ω ∈ Set.Icc (0 : ℝ) 1} := measureReal_union_le _ _
      _ = P.real {ω | ∃ n : ℕ, μ ∉ C_mix n ω} := by
          simp only [measureReal_def, hnull, ENNReal.toReal_zero, add_zero]
      _ ≤ α := hmix.2

private lemma mixtureWealth_const_one {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (t : ℕ) :
    mixtureWealth (fun (_ : ℕ) (_ : Unit) ↦ (1 : ℝ)) m t () = (m ^ t * ((t : ℝ) + 1))⁻¹ := by
  have hm0 : 0 < m := hm.1
  have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
  rw [mixtureWealth_eq_integral_ktIntegrand (fun _ _ ↦ 1) hm t ()]
  have hfn : (fun p : ℝ ↦
      ProbabilityTheory.ktIntegrand m (1 - m) (fun _ ↦ 1 - m) t p) =
      fun p ↦ m⁻¹ ^ t * p ^ t := by
    ext p
    rw [ProbabilityTheory.ktIntegrand_def, Finset.prod_const, Finset.card_range, ← mul_pow]
    congr 1
    field_simp [hm0.ne', hm1.ne']
    ring
  rw [hfn, intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero, inv_pow, mul_inv]
  ring

/-- Erratum counterexample for `def:mixture-method` (`newMain.tex:227-232`): with literal
`λ_1(m) = 0` (`mixtureBetZeroInit`), deterministic observations `X_t ≡ 1` at `n = 13`, `m = 1/20`
violate both `R_n(m) ≤ 1.8 log n` and `R_n(m) ≤ log n + 2`. -/
theorem not_uniform_regret_mixtureBetZeroInit :
    ¬ (∀ (X : ℕ → Unit → ℝ), ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ n ≥ 13, ∀ ω,
        (∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) →
          bettingRegret X (mixtureBetZeroInit X) m n ω ≤ (9 / 5 : ℝ) * Real.log n) ∧
    ¬ (∀ (X : ℕ → Unit → ℝ), ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ n ≥ 1, ∀ ω,
        (∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) →
          bettingRegret X (mixtureBetZeroInit X) m n ω ≤ Real.log n + 2) := by
  let X : ℕ → Unit → ℝ := fun _ _ ↦ 1
  let m : ℝ := 1 / 20
  have hm : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [m], by norm_num [m]⟩
  have hX_mem : ∀ t < 13, X t () ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ ⟨by norm_num [X], le_rfl⟩
  have hw_eq : bettingWealth X (mixtureBetZeroInit X) m 13 () * mixtureWealth X m 1 () =
      mixtureWealth X m 13 () := by
    have hsplit : bettingWealth X (mixtureBetZeroInit X) m 13 () =
        ∏ t ∈ Finset.range 12, (1 + mixtureBet X m (t + 1) () * (X (t + 1) () - m)) := by
      rw [bettingWealth_eq_prod, Finset.prod_range_succ', mixtureBetZeroInit_zero]
      simp only [zero_mul, add_zero, mul_one]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [mixtureBetZeroInit_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero t)]
    have hfull : bettingWealth X (mixtureBet X) m 13 () =
        (∏ t ∈ Finset.range 12, (1 + mixtureBet X m (t + 1) () * (X (t + 1) () - m))) *
          (1 + mixtureBet X m 0 () * (X 0 () - m)) := by
      rw [bettingWealth_eq_prod, Finset.prod_range_succ', mul_comm]
    have h1 : 1 + mixtureBet X m 0 () * (X 0 () - m) = mixtureWealth X m 1 () := by
      have hb := bettingWealth_mixtureBet_eq X hm (n := 1) (ω := ())
        (fun t ht ↦ hX_mem t (by omega))
      rw [bettingWealth_eq_prod, Finset.prod_range_one] at hb
      exact hb
    have h13 : bettingWealth X (mixtureBet X) m 13 () = mixtureWealth X m 13 () :=
      bettingWealth_mixtureBet_eq X hm (n := 13) (ω := ()) hX_mem
    rw [hsplit, ← h1, ← hfull, h13]
  have hm1_val : mixtureWealth X m 1 () = 10 := by
    rw [mixtureWealth_const_one hm 1]
    norm_num [m]
  have hm13_val : mixtureWealth X m 13 () = (20 : ℝ) ^ 13 / 14 := by
    rw [mixtureWealth_const_one hm 13]
    norm_num [m]
  have hbw_val : bettingWealth X (mixtureBetZeroInit X) m 13 () = (20 : ℝ) ^ 13 / 140 := by
    rw [hm1_val, hm13_val] at hw_eq
    linarith
  have hsup_ge : Real.log ((20 : ℝ) ^ 13) ≤
      sSup ((fun l : ℝ ↦ Real.log (∏ t ∈ Finset.range 13, (1 + l * (X t () - m)))) ''
        Set.Icc (-(1 - m)⁻¹) m⁻¹) := by
    have hmem : m⁻¹ ∈ Set.Icc (-(1 - m)⁻¹) m⁻¹ := ⟨by norm_num [m], le_rfl⟩
    have hval : Real.log (∏ t ∈ Finset.range 13, (1 + m⁻¹ * (X t () - m))) =
        Real.log ((20 : ℝ) ^ 13) := by
      have hfac : ∀ t ∈ Finset.range 13, 1 + m⁻¹ * (X t () - m) = (20 : ℝ) := fun t _ ↦ by
        norm_num [X, m]
      rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]
    rw [← hval]
    refine le_csSup ⟨Real.log ((20 : ℝ) ^ 13), ?_⟩ ⟨m⁻¹, hmem, rfl⟩
    rintro _ ⟨l, hl, rfl⟩
    dsimp only
    have hm_inv : m⁻¹ = (20 : ℝ) := by norm_num [m]
    have h1m_inv : (1 - m)⁻¹ = (20 : ℝ) / 19 := by norm_num [m]
    have hfac_nn : ∀ t ∈ Finset.range 13, 0 ≤ 1 + l * (X t () - m) := fun t _ ↦ by
      have : (0 : ℝ) ≤ 1 + l * (1 - 1 / 20) := by nlinarith [hl.1, h1m_inv]
      simpa [X, m] using this
    have hfac_le : ∀ t ∈ Finset.range 13, 1 + l * (X t () - m) ≤ 20 := fun t _ ↦ by
      have : 1 + l * (1 - 1 / 20) ≤ 20 := by nlinarith [hl.2, hm_inv]
      simpa [X, m] using this
    have hprod_nn : 0 ≤ ∏ t ∈ Finset.range 13, (1 + l * (X t () - m)) :=
      Finset.prod_nonneg hfac_nn
    rcases hprod_nn.eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg (by norm_num)
    · refine Real.log_le_log hpos ?_
      calc ∏ t ∈ Finset.range 13, (1 + l * (X t () - m))
          ≤ ∏ _t ∈ Finset.range 13, (20 : ℝ) :=
            Finset.prod_le_prod₀ hfac_nn hfac_le
        _ = (20 : ℝ) ^ 13 := by simp
  have hreg_ge : Real.log 140 ≤ bettingRegret X (mixtureBetZeroInit X) m 13 () := by
    rw [bettingRegret_def, hbw_val]
    have hdiff : Real.log ((20 : ℝ) ^ 13) - Real.log ((20 : ℝ) ^ 13 / 140) = Real.log 140 := by
      rw [Real.log_div (by positivity) (by positivity)]
      ring
    linarith
  have hexp_140 : (13 : ℝ) ^ 9 < (140 : ℝ) ^ 5 := by norm_num
  have hgt_18 : (9 / 5 : ℝ) * Real.log 13 < Real.log 140 := by
    have hlog_lt : ((9 : ℕ) : ℝ) * Real.log 13 < ((5 : ℕ) : ℝ) * Real.log 140 := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_lt_log (by positivity) (by exact_mod_cast hexp_140)
    norm_num at hlog_lt
    linarith
  have hgt_plus2 : Real.log 13 + 2 < Real.log 140 := by
    have he := Real.exp_one_lt_d9
    have he2 : Real.exp 2 < (740 : ℝ) / 100 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_pos 1]
    have h13e2 : 13 * Real.exp 2 < 140 := by nlinarith
    have hlt : Real.log (13 * Real.exp 2) < Real.log 140 :=
      Real.log_lt_log (by positivity) h13e2
    rw [Real.log_mul (by norm_num) (Real.exp_pos 2).ne', Real.log_exp] at hlt
    exact hlt
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h X m hm 13 (le_refl 13) () hX_mem
    push_cast at h1
    linarith
  · have h2 := h X m hm 13 (by omega) () hX_mem
    push_cast at h2
    linarith

end Papers.arxiv_2310_01547
