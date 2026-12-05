module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Yannick
   Sire, "Nonlocal degenerate Isaacs operators: H&ouml;lder regularity", arXiv:2310.11111,
   https://arxiv.org/abs/2310.11111, DOI: https://doi.org/10.4310/mrl.260112002107. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2310_11111.InteriorSignIntegral

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Derivatives, Strict Convexity, and Unique Zero of the Interior Sign Function

Differentiates the interior regularity sign function `interiorSignFunc s c` twice under the
integral sign on `(0, 2s)`, computes its right-hand derivative limit as `α → 0⁺` in both integral
form and in terms of `hFunc (c^2) s`, proves strict positivity of its second derivative and strict
convexity of `interiorSignFunc s c` on `(0, 2s)`, and establishes the unique zero `α*(c, s)` and
sign characterization on `(0, 2s)` for `c ∈ (1, √2]`.

## Main declarations

* `interiorSignFuncDeriv`, `interiorSignFuncDeriv_def`, `interiorSignFuncDeriv_apply`,
  `integrableOn_interiorSignFuncDeriv_first`, `integrableOn_interiorSignFuncDeriv_second`,
  `hasDerivAt_interiorSignFunc`: first derivative formula on `(0, 2s)` under standard Lean axioms.
* `tendsto_interiorSignFuncDeriv_zero_integral`, `interiorSignFuncDeriv_zero_eq_half_hFunc`,
  `tendsto_interiorSignFuncDeriv_zero`: right-hand derivative limit as `α → 0⁺`.
* `interiorSignFuncDeriv2`, `interiorSignFuncDeriv2_def`, `interiorSignFuncDeriv2_apply`,
  `integrableOn_interiorSignFuncDeriv2_first`, `integrableOn_interiorSignFuncDeriv2_second`,
  `hasDerivAt_interiorSignFuncDeriv`, `interiorSignFuncDeriv2_pos`,
  `strictMonoOn_interiorSignFuncDeriv`, `strictConvexOn_interiorSignFunc`: second derivative
  formula, positivity, strict monotonicity of the first derivative, and strict convexity on
  `(0, 2s)`.
* `existsUnique_zero_interiorSignFunc`, `existsUnique_root_interiorSignFunc`,
  `exists_threshold_root_interiorSignFunc`, `existsUnique_root_interiorSignFunc_sqrt_two`:
  unique root `α*(c, s)` and sign characterization of `interiorSignFunc s c` on `(0, 2s)`.

## Source correspondence

* `main.tex`: Section 3, lines 601–639.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2310_11111

/-! ### Elementary Bounds and Parametric Integrability Helpers -/

private lemma exp_sub_one_le_mul_exp {y : ℝ} : Real.exp y - 1 ≤ y * Real.exp y := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith

private lemma one_sub_exp_neg_le {y : ℝ} : 1 - Real.exp (-y) ≤ y := by
  linarith [Real.add_one_le_exp (-y)]

private lemma log_le_rpow_div {x p : ℝ} (hx : 0 < x) (hp : 0 < p) : Real.log x ≤ x ^ p / p := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx p)
  rw [Real.log_rpow hx] at h; rw [le_div_iff₀ hp]; linarith

private lemma abs_log_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |Real.log (1 - t)| ≤ 2 * t := by
  have hpos : 0 < 1 - t := by linarith
  rw [abs_of_nonpos (Real.log_nonpos hpos.le (by linarith)), neg_le]
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have h2 : (1 - t)⁻¹ - 1 ≤ 2 * t := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]; nlinarith
  linarith

private lemma abs_symm_rpow_log_le {u b t : ℝ} (hu0 : 0 ≤ u) (hub : u ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |(1 + t) ^ u * Real.log (1 + t) + (1 - t) ^ u * Real.log (1 - t)| ≤
      (b * (3 / 2 : ℝ) ^ b + 4 * b + 2) * t ^ 2 := by
  have hb0 : 0 ≤ b := hu0.trans hub
  have hp : 0 < 1 + t := by linarith
  have hm : 0 < 1 - t := by linarith
  have hlogp_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  have hlogp_le : Real.log (1 + t) ≤ t := by linarith [Real.log_le_sub_one_of_pos hp]
  have hlogm_np : Real.log (1 - t) ≤ 0 := Real.log_nonpos hm.le (by linarith)
  have hlogm_le : -Real.log (1 - t) ≤ 2 * t := by
    have h := abs_log_one_sub_le ht0 ht1; rwa [abs_of_nonpos hlogm_np] at h
  have h1 : |((1 + t) ^ u - 1) * Real.log (1 + t)| ≤ b * (3 / 2 : ℝ) ^ b * t ^ 2 := by
    have hexp : (1 + t) ^ u = Real.exp (u * Real.log (1 + t)) := by
      rw [Real.rpow_def_of_pos hp, mul_comm]
    have hsub_nn : 0 ≤ (1 + t) ^ u - 1 := sub_nonneg.mpr (Real.one_le_rpow (by linarith) hu0)
    have hpow_le : (1 + t) ^ u ≤ (3 / 2 : ℝ) ^ b :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hub).trans
        (Real.rpow_le_rpow (by linarith) (by linarith) hb0)
    have hsub_le : (1 + t) ^ u - 1 ≤ b * t * (3 / 2 : ℝ) ^ b := by
      have he := exp_sub_one_le_mul_exp (y := u * Real.log (1 + t))
      rw [← hexp] at he
      calc (1 + t) ^ u - 1 ≤ u * Real.log (1 + t) * (1 + t) ^ u := he
        _ ≤ b * t * (3 / 2 : ℝ) ^ b :=
            mul_le_mul (mul_le_mul hub hlogp_le hlogp_nn hb0) hpow_le
              (Real.rpow_nonneg hp.le _) (mul_nonneg hb0 ht0)
    rw [abs_of_nonneg (mul_nonneg hsub_nn hlogp_nn)]
    calc ((1 + t) ^ u - 1) * Real.log (1 + t) ≤ (b * t * (3 / 2 : ℝ) ^ b) * t :=
          mul_le_mul hsub_le hlogp_le hlogp_nn (by positivity)
      _ = b * (3 / 2 : ℝ) ^ b * t ^ 2 := by ring
  have h2 : |((1 - t) ^ u - 1) * Real.log (1 - t)| ≤ 4 * b * t ^ 2 := by
    have hexp : (1 - t) ^ u = Real.exp (-(u * (-Real.log (1 - t)))) := by
      rw [Real.rpow_def_of_pos hm]; ring_nf
    have hsub_nn : 0 ≤ 1 - (1 - t) ^ u :=
      sub_nonneg.mpr (Real.rpow_le_one hm.le (by linarith) hu0)
    have hsub_le : 1 - (1 - t) ^ u ≤ 2 * b * t := by
      have he := one_sub_exp_neg_le (y := u * (-Real.log (1 - t)))
      rw [← hexp] at he
      calc 1 - (1 - t) ^ u ≤ u * (-Real.log (1 - t)) := he
        _ ≤ b * (2 * t) := mul_le_mul hub hlogm_le (neg_nonneg.mpr hlogm_np) hb0
        _ = 2 * b * t := by ring
    rw [show ((1 - t) ^ u - 1) * Real.log (1 - t) = (1 - (1 - t) ^ u) * (-Real.log (1 - t)) by ring,
      abs_of_nonneg (mul_nonneg hsub_nn (neg_nonneg.mpr hlogm_np))]
    calc (1 - (1 - t) ^ u) * (-Real.log (1 - t)) ≤ (2 * b * t) * (2 * t) :=
          mul_le_mul hsub_le hlogm_le (neg_nonneg.mpr hlogm_np) (by positivity)
      _ = 4 * b * t ^ 2 := by ring
  have h3 : |Real.log (1 + t) + Real.log (1 - t)| ≤ 2 * t ^ 2 := by
    rw [← Real.log_mul hp.ne' hm.ne', show (1 + t) * (1 - t) = 1 - t ^ 2 by ring]
    exact abs_log_one_sub_le (sq_nonneg t) (by nlinarith)
  have hid : (1 + t) ^ u * Real.log (1 + t) + (1 - t) ^ u * Real.log (1 - t) =
      ((1 + t) ^ u - 1) * Real.log (1 + t) + ((1 - t) ^ u - 1) * Real.log (1 - t) +
        (Real.log (1 + t) + Real.log (1 - t)) := by ring
  rw [hid]
  linarith [abs_add_three (((1 + t) ^ u - 1) * Real.log (1 + t))
    (((1 - t) ^ u - 1) * Real.log (1 - t)) (Real.log (1 + t) + Real.log (1 - t))]

private lemma abs_one_sub_rpow_le {u b τ c : ℝ} (hu0 : 0 ≤ u) (hub : u ≤ b)
    (hτ0 : 0 < τ) (hτc : τ < c) :
    |1 - τ| ^ u ≤ max 1 (c ^ b) := by
  rcases eq_or_ne τ 1 with rfl | hne
  · rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · simp
    · simp [Real.zero_rpow hu_pos.ne', le_max_of_le_left zero_le_one]
  · rcases le_or_gt |1 - τ| 1 with hle | hgt
    · exact (Real.rpow_le_one (abs_nonneg _) hle hu0).trans (le_max_left _ _)
    · have hτ1 : 1 < τ := by
        rw [lt_abs] at hgt
        rcases hgt with h | h <;> linarith
      have hle_c : |1 - τ| ≤ c := by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      exact ((Real.rpow_le_rpow_of_exponent_le hgt.le hub).trans
        (Real.rpow_le_rpow (abs_nonneg _) hle_c (hu0.trans hub))).trans (le_max_right _ _)

private lemma integrableOn_Ioo_rpow {a p : ℝ} (ha : 0 < a) (hp : -1 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioo 0 a) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mp
    (intervalIntegral.intervalIntegrable_rpow' hp)

private lemma integrableOn_Ioo_split {a b c : ℝ} {f : ℝ → ℝ} (hab : a < b) (hbc : b < c)
    (h1 : IntegrableOn f (Ioo a b)) (h2 : IntegrableOn f (Ioo b c)) : IntegrableOn f (Ioo a c) := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo] at h1 h2 ⊢
  exact (Ioc_union_Ioc_eq_Ioc hab.le hbc.le) ▸ h1.union h2

private lemma integrableOn_Ioi_split {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (h1 : IntegrableOn f (Ioo a b)) (h2 : IntegrableOn f (Ioi b)) : IntegrableOn f (Ioi a) := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo] at h1
  exact (Ioc_union_Ioi_eq_Ioi hab.le) ▸ h1.union h2

private lemma integrableOn_Ioo_abs_log_one_sub {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ ↦ |Real.log (|1 - t|)|) (Ioo a b) := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ Real.log (1 - t)) volume a b := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := 1 - a) (b := 1 - b)).comp_sub_left 1
  have h2 : IntegrableOn (fun t : ℝ ↦ ‖Real.log (1 - t)‖) (Ioo a b) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp h1).norm
  exact h2.congr_fun (fun t _ ↦ by dsimp only; rw [Real.norm_eq_abs, Real.log_abs])
    measurableSet_Ioo

private lemma integrableOn_Ioo_log_one_sub_sq {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ ↦ Real.log |1 - t| ^ 2) (Ioo a b) := by
  have hpos_int : ∀ R : ℝ, 0 ≤ R →
      IntervalIntegrable (fun u : ℝ ↦ Real.log |u| ^ 2) volume 0 R := fun R hR ↦ by
    rcases eq_or_lt_of_le hR with rfl | hR_pos
    · exact IntervalIntegrable.refl
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR]
      have hdom : IntegrableOn (fun u : ℝ ↦ 16 * (u ^ (-(1 / 2 : ℝ)) + u ^ (1 / 2 : ℝ)))
          (Ioo 0 R) :=
        ((integrableOn_Ioo_rpow hR_pos (p := -(1 / 2 : ℝ)) (by norm_num)).fun_add
          (integrableOn_Ioo_rpow hR_pos (p := (1 / 2 : ℝ)) (by norm_num))).const_mul 16
      refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_pos hu.1]
      rcases le_or_gt u 1 with hu1 | hu1
      · have hl : -Real.log u ≤ 4 * u ^ (-(1 / 4 : ℝ)) := by
          have h := log_le_rpow_div (inv_pos.mpr hu.1) (by norm_num : (0 : ℝ) < 1 / 4)
          rw [Real.log_inv, Real.inv_rpow hu.1.le, ← Real.rpow_neg hu.1.le] at h; linarith
        have hsq : Real.log u ^ 2 ≤ 16 * u ^ (-(1 / 2 : ℝ)) := by
          have h0 : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.1.le hu1)
          calc Real.log u ^ 2 = (-Real.log u) ^ 2 := by ring
            _ ≤ (4 * u ^ (-(1 / 4 : ℝ))) ^ 2 := pow_le_pow_left₀ h0 hl 2
            _ = 16 * u ^ (-(1 / 2 : ℝ)) := by
                rw [mul_pow, ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu.1.le]; norm_num
        linarith [Real.rpow_pos_of_pos hu.1 (1 / 2 : ℝ)]
      · have hl : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
          have h := log_le_rpow_div hu.1 (by norm_num : (0 : ℝ) < 1 / 4); linarith
        have hsq : Real.log u ^ 2 ≤ 16 * u ^ (1 / 2 : ℝ) := by
          calc Real.log u ^ 2 ≤ (4 * u ^ (1 / 4 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Real.log_nonneg hu1.le) hl 2
            _ = 16 * u ^ (1 / 2 : ℝ) := by
                rw [mul_pow, ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu.1.le]; norm_num
        linarith [Real.rpow_pos_of_pos hu.1 (-(1 / 2 : ℝ))]
  let R : ℝ := max |1 - a| |1 - b|
  have hR0 : 0 ≤ R := le_max_of_le_left (abs_nonneg _)
  have hneg : IntervalIntegrable (fun u : ℝ ↦ Real.log |u| ^ 2) volume (-R) 0 := by
    have hc := (hpos_int R hR0).symm.comp_sub_left 0
    simpa [zero_sub, abs_neg] using hc
  have hsymm : IntervalIntegrable (fun u : ℝ ↦ Real.log |u| ^ 2) volume (-R) R :=
    hneg.trans (hpos_int R hR0)
  have hsub : uIcc (1 - a) (1 - b) ⊆ uIcc (-R) R := by
    rw [uIcc_of_le (by linarith : -R ≤ R)]
    refine uIcc_subset_Icc ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · linarith [neg_abs_le (1 - a), le_max_left |1 - a| |1 - b|]
    · exact (le_abs_self (1 - a)).trans (le_max_left _ _)
    · linarith [neg_abs_le (1 - b), le_max_right |1 - a| |1 - b|]
    · exact (le_abs_self (1 - b)).trans (le_max_right _ _)
  have hcomp : IntervalIntegrable (fun t : ℝ ↦ Real.log |1 - t| ^ 2) volume a b := by
    simpa using (hsymm.mono_set hsub).comp_sub_left 1
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hcomp

private lemma integrableOn_Ioi_one_add_sq_rpow_mul_log_pow_div {r p : ℝ} (k : ℕ) (hk : 1 ≤ k)
    (hr : 0 ≤ r) (h2r : 2 * r + 1 < p) (hp3 : p < 3) :
    IntegrableOn (fun u : ℝ ↦ (1 + u ^ 2) ^ r * Real.log (1 + u ^ 2) ^ k / u ^ p) (Ioi 0) := by
  refine integrableOn_Ioi_split zero_lt_one ?_ ?_
  · refine ((integrableOn_Ioo_rpow zero_lt_one (p := 2 - p) (by linarith)).const_mul
      ((2 : ℝ) ^ r)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hlog_nn : 0 ≤ Real.log (1 + u ^ 2) := Real.log_nonneg (by nlinarith)
    have hlog_le : Real.log (1 + u ^ 2) ≤ u ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u ^ 2)]
    have hpow_le : Real.log (1 + u ^ 2) ^ k ≤ u ^ 2 :=
      (pow_le_pow_left₀ hlog_nn hlog_le k).trans
        (by simpa using pow_le_of_le_one (sq_nonneg u) (by nlinarith [hu.1, hu.2]) (by omega))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (pow_nonneg hlog_nn k)) (Real.rpow_nonneg hu.1.le _))]
    have h1 := Real.rpow_le_rpow (by positivity) (by nlinarith [hu.1, hu.2] : 1 + u ^ 2 ≤ 2) hr
    calc (1 + u ^ 2) ^ r * Real.log (1 + u ^ 2) ^ k / u ^ p ≤ 2 ^ r * u ^ 2 / u ^ p :=
          div_le_div_of_nonneg_right (mul_le_mul h1 hpow_le (pow_nonneg hlog_nn k) (by positivity))
            (Real.rpow_nonneg hu.1.le _)
      _ = 2 ^ r * u ^ (2 - p) := by rw [Real.rpow_sub hu.1, Real.rpow_two]; ring
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    set q : ℝ := (p - 2 * r - 1) / (4 * k) with hq_def
    have hq : 0 < q := div_pos (by linarith) (by positivity)
    have hexp : 2 * r + 2 * (k : ℝ) * q - p < -1 := by
      have hkq : 2 * (k : ℝ) * q = (p - 2 * r - 1) / 2 := by
        rw [hq_def]; field_simp [hk_pos.ne']; ring
      linarith
    refine ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul
      (2 ^ r * (2 ^ q / q) ^ k)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hlog_nn : 0 ≤ Real.log (1 + u ^ 2) := Real.log_nonneg (by nlinarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (pow_nonneg hlog_nn k)) (Real.rpow_nonneg hu0.le _))]
    have hpow : ∀ t : ℝ, 0 ≤ t → (1 + u ^ 2) ^ t ≤ 2 ^ t * u ^ (2 * t) := fun t ht ↦ calc
      (1 + u ^ 2) ^ t ≤ (2 * u ^ 2) ^ t :=
        Real.rpow_le_rpow (by positivity) (by nlinarith [hu.out]) ht
      _ = 2 ^ t * u ^ (2 * t) := by
          rw [Real.mul_rpow (by norm_num) (sq_nonneg u), ← Real.rpow_natCast,
            ← Real.rpow_mul hu0.le]; norm_num
    have hlog : Real.log (1 + u ^ 2) ≤ (2 ^ q / q) * u ^ (2 * q) := by
      have h1 := (log_le_rpow_div (by positivity : 0 < 1 + u ^ 2) hq).trans
        (div_le_div_of_nonneg_right (hpow q hq.le) hq.le)
      linarith [show 2 ^ q * u ^ (2 * q) / q = (2 ^ q / q) * u ^ (2 * q) by ring]
    have hlogk : Real.log (1 + u ^ 2) ^ k ≤ (2 ^ q / q) ^ k * u ^ (2 * (k : ℝ) * q) := calc
      Real.log (1 + u ^ 2) ^ k ≤ ((2 ^ q / q) * u ^ (2 * q)) ^ k := pow_le_pow_left₀ hlog_nn hlog k
      _ = (2 ^ q / q) ^ k * u ^ (2 * (k : ℝ) * q) := by
          rw [mul_pow, ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu0.le]; ring_nf
    calc (1 + u ^ 2) ^ r * Real.log (1 + u ^ 2) ^ k / u ^ p
        ≤ (2 ^ r * u ^ (2 * r)) * ((2 ^ q / q) ^ k * u ^ (2 * (k : ℝ) * q)) / u ^ p :=
          div_le_div_of_nonneg_right
            (mul_le_mul (hpow r hr) hlogk (pow_nonneg hlog_nn k) (by positivity))
            (Real.rpow_nonneg hu0.le _)
      _ = 2 ^ r * (2 ^ q / q) ^ k * u ^ (2 * r + 2 * (k : ℝ) * q - p) := by
          rw [Real.rpow_sub hu0, Real.rpow_add hu0]; ring

private noncomputable def firstDerivBound (s c b τ : ℝ) : ℝ :=
  if τ ≤ 1 / 2 then
    (b * (3 / 2 : ℝ) ^ b + 4 * b + 2) * τ ^ (1 - 2 * s)
  else
    ((1 + c) ^ b * Real.log (1 + c) + max 1 (c ^ b) * |Real.log (|1 - τ|)|) /
      (1 / 2 : ℝ) ^ (1 + 2 * s)

private lemma norm_firstDeriv_le_bound {s c u b τ : ℝ} (hs0 : 0 < s) (hc : 0 < c)
    (hu0 : 0 ≤ u) (hub : u ≤ b) (hτ : τ ∈ Ioo 0 c) :
    ‖(|1 + τ| ^ u * Real.log |1 + τ| + |1 - τ| ^ u * Real.log |1 - τ|) / τ ^ (1 + 2 * s)‖ ≤
      firstDerivBound s c b τ := by
  have hb0 : 0 ≤ b := hu0.trans hub
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _)]
  dsimp only [firstDerivBound]
  split_ifs with hle
  · rw [abs_of_pos (by linarith [hτ.1] : 0 < 1 + τ), abs_of_pos (by linarith : 0 < 1 - τ)]
    calc |(1 + τ) ^ u * Real.log (1 + τ) + (1 - τ) ^ u * Real.log (1 - τ)| / τ ^ (1 + 2 * s)
        ≤ (b * (3 / 2 : ℝ) ^ b + 4 * b + 2) * τ ^ 2 / τ ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_right (abs_symm_rpow_log_le hu0 hub hτ.1.le hle)
            (Real.rpow_nonneg hτ.1.le _)
      _ = (b * (3 / 2 : ℝ) ^ b + 4 * b + 2) * τ ^ (1 - 2 * s) := by
          rw [← Real.rpow_two, mul_div_assoc, ← Real.rpow_sub hτ.1]; ring_nf
  · push Not at hle
    have hp : 0 < 1 + τ := by linarith [hτ.1]
    have h1 : |(|1 + τ| ^ u * Real.log |1 + τ|)| ≤ (1 + c) ^ b * Real.log (1 + c) := by
      rw [abs_of_pos hp, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _)
        (Real.log_nonneg (by linarith [hτ.1])))]
      exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le (by linarith [hτ.1]) hub).trans
          (Real.rpow_le_rpow (by linarith [hτ.1]) (by linarith [hτ.2]) hb0))
        (Real.log_le_log hp (by linarith [hτ.2])) (Real.log_nonneg (by linarith [hτ.1]))
        (by positivity)
    have h2 : |(|1 - τ| ^ u * Real.log |1 - τ|)| ≤ max 1 (c ^ b) * |Real.log (|1 - τ|)| := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul_of_nonneg_right (abs_one_sub_rpow_le hu0 hub hτ.1 hτ.2) (abs_nonneg _)
    exact div_le_div₀
      (add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) (by positivity))
      ((abs_add_le _ _).trans (add_le_add h1 h2)) (by positivity)
      (Real.rpow_le_rpow (by norm_num) hle.le (by linarith))

private lemma integrableOn_firstDerivBound {s c b : ℝ} (hs1 : s < 1) (hc : 0 < c) :
    IntegrableOn (firstDerivBound s c b) (Ioo 0 c) := by
  set a : ℝ := min c (1 / 2)
  have ha0 : 0 < a := lt_min hc (by norm_num)
  have hleft : IntegrableOn (firstDerivBound s c b) (Ioo 0 a) := by
    have h0 : IntegrableOn (fun τ : ℝ ↦ (b * (3 / 2 : ℝ) ^ b + 4 * b + 2) * τ ^ (1 - 2 * s))
        (Ioo 0 a) :=
      (integrableOn_Ioo_rpow ha0 (p := 1 - 2 * s) (by linarith)).const_mul _
    exact h0.congr_fun (fun τ hτ ↦ by
      simp only [firstDerivBound, hτ.2.le.trans (min_le_right _ _), ↓reduceIte]) measurableSet_Ioo
  rcases le_or_gt c (1 / 2) with hle | hgt
  · rwa [show a = c from min_eq_left hle] at hleft
  · rw [show a = 1 / 2 from min_eq_right hgt.le] at hleft
    refine integrableOn_Ioo_split (by norm_num : (0 : ℝ) < 1 / 2) hgt hleft ?_
    have hdom : IntegrableOn (fun τ : ℝ ↦ ((1 + c) ^ b * Real.log (1 + c) +
        max 1 (c ^ b) * |Real.log (|1 - τ|)|) / (1 / 2 : ℝ) ^ (1 + 2 * s)) (Ioo (1 / 2) c) :=
      ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).fun_add
        ((integrableOn_Ioo_abs_log_one_sub hgt.le).const_mul _)).div_const _
    exact hdom.congr_fun (fun τ hτ ↦ by simp only [firstDerivBound, not_le.mpr hτ.1, ↓reduceIte])
      measurableSet_Ioo

private noncomputable def secondDerivBound (s c b τ : ℝ) : ℝ :=
  if τ ≤ 1 / 2 then
    ((3 / 2 : ℝ) ^ b + 4) * τ ^ (1 - 2 * s)
  else
    ((1 + c) ^ b * Real.log (1 + c) ^ 2 + max 1 (c ^ b) * Real.log |1 - τ| ^ 2) /
      (1 / 2 : ℝ) ^ (1 + 2 * s)

private lemma norm_secondDeriv_le_bound {s c u b τ : ℝ} (hs0 : 0 < s) (hc : 0 < c)
    (hu0 : 0 ≤ u) (hub : u ≤ b) (hτ : τ ∈ Ioo 0 c) :
    ‖(|1 + τ| ^ u * (Real.log |1 + τ|) ^ 2 + |1 - τ| ^ u * (Real.log |1 - τ|) ^ 2) /
      τ ^ (1 + 2 * s)‖ ≤ secondDerivBound s c b τ := by
  have hb0 : 0 ≤ b := hu0.trans hub
  have hnn : 0 ≤ |1 + τ| ^ u * (Real.log |1 + τ|) ^ 2 + |1 - τ| ^ u * (Real.log |1 - τ|) ^ 2 :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _))
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (Real.rpow_nonneg hτ.1.le _))]
  dsimp only [secondDerivBound]
  split_ifs with hle
  · rw [abs_of_pos (by linarith [hτ.1] : 0 < 1 + τ), abs_of_pos (by linarith : 0 < 1 - τ)]
    have hp_pow : (1 + τ) ^ u ≤ (3 / 2 : ℝ) ^ b :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [hτ.1]) hub).trans
        (Real.rpow_le_rpow (by linarith [hτ.1]) (by linarith) hb0)
    have hp_log : (Real.log (1 + τ)) ^ 2 ≤ τ ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith [hτ.1]))
        (by linarith [Real.log_le_sub_one_of_pos (by linarith [hτ.1] : 0 < 1 + τ)]) 2
    have hm_pow : (1 - τ) ^ u ≤ 1 := Real.rpow_le_one (by linarith) (by linarith [hτ.1]) hu0
    have hm_log : (Real.log (1 - τ)) ^ 2 ≤ 4 * τ ^ 2 := calc
      (Real.log (1 - τ)) ^ 2 = |Real.log (1 - τ)| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * τ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_log_one_sub_le hτ.1.le hle) 2
      _ = 4 * τ ^ 2 := by ring
    have hnum : (1 + τ) ^ u * (Real.log (1 + τ)) ^ 2 + (1 - τ) ^ u * (Real.log (1 - τ)) ^ 2 ≤
        ((3 / 2 : ℝ) ^ b + 4) * τ ^ 2 := by
      have h1 := mul_le_mul hp_pow hp_log (sq_nonneg _) (by positivity)
      have h2 := mul_le_mul hm_pow hm_log (sq_nonneg _) zero_le_one
      linarith
    calc ((1 + τ) ^ u * (Real.log (1 + τ)) ^ 2 + (1 - τ) ^ u * (Real.log (1 - τ)) ^ 2) /
          τ ^ (1 + 2 * s)
        ≤ ((3 / 2 : ℝ) ^ b + 4) * τ ^ 2 / τ ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hτ.1.le _)
      _ = ((3 / 2 : ℝ) ^ b + 4) * τ ^ (1 - 2 * s) := by
          rw [← Real.rpow_two, mul_div_assoc, ← Real.rpow_sub hτ.1]; ring_nf
  · push Not at hle
    have hp : 0 < 1 + τ := by linarith [hτ.1]
    have h1 : |1 + τ| ^ u * (Real.log |1 + τ|) ^ 2 ≤ (1 + c) ^ b * (Real.log (1 + c)) ^ 2 := by
      rw [abs_of_pos hp]
      exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le (by linarith [hτ.1]) hub).trans
          (Real.rpow_le_rpow (by linarith [hτ.1]) (by linarith [hτ.2]) hb0))
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith [hτ.1]))
          (Real.log_le_log hp (by linarith [hτ.2])) 2) (sq_nonneg _) (by positivity)
    have h2 : |1 - τ| ^ u * (Real.log |1 - τ|) ^ 2 ≤ max 1 (c ^ b) * (Real.log |1 - τ|) ^ 2 :=
      mul_le_mul_of_nonneg_right (abs_one_sub_rpow_le hu0 hub hτ.1 hτ.2) (sq_nonneg _)
    exact div_le_div₀
      (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by positivity))
      (add_le_add h1 h2) (by positivity)
      (Real.rpow_le_rpow (by norm_num) hle.le (by linarith))

private lemma integrableOn_secondDerivBound {s c b : ℝ} (hs1 : s < 1) (hc : 0 < c) :
    IntegrableOn (secondDerivBound s c b) (Ioo 0 c) := by
  set a : ℝ := min c (1 / 2)
  have ha0 : 0 < a := lt_min hc (by norm_num)
  have hleft : IntegrableOn (secondDerivBound s c b) (Ioo 0 a) := by
    have h0 : IntegrableOn (fun τ : ℝ ↦ ((3 / 2 : ℝ) ^ b + 4) * τ ^ (1 - 2 * s)) (Ioo 0 a) :=
      (integrableOn_Ioo_rpow ha0 (p := 1 - 2 * s) (by linarith)).const_mul _
    exact h0.congr_fun (fun τ hτ ↦ by
      simp only [secondDerivBound, hτ.2.le.trans (min_le_right _ _), ↓reduceIte]) measurableSet_Ioo
  rcases le_or_gt c (1 / 2) with hle | hgt
  · rwa [show a = c from min_eq_left hle] at hleft
  · rw [show a = 1 / 2 from min_eq_right hgt.le] at hleft
    refine integrableOn_Ioo_split (by norm_num : (0 : ℝ) < 1 / 2) hgt hleft ?_
    have hdom : IntegrableOn (fun τ : ℝ ↦ ((1 + c) ^ b * Real.log (1 + c) ^ 2 +
        max 1 (c ^ b) * Real.log |1 - τ| ^ 2) / (1 / 2 : ℝ) ^ (1 + 2 * s)) (Ioo (1 / 2) c) :=
      ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).fun_add
        ((integrableOn_Ioo_log_one_sub_sq hgt.le).const_mul _)).div_const _
    exact hdom.congr_fun (fun τ hτ ↦ by simp only [secondDerivBound, not_le.mpr hτ.1, ↓reduceIte])
      measurableSet_Ioo

private lemma setIntegral_pos_of_pos_on_Ioi {a : ℝ} {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioi a)) (hf_pos : ∀ x ∈ Ioi a, 0 < f x) : 0 < ∫ x in Ioi a, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hf_pos x hx).le) hf_int]
  exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono fun x hx ↦ ⟨(hf_pos x hx).ne', hx⟩)

private lemma setIntegral_pos_of_pos_on_Ioo {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf_int : IntegrableOn f (Ioo a b)) (hf_pos : ∀ x ∈ Ioo a b, 0 < f x) :
    0 < ∫ x in Ioo a b, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ (hf_pos x hx).le) hf_int]
  refine lt_of_lt_of_le ?_ (measure_mono fun x hx ↦ ⟨(hf_pos x hx).ne', hx⟩)
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-! ### First Derivative of `interiorSignFunc` and Right-Hand Limit at `0⁺` -/

/-- First `α`-derivative of `interiorSignFunc s c` on `(0, 2s)`:
`g_c'(α) = ∫_{0}^{c} (|1 + τ|^α log |1 + τ| + |1 - τ|^α log |1 - τ|) / τ^{1 + 2s} dτ
  + ∫_{0}^{∞} (1 + τ²)^{α/2} log(1 + τ²) / τ^{1 + 2s} dτ`. -/
noncomputable def interiorSignFuncDeriv (s c α : ℝ) : ℝ :=
  (∫ τ in Ioo (0 : ℝ) c,
      (|1 + τ| ^ α * Real.log |1 + τ| + |1 - τ| ^ α * Real.log |1 - τ|) / τ ^ (1 + 2 * s)) +
    ∫ τ in Ioi (0 : ℝ),
      ((1 + τ ^ 2) ^ (α / 2) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s)

/-- Unapplied definitional unfolding lemma for `interiorSignFuncDeriv`. -/
theorem interiorSignFuncDeriv_def (s c : ℝ) :
    interiorSignFuncDeriv s c = fun α ↦
      (∫ τ in Ioo (0 : ℝ) c,
          (|1 + τ| ^ α * Real.log |1 + τ| + |1 - τ| ^ α * Real.log |1 - τ|) / τ ^ (1 + 2 * s)) +
        ∫ τ in Ioi (0 : ℝ),
          ((1 + τ ^ 2) ^ (α / 2) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s) := by
  rfl

/-- Pointwise evaluation of `interiorSignFuncDeriv`. -/
@[simp, grind =]
theorem interiorSignFuncDeriv_apply (s c α : ℝ) :
    interiorSignFuncDeriv s c α =
      (∫ τ in Ioo (0 : ℝ) c,
          (|1 + τ| ^ α * Real.log |1 + τ| + |1 - τ| ^ α * Real.log |1 - τ|) / τ ^ (1 + 2 * s)) +
        ∫ τ in Ioi (0 : ℝ),
          ((1 + τ ^ 2) ^ (α / 2) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s) := by
  rfl

/-- Integrability of the first term in `interiorSignFuncDeriv s c α` on `(0, c)` for
`s ∈ (1/2, 1)`, `c > 0`, and `α ∈ (0, 2s)`. -/
theorem integrableOn_interiorSignFuncDeriv_first {s c α : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1)
    (hc : 0 < c) (hα : α ∈ Ioo (0 : ℝ) (2 * s)) :
    IntegrableOn (fun τ : ℝ ↦
      (|1 + τ| ^ α * Real.log |1 + τ| + |1 - τ| ^ α * Real.log |1 - τ|) / τ ^ (1 + 2 * s))
      (Ioo 0 c) :=
  (integrableOn_firstDerivBound hs.2 hc (b := α)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hτ ↦
      norm_firstDeriv_le_bound (by linarith [hs.1]) hc hα.1.le le_rfl hτ)

/-- Integrability of the second term in `interiorSignFuncDeriv s c α` on `(0, ∞)` for
`s ∈ (1/2, 1)` and `α ∈ (0, 2s)`. -/
theorem integrableOn_interiorSignFuncDeriv_second {s α : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1)
    (hα : α ∈ Ioo (0 : ℝ) (2 * s)) :
    IntegrableOn (fun τ : ℝ ↦ ((1 + τ ^ 2) ^ (α / 2) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s))
      (Ioi 0) := by
  simpa only [pow_one] using
    integrableOn_Ioi_one_add_sq_rpow_mul_log_pow_div (r := α / 2) (p := 1 + 2 * s) 1 le_rfl
      (by linarith [hα.1]) (by linarith [hα.2]) (by linarith [hs.2])

/-- Differentiating `interiorSignFunc s c` under the integral sign yields
`interiorSignFuncDeriv s c α` for every `α ∈ (0, 2s)`. -/
theorem hasDerivAt_interiorSignFunc {s c α : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) (hc : 0 < c)
    (hα : α ∈ Ioo (0 : ℝ) (2 * s)) :
    HasDerivAt (interiorSignFunc s c) (interiorSignFuncDeriv s c α) α := by
  have hs0 : 0 < s := by linarith [hs.1]
  set b : ℝ := (α + 2 * s) / 2
  have hαb : α < b := by dsimp [b]; linarith [hα.2]
  have hb2s : b < 2 * s := by dsimp [b]; linarith [hα.2]
  have hmem : Ioo (0 : ℝ) b ∈ 𝓝 α := Ioo_mem_nhds hα.1 hαb
  have hae_ne : ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) c), τ ≠ 1 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact (ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 1} = 0)).mono fun _ h _ ↦ h
  have hfirst := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo (0 : ℝ) c))
    (F := fun u τ ↦ (|1 + τ| ^ u + |1 - τ| ^ u - 2) / τ ^ (1 + 2 * s))
    (F' := fun u τ ↦
      (|1 + τ| ^ u * Real.log |1 + τ| + |1 - τ| ^ u * Real.log |1 - τ|) / τ ^ (1 + 2 * s))
    (bound := firstDerivBound s c b) hmem
    (Eventually.mono hmem fun u hu ↦
      (integrableOn_interiorSignFunc_first hs0 hs.2 hc hu.1).aestronglyMeasurable)
    (integrableOn_interiorSignFunc_first hs0 hs.2 hc hα.1)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ u hu ↦
      norm_firstDeriv_le_bound hs0 hc hu.1.le hu.2.le hτ)
    (integrableOn_firstDerivBound hs.2 hc)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with τ hτ hne u _
      have hp : 0 < |1 + τ| := abs_pos.mpr (by linarith [hτ.1])
      have hm : 0 < |1 - τ| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
      have hdp : HasDerivAt (fun v : ℝ ↦ |1 + τ| ^ v) (|1 + τ| ^ u * Real.log |1 + τ|) u := by
        convert (hasDerivAt_id' u).const_rpow hp using 1; rw [Real.log_abs]; ring
      have hdm : HasDerivAt (fun v : ℝ ↦ |1 - τ| ^ v) (|1 - τ| ^ u * Real.log |1 - τ|) u := by
        convert (hasDerivAt_id' u).const_rpow hm using 1; rw [Real.log_abs]; ring
      exact ((hdp.fun_add hdm).sub_const 2).div_const (τ ^ (1 + 2 * s)))
  have hsecond := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun u τ ↦ ((1 + τ ^ 2) ^ (u / 2) - 1) / τ ^ (1 + 2 * s))
    (F' := fun u τ ↦
      (1 / 2 : ℝ) * (((1 + τ ^ 2) ^ (u / 2) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s)))
    (bound := fun τ ↦
      (1 / 2 : ℝ) * (((1 + τ ^ 2) ^ (b / 2) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s))) hmem
    (Eventually.mono hmem fun u hu ↦
      (integrableOn_interiorSignFunc_second hs0 hs.2 hu.1 (hu.2.trans hb2s)).aestronglyMeasurable)
    (integrableOn_interiorSignFunc_second hs0 hs.2 hα.1 hα.2)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ) u hu
      have h1 : 1 ≤ 1 + τ ^ 2 := by nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (div_nonneg
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.log_nonneg h1))
        (Real.rpow_nonneg hτ.le _)))]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hu.2]))
          (Real.log_nonneg h1)) (Real.rpow_nonneg hτ.le _)) (by norm_num))
    ((integrableOn_interiorSignFuncDeriv_second hs ⟨hα.1.trans hαb, hb2s⟩).const_mul (1 / 2))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _ u _
      have hd : HasDerivAt (fun v : ℝ ↦ (1 + τ ^ 2) ^ (v / 2))
          ((1 + τ ^ 2) ^ (u / 2) * (1 / 2) * Real.log (1 + τ ^ 2)) u := by
        convert ((hasDerivAt_id' u).div_const 2).const_rpow (by positivity : 0 < 1 + τ ^ 2) using 1
        ring
      convert (hd.sub_const 1).div_const (τ ^ (1 + 2 * s)) using 1; ring)
  have hcomb := hfirst.2.fun_add (hsecond.2.const_mul 2)
  rw [integral_const_mul, show 2 * ((1 / 2 : ℝ) *
      ∫ τ in Ioi (0 : ℝ), ((1 + τ ^ 2) ^ (α / 2) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s)) =
      ∫ τ in Ioi (0 : ℝ), ((1 + τ ^ 2) ^ (α / 2) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s) by ring]
    at hcomb
  rw [funext (interiorSignFunc_def s c), interiorSignFuncDeriv_apply]
  exact hcomb

/-- Right-hand limit of `interiorSignFuncDeriv s c` as `α → 0⁺` in integral form for
`s ∈ (1/2, 1)` and `c > 0`. -/
theorem tendsto_interiorSignFuncDeriv_zero_integral {s c : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1)
    (hc : 0 < c) :
    Tendsto (interiorSignFuncDeriv s c) (𝓝[>] 0)
      (𝓝 ((∫ τ in Ioo (0 : ℝ) c, Real.log |1 - τ ^ 2| / τ ^ (1 + 2 * s)) +
        ∫ τ in Ioi (0 : ℝ), Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s))) := by
  have hs0 : 0 < s := by linarith [hs.1]
  have hlim1 : Tendsto (fun α : ℝ ↦ ∫ τ in Ioo (0 : ℝ) c,
      (|1 + τ| ^ α * Real.log |1 + τ| + |1 - τ| ^ α * Real.log |1 - τ|) / τ ^ (1 + 2 * s))
      (𝓝[>] 0) (𝓝 (∫ τ in Ioo (0 : ℝ) c, Real.log |1 - τ ^ 2| / τ ^ (1 + 2 * s))) := by
    refine tendsto_integral_filter_of_dominated_convergence (firstDerivBound s c (1 / 2))
      (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) ?_
      (integrableOn_firstDerivBound hs.2 hc) ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦
        norm_firstDeriv_le_bound hs0 hc hα.1.le hα.2.le hτ
    · have hae : ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) c), τ ≠ 1 := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact (ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 1} = 0)).mono fun _ h _ ↦ h
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with τ hτ hne
      have hp : 0 < 1 + τ := by linarith [hτ.1]
      have hp_abs : 0 < |1 + τ| := abs_pos.mpr hp.ne'
      have hm : 0 < |1 - τ| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
      have hcont : ContinuousAt (fun α : ℝ ↦
          (|1 + τ| ^ α * Real.log |1 + τ| + |1 - τ| ^ α * Real.log |1 - τ|) /
            τ ^ (1 + 2 * s)) 0 := by
        refine (((ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hp_abs.ne')).mul
          continuousAt_const).add
          ((ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hm.ne')).mul
          continuousAt_const)).div_const _
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have hlim_eq :
          (|1 + τ| ^ (0 : ℝ) * Real.log |1 + τ| + |1 - τ| ^ (0 : ℝ) * Real.log |1 - τ|) /
            τ ^ (1 + 2 * s) = Real.log |1 - τ ^ 2| / τ ^ (1 + 2 * s) := by
        rw [Real.rpow_zero, Real.rpow_zero, one_mul, one_mul, abs_of_pos hp,
          ← Real.log_mul hp.ne' hm.ne']
        congr 2
        rw [show 1 - τ ^ 2 = (1 + τ) * (1 - τ) by ring, abs_mul, abs_of_pos hp]
      rwa [hlim_eq] at ht
  have hlim2 : Tendsto (fun α : ℝ ↦ ∫ τ in Ioi (0 : ℝ),
      ((1 + τ ^ 2) ^ (α / 2) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s))
      (𝓝[>] 0) (𝓝 (∫ τ in Ioi (0 : ℝ), Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun τ ↦ ((1 + τ ^ 2) ^ ((1 / 2 : ℝ) / 2) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s))
      (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) ?_
      (integrableOn_interiorSignFuncDeriv_second hs ⟨by norm_num, by linarith [hs.1]⟩) ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      have h1 : 1 ≤ 1 + τ ^ 2 := by nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg
        (Real.rpow_nonneg (by positivity) _) (Real.log_nonneg h1)) (Real.rpow_nonneg hτ.le _))]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hα.2])) (Real.log_nonneg h1))
        (Real.rpow_nonneg hτ.le _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
      have hcont : ContinuousAt (fun α : ℝ ↦
          ((1 + τ ^ 2) ^ (α / 2) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s)) 0 :=
        (((ContinuousAt.rpow continuousAt_const (continuousAt_id.div_const 2)
          (Or.inl (by positivity))).mul continuousAt_const)).div_const _
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [interiorSignFuncDeriv_def]
  exact hlim1.add hlim2

/-- Extension of `interiorSignFunc s c` by `0` at `α = 0` for mean-value and convexity arguments
on `[0, 2s)`. -/
private noncomputable def interiorSignFuncExt (s c α : ℝ) : ℝ :=
  if α = 0 then 0 else interiorSignFunc s c α

private lemma continuousOn_interiorSignFuncExt {s c : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1)
    (hc : 1 < c) :
    ContinuousOn (interiorSignFuncExt s c) (Ico 0 (2 * s)) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [ContinuousWithinAt, show interiorSignFuncExt s c 0 = 0 by simp [interiorSignFuncExt],
      Metric.tendsto_nhdsWithin_nhds]
    have ht := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_interiorSignFunc_zero hs hc)
    intro ε hε
    obtain ⟨δ, hδ, hsub⟩ := ht ε hε
    refine ⟨δ, hδ, fun y hy hyd ↦ ?_⟩
    rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · simp [interiorSignFuncExt, hε]
    · simpa [interiorSignFuncExt, hy_pos.ne'] using hsub hy_pos hyd
  · have hEq : interiorSignFuncExt s c =ᶠ[𝓝 x] interiorSignFunc s c := by
      filter_upwards [Ioo_mem_nhds hx_pos hx.2] with y hy
      simp [interiorSignFuncExt, hy.1.ne']
    exact ((hasDerivAt_interiorSignFunc hs (zero_lt_one.trans hc) ⟨hx_pos, hx.2⟩).continuousAt.congr
      hEq.symm).continuousWithinAt

private lemma hasDerivAt_interiorSignFuncExt {s c α : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) (hc : 0 < c)
    (hα : α ∈ Ioo (0 : ℝ) (2 * s)) :
    HasDerivAt (interiorSignFuncExt s c) (interiorSignFuncDeriv s c α) α := by
  refine (hasDerivAt_interiorSignFunc hs hc hα).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hα.1 hα.2] with y hy
  simp [interiorSignFuncExt, hy.1.ne']

/-- Algebraic identity equating the right-hand derivative integral at `α = 0⁺` to
`(1/2) * hFunc (c^2) s` for `s ∈ (1/2, 1)` and `c > 1`. -/
theorem interiorSignFuncDeriv_zero_eq_half_hFunc {s c : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1)
    (hc : 1 < c) :
    (∫ τ in Ioo (0 : ℝ) c, Real.log |1 - τ ^ 2| / τ ^ (1 + 2 * s)) +
        (∫ τ in Ioi (0 : ℝ), Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s)) =
      (1 / 2 : ℝ) * hFunc (c ^ 2) s := by
  set L : ℝ := (∫ τ in Ioo (0 : ℝ) c, Real.log |1 - τ ^ 2| / τ ^ (1 + 2 * s)) +
    ∫ τ in Ioi (0 : ℝ), Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s)
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hderiv_lim := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_interiorSignFuncDeriv_zero_integral hs hc0)
  have hslope : Tendsto (fun α : ℝ ↦ interiorSignFunc s c α / α) (𝓝[>] 0) (𝓝 L) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hsub⟩ := hderiv_lim ε hε
    refine ⟨min δ (2 * s), lt_min hδ (by linarith [hs.1]), fun α (hα0 : 0 < α) hαd ↦ ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_pos hα0] at hαd
    have hα2s : α < 2 * s := hαd.trans_le (min_le_right _ _)
    obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (interiorSignFuncExt s c)
      (interiorSignFuncDeriv s c) hα0
      ((continuousOn_interiorSignFuncExt hs hc).mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hα2s⟩)
      (fun x hx ↦ hasDerivAt_interiorSignFuncExt hs hc0 ⟨hx.1, hx.2.trans hα2s⟩)
    simp only [interiorSignFuncExt, ↓reduceIte, hα0.ne', sub_zero] at hEq
    rw [← hEq]
    refine hsub hξ.1 ?_
    rw [Real.dist_0_eq_abs, abs_of_pos hξ.1]
    exact hξ.2.trans (hαd.trans_le (min_le_left _ _))
  exact tendsto_nhds_unique hslope (tendsto_interiorSignFunc_div_alpha hs hc)

/-- Right-hand limit of `interiorSignFuncDeriv s c` as `α → 0⁺` in terms of `hFunc (c^2) s`:
`interiorSignFuncDeriv s c α → (1/2) * hFunc (c^2) s` for `s ∈ (1/2, 1)` and `c > 1`. -/
theorem tendsto_interiorSignFuncDeriv_zero {s c : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) (hc : 1 < c) :
    Tendsto (interiorSignFuncDeriv s c) (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * hFunc (c ^ 2) s)) :=
  interiorSignFuncDeriv_zero_eq_half_hFunc hs hc ▸
    tendsto_interiorSignFuncDeriv_zero_integral hs (zero_lt_one.trans hc)

/-! ### Second Derivative, Positivity, and Strict Convexity on `(0, 2s)` -/

/-- Second `α`-derivative of `interiorSignFunc s c` on `(0, 2s)`:
`g_c''(α) = ∫_{0}^{c} (|1 + τ|^α log² |1 + τ| + |1 - τ|^α log² |1 - τ|) / τ^{1 + 2s} dτ
  + (1/2) ∫_{0}^{∞} (1 + τ²)^{α/2} log²(1 + τ²) / τ^{1 + 2s} dτ`. -/
noncomputable def interiorSignFuncDeriv2 (s c α : ℝ) : ℝ :=
  (∫ τ in Ioo (0 : ℝ) c,
      (|1 + τ| ^ α * (Real.log |1 + τ|) ^ 2 + |1 - τ| ^ α * (Real.log |1 - τ|) ^ 2) /
        τ ^ (1 + 2 * s)) +
    (1 / 2 : ℝ) * ∫ τ in Ioi (0 : ℝ),
      ((1 + τ ^ 2) ^ (α / 2) * (Real.log (1 + τ ^ 2)) ^ 2) / τ ^ (1 + 2 * s)

/-- Unapplied definitional unfolding lemma for `interiorSignFuncDeriv2`. -/
theorem interiorSignFuncDeriv2_def (s c : ℝ) :
    interiorSignFuncDeriv2 s c = fun α ↦
      (∫ τ in Ioo (0 : ℝ) c,
          (|1 + τ| ^ α * (Real.log |1 + τ|) ^ 2 + |1 - τ| ^ α * (Real.log |1 - τ|) ^ 2) /
            τ ^ (1 + 2 * s)) +
        (1 / 2 : ℝ) * ∫ τ in Ioi (0 : ℝ),
          ((1 + τ ^ 2) ^ (α / 2) * (Real.log (1 + τ ^ 2)) ^ 2) / τ ^ (1 + 2 * s) := by
  rfl

/-- Pointwise evaluation of `interiorSignFuncDeriv2`. -/
@[simp, grind =]
theorem interiorSignFuncDeriv2_apply (s c α : ℝ) :
    interiorSignFuncDeriv2 s c α =
      (∫ τ in Ioo (0 : ℝ) c,
          (|1 + τ| ^ α * (Real.log |1 + τ|) ^ 2 + |1 - τ| ^ α * (Real.log |1 - τ|) ^ 2) /
            τ ^ (1 + 2 * s)) +
        (1 / 2 : ℝ) * ∫ τ in Ioi (0 : ℝ),
          ((1 + τ ^ 2) ^ (α / 2) * (Real.log (1 + τ ^ 2)) ^ 2) / τ ^ (1 + 2 * s) := by
  rfl

/-- Integrability of the first term in `interiorSignFuncDeriv2 s c α` on `(0, c)` for
`s ∈ (1/2, 1)`, `c > 0`, and `α ∈ (0, 2s)`. -/
theorem integrableOn_interiorSignFuncDeriv2_first {s c α : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1)
    (hc : 0 < c) (hα : α ∈ Ioo (0 : ℝ) (2 * s)) :
    IntegrableOn (fun τ : ℝ ↦
      (|1 + τ| ^ α * (Real.log |1 + τ|) ^ 2 + |1 - τ| ^ α * (Real.log |1 - τ|) ^ 2) /
        τ ^ (1 + 2 * s)) (Ioo 0 c) :=
  (integrableOn_secondDerivBound hs.2 hc (b := α)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hτ ↦
      norm_secondDeriv_le_bound (by linarith [hs.1]) hc hα.1.le le_rfl hτ)

/-- Integrability of the second term in `interiorSignFuncDeriv2 s c α` on `(0, ∞)` for
`s ∈ (1/2, 1)` and `α ∈ (0, 2s)`. -/
theorem integrableOn_interiorSignFuncDeriv2_second {s α : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1)
    (hα : α ∈ Ioo (0 : ℝ) (2 * s)) :
    IntegrableOn (fun τ : ℝ ↦
      ((1 + τ ^ 2) ^ (α / 2) * (Real.log (1 + τ ^ 2)) ^ 2) / τ ^ (1 + 2 * s)) (Ioi 0) :=
  integrableOn_Ioi_one_add_sq_rpow_mul_log_pow_div (r := α / 2) (p := 1 + 2 * s) 2 (by norm_num)
    (by linarith [hα.1]) (by linarith [hα.2]) (by linarith [hs.2])

/-- Differentiating `interiorSignFuncDeriv s c` under the integral sign yields
`interiorSignFuncDeriv2 s c α` for every `α ∈ (0, 2s)`. -/
theorem hasDerivAt_interiorSignFuncDeriv {s c α : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) (hc : 0 < c)
    (hα : α ∈ Ioo (0 : ℝ) (2 * s)) :
    HasDerivAt (interiorSignFuncDeriv s c) (interiorSignFuncDeriv2 s c α) α := by
  have hs0 : 0 < s := by linarith [hs.1]
  set b : ℝ := (α + 2 * s) / 2
  have hαb : α < b := by dsimp [b]; linarith [hα.2]
  have hb2s : b < 2 * s := by dsimp [b]; linarith [hα.2]
  have hmem : Ioo (0 : ℝ) b ∈ 𝓝 α := Ioo_mem_nhds hα.1 hαb
  have hae_ne : ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) c), τ ≠ 1 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact (ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 1} = 0)).mono fun _ h _ ↦ h
  have hfirst := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo (0 : ℝ) c))
    (F := fun u τ ↦
      (|1 + τ| ^ u * Real.log |1 + τ| + |1 - τ| ^ u * Real.log |1 - τ|) / τ ^ (1 + 2 * s))
    (F' := fun u τ ↦
      (|1 + τ| ^ u * (Real.log |1 + τ|) ^ 2 + |1 - τ| ^ u * (Real.log |1 - τ|) ^ 2) /
        τ ^ (1 + 2 * s))
    (bound := secondDerivBound s c b) hmem
    (Eventually.mono hmem fun u hu ↦
      (integrableOn_interiorSignFuncDeriv_first hs hc ⟨hu.1, hu.2.trans hb2s⟩).aestronglyMeasurable)
    (integrableOn_interiorSignFuncDeriv_first hs hc hα)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ u hu ↦
      norm_secondDeriv_le_bound hs0 hc hu.1.le hu.2.le hτ)
    (integrableOn_secondDerivBound hs.2 hc)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with τ hτ hne u _
      have hp : 0 < |1 + τ| := abs_pos.mpr (by linarith [hτ.1])
      have hm : 0 < |1 - τ| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
      have hdp : HasDerivAt (fun v : ℝ ↦ |1 + τ| ^ v * Real.log |1 + τ|)
          (|1 + τ| ^ u * (Real.log |1 + τ|) ^ 2) u := by
        convert ((hasDerivAt_id' u).const_rpow hp).mul_const (Real.log |1 + τ|) using 1; ring
      have hdm : HasDerivAt (fun v : ℝ ↦ |1 - τ| ^ v * Real.log |1 - τ|)
          (|1 - τ| ^ u * (Real.log |1 - τ|) ^ 2) u := by
        convert ((hasDerivAt_id' u).const_rpow hm).mul_const (Real.log |1 - τ|) using 1; ring
      exact (hdp.fun_add hdm).div_const (τ ^ (1 + 2 * s)))
  have hsecond := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun u τ ↦ ((1 + τ ^ 2) ^ (u / 2) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s))
    (F' := fun u τ ↦
      (1 / 2 : ℝ) * (((1 + τ ^ 2) ^ (u / 2) * (Real.log (1 + τ ^ 2)) ^ 2) / τ ^ (1 + 2 * s)))
    (bound := fun τ ↦
      (1 / 2 : ℝ) * (((1 + τ ^ 2) ^ (b / 2) * (Real.log (1 + τ ^ 2)) ^ 2) / τ ^ (1 + 2 * s))) hmem
    (Eventually.mono hmem fun u hu ↦
      (integrableOn_interiorSignFuncDeriv_second hs ⟨hu.1, hu.2.trans hb2s⟩).aestronglyMeasurable)
    (integrableOn_interiorSignFuncDeriv_second hs hα)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ) u hu
      have h1 : 1 ≤ 1 + τ ^ 2 := by nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (div_nonneg
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
        (Real.rpow_nonneg hτ.le _)))]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hu.2]))
          (sq_nonneg _)) (Real.rpow_nonneg hτ.le _)) (by norm_num))
    ((integrableOn_interiorSignFuncDeriv2_second hs ⟨hα.1.trans hαb, hb2s⟩).const_mul (1 / 2))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _ u _
      have hd : HasDerivAt (fun v : ℝ ↦ (1 + τ ^ 2) ^ (v / 2))
          ((1 + τ ^ 2) ^ (u / 2) * (1 / 2) * Real.log (1 + τ ^ 2)) u := by
        convert ((hasDerivAt_id' u).div_const 2).const_rpow (by positivity : 0 < 1 + τ ^ 2) using 1
        ring
      convert (hd.mul_const (Real.log (1 + τ ^ 2))).div_const (τ ^ (1 + 2 * s)) using 1; ring)
  have hcomb := hfirst.2.fun_add hsecond.2
  rw [integral_const_mul] at hcomb
  rw [interiorSignFuncDeriv_def, interiorSignFuncDeriv2_apply]
  exact hcomb

/-- Strict positivity of the second derivative `interiorSignFuncDeriv2 s c α` on `(0, 2s)` for
`s ∈ (1/2, 1)` and `c > 0`. -/
theorem interiorSignFuncDeriv2_pos {s c α : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) (hc : 0 < c)
    (hα : α ∈ Ioo (0 : ℝ) (2 * s)) :
    0 < interiorSignFuncDeriv2 s c α := by
  rw [interiorSignFuncDeriv2_apply]
  have hpos1 : 0 < ∫ τ in Ioo (0 : ℝ) c,
      (|1 + τ| ^ α * (Real.log |1 + τ|) ^ 2 + |1 - τ| ^ α * (Real.log |1 - τ|) ^ 2) /
        τ ^ (1 + 2 * s) := by
    refine setIntegral_pos_of_pos_on_Ioo hc
      (integrableOn_interiorSignFuncDeriv2_first hs hc hα) fun τ hτ ↦ ?_
    have hp1 : 1 < |1 + τ| := by rw [abs_of_pos (by linarith [hτ.1])]; linarith [hτ.1]
    have hterm1 : 0 < |1 + τ| ^ α * (Real.log |1 + τ|) ^ 2 :=
      mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hp1) _) (sq_pos_of_pos (Real.log_pos hp1))
    have hterm2 : 0 ≤ |1 - τ| ^ α * (Real.log |1 - τ|) ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)
    exact div_pos (add_pos_of_pos_of_nonneg hterm1 hterm2) (Real.rpow_pos_of_pos hτ.1 _)
  have hpos2 : 0 < ∫ τ in Ioi (0 : ℝ),
      ((1 + τ ^ 2) ^ (α / 2) * (Real.log (1 + τ ^ 2)) ^ 2) / τ ^ (1 + 2 * s) :=
    setIntegral_pos_of_pos_on_Ioi (integrableOn_interiorSignFuncDeriv2_second hs hα)
      fun τ (hτ : 0 < τ) ↦ div_pos
        (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
          (sq_pos_of_pos (Real.log_pos (by nlinarith [sq_pos_of_pos hτ]))))
        (Real.rpow_pos_of_pos hτ _)
  linarith

/-- Strict monotonicity of `interiorSignFuncDeriv s c` on `(0, 2s)` for `s ∈ (1/2, 1)` and `c > 0`.
-/
theorem strictMonoOn_interiorSignFuncDeriv {s c : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) (hc : 0 < c) :
    StrictMonoOn (interiorSignFuncDeriv s c) (Ioo 0 (2 * s)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (2 * s))
    (fun α hα ↦ (hasDerivAt_interiorSignFuncDeriv hs hc hα).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioo.interior_eq]
  intro α hα
  rw [(hasDerivAt_interiorSignFuncDeriv hs hc hα).deriv]
  exact interiorSignFuncDeriv2_pos hs hc hα

/-- Strict convexity of `interiorSignFunc s c` on `(0, 2s)` for `s ∈ (1/2, 1)` and `c > 0`. -/
theorem strictConvexOn_interiorSignFunc {s c : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) (hc : 0 < c) :
    StrictConvexOn ℝ (Ioo 0 (2 * s)) (interiorSignFunc s c) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 (2 * s))
    (fun α hα ↦ (hasDerivAt_interiorSignFunc hs hc hα).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioo.interior_eq]
  exact (strictMonoOn_interiorSignFuncDeriv hs hc).congr
    fun α hα ↦ ((hasDerivAt_interiorSignFunc hs hc hα).deriv).symm

/-! ### Unique Zero `α*(c, s)` and Sign Characterization on `(0, 2s)` -/

private lemma strictConvexOn_interiorSignFuncExt {s c : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1)
    (hc : 1 < c) :
    StrictConvexOn ℝ (Ico 0 (2 * s)) (interiorSignFuncExt s c) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ico 0 (2 * s))
    (continuousOn_interiorSignFuncExt hs hc) ?_
  rw [interior_Ico]
  exact (strictMonoOn_interiorSignFuncDeriv hs hc0).congr
    fun α hα ↦ ((hasDerivAt_interiorSignFuncExt hs hc0 hα).deriv).symm

private lemma strictMonoOn_interiorSignFunc_div_alpha {s c : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1)
    (hc : 1 < c) :
    StrictMonoOn (fun α : ℝ ↦ interiorSignFunc s c α / α) (Ioo 0 (2 * s)) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have hconv := strictConvexOn_interiorSignFuncExt hs hc
  have ha : 0 < 1 - α₁ / α₂ := sub_pos.mpr ((div_lt_one hα₂.1).mpr hlt)
  have hb : 0 < α₁ / α₂ := div_pos hα₁.1 hα₂.1
  have hineq := hconv.2 ⟨le_rfl, by linarith [hs.1]⟩ ⟨hα₂.1.le, hα₂.2⟩ hα₂.1.ne ha hb (by ring)
  have hcomb : (1 - α₁ / α₂) • (0 : ℝ) + (α₁ / α₂) • α₂ = α₁ := by
    simp [smul_eq_mul, div_mul_cancel₀ _ hα₂.1.ne']
  rw [hcomb] at hineq
  simp only [interiorSignFuncExt, ↓reduceIte, hα₁.1.ne', hα₂.1.ne', smul_eq_mul, mul_zero,
    zero_add] at hineq
  rw [div_lt_div_iff₀ hα₁.1 hα₂.1]
  have hm := mul_lt_mul_of_pos_right hineq hα₂.1
  rwa [show α₁ / α₂ * interiorSignFunc s c α₂ * α₂ = interiorSignFunc s c α₂ * α₁ by
    field_simp [hα₂.1.ne']] at hm

/-- For `s ∈ (1/2, 1)` and `c > 1` with `hFunc (c^2) s < 0`, `interiorSignFunc s c` has a unique
zero `α_star` in `(0, 2s)`. -/
theorem existsUnique_zero_interiorSignFunc {s c : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) (hc : 1 < c)
    (hh : hFunc (c ^ 2) s < 0) :
    ∃! α_star, α_star ∈ Ioo (0 : ℝ) (2 * s) ∧ interiorSignFunc s c α_star = 0 := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hneg_lim : (1 / 2 : ℝ) * hFunc (c ^ 2) s < 0 := mul_neg_of_pos_of_neg (by norm_num) hh
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), interiorSignFunc s c α / α < 0 :=
    (tendsto_interiorSignFunc_div_alpha hs hc).eventually (gt_mem_nhds hneg_lim)
  have hmem01 : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨α₀, hα₀_mem, hα₀_div⟩ := (hmem01.and hev).exists
  have hα₀_neg : interiorSignFunc s c α₀ < 0 := by
    nlinarith [(div_lt_iff₀ hα₀_mem.1).mp hα₀_div]
  have h1_pos : 0 < interiorSignFunc s c 1 := interiorSignFunc_one_pos hs hc
  have hcont : ContinuousOn (interiorSignFunc s c) (Icc α₀ 1) := fun x hx ↦
    (hasDerivAt_interiorSignFunc hs hc0 ⟨hα₀_mem.1.trans_le hx.1,
      hx.2.trans_lt (by linarith [hs.1])⟩).continuousAt.continuousWithinAt
  obtain ⟨α_star, hα_cc, hzero⟩ := intermediate_value_Icc hα₀_mem.2.le hcont ⟨hα₀_neg.le, h1_pos.le⟩
  have hα_gt : α₀ < α_star := lt_of_le_of_ne hα_cc.1 fun h ↦ by rw [← h] at hzero; linarith
  have hα_lt1 : α_star < 1 := lt_of_le_of_ne hα_cc.2 fun h ↦ by rw [h] at hzero; linarith
  have hα_mem : α_star ∈ Ioo (0 : ℝ) (2 * s) :=
    ⟨hα₀_mem.1.trans hα_gt, hα_lt1.trans (by linarith [hs.1])⟩
  refine ⟨α_star, ⟨hα_mem, hzero⟩, ?_⟩
  rintro y ⟨hy_mem, hy_zero⟩
  exact (strictMonoOn_interiorSignFunc_div_alpha hs hc).injOn hy_mem hα_mem
    (by simp [hy_zero, hzero])

/-- Full sign characterization and unique zero `α_star ∈ (0, 2s)` (with `α_star < 1`) of
`interiorSignFunc s c` when `s ∈ (1/2, 1)`, `c > 1`, and `hFunc (c^2) s < 0`. -/
theorem existsUnique_root_interiorSignFunc {s c : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) (hc : 1 < c)
    (hh : hFunc (c ^ 2) s < 0) :
    ∃! α_star, α_star ∈ Ioo (0 : ℝ) (2 * s) ∧ α_star < 1 ∧
      (∀ α ∈ Ioo 0 α_star, interiorSignFunc s c α < 0) ∧
      interiorSignFunc s c α_star = 0 ∧
      (∀ α ∈ Ioo α_star (2 * s), 0 < interiorSignFunc s c α) := by
  obtain ⟨α_star, ⟨hα_mem, hzero⟩, huniq⟩ := existsUnique_zero_interiorSignFunc hs hc hh
  have hmono := strictMonoOn_interiorSignFunc_div_alpha hs hc
  have hlt1 : α_star < 1 := by
    by_contra! hge
    have h1_mem : (1 : ℝ) ∈ Ioo (0 : ℝ) (2 * s) := ⟨zero_lt_one, by linarith [hs.1]⟩
    have h1_pos : 0 < interiorSignFunc s c 1 / 1 := by simpa using interiorSignFunc_one_pos hs hc
    rcases eq_or_lt_of_le hge with rfl | hgt
    · simp [hzero] at h1_pos
    · have := hmono h1_mem hα_mem hgt
      simp [hzero] at this; linarith
  refine ⟨α_star, ⟨hα_mem, hlt1, ?_, hzero, ?_⟩, fun y hy ↦ huniq y ⟨hy.1, hy.2.2.2.1⟩⟩
  · intro α hα
    have hlt := hmono ⟨hα.1, hα.2.trans hα_mem.2⟩ hα_mem hα.2
    dsimp only at hlt
    rw [hzero, zero_div] at hlt
    exact (div_lt_iff₀ hα.1).mp hlt |>.trans_eq (zero_mul α)
  · intro α hα
    have hgt := hmono hα_mem ⟨hα_mem.1.trans hα.1, hα.2⟩ hα.1
    dsimp only at hgt
    rw [hzero, zero_div] at hgt
    exact mul_pos hgt (hα_mem.1.trans hα.1) |>.trans_eq
      (div_mul_cancel₀ _ (hα_mem.1.trans hα.1).ne')

/-- For every `c ∈ (1, √2]`, there exists a critical threshold `s₀ ∈ (1/2, 1)` with
`hFunc (c^2) s₀ = 0` such that for every `s ∈ (s₀, 1)`, the right-hand derivative limit
`(1/2) * hFunc (c^2) s` of `interiorSignFunc s c` at `0⁺` is strictly negative and
`interiorSignFunc s c` admits a unique zero `α_star ∈ (0, 2s)` with `α_star < 1`, negativity on
`(0, α_star)`, and positivity on `(α_star, 2s)`. -/
theorem exists_threshold_root_interiorSignFunc {c : ℝ} (hc : c ∈ Ioc (1 : ℝ) (Real.sqrt 2)) :
    ∃ s₀ ∈ Ioo (1 / 2 : ℝ) 1, hFunc (c ^ 2) s₀ = 0 ∧
      ∀ s ∈ Ioo s₀ 1,
        (1 / 2 : ℝ) * hFunc (c ^ 2) s < 0 ∧
        ∃! α_star, α_star ∈ Ioo (0 : ℝ) (2 * s) ∧ α_star < 1 ∧
          (∀ α ∈ Ioo 0 α_star, interiorSignFunc s c α < 0) ∧
          interiorSignFunc s c α_star = 0 ∧
          (∀ α ∈ Ioo α_star (2 * s), 0 < interiorSignFunc s c α) := by
  have hcsq : c ^ 2 ∈ Ioc (1 : ℝ) 2 := by
    refine ⟨by nlinarith [hc.1], ?_⟩
    have hle : c ^ 2 ≤ (Real.sqrt 2) ^ 2 := pow_le_pow_left₀ (by linarith [hc.1]) hc.2 2
    rwa [Real.sq_sqrt (by norm_num)] at hle
  obtain ⟨s₀, ⟨hs₀_mem, _, hs₀_zero, hs₀_neg⟩, _⟩ := existsUnique_root_hFunc hcsq
  refine ⟨s₀, hs₀_mem, hs₀_zero, fun s hs ↦ ?_⟩
  have hh : hFunc (c ^ 2) s < 0 := hs₀_neg s ⟨hs.1, hs.2.le⟩
  exact ⟨mul_neg_of_pos_of_neg (by norm_num) hh,
    existsUnique_root_interiorSignFunc ⟨hs₀_mem.1.trans hs.1, hs.2⟩ hc.1 hh⟩

/-- Specialization to the canonical parameter `c = √2` and `s ∈ (thresholdS0, 1)`:
`interiorSignFunc s √2` has a unique zero `α_star ∈ (0, 2s)` with `α_star < 1`, is strictly
negative on `(0, α_star)`, and is strictly positive on `(α_star, 2s)`. -/
theorem existsUnique_root_interiorSignFunc_sqrt_two {s : ℝ} (hs : s ∈ Ioo thresholdS0 1) :
    ∃! α_star, α_star ∈ Ioo (0 : ℝ) (2 * s) ∧ α_star < 1 ∧
      (∀ α ∈ Ioo 0 α_star, interiorSignFunc s (Real.sqrt 2) α < 0) ∧
      interiorSignFunc s (Real.sqrt 2) α_star = 0 ∧
      (∀ α ∈ Ioo α_star (2 * s), 0 < interiorSignFunc s (Real.sqrt 2) α) := by
  have hc : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hh : hFunc ((Real.sqrt 2) ^ 2) s < 0 := by
    rw [Real.sq_sqrt (by norm_num)]
    exact hFunc_two_neg ⟨hs.1, hs.2.le⟩
  exact existsUnique_root_interiorSignFunc ⟨thresholdS0_mem_Ioo.1.trans hs.1, hs.2⟩ hc hh

end Papers.arxiv_2310_11111
