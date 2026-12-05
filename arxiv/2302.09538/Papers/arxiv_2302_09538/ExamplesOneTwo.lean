module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeniya Burtseva, Lech Maligranda, "A new
   result on boundedness of the Riesz potential in central Morrey-Orlicz spaces",
   arXiv:2302.09538, https://arxiv.org/abs/2302.09538. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09538.InverseOrlicz
public import Papers.arxiv_2302_09538.PowerCase

import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Examples 1 and 2 of Riesz Potential Boundedness in Central Morrey–Orlicz Spaces

This module formalizes Examples 1 and 2 of Riesz potential boundedness in central Morrey–Orlicz
spaces from Burtseva and Maligranda (`arXiv:2302.09538v1`), proved under standard Lean axioms.

## Main declarations

* **Example 1 profile and Orlicz function**: `example1Inv`, `example1OrliczFun`,
  `inv_example1OrliczFun`, `satisfiesPaperDelta2_youngComplement_example1OrliczFun`,
  `example1OrliczFun_zero_a`, `ofRealYoung_example1OrliczFun_zero_a`, and concavity sharpness
  `example1_not_youngFunction_of_sqrt_lt`.
* **Example 1 compatibility and boundedness**: `example1_conditions`, `example1_bounded`,
  `example1_weak_bounded`, `example1_spanne_peetre`, and `example1_nonvacuity_witness`.
* **Example 2 max-power Orlicz function**: `maxPowerOrliczFun`,
  `maxPowerOrliczFun_apply_of_nonneg`, `inv_maxPowerOrliczFun_of_nonneg`, and
  `satisfiesPaperDelta2_youngComplement_maxPowerOrliczFun`.
* **Example 2 compatibility, separation, and boundedness**: `example2_paramHyp`,
  `example2_condPhi14`, `example2_condOrlicz15_2`, `example2_not_condOrlicz15`,
  `example2_bounded`, `example2_weak_bounded`, and `example2_nonvacuity_witness`.

## Source correspondence

Corresponds to `main.tex`, Section 2, Examples 1 and 2
(`\label{ex1}` and `\label{ex2}`, lines 531–566).

## Formalization Notes

None in this module.
-/

public noncomputable section

namespace Papers.arxiv_2302_09538

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal NNReal

section Example1

/-- Inverse profile `Φ⁻¹(u)` equal to `0` on `(-∞, 0]`, `u ^ (1 / p)` on `[0, 1]`, and
`u ^ (1 / p) * (1 + log u) ^ (-a)` on `[1, ∞)`. -/
def example1Inv (p a u : ℝ) : ℝ := piecewiseLogPowerInv (1 / p) 1 0 (1 / p) a u

/-- Function-level definitional formula for `example1Inv`. -/
theorem example1Inv_def (p a : ℝ) :
    example1Inv p a = piecewiseLogPowerInv (1 / p) 1 0 (1 / p) a := by rfl

/-- Pointwise definitional formula for `example1Inv`. -/
@[grind =] theorem example1Inv_apply (p a u : ℝ) :
    example1Inv p a u = piecewiseLogPowerInv (1 / p) 1 0 (1 / p) a u := by rfl

/-- On `(-∞, 0]`, `example1Inv p a` vanishes. -/
theorem example1Inv_of_nonpos {p a u : ℝ} (hu : u ≤ 0) : example1Inv p a u = 0 := by
  rw [example1Inv_apply]; exact piecewiseLogPowerInv_of_nonpos (1 / p) 1 0 (1 / p) a hu

/-- At `0`, `example1Inv p a` evaluates to `0`. -/
@[simp, grind =] theorem example1Inv_zero (p a : ℝ) : example1Inv p a 0 = 0 :=
  example1Inv_of_nonpos le_rfl

/-- At `1`, `example1Inv p a` evaluates to `1`. -/
@[simp, grind =] theorem example1Inv_one (p a : ℝ) : example1Inv p a 1 = 1 := by
  rw [example1Inv_apply]; exact piecewiseLogPowerInv_one (1 / p) 1 0 (1 / p) a

/-- On `[0, 1]`, `example1Inv p a u` equals `u ^ (1 / p)` whenever `0 < p`. -/
theorem example1Inv_of_Icc {p a u : ℝ} (hp : 0 < p) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    example1Inv p a u = u ^ (1 / p) := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [example1Inv_zero, Real.zero_rpow (one_div_pos.2 hp).ne']
  · rw [example1Inv_apply, piecewiseLogPowerInv_of_Ioc (1 / p) 1 0 (1 / p) a hu0 hu.2,
      Real.rpow_zero, mul_one]

/-- On `[1, ∞)`, `example1Inv p a u` equals `u ^ (1 / p) * (1 + log u) ^ (-a)`. -/
theorem example1Inv_of_ge_one {p a u : ℝ} (hu : 1 ≤ u) :
    example1Inv p a u = u ^ (1 / p) * (1 + Real.log u) ^ (-a) := by
  rw [example1Inv_apply]; exact piecewiseLogPowerInv_of_ge_one (1 / p) 1 0 (1 / p) a hu

/-- Pointwise power domination `example1Inv p a u ≤ u ^ (1 / p)` for `0 < p`, `0 ≤ a`, `0 ≤ u`. -/
theorem example1Inv_le_rpow {p a u : ℝ} (hp : 0 < p) (ha0 : 0 ≤ a) (hu : 0 ≤ u) :
    example1Inv p a u ≤ u ^ (1 / p) := by
  rcases le_or_gt u 1 with hu1 | hu1
  · exact (example1Inv_of_Icc hp ⟨hu, hu1⟩).le
  · rw [example1Inv_of_ge_one hu1.le]
    have hlog : 1 ≤ 1 + Real.log u := by linarith [Real.log_pos hu1]
    have hpow : (1 + Real.log u) ^ (-a) ≤ 1 := by
      rw [Real.rpow_neg (zero_le_one.trans hlog)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlog ha0)
    exact mul_le_of_le_one_right (Real.rpow_nonneg hu (1 / p)) hpow

/-- For `a = 0` and `0 < p`, `example1Inv p 0 u = u ^ (1 / p)` for all `u ≥ 0`. -/
theorem example1Inv_zero_a {p u : ℝ} (hp : 0 < p) (hu : 0 ≤ u) :
    example1Inv p 0 u = u ^ (1 / p) := by
  rcases le_or_gt u 1 with hu1 | hu1
  · exact example1Inv_of_Icc hp ⟨hu, hu1⟩
  · rw [example1Inv_of_ge_one hu1.le, neg_zero, Real.rpow_zero, mul_one]

/-- Strict positivity of the concavity threshold `√(1 - 1 / p) - (1 - 1 / p)` for `1 < p`. -/
theorem sqrt_sub_pos_of_one_lt {p : ℝ} (hp : 1 < p) :
    0 < Real.sqrt (1 - 1 / p) - (1 - 1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hr_pos : 0 < 1 - 1 / p := sub_pos.2 ((div_lt_one hp0).2 hp)
  have hr_lt1 : 1 - 1 / p < 1 := sub_lt_self 1 (one_div_pos.2 hp0)
  linarith [(Real.lt_sqrt hr_pos.le).2 (by nlinarith : (1 - 1 / p) ^ 2 < 1 - 1 / p)]

/-- Bundled finite-valued Orlicz function whose monotone inverse is `example1Inv p a`, constructed
for `1 < p` and `0 ≤ a ≤ √(1 - 1 / p) - (1 - 1 / p)`. -/
def example1OrliczFun {p a : ℝ} (hp : 1 < p) (ha0 : 0 ≤ a)
    (ha : a ≤ Real.sqrt (1 - 1 / p) - (1 - 1 / p)) : MusielakOrliczSeq.OrliczFun :=
  piecewiseLogPowerOrliczFun (r₁ := 1 / p) (c := 1) (a := 0) (r₂ := 1 / p) (b := a)
    (one_div_pos.2 (zero_lt_one.trans hp)) ((div_lt_one (zero_lt_one.trans hp)).2 hp)
    le_rfl le_rfl (by rw [mul_zero]; positivity)
    (one_div_pos.2 (zero_lt_one.trans hp)) ((div_lt_one (zero_lt_one.trans hp)).2 hp)
    ha0 ha (by linarith)

/-- Definitional unfolding of `example1OrliczFun` in terms of `piecewiseLogPowerOrliczFun`. -/
theorem example1OrliczFun_def {p a : ℝ} (hp : 1 < p) (ha0 : 0 ≤ a)
    (ha : a ≤ Real.sqrt (1 - 1 / p) - (1 - 1 / p)) :
    example1OrliczFun hp ha0 ha =
      piecewiseLogPowerOrliczFun (r₁ := 1 / p) (c := 1) (a := 0) (r₂ := 1 / p) (b := a)
        (one_div_pos.2 (zero_lt_one.trans hp)) ((div_lt_one (zero_lt_one.trans hp)).2 hp)
        le_rfl le_rfl (by rw [mul_zero]; positivity)
        (one_div_pos.2 (zero_lt_one.trans hp)) ((div_lt_one (zero_lt_one.trans hp)).2 hp)
        ha0 ha (by linarith) := by rfl

/-- The monotone inverse of `example1OrliczFun hp ha0 ha` equals `example1Inv p a` on `ℝ`. -/
@[simp, grind =] theorem inv_example1OrliczFun {p a : ℝ} (hp : 1 < p) (ha0 : 0 ≤ a)
    (ha : a ≤ Real.sqrt (1 - 1 / p) - (1 - 1 / p)) (u : ℝ) :
    (example1OrliczFun hp ha0 ha).inv u = example1Inv p a u := by
  rw [example1OrliczFun_def, example1Inv_apply]
  exact inv_piecewiseLogPowerOrliczFun _ _ _ _ _ _ _ _ _ _ u

/-- Evaluating `example1OrliczFun` at `example1Inv p a u` recovers `u` for all `u ≥ 0`. -/
@[simp] theorem example1OrliczFun_apply_inv {p a : ℝ} (hp : 1 < p) (ha0 : 0 ≤ a)
    (ha : a ≤ Real.sqrt (1 - 1 / p) - (1 - 1 / p)) {u : ℝ} (hu : 0 ≤ u) :
    example1OrliczFun hp ha0 ha (example1Inv p a u) = u := by
  rw [example1OrliczFun_def, example1Inv_apply]
  exact piecewiseLogPowerOrliczFun_apply_inv _ _ _ _ _ _ _ _ _ _ hu

/-- The Young complement of `ofRealYoung (example1OrliczFun hp ha0 ha)` satisfies the global `Δ₂`
condition `SatisfiesPaperDelta2`. -/
theorem satisfiesPaperDelta2_youngComplement_example1OrliczFun {p a : ℝ} (hp : 1 < p)
    (ha0 : 0 ≤ a) (ha : a ≤ Real.sqrt (1 - 1 / p) - (1 - 1 / p)) :
    SatisfiesPaperDelta2 (youngComplement (ofRealYoung (example1OrliczFun hp ha0 ha))) := by
  rw [example1OrliczFun_def]
  exact satisfiesPaperDelta2_youngComplement_piecewiseLogPowerOrliczFun _ _ _ _ _ _ _ _ _ _ le_rfl

/-- At `a = 0`, `example1OrliczFun` agrees with the power Orlicz function `u ↦ u ^ p` on `[0, ∞)`.
-/
theorem example1OrliczFun_zero_a {p : ℝ} (hp : 1 < p)
    (ha : (0 : ℝ) ≤ Real.sqrt (1 - 1 / p) - (1 - 1 / p)) {t : ℝ} (ht : 0 ≤ t) :
    example1OrliczFun hp le_rfl ha t = MusielakOrliczSeq.OrliczFun.power p hp.le t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hinv : example1Inv p 0 (t ^ p) = t := by
    rw [example1Inv_zero_a hp0 (Real.rpow_nonneg ht p), ← Real.rpow_mul ht,
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  calc example1OrliczFun hp le_rfl ha t
      = example1OrliczFun hp le_rfl ha (example1Inv p 0 (t ^ p)) := by rw [hinv]
    _ = t ^ p := example1OrliczFun_apply_inv hp le_rfl ha (Real.rpow_nonneg ht p)
    _ = MusielakOrliczSeq.OrliczFun.power p hp.le t :=
        (MusielakOrliczSeq.OrliczFun.power_apply p hp.le t).symm

/-- At `a = 0`, lifting `example1OrliczFun` via `ofRealYoung` recovers `powerYoung p`. -/
@[simp] theorem ofRealYoung_example1OrliczFun_zero_a {p : ℝ} (hp : 1 < p)
    (ha : (0 : ℝ) ≤ Real.sqrt (1 - 1 / p) - (1 - 1 / p)) :
    ofRealYoung (example1OrliczFun hp le_rfl ha) = powerYoung p := by
  rw [← ofRealYoung_power p hp.le]; ext t
  simp only [ofRealYoung_apply, example1OrliczFun_zero_a hp ha t.coe_nonneg]

/-- Sharpness of the concavity threshold: whenever `1 < p` and
`√(1 - 1 / p) - (1 - 1 / p) < a`, no Young function `Φ₀` can have generalized inverse agreeing
with `example1Inv p a` on `(0, ∞)`. -/
theorem example1_not_youngFunction_of_sqrt_lt {p a : ℝ} (hp : 1 < p)
    (ha : Real.sqrt (1 - 1 / p) - (1 - 1 / p) < a) :
    ¬ ∃ Φ₀ : ℝ≥0 → ℝ≥0∞, IsYoungFunction Φ₀ ∧
      ∀ u : ℝ, 0 < u → youngInv Φ₀ (ENNReal.ofReal u) = ENNReal.ofReal (example1Inv p a u) := by
  rintro ⟨Φ₀, hΦ₀, hinv⟩
  exact not_concaveOn_Ioi_zero_of_eqOn_Ici_one_rpow_log_neg
    ((div_lt_one (zero_lt_one.trans hp)).2 hp) ha
    (fun _ hu ↦ example1Inv_of_ge_one hu) (concaveOn_Ioi_of_youngInv_eq hΦ₀ hinv)

private lemma param_bounds_of_sobolev_scaling {n α lam mu p q : ℝ}
    (hα : 0 < α) (hαn : α < n) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hp : 1 < p) (hp_top : p < n * (1 - lam) / α) (hq : 1 < q)
    (hpq : 1 / q = 1 / p - α / n) (hrel : lam / p = mu / q) :
    p < q ∧ mu < 1 ∧ Theorem1ParamHyp lam mu := by
  have hn0 : 0 < n := hα.trans hαn
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := zero_lt_one.trans hq
  have hp_lt_q : p < q := (one_div_lt_one_div hq0 hp0).1 (by linarith [div_pos hα hn0])
  have hα_lt : α / n < (1 - lam) / p := by
    rw [div_lt_div_iff₀ hn0 hp0]; linarith [(lt_div_iff₀ hα).1 hp_top]
  have hmu1 : mu < 1 := by
    have hdiv_pos : 0 < (1 - mu) / q := by
      rw [sub_div, ← hrel, hpq]; rw [sub_div] at hα_lt; linarith
    exact sub_pos.1 ((div_pos_iff.1 hdiv_pos).elim (fun h ↦ h.1)
      (fun h ↦ absurd hq0 (not_lt.2 h.2.le)))
  refine ⟨hp_lt_q, hmu1, (theorem1ParamHyp_iff lam mu).2 ?_⟩
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · rw [zero_div] at hrel
    exact Or.inr ⟨rfl, ((div_eq_zero_iff.1 hrel.symm).resolve_right hq0.ne').symm.le, hmu1⟩
  · have hmu_pos : 0 < mu := (div_pos_iff.1 (hrel ▸ div_pos hlam_pos hp0)).elim
      (fun h ↦ h.1) (fun h ↦ absurd hq0 (not_lt.2 h.2.le))
    refine Or.inl ⟨hlam_pos, hlam1, hmu_pos, hmu1, fun heq ↦ ?_⟩
    subst heq
    exact hp_lt_q.ne
      (mul_left_cancel₀ hlam_pos.ne' ((div_eq_div_iff hp0.ne' hq0.ne').1 hrel).symm)

/-- Verification of `p < q`, `Theorem1ParamHyp λ μ`, and integral compatibility conditions
`CondPhi14`, `CondOrlicz15_2`, and `CondOrlicz15` for `example1OrliczFun` and
`OrliczFun.power q` under `1 / q = 1 / p - α / n` and `λ / p = μ / q`. -/
theorem example1_conditions {n : ℕ} {α lam mu p q a : ℝ}
    (hα : 0 < α) (hαn : α < (n : ℝ)) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hp : 1 < p) (hp_top : p < (n : ℝ) * (1 - lam) / α) (hq : 1 < q)
    (ha0 : 0 ≤ a) (ha : a ≤ Real.sqrt (1 - 1 / p) - (1 - 1 / p))
    (hpq : 1 / q = 1 / p - α / n) (hrel : lam / p = mu / q) :
    p < q ∧ Theorem1ParamHyp lam mu ∧
      (∃ C₁ : ℝ, CondPhi14 n α lam mu C₁ (example1OrliczFun hp ha0 ha)
        (MusielakOrliczSeq.OrliczFun.power q hq.le)) ∧
      (∃ C₂ : ℝ, CondOrlicz15_2 n α lam mu C₂ (example1OrliczFun hp ha0 ha)
        (MusielakOrliczSeq.OrliczFun.power q hq.le)) ∧
      (∃ C₄ : ℝ, CondOrlicz15 n α lam mu C₄ (example1OrliczFun hp ha0 ha)
        (MusielakOrliczSeq.OrliczFun.power q hq.le)) := by
  have hn : 0 < n := Nat.cast_pos.1 (hα.trans hαn); have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨hp_lt_q, hmu1, hparam⟩ :=
    param_bounds_of_sobolev_scaling hα hαn hlam0 hlam1 hp hp_top hq hpq hrel
  have hrel_tail : α / n + (lam - 1) / p = (mu - 1) / q := by rw [sub_div, sub_div]; linarith
  obtain ⟨C₁, hC₁_pow⟩ := (condPhi14_power_iff hn hα hmu1 hp hq).2 ⟨hp_top, hrel_tail⟩
  obtain ⟨C₄, hC₄_pow⟩ := (condOrlicz15_power_iff (n := n) hp hq).2 ⟨hpq, hrel⟩
  have hC₁ : CondPhi14 n α lam mu C₁ (example1OrliczFun hp ha0 ha)
      (MusielakOrliczSeq.OrliczFun.power q hq.le) := by
    refine ⟨hC₁_pow.1, fun u hu ↦ (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_).trans
      (hC₁_pow.2 u hu)⟩
    have ht0 : 0 < t := hu.trans ht
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht0.le _))
    rw [inv_example1OrliczFun,
      MusielakOrliczSeq.OrliczFun.inv_power p hp.le (Real.rpow_nonneg ht0.le _)]
    exact example1Inv_le_rpow hp0 ha0 (Real.rpow_nonneg ht0.le _)
  have hC₄ : CondOrlicz15 n α lam mu C₄ (example1OrliczFun hp ha0 ha)
      (MusielakOrliczSeq.OrliczFun.power q hq.le) := by
    intro u r hu hr
    refine (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_).trans (hC₄_pow u r hu hr)
    have ht0 : 0 < t := hu.trans ht
    have hy_nn : 0 ≤ r ^ lam / t := div_nonneg (Real.rpow_nonneg hr.le _) ht0.le
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht0.le _))
    rw [inv_example1OrliczFun, MusielakOrliczSeq.OrliczFun.inv_power p hp.le hy_nn]
    exact example1Inv_le_rpow hp0 ha0 hy_nn
  exact ⟨hp_lt_q, hparam, ⟨C₁, hC₁⟩, ⟨_, condOrlicz15_imp_condOrlicz15_2_max hα hC₄⟩, ⟨C₄, hC₄⟩⟩

/-- Strong boundedness of `rieszPotentialReal α` from
`MemCentralMorreyOrlicz (ofRealYoung (example1OrliczFun hp ha0 ha)) λ` to
`MemCentralMorreyOrlicz (ofRealYoung (OrliczFun.power q hq.le)) μ` under `0 < α < n`,
`0 ≤ λ < 1`, `1 < p < n * (1 - λ) / α`, `1 < q`, `0 ≤ a ≤ √(1 - 1 / p) - (1 - 1 / p)`,
`1 / q = 1 / p - α / n`, and `λ / p = μ / q`. -/
theorem example1_bounded {n : ℕ} {α lam mu p q a : ℝ}
    (hα : 0 < α) (hαn : α < (n : ℝ)) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hp : 1 < p) (hp_top : p < (n : ℝ) * (1 - lam) / α) (hq : 1 < q)
    (ha0 : 0 ≤ a) (ha : a ≤ Real.sqrt (1 - 1 / p) - (1 - 1 / p))
    (hpq : 1 / q = 1 / p - α / n) (hrel : lam / p = mu / q) :
    ∃ C₃ : ℝ≥0, 1 ≤ C₃ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung (example1OrliczFun hp ha0 ha)) lam f →
        MemCentralMorreyOrlicz (ofRealYoung (MusielakOrliczSeq.OrliczFun.power q hq.le)) mu
          (rieszPotentialReal α f) ∧
          centralMorreyOrliczENorm (ofRealYoung (MusielakOrliczSeq.OrliczFun.power q hq.le)) mu
            (rieszPotentialReal α f) ≤
              (C₃ : ℝ≥0∞) * centralMorreyOrliczENorm
                (ofRealYoung (example1OrliczFun hp ha0 ha)) lam f := by
  obtain ⟨_, hparam, ⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩, _⟩ :=
    example1_conditions hα hαn hlam0 hlam1 hp hp_top hq ha0 ha hpq hrel
  exact theorem1_i hα hαn hparam hC₁ hC₂
    (satisfiesPaperDelta2_youngComplement_example1OrliczFun hp ha0 ha)

/-- Weak boundedness of `rieszPotentialReal α` from
`MemCentralMorreyOrlicz (ofRealYoung (example1OrliczFun hp ha0 ha)) λ` to
`MemWeakCentralMorreyOrlicz (ofRealYoung (OrliczFun.power q hq.le)) μ`. -/
theorem example1_weak_bounded {n : ℕ} {α lam mu p q a : ℝ}
    (hα : 0 < α) (hαn : α < (n : ℝ)) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hp : 1 < p) (hp_top : p < (n : ℝ) * (1 - lam) / α) (hq : 1 < q)
    (ha0 : 0 ≤ a) (ha : a ≤ Real.sqrt (1 - 1 / p) - (1 - 1 / p))
    (hpq : 1 / q = 1 / p - α / n) (hrel : lam / p = mu / q) :
    ∃ c₃ : ℝ≥0, 1 ≤ c₃ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung (example1OrliczFun hp ha0 ha)) lam f →
        MemWeakCentralMorreyOrlicz (ofRealYoung (MusielakOrliczSeq.OrliczFun.power q hq.le)) mu
          (rieszPotentialReal α f) ∧
          weakCentralMorreyOrliczENorm (ofRealYoung (MusielakOrliczSeq.OrliczFun.power q hq.le))
            mu (rieszPotentialReal α f) ≤
              (c₃ : ℝ≥0∞) * centralMorreyOrliczENorm
                (ofRealYoung (example1OrliczFun hp ha0 ha)) lam f := by
  obtain ⟨_, hparam, ⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩, _⟩ :=
    example1_conditions hα hαn hlam0 hlam1 hp hp_top hq ha0 ha hpq hrel
  exact theorem1_ii hα hαn hparam hC₁ hC₂

/-- Spanne–Peetre boundedness `M^{p, λ}(0) → M^{q, μ}(0)` recovered as the `a = 0` specialization
of `example1_bounded` without needing an explicit `μ < 1` hypothesis. -/
theorem example1_spanne_peetre {n : ℕ} {α lam mu p q : ℝ}
    (hα : 0 < α) (hαn : α < (n : ℝ)) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hp : 1 < p) (hp_top : p < (n : ℝ) * (1 - lam) / α) (hq : 1 < q)
    (hpq : 1 / q = 1 / p - α / n) (hrel : lam / p = mu / q) :
    ∃ C₃ : ℝ≥0, 1 ≤ C₃ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (powerYoung p) lam f →
        MemCentralMorreyOrlicz (powerYoung q) mu (rieszPotentialReal α f) ∧
          centralMorreyOrliczENorm (powerYoung q) mu (rieszPotentialReal α f) ≤
            (C₃ : ℝ≥0∞) * centralMorreyOrliczENorm (powerYoung p) lam f := by
  have ha : (0 : ℝ) ≤ Real.sqrt (1 - 1 / p) - (1 - 1 / p) := (sqrt_sub_pos_of_one_lt hp).le
  obtain ⟨C₃, hC₃, hbd⟩ := example1_bounded hα hαn hlam0 hlam1 hp hp_top hq le_rfl ha hpq hrel
  refine ⟨C₃, hC₃, fun f hf ↦ ?_⟩
  rw [← ofRealYoung_example1OrliczFun_zero_a hp ha] at hf
  rw [← ofRealYoung_power q hq.le, ← ofRealYoung_example1OrliczFun_zero_a hp ha]
  exact hbd f hf

/-- Concrete non-vacuity witness at `n = 4`, `α = 1`, `λ = 1 / 3`, `μ = 1 / 2`, `p = 4 / 3`,
`q = 2`, and strictly positive logarithmic exponent `a = 1 / 8`, verifying all hypotheses,
compatibility conditions, complementary `Δ₂`, and strong boundedness of `rieszPotentialReal 1`. -/
theorem example1_nonvacuity_witness :
    let hp : (1 : ℝ) < 4 / 3 := by norm_num
    let hq : (1 : ℝ) < 2 := by norm_num
    let ha0 : (0 : ℝ) ≤ 1 / 8 := by norm_num
    let ha : (1 / 8 : ℝ) ≤ Real.sqrt (1 - 1 / (4 / 3)) - (1 - 1 / (4 / 3)) := by
      rw [show (1 : ℝ) - 1 / (4 / 3) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    let Φ := example1OrliczFun hp ha0 ha
    let Ψ := MusielakOrliczSeq.OrliczFun.power 2 hq.le
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < (4 : ℕ)) ∧ ((0 : ℝ) ≤ 1 / 3 ∧ (1 / 3 : ℝ) < 1) ∧
      ((4 / 3 : ℝ) < (4 : ℕ) * (1 - 1 / 3) / 1 ∧ (4 / 3 : ℝ) < 2) ∧
      ((0 : ℝ) < 1 / 8 ∧ (1 : ℝ) / 2 = 1 / (4 / 3) - 1 / (4 : ℕ) ∧
        (1 / 3 : ℝ) / (4 / 3) = (1 / 2) / 2) ∧
      Theorem1ParamHyp (1 / 3) (1 / 2) ∧ SatisfiesPaperDelta2 (youngComplement (ofRealYoung Φ)) ∧
      (∃ C₁ : ℝ, CondPhi14 4 1 (1 / 3) (1 / 2) C₁ Φ Ψ) ∧
      (∃ C₂ : ℝ, CondOrlicz15_2 4 1 (1 / 3) (1 / 2) C₂ Φ Ψ) ∧
      (∃ C₄ : ℝ, CondOrlicz15 4 1 (1 / 3) (1 / 2) C₄ Φ Ψ) ∧
      (∃ C₃ : ℝ≥0, 1 ≤ C₃ ∧ ∀ f : EuclideanSpace ℝ (Fin 4) → ℝ,
        MemCentralMorreyOrlicz (ofRealYoung Φ) (1 / 3) f →
          MemCentralMorreyOrlicz (ofRealYoung Ψ) (1 / 2) (rieszPotentialReal 1 f) ∧
            centralMorreyOrliczENorm (ofRealYoung Ψ) (1 / 2) (rieszPotentialReal 1 f) ≤
              (C₃ : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) (1 / 3) f) := by
  dsimp only
  have hp : (1 : ℝ) < 4 / 3 := by norm_num
  have hq : (1 : ℝ) < 2 := by norm_num
  have ha0 : (0 : ℝ) ≤ 1 / 8 := by norm_num
  have ha : (1 / 8 : ℝ) ≤ Real.sqrt (1 - 1 / (4 / 3)) - (1 - 1 / (4 / 3)) := by
    rw [show (1 : ℝ) - 1 / (4 / 3) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  obtain ⟨hpq_lt, hparam, hC₁, hC₂, hC₄⟩ := example1_conditions (n := 4) (α := 1)
    (lam := 1 / 3) (mu := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hp (by norm_num) hq ha0 ha (by norm_num) (by norm_num)
  have hbd := example1_bounded (n := 4) (α := 1) (lam := 1 / 3) (mu := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp (by norm_num) hq ha0 ha
    (by norm_num) (by norm_num)
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, hpq_lt⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩, hparam,
    satisfiesPaperDelta2_youngComplement_example1OrliczFun hp ha0 ha, hC₁, hC₂, hC₄, hbd⟩

end Example1

section Example2

/-- Bundled Orlicz function `Φ(u) = max(u ^ p₁, u ^ p₂)` on `[0, ∞)` (vanishing on `(-∞, 0]`) for
`1 ≤ p₁ ≤ p₂`. -/
def maxPowerOrliczFun {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) :
    MusielakOrliczSeq.OrliczFun where
  toFun t := if t ≤ 0 then 0 else max (t ^ p₁) (t ^ p₂)
  continuousOn' :=
    ((MusielakOrliczSeq.OrliczFun.power p₁ hp₁).continuousOn.sup
      (MusielakOrliczSeq.OrliczFun.power p₂ (hp₁.trans hp₁₂)).continuousOn).congr fun t ht ↦ by
        rcases eq_or_lt_of_le ht with rfl | ht0
        · simp
        · simp [not_le.2 ht0]
  convexOn' := by
    have hp₂ : 1 ≤ p₂ := hp₁.trans hp₁₂
    have hsup := (MusielakOrliczSeq.OrliczFun.power p₁ hp₁).convexOn.sup
      (MusielakOrliczSeq.OrliczFun.power p₂ hp₂).convexOn
    have heq : ∀ t : ℝ, 0 ≤ t → (if t ≤ 0 then 0 else max (t ^ p₁) (t ^ p₂)) =
        max (MusielakOrliczSeq.OrliczFun.power p₁ hp₁ t)
          (MusielakOrliczSeq.OrliczFun.power p₂ hp₂ t) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht0
      · simp
      · simp [not_le.2 ht0]
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hcomb := hsup.2 hx hy ha hb hab
    simp only [Pi.sup_apply, smul_eq_mul] at hcomb ⊢
    rwa [heq x hx, heq y hy,
      heq (a * x + b * y) (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))]
  map_zero' := by simp
  pos_of_pos' ht := by simp [not_le.2 ht, Real.rpow_pos_of_pos ht p₁]

/-- Function-level definitional formula for `maxPowerOrliczFun`. -/
theorem maxPowerOrliczFun_def {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) :
    ⇑(maxPowerOrliczFun hp₁ hp₁₂) =
      fun u : ℝ ↦ if u ≤ 0 then 0 else max (u ^ p₁) (u ^ p₂) := by rfl

/-- On `[0, ∞)`, `maxPowerOrliczFun hp₁ hp₁₂ u` equals `max (u ^ p₁) (u ^ p₂)`. -/
@[simp, grind =] theorem maxPowerOrliczFun_apply_of_nonneg {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁)
    (hp₁₂ : p₁ ≤ p₂) {u : ℝ} (hu : 0 ≤ u) :
    maxPowerOrliczFun hp₁ hp₁₂ u = max (u ^ p₁) (u ^ p₂) := by
  have hp₁0 : 0 < p₁ := zero_lt_one.trans_le hp₁; have hp₂0 : 0 < p₂ := hp₁0.trans_le hp₁₂
  rcases eq_or_lt_of_le hu with rfl | hu0
  · rw [(maxPowerOrliczFun hp₁ hp₁₂).map_zero, Real.zero_rpow hp₁0.ne',
      Real.zero_rpow hp₂0.ne', max_self]
  · exact ite_eq_right_iff.2 fun h ↦ (hu0.not_ge h).elim

/-- On `(-∞, 0]`, `maxPowerOrliczFun hp₁ hp₁₂` vanishes. -/
theorem maxPowerOrliczFun_of_nonpos {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₂)
    {u : ℝ} (hu : u ≤ 0) : maxPowerOrliczFun hp₁ hp₁₂ u = 0 :=
  ite_eq_left_iff.2 fun h ↦ (h hu).elim

/-- On `[0, 1]`, `maxPowerOrliczFun hp₁ hp₁₂ u` equals `u ^ p₁`. -/
theorem maxPowerOrliczFun_of_Icc {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₂)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : maxPowerOrliczFun hp₁ hp₁₂ u = u ^ p₁ := by
  rw [maxPowerOrliczFun_apply_of_nonneg hp₁ hp₁₂ hu.1]
  have hp₁0 : 0 < p₁ := zero_lt_one.trans_le hp₁; have hp₂0 : 0 < p₂ := hp₁0.trans_le hp₁₂
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [Real.zero_rpow hp₁0.ne', Real.zero_rpow hp₂0.ne', max_self]
  · exact max_eq_left (Real.rpow_le_rpow_of_exponent_ge hu0 hu.2 hp₁₂)

/-- On `[1, ∞)`, `maxPowerOrliczFun hp₁ hp₁₂ u` equals `u ^ p₂`. -/
theorem maxPowerOrliczFun_of_ge_one {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₂)
    {u : ℝ} (hu : 1 ≤ u) : maxPowerOrliczFun hp₁ hp₁₂ u = u ^ p₂ := by
  rw [maxPowerOrliczFun_apply_of_nonneg hp₁ hp₁₂ (zero_le_one.trans hu)]
  exact max_eq_right (Real.rpow_le_rpow_of_exponent_le hu hp₁₂)

/-- On `[0, 1]`, `(maxPowerOrliczFun hp₁ hp₁₂).inv y` equals `y ^ (1 / p₁)`. -/
theorem inv_maxPowerOrliczFun_of_Icc {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₂)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (maxPowerOrliczFun hp₁ hp₁₂).inv y = y ^ (1 / p₁) := by
  have hp₁0 : 0 < p₁ := zero_lt_one.trans_le hp₁
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · rw [MusielakOrliczSeq.OrliczFun.inv_zero, Real.zero_rpow (one_div_pos.2 hp₁0).ne']
  · have hu_mem : y ^ (1 / p₁) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg hy.1 _, Real.rpow_le_one hy.1 hy.2 (one_div_nonneg.2 hp₁0.le)⟩
    have happ : maxPowerOrliczFun hp₁ hp₁₂ (y ^ (1 / p₁)) = y := by
      rw [maxPowerOrliczFun_of_Icc hp₁ hp₁₂ hu_mem, ← Real.rpow_mul hy.1,
        one_div_mul_cancel hp₁0.ne', Real.rpow_one]
    exact (congrArg (maxPowerOrliczFun hp₁ hp₁₂).inv happ).symm.trans
      ((maxPowerOrliczFun hp₁ hp₁₂).inv_apply hu_mem.1)

/-- On `[1, ∞)`, `(maxPowerOrliczFun hp₁ hp₁₂).inv y` equals `y ^ (1 / p₂)`. -/
theorem inv_maxPowerOrliczFun_of_ge_one {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₂)
    {y : ℝ} (hy : 1 ≤ y) : (maxPowerOrliczFun hp₁ hp₁₂).inv y = y ^ (1 / p₂) := by
  have hp₂0 : 0 < p₂ := (zero_lt_one.trans_le hp₁).trans_le hp₁₂
  have hu_ge1 : 1 ≤ y ^ (1 / p₂) := Real.one_le_rpow hy (one_div_nonneg.2 hp₂0.le)
  have happ : maxPowerOrliczFun hp₁ hp₁₂ (y ^ (1 / p₂)) = y := by
    rw [maxPowerOrliczFun_of_ge_one hp₁ hp₁₂ hu_ge1, ← Real.rpow_mul (zero_le_one.trans hy),
      one_div_mul_cancel hp₂0.ne', Real.rpow_one]
  exact (congrArg (maxPowerOrliczFun hp₁ hp₁₂).inv happ).symm.trans
    ((maxPowerOrliczFun hp₁ hp₁₂).inv_apply (zero_le_one.trans hu_ge1))

/-- On `[0, ∞)`, `(maxPowerOrliczFun hp₁ hp₁₂).inv y = min (y ^ (1 / p₁)) (y ^ (1 / p₂))`. -/
@[simp, grind =] theorem inv_maxPowerOrliczFun_of_nonneg {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁)
    (hp₁₂ : p₁ ≤ p₂) {y : ℝ} (hy : 0 ≤ y) :
    (maxPowerOrliczFun hp₁ hp₁₂).inv y = min (y ^ (1 / p₁)) (y ^ (1 / p₂)) := by
  have hp₁0 : 0 < p₁ := zero_lt_one.trans_le hp₁; have hp₂0 : 0 < p₂ := hp₁0.trans_le hp₁₂
  have hexp : 1 / p₂ ≤ 1 / p₁ := one_div_le_one_div_of_le hp₁0 hp₁₂
  rcases eq_or_lt_of_le hy with rfl | hy0
  · rw [MusielakOrliczSeq.OrliczFun.inv_zero, Real.zero_rpow (one_div_pos.2 hp₁0).ne',
      Real.zero_rpow (one_div_pos.2 hp₂0).ne', min_self]
  · rcases le_or_gt y 1 with hy1 | hy1
    · rw [inv_maxPowerOrliczFun_of_Icc hp₁ hp₁₂ ⟨hy, hy1⟩,
        min_eq_left (Real.rpow_le_rpow_of_exponent_ge hy0 hy1 hexp)]
    · rw [inv_maxPowerOrliczFun_of_ge_one hp₁ hp₁₂ hy1.le,
        min_eq_right (Real.rpow_le_rpow_of_exponent_le hy1.le hexp)]

private lemma inv_maxPowerOrliczFun_le_left {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₂)
    {y : ℝ} (hy : 0 ≤ y) : (maxPowerOrliczFun hp₁ hp₁₂).inv y ≤ y ^ (1 / p₁) := by
  rw [inv_maxPowerOrliczFun_of_nonneg hp₁ hp₁₂ hy]; exact min_le_left _ _

private lemma inv_maxPowerOrliczFun_le_right {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₂)
    {y : ℝ} (hy : 0 ≤ y) : (maxPowerOrliczFun hp₁ hp₁₂).inv y ≤ y ^ (1 / p₂) := by
  rw [inv_maxPowerOrliczFun_of_nonneg hp₁ hp₁₂ hy]; exact min_le_right _ _

/-- For `1 < p₁ ≤ p₂`, the Young complement of `ofRealYoung (maxPowerOrliczFun hp₁.le hp₁₂)`
satisfies `SatisfiesPaperDelta2`. -/
theorem satisfiesPaperDelta2_youngComplement_maxPowerOrliczFun {p₁ p₂ : ℝ}
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ ≤ p₂) :
    SatisfiesPaperDelta2 (youngComplement (ofRealYoung (maxPowerOrliczFun hp₁.le hp₁₂))) := by
  have hexp : 1 / p₂ ≤ 1 / p₁ := one_div_le_one_div_of_le (zero_lt_one.trans hp₁) hp₁₂
  refine satisfiesPaperDelta2_youngComplement_of_inv_mul_rpow_le _ hp₁ fun k y hk hy ↦ ?_
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  rw [inv_maxPowerOrliczFun_of_nonneg hp₁.le hp₁₂ (mul_nonneg hk0 hy),
    inv_maxPowerOrliczFun_of_nonneg hp₁.le hp₁₂ hy, Real.mul_rpow hk0 hy, Real.mul_rpow hk0 hy,
    mul_min_of_nonneg _ _ (Real.rpow_nonneg hk0 (1 / p₁))]
  exact min_le_min_left _ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hk hexp) (Real.rpow_nonneg hy _))

/-- Parameter bounds `0 < λ < μ < 1` and `Theorem1ParamHyp λ μ` deduced from `0 < α < n`,
`0 < λ < 1`, `1 < p₁ < p₂ < n * (1 - λ) / α`, `1 < q₁ < q₂`, `1 / p₂ - α / n = 1 / q₂`, and
`λ / p₂ = μ / q₂`. -/
theorem example2_paramHyp {n : ℕ} {α lam mu p₁ p₂ q₁ q₂ : ℝ}
    (hα : 0 < α) (hαn : α < (n : ℝ)) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hp₂_top : p₂ < (n : ℝ) * (1 - lam) / α)
    (hq₁ : 1 < q₁) (hq₁₂ : q₁ < q₂)
    (hpq₂ : 1 / p₂ - α / n = 1 / q₂) (hrel₂ : lam / p₂ = mu / q₂) :
    0 < mu ∧ lam < mu ∧ mu < 1 ∧ Theorem1ParamHyp lam mu := by
  have hp₂ : 1 < p₂ := hp₁.trans hp₁₂; have hq₂ : 1 < q₂ := hq₁.trans hq₁₂
  have hp₂0 : 0 < p₂ := zero_lt_one.trans hp₂; have hq₂0 : 0 < q₂ := zero_lt_one.trans hq₂
  obtain ⟨hp₂_lt_q₂, hmu1, hparam⟩ := param_bounds_of_sobolev_scaling
    hα hαn hlam0.le hlam1 hp₂ hp₂_top hq₂ hpq₂.symm hrel₂
  have hmu0 : 0 < mu := (div_pos_iff.1 (hrel₂ ▸ div_pos hlam0 hp₂0)).elim
    (fun h ↦ h.1) (fun h ↦ absurd hq₂0 (not_lt.2 h.2.le))
  have hmul := (div_eq_div_iff hp₂0.ne' hq₂0.ne').1 hrel₂
  exact ⟨hmu0, by nlinarith [mul_lt_mul_of_pos_left hp₂_lt_q₂ hlam0], hmu1, hparam⟩

/-- Tail integral condition `CondPhi14` for `Φ(u) = max(u ^ p₁, u ^ p₂)` and
`Ψ(u) = max(u ^ q₁, u ^ q₂)` under `1 / p₁ - α / n = 1 / q₁`, `λ / p₁ < μ / q₁`,
`1 / p₂ - α / n = 1 / q₂`, and `λ / p₂ = μ / q₂`. -/
theorem example2_condPhi14 {n : ℕ} {α lam mu p₁ p₂ q₁ q₂ : ℝ}
    (hα : 0 < α) (hαn : α < (n : ℝ)) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hp₂_top : p₂ < (n : ℝ) * (1 - lam) / α)
    (hq₁ : 1 < q₁) (hq₁₂ : q₁ < q₂)
    (hpq₁ : 1 / p₁ - α / n = 1 / q₁) (hrel₁ : lam / p₁ < mu / q₁)
    (hpq₂ : 1 / p₂ - α / n = 1 / q₂) (hrel₂ : lam / p₂ = mu / q₂) :
    ∃ C₁ : ℝ, CondPhi14 n α lam mu C₁
      (maxPowerOrliczFun hp₁.le hp₁₂.le) (maxPowerOrliczFun hq₁.le hq₁₂.le) := by
  obtain ⟨_, _, hmu1, _⟩ :=
    example2_paramHyp hα hαn hlam0 hlam1 hp₁ hp₁₂ hp₂_top hq₁ hq₁₂ hpq₂ hrel₂
  have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁; have hq₂0 : 0 < q₂ := hq₁0.trans hq₁₂
  set Φ := maxPowerOrliczFun hp₁.le hp₁₂.le
  set s₁ : ℝ := α / n + (lam - 1) / p₁; set s₂ : ℝ := α / n + (lam - 1) / p₂
  have hs₁_lt : s₁ < (mu - 1) / q₁ := by dsimp [s₁]; rw [sub_div, sub_div]; linarith
  have hs₁_neg : s₁ < 0 := hs₁_lt.trans (div_neg_of_neg_of_pos (sub_neg.2 hmu1) hq₁0)
  have hs₂_eq : s₂ = (mu - 1) / q₂ := by dsimp [s₂]; rw [sub_div, sub_div]; linarith
  have hs₂_neg : s₂ < 0 := hs₂_eq ▸ div_neg_of_neg_of_pos (sub_neg.2 hmu1) hq₂0
  set C₁ : ℝ := max 1 (max (1 / (-s₁)) (1 / (-s₂)))
  refine ⟨C₁, le_max_left 1 _, fun u hu ↦ ?_⟩
  have hpow_int : ∀ (p s : ℝ), s < 0 → (∀ y : ℝ, 0 ≤ y → Φ.inv y ≤ y ^ (1 / p)) →
      s = α / n + (lam - 1) / p →
      ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (t ^ (lam - 1))) ≤
        ENNReal.ofReal ((1 / (-s)) * u ^ s) := fun p s hs hinv hsp ↦ by
    refine (setLIntegral_mono' (g := fun t ↦ ENNReal.ofReal (t ^ (s - 1))) measurableSet_Ioi
      fun t ht ↦ ?_).trans ?_
    · have ht0 : 0 < t := hu.trans ht
      refine ENNReal.ofReal_le_ofReal ?_
      calc t ^ (α / n - 1) * Φ.inv (t ^ (lam - 1))
          ≤ t ^ (α / n - 1) * (t ^ (lam - 1)) ^ (1 / p) :=
            mul_le_mul_of_nonneg_left (hinv _ (Real.rpow_nonneg ht0.le _))
              (Real.rpow_nonneg ht0.le _)
        _ = t ^ (s - 1) := by
            rw [← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]; congr 1; rw [hsp]; ring
    · rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hu]
      exact le_of_eq (congrArg ENNReal.ofReal (by rw [show s - 1 + 1 = s by ring]; ring))
  rcases le_or_gt 1 u with hu1 | hu1
  · refine (hpow_int p₁ s₁ hs₁_neg (fun _ ↦ inv_maxPowerOrliczFun_le_left hp₁.le hp₁₂.le)
      rfl).trans (ENNReal.ofReal_le_ofReal ?_)
    have hum_mem : u ^ (mu - 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg hu.le _, by
        rw [show mu - 1 = -(1 - mu) by ring, Real.rpow_neg hu.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu1 (sub_nonneg.2 hmu1.le))⟩
    rw [inv_maxPowerOrliczFun_of_Icc hq₁.le hq₁₂.le hum_mem, ← Real.rpow_mul hu.le, mul_one_div]
    exact mul_le_mul ((le_max_left _ _).trans (le_max_right 1 _))
      (Real.rpow_le_rpow_of_exponent_le hu1 hs₁_lt.le) (Real.rpow_nonneg hu.le _)
      (zero_le_one.trans (le_max_left 1 _))
  · refine (hpow_int p₂ s₂ hs₂_neg (fun _ ↦ inv_maxPowerOrliczFun_le_right hp₁.le hp₁₂.le)
      rfl).trans (ENNReal.ofReal_le_ofReal ?_)
    have hum_ge1 : 1 ≤ u ^ (mu - 1) := by
      rw [show mu - 1 = -(1 - mu) by ring, Real.rpow_neg hu.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hu _)).2
        (Real.rpow_le_one hu.le hu1.le (sub_nonneg.2 hmu1.le))
    rw [inv_maxPowerOrliczFun_of_ge_one hq₁.le hq₁₂.le hum_ge1, ← Real.rpow_mul hu.le,
      mul_one_div, ← hs₂_eq]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right 1 _))
      (Real.rpow_nonneg hu.le _)

private lemma rpow_div_rpow_eq {lam p r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) :
    (r ^ lam / b) ^ (1 / p) = r ^ (lam / p) * b ^ (-(1 / p)) := by
  rw [Real.div_rpow (Real.rpow_nonneg hr _) hb, div_eq_mul_inv,
    ← Real.rpow_mul hr, mul_one_div, ← Real.rpow_neg hb]

private lemma lhs_condOrlicz15_2_le_of_inv_le_rpow {n : ℕ} {α lam p q u r : ℝ}
    {Φ : MusielakOrliczSeq.OrliczFun} (hq : 1 < q) (hpq : 1 / p - α / n = 1 / q)
    (hinv : ∀ y : ℝ, 0 ≤ y → Φ.inv y ≤ y ^ (1 / p)) (hu : 0 < u) (hur : u < r) :
    ENNReal.ofReal (u ^ (α / n) * Φ.inv (r ^ lam / u)) +
        ∫⁻ t in Set.Ioc u r, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (r ^ lam / t)) ≤
      ENNReal.ofReal ((1 + q) * r ^ (lam / p) * u ^ (-(1 / q))) := by
  have hr0 : 0 < r := hu.trans hur; have hq0 : 0 < q := zero_lt_one.trans hq
  have hpt : ENNReal.ofReal (u ^ (α / n) * Φ.inv (r ^ lam / u)) ≤
      ENNReal.ofReal (r ^ (lam / p) * u ^ (-(1 / q))) := ENNReal.ofReal_le_ofReal <|
    calc u ^ (α / n) * Φ.inv (r ^ lam / u)
        ≤ u ^ (α / n) * (r ^ lam / u) ^ (1 / p) :=
          mul_le_mul_of_nonneg_left (hinv _ (div_nonneg (Real.rpow_nonneg hr0.le _) hu.le))
            (Real.rpow_nonneg hu.le _)
      _ = r ^ (lam / p) * u ^ (-(1 / q)) := by
          rw [rpow_div_rpow_eq hr0.le hu.le, mul_left_comm, ← Real.rpow_add hu]
          congr 1; congr 1; linarith
  have hint : ∫⁻ t in Set.Ioc u r, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (r ^ lam / t)) ≤
      ENNReal.ofReal (q * r ^ (lam / p) * u ^ (-(1 / q))) := by
    have h1 : ∫⁻ t in Set.Ioc u r, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (r ^ lam / t)) ≤
        ENNReal.ofReal (r ^ (lam / p)) *
          ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (-(1 / q) - 1)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_).trans
        (lintegral_mono_set Set.Ioc_subset_Ioi_self)
      have ht0 : 0 < t := hu.trans ht.1
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc t ^ (α / n - 1) * Φ.inv (r ^ lam / t)
          ≤ t ^ (α / n - 1) * (r ^ lam / t) ^ (1 / p) :=
            mul_le_mul_of_nonneg_left (hinv _ (div_nonneg (Real.rpow_nonneg hr0.le _) ht0.le))
              (Real.rpow_nonneg ht0.le _)
        _ = r ^ (lam / p) * t ^ (-(1 / q) - 1) := by
            rw [rpow_div_rpow_eq hr0.le ht0.le, mul_left_comm, ← Real.rpow_add ht0]
            congr 1; congr 1; linarith
    rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith [one_div_pos.2 hq0]) hu,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _)] at h1
    refine h1.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [show -(1 / q) - 1 + 1 = -(1 / q) by ring]; field_simp [hq0.ne']
  refine (add_le_add hpt hint).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Truncated compatibility condition `CondOrlicz15_2` for `Φ(u) = max(u ^ p₁, u ^ p₂)` and
`Ψ(u) = max(u ^ q₁, u ^ q₂)` under `1 / p₁ - α / n = 1 / q₁`, `λ / p₁ < μ / q₁`,
`1 / p₂ - α / n = 1 / q₂`, and `λ / p₂ = μ / q₂`. -/
theorem example2_condOrlicz15_2 {n : ℕ} {α lam mu p₁ p₂ q₁ q₂ : ℝ}
    (hα : 0 < α) (hαn : α < (n : ℝ)) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hp₂_top : p₂ < (n : ℝ) * (1 - lam) / α)
    (hq₁ : 1 < q₁) (hq₁₂ : q₁ < q₂)
    (hpq₁ : 1 / p₁ - α / n = 1 / q₁) (hrel₁ : lam / p₁ < mu / q₁)
    (hpq₂ : 1 / p₂ - α / n = 1 / q₂) (hrel₂ : lam / p₂ = mu / q₂) :
    ∃ C₂ : ℝ, CondOrlicz15_2 n α lam mu C₂
      (maxPowerOrliczFun hp₁.le hp₁₂.le) (maxPowerOrliczFun hq₁.le hq₁₂.le) := by
  obtain ⟨_, _, hmu1, _⟩ :=
    example2_paramHyp hα hαn hlam0 hlam1 hp₁ hp₁₂ hp₂_top hq₁ hq₁₂ hpq₂ hrel₂
  have hq₂ : 1 < q₂ := hq₁.trans hq₁₂
  refine ⟨1 + q₂, ⟨by linarith, fun u r hu hur ↦ ?_⟩⟩
  have hr0 : 0 < r := hu.trans hur
  rcases le_or_gt 1 (r ^ mu / u) with hge1 | hlt1
  · refine (lhs_condOrlicz15_2_le_of_inv_le_rpow hq₂ hpq₂
      (fun _ ↦ inv_maxPowerOrliczFun_le_right hp₁.le hp₁₂.le) hu hur).trans_eq ?_
    rw [hrel₂, mul_assoc, ← rpow_div_rpow_eq hr0.le hu.le,
      inv_maxPowerOrliczFun_of_ge_one hq₁.le hq₁₂.le hge1]
  · have hr_gt1 : 1 < r := by
      have hrmu_lt_r : r ^ mu < r := ((div_lt_one hu).1 hlt1).trans hur
      by_contra! hr_le1
      exact hrmu_lt_r.not_ge
        ((Real.rpow_one r).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hr0 hr_le1 hmu1.le))
    refine (lhs_condOrlicz15_2_le_of_inv_le_rpow hq₁ hpq₁
      (fun _ ↦ inv_maxPowerOrliczFun_le_left hp₁.le hp₁₂.le) hu hur).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hy_mem : r ^ mu / u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Real.rpow_nonneg hr0.le _) hu.le, hlt1.le⟩
    rw [inv_maxPowerOrliczFun_of_Icc hq₁.le hq₁₂.le hy_mem,
      rpow_div_rpow_eq hr0.le hu.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hr_gt1.le hrel₁.le)
        (Real.rpow_nonneg hr0.le _) (by linarith))
      (Real.rpow_nonneg hu.le _)

/-- Failure of the full-ray integral condition `CondOrlicz15` for every constant `C₄` when
`Φ(u) = max(u ^ p₁, u ^ p₂)` and `Ψ(u) = max(u ^ q₁, u ^ q₂)` satisfy `λ / p₁ < μ / q₁`. -/
theorem example2_not_condOrlicz15 {n : ℕ} {α lam mu p₁ p₂ q₁ q₂ : ℝ}
    (hα : 0 < α) (hlam0 : 0 < lam)
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hq₁ : 1 < q₁) (hq₁₂ : q₁ < q₂)
    (hrel₁ : lam / p₁ < mu / q₁) :
    ∀ C₄ : ℝ, ¬ CondOrlicz15 n α lam mu C₄
      (maxPowerOrliczFun hp₁.le hp₁₂.le) (maxPowerOrliczFun hq₁.le hq₁₂.le) := by
  have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁; have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁
  have hmu0 : 0 < mu := (div_pos_iff.1 ((div_pos hlam0 hp₁0).trans hrel₁)).elim
    (fun h ↦ h.1) (fun h ↦ absurd hq₁0 (not_lt.2 h.2.le))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  intro C₄ hC₄
  have hC₄0 : 0 < C₄ := hC₄.pos
  set δ : ℝ := mu / q₁ - lam / p₁; have hδ : 0 < δ := sub_pos.2 hrel₁
  set K : ℝ := Real.log 2 / (2 * (2 : ℝ) ^ (1 / p₁) * C₄); have hK0 : 0 < K := by positivity
  set r : ℝ := min (1 / 2) (K ^ (1 / δ))
  have hr0 : 0 < r := lt_min (by norm_num) (Real.rpow_pos_of_pos hK0 _)
  have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hcond := hC₄ 1 r zero_lt_one hr0
  have hr_mu_mem : r ^ mu / 1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [div_one]; exact ⟨Real.rpow_nonneg hr0.le _, (Real.rpow_lt_one hr0.le hr1 hmu0).le⟩
  rw [inv_maxPowerOrliczFun_of_Icc hq₁.le hq₁₂.le hr_mu_mem, div_one,
    ← Real.rpow_mul hr0.le, mul_one_div] at hcond
  have hlow := lower_Ioc_rpow_mul_le (n := n) zero_lt_one one_le_two hα.le
    (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hr0.le _) zero_le_two) (1 / p₁))
    (g := fun t ↦ (maxPowerOrliczFun hp₁.le hp₁₂.le).inv (r ^ lam / t)) fun t ht ↦ by
      have ht0 : 0 < t := zero_lt_one.trans ht.1
      have hy_mem : r ^ lam / t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Real.rpow_nonneg hr0.le _) ht0.le,
          (div_le_one ht0).2 ((Real.rpow_lt_one hr0.le hr1 hlam0).le.trans ht.1.le)⟩
      rw [inv_maxPowerOrliczFun_of_Icc hp₁.le hp₁₂.le hy_mem]
      exact Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hr0.le _) zero_le_two)
        (div_le_div_of_nonneg_left (Real.rpow_nonneg hr0.le _) ht0 ht.2)
        (one_div_nonneg.2 hp₁0.le)
  have hineq := (hlow.trans (lintegral_mono_set Set.Ioc_subset_Ioi_self)).trans hcond
  rw [Real.one_rpow, one_mul, div_one,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₄0.le (Real.rpow_nonneg hr0.le _)),
    Real.div_rpow (Real.rpow_nonneg hr0.le _) zero_le_two,
    ← Real.rpow_mul hr0.le, mul_one_div] at hineq
  have hr_div : Real.log 2 / (2 : ℝ) ^ (1 / p₁) ≤ C₄ * r ^ δ := by
    have hmul := div_le_div_of_nonneg_right hineq (Real.rpow_nonneg hr0.le (lam / p₁))
    have hlhs : Real.log 2 * (r ^ (lam / p₁) / (2 : ℝ) ^ (1 / p₁)) / r ^ (lam / p₁) =
        Real.log 2 / (2 : ℝ) ^ (1 / p₁) := by
      field_simp [(Real.rpow_pos_of_pos hr0 (lam / p₁)).ne',
        (Real.rpow_pos_of_pos zero_lt_two (1 / p₁)).ne']
    rwa [hlhs, mul_div_assoc, ← Real.rpow_sub hr0] at hmul
  have hrδ_le : r ^ δ ≤ K :=
    (Real.rpow_le_rpow hr0.le (min_le_right _ _) hδ.le).trans_eq
      (by rw [← Real.rpow_mul hK0.le, one_div_mul_cancel hδ.ne', Real.rpow_one])
  have hCK : C₄ * r ^ δ ≤ (Real.log 2 / (2 : ℝ) ^ (1 / p₁)) / 2 :=
    (mul_le_mul_of_nonneg_left hrδ_le hC₄0.le).trans_eq
      (by dsimp [K]; field_simp [hC₄0.ne', (Real.rpow_pos_of_pos zero_lt_two (1 / p₁)).ne'])
  have hpos_lhs : 0 < Real.log 2 / (2 : ℝ) ^ (1 / p₁) := by positivity
  linarith

/-- Strong boundedness of `rieszPotentialReal α` from
`MemCentralMorreyOrlicz (ofRealYoung (maxPowerOrliczFun hp₁.le hp₁₂.le)) λ` to
`MemCentralMorreyOrlicz (ofRealYoung (maxPowerOrliczFun hq₁.le hq₁₂.le)) μ`. -/
theorem example2_bounded {n : ℕ} {α lam mu p₁ p₂ q₁ q₂ : ℝ}
    (hα : 0 < α) (hαn : α < (n : ℝ)) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hp₂_top : p₂ < (n : ℝ) * (1 - lam) / α)
    (hq₁ : 1 < q₁) (hq₁₂ : q₁ < q₂)
    (hpq₁ : 1 / p₁ - α / n = 1 / q₁) (hrel₁ : lam / p₁ < mu / q₁)
    (hpq₂ : 1 / p₂ - α / n = 1 / q₂) (hrel₂ : lam / p₂ = mu / q₂) :
    ∃ C₃ : ℝ≥0, 1 ≤ C₃ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung (maxPowerOrliczFun hp₁.le hp₁₂.le)) lam f →
        MemCentralMorreyOrlicz (ofRealYoung (maxPowerOrliczFun hq₁.le hq₁₂.le)) mu
          (rieszPotentialReal α f) ∧
          centralMorreyOrliczENorm (ofRealYoung (maxPowerOrliczFun hq₁.le hq₁₂.le)) mu
            (rieszPotentialReal α f) ≤
              (C₃ : ℝ≥0∞) * centralMorreyOrliczENorm
                (ofRealYoung (maxPowerOrliczFun hp₁.le hp₁₂.le)) lam f := by
  obtain ⟨_, _, _, hparam⟩ :=
    example2_paramHyp hα hαn hlam0 hlam1 hp₁ hp₁₂ hp₂_top hq₁ hq₁₂ hpq₂ hrel₂
  obtain ⟨C₁, hC₁⟩ :=
    example2_condPhi14 hα hαn hlam0 hlam1 hp₁ hp₁₂ hp₂_top hq₁ hq₁₂ hpq₁ hrel₁ hpq₂ hrel₂
  obtain ⟨C₂, hC₂⟩ :=
    example2_condOrlicz15_2 hα hαn hlam0 hlam1 hp₁ hp₁₂ hp₂_top hq₁ hq₁₂ hpq₁ hrel₁ hpq₂ hrel₂
  exact theorem1_i hα hαn hparam hC₁ hC₂
    (satisfiesPaperDelta2_youngComplement_maxPowerOrliczFun hp₁ hp₁₂.le)

/-- Weak boundedness of `rieszPotentialReal α` from
`MemCentralMorreyOrlicz (ofRealYoung (maxPowerOrliczFun hp₁.le hp₁₂.le)) λ` to
`MemWeakCentralMorreyOrlicz (ofRealYoung (maxPowerOrliczFun hq₁.le hq₁₂.le)) μ`. -/
theorem example2_weak_bounded {n : ℕ} {α lam mu p₁ p₂ q₁ q₂ : ℝ}
    (hα : 0 < α) (hαn : α < (n : ℝ)) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hp₂_top : p₂ < (n : ℝ) * (1 - lam) / α)
    (hq₁ : 1 < q₁) (hq₁₂ : q₁ < q₂)
    (hpq₁ : 1 / p₁ - α / n = 1 / q₁) (hrel₁ : lam / p₁ < mu / q₁)
    (hpq₂ : 1 / p₂ - α / n = 1 / q₂) (hrel₂ : lam / p₂ = mu / q₂) :
    ∃ c₃ : ℝ≥0, 1 ≤ c₃ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung (maxPowerOrliczFun hp₁.le hp₁₂.le)) lam f →
        MemWeakCentralMorreyOrlicz (ofRealYoung (maxPowerOrliczFun hq₁.le hq₁₂.le)) mu
          (rieszPotentialReal α f) ∧
          weakCentralMorreyOrliczENorm (ofRealYoung (maxPowerOrliczFun hq₁.le hq₁₂.le)) mu
            (rieszPotentialReal α f) ≤
              (c₃ : ℝ≥0∞) * centralMorreyOrliczENorm
                (ofRealYoung (maxPowerOrliczFun hp₁.le hp₁₂.le)) lam f := by
  obtain ⟨_, _, _, hparam⟩ :=
    example2_paramHyp hα hαn hlam0 hlam1 hp₁ hp₁₂ hp₂_top hq₁ hq₁₂ hpq₂ hrel₂
  obtain ⟨C₁, hC₁⟩ :=
    example2_condPhi14 hα hαn hlam0 hlam1 hp₁ hp₁₂ hp₂_top hq₁ hq₁₂ hpq₁ hrel₁ hpq₂ hrel₂
  obtain ⟨C₂, hC₂⟩ :=
    example2_condOrlicz15_2 hα hαn hlam0 hlam1 hp₁ hp₁₂ hp₂_top hq₁ hq₁₂ hpq₁ hrel₁ hpq₂ hrel₂
  exact theorem1_ii hα hαn hparam hC₁ hC₂

/-- Concrete non-vacuity witness at `n = 4`, `α = 1`, `λ = 1 / 4`, `μ = 1 / 2`, `p₁ = 3 / 2`,
`p₂ = 2`, `q₁ = 12 / 5`, and `q₂ = 4`, verifying all hypotheses, `CondPhi14`, `CondOrlicz15_2`,
failure of `CondOrlicz15` for all `C₄`, complementary `Δ₂`, and strong boundedness of
`rieszPotentialReal 1`. -/
theorem example2_nonvacuity_witness :
    let hp₁ : (1 : ℝ) < 3 / 2 := by norm_num
    let hp₁₂ : (3 / 2 : ℝ) < 2 := by norm_num
    let hq₁ : (1 : ℝ) < 12 / 5 := by norm_num
    let hq₁₂ : (12 / 5 : ℝ) < 4 := by norm_num
    let Φ := maxPowerOrliczFun hp₁.le hp₁₂.le
    let Ψ := maxPowerOrliczFun hq₁.le hq₁₂.le
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < (4 : ℕ)) ∧ ((0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1) ∧
      ((1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2 ∧ (2 : ℝ) < (4 : ℕ) * (1 - 1 / 4) / 1) ∧
      ((1 : ℝ) < 12 / 5 ∧ (12 / 5 : ℝ) < 4) ∧
      ((1 : ℝ) / (3 / 2) - 1 / (4 : ℕ) = 1 / (12 / 5) ∧
        (1 / 4 : ℝ) / (3 / 2) < (1 / 2) / (12 / 5) ∧
        (1 : ℝ) / 2 - 1 / (4 : ℕ) = 1 / 4 ∧ (1 / 4 : ℝ) / 2 = (1 / 2) / 4) ∧
      Theorem1ParamHyp (1 / 4) (1 / 2) ∧ SatisfiesPaperDelta2 (youngComplement (ofRealYoung Φ)) ∧
      (∃ C₁ : ℝ, CondPhi14 4 1 (1 / 4) (1 / 2) C₁ Φ Ψ) ∧
      (∃ C₂ : ℝ, CondOrlicz15_2 4 1 (1 / 4) (1 / 2) C₂ Φ Ψ) ∧
      (∀ C₄ : ℝ, ¬ CondOrlicz15 4 1 (1 / 4) (1 / 2) C₄ Φ Ψ) ∧
      (∃ C₃ : ℝ≥0, 1 ≤ C₃ ∧ ∀ f : EuclideanSpace ℝ (Fin 4) → ℝ,
        MemCentralMorreyOrlicz (ofRealYoung Φ) (1 / 4) f →
          MemCentralMorreyOrlicz (ofRealYoung Ψ) (1 / 2) (rieszPotentialReal 1 f) ∧
            centralMorreyOrliczENorm (ofRealYoung Ψ) (1 / 2) (rieszPotentialReal 1 f) ≤
              (C₃ : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) (1 / 4) f) := by
  dsimp only
  have hp₁ : (1 : ℝ) < 3 / 2 := (by norm_num); have hp₁₂ : (3 / 2 : ℝ) < 2 := (by norm_num)
  have hq₁ : (1 : ℝ) < 12 / 5 := (by norm_num); have hq₁₂ : (12 / 5 : ℝ) < 4 := (by norm_num)
  obtain ⟨_, _, _, hparam⟩ := example2_paramHyp (n := 4) (α := 1) (lam := 1 / 4) (mu := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp₁ hp₁₂ (by norm_num)
    hq₁ hq₁₂ (by norm_num) (by norm_num)
  have hC₁ := example2_condPhi14 (n := 4) (α := 1) (lam := 1 / 4) (mu := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp₁ hp₁₂ (by norm_num)
    hq₁ hq₁₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hC₂ := example2_condOrlicz15_2 (n := 4) (α := 1) (lam := 1 / 4) (mu := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp₁ hp₁₂ (by norm_num)
    hq₁ hq₁₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnotC₄ := example2_not_condOrlicz15 (n := 4) (α := 1) (lam := 1 / 4) (mu := 1 / 2)
    (by norm_num) (by norm_num) hp₁ hp₁₂ hq₁ hq₁₂ (by norm_num)
  have hbd := example2_bounded (n := 4) (α := 1) (lam := 1 / 4) (mu := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp₁ hp₁₂ (by norm_num)
    hq₁ hq₁₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨hp₁, hp₁₂, by norm_num⟩,
    ⟨hq₁, hq₁₂⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, hparam,
    satisfiesPaperDelta2_youngComplement_maxPowerOrliczFun hp₁ hp₁₂.le, hC₁, hC₂, hnotC₄, hbd⟩

end Example2

end Papers.arxiv_2302_09538
