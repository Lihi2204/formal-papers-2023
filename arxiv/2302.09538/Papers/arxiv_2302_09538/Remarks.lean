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

public import Papers.arxiv_2302_09538.MainTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.LiminfLimsup
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Boundary Parameter Regimes for the Riesz Potential in Central Morrey–Orlicz Spaces

This module formalizes boundary-regime consequences and sharpness/unboundedness results for the
Riesz potential `rieszPotentialReal α` between Orlicz and central Morrey–Orlicz spaces, proved
under standard Lean axioms.

## Main declarations

* **Regime `λ = μ = 0`**: `remark1_condOrlicz15_2`, `remark1_weak`, `remark1_strong`.
* **Regime `λ = 0`, `0 < μ < 1`**: `remark2_not_condOrlicz15`, `remark2_condOrlicz15_2`,
  `remark2_weak`, `remark2_strong`, `remark2_power`, `remark2_power_memLp`.
* **Regime `0 < λ < 1`, `μ = 0`**: `remark3_not_condOrlicz15_2`, `remark3_not_condOrlicz15`,
  `centralMorreyOrliczENorm_shiftedUnitBallIndicator_le`,
  `eLuxemburgNorm_riesz_shiftedUnitBallIndicator_ge`, `remark3_unbounded`.
* **Regime `0 < λ = μ < 1`**: `remark4_not_condOrlicz15_2`, `remark4_unbounded_of_liminf_pos`,
  `remark4_unbounded_of_filter_liminf_pos`, `remark4_unbounded_of_tendsto_top`,
  `remark4_unbounded_of_filter_liminf_top`, `remark4_unbounded_power`.

## Source correspondence

Corresponds to `main.tex`, Section 2, Remarks 1–4
(`\label{remark3}` and `\label{remark4}`, lines 246–304).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2302_09538

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal NNReal

section Remarks

private lemma condPhi14_zero_lam_imp_condOrlicz15_2 {n : ℕ} {α mu C₁ : ℝ}
    {Φ Ψ : MusielakOrliczSeq.OrliczFun} (hα : 0 < α) (hmu : 0 ≤ mu)
    (h : CondPhi14 n α 0 mu C₁ Φ Ψ) : CondOrlicz15_2 n α 0 mu (5 * C₁) Φ Ψ := by
  have hC₁0 : 0 < C₁ := zero_lt_one.trans_le h.1
  refine ⟨by linarith [h.1], fun u r hu hur ↦ ?_⟩
  have hPsi_le : Ψ.inv (u ^ (mu - 1)) ≤ Ψ.inv (r ^ mu / u) := by
    refine orliczFun_inv_mono Ψ ?_; rw [Real.rpow_sub hu, Real.rpow_one]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hu.le hur.le hmu) hu.le
  have hIoc0 : ∫⁻ t in Set.Ioc u r, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (t ^ (0 - 1 : ℝ))) ≤
      ENNReal.ofReal (C₁ * Ψ.inv (u ^ (mu - 1))) :=
    (lintegral_mono_set Set.Ioc_subset_Ioi_self).trans (h.2 u hu)
  have hIoc : ∫⁻ t in Set.Ioc u r, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (r ^ (0 : ℝ) / t)) ≤
      ENNReal.ofReal (C₁ * Ψ.inv (r ^ mu / u)) := by
    refine (hIoc0.trans_eq' ?_).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hPsi_le hC₁0.le))
    exact setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
      rw [Real.rpow_zero, one_div, ← Real.rpow_neg_one, zero_sub]
  have hlow := lower_Ioc_rpow_mul_le (n := n) hu (by linarith : u ≤ 2 * u) hα.le
    (div_nonneg (Φ.inv_nonneg _) zero_le_two) (g := fun t ↦ Φ.inv (t ^ (0 - 1 : ℝ))) fun t ht ↦ by
      have h1 : Φ.inv (1 / u) / 2 ≤ Φ.inv (1 / (2 * u)) := (div_le_iff₀' zero_lt_two).2 (by
        rw [show 1 / u = 2 * (1 / (2 * u)) by ring]
        exact orliczFun_inv_mul_le Φ one_le_two (by positivity))
      refine h1.trans (orliczFun_inv_mono Φ ?_); rw [zero_sub, Real.rpow_neg_one, ← one_div]
      exact one_div_le_one_div_of_le (hu.trans ht.1) ht.2
  have hlow1 : ENNReal.ofReal ((1 / 4 : ℝ) * (u ^ (α / n) * Φ.inv (r ^ (0 : ℝ) / u))) ≤
      ENNReal.ofReal (C₁ * Ψ.inv (r ^ mu / u)) := by
    refine le_trans ?_ ((hlow.trans (lintegral_mono_set Set.Ioc_subset_Ioi_self)).trans (h.2 u hu)
      |>.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hPsi_le hC₁0.le)))
    rw [mul_div_cancel_right₀ 2 hu.ne', Real.rpow_zero]; refine ENNReal.ofReal_le_ofReal ?_
    calc (1 / 4 : ℝ) * (u ^ (α / n) * Φ.inv (1 / u))
        ≤ (Real.log 2 / 2) * (u ^ (α / n) * Φ.inv (1 / u)) := mul_le_mul_of_nonneg_right
          (by linarith [Real.log_two_gt_d9])
          (mul_nonneg (Real.rpow_nonneg hu.le _) (Φ.inv_nonneg _))
      _ = _ := by ring
  have hPsi_nn := Ψ.inv_nonneg (r ^ mu / u)
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₁0.le hPsi_nn)] at hlow1
  have hpt : u ^ (α / n) * Φ.inv (r ^ (0 : ℝ) / u) ≤ 4 * C₁ * Ψ.inv (r ^ mu / u) := by linarith
  refine (add_le_add (ENNReal.ofReal_le_ofReal hpt) hIoc).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma setLIntegral_Ioc_one_two_inv_ge (Φ : MusielakOrliczSeq.OrliczFun) {s a : ℝ}
    (ha : 0 ≤ a) :
    ENNReal.ofReal (min 1 (2 ^ s) * Φ.inv (a / 2)) ≤
      ∫⁻ t in Set.Ioc (1 : ℝ) 2, ENNReal.ofReal (t ^ s * Φ.inv (a / t)) := by
  have hpt : ∀ t ∈ Set.Ioc (1 : ℝ) 2, ENNReal.ofReal (min 1 (2 ^ s) * Φ.inv (a / 2)) ≤
      ENNReal.ofReal (t ^ s * Φ.inv (a / t)) := fun t ht ↦ by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (orliczFun_inv_mono Φ
      (div_le_div_of_nonneg_left ha (zero_lt_one.trans ht.1) ht.2))
      (Φ.inv_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans ht.1).le _))
    rcases le_or_gt 0 s with hs | hs
    · exact (min_le_left _ _).trans (Real.one_le_rpow ht.1.le hs)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans ht.1)
        ht.2 hs.le)
  calc ENNReal.ofReal (min 1 (2 ^ s) * Φ.inv (a / 2))
      = ENNReal.ofReal (min 1 (2 ^ s) * Φ.inv (a / 2)) * volume (Set.Ioc (1 : ℝ) 2) := by
          rw [Real.volume_Ioc]; norm_num
    _ = ∫⁻ _ in Set.Ioc (1 : ℝ) 2, ENNReal.ofReal (min 1 (2 ^ s) * Φ.inv (a / 2)) :=
          (setLIntegral_const _ _).symm
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioc hpt

private lemma ball_volume_toReal_rpow_div_unitBallVolume {n : ℕ} {r : ℝ} (hr : 0 < r) (lam : ℝ) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal ^ lam / unitBallVolume n =
      r ^ (lam * n) * unitBallVolume n ^ (lam - 1) := by
  rw [ball_volume_toReal_eq hr, Real.mul_rpow (pow_nonneg hr.le n) (unitBallVolume_pos n).le,
    ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le, mul_comm (n : ℝ) lam, div_eq_mul_inv,
    mul_assoc, ← Real.rpow_neg_one (unitBallVolume n), ← Real.rpow_add (unitBallVolume_pos n)]
  ring_nf

/-- At the boundary parameters `lam = 0` and `mu = 0`, the integral condition
`CondPhi14 n α 0 0 C₁ Φ Ψ` implies `CondOrlicz15_2 n α 0 0 (5 * C₁) Φ Ψ` whenever `0 < α`. -/
theorem remark1_condOrlicz15_2 {n : ℕ} {α C₁ : ℝ} {Φ Ψ : MusielakOrliczSeq.OrliczFun}
    (hα : 0 < α) (h : CondPhi14 n α 0 0 C₁ Φ Ψ) : CondOrlicz15_2 n α 0 0 (5 * C₁) Φ Ψ :=
  condPhi14_zero_lam_imp_condOrlicz15_2 hα le_rfl h

/-- For `0 < α < n`, the integral condition `CondPhi14 n α 0 0 C₁ Φ Ψ` implies boundedness of the
Riesz potential `rieszPotentialReal α` from the Orlicz space `L^Φ(ℝ^n)` into the weak Orlicz space
`WL^Ψ(ℝ^n)`. -/
theorem remark1_weak {n : ℕ} {α C₁ : ℝ} {Φ Ψ : MusielakOrliczSeq.OrliczFun}
    (hα : 0 < α) (hαn : α < (n : ℝ)) (h : CondPhi14 n α 0 0 C₁ Φ Ψ) :
    ∃ c₃ : ℝ≥0, 1 ≤ c₃ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemOrlicz (ofRealYoung Φ) f volume →
        MemWeakCentralMorreyOrlicz (ofRealYoung Ψ) 0 (rieszPotentialReal α f) ∧
          weakLuxemburgNorm (ofRealYoung Ψ) (rieszPotentialReal α f) volume ≤
            (c₃ : ℝ≥0∞) * eLuxemburgNorm (ofRealYoung Φ) f volume := by
  obtain ⟨c₃, hc₃, hbound⟩ := theorem1_ii hα hαn (Or.inr ⟨rfl, le_rfl, zero_lt_one⟩) h
    (remark1_condOrlicz15_2 hα h)
  refine ⟨c₃, hc₃, fun f hf ↦ ?_⟩
  have hΦ := isYoungFunction_ofRealYoung Φ; have hΨ := isYoungFunction_ofRealYoung Ψ
  obtain ⟨hm, hle⟩ := hbound f ((memCentralMorreyOrlicz_zero_lam_iff hΦ).2 hf)
  refine ⟨hm, ?_⟩; rwa [weakCentralMorreyOrliczENorm_zero_lam hΨ (rieszPotentialReal α f),
    centralMorreyOrliczENorm_zero_lam hΦ hf.aestronglyMeasurable] at hle

/-- For `0 < α < n`, the integral condition `CondPhi14 n α 0 0 C₁ Φ Ψ` together with the
complementary `Δ₂` condition on `ofRealYoung Φ` implies strong boundedness of
`rieszPotentialReal α` from `L^Φ(ℝ^n)` into `L^Ψ(ℝ^n)`. -/
theorem remark1_strong {n : ℕ} {α C₁ : ℝ} {Φ Ψ : MusielakOrliczSeq.OrliczFun}
    (hα : 0 < α) (hαn : α < (n : ℝ)) (h : CondPhi14 n α 0 0 C₁ Φ Ψ)
    (hΔ : SatisfiesPaperDelta2 (youngComplement (ofRealYoung Φ))) :
    ∃ C₃ : ℝ≥0, 1 ≤ C₃ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemOrlicz (ofRealYoung Φ) f volume →
        MemOrlicz (ofRealYoung Ψ) (rieszPotentialReal α f) volume ∧
          eLuxemburgNorm (ofRealYoung Ψ) (rieszPotentialReal α f) volume ≤
            (C₃ : ℝ≥0∞) * eLuxemburgNorm (ofRealYoung Φ) f volume := by
  obtain ⟨C₃, hC₃, hbound⟩ := theorem1_i hα hαn (Or.inr ⟨rfl, le_rfl, zero_lt_one⟩) h
    (remark1_condOrlicz15_2 hα h) hΔ
  refine ⟨C₃, hC₃, fun f hf ↦ ?_⟩
  have hΦ := isYoungFunction_ofRealYoung Φ; have hΨ := isYoungFunction_ofRealYoung Ψ
  obtain ⟨hm, hle⟩ := hbound f ((memCentralMorreyOrlicz_zero_lam_iff hΦ).2 hf)
  refine ⟨(memCentralMorreyOrlicz_zero_lam_iff hΨ).1 hm, ?_⟩
  rwa [centralMorreyOrliczENorm_zero_lam hΨ hm.1.aestronglyMeasurable,
    centralMorreyOrliczENorm_zero_lam hΦ hf.aestronglyMeasurable] at hle

/-- At `lam = 0` and `0 < mu`, the global integral condition `CondOrlicz15 n α 0 mu C₄ Φ Ψ`
never holds for any Orlicz functions `Φ` and `Ψ`. -/
theorem remark2_not_condOrlicz15 {n : ℕ} {α mu C₄ : ℝ} (hmu : 0 < mu)
    (Φ Ψ : MusielakOrliczSeq.OrliczFun) : ¬ CondOrlicz15 n α 0 mu C₄ Φ Ψ := by
  intro h; have hC₄ : 0 < C₄ := h.pos
  set c : ℝ := min 1 (2 ^ (α / n - 1)) * Φ.inv (1 / 2)
  have hc_pos : 0 < c := mul_pos (lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _))
    (Φ.inv_pos_of_pos (by norm_num))
  have htend : Tendsto (fun r : ℝ ↦ C₄ * Ψ.inv (r ^ mu)) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun r : ℝ ↦ r ^ mu) (𝓝[>] 0) (𝓝[≥] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuousAt_id.rpow_const (Or.inr hmu.le)).mono_left nhdsWithin_le_nhds
          |>.trans_eq (by simp [Real.zero_rpow hmu.ne']))
        (eventually_nhdsWithin_of_forall fun r hr ↦ Real.rpow_nonneg (mem_Ioi.1 hr).le mu)
    have hcomp := (Ψ.continuousOn_inv 0 (mem_Ici.2 le_rfl)).tendsto.comp hpow
    simpa only [Function.comp_apply, Ψ.inv_zero, mul_zero] using tendsto_const_nhds.mul hcomp
  obtain ⟨r, hr_lt, hr_pos⟩ :=
    ((htend.eventually (gt_mem_nhds hc_pos)).and self_mem_nhdsWithin).exists
  have hcond := (setLIntegral_Ioc_one_two_inv_ge Φ (s := α / n - 1) zero_le_one).trans
    ((lintegral_mono_set Set.Ioc_subset_Ioi_self).trans (by
      simpa only [Real.rpow_zero, div_one] using h 1 r zero_lt_one hr_pos))
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₄.le (Ψ.inv_nonneg _))] at hcond; linarith

/-- At `lam = 0` and `0 ≤ mu`, the integral condition `CondPhi14 n α 0 mu C₁ Φ Ψ` implies
`CondOrlicz15_2 n α 0 mu (5 * C₁) Φ Ψ` whenever `0 < α`. -/
theorem remark2_condOrlicz15_2 {n : ℕ} {α mu C₁ : ℝ} {Φ Ψ : MusielakOrliczSeq.OrliczFun}
    (hα : 0 < α) (hmu : 0 ≤ mu) (h : CondPhi14 n α 0 mu C₁ Φ Ψ) :
    CondOrlicz15_2 n α 0 mu (5 * C₁) Φ Ψ :=
  condPhi14_zero_lam_imp_condOrlicz15_2 hα hmu h

/-- For `0 < α < n` and `0 < mu < 1`, the integral condition `CondPhi14 n α 0 mu C₁ Φ Ψ` implies
weak boundedness of `rieszPotentialReal α` from the Orlicz space `L^Φ(ℝ^n)` into the weak central
Morrey–Orlicz space `WM^{Ψ, mu}(0)`. -/
theorem remark2_weak {n : ℕ} {α mu C₁ : ℝ} {Φ Ψ : MusielakOrliczSeq.OrliczFun}
    (hα : 0 < α) (hαn : α < (n : ℝ)) (hmu0 : 0 < mu) (hmu1 : mu < 1)
    (h : CondPhi14 n α 0 mu C₁ Φ Ψ) :
    ∃ c₃ : ℝ≥0, 1 ≤ c₃ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemOrlicz (ofRealYoung Φ) f volume →
        MemWeakCentralMorreyOrlicz (ofRealYoung Ψ) mu (rieszPotentialReal α f) ∧
          weakCentralMorreyOrliczENorm (ofRealYoung Ψ) mu (rieszPotentialReal α f) ≤
            (c₃ : ℝ≥0∞) * eLuxemburgNorm (ofRealYoung Φ) f volume := by
  obtain ⟨c₃, hc₃, hbound⟩ := theorem1_ii hα hαn (Or.inr ⟨rfl, hmu0.le, hmu1⟩) h
    (remark2_condOrlicz15_2 hα hmu0.le h)
  refine ⟨c₃, hc₃, fun f hf ↦ ?_⟩; have hΦ := isYoungFunction_ofRealYoung Φ
  obtain ⟨hm, hle⟩ := hbound f ((memCentralMorreyOrlicz_zero_lam_iff hΦ).2 hf)
  rw [centralMorreyOrliczENorm_zero_lam hΦ hf.aestronglyMeasurable] at hle; exact ⟨hm, hle⟩

/-- For `0 < α < n` and `0 < mu < 1`, the integral condition `CondPhi14 n α 0 mu C₁ Φ Ψ` together
with the complementary `Δ₂` condition on `ofRealYoung Φ` implies strong boundedness of
`rieszPotentialReal α` from `L^Φ(ℝ^n)` into the central Morrey–Orlicz space `M^{Ψ, mu}(0)`. -/
theorem remark2_strong {n : ℕ} {α mu C₁ : ℝ} {Φ Ψ : MusielakOrliczSeq.OrliczFun}
    (hα : 0 < α) (hαn : α < (n : ℝ)) (hmu0 : 0 < mu) (hmu1 : mu < 1)
    (h : CondPhi14 n α 0 mu C₁ Φ Ψ)
    (hΔ : SatisfiesPaperDelta2 (youngComplement (ofRealYoung Φ))) :
    ∃ C₃ : ℝ≥0, 1 ≤ C₃ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemOrlicz (ofRealYoung Φ) f volume →
        MemCentralMorreyOrlicz (ofRealYoung Ψ) mu (rieszPotentialReal α f) ∧
          centralMorreyOrliczENorm (ofRealYoung Ψ) mu (rieszPotentialReal α f) ≤
            (C₃ : ℝ≥0∞) * eLuxemburgNorm (ofRealYoung Φ) f volume := by
  obtain ⟨C₃, hC₃, hbound⟩ := theorem1_i hα hαn (Or.inr ⟨rfl, hmu0.le, hmu1⟩) h
    (remark2_condOrlicz15_2 hα hmu0.le h) hΔ
  refine ⟨C₃, hC₃, fun f hf ↦ ?_⟩; have hΦ := isYoungFunction_ofRealYoung Φ
  obtain ⟨hm, hle⟩ := hbound f ((memCentralMorreyOrlicz_zero_lam_iff hΦ).2 hf)
  rw [centralMorreyOrliczENorm_zero_lam hΦ hf.aestronglyMeasurable] at hle; exact ⟨hm, hle⟩

/-- Power-function specialization from `L^p(ℝ^n)` into `M^{q, mu}(0)`: for `1 < p`, `1 ≤ q`,
`0 < α < n`, `α / n < 1 / p`, `0 < mu < 1`, and `α / n - 1 / p = (mu - 1) / q`, the condition
`CondPhi14` holds for `t ↦ t ^ p` and `t ↦ t ^ q` with constant `q / (1 - mu)`, and
`rieszPotentialReal α` is strongly bounded from `L^p(ℝ^n)` into `M^{q, mu}(0)`. -/
theorem remark2_power {n : ℕ} {α mu p q : ℝ} (hα : 0 < α) (hαn : α < (n : ℝ))
    (hp : 1 < p) (hq : 1 ≤ q) (hαp : α / n < 1 / p) (hmu0 : 0 < mu) (hmu1 : mu < 1)
    (hrel : α / n - 1 / p = (mu - 1) / q) :
    CondPhi14 n α 0 mu (q / (1 - mu))
        (MusielakOrliczSeq.OrliczFun.power p hp.le) (MusielakOrliczSeq.OrliczFun.power q hq) ∧
      ∃ C₃ : ℝ≥0, 1 ≤ C₃ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        MemOrlicz (ofRealYoung (MusielakOrliczSeq.OrliczFun.power p hp.le)) f volume →
          MemCentralMorreyOrlicz (ofRealYoung (MusielakOrliczSeq.OrliczFun.power q hq)) mu
              (rieszPotentialReal α f) ∧
            centralMorreyOrliczENorm (ofRealYoung (MusielakOrliczSeq.OrliczFun.power q hq)) mu
                (rieszPotentialReal α f) ≤
              (C₃ : ℝ≥0∞) * eLuxemburgNorm
                (ofRealYoung (MusielakOrliczSeq.OrliczFun.power p hp.le)) f volume := by
  set Φp := MusielakOrliczSeq.OrliczFun.power p hp.le
  set Ψq := MusielakOrliczSeq.OrliczFun.power q hq
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hdiff_pos : 0 < 1 / p - α / n := sub_pos.2 hαp
  have hdiff_lt1 : 1 / p - α / n < 1 := by
    linarith [(div_lt_one hp0).2 hp, div_pos hα (hα.trans hαn)]
  have hC₁_ge1 : 1 ≤ q / (1 - mu) := by
    rw [← inv_div, show (1 - mu) / q = 1 / p - α / n by
      rw [show 1 - mu = -(mu - 1) by ring, neg_div, ← hrel]; ring]
    exact (one_le_inv₀ hdiff_pos).2 hdiff_lt1.le
  have hcond : CondPhi14 n α 0 mu (q / (1 - mu)) Φp Ψq := by
    refine ⟨hC₁_ge1, fun u hu ↦ ?_⟩
    have hfn : ∀ t ∈ Set.Ioi u, ENNReal.ofReal (t ^ (α / n - 1) * Φp.inv (t ^ (0 - 1 : ℝ))) =
        ENNReal.ofReal (t ^ (α / n - 1 / p - 1)) := fun t ht ↦ by
      have ht0 : 0 < t := hu.trans ht
      rw [MusielakOrliczSeq.OrliczFun.inv_power p hp.le (Real.rpow_nonneg ht0.le _),
        ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]; congr 2; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hfn,
      TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hu,
      MusielakOrliczSeq.OrliczFun.inv_power q hq (Real.rpow_nonneg hu.le _),
      ← Real.rpow_mul hu.le]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    rw [show α / n - 1 / p - 1 + 1 = -(1 - mu) / q by rw [sub_add_cancel, hrel]; ring,
      show (mu - 1) * (1 / q) = -(1 - mu) / q by ring]
    field_simp [(sub_pos.2 hmu1).ne', hq0.ne']
  have hΔ : SatisfiesPaperDelta2 (youngComplement (ofRealYoung Φp)) := by
    rw [satisfiesPaperDelta2_youngComplement_iff (isYoungFunction_ofRealYoung _),
      satisfiesDelta2_iff]
    set r : ℝ := 1 / (p - 1); set K : ℝ≥0 := (2 : ℝ≥0) ^ (r + 1)
    refine ⟨K, fun s ↦ ?_⟩
    rw [youngComplement_apply, youngComplement_apply, ENNReal.mul_iSup]; refine iSup_le fun t ↦ ?_
    set u : ℝ≥0 := t / (2 : ℝ≥0) ^ r
    have hu_eq : (2 : ℝ≥0) ^ r * u = t := mul_div_cancel₀ _ (NNReal.rpow_pos zero_lt_two).ne'
    have hrp : r * p = r + 1 := by dsimp [r]; field_simp [(sub_pos.2 hp).ne']; ring
    have hΦ_t : ofRealYoung Φp t = (K : ℝ≥0∞) * ofRealYoung Φp u := by
      simp only [Φp, ofRealYoung_apply, MusielakOrliczSeq.OrliczFun.power_apply]
      rw [← hu_eq, NNReal.coe_mul, Real.mul_rpow (NNReal.coe_nonneg _) u.coe_nonneg,
        NNReal.coe_rpow, NNReal.coe_ofNat, ← Real.rpow_mul zero_le_two, hrp,
        ← (show (K : ℝ) = (2 : ℝ) ^ (r + 1) by simp [K]),
        ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    have hK_nn : K = (2 : ℝ≥0) ^ r * 2 := by
      dsimp [K]; rw [NNReal.rpow_add two_ne_zero, NNReal.rpow_one]
    have hmul_eq :
        (t : ℝ≥0∞) * ((2 * s : ℝ≥0) : ℝ≥0∞) = (K : ℝ≥0∞) * ((u : ℝ≥0∞) * (s : ℝ≥0∞)) := by
      rw [← hu_eq, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat, hK_nn, ENNReal.coe_mul,
        ENNReal.coe_ofNat]; ring
    rw [hmul_eq, hΦ_t, ← ENNReal.mul_sub (fun _ _ ↦ ENNReal.coe_ne_top)]
    exact le_iSup (fun v : ℝ≥0 ↦ (K : ℝ≥0∞) * ((v : ℝ≥0∞) * (s : ℝ≥0∞) - ofRealYoung Φp v)) u
  exact ⟨hcond, remark2_strong hα hαn hmu0 hmu1 hcond hΔ⟩

/-- Power-function specialization from `L^p(ℝ^n)` into `M^{q, mu}(0)` stated directly on
`MeasureTheory.MemLp` and `MeasureTheory.eLpNorm`. -/
theorem remark2_power_memLp {n : ℕ} {α mu p q : ℝ} (hα : 0 < α) (hαn : α < (n : ℝ))
    (hp : 1 < p) (hq : 1 ≤ q) (hαp : α / n < 1 / p) (hmu0 : 0 < mu) (hmu1 : mu < 1)
    (hrel : α / n - 1 / p = (mu - 1) / q) :
    ∃ C₃ : ℝ≥0, 1 ≤ C₃ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemLp f (ENNReal.ofReal p) volume →
        MemCentralMorreyOrlicz (powerYoung q) mu (rieszPotentialReal α f) ∧
          centralMorreyOrliczENorm (powerYoung q) mu (rieszPotentialReal α f) ≤
            (C₃ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hpow : ∀ {r : ℝ} (hr : 1 ≤ r),
      ofRealYoung (MusielakOrliczSeq.OrliczFun.power r hr) = powerYoung r := fun {r} hr ↦ by
    ext t
    rw [ofRealYoung_apply, MusielakOrliczSeq.OrliczFun.power_apply, powerYoung_apply,
      ← ENNReal.ofReal_rpow_of_nonneg t.coe_nonneg (zero_le_one.trans hr),
      ENNReal.ofReal_coe_nnreal]
  obtain ⟨_, C₃, hC₃, hbound⟩ := remark2_power hα hαn hp hq hαp hmu0 hmu1 hrel
  refine ⟨C₃, hC₃, fun f hf ↦ ?_⟩
  obtain ⟨hm, hle⟩ := hbound f
    ((hpow hp.le).symm ▸ (memOrlicz_powerYoung_iff hp.le).2 hf)
  rw [hpow hq] at hm
  rw [hpow hq, hpow hp.le, eLuxemburgNorm_powerYoung hp.le hf.aestronglyMeasurable] at hle
  exact ⟨hm, hle⟩

private lemma rieszPotentialReal_ball_indicator_ge {n : ℕ} {α : ℝ} (hα : 0 < α)
    (hαn : α < (n : ℝ)) {x₀ : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball x₀ r₀) :
    2 ^ (α - n) * unitBallVolume n * r₀ ^ α ≤
      rieszPotentialReal α ((Metric.ball x₀ r₀).indicator 1) x := by
  have hn : 0 < n := Nat.cast_pos.1 (hα.trans hαn)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, by
    intro h; have := congrArg (fun v ↦ v ⟨0, hn⟩) h; simp at this⟩⟩
  have hae_ne : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r₀)), y ≠ x :=
    ae_restrict_of_ae (ae_iff.2 (by simp [measure_singleton x]))
  have hint_ball : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (α - n))
      (Metric.ball x₀ r₀) := by
    have hκ0 : 0 < α / n := div_pos hα (Nat.cast_pos.2 hn)
    have hsub := TauCeti.setLIntegral_enorm_sub_rpow_le (μ := volume) (Ω := Metric.ball x₀ r₀)
      hκ0 ((div_le_one (hα.trans hαn)).2 hαn.le) measurableSet_ball x
    rw [finrank_euclideanSpace_fin] at hsub
    have hexp : (n : ℝ) * (α / n - 1) = α - n := by field_simp [(hα.trans hαn).ne']
    refine ⟨((continuous_const.sub continuous_id).norm.measurable.pow_const
      _).aestronglyMeasurable.restrict, ?_⟩
    refine (?_ : ∫⁻ y in Metric.ball x₀ r₀, ‖x - y‖ₑ ^ (α - n) < ∞).trans_eq'
      (lintegral_congr_ae (hae_ne.mono fun y hyx ↦ ?_))
    · simp_rw [← hexp]
      exact hsub.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2
        (ENNReal.rpow_ne_top_of_nonneg hκ0.le measure_ball_lt_top.ne)))
    · have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 hyx.symm
      dsimp only; rw [Real.eNorm_of_nonneg (Real.rpow_nonneg hpos.le _),
        ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm]
  have hpt : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r₀)),
      (2 * r₀) ^ (α - n) ≤ ‖x - y‖ ^ (α - n) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, hae_ne] with y hy hyx
    refine Real.rpow_le_rpow_of_nonpos (norm_sub_pos_iff.2 hyx.symm) ?_ (sub_nonpos.2 hαn.le)
    rw [← dist_eq_norm]; exact ((dist_triangle x x₀ y).trans (add_le_add (mem_ball.1 hx).le
      (mem_ball_comm.1 hy).le)).trans_eq (two_mul r₀).symm
  have heq : rieszPotentialReal α ((Metric.ball x₀ r₀).indicator 1) x =
      ∫ y in Metric.ball x₀ r₀, ‖x - y‖ ^ (α - n) := by
    rw [rieszPotentialReal_def, ← integral_indicator measurableSet_ball]
    congr 1; ext y; by_cases hy : y ∈ Metric.ball x₀ r₀ <;> simp [hy]
  have hge := setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ball_lt_top.ne))
    hint_ball hpt
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume.addHaar_ball_center x₀ r₀,
    ball_volume_toReal_eq hr₀] at hge
  refine heq ▸ hge.trans_eq' ?_; rw [Real.mul_rpow zero_le_two hr₀.le]
  calc r₀ ^ n * unitBallVolume n * (2 ^ (α - n) * r₀ ^ (α - n))
      = 2 ^ (α - n) * (r₀ ^ (α - n) * r₀ ^ n) * unitBallVolume n := by ring
    _ = 2 ^ (α - n) * unitBallVolume n * r₀ ^ α := by
      rw [← Real.rpow_natCast r₀ n, ← Real.rpow_add hr₀, sub_add_cancel]; ring

private lemma eLuxemburgNorm_ball_indicator_ge {n : ℕ} (Ψ : MusielakOrliczSeq.OrliczFun)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_meas : MeasurableSet S)
    (hS_pos : 0 < volume S) (hS_lt : volume S < ∞) {c : ℝ} (hc : 0 < c)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    (hg : ∀ x ∈ S, c ≤ ‖g x‖) :
    ENNReal.ofReal (c / Ψ.inv ((volume S).toReal)⁻¹) ≤
      eLuxemburgNorm (ofRealYoung Ψ) g volume := by
  have hΨ := isYoungFunction_ofRealYoung Ψ
  have hS_real := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  by_contra! hlt
  lift eLuxemburgNorm (ofRealYoung Ψ) g volume to ℝ≥0 using
    (hlt.trans ENNReal.ofReal_lt_top).ne with d hd
  have hd_pos : 0 < d := by
    by_contra! hd0; rw [le_antisymm hd0 zero_le, ENNReal.coe_zero] at hd
    exact hS_pos.ne' (measure_mono_null (fun x hx ↦ (hc.trans_le (hg x hx)).ne')
      (ae_iff.1 ((eLuxemburgNorm_eq_zero_iff hΨ hg_meas).1 hd.symm)))
  have h1 : ENNReal.ofReal (Ψ (c / d)) * volume S ≤ 1 := calc
    ENNReal.ofReal (Ψ (c / d)) * volume S = ∫⁻ _ in S, ENNReal.ofReal (Ψ (c / d)) :=
      (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in S, ofRealYoung Ψ (‖g x‖₊ / d) := setLIntegral_mono' hS_meas fun x hx ↦ by
        rw [ofRealYoung_apply]; exact ENNReal.ofReal_le_ofReal (Ψ.monotoneOn
          (mem_Ici.2 (div_nonneg hc.le d.coe_nonneg)) (mem_Ici.2 (NNReal.coe_nonneg _))
          (div_le_div_of_nonneg_right (by simpa [coe_nnNorm] using hg x hx) d.coe_nonneg))
    _ ≤ ∫⁻ x, ofRealYoung Ψ (‖g x‖₊ / d) := setLIntegral_le_lintegral _ _
    _ ≤ 1 := (eLuxemburgNorm_le_coe_iff hΨ hg_meas hd_pos).1 hd.symm.le
  rw [← ENNReal.ofReal_toReal hS_lt.ne,
    ← ENNReal.ofReal_mul (Ψ.nonneg (div_nonneg hc.le d.coe_nonneg)), ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff zero_le_one, ← le_div_iff₀ hS_real, one_div,
    ← Ψ.le_inv_iff (inv_nonneg.2 hS_real.le) (div_nonneg hc.le d.coe_nonneg),
    div_le_iff₀ (NNReal.coe_pos.2 hd_pos), ← div_le_iff₀'
    (Ψ.inv_pos_of_pos (inv_pos.2 hS_real))] at h1
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff
    (div_pos hc (Ψ.inv_pos_of_pos (inv_pos.2 hS_real)))] at hlt
  exact hlt.not_ge h1

/-- Upper bound on the central Morrey–Orlicz seminorm of the shifted unit-ball indicator
`shiftedUnitBallIndicator n hn R` for `0 ≤ lam` and `1 < R` in terms of the volume of the inner
ball `Metric.ball 0 (R - 1)` and `unitBallVolume n`. -/
theorem centralMorreyOrliczENorm_shiftedUnitBallIndicator_le {n : ℕ} (hn : 0 < n)
    (Φ : MusielakOrliczSeq.OrliczFun) {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 1 < R) :
    centralMorreyOrliczENorm (ofRealYoung Φ) lam (shiftedUnitBallIndicator n hn R) ≤
      (ENNReal.ofReal (Φ.inv
        ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R - 1))).toReal ^
          lam / unitBallVolume n)))⁻¹ := by
  have hΦ := isYoungFunction_ofRealYoung Φ
  set x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ R
  have hx₀ : ‖x₀‖ = R := by
    simp [x₀, EuclideanSpace.single, PiLp.norm_single, abs_of_pos (zero_lt_one.trans hR)]
  set B₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x₀ 1
  have hB₁_vol : volume B₁ = ENNReal.ofReal (unitBallVolume n) := by
    simp [B₁, volume.addHaar_ball_center x₀ 1, ball_volume_eq_ofReal zero_lt_one]
  have hV_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R - 1)) =
      ENNReal.ofReal ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R - 1))).toReal) :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  rw [centralMorreyOrliczENorm_le_iff]; intro r hr
  rcases le_or_gt r (R - 1) with hr_le | hr_gt
  · have hae : shiftedUnitBallIndicator n hn R =ᵐ[volume.restrict (Metric.ball 0 r)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hnot : x ∉ B₁ := fun hxB ↦ by
        rw [mem_ball_zero_iff] at hx; rw [mem_ball, dist_eq_norm] at hxB
        have htr := norm_sub_norm_le x₀ x; rw [norm_sub_rev, hx₀] at htr; linarith
      simp [shiftedUnitBallIndicator_apply, B₁, x₀, hnot]
    rw [centralMorreyBallENorm_congr_ae hae, centralMorreyBallENorm_zero_of_map_zero hΦ.map_zero]
    exact zero_le
  · have hne : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ B₁).Nonempty := by
      let s : ℝ := (R - 1 + min r (R + 1)) / 2
      have hmin_gt : R - 1 < min r (R + 1) := lt_min hr_gt (by linarith)
      have hsub_eq : EuclideanSpace.single ⟨0, hn⟩ s - x₀ =
          EuclideanSpace.single ⟨0, hn⟩ (s - R) := by
        ext i; simp [x₀, PiLp.sub_apply, EuclideanSpace.single]; split_ifs <;> ring
      refine ⟨EuclideanSpace.single ⟨0, hn⟩ s, ?_, ?_⟩
      · rw [mem_ball_zero_iff, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
          abs_of_nonneg (by dsimp only [s]; linarith [hR, hmin_gt])]
        dsimp only [s]; linarith [min_le_left r (R + 1), hr_gt]
      · rw [mem_ball, dist_eq_norm, hsub_eq, EuclideanSpace.single, PiLp.norm_single,
          Real.norm_eq_abs, abs_lt]
        constructor <;> (dsimp only [s]; linarith [hmin_gt, min_le_right r (R + 1)])
    rw [shiftedUnitBallIndicator_def, centralMorreyBallENorm_indicator_one hΦ lam hr
      measurableSet_ball.nullMeasurableSet
      ((isOpen_ball.inter isOpen_ball).measure_pos volume hne)]
    refine ENNReal.inv_le_inv.2 ?_
    rw [show ENNReal.ofReal (Φ.inv ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n))
        (R - 1))).toReal ^ lam / unitBallVolume n)) = youngInv (ofRealYoung Φ)
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R - 1)) ^ lam / volume B₁) by
      rw [hV_eq, hB₁_vol, ENNReal.ofReal_rpow_of_pos (ball_volume_toReal_pos (sub_pos.2 hR)),
        ← ENNReal.ofReal_div_of_pos (unitBallVolume_pos n), youngInv_ofRealYoung,
        ENNReal.toReal_ofReal (ball_volume_toReal_pos (sub_pos.2 hR)).le]]
    exact monotone_youngInv (ofRealYoung Φ) ((ENNReal.div_le_div_right (ENNReal.rpow_le_rpow
      (measure_mono (Metric.ball_subset_ball hr_gt.le)) hlam) _).trans
      (ENNReal.div_le_div_left (measure_mono inter_subset_right) _))

/-- Uniform positive lower bound on the Orlicz Luxemburg norm of the Riesz potential of the
shifted unit-ball indicator `shiftedUnitBallIndicator n hn R` when `0 < α < n`. -/
theorem eLuxemburgNorm_riesz_shiftedUnitBallIndicator_ge {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα : 0 < α) (hαn : α < (n : ℝ)) (Ψ : MusielakOrliczSeq.OrliczFun) (R : ℝ) :
    ENNReal.ofReal (2 ^ (α - n) * unitBallVolume n / Ψ.inv (unitBallVolume n)⁻¹) ≤
      eLuxemburgNorm (ofRealYoung Ψ)
        (rieszPotentialReal α (shiftedUnitBallIndicator n hn R)) volume := by
  have hc₀_pos : 0 < 2 ^ (α - n) * unitBallVolume n :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (unitBallVolume_pos n)
  set xR : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ R
  have hfR_meas : AEStronglyMeasurable (shiftedUnitBallIndicator n hn R) volume := by
    rw [shiftedUnitBallIndicator_def]
    exact aestronglyMeasurable_const.indicator measurableSet_ball
  have hI_ge := eLuxemburgNorm_ball_indicator_ge Ψ measurableSet_ball
    (Metric.measure_ball_pos volume xR zero_lt_one) measure_ball_lt_top hc₀_pos
    (aestronglyMeasurable_rieszPotentialReal α hfR_meas)
    (g := rieszPotentialReal α (shiftedUnitBallIndicator n hn R)) fun x hx ↦ by
      have h1 := rieszPotentialReal_ball_indicator_ge hα hαn zero_lt_one hx
      rw [Real.one_rpow, mul_one] at h1
      exact (show (Metric.ball xR 1).indicator 1 = shiftedUnitBallIndicator n hn R from
        (shiftedUnitBallIndicator_def n hn R).symm) ▸ h1 |>.trans (le_abs_self _)
  rwa [show (volume (Metric.ball xR 1)).toReal = unitBallVolume n by
    rw [volume.addHaar_ball_center xR 1, ball_volume_toReal_eq zero_lt_one, one_pow, one_mul]]
    at hI_ge

private lemma centralMorreyOrliczENorm_riesz_indicator_ge {n : ℕ} {α lam : ℝ} (hα : 0 < α)
    (hαn : α < (n : ℝ)) (Ψ : MusielakOrliczSeq.OrliczFun) (x₀ : EuclideanSpace ℝ (Fin n))
    {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : 0 < R) (hsub : Metric.ball x₀ r₀ ⊆ Metric.ball 0 R) :
    ENNReal.ofReal (2 ^ (α - n) * unitBallVolume n * r₀ ^ α) * (ENNReal.ofReal (Ψ.inv
        ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal ^ lam /
          (r₀ ^ n * unitBallVolume n))))⁻¹ ≤
      centralMorreyOrliczENorm (ofRealYoung Ψ) lam
        (rieszPotentialReal α ((Metric.ball x₀ r₀).indicator 1)) := by
  have hΨ := isYoungFunction_ofRealYoung Ψ
  refine le_trans ?_ (centralMorreyBallENorm_le_centralMorreyOrliczENorm (ofRealYoung Ψ) lam hR _)
  set m : ℝ := 2 ^ (α - n) * unitBallVolume n * r₀ ^ α
  have hm_pos : 0 < m := mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (unitBallVolume_pos n)) (Real.rpow_pos_of_pos hr₀ α)
  have hpt : ∀ x ∈ Metric.ball x₀ r₀,
      ‖m * (Metric.ball x₀ r₀).indicator (fun _ ↦ (1 : ℝ)) x‖₊ ≤
        ‖rieszPotentialReal α ((Metric.ball x₀ r₀).indicator 1) x‖₊ := fun x hx ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, indicator_of_mem hx, mul_one,
      Real.norm_of_nonneg hm_pos.le]
    exact (rieszPotentialReal_ball_indicator_ge hα hαn hr₀ hx).trans (le_abs_self _)
  have hmono := centralMorreyBallENorm_mono_ae (lam := lam) (r := R) hΨ.monotone (by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x _
    by_cases hx1 : x ∈ Metric.ball x₀ r₀
    · exact hpt x hx1
    · simp [hx1])
  have hsc := centralMorreyBallENorm_const_smul hΨ lam R m
    ((Metric.ball x₀ r₀).indicator (fun _ ↦ (1 : ℝ)))
  change centralMorreyBallENorm (ofRealYoung Ψ) lam R
      (fun x ↦ m * (Metric.ball x₀ r₀).indicator (fun _ ↦ (1 : ℝ)) x) =
      ‖m‖ₑ * centralMorreyBallENorm (ofRealYoung Ψ) lam R
        ((Metric.ball x₀ r₀).indicator (fun _ ↦ (1 : ℝ))) at hsc
  have hinter_pos := (isOpen_ball.inter isOpen_ball).measure_pos volume
    ⟨x₀, hsub (mem_ball_self hr₀), mem_ball_self hr₀⟩
  rw [hsc, Real.eNorm_of_nonneg hm_pos.le, centralMorreyBallENorm_indicator_one hΨ lam hR
    measurableSet_ball.nullMeasurableSet hinter_pos] at hmono
  refine hmono.trans_eq' ?_; congr 2
  rw [inter_eq_right.2 hsub,
    show volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) =
      ENNReal.ofReal ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal) from
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm,
    volume.addHaar_ball_center x₀ r₀, ball_volume_eq_ofReal hr₀,
    ENNReal.ofReal_rpow_of_pos (ball_volume_toReal_pos hR),
    ← ENNReal.ofReal_div_of_pos (mul_pos (pow_pos hr₀ n) (unitBallVolume_pos n)),
    youngInv_ofRealYoung, ENNReal.toReal_ofReal (ball_volume_toReal_pos hR).le]

/-- For `0 < lam` and `mu = 0`, the integral condition `CondOrlicz15_2 n α lam 0 C₂ Φ Ψ` never
holds for any Orlicz functions `Φ` and `Ψ`. -/
theorem remark3_not_condOrlicz15_2 {n : ℕ} {α lam C₂ : ℝ} (hlam : 0 < lam)
    (Φ Ψ : MusielakOrliczSeq.OrliczFun) : ¬ CondOrlicz15_2 n α lam 0 C₂ Φ Ψ := by
  intro h; have hC₂ : 0 < C₂ := zero_lt_one.trans_le h.1
  obtain ⟨r, hr_gt, hr1⟩ := ((tendsto_atTop.1 (Φ.tendsto_inv_atTop.comp
    (tendsto_rpow_atTop hlam)) (C₂ * Ψ.inv 1 + 1)).and (eventually_gt_atTop (1 : ℝ))).exists
  dsimp only [Function.comp_apply] at hr_gt
  have hcond := le_self_add.trans (h.2 1 r zero_lt_one hr1)
  simp only [Real.one_rpow, one_mul, div_one, Real.rpow_zero] at hcond
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₂.le (Ψ.inv_nonneg 1))] at hcond; linarith

/-- For `0 < lam` and `mu = 0`, the global integral condition `CondOrlicz15 n α lam 0 C₄ Φ Ψ`
never holds for any Orlicz functions `Φ` and `Ψ`. -/
theorem remark3_not_condOrlicz15 {n : ℕ} {α lam C₄ : ℝ} (hlam : 0 < lam)
    (Φ Ψ : MusielakOrliczSeq.OrliczFun) : ¬ CondOrlicz15 n α lam 0 C₄ Φ Ψ := by
  intro h; have hC₄ : 0 < C₄ := h.pos
  have hc_pos : 0 < min (1 : ℝ) (2 ^ (α / n - 1)) :=
    lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _)
  have htend := tendsto_const_nhds.pos_mul_atTop hc_pos
    (Φ.tendsto_inv_atTop.comp ((tendsto_rpow_atTop hlam).atTop_div_const zero_lt_two))
  obtain ⟨r, hr_gt, hr0⟩ := ((tendsto_atTop.1 htend (C₄ * Ψ.inv 1 + 1)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  dsimp only [Function.comp_apply] at hr_gt
  have hcond := ((setLIntegral_Ioc_one_two_inv_ge Φ (s := α / n - 1)
    (Real.rpow_nonneg hr0.le lam)).trans (lintegral_mono_set Set.Ioc_subset_Ioi_self)).trans
    (h 1 r zero_lt_one hr0)
  simp only [Real.rpow_zero, div_one] at hcond
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₄.le (Ψ.inv_nonneg 1))] at hcond; linarith

/-- For `0 < α < n` and `0 < lam`, the Riesz potential `rieszPotentialReal α` is never bounded
from the central Morrey–Orlicz space `M^{Φ, lam}(0)` into the Orlicz space `L^Ψ(ℝ^n)`. -/
theorem remark3_unbounded {n : ℕ} {α lam : ℝ} (hα : 0 < α) (hαn : α < (n : ℝ))
    (hlam0 : 0 < lam) (Φ Ψ : MusielakOrliczSeq.OrliczFun) :
    ¬ ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung Φ) lam f →
        eLuxemburgNorm (ofRealYoung Ψ) (rieszPotentialReal α f) volume ≤
          (C : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) lam f := by
  rintro ⟨C, hC⟩; have hn : 0 < n := Nat.cast_pos.1 (hα.trans hαn)
  have hΦ := isYoungFunction_ofRealYoung Φ
  set c₀ : ℝ := 2 ^ (α - n) * unitBallVolume n
  have hc₀_pos : 0 < c₀ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (unitBallVolume_pos n)
  set lhs₀ : ℝ := c₀ / Ψ.inv (unitBallVolume n)⁻¹
  have hlhs_pos : 0 < lhs₀ :=
    div_pos hc₀_pos (Ψ.inv_pos_of_pos (inv_pos.2 (unitBallVolume_pos n)))
  have htend : Tendsto (fun R : ℝ ↦ Φ.inv ((R - 1) ^ (lam * n) * unitBallVolume n ^ (lam - 1)))
      atTop atTop :=
    Φ.tendsto_inv_atTop.comp (((tendsto_rpow_atTop (mul_pos hlam0 (Nat.cast_pos.2 hn))).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))).atTop_mul_const
      (Real.rpow_pos_of_pos (unitBallVolume_pos n) _))
  obtain ⟨R, hR_gt, hR2⟩ := ((tendsto_atTop.1 htend ((C : ℝ) / lhs₀ + 1)).and
    (eventually_ge_atTop (2 : ℝ))).exists
  have hR1 : 1 < R := by linarith
  have hR1_pos : 0 < R - 1 := sub_pos.2 hR1
  have hfR := memCentralMorreyOrlicz_shiftedUnitBallIndicator hn hΦ hlam0.le hR1
  have hI_ge := eLuxemburgNorm_riesz_shiftedUnitBallIndicator_ge hn hα hαn Ψ R
  have hcomb : ENNReal.ofReal lhs₀ ≤ (C : ℝ≥0∞) *
      (ENNReal.ofReal (Φ.inv ((R - 1) ^ (lam * n) * unitBallVolume n ^ (lam - 1))))⁻¹ := by
    refine hI_ge.trans ((hC _ hfR).trans (mul_le_mul_of_nonneg_left
      ((centralMorreyOrliczENorm_shiftedUnitBallIndicator_le hn Φ hlam0.le hR1).trans_eq ?_)
      zero_le))
    rw [ball_volume_toReal_rpow_div_unitBallVolume hR1_pos]
  have harg_pos := Φ.inv_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hR1_pos (lam * n))
    (Real.rpow_pos_of_pos (unitBallVolume_pos n) (lam - 1)))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_inv_of_pos harg_pos,
    ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (inv_nonneg.2 harg_pos.le)),
    ← div_eq_mul_inv, le_div_iff₀ harg_pos, ← le_div_iff₀' hlhs_pos] at hcomb
  linarith

/-- Along the diagonal `0 < lam = mu < 1` with `0 < n` and `0 < α`, the integral condition
`CondOrlicz15_2 n α lam lam C₂ Φ Ψ` never holds for any Orlicz functions `Φ` and `Ψ`. -/
theorem remark4_not_condOrlicz15_2 {n : ℕ} (hn : 0 < n) {α lam C₂ : ℝ}
    (hα : 0 < α) (hlam0 : 0 < lam) (hlam1 : lam < 1) (Φ Ψ : MusielakOrliczSeq.OrliczFun) :
    ¬ CondOrlicz15_2 n α lam lam C₂ Φ Ψ := by
  intro h; have hC₂ : 0 < C₂ := zero_lt_one.trans_le h.1
  have htend := (tendsto_rpow_atTop (div_pos hα (Nat.cast_pos.2 hn))).atTop_mul_const
    (Φ.inv_pos_of_pos zero_lt_one)
  obtain ⟨u, hu_gt, hu1⟩ := ((tendsto_atTop.1 htend (C₂ * Ψ.inv 1 + 1)).and
    (eventually_gt_atTop (1 : ℝ))).exists
  have hu0 : 0 < u := zero_lt_one.trans hu1
  have hur : u < u ^ (1 / lam) := by
    nth_rw 1 [← Real.rpow_one u]
    exact Real.rpow_lt_rpow_of_exponent_lt hu1 ((one_lt_div hlam0).2 hlam1)
  have hrlam : (u ^ (1 / lam)) ^ lam / u = 1 := by
    rw [← Real.rpow_mul hu0.le, one_div_mul_cancel hlam0.ne', Real.rpow_one, div_self hu0.ne']
  have hcond := le_self_add.trans (h.2 u (u ^ (1 / lam)) hu0 hur)
  rw [hrlam, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₂.le (Ψ.inv_nonneg 1))] at hcond; linarith

/-- Along the diagonal `0 < lam < 1` with `0 < α < n`, if `Φ.inv t / Ψ.inv t` is bounded away from
zero on a punctured right neighborhood of `0`, then `rieszPotentialReal α` is not bounded from
`M^{Φ, lam}(0)` into `M^{Ψ, lam}(0)`. -/
theorem remark4_unbounded_of_liminf_pos {n : ℕ} {α lam : ℝ} (hα : 0 < α) (hαn : α < (n : ℝ))
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {Φ Ψ : MusielakOrliczSeq.OrliczFun}
    (hlim : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ t in 𝓝[>] 0, c₀ ≤ Φ.inv t / Ψ.inv t) :
    ¬ ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung Φ) lam f →
        centralMorreyOrliczENorm (ofRealYoung Ψ) lam (rieszPotentialReal α f) ≤
          (C : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) lam f := by
  rintro ⟨C, hC⟩; obtain ⟨c₀, hc₀_pos, hev⟩ := hlim
  have hn : 0 < n := Nat.cast_pos.1 (hα.trans hαn); have hΦ := isYoungFunction_ofRealYoung Φ
  set c₁ : ℝ := 2 ^ (α - n) * unitBallVolume n
  have hc₁_pos : 0 < c₁ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (unitBallVolume_pos n)
  have htend_arg :
      Tendsto (fun t : ℝ ↦ (t ^ n * unitBallVolume n) ^ (lam - 1)) atTop (𝓝[>] 0) := by
    rw [show (fun t : ℝ ↦ (t ^ n * unitBallVolume n) ^ (lam - 1)) =
        fun t ↦ (t ^ n * unitBallVolume n) ^ (-(1 - lam)) by ext t; ring_nf]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_rpow_neg_atTop (sub_pos.2 hlam1)).comp
        ((tendsto_pow_atTop hn.ne').atTop_mul_const (unitBallVolume_pos n)))
      (eventually_atTop.2 ⟨1, fun t ht ↦ Real.rpow_pos_of_pos
        (mul_pos (pow_pos (zero_lt_one.trans_le ht) n) (unitBallVolume_pos n)) _⟩)
  obtain ⟨t, ht_big, hratio, ht1⟩ := ((tendsto_atTop.1 (tendsto_rpow_atTop hα)
    ((C : ℝ) / (c₁ * c₀) + 1)).and
      ((htend_arg.eventually hev).and (eventually_ge_atTop (1 : ℝ)))).exists
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  set f : EuclideanSpace ℝ (Fin n) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t).indicator 1
  set u := (t ^ n * unitBallVolume n) ^ (lam - 1)
  have hf_norm :
      centralMorreyOrliczENorm (ofRealYoung Φ) lam f = (ENNReal.ofReal (Φ.inv u))⁻¹ := by
    rw [show f = (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t).indicator (fun _ ↦ (1 : ℝ))
        from rfl, lemma1_iii_global hΦ hlam0.le hlam1.le ht0, ball_volume_eq_ofReal ht0,
      ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos ht0 n) (unitBallVolume_pos n)),
      youngInv_ofRealYoung]
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (mul_pos (pow_pos ht0 n) (unitBallVolume_pos n)) _
  have hf_mem : MemCentralMorreyOrlicz (ofRealYoung Φ) lam f :=
    ⟨(locallyIntegrable_const 1).indicator measurableSet_ball, hf_norm.symm ▸
      ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (Φ.inv_pos_of_pos hu_pos))⟩
  have hI_ge :=
    centralMorreyOrliczENorm_riesz_indicator_ge hα hαn (lam := lam) Ψ 0 ht0 ht0 Subset.rfl
  rw [ball_volume_toReal_eq ht0,
    ← Real.rpow_sub_one (mul_pos (pow_pos ht0 n) (unitBallVolume_pos n)).ne'] at hI_ge
  have hcomb := hI_ge.trans ((hC f hf_mem).trans (mul_le_mul_of_nonneg_left hf_norm.le zero_le))
  have hΦ_pos := Φ.inv_pos_of_pos hu_pos; have hΨ_pos := Ψ.inv_pos_of_pos hu_pos
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_inv_of_pos hΨ_pos,
    ← ENNReal.ofReal_inv_of_pos hΦ_pos, ← ENNReal.ofReal_mul (mul_pos hc₁_pos
      (Real.rpow_pos_of_pos ht0 α)).le, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (inv_nonneg.2 hΦ_pos.le)),
    ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hΨ_pos hΦ_pos] at hcomb
  have hbad : c₁ * c₀ * t ^ α ≤ C := calc
    c₁ * c₀ * t ^ α ≤ c₁ * t ^ α * (Φ.inv u / Ψ.inv u) := by
      rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ (C * Ψ.inv u) / Ψ.inv u := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hcomb hΨ_pos.le
    _ = C := mul_div_cancel_right₀ _ hΨ_pos.ne'
  rw [← le_div_iff₀' (mul_pos hc₁_pos hc₀_pos)] at hbad; linarith

/-- Along the diagonal `0 < lam < 1` with `0 < α < n`, if
`0 < Filter.liminf (fun t ↦ ENNReal.ofReal (Φ.inv t / Ψ.inv t)) (𝓝[>] 0)`, then
`rieszPotentialReal α` is not bounded from `M^{Φ, lam}(0)` into `M^{Ψ, lam}(0)`. -/
theorem remark4_unbounded_of_filter_liminf_pos {n : ℕ} {α lam : ℝ} (hα : 0 < α)
    (hαn : α < (n : ℝ)) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {Φ Ψ : MusielakOrliczSeq.OrliczFun}
    (hlim : 0 < Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (Φ.inv t / Ψ.inv t)) (𝓝[>] 0)) :
    ¬ ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung Φ) lam f →
        centralMorreyOrliczENorm (ofRealYoung Ψ) lam (rieszPotentialReal α f) ≤
          (C : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) lam f := by
  obtain ⟨y, hy0, hyL⟩ := exists_between hlim
  have hy_top : y ≠ ∞ := (hyL.trans_le le_top).ne
  refine remark4_unbounded_of_liminf_pos hα hαn hlam0 hlam1
    ⟨y.toReal, ENNReal.toReal_pos hy0.ne' hy_top, ?_⟩
  filter_upwards [Filter.eventually_lt_of_lt_liminf hyL] with t ht
  rw [← ENNReal.ofReal_toReal hy_top] at ht
  by_contra! hlt; exact (ht.trans_le (ENNReal.ofReal_le_ofReal hlt.le)).false

/-- Along the diagonal `0 < lam < 1` with `0 < α < n`, if `Φ.inv t / Ψ.inv t → ∞` as `t → ∞`, then
`rieszPotentialReal α` is not bounded from `M^{Φ, lam}(0)` into `M^{Ψ, lam}(0)`. -/
theorem remark4_unbounded_of_tendsto_top {n : ℕ} {α lam : ℝ} (hα : 0 < α) (hαn : α < (n : ℝ))
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {Φ Ψ : MusielakOrliczSeq.OrliczFun}
    (hlim : Tendsto (fun t ↦ Φ.inv t / Ψ.inv t) atTop atTop) :
    ¬ ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung Φ) lam f →
        centralMorreyOrliczENorm (ofRealYoung Ψ) lam (rieszPotentialReal α f) ≤
          (C : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) lam f := by
  rintro ⟨C, hC⟩; have hn : 0 < n := Nat.cast_pos.1 (hα.trans hαn)
  have hΦ := isYoungFunction_ofRealYoung Φ
  set c₁ : ℝ := 2 ^ (α - n) * unitBallVolume n
  have hc₁_pos : 0 < c₁ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (unitBallVolume_pos n)
  have htend_u : Tendsto (fun R : ℝ ↦ (R - 1) ^ (lam * n) * unitBallVolume n ^ (lam - 1))
      atTop atTop := ((tendsto_rpow_atTop (mul_pos hlam0 (Nat.cast_pos.2 hn))).comp
    (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))).atTop_mul_const
    (Real.rpow_pos_of_pos (unitBallVolume_pos n) _)
  obtain ⟨R, hR_gt, hR2⟩ := ((tendsto_atTop.1 (hlim.comp htend_u)
    (3 ^ n * (C : ℝ) / c₁ + 1)).and (eventually_ge_atTop (2 : ℝ))).exists
  dsimp only [Function.comp_apply] at hR_gt
  have hR1 : 1 < R := by linarith
  have hR1_pos : 0 < R - 1 := sub_pos.2 hR1
  set xR : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ R
  have hfR := memCentralMorreyOrlicz_shiftedUnitBallIndicator hn hΦ hlam0.le hR1
  have hsub : Metric.ball xR 1 ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1) := by
    intro x hx; rw [mem_ball_zero_iff]
    have hxR : ‖xR‖ = R := by
      dsimp [xR]; rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans hR1)]
    calc ‖x‖ ≤ ‖x - xR‖ + ‖xR‖ := norm_le_norm_sub_add x xR
      _ < 1 + R := add_lt_add_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using hx) hxR.le
      _ = R + 1 := add_comm _ _
  have hI_ge := centralMorreyOrliczENorm_riesz_indicator_ge hα hαn (lam := lam) Ψ xR zero_lt_one
    (by linarith) hsub
  simp only [Real.one_rpow, mul_one, one_pow, one_mul] at hI_ge
  set uR := (R - 1) ^ (lam * n) * unitBallVolume n ^ (lam - 1)
  have huR_eq : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R - 1))).toReal ^ lam /
      unitBallVolume n = uR := ball_volume_toReal_rpow_div_unitBallVolume hR1_pos lam
  have hVR_le : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1))).toReal ^ lam /
      unitBallVolume n ≤ 3 ^ n * uR := by
    rw [ball_volume_toReal_rpow_div_unitBallVolume (by linarith) lam]
    dsimp only [uR]; rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (unitBallVolume_pos n).le _)
    calc (R + 1) ^ (lam * n)
        ≤ (3 * (R - 1)) ^ (lam * n) := Real.rpow_le_rpow (by linarith) (by linarith)
          (mul_nonneg hlam0.le (Nat.cast_nonneg n))
      _ = 3 ^ (lam * n) * (R - 1) ^ (lam * n) := Real.mul_rpow (by norm_num) hR1_pos.le
      _ ≤ 3 ^ (n : ℝ) * (R - 1) ^ (lam * n) := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_of_le_one_left (Nat.cast_nonneg n) hlam1.le))
          (Real.rpow_nonneg hR1_pos.le _)
      _ = 3 ^ n * (R - 1) ^ (lam * n) := by rw [Real.rpow_natCast]
  have huR_pos : 0 < uR := mul_pos (Real.rpow_pos_of_pos hR1_pos _)
    (Real.rpow_pos_of_pos (unitBallVolume_pos n) _)
  have hPsi_le :
      Ψ.inv ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1))).toReal ^ lam /
        unitBallVolume n) ≤ 3 ^ n * Ψ.inv uR :=
    (orliczFun_inv_mono Ψ hVR_le).trans
      (orliczFun_inv_mul_le Ψ (one_le_pow₀ (by norm_num)) huR_pos.le)
  have hPhi_pos := Φ.inv_pos_of_pos huR_pos; have hPsi_pos := Ψ.inv_pos_of_pos huR_pos
  have h3Ψ_pos : 0 < (3 : ℝ) ^ n * Ψ.inv uR := mul_pos (pow_pos (by norm_num) n) hPsi_pos
  have hcomb : ENNReal.ofReal c₁ * (ENNReal.ofReal ((3 : ℝ) ^ n * Ψ.inv uR))⁻¹ ≤
      (C : ℝ≥0∞) * (ENNReal.ofReal (Φ.inv uR))⁻¹ := by
    refine le_trans (mul_le_mul_of_nonneg_left (ENNReal.inv_le_inv.2
      (ENNReal.ofReal_le_ofReal hPsi_le)) zero_le) ?_
    exact (shiftedUnitBallIndicator_def n hn R ▸ hI_ge).trans
      ((hC _ hfR).trans (mul_le_mul_of_nonneg_left
        ((centralMorreyOrliczENorm_shiftedUnitBallIndicator_le hn Φ hlam0.le hR1).trans_eq
          (by rw [huR_eq])) zero_le))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_inv_of_pos h3Ψ_pos,
    ← ENNReal.ofReal_inv_of_pos hPhi_pos, ← ENNReal.ofReal_mul hc₁_pos.le,
    ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (inv_nonneg.2 hPhi_pos.le)),
    ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ h3Ψ_pos hPhi_pos] at hcomb
  have hbad : Φ.inv uR / Ψ.inv uR ≤ 3 ^ n * (C : ℝ) / c₁ := by
    rw [div_le_iff₀ hPsi_pos, div_mul_eq_mul_div, le_div_iff₀' hc₁_pos]
    exact hcomb.trans_eq (by ring)
  linarith

/-- Along the diagonal `0 < lam < 1` with `0 < α < n`, if
`Filter.liminf (fun t ↦ ENNReal.ofReal (Φ.inv t / Ψ.inv t)) atTop = ∞`, then
`rieszPotentialReal α` is not bounded from `M^{Φ, lam}(0)` into `M^{Ψ, lam}(0)`. -/
theorem remark4_unbounded_of_filter_liminf_top {n : ℕ} {α lam : ℝ} (hα : 0 < α)
    (hαn : α < (n : ℝ)) (hlam0 : 0 < lam) (hlam1 : lam < 1) {Φ Ψ : MusielakOrliczSeq.OrliczFun}
    (hlim : Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (Φ.inv t / Ψ.inv t)) atTop = ∞) :
    ¬ ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung Φ) lam f →
        centralMorreyOrliczENorm (ofRealYoung Ψ) lam (rieszPotentialReal α f) ≤
          (C : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) lam f := by
  refine remark4_unbounded_of_tendsto_top hα hαn hlam0 hlam1 (tendsto_atTop.2 fun M ↦ ?_)
  filter_upwards [Filter.eventually_lt_of_lt_liminf
    (ENNReal.ofReal_lt_top.trans_eq hlim.symm)] with t ht
  by_contra! hlt; exact (ht.trans_le (ENNReal.ofReal_le_ofReal hlt.le)).false

/-- Along the diagonal `0 < lam < 1` with `0 < α < n`, for all `1 ≤ p` and `1 ≤ q`, the Riesz
potential `rieszPotentialReal α` is not bounded from `M^{p, lam}(0)` into `M^{q, lam}(0)`. -/
theorem remark4_unbounded_power {n : ℕ} {α lam p q : ℝ} (hα : 0 < α) (hαn : α < (n : ℝ))
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ¬ ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung (MusielakOrliczSeq.OrliczFun.power p hp)) lam f →
        centralMorreyOrliczENorm (ofRealYoung (MusielakOrliczSeq.OrliczFun.power q hq)) lam
            (rieszPotentialReal α f) ≤
          (C : ℝ≥0∞) * centralMorreyOrliczENorm
            (ofRealYoung (MusielakOrliczSeq.OrliczFun.power p hp)) lam f := by
  rcases le_or_gt q p with hqp | hpq
  · refine remark4_unbounded_of_liminf_pos hα hαn hlam0 hlam1 ⟨1, zero_lt_one, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [MusielakOrliczSeq.OrliczFun.inv_power p hp ht.1.le,
      MusielakOrliczSeq.OrliczFun.inv_power q hq ht.1.le]
    exact one_le_div (Real.rpow_pos_of_pos ht.1 _) |>.2
      (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le
        (one_div_le_one_div_of_le (zero_lt_one.trans_le hq) hqp))
  · refine remark4_unbounded_of_tendsto_top hα hαn hlam0 hlam1 ?_
    have hdiff : 0 < 1 / p - 1 / q :=
      sub_pos.2 (one_div_lt_one_div_of_lt (zero_lt_one.trans_le hp) hpq)
    refine (tendsto_rpow_atTop hdiff).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [MusielakOrliczSeq.OrliczFun.inv_power p hp ht.le,
      MusielakOrliczSeq.OrliczFun.inv_power q hq ht.le, ← Real.rpow_sub ht]

end Remarks

end Papers.arxiv_2302_09538
