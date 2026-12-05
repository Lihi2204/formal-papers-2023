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

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Power-Function Specialization of Riesz Potential Boundedness

This module formalizes the power-function specialization `Φ(u) = u ^ p`, `Ψ(u) = u ^ q`
(`1 < p, q < ∞`) of the integral compatibility conditions and Riesz potential boundedness in
central Morrey–Orlicz spaces, proved under standard Lean axioms.

## Main declarations

* **Young function and `Δ₂` identifications**: `ofRealYoung_power`,
  `satisfiesPaperDelta2_youngComplement_powerYoung`.
* **Exact parameter characterizations of integral conditions**: `condPhi14_power_iff`,
  `condOrlicz15_power_iff`, `condOrlicz15_2_power_iff`, and
  `condPhi14_and_condOrlicz15_2_power_iff`.
* **Strong boundedness in classical central Morrey spaces**: `power_bounded_of_le` and
  `power_bounded`.
* **Separation and zero-weight equivalence**: `power_condOrlicz15_2_not_condOrlicz15_witness`,
  `not_power_condOrlicz15_2_iff_condOrlicz15`,
  `not_power_condOrlicz15_2_iff_condOrlicz15_of_condPhi14`, and
  `condOrlicz15_2_iff_condOrlicz15_power_of_zero`.

## Source correspondence

Corresponds to `main.tex`, Section 2, lines 233–237
(power-function case `Φ(u) = u ^ p`, `Ψ(u) = u ^ q` of conditions `(1)`, `(2')`, `(2)` and
strong boundedness `I_α : M^{p, λ}(0) → M^{q, μ}(0)`).

## Formalization notes

In `main.tex:235–236`, the prose states that for `Φ(u) = u ^ p`
and `Ψ(u) = u ^ q` (`1 < p < q < ∞`), conditions `(2')` (`\eqref{Orlicz15-2}`) and `(2)`
(`\eqref{Orlicz15}`) are equivalent and yield `1 / q = 1 / p - α / n` and `λ / p = μ / q`. Under
the standing assumptions `0 < α < n`, `0 ≤ λ < 1`, `0 ≤ μ < 1`, and `1 < p < q < ∞`, condition
`(2)` is equivalent to `1 / q = 1 / p - α / n` and `λ / p = μ / q` (`condOrlicz15_power_iff`),
whereas `(1)` and `(2')` hold if and only if `p < n * (1 - λ) / α`,
`α / n + (λ - 1) / p = (μ - 1) / q`, and `1 / p - α / n ≤ 1 / q` (`condOrlicz15_2_power_iff`,
`condPhi14_and_condOrlicz15_2_power_iff`). Whenever `0 < λ < μ < 1` and `1 / p - α / n < 1 / q`,
`(1)` and `(2')` hold (yielding strong boundedness via `power_bounded_of_le`) while `(2)` fails,
as witnessed at `n = 2`, `α = 1`, `λ = 1 / 8`, `μ = 3 / 4`, `p = 3 / 2`, `q = 3` by
`power_condOrlicz15_2_not_condOrlicz15_witness`.
-/

public noncomputable section

namespace Papers.arxiv_2302_09538

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal NNReal

section PowerCase

/-- Lifting the bundled power Orlicz function `u ↦ u ^ p` (`1 ≤ p`) via `ofRealYoung` agrees
with `powerYoung p`. -/
@[simp]
theorem ofRealYoung_power (p : ℝ) (hp : 1 ≤ p) :
    ofRealYoung (MusielakOrliczSeq.OrliczFun.power p hp) = powerYoung p := by
  ext t
  rw [ofRealYoung_apply, MusielakOrliczSeq.OrliczFun.power_apply, powerYoung_apply,
    ← ENNReal.ofReal_rpow_of_nonneg t.coe_nonneg (zero_le_one.trans hp),
    ENNReal.ofReal_coe_nnreal]

/-- For `1 < p`, the Young complement of `powerYoung p` satisfies the global `Δ₂` condition
`SatisfiesPaperDelta2`. -/
theorem satisfiesPaperDelta2_youngComplement_powerYoung {p : ℝ} (hp : 1 < p) :
    SatisfiesPaperDelta2 (youngComplement (powerYoung p)) := by
  rw [← ofRealYoung_power p hp.le,
    satisfiesPaperDelta2_youngComplement_iff (isYoungFunction_ofRealYoung _), satisfiesDelta2_iff]
  set r : ℝ := 1 / (p - 1)
  set K : ℝ≥0 := (2 : ℝ≥0) ^ (r + 1)
  refine ⟨K, fun s ↦ ?_⟩
  rw [youngComplement_apply, youngComplement_apply, ENNReal.mul_iSup]
  refine iSup_le fun t ↦ ?_
  set u : ℝ≥0 := t / (2 : ℝ≥0) ^ r
  have hu_eq : (2 : ℝ≥0) ^ r * u = t := mul_div_cancel₀ _ (NNReal.rpow_pos zero_lt_two).ne'
  have hrp : r * p = r + 1 := by
    dsimp [r]
    field_simp [(sub_pos.2 hp).ne']
    ring
  have hK_real : (K : ℝ) = (2 : ℝ) ^ (r + 1) := by simp [K]
  have hΦ_t : ofRealYoung (MusielakOrliczSeq.OrliczFun.power p hp.le) t =
      (K : ℝ≥0∞) * ofRealYoung (MusielakOrliczSeq.OrliczFun.power p hp.le) u := by
    simp only [ofRealYoung_apply, MusielakOrliczSeq.OrliczFun.power_apply]
    rw [← hu_eq, NNReal.coe_mul, Real.mul_rpow (NNReal.coe_nonneg _) u.coe_nonneg,
      NNReal.coe_rpow, NNReal.coe_ofNat, ← Real.rpow_mul zero_le_two, hrp, ← hK_real,
      ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hK_nn : K = (2 : ℝ≥0) ^ r * 2 := by
    dsimp [K]
    rw [NNReal.rpow_add two_ne_zero, NNReal.rpow_one]
  have hmul_eq : (t : ℝ≥0∞) * ((2 * s : ℝ≥0) : ℝ≥0∞) =
      (K : ℝ≥0∞) * ((u : ℝ≥0∞) * (s : ℝ≥0∞)) := by
    rw [← hu_eq, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat, hK_nn, ENNReal.coe_mul,
      ENNReal.coe_ofNat]
    ring
  rw [hmul_eq, hΦ_t, ← ENNReal.mul_sub (fun _ _ ↦ ENNReal.coe_ne_top)]
  exact le_iSup (fun v : ℝ≥0 ↦ (K : ℝ≥0∞) * ((v : ℝ≥0∞) * (s : ℝ≥0∞) -
    ofRealYoung (MusielakOrliczSeq.OrliczFun.power p hp.le) v)) u

private lemma not_lintegral_Ioi_rpow_le_of_nonneg {s B : ℝ} (hs : 0 ≤ s) (hB : 0 ≤ B) :
    ¬ ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (s - 1)) ≤ ENNReal.ofReal B := by
  intro hle
  set M : ℝ := Real.exp (B + 1)
  have hM : 1 ≤ M := Real.one_le_exp (by positivity)
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc 1 M) :=
    continuousOn_inv₀.mono fun _ ht ↦ (zero_lt_one.trans_le ht.1).ne'
  have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc 1 M) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) hM).1
      (hcont.intervalIntegrable_of_Icc hM)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (1 : ℝ) M)] fun t : ℝ ↦ t⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact inv_nonneg.2 (zero_lt_one.trans ht.1).le
  have hlog : ∫⁻ t in Set.Ioc 1 M, ENNReal.ofReal t⁻¹ = ENNReal.ofReal (B + 1) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hM,
      integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hM), div_one, Real.log_exp]
  have hsub : ∫⁻ t in Set.Ioc 1 M, ENNReal.ofReal t⁻¹ ≤
      ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (s - 1)) := by
    refine (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_).trans
      (lintegral_mono_set Set.Ioc_subset_Ioi_self)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith)
  have hbad := (hlog ▸ hsub).trans hle
  rw [ENNReal.ofReal_le_ofReal_iff hB] at hbad
  linarith

private lemma eq_of_rpow_le_const {d C : ℝ} (hC : 0 < C)
    (h : ∀ u : ℝ, 0 < u → u ^ d ≤ C) : d = 0 := by
  by_contra hne
  set u : ℝ := (C + 1) ^ (1 / d)
  have hu : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have h1 := h u hu
  dsimp [u] at h1
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hne, Real.rpow_one] at h1
  linarith

private lemma power_sub_neg_iff {n : ℕ} (hn : 0 < n) {α lam p : ℝ} (hα : 0 < α) (hp0 : 0 < p) :
    α / n + (lam - 1) / p < 0 ↔ p < (n : ℝ) * (1 - lam) / α := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : α / n + (lam - 1) / p < 0 ↔ α / n < (1 - lam) / p := by
    rw [show (lam - 1) / p = -((1 - lam) / p) by ring]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, div_lt_div_iff₀ hn0 hp0, lt_div_iff₀ hα]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma inv_power_rpow_div_eq {p lam r b : ℝ} (hp : 1 ≤ p) (hr : 0 < r) (hb : 0 < b) :
    (MusielakOrliczSeq.OrliczFun.power p hp).inv (r ^ lam / b) =
      r ^ (lam / p) * b ^ (-(1 / p)) := by
  rw [MusielakOrliczSeq.OrliczFun.inv_power p hp (div_nonneg (Real.rpow_nonneg hr.le _) hb.le),
    Real.div_rpow (Real.rpow_nonneg hr.le _) hb.le, div_eq_mul_inv,
    ← Real.rpow_mul hr.le, mul_one_div, ← Real.rpow_neg hb.le]

/-- For power functions `Φ(u) = u ^ p` and `Ψ(u) = u ^ q` (`1 < p`, `1 < q`) with `0 < n`,
`0 < α`, and `μ < 1`, the tail integral condition `CondPhi14` holds for some `C₁` if and only if
`p < n * (1 - λ) / α` and `α / n + (λ - 1) / p = (μ - 1) / q`. -/
theorem condPhi14_power_iff {n : ℕ} (hn : 0 < n) {α lam mu p q : ℝ}
    (hα : 0 < α) (hmu1 : mu < 1) (hp : 1 < p) (hq : 1 < q) :
    (∃ C₁ : ℝ, CondPhi14 n α lam mu C₁
        (MusielakOrliczSeq.OrliczFun.power p hp.le)
        (MusielakOrliczSeq.OrliczFun.power q hq.le)) ↔
      p < (n : ℝ) * (1 - lam) / α ∧ α / n + (lam - 1) / p = (mu - 1) / q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  set s : ℝ := α / n + (lam - 1) / p
  have hs_lt_iff : s < 0 ↔ p < (n : ℝ) * (1 - lam) / α := power_sub_neg_iff hn hα hp0
  have hintegrand : ∀ t : ℝ, 0 < t →
      t ^ (α / n - 1) * (MusielakOrliczSeq.OrliczFun.power p hp.le).inv (t ^ (lam - 1)) =
        t ^ (s - 1) := fun t ht ↦ by
    rw [MusielakOrliczSeq.OrliczFun.inv_power p hp.le (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1; dsimp [s]; ring
  constructor
  · rintro ⟨C₁, hC₁⟩
    obtain ⟨hC₁_ge1, hC₁⟩ := (condPhi14_iff _ _ _ _ _ _ _).1 hC₁
    have hC₁0 : 0 < C₁ := zero_lt_one.trans_le hC₁_ge1
    have h1 := hC₁ 1 zero_lt_one
    rw [Real.one_rpow, MusielakOrliczSeq.OrliczFun.inv_power q hq.le zero_le_one,
      Real.one_rpow, mul_one] at h1
    have hcongr1 :
        ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (α / n - 1) *
            (MusielakOrliczSeq.OrliczFun.power p hp.le).inv (t ^ (lam - 1))) =
          ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (s - 1)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦
        by rw [hintegrand t (zero_lt_one.trans ht)]
    rw [hcongr1] at h1
    have hs_neg : s < 0 := by
      by_contra! hs_nn
      exact not_lintegral_Ioi_rpow_le_of_nonneg hs_nn hC₁0.le h1
    refine ⟨hs_lt_iff.1 hs_neg, ?_⟩
    have hbound : ∀ u : ℝ, 0 < u → u ^ (s - (mu - 1) / q) ≤ (-s) * C₁ := by
      intro u hu
      have hu_cond := hC₁ u hu
      have hcongr_u :
          ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (α / n - 1) *
              (MusielakOrliczSeq.OrliczFun.power p hp.le).inv (t ^ (lam - 1))) =
            ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (s - 1)) :=
        setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hintegrand t (hu.trans ht)]
      rw [hcongr_u, TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hu,
        show -u ^ (s - 1 + 1) / (s - 1 + 1) = u ^ s / (-s) by
          rw [show s - 1 + 1 = s by ring, neg_div, div_neg],
        MusielakOrliczSeq.OrliczFun.inv_power q hq.le (Real.rpow_nonneg hu.le _),
        ← Real.rpow_mul hu.le, mul_one_div,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₁0.le (Real.rpow_nonneg hu.le _)),
        div_le_iff₀ (neg_pos.2 hs_neg)] at hu_cond
      rw [Real.rpow_sub hu, div_le_iff₀ (Real.rpow_pos_of_pos hu _)]
      linarith
    exact sub_eq_zero.1 (eq_of_rpow_le_const (mul_pos (neg_pos.2 hs_neg) hC₁0) hbound)
  · rintro ⟨_, hrel⟩
    have hs_eq : s = (mu - 1) / q := hrel
    have hs_neg : s < 0 := by
      rw [hs_eq]
      exact div_neg_of_neg_of_pos (sub_neg.2 hmu1) hq0
    set C₁ : ℝ := max 1 (q / (1 - mu))
    refine ⟨C₁, (condPhi14_iff _ _ _ _ _ _ _).2 ⟨le_max_left 1 _, fun u hu ↦ ?_⟩⟩
    have hcongr_u :
        ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (α / n - 1) *
            (MusielakOrliczSeq.OrliczFun.power p hp.le).inv (t ^ (lam - 1))) =
          ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (s - 1)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hintegrand t (hu.trans ht)]
    rw [hcongr_u, TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hu,
      MusielakOrliczSeq.OrliczFun.inv_power q hq.le (Real.rpow_nonneg hu.le _),
      ← Real.rpow_mul hu.le, mul_one_div]
    refine ENNReal.ofReal_le_ofReal ?_
    have hval : -u ^ (s - 1 + 1) / (s - 1 + 1) = (q / (1 - mu)) * u ^ ((mu - 1) / q) := by
      rw [show s - 1 + 1 = (mu - 1) / q by rw [hs_eq]; ring]
      conv_lhs =>
        rw [show ((mu - 1) / q : ℝ) = -((1 - mu) / q) by ring]
      rw [div_neg, neg_div, neg_neg, show -((1 - mu) / q) = (mu - 1) / q by ring]
      field_simp [(sub_pos.2 hmu1).ne', hq0.ne']
    rw [hval]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hu.le _)

/-- For power functions `Φ(u) = u ^ p` and `Ψ(u) = u ^ q` (`1 < p`, `1 < q`), the full-ray
integral condition `CondOrlicz15` holds for some `C₄` if and only if `1 / q = 1 / p - α / n`
and `λ / p = μ / q`. -/
theorem condOrlicz15_power_iff {n : ℕ} {α lam mu p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    (∃ C₄ : ℝ, CondOrlicz15 n α lam mu C₄
        (MusielakOrliczSeq.OrliczFun.power p hp.le)
        (MusielakOrliczSeq.OrliczFun.power q hq.le)) ↔
      1 / q = 1 / p - α / n ∧ lam / p = mu / q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  set s : ℝ := α / n - 1 / p
  have hintegrand : ∀ r t : ℝ, 0 < r → 0 < t →
      t ^ (α / n - 1) * (MusielakOrliczSeq.OrliczFun.power p hp.le).inv (r ^ lam / t) =
        r ^ (lam / p) * t ^ (s - 1) := fun r t hr ht ↦ by
    rw [inv_power_rpow_div_eq hp.le hr ht, mul_left_comm, ← Real.rpow_add ht]
    congr 1; congr 1; dsimp [s]; ring
  constructor
  · rintro ⟨C₄, hC₄⟩
    have hC₄0 : 0 < C₄ := hC₄.pos
    rw [condOrlicz15_iff] at hC₄
    have h1 := hC₄ 1 1 zero_lt_one zero_lt_one
    rw [Real.one_rpow, Real.one_rpow, div_one,
      MusielakOrliczSeq.OrliczFun.inv_power q hq.le zero_le_one, Real.one_rpow, mul_one] at h1
    have hcongr1 :
        ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (α / n - 1) *
            (MusielakOrliczSeq.OrliczFun.power p hp.le).inv (1 / t)) =
          ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (s - 1)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        have h_eq := hintegrand 1 t zero_lt_one (zero_lt_one.trans ht)
        rw [Real.one_rpow, Real.one_rpow, one_mul] at h_eq
        rw [h_eq]
    rw [hcongr1] at h1
    have hs_neg : s < 0 := by
      by_contra! hs_nn
      exact not_lintegral_Ioi_rpow_le_of_nonneg hs_nn hC₄0.le h1
    have hval : ∀ u r : ℝ, 0 < u → 0 < r →
        r ^ (lam / p) * (u ^ s / (-s)) ≤ C₄ * r ^ (mu / q) * u ^ (-(1 / q)) := fun u r hu hr ↦ by
      have hcond := hC₄ u r hu hr
      have hcongr :
          ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (α / n - 1) *
              (MusielakOrliczSeq.OrliczFun.power p hp.le).inv (r ^ lam / t)) =
            ENNReal.ofReal (r ^ (lam / p)) * ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (s - 1)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          rw [hintegrand r t hr (hu.trans ht), ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      rw [hcongr, TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hu,
        show -u ^ (s - 1 + 1) / (s - 1 + 1) = u ^ s / (-s) by
          rw [show s - 1 + 1 = s by ring, neg_div, div_neg],
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
        inv_power_rpow_div_eq hq.le hr hu, ← mul_assoc,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC₄0.le
          (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hu.le _))] at hcond
      exact hcond
    have hs_eq : s = -(1 / q) := by
      have hb : ∀ u : ℝ, 0 < u → u ^ (s - (-(1 / q))) ≤ (-s) * C₄ := fun u hu ↦ by
        have h2 := hval u 1 hu zero_lt_one
        rw [Real.one_rpow, Real.one_rpow, one_mul, mul_one,
          div_le_iff₀ (neg_pos.2 hs_neg)] at h2
        rw [Real.rpow_sub hu, div_le_iff₀ (Real.rpow_pos_of_pos hu _)]
        linarith
      exact sub_eq_zero.1 (eq_of_rpow_le_const (mul_pos (neg_pos.2 hs_neg) hC₄0) hb)
    have hlam_eq : lam / p = mu / q := by
      have hb : ∀ r : ℝ, 0 < r → r ^ (lam / p - mu / q) ≤ (-s) * C₄ := fun r hr ↦ by
        have h2 := hval 1 r zero_lt_one hr
        rw [Real.one_rpow, Real.one_rpow, mul_one, mul_div_assoc', mul_one,
          div_le_iff₀ (neg_pos.2 hs_neg)] at h2
        rw [Real.rpow_sub hr, div_le_iff₀ (Real.rpow_pos_of_pos hr _)]
        linarith
      exact sub_eq_zero.1 (eq_of_rpow_le_const (mul_pos (neg_pos.2 hs_neg) hC₄0) hb)
    refine ⟨?_, hlam_eq⟩
    dsimp [s] at hs_eq; linarith
  · rintro ⟨hq_eq, hrel⟩
    have hs_eq : s = -(1 / q) := by dsimp [s]; linarith
    refine ⟨q, (condOrlicz15_iff _ _ _ _ _ _ _).2 fun u r hu hr ↦ ?_⟩
    have hcongr :
        ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (α / n - 1) *
            (MusielakOrliczSeq.OrliczFun.power p hp.le).inv (r ^ lam / t)) =
          ENNReal.ofReal (r ^ (lam / p)) * ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (s - 1)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [hintegrand r t hr (hu.trans ht), ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    rw [hcongr, TauCeti.lintegral_ofReal_rpow_Ioi_of_lt
        (by rw [hs_eq]; linarith [one_div_pos.2 hq0]) hu,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), inv_power_rpow_div_eq hq.le hr hu]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    rw [show s - 1 + 1 = -(1 / q) by rw [hs_eq]; ring, hrel]
    field_simp [hq0.ne']

/-- For power functions `Φ(u) = u ^ p` and `Ψ(u) = u ^ q` (`1 < p`, `1 < q`) with `0 < n`,
`0 < α`, `0 ≤ λ`, and `μ < 1`, the truncated integral condition `CondOrlicz15_2` holds for some
`C₂` if and only if `p < n * (1 - λ) / α`, `α / n + (λ - 1) / p = (μ - 1) / q`, and
`1 / p - α / n ≤ 1 / q`. -/
theorem condOrlicz15_2_power_iff {n : ℕ} (hn : 0 < n) {α lam mu p q : ℝ}
    (hα : 0 < α) (hlam0 : 0 ≤ lam) (hmu1 : mu < 1) (hp : 1 < p) (hq : 1 < q) :
    (∃ C₂ : ℝ, CondOrlicz15_2 n α lam mu C₂
        (MusielakOrliczSeq.OrliczFun.power p hp.le)
        (MusielakOrliczSeq.OrliczFun.power q hq.le)) ↔
      p < (n : ℝ) * (1 - lam) / α ∧ α / n + (lam - 1) / p = (mu - 1) / q ∧
        1 / p - α / n ≤ 1 / q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  constructor
  · rintro ⟨C₂, hC₂⟩
    obtain ⟨hC₂_ge1, hC₂⟩ := (condOrlicz15_2_iff _ _ _ _ _ _ _).1 hC₂
    have hC₂0 : 0 < C₂ := zero_lt_one.trans_le hC₂_ge1
    have hrel : α / n + (lam - 1) / p = (mu - 1) / q := by
      set a : ℝ := α / n + (lam - 1) / p
      set b : ℝ := (mu - 1) / q
      have hb_le : ∀ u : ℝ, 0 < u → u ^ (a - b) ≤ C₂ * 2 ^ (mu / q) / 2 ^ (lam / p) := by
        intro u hu
        have h2u : 0 < 2 * u := mul_pos zero_lt_two hu
        have hpt := le_self_add.trans (hC₂ u (2 * u) hu (by linarith))
        rw [inv_power_rpow_div_eq hp.le h2u hu, inv_power_rpow_div_eq hq.le h2u hu,
          Real.mul_rpow zero_le_two hu.le, Real.mul_rpow zero_le_two hu.le,
          ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₂0.le (mul_nonneg (mul_nonneg
            (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hu.le _))
            (Real.rpow_nonneg hu.le _)))] at hpt
        have h_lhs : u ^ (α / n) * (2 ^ (lam / p) * u ^ (lam / p) * u ^ (-(1 / p))) =
            2 ^ (lam / p) * u ^ a := by
          rw [mul_assoc (2 ^ (lam / p)), ← Real.rpow_add hu, mul_left_comm, ← Real.rpow_add hu]
          congr 1; congr 1; dsimp [a]; ring
        have h_rhs : C₂ * (2 ^ (mu / q) * u ^ (mu / q) * u ^ (-(1 / q))) =
            (C₂ * 2 ^ (mu / q)) * u ^ b := by
          rw [mul_assoc (2 ^ (mu / q)), ← Real.rpow_add hu, ← mul_assoc]
          congr 1; congr 1; dsimp [b]; ring
        rw [h_lhs, h_rhs] at hpt
        rw [Real.rpow_sub hu, div_le_iff₀ (Real.rpow_pos_of_pos hu _),
          div_mul_eq_mul_div, le_div_iff₀' (Real.rpow_pos_of_pos zero_lt_two _)]
        exact hpt
      exact sub_eq_zero.1 (eq_of_rpow_le_const (by positivity) hb_le)
    have hs_neg' : α / n + (lam - 1) / p < 0 := by
      rw [hrel]
      exact div_neg_of_neg_of_pos (sub_neg.2 hmu1) hq0
    refine ⟨(power_sub_neg_iff hn hα hp0).1 hs_neg', hrel, ?_⟩
    by_contra! hlt
    set d : ℝ := α / n - 1 / p + 1 / q
    have hneg : d < 0 := by dsimp [d]; linarith
    set u : ℝ := min (1 / 2) ((C₂ + 1) ^ (1 / d))
    have hu_pos : 0 < u := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    have hu_lt1 : u < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hpt := le_self_add.trans (hC₂ u 1 hu_pos hu_lt1)
    rw [inv_power_rpow_div_eq hp.le zero_lt_one hu_pos,
      inv_power_rpow_div_eq hq.le zero_lt_one hu_pos,
      Real.one_rpow, Real.one_rpow, one_mul, one_mul, ← Real.rpow_add hu_pos,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₂0.le (Real.rpow_nonneg hu_pos.le _))] at hpt
    have hud : u ^ d ≤ C₂ := by
      have hdiv : u ^ (α / n + -(1 / p)) / u ^ (-(1 / q)) ≤ C₂ :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hu_pos _)).2 hpt
      refine le_trans (le_of_eq ?_) hdiv
      rw [← Real.rpow_sub hu_pos]; congr 1; dsimp [d]; ring
    have hu_le : u ≤ (C₂ + 1) ^ (1 / d) := min_le_right _ _
    have hpow_ge := Real.rpow_le_rpow_of_nonpos hu_pos hu_le hneg.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ C₂ + 1), one_div_mul_cancel hneg.ne,
      Real.rpow_one] at hpow_ge
    linarith
  · rintro ⟨hp_top, hrel, hle⟩
    have hdiff_pos : 0 < 1 / p - α / n := by
      have hs_neg' : α / n + (lam - 1) / p < 0 := (power_sub_neg_iff hn hα hp0).2 hp_top
      have hlam_div : 0 ≤ lam / p := div_nonneg hlam0 hp0.le
      have hs_exp : α / n + (lam - 1) / p = α / n - 1 / p + lam / p := by ring
      linarith
    set C₂ : ℝ := max 1 (1 + 1 / (1 / p - α / n))
    have hC₂_ge1 : 1 ≤ C₂ := le_max_left 1 _
    refine ⟨C₂, (condOrlicz15_2_iff _ _ _ _ _ _ _).2 ⟨hC₂_ge1, fun u r hu hur ↦ ?_⟩⟩
    have hr0 : 0 < r := hu.trans hur
    set s : ℝ := α / n - 1 / p
    have hs_neg : s < 0 := by dsimp [s]; linarith
    have hδ : 0 ≤ 1 / q - (1 / p - α / n) := sub_nonneg.2 hle
    have hmu_lam : mu / q - lam / p = 1 / q - (1 / p - α / n) := by
      have hrel' : α / n + (lam / p - 1 / p) = mu / q - 1 / q := by
        rwa [sub_div, sub_div] at hrel
      linarith
    have hcongr :
        ∫⁻ t in Set.Ioc u r, ENNReal.ofReal (t ^ (α / n - 1) *
            (MusielakOrliczSeq.OrliczFun.power p hp.le).inv (r ^ lam / t)) ≤
          ENNReal.ofReal (1 / (1 / p - α / n) * r ^ (lam / p) * u ^ s) := by
      have h1 : ∫⁻ t in Set.Ioc u r, ENNReal.ofReal (t ^ (α / n - 1) *
            (MusielakOrliczSeq.OrliczFun.power p hp.le).inv (r ^ lam / t)) ≤
          ENNReal.ofReal (r ^ (lam / p)) * ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (s - 1)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (lintegral_mono_set Set.Ioc_subset_Ioi_self).trans' (setLIntegral_mono'
          measurableSet_Ioc fun t ht ↦ ?_)
        have ht0 : 0 < t := hu.trans ht.1
        rw [inv_power_rpow_div_eq hp.le hr0 ht0,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _)]
        refine le_of_eq (congrArg ENNReal.ofReal ?_)
        rw [mul_left_comm, ← Real.rpow_add ht0]
        congr 1; congr 1; dsimp [s]; ring
      rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hu,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _)] at h1
      refine h1.trans_eq (congrArg ENNReal.ofReal ?_)
      rw [show s - 1 + 1 = s by ring,
        show -u ^ s / s = u ^ s / (-s) by rw [neg_div, div_neg],
        show -s = 1 / p - α / n by dsimp [s]; ring]
      ring
    have hbd : ENNReal.ofReal (u ^ (α / n) *
        (MusielakOrliczSeq.OrliczFun.power p hp.le).inv (r ^ lam / u)) =
        ENNReal.ofReal (r ^ (lam / p) * u ^ s) := by
      rw [inv_power_rpow_div_eq hp.le hr0 hu]
      congr 1
      rw [mul_left_comm, ← Real.rpow_add hu]
      congr 1
    have hsum : ENNReal.ofReal (u ^ (α / n) *
          (MusielakOrliczSeq.OrliczFun.power p hp.le).inv (r ^ lam / u)) +
        ∫⁻ t in Set.Ioc u r, ENNReal.ofReal (t ^ (α / n - 1) *
          (MusielakOrliczSeq.OrliczFun.power p hp.le).inv (r ^ lam / t)) ≤
        ENNReal.ofReal (C₂ * (r ^ (lam / p) * u ^ s)) := by
      refine (add_le_add hbd.le hcongr).trans ?_
      rw [← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg hu.le _))
        (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc r ^ (lam / p) * u ^ s + 1 / (1 / p - α / n) * r ^ (lam / p) * u ^ s
          = (1 + 1 / (1 / p - α / n)) * (r ^ (lam / p) * u ^ s) := by ring
        _ ≤ C₂ * (r ^ (lam / p) * u ^ s) := mul_le_mul_of_nonneg_right (le_max_right _ _)
            (mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg hu.le _))
    refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [inv_power_rpow_div_eq hq.le hr0 hu]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC₂_ge1)
    set δ : ℝ := 1 / q - (1 / p - α / n)
    have hur_pow : (u / r) ^ δ ≤ 1 := Real.rpow_le_one (div_nonneg hu.le hr0.le)
      ((div_le_one hr0).2 hur.le) hδ
    have hmul := mul_le_mul_of_nonneg_right hur_pow
      (mul_nonneg (Real.rpow_nonneg hr0.le (mu / q)) (Real.rpow_nonneg hu.le (-(1 / q))))
    rw [one_mul, Real.div_rpow hu.le hr0.le] at hmul
    refine le_trans (le_of_eq ?_) hmul
    have hrearr : u ^ δ / r ^ δ * (r ^ (mu / q) * u ^ (-(1 / q))) =
        (r ^ (mu / q) * r ^ (-δ)) * (u ^ δ * u ^ (-(1 / q))) := by
      rw [Real.rpow_neg hr0.le]; ring
    rw [hrearr, ← Real.rpow_add hr0, ← Real.rpow_add hu]
    congr 1
    · congr 1; linarith [hmu_lam]
    · congr 1; dsimp [δ, s]; ring

/-- For power functions `Φ(u) = u ^ p` and `Ψ(u) = u ^ q` (`1 < p`, `1 < q`) with `0 < n`,
`0 < α`, `0 ≤ λ`, and `μ < 1`, the compatibility conditions `CondPhi14` and `CondOrlicz15_2`
both hold if and only if `p < n * (1 - λ) / α`, `α / n + (λ - 1) / p = (μ - 1) / q`, and
`1 / p - α / n ≤ 1 / q`. -/
theorem condPhi14_and_condOrlicz15_2_power_iff {n : ℕ} (hn : 0 < n) {α lam mu p q : ℝ}
    (hα : 0 < α) (hlam0 : 0 ≤ lam) (hmu1 : mu < 1) (hp : 1 < p) (hq : 1 < q) :
    ((∃ C₁ : ℝ, CondPhi14 n α lam mu C₁
          (MusielakOrliczSeq.OrliczFun.power p hp.le)
          (MusielakOrliczSeq.OrliczFun.power q hq.le)) ∧
        (∃ C₂ : ℝ, CondOrlicz15_2 n α lam mu C₂
          (MusielakOrliczSeq.OrliczFun.power p hp.le)
          (MusielakOrliczSeq.OrliczFun.power q hq.le))) ↔
      p < (n : ℝ) * (1 - lam) / α ∧ α / n + (lam - 1) / p = (mu - 1) / q ∧
        1 / p - α / n ≤ 1 / q := by
  rw [condPhi14_power_iff hn hα hmu1 hp hq, condOrlicz15_2_power_iff hn hα hlam0 hmu1 hp hq]
  tauto

/-- Strong boundedness of the Riesz potential `rieszPotentialReal α` between classical central
Morrey spaces `M^{p, λ}(0) → M^{q, μ}(0)` under `0 < α < n`, `Theorem1ParamHyp λ μ`,
`1 < p < n * (1 - λ) / α`, `1 < q`, `α / n + (λ - 1) / p = (μ - 1) / q`, and
`1 / p - α / n ≤ 1 / q`. -/
theorem power_bounded_of_le {n : ℕ} {α lam mu p q : ℝ} (hα : 0 < α) (hαn : α < (n : ℝ))
    (hparam : Theorem1ParamHyp lam mu) (hp : 1 < p) (hp_top : p < (n : ℝ) * (1 - lam) / α)
    (hq : 1 < q) (hrel : α / n + (lam - 1) / p = (mu - 1) / q) (hle : 1 / p - α / n ≤ 1 / q) :
    ∃ C₃ : ℝ≥0, 1 ≤ C₃ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (powerYoung p) lam f →
        MemCentralMorreyOrlicz (powerYoung q) mu (rieszPotentialReal α f) ∧
          centralMorreyOrliczENorm (powerYoung q) mu (rieszPotentialReal α f) ≤
            (C₃ : ℝ≥0∞) * centralMorreyOrliczENorm (powerYoung p) lam f := by
  have hn : 0 < n := Nat.cast_pos.1 (hα.trans hαn)
  obtain ⟨hlam0, _, _, hmu1⟩ := theorem1ParamHyp_bounds hparam
  obtain ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩ :=
    (condPhi14_and_condOrlicz15_2_power_iff hn hα hlam0 hmu1 hp hq).2 ⟨hp_top, hrel, hle⟩
  have hΔ : SatisfiesPaperDelta2
      (youngComplement (ofRealYoung (MusielakOrliczSeq.OrliczFun.power p hp.le))) := by
    rw [ofRealYoung_power]
    exact satisfiesPaperDelta2_youngComplement_powerYoung hp
  obtain ⟨C₃, hC₃, hbound⟩ := theorem1_i hα hαn hparam hC₁ hC₂ hΔ
  refine ⟨C₃, hC₃, fun f hf ↦ ?_⟩
  rw [← ofRealYoung_power p hp.le] at hf
  rw [← ofRealYoung_power q hq.le, ← ofRealYoung_power p hp.le]
  exact hbound f hf

/-- Strong boundedness of the Riesz potential `rieszPotentialReal α` between classical central
Morrey spaces `M^{p, λ}(0) → M^{q, μ}(0)` under `0 < α < n`, `0 ≤ λ < 1`, `μ < 1`,
`1 < p < n * (1 - λ) / α`, `1 < q`, `1 / q = 1 / p - α / n`, and `λ / p = μ / q`. -/
theorem power_bounded {n : ℕ} {α lam mu p q : ℝ} (hα : 0 < α) (hαn : α < (n : ℝ))
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hmu1 : mu < 1)
    (hp : 1 < p) (hp_top : p < (n : ℝ) * (1 - lam) / α) (hq : 1 < q)
    (hpq : 1 / q = 1 / p - α / n) (hrel : lam / p = mu / q) :
    ∃ C₃ : ℝ≥0, 1 ≤ C₃ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (powerYoung p) lam f →
        MemCentralMorreyOrlicz (powerYoung q) mu (rieszPotentialReal α f) ∧
          centralMorreyOrliczENorm (powerYoung q) mu (rieszPotentialReal α f) ≤
            (C₃ : ℝ≥0∞) * centralMorreyOrliczENorm (powerYoung p) lam f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hn0 : (0 : ℝ) < n := hα.trans hαn
  have hp_lt_q : p < q := by
    have h1 : 1 / q < 1 / p := by linarith [div_pos hα hn0]
    exact (one_div_lt_one_div hq0 hp0).1 h1
  have hparam : Theorem1ParamHyp lam mu := by
    rw [theorem1ParamHyp_iff]
    rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
    · have hmu_eq : mu = 0 := by
        rw [zero_div] at hrel
        exact (div_eq_zero_iff.1 hrel.symm).resolve_right hq0.ne'
      exact Or.inr ⟨rfl, hmu_eq.symm.le, hmu1⟩
    · have hmu_pos : 0 < mu := (div_pos_iff.1 (hrel ▸ div_pos hlam_pos hp0)).elim
        (fun h ↦ h.1) (fun h ↦ absurd hq0 (not_lt.2 h.2.le))
      have hne : lam ≠ mu := by
        intro heq
        subst heq
        have hp_eq_q : p = q :=
          mul_left_cancel₀ hlam_pos.ne' ((div_eq_div_iff hp0.ne' hq0.ne').1 hrel).symm
        exact hp_lt_q.ne hp_eq_q
      exact Or.inl ⟨hlam_pos, hlam1, hmu_pos, hmu1, hne⟩
  have hrel1 : α / n + (lam - 1) / p = (mu - 1) / q := by
    rw [sub_div, sub_div]
    linarith
  exact power_bounded_of_le hα hαn hparam hp hp_top hq hrel1 hpq.symm.le

/-- Concrete power-function witness at `n = 2`, `α = 1`, `λ = 1 / 8`, `μ = 3 / 4`, `p = 3 / 2`,
and `q = 3` satisfying `0 < α < n`, `1 < p < q`, and `Theorem1ParamHyp λ μ` for which
`CondPhi14`, `CondOrlicz15_2`, and strong boundedness of `rieszPotentialReal 1` from
`M^{3/2, 1/8}(0)` to `M^{3, 3/4}(0)` hold, whereas `CondOrlicz15` fails for every constant `C₄`
and both `1 / q = 1 / p - α / n` and `λ / p = μ / q` fail. -/
theorem power_condOrlicz15_2_not_condOrlicz15_witness :
    let Φ := MusielakOrliczSeq.OrliczFun.power (3 / 2) (by norm_num)
    let Ψ := MusielakOrliczSeq.OrliczFun.power 3 (by norm_num)
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < (2 : ℕ)) ∧
      ((1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 3) ∧
      Theorem1ParamHyp (1 / 8) (3 / 4) ∧
      (∃ C₁ : ℝ, CondPhi14 2 1 (1 / 8) (3 / 4) C₁ Φ Ψ) ∧
      (∃ C₂ : ℝ, CondOrlicz15_2 2 1 (1 / 8) (3 / 4) C₂ Φ Ψ) ∧
      (∀ C₄ : ℝ, ¬ CondOrlicz15 2 1 (1 / 8) (3 / 4) C₄ Φ Ψ) ∧
      ((1 : ℝ) / 3 ≠ 1 / (3 / 2) - 1 / (2 : ℕ) ∧
        (1 / 8 : ℝ) / (3 / 2) ≠ (3 / 4) / 3) ∧
      (∃ C₃ : ℝ≥0, 1 ≤ C₃ ∧ ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
        MemCentralMorreyOrlicz (powerYoung (3 / 2)) (1 / 8) f →
          MemCentralMorreyOrlicz (powerYoung 3) (3 / 4) (rieszPotentialReal 1 f) ∧
            centralMorreyOrliczENorm (powerYoung 3) (3 / 4) (rieszPotentialReal 1 f) ≤
              (C₃ : ℝ≥0∞) * centralMorreyOrliczENorm (powerYoung (3 / 2)) (1 / 8) f) := by
  dsimp only
  have hparam : Theorem1ParamHyp (1 / 8) (3 / 4) := by
    rw [theorem1ParamHyp_iff]
    left
    norm_num
  have h12 := (condPhi14_and_condOrlicz15_2_power_iff (n := 2) (by norm_num) (α := 1)
    (lam := 1 / 8) (mu := 3 / 4) (p := 3 / 2) (q := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    ⟨by norm_num, by norm_num, by norm_num⟩
  have hbd := power_bounded_of_le (n := 2) (α := 1) (lam := 1 / 8) (mu := 3 / 4)
    (p := 3 / 2) (q := 3) (by norm_num) (by norm_num) hparam
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hparam, h12.1, h12.2,
    fun C₄ hC₄ ↦ ?_, ⟨by norm_num, by norm_num⟩, hbd⟩
  have heq := ((condOrlicz15_power_iff (n := 2) (α := 1) (lam := 1 / 8) (mu := 3 / 4)
    (p := 3 / 2) (q := 3) (by norm_num) (by norm_num)).1 ⟨C₄, hC₄⟩).1
  norm_num at heq

/-- For power functions `Φ(u) = u ^ p` and `Ψ(u) = u ^ q` (`1 < p < q`), the existence of a
constant for condition `(2')` (`CondOrlicz15_2`) is not equivalent in general to the existence of
a constant for condition `(2)` (`CondOrlicz15`) under `0 < α < n` and `0 ≤ λ, μ < 1`. -/
theorem not_power_condOrlicz15_2_iff_condOrlicz15 :
    ¬ ∀ (n : ℕ) (α lam mu p q : ℝ), 0 < n → 0 < α → α < (n : ℝ) → 0 ≤ lam → lam < 1 →
      0 ≤ mu → mu < 1 → ∀ (hp : 1 < p) (hq : 1 < q), p < q →
        ((∃ C₂ : ℝ, CondOrlicz15_2 n α lam mu C₂
            (MusielakOrliczSeq.OrliczFun.power p hp.le)
            (MusielakOrliczSeq.OrliczFun.power q hq.le)) ↔
          (∃ C₄ : ℝ, CondOrlicz15 n α lam mu C₄
            (MusielakOrliczSeq.OrliczFun.power p hp.le)
            (MusielakOrliczSeq.OrliczFun.power q hq.le))) := by
  intro hall
  obtain ⟨_, _, _, _, h2, hnot15, _, _⟩ := power_condOrlicz15_2_not_condOrlicz15_witness
  obtain ⟨C₄, hC₄⟩ := (hall 2 1 (1 / 8) (3 / 4) (3 / 2) 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).1 h2
  exact hnot15 C₄ hC₄

/-- Even when `Theorem1ParamHyp λ μ` and condition `(1)` (`CondPhi14`) are assumed alongside
`0 < α < n` and `1 < p < q`, condition `(2')` (`CondOrlicz15_2`) does not imply condition `(2)`
(`CondOrlicz15`) for power functions `Φ(u) = u ^ p` and `Ψ(u) = u ^ q`. -/
theorem not_power_condOrlicz15_2_iff_condOrlicz15_of_condPhi14 :
    ¬ ∀ (n : ℕ) (α lam mu p q : ℝ), 0 < n → 0 < α → α < (n : ℝ) → Theorem1ParamHyp lam mu →
      ∀ (hp : 1 < p) (hq : 1 < q), p < q →
        (∃ C₁ : ℝ, CondPhi14 n α lam mu C₁
          (MusielakOrliczSeq.OrliczFun.power p hp.le)
          (MusielakOrliczSeq.OrliczFun.power q hq.le)) →
        ((∃ C₂ : ℝ, CondOrlicz15_2 n α lam mu C₂
            (MusielakOrliczSeq.OrliczFun.power p hp.le)
            (MusielakOrliczSeq.OrliczFun.power q hq.le)) ↔
          (∃ C₄ : ℝ, CondOrlicz15 n α lam mu C₄
            (MusielakOrliczSeq.OrliczFun.power p hp.le)
            (MusielakOrliczSeq.OrliczFun.power q hq.le))) := by
  intro hall
  obtain ⟨_, _, hparam, h1, h2, hnot15, _, _⟩ := power_condOrlicz15_2_not_condOrlicz15_witness
  obtain ⟨C₄, hC₄⟩ := (hall 2 1 (1 / 8) (3 / 4) (3 / 2) 3 (by norm_num) (by norm_num)
    (by norm_num) hparam (by norm_num) (by norm_num) (by norm_num) h1).1 h2
  exact hnot15 C₄ hC₄

/-- In the unweighted case `λ = μ = 0` with `0 < n`, `0 < α`, and `1 < p, q`, conditions `(2')`
(`CondOrlicz15_2`) and `(2)` (`CondOrlicz15`) are equivalent for power functions `Φ(u) = u ^ p`
and `Ψ(u) = u ^ q`. -/
theorem condOrlicz15_2_iff_condOrlicz15_power_of_zero {n : ℕ} (hn : 0 < n) {α p q : ℝ}
    (hα : 0 < α) (hp : 1 < p) (hq : 1 < q) :
    (∃ C₂ : ℝ, CondOrlicz15_2 n α 0 0 C₂
        (MusielakOrliczSeq.OrliczFun.power p hp.le)
        (MusielakOrliczSeq.OrliczFun.power q hq.le)) ↔
      (∃ C₄ : ℝ, CondOrlicz15 n α 0 0 C₄
        (MusielakOrliczSeq.OrliczFun.power p hp.le)
        (MusielakOrliczSeq.OrliczFun.power q hq.le)) := by
  rw [condOrlicz15_2_power_iff hn hα le_rfl zero_lt_one hp hq, condOrlicz15_power_iff hp hq]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  constructor
  · rintro ⟨_, hrel, _⟩
    rw [zero_sub, neg_div, neg_div] at hrel
    exact ⟨by linarith, by simp⟩
  · rintro ⟨hq_eq, _⟩
    have hlt : α / n < 1 / p := by linarith [one_div_pos.2 hq0]
    have hp_top : p < (n : ℝ) * (1 - 0) / α := by
      rw [lt_div_iff₀ hα]
      have hmul := (div_lt_div_iff₀ hn0 hp0).1 hlt
      linarith
    refine ⟨hp_top, ?_, hq_eq.ge⟩
    rw [zero_sub, neg_div, neg_div]
    linarith

end PowerCase

end Papers.arxiv_2302_09538
