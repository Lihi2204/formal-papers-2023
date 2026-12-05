module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton P Bueno, Aldo H S Medeiros, "On
   the limiting problems for two eigenvalue systems and variations", arXiv:2304.00315,
   https://arxiv.org/abs/2304.00315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2304_00315.Defs
public import Papers.arxiv_2304_00315.Gateaux
public import Papers.arxiv_2304_00315.Morrey

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2304_00315.ViscosityOps

/-!
# Logarithmic Caccioppoli Inequality, Local Morrey, and Strong Minimum Principle

Analytical PDE infrastructure for the strong minimum principle in
H. Bueno and A. H. S. Medeiros, *On the limiting problems for two eigenvalue systems and
variations* (`arXiv:2304.00315`), proved under standard Lean axioms.

## Main results

- `local_morrey_ball`: local fractional Morrey inequality on a ball $B_\rho(z)$.
- `strong_min_principle_weak_supersol`: strong minimum principle for nonnegative weak
  supersolutions of $(-\Delta_p)^r w \ge 0$ on a bounded connected open domain $\Omega$.
-/

namespace Papers.arxiv_2304_00315

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

public section

variable {N : ℕ} {Ω : Set (Rn N)}

/-! ### Section 3: Logarithmic Caccioppoli Inequality and Local Morrey on Balls -/

private theorem exp_caccioppoli_lower {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    (p - 1) * (2 : ℝ) ^ (-p) * t ^ p ≤
      (Real.exp t - 1) ^ (p - 1) - (2 * (Real.exp t - 1) / (Real.exp t + 1)) ^ (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp [Real.zero_rpow hp0.ne', Real.zero_rpow hp1.ne']
  · have het1 : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr htpos)
    have hden : 0 < Real.exp t + 1 := by positivity
    have hsq : 2 * Real.exp (t / 2) ≤ Real.exp t + 1 := by
      have h0 : 0 ≤ (Real.exp (t / 2) - 1) ^ 2 := sq_nonneg _
      have hmul : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith
    have hfrac : 2 / (Real.exp t + 1) ≤ Real.exp (-(t / 2)) := by
      rw [Real.exp_neg, div_le_iff₀ hden, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
      linarith
    have hrpow_le : (2 / (Real.exp t + 1)) ^ (p - 1) ≤ Real.exp (-((p - 1) * t / 2)) := by
      calc (2 / (Real.exp t + 1)) ^ (p - 1)
          ≤ (Real.exp (-(t / 2))) ^ (p - 1) := Real.rpow_le_rpow (by positivity) hfrac hp1.le
        _ = Real.exp (-((p - 1) * t / 2)) := by rw [← Real.exp_mul]; congr 1; ring
    have hfact : (Real.exp t - 1) ^ (p - 1) - (2 * (Real.exp t - 1) / (Real.exp t + 1)) ^ (p - 1) =
        (Real.exp t - 1) ^ (p - 1) * (1 - (2 / (Real.exp t + 1)) ^ (p - 1)) := by
      rw [show 2 * (Real.exp t - 1) / (Real.exp t + 1) =
          (Real.exp t - 1) * (2 / (Real.exp t + 1)) by ring,
        Real.mul_rpow het1.le (by positivity)]
      ring
    have hstep1 : (Real.exp t - 1) ^ (p - 1) * (1 - Real.exp (-((p - 1) * t / 2))) ≤
        (Real.exp t - 1) ^ (p - 1) * (1 - (2 / (Real.exp t + 1)) ^ (p - 1)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hrpow_le 1) (Real.rpow_nonneg het1.le _)
    have hsplit : Real.exp t - 1 = Real.exp (t / 2) * (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add, show t / 2 + t / 2 = t by ring,
        add_neg_cancel, Real.exp_zero]
    have hsinh_ge : t / 2 ≤ Real.exp (t / 2) - Real.exp (-(t / 2)) := by
      have h1 : t / 2 + 1 ≤ Real.exp (t / 2) := Real.add_one_le_exp (t / 2)
      have h2 : Real.exp (-(t / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hprod_eq : (Real.exp t - 1) ^ (p - 1) * (1 - Real.exp (-((p - 1) * t / 2))) =
        (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ (p - 1) * (Real.exp ((p - 1) * t / 2) - 1) := by
      rw [hsplit, Real.mul_rpow (Real.exp_pos _).le (by linarith), ← Real.exp_mul,
        mul_comm (Real.exp _), mul_assoc]
      congr 1
      rw [mul_sub, mul_one, ← Real.exp_add]
      have h0 : t / 2 * (p - 1) + -((p - 1) * t / 2) = 0 := by ring
      rw [h0, Real.exp_zero, show t / 2 * (p - 1) = (p - 1) * t / 2 by ring]
    have hexp2 : (p - 1) * t / 2 ≤ Real.exp ((p - 1) * t / 2) - 1 := by
      linarith [Real.add_one_le_exp ((p - 1) * t / 2)]
    have hstep2 : (t / 2) ^ (p - 1) * ((p - 1) * t / 2) ≤
        (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ (p - 1) *
          (Real.exp ((p - 1) * t / 2) - 1) :=
      mul_le_mul (Real.rpow_le_rpow (by positivity) hsinh_ge hp1.le) hexp2 (by positivity)
        (Real.rpow_nonneg (by linarith) _)
    have halg : (p - 1) * (2 : ℝ) ^ (-p) * t ^ p = (t / 2) ^ (p - 1) * ((p - 1) * t / 2) := by
      rw [Real.div_rpow htpos.le zero_le_two, Real.rpow_neg zero_le_two]
      have h2p : (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ p := by
        rw [← Real.rpow_add_one two_ne_zero, sub_add_cancel]
      have htp : t ^ (p - 1) * t = t ^ p := by
        rw [← Real.rpow_add_one htpos.ne', sub_add_cancel]
      field_simp [(Real.rpow_pos_of_pos zero_lt_two _).ne']
      calc t ^ p * (2 : ℝ) ^ (p - 1) * 2
          = (t ^ (p - 1) * t) * ((2 : ℝ) ^ (p - 1) * 2) := by rw [htp]; ring
        _ = (2 : ℝ) ^ p * t ^ (p - 1) * t := by rw [h2p]; ring
    linarith [hfact, hstep1, hprod_eq, hstep2, halg]

private theorem signedPow_mul_cutoff_rpow_le {p a b α β : ℝ} (hp : 1 < p)
    (ha : 0 < a) (hb : 0 < b) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    signedPow p (a - b) * (α ^ p * a ^ (1 - p) - β ^ p * b ^ (1 - p)) ≤
      -((p - 1) * (2 : ℝ) ^ (-p)) * (min α β) ^ p * |Real.log a - Real.log b| ^ p +
        (2 : ℝ) ^ (p - 1) * |α - β| ^ p := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcase : ∀ {a' b' α' β' : ℝ}, 0 < a' → 0 < b' → b' ≤ a' → 0 ≤ α' → 0 ≤ β' →
      signedPow p (a' - b') * (α' ^ p * a' ^ (1 - p) - β' ^ p * b' ^ (1 - p)) ≤
        -((p - 1) * (2 : ℝ) ^ (-p)) * (min α' β') ^ p * |Real.log a' - Real.log b'| ^ p +
          (2 : ℝ) ^ (p - 1) * |α' - β'| ^ p := by
    intro a' b' α' β' ha' hb' hba hα' hβ'
    rcases eq_or_lt_of_le hba with rfl | hlt
    · simp only [sub_self, signedPow_zero, zero_mul, abs_zero, Real.zero_rpow hp0.ne', mul_zero,
        zero_add]
      positivity
    · set t := Real.log a' - Real.log b'
      have ht : 0 < t := sub_pos.mpr (Real.log_lt_log hb' hlt)
      have ha_eq : a' = b' * Real.exp t := by
        dsimp [t]; rw [Real.exp_sub, Real.exp_log ha', Real.exp_log hb', mul_div_cancel₀ _ hb'.ne']
      have hfactor : signedPow p (a' - b') * (α' ^ p * a' ^ (1 - p) - β' ^ p * b' ^ (1 - p)) =
          (1 - Real.exp (-t)) ^ (p - 1) * α' ^ p - (Real.exp t - 1) ^ (p - 1) * β' ^ p := by
        rw [signedPow_of_pos (sub_pos.mpr hlt), ha_eq,
          show b' * Real.exp t - b' = b' * (Real.exp t - 1) by ring,
          Real.mul_rpow hb'.le (sub_nonneg.mpr (Real.one_le_exp ht.le)),
          Real.mul_rpow hb'.le (Real.exp_pos t).le,
          show α' ^ p * (b' ^ (1 - p) * Real.exp t ^ (1 - p)) - β' ^ p * b' ^ (1 - p) =
            b' ^ (1 - p) * (α' ^ p * Real.exp t ^ (1 - p) - β' ^ p) by ring]
        have hb1 : b' ^ (p - 1) * b' ^ (1 - p) = 1 := by
          rw [← Real.rpow_add hb', show (p - 1) + (1 - p) = 0 by ring, Real.rpow_zero]
        have hexp_f : (Real.exp t - 1) ^ (p - 1) * Real.exp t ^ (1 - p) =
            (1 - Real.exp (-t)) ^ (p - 1) := by
          rw [← Real.exp_mul, show t * (1 - p) = (-t) * (p - 1) by ring, Real.exp_mul,
            ← Real.mul_rpow (sub_nonneg.mpr (Real.one_le_exp ht.le)) (Real.exp_pos _).le,
            sub_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc b' ^ (p - 1) * (Real.exp t - 1) ^ (p - 1) *
              (b' ^ (1 - p) * (α' ^ p * Real.exp t ^ (1 - p) - β' ^ p))
            = (b' ^ (p - 1) * b' ^ (1 - p)) *
                ((Real.exp t - 1) ^ (p - 1) * Real.exp t ^ (1 - p) * α' ^ p -
                  (Real.exp t - 1) ^ (p - 1) * β' ^ p) := by ring
          _ = _ := by rw [hb1, one_mul, hexp_f]
      rw [hfactor, abs_of_pos ht]
      have hlow := exp_caccioppoli_lower hp ht.le
      rcases le_total α' β' with hαβ | hβα
      · rw [min_eq_left hαβ]
        have h1me : 1 - Real.exp (-t) ≤ 2 * (Real.exp t - 1) / (Real.exp t + 1) := by
          have het1 : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
          have hden : 0 < Real.exp t + 1 := by positivity
          rw [show 1 - Real.exp (-t) = (Real.exp t - 1) * Real.exp (-t) by
              rw [sub_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero],
            show 2 * (Real.exp t - 1) / (Real.exp t + 1) =
              (Real.exp t - 1) * (2 / (Real.exp t + 1)) by ring]
          refine mul_le_mul_of_nonneg_left ?_ het1.le
          rw [le_div_iff₀ hden, Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos t)]
          linarith [Real.one_lt_exp_iff.mpr ht]
        have hpow_le : (1 - Real.exp (-t)) ^ (p - 1) ≤
            (2 * (Real.exp t - 1) / (Real.exp t + 1)) ^ (p - 1) :=
          Real.rpow_le_rpow (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) h1me hp1.le
        have hαp : α' ^ p ≤ β' ^ p := Real.rpow_le_rpow hα' hαβ hp0.le
        have hterm1 : (1 - Real.exp (-t)) ^ (p - 1) * α' ^ p -
            (Real.exp t - 1) ^ (p - 1) * β' ^ p ≤
            -((Real.exp t - 1) ^ (p - 1) - (2 * (Real.exp t - 1) / (Real.exp t + 1)) ^ (p - 1)) *
              α' ^ p := by
          nlinarith [Real.rpow_nonneg (sub_nonneg.mpr (Real.one_le_exp ht.le)) (p - 1),
            Real.rpow_nonneg hα' p]
        have hterm2 : -((Real.exp t - 1) ^ (p - 1) -
            (2 * (Real.exp t - 1) / (Real.exp t + 1)) ^ (p - 1)) * α' ^ p ≤
            -((p - 1) * (2 : ℝ) ^ (-p)) * α' ^ p * t ^ p := by
          nlinarith [Real.rpow_nonneg hα' p]
        have hrem : 0 ≤ (2 : ℝ) ^ (p - 1) * |α' - β'| ^ p := by positivity
        linarith
      · rw [min_eq_right hβα]
        set d := α' - β'
        have hd : 0 ≤ d := sub_nonneg.mpr hβα
        set θ := (1 + Real.exp (-t)) / 2
        have hθ0 : 0 < θ := by positivity
        have h1mθ : 1 - θ = (1 - Real.exp (-t)) / 2 := by dsimp [θ]; ring
        have h1mθ_pos : 0 < 1 - θ := by
          rw [h1mθ]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
        have hconv : α' ^ p ≤ θ ^ (1 - p) * β' ^ p + (1 - θ) ^ (1 - p) * d ^ p := by
          have h := (convexOn_rpow hp.le).2 (mem_Ici.mpr (div_nonneg hβ' hθ0.le))
            (mem_Ici.mpr (div_nonneg hd h1mθ_pos.le)) hθ0.le h1mθ_pos.le (add_sub_cancel θ 1)
          simp only [smul_eq_mul] at h
          have hsum : θ * (β' / θ) + (1 - θ) * (d / (1 - θ)) = α' := by
            rw [mul_div_cancel₀ _ hθ0.ne', mul_div_cancel₀ _ h1mθ_pos.ne']; dsimp [d]; ring
          rw [hsum, Real.div_rpow hβ' hθ0.le, Real.div_rpow hd h1mθ_pos.le] at h
          have hs1 : θ * (β' ^ p / θ ^ p) = θ ^ (1 - p) * β' ^ p := by
            calc θ * (β' ^ p / θ ^ p)
                = (θ ^ (1 : ℝ) / θ ^ p) * β' ^ p := by rw [Real.rpow_one]; ring
              _ = θ ^ (1 - p) * β' ^ p := by rw [← Real.rpow_sub hθ0]
          have hs2 : (1 - θ) * (d ^ p / (1 - θ) ^ p) = (1 - θ) ^ (1 - p) * d ^ p := by
            calc (1 - θ) * (d ^ p / (1 - θ) ^ p)
                = ((1 - θ) ^ (1 : ℝ) / (1 - θ) ^ p) * d ^ p := by rw [Real.rpow_one]; ring
              _ = (1 - θ) ^ (1 - p) * d ^ p := by rw [← Real.rpow_sub h1mθ_pos]
          linarith
        have h1e_pos : 0 < 1 - Real.exp (-t) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
        have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg h1e_pos.le (p - 1))
        have hc1 : (1 - Real.exp (-t)) ^ (p - 1) * θ ^ (1 - p) =
            (2 * (Real.exp t - 1) / (Real.exp t + 1)) ^ (p - 1) := by
          rw [show (1 : ℝ) - p = -(p - 1) by ring, Real.rpow_neg hθ0.le, ← div_eq_mul_inv,
            ← Real.div_rpow h1e_pos.le hθ0.le]
          congr 1; dsimp [θ]
          rw [Real.exp_neg]
          field_simp [(Real.exp_pos t).ne', (by positivity : (0 : ℝ) < Real.exp t + 1).ne']
        have hc2 : (1 - Real.exp (-t)) ^ (p - 1) * (1 - θ) ^ (1 - p) = (2 : ℝ) ^ (p - 1) := by
          rw [show (1 : ℝ) - p = -(p - 1) by ring, Real.rpow_neg h1mθ_pos.le, ← div_eq_mul_inv,
            ← Real.div_rpow h1e_pos.le h1mθ_pos.le, h1mθ]
          congr 1; field_simp [h1e_pos.ne']
        rw [mul_add, ← mul_assoc, hc1, ← mul_assoc, hc2, ← abs_of_nonneg hd] at hmul
        nlinarith [Real.rpow_nonneg hβ' p]
  rcases le_total b a with hba | hab
  · exact hcase ha hb hba hα hβ
  · have h := hcase hb ha hab hβ hα
    have hs : signedPow p (a - b) = -signedPow p (b - a) := by rw [← signedPow_neg]; ring_nf
    rw [hs, min_comm, abs_sub_comm (Real.log a), abs_sub_comm α]
    linarith

private theorem rpow_sub_rpow_lip_unit {p x y : ℝ} (hp : 1 < p)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |x ^ p - y ^ p| ≤ p * |x - y| := by
  have hle : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → b ^ p - a ^ p ≤ p * (b - a) := by
    intro a b ha hab hb1
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc a b) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
      have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t :=
        fun t ht ↦ by
          simpa using Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl (ha.trans_lt ht.1).ne')
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
        (fun t ↦ p * t ^ (p - 1)) hlt hcont hderiv
      have hc0 : 0 ≤ c := ha.trans hc.1.le
      have hc1 : c ≤ 1 := hc.2.le.trans hb1
      have hcp : c ^ (p - 1) ≤ 1 := Real.rpow_le_one hc0 hc1 (by linarith)
      have hslope : b ^ p - a ^ p = p * c ^ (p - 1) * (b - a) := by
        rw [hmv, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      rw [hslope]
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcp (by linarith)) (sub_nonneg.mpr hab)
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx0 hxy (by linarith))),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle x y hx0 hxy hy1
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy0 hyx (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle y x hy0 hyx hx1

private theorem rpow_neg_lip {p δ x y : ℝ} (hp : 1 < p) (hδ : 0 < δ)
    (hx : δ ≤ x) (hy : δ ≤ y) :
    |x ^ (1 - p) - y ^ (1 - p)| ≤ (p - 1) * δ ^ (-p) * |x - y| := by
  have hle : ∀ a b : ℝ, δ ≤ a → a ≤ b → a ^ (1 - p) - b ^ (1 - p) ≤
      (p - 1) * δ ^ (-p) * (b - a) := by
    intro a b ha hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - p)) (Icc a b) :=
        fun t ht ↦ (Real.continuousAt_rpow_const t (1 - p)
          (Or.inl (hδ.trans_le (ha.trans ht.1)).ne')).continuousWithinAt
      have hderiv : ∀ t ∈ Ioo a b,
          HasDerivAt (fun s : ℝ ↦ s ^ (1 - p)) ((1 - p) * t ^ (-p)) t := fun t ht ↦ by
        have h := Real.hasDerivAt_rpow_const (x := t) (p := 1 - p)
          (Or.inl (hδ.trans_le (ha.trans ht.1.le)).ne')
        simpa [show (1 - p) - 1 = -p by ring] using h
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - p))
        (fun t ↦ (1 - p) * t ^ (-p)) hlt hcont hderiv
      have hcδ : δ ≤ c := ha.trans hc.1.le
      have hcp : c ^ (-p) ≤ δ ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hδ hcδ (by linarith)
      have hslope : b ^ (1 - p) - a ^ (1 - p) = (1 - p) * c ^ (-p) * (b - a) := by
        rw [hmv, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      have hneg : a ^ (1 - p) - b ^ (1 - p) = (p - 1) * c ^ (-p) * (b - a) := by linarith
      rw [hneg]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcp (by linarith))
        (sub_nonneg.mpr hab)
  rcases le_total x y with hxy | hyx
  · have hdec : y ^ (1 - p) ≤ x ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos (hδ.trans_le hx) hxy (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hdec), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle x y hx hxy
  · have hdec : x ^ (1 - p) ≤ y ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos (hδ.trans_le hy) hyx (by linarith)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hdec), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle y x hy hyx

private theorem memW0sp_cutoff_rpow (hΩb : Bornology.IsBounded Ω) {r p δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hp : 1 < p) (hδ : 0 < δ) {z : Rn N} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball z (2 * ρ) ⊆ Ω) {w : Rn N → ℝ} (hw : MemW0sp Ω r p w)
    (hw_nonneg : ∀ x, 0 ≤ w x) (φ : ContDiffBump z)
    (hφ_rOut : φ.rOut = 3 * ρ / 2) :
    MemW0sp Ω r p (fun x ↦ φ x ^ p * (w x + δ) ^ (1 - p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hwc : Continuous w := ((memC0_iff Ω w).mp ((memW0sp_iff Ω r p w).mp hw).1).1
  have hwg : gagliardo r p w ≠ ⊤ := ((memW0sp_iff Ω r p w).mp hw).2
  have hφ_supp : ∀ x, x ∉ Ω → φ x = 0 := fun x hx ↦ by
    by_contra hne
    have hmem : x ∈ Function.support φ := hne
    rw [φ.support_eq, hφ_rOut] at hmem
    exact hx (hball (ball_subset_ball (by linarith) hmem))
  have hφ_mem : MemW0sp Ω r p φ :=
    memW0sp_of_isC01_subset hΩb hr0 hr1 hp.le
      ((isC01_iff _).mpr ⟨φ.contDiff (n := 1), φ.hasCompactSupport⟩) hφ_supp
  have hφg : gagliardo r p φ ≠ ⊤ := ((memW0sp_iff Ω r p φ).mp hφ_mem).2
  let ψ : Rn N → ℝ := fun x ↦ φ x ^ p * (w x + δ) ^ (1 - p)
  rw [memW0sp_iff, memC0_iff]
  refine ⟨⟨(φ.continuous.rpow_const fun _ ↦ Or.inr hp0.le).mul
      ((hwc.add continuous_const).rpow_const fun x ↦
        Or.inl (by change w x + δ ≠ 0; linarith [hw_nonneg x])),
    fun x hx ↦ by simp [hφ_supp x hx, Real.zero_rpow hp0.ne']⟩, ?_⟩
  let C₁ : ℝ := p * δ ^ (1 - p)
  let C₂ : ℝ := (p - 1) * δ ^ (-p)
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  have hlip : ∀ x y : Rn N, |ψ x - ψ y| ≤ C₁ * |φ x - φ y| + C₂ * |w x - w y| := by
    intro x y
    have hux : δ ≤ w x + δ := by linarith [hw_nonneg x]
    have huy : δ ≤ w y + δ := by linarith [hw_nonneg y]
    have hux_le : (w x + δ) ^ (1 - p) ≤ δ ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos hδ hux (by linarith)
    have hφy_le : φ y ^ p ≤ 1 := Real.rpow_le_one φ.nonneg φ.le_one hp0.le
    calc |ψ x - ψ y|
        = |(φ x ^ p - φ y ^ p) * (w x + δ) ^ (1 - p) +
            φ y ^ p * ((w x + δ) ^ (1 - p) - (w y + δ) ^ (1 - p))| := by dsimp [ψ]; ring_nf
      _ ≤ |(φ x ^ p - φ y ^ p) * (w x + δ) ^ (1 - p)| +
            |φ y ^ p * ((w x + δ) ^ (1 - p) - (w y + δ) ^ (1 - p))| := abs_add_le _ _
      _ = |φ x ^ p - φ y ^ p| * (w x + δ) ^ (1 - p) +
            φ y ^ p * |(w x + δ) ^ (1 - p) - (w y + δ) ^ (1 - p)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hδ.trans_le hux).le _),
            abs_of_nonneg (Real.rpow_nonneg φ.nonneg _)]
      _ ≤ (p * |φ x - φ y|) * δ ^ (1 - p) +
            1 * ((p - 1) * δ ^ (-p) * |(w x + δ) - (w y + δ)|) :=
          add_le_add
            (mul_le_mul (rpow_sub_rpow_lip_unit hp φ.nonneg φ.le_one φ.nonneg φ.le_one) hux_le
              (Real.rpow_nonneg (hδ.trans_le hux).le _) (by positivity))
            (mul_le_mul hφy_le (rpow_neg_lip hp hδ hux huy) (abs_nonneg _) zero_le_one)
      _ = C₁ * |φ x - φ y| + C₂ * |w x - w y| := by
          rw [add_sub_add_right_eq_sub]; dsimp [C₁, C₂]; ring
  have hle : gagliardo r p ψ ≤
      ENNReal.ofReal (2 * C₁) * gagliardo r p φ + ENNReal.ofReal (2 * C₂) * gagliardo r p w := by
    have hadd_le : ∀ a b : ℝ≥0∞, (a + b) ^ p ≤
        ENNReal.ofReal ((2 : ℝ) ^ p) * a ^ p + ENNReal.ofReal ((2 : ℝ) ^ p) * b ^ p := by
      intro a b
      calc (a + b) ^ p ≤ (2 * max a b) ^ p :=
            ENNReal.rpow_le_rpow
              ((add_le_add (le_max_left a b) (le_max_right a b)).trans_eq (two_mul _).symm) hp0.le
        _ = ENNReal.ofReal ((2 : ℝ) ^ p) * (max a b) ^ p := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
              ← ENNReal.ofReal_rpow_of_nonneg zero_le_two hp0.le, ENNReal.ofReal_ofNat]
        _ ≤ _ := by
            rcases le_total a b with hab | hba
            · rw [max_eq_right hab]; exact le_add_of_nonneg_left zero_le
            · rw [max_eq_left hba]; exact le_add_of_nonneg_right zero_le
    refine (ENNReal.rpow_le_rpow_iff hp0).mp ?_
    calc gagliardo r p ψ ^ p
        = ∫⁻ z, ‖ψ z.1 - ψ z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + r * p) ∂(volume.prod volume) :=
          gagliardo_pow_eq_lintegral hp0 ψ
      _ ≤ ∫⁻ z, (ENNReal.ofReal ((2 * C₁) ^ p) *
            (‖φ z.1 - φ z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + r * p)) +
            ENNReal.ofReal ((2 * C₂) ^ p) *
            (‖w z.1 - w z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + r * p))) ∂(volume.prod volume) := by
          refine lintegral_mono fun ⟨x, y⟩ ↦ ?_
          have h1 : ‖ψ x - ψ y‖ₑ ≤
              ENNReal.ofReal C₁ * ‖φ x - φ y‖ₑ + ENNReal.ofReal C₂ * ‖w x - w y‖ₑ := by
            rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
              ← ENNReal.ofReal_mul hC₁, ← ENNReal.ofReal_mul hC₂,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hlip x y)
          have h2 := (ENNReal.rpow_le_rpow h1 hp0.le).trans (hadd_le _ _)
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ENNReal.ofReal_rpow_of_nonneg hC₁ hp0.le,
            ENNReal.ofReal_rpow_of_nonneg hC₂ hp0.le, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← Real.mul_rpow zero_le_two hC₁, ← Real.mul_rpow zero_le_two hC₂] at h2
          calc ‖ψ x - ψ y‖ₑ ^ p / ‖x - y‖ₑ ^ ((N : ℝ) + r * p)
              ≤ (ENNReal.ofReal ((2 * C₁) ^ p) * ‖φ x - φ y‖ₑ ^ p +
                  ENNReal.ofReal ((2 * C₂) ^ p) * ‖w x - w y‖ₑ ^ p) /
                  ‖x - y‖ₑ ^ ((N : ℝ) + r * p) := ENNReal.div_le_div_right h2 _
            _ = _ := by rw [ENNReal.add_div, mul_div_assoc, mul_div_assoc]
      _ = ENNReal.ofReal ((2 * C₁) ^ p) * gagliardo r p φ ^ p +
            ENNReal.ofReal ((2 * C₂) ^ p) * gagliardo r p w ^ p := by
          have hm1 : Measurable (fun z : Rn N × Rn N ↦ ENNReal.ofReal ((2 * C₁) ^ p) *
              (‖φ z.1 - φ z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + r * p))) :=
            measurable_const.mul (((((φ.continuous.comp continuous_fst).sub
              (φ.continuous.comp continuous_snd)).eNorm.measurable).pow_const p).div
              (((continuous_fst.sub continuous_snd).eNorm.measurable).pow_const _))
          rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← gagliardo_pow_eq_lintegral hp0,
            ← gagliardo_pow_eq_lintegral hp0]
      _ ≤ (ENNReal.ofReal (2 * C₁) * gagliardo r p φ +
            ENNReal.ofReal (2 * C₂) * gagliardo r p w) ^ p := by
          have hmul1 : ENNReal.ofReal ((2 * C₁) ^ p) * gagliardo r p φ ^ p =
              (ENNReal.ofReal (2 * C₁) * gagliardo r p φ) ^ p := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
          have hmul2 : ENNReal.ofReal ((2 * C₂) ^ p) * gagliardo r p w ^ p =
              (ENNReal.ofReal (2 * C₂) * gagliardo r p w) ^ p := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
          rw [hmul1, hmul2]
          exact ENNReal.add_rpow_le_rpow_add _ _ hp.le
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφg,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwg⟩) hle

private theorem log_caccioppoli_ball (hΩb : Bornology.IsBounded Ω) {r p : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hp : 1 < p) {z : Rn N} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball z (2 * ρ) ⊆ Ω) {w : Rn N → ℝ} (hw : MemW0sp Ω r p w)
    (hw_nonneg : ∀ x, 0 ≤ w x)
    (hsuper : ∀ ψ, MemW0sp Ω r p ψ → (∀ x, 0 ≤ ψ x) → 0 ≤ fracPLapPairing r p w ψ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
      MeasureTheory.gagliardoSeminorm N r p (ball z ρ) volume (fun x ↦ Real.log (w x + δ)) ≤
        ENNReal.ofReal K := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hwc : Continuous w := ((memC0_iff Ω w).mp ((memW0sp_iff Ω r p w).mp hw).1).1
  let φ : ContDiffBump z := ⟨ρ, 3 * ρ / 2, hρ, by linarith⟩
  have hφ_supp : ∀ x, x ∉ Ω → φ x = 0 := fun x hx ↦ by
    by_contra hne
    have hmem : x ∈ Function.support φ := hne
    rw [φ.support_eq] at hmem
    exact hx (hball (ball_subset_ball (by dsimp only [φ]; linarith) hmem))
  have hφ_mem : MemW0sp Ω r p φ :=
    memW0sp_of_isC01_subset hΩb hr0 hr1 hp.le
      ((isC01_iff _).mpr ⟨φ.contDiff (n := 1), φ.hasCompactSupport⟩) hφ_supp
  have hφg : gagliardo r p φ ≠ ⊤ := ((memW0sp_iff Ω r p φ).mp hφ_mem).2
  set c_p : ℝ := (p - 1) * (2 : ℝ) ^ (-p)
  have hcp : 0 < c_p := by positivity
  let K : ℝ := ((2 : ℝ) ^ (p - 1) / c_p) ^ (1 / p) * gagliardoReal r p φ
  refine ⟨K, mul_nonneg (by positivity) (gagliardoReal_nonneg r p φ), fun δ hδ ↦ ?_⟩
  let ψ : Rn N → ℝ := fun x ↦ φ x ^ p * (w x + δ) ^ (1 - p)
  have hψ_mem : MemW0sp Ω r p ψ :=
    memW0sp_cutoff_rpow hΩb hr0 hr1 hp hδ hρ hball hw hw_nonneg φ rfl
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun x ↦
    mul_nonneg (Real.rpow_nonneg φ.nonneg p) (Real.rpow_nonneg (by linarith [hw_nonneg x]) _)
  have hsup : 0 ≤ fracPLapPairing r p w ψ := hsuper ψ hψ_mem hψ_nn
  let lhs : Rn N × Rn N → ℝ := fun q ↦
    c_p * (min (φ q.1) (φ q.2)) ^ p * |Real.log (w q.1 + δ) - Real.log (w q.2 + δ)| ^ p /
      ‖q.1 - q.2‖ ^ ((N : ℝ) + r * p)
  let rhs : Rn N × Rn N → ℝ := fun q ↦
    (2 : ℝ) ^ (p - 1) * (|φ q.1 - φ q.2| ^ p / ‖q.1 - q.2‖ ^ ((N : ℝ) + r * p)) -
      signedPow p (w q.1 - w q.2) * (ψ q.1 - ψ q.2) / ‖q.1 - q.2‖ ^ ((N : ℝ) + r * p)
  have hpt : ∀ q : Rn N × Rn N, lhs q ≤ rhs q := fun ⟨x, y⟩ ↦ by
    dsimp [lhs, rhs]
    rw [← mul_div_assoc, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    have h := signedPow_mul_cutoff_rpow_le hp (a := w x + δ) (b := w y + δ)
      (by linarith [hw_nonneg x]) (by linarith [hw_nonneg y])
      (φ.nonneg (x := x)) (φ.nonneg (x := y))
    rw [add_sub_add_right_eq_sub] at h
    dsimp [ψ, c_p] at h ⊢; linarith
  have hφ_int : Integrable (fun q : Rn N × Rn N ↦
      |φ q.1 - φ q.2| ^ p / ‖q.1 - q.2‖ ^ ((N : ℝ) + r * p)) (volume.prod volume) := by
    refine (integrable_gagliardoDiffQuotient_pow hp0 φ.continuous hφg).congr
      (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
    by_cases hxy : x = y
    · simp [hxy, MeasureTheory.gagliardoDiffQuotient_apply, Real.zero_rpow hp0.ne']
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      dsimp only
      rw [MeasureTheory.gagliardoDiffQuotient_apply, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hpos _),
        Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hpos.le _),
        ← Real.rpow_mul hpos.le, div_mul_cancel₀ _ hp0.ne']
  have hpair_int : Integrable (fun q : Rn N × Rn N ↦
      signedPow p (w q.1 - w q.2) * (ψ q.1 - ψ q.2) / ‖q.1 - q.2‖ ^ ((N : ℝ) + r * p))
      (volume.prod volume) := integrable_fracPLapPairing hp hw hψ_mem
  have hrhs_int : Integrable rhs (volume.prod volume) :=
    (hφ_int.const_mul _).sub hpair_int
  have hlogc : Continuous (fun x ↦ Real.log (w x + δ)) :=
    (hwc.add continuous_const).log fun x ↦ (by linarith [hw_nonneg x] : w x + δ ≠ 0)
  have hlhs_meas : AEStronglyMeasurable lhs (volume.prod volume) :=
    (((continuous_const.mul (((φ.continuous.comp continuous_fst).min
      (φ.continuous.comp continuous_snd)).rpow_const fun _ ↦ Or.inr hp0.le)).mul
      (((hlogc.comp continuous_fst).sub (hlogc.comp continuous_snd)).abs.rpow_const
        fun _ ↦ Or.inr hp0.le)).measurable.div
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _)).aestronglyMeasurable
  have hlhs_nn : ∀ q, 0 ≤ lhs q := fun ⟨x, y⟩ ↦ by
    dsimp [lhs]; exact div_nonneg (mul_nonneg (mul_nonneg hcp.le
      (Real.rpow_nonneg (le_min φ.nonneg φ.nonneg) _))
      (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (norm_nonneg _) _)
  have hlhs_int : Integrable lhs (volume.prod volume) :=
    hrhs_int.mono' hlhs_meas (Eventually.of_forall fun q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hlhs_nn q)]; exact hpt q)
  have hint_le : ∫ q in ball z ρ ×ˢ ball z ρ, lhs q ∂(volume.prod volume) ≤
      (2 : ℝ) ^ (p - 1) * gagliardoReal r p φ ^ p := by
    calc ∫ q in ball z ρ ×ˢ ball z ρ, lhs q ∂(volume.prod volume)
        ≤ ∫ q, lhs q ∂(volume.prod volume) :=
          setIntegral_le_integral hlhs_int (Eventually.of_forall hlhs_nn)
      _ ≤ ∫ q, rhs q ∂(volume.prod volume) := integral_mono hlhs_int hrhs_int hpt
      _ = (2 : ℝ) ^ (p - 1) * gagliardoReal r p φ ^ p - fracPLapPairing r p w ψ := by
          dsimp [rhs]
          rw [integral_sub (hφ_int.const_mul _) hpair_int, integral_const_mul,
            ← gagliardoReal_pow_eq_integral hp0 φ.continuous, fracPLapPairing_def]
      _ ≤ (2 : ℝ) ^ (p - 1) * gagliardoReal r p φ ^ p := by linarith
  have hball_eq : ∫ q in ball z ρ ×ˢ ball z ρ, lhs q ∂(volume.prod volume) =
      c_p * ∫ q in ball z ρ ×ˢ ball z ρ,
        |Real.log (w q.1 + δ) - Real.log (w q.2 + δ)| ^ p / ‖q.1 - q.2‖ ^ ((N : ℝ) + r * p)
        ∂(volume.prod volume) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_ball.prod measurableSet_ball)
      fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
    have hφx : φ x = 1 := φ.one_of_mem_closedBall (ball_subset_closedBall hx)
    have hφy : φ y = 1 := φ.one_of_mem_closedBall (ball_subset_closedBall hy)
    dsimp [lhs]; rw [hφx, hφy, min_self, Real.one_rpow, mul_one, mul_div_assoc]
  have hlog_int : IntegrableOn (fun q : Rn N × Rn N ↦
      |Real.log (w q.1 + δ) - Real.log (w q.2 + δ)| ^ p / ‖q.1 - q.2‖ ^ ((N : ℝ) + r * p))
      (ball z ρ ×ˢ ball z ρ) (volume.prod volume) := by
    refine IntegrableOn.congr_fun (hlhs_int.integrableOn.const_mul c_p⁻¹) ?_
      (measurableSet_ball.prod measurableSet_ball)
    intro ⟨x, y⟩ ⟨hx, hy⟩
    have hφx : φ x = 1 := φ.one_of_mem_closedBall (ball_subset_closedBall hx)
    have hφy : φ y = 1 := φ.one_of_mem_closedBall (ball_subset_closedBall hy)
    dsimp [lhs]; rw [hφx, hφy, min_self, Real.one_rpow, mul_one, mul_div_assoc,
      inv_mul_cancel_left₀ hcp.ne']
  have hKp : K ^ p = ((2 : ℝ) ^ (p - 1) / c_p) * gagliardoReal r p φ ^ p := by
    dsimp [K]
    rw [Real.mul_rpow (by positivity) (gagliardoReal_nonneg r p φ),
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hset_le : ∫ q in ball z ρ ×ˢ ball z ρ,
      |Real.log (w q.1 + δ) - Real.log (w q.2 + δ)| ^ p / ‖q.1 - q.2‖ ^ ((N : ℝ) + r * p)
      ∂(volume.prod volume) ≤ K ^ p := by
    rw [hKp, div_mul_eq_mul_div, le_div_iff₀' hcp, ← hball_eq]; exact hint_le
  refine (ENNReal.rpow_le_rpow_iff hp0).mp ?_
  rw [MeasureTheory.gagliardoSeminorm_apply, Measure.prod_restrict, eLpNorm'_eq_lintegral_eNorm,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg
      (show 0 ≤ K from mul_nonneg (by positivity) (gagliardoReal_nonneg r p φ)) hp0.le]
  have heq_lint : ∫⁻ q in ball z ρ ×ˢ ball z ρ,
      ‖MeasureTheory.gagliardoDiffQuotient N r p (fun x ↦ Real.log (w x + δ)) q‖ₑ ^ p
      ∂(volume.prod volume) =
      ENNReal.ofReal (∫ q in ball z ρ ×ˢ ball z ρ,
        |Real.log (w q.1 + δ) - Real.log (w q.2 + δ)| ^ p / ‖q.1 - q.2‖ ^ ((N : ℝ) + r * p)
        ∂(volume.prod volume)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hlog_int
      (Eventually.of_forall fun _ ↦ div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _))]
    refine setLIntegral_congr_fun (measurableSet_ball.prod measurableSet_ball) fun ⟨x, y⟩ _ ↦ ?_
    by_cases hxy : x = y
    · simp [hxy, MeasureTheory.gagliardoDiffQuotient_apply, ENNReal.zero_rpow_of_pos hp0,
        Real.zero_rpow hp0.ne']
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      rw [MeasureTheory.gagliardoDiffQuotient_apply, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hpos _),
        Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hpos.le _),
        ← Real.rpow_mul hpos.le, div_mul_cancel₀ _ hp0.ne']
  rw [heq_lint]
  exact ENNReal.ofReal_le_ofReal hset_le

private theorem volume_ball_rn' (x : Rn N) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (r ^ N) * volume (ball (0 : Rn N) 1) := by
  simpa [finrank_euclideanSpace_fin] using
    Measure.addHaar_ball_of_pos (volume : Measure (Rn N)) x hr

private theorem volume_real_ball_one_pos' : 0 < volume.real (ball (0 : Rn N) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

private theorem volume_real_ball_rn' (x : Rn N) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ N * volume.real (ball (0 : Rn N) 1) := by
  rw [measureReal_def, volume_ball_rn' x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le N), measureReal_def]

private theorem volume_real_ball_pos' (x : Rn N) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball x r) := by
  rw [volume_real_ball_rn' x hr]; exact mul_pos (pow_pos hr N) volume_real_ball_one_pos'

private noncomputable def locBallAvg (u : Rn N → ℝ) (z : Rn N) (r : ℝ) : ℝ :=
  (volume.real (ball z r))⁻¹ * ∫ w in ball z r, u w

private theorem locBallAvg_diff_le [NeZero N] {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp : (N : ℝ) / s < p) {z₀ : Rn N} {ρ : ℝ} {u : Rn N → ℝ} (huc : Continuous u)
    (hug : MeasureTheory.gagliardoSeminorm N s p (ball z₀ ρ) volume u ≠ ⊤)
    {z₁ z₂ : Rn N} {r₁ r₂ D : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : 0 < D)
    (hB₁ : ball z₁ r₁ ⊆ ball z₀ ρ) (hB₂ : ball z₂ r₂ ⊆ ball z₀ ρ)
    (hdist : ∀ a ∈ ball z₁ r₁, ∀ b ∈ ball z₂ r₂, ‖a - b‖ ≤ D) :
    |locBallAvg u z₁ r₁ - locBallAvg u z₂ r₂| ≤
      (volume.real (ball z₁ r₁) * volume.real (ball z₂ r₂)) ^ (-(1 / p)) *
        D ^ (((N : ℝ) + s * p) / p) *
        (MeasureTheory.gagliardoSeminorm N s p (ball z₀ ρ) volume u).toReal := by
  have hp1 : 1 < p := by
    have h1 : 1 ≤ (N : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne N))
    exact ((one_lt_div hs0).mpr (hs1.trans_le h1)).trans hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let B₁ := ball z₁ r₁; let B₂ := ball z₂ r₂
  have hV₁ : 0 < volume.real B₁ := volume_real_ball_pos' z₁ hr₁
  have hV₂ : 0 < volume.real B₂ := volume_real_ball_pos' z₂ hr₂
  have hint₁ : IntegrableOn u B₁ volume :=
    (huc.continuousOn.integrableOn_compact (isCompact_closedBall z₁ r₁)).mono_set
      ball_subset_closedBall
  have hint₂ : IntegrableOn u B₂ volume :=
    (huc.continuousOn.integrableOn_compact (isCompact_closedBall z₂ r₂)).mono_set
      ball_subset_closedBall
  have hdiff_eq : locBallAvg u z₁ r₁ - locBallAvg u z₂ r₂ =
      (volume.real B₁ * volume.real B₂)⁻¹ * ∫ a in B₁, ∫ b in B₂, (u a - u b) := by
    have hinner : ∀ a, ∫ b in B₂, (u a - u b) = volume.real B₂ * u a - ∫ b in B₂, u b := fun a ↦ by
      rw [integral_sub (integrableOn_const measure_ball_lt_top.ne) hint₂,
        setIntegral_const, smul_eq_mul]
    simp_rw [hinner]
    rw [integral_sub (hint₁.const_mul _) (integrableOn_const measure_ball_lt_top.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul, locBallAvg, locBallAvg]
    dsimp only [B₁, B₂] at hV₁ hV₂ ⊢; field_simp [hV₁.ne', hV₂.ne']
  have habs_int : |locBallAvg u z₁ r₁ - locBallAvg u z₂ r₂| ≤
      (volume.real B₁ * volume.real B₂)⁻¹ *
        (∫⁻ z in B₁ ×ˢ B₂, ‖u z.1 - u z.2‖ₑ ∂(volume.prod volume)).toReal := by
    rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (mul_pos hV₁ hV₂).le)]; gcongr
    have hprod_int : IntegrableOn (fun z : Rn N × Rn N ↦ |u z.1 - u z.2|) (B₁ ×ˢ B₂)
        (volume.prod volume) :=
      ((((huc.comp continuous_fst).sub (huc.comp continuous_snd)).abs.continuousOn
        ).integrableOn_compact ((isCompact_closedBall z₁ r₁).prod
        (isCompact_closedBall z₂ r₂))).mono_set
        (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
    have h1 : |∫ a in B₁, ∫ b in B₂, (u a - u b)| ≤
        ∫ z in B₁ ×ˢ B₂, |u z.1 - u z.2| ∂(volume.prod volume) := by
      rw [← Measure.prod_restrict, integral_prod _ (by rwa [Measure.prod_restrict])]
      calc |∫ a in B₁, ∫ b in B₂, (u a - u b)|
          ≤ ∫ a in B₁, |∫ b in B₂, (u a - u b)| := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun a ↦ ∫ b in B₂, (u a - u b))
        _ ≤ ∫ a in B₁, ∫ b in B₂, |u a - u b| := by
            refine setIntegral_mono_on ?_ ?_ measurableSet_ball fun a _ ↦
              by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun b ↦ u a - u b)
            · rw [show (fun a ↦ |∫ b in B₂, (u a - u b)|) =
                  fun a ↦ |volume.real B₂ * u a - ∫ b in B₂, u b| from funext fun a ↦ by
                rw [integral_sub (integrableOn_const measure_ball_lt_top.ne) hint₂,
                  setIntegral_const, smul_eq_mul]]
              exact ((((continuous_const.mul huc).sub continuous_const).abs.continuousOn
                ).integrableOn_compact (isCompact_closedBall z₁ r₁)).mono_set ball_subset_closedBall
            · rw [IntegrableOn, ← Measure.prod_restrict] at hprod_int
              exact hprod_int.integral_prod_left
    refine h1.trans_eq ?_
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hprod_int.aestronglyMeasurable]
    congr 1
    exact setLIntegral_congr_fun (measurableSet_ball.prod measurableSet_ball) fun z _ ↦
      (Real.eNorm_eq_ofReal_abs _).symm
  let μB := (volume.prod volume).restrict (B₁ ×ˢ B₂)
  have hpt : ∀ z ∈ B₁ ×ˢ B₂, ‖u z.1 - u z.2‖ₑ ≤
      ‖MeasureTheory.gagliardoDiffQuotient N s p u z‖ₑ *
        ENNReal.ofReal (D ^ (((N : ℝ) + s * p) / p)) := fun z hz ↦ by
    by_cases heq : z.1 = z.2
    · simp [heq]
    · have hpos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      rw [MeasureTheory.gagliardoDiffQuotient_apply, Real.eNorm_eq_ofReal_abs,
        Real.eNorm_eq_ofReal_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hpos _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hpos.le (hdist z.1 hz.1 z.2 hz.2) (by positivity)) (abs_nonneg _)
  have hmeas_g : AEMeasurable (fun z : Rn N × Rn N ↦
      ‖MeasureTheory.gagliardoDiffQuotient N s p u z‖ₑ) μB := by
    rw [show (fun z : Rn N × Rn N ↦ ‖MeasureTheory.gagliardoDiffQuotient N s p u z‖ₑ) =
        fun z ↦ ‖(u z.1 - u z.2) / ‖z.1 - z.2‖ ^ (((N : ℝ) + s * p) / p)‖ₑ from
      funext fun z ↦ by rw [MeasureTheory.gagliardoDiffQuotient_apply]]
    exact ((((huc.measurable.comp measurable_fst).sub (huc.measurable.comp measurable_snd)).div
      (((measurable_fst.sub measurable_snd).norm).pow_const _)).eNorm).aemeasurable
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr ⟨hp1, by
    field_simp [(sub_pos.mpr hp1).ne']; ring⟩
  have hholder : ∫⁻ z in B₁ ×ˢ B₂, ‖u z.1 - u z.2‖ₑ ∂(volume.prod volume) ≤
      MeasureTheory.gagliardoSeminorm N s p (ball z₀ ρ) volume u *
        (volume B₁ * volume B₂) ^ (1 - 1 / p) *
        ENNReal.ofReal (D ^ (((N : ℝ) + s * p) / p)) := by
    calc ∫⁻ z in B₁ ×ˢ B₂, ‖u z.1 - u z.2‖ₑ ∂(volume.prod volume)
        ≤ (∫⁻ z, ‖MeasureTheory.gagliardoDiffQuotient N s p u z‖ₑ * (1 : ℝ≥0∞) ∂μB) *
            ENNReal.ofReal (D ^ (((N : ℝ) + s * p) / p)) := by
          simp_rw [mul_one]; rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_mono' (measurableSet_ball.prod measurableSet_ball) hpt
      _ ≤ ((∫⁻ z, ‖MeasureTheory.gagliardoDiffQuotient N s p u z‖ₑ ^ p ∂μB) ^ (1 / p) *
            (∫⁻ _ : Rn N × Rn N, (1 : ℝ≥0∞) ^ (p / (p - 1)) ∂μB) ^ (1 / (p / (p - 1)))) *
            ENNReal.ofReal (D ^ (((N : ℝ) + s * p) / p)) := by
          gcongr; exact ENNReal.lintegral_mul_le_Lp_mul_Lq μB hpq hmeas_g aemeasurable_const
      _ ≤ MeasureTheory.gagliardoSeminorm N s p (ball z₀ ρ) volume u *
            (volume B₁ * volume B₂) ^ (1 - 1 / p) *
            ENNReal.ofReal (D ^ (((N : ℝ) + s * p) / p)) := by
          gcongr
          · rw [MeasureTheory.gagliardoSeminorm_apply, Measure.prod_restrict,
              eLpNorm'_eq_lintegral_eNorm]
            exact ENNReal.rpow_le_rpow
              (lintegral_mono_set (Set.prod_mono hB₁ hB₂)) (by positivity)
          · simp only [ENNReal.one_rpow, lintegral_const, one_mul, μB, Measure.restrict_apply_univ,
              Measure.prod_prod]
            rw [show 1 / (p / (p - 1)) = 1 - 1 / p by field_simp [hp0.ne', (sub_pos.mpr hp1).ne']]
  have htoReal : (∫⁻ z in B₁ ×ˢ B₂, ‖u z.1 - u z.2‖ₑ ∂(volume.prod volume)).toReal ≤
      (MeasureTheory.gagliardoSeminorm N s p (ball z₀ ρ) volume u).toReal *
        (volume.real B₁ * volume.real B₂) ^ (1 - 1 / p) *
        D ^ (((N : ℝ) + s * p) / p) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hug
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hp1.le hp0.le))
        (ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne)))
      ENNReal.ofReal_ne_top) hholder
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hD.le _)] at h
  have hpow : (volume.real B₁ * volume.real B₂)⁻¹ *
      (volume.real B₁ * volume.real B₂) ^ (1 - 1 / p) =
      (volume.real B₁ * volume.real B₂) ^ (-(1 / p)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add (mul_pos hV₁ hV₂)]; congr 1; ring
  calc |locBallAvg u z₁ r₁ - locBallAvg u z₂ r₂|
      ≤ (volume.real B₁ * volume.real B₂)⁻¹ *
          ((MeasureTheory.gagliardoSeminorm N s p (ball z₀ ρ) volume u).toReal *
            (volume.real B₁ * volume.real B₂) ^ (1 - 1 / p) *
            D ^ (((N : ℝ) + s * p) / p)) :=
        habs_int.trans (mul_le_mul_of_nonneg_left htoReal (by positivity))
    _ = _ := by
        linear_combination D ^ (((N : ℝ) + s * p) / p) *
          (MeasureTheory.gagliardoSeminorm N s p (ball z₀ ρ) volume u).toReal * hpow

private theorem locBallAvg_tendsto_self {u : Rn N → ℝ} (huc : Continuous u) (z : Rn N)
    {d : ℝ} (hd : 0 < d) :
    Tendsto (fun k : ℕ ↦ locBallAvg u z (((2 : ℝ) ^ k)⁻¹ * d)) atTop (𝓝 (u z)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp huc.continuousAt (ε / 2) (half_pos hε)
  have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹ * d) atTop (𝓝 0) := by
    simpa [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num)).mul_const d
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) δ hδ
  refine ⟨K, fun k hk ↦ ?_⟩
  let r := ((2 : ℝ) ^ k)⁻¹ * d
  have hr : 0 < r := by positivity
  have hrlt : r < δ := by have := hK k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos hr] at this
  have hVr : 0 < volume.real (ball z r) := volume_real_ball_pos' z hr
  have hint : IntegrableOn u (ball z r) volume :=
    (huc.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall
  have hsub : locBallAvg u z r - u z =
      (volume.real (ball z r))⁻¹ * ∫ w in ball z r, (u w - u z) := by
    rw [integral_sub hint (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
      smul_eq_mul, locBallAvg]; field_simp [hVr.ne']
  rw [Real.dist_eq, hsub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hVr.le)]
  have hle : |∫ w in ball z r, (u w - u z)| ≤ (ε / 2) * volume.real (ball z r) := by
    calc |∫ w in ball z r, (u w - u z)|
        ≤ ∫ w in ball z r, |u w - u z| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun w ↦ u w - u z)
      _ ≤ ∫ _ in ball z r, (ε / 2) :=
          setIntegral_mono_on (hint.sub (integrableOn_const measure_ball_lt_top.ne)).abs
            (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun w hw ↦ by
            simpa [Real.dist_eq] using (hcont ((mem_ball.mp hw).trans hrlt)).le
      _ = (ε / 2) * volume.real (ball z r) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  calc (volume.real (ball z r))⁻¹ * |∫ w in ball z r, (u w - u z)|
      ≤ (volume.real (ball z r))⁻¹ * ((ε / 2) * volume.real (ball z r)) := by gcongr
    _ = ε / 2 := by field_simp [hVr.ne']
    _ < ε := half_lt_self hε

/-- Local fractional Morrey inequality on a ball $B_\rho(z)$: for any continuous function $g$
with finite local Gagliardo seminorm on $B_\rho(z)$ and $p > N/r$,
$|g(x) - g(z)| \le C_M [g]_{W^{r,p}(B_\rho(z))} \|x - z\|^{r - N/p}$ for all $x \in B_{\rho/2}(z)$.
-/
theorem local_morrey_ball [NeZero N] {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp : (N : ℝ) / r < p) {z : Rn N} {ρ : ℝ} (_hρ : 0 < ρ) {g : Rn N → ℝ}
    (hgc : Continuous g)
    (hgg : MeasureTheory.gagliardoSeminorm N r p (ball z ρ) volume g ≠ ⊤)
    {x : Rn N} (hx : x ∈ ball z (ρ / 2)) :
    |g x - g z| ≤
      morreyConst N r p *
        (MeasureTheory.gagliardoSeminorm N r p (ball z ρ) volume g).toReal *
        ‖x - z‖ ^ (r - (N : ℝ) / p) := by
  have hp0 : 0 < p :=
    (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))) hr0).trans hp
  have hα : 0 < r - (N : ℝ) / p := by
    rw [sub_pos, div_lt_iff₀ hp0]; exact ((div_lt_iff₀ hr0).mp hp).trans_eq (mul_comm _ _)
  set G := (MeasureTheory.gagliardoSeminorm N r p (ball z ρ) volume g).toReal
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  by_cases hxz : x = z
  · rw [hxz, sub_self, abs_zero]
    have hV : 0 < volume.real (ball (0 : Rn N) 1) := volume_real_ball_one_pos'
    have h1 : 0 < 1 - (2 : ℝ) ^ (-(r - (N : ℝ) / p)) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα))
    rw [morreyConst_def]; positivity
  · set d := ‖x - z‖ with hd_def
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
    have hd_lt : d < ρ / 2 := by simpa [mem_ball, dist_eq_norm] using hx
    set V₁ := volume.real (ball (0 : Rn N) 1)
    have hV₁ : 0 < V₁ := volume_real_ball_one_pos'
    have hrad_pow : ∀ {rad : ℝ}, 0 < rad →
        (rad ^ (2 * N)) ^ (-(1 / p)) * rad ^ (((N : ℝ) + r * p) / p) =
          rad ^ (r - (N : ℝ) / p) := by
      intro rad hrad
      rw [← Real.rpow_natCast rad (2 * N), ← Real.rpow_mul hrad.le, ← Real.rpow_add hrad]
      congr 1; push_cast; field_simp [hp0.ne']; ring
    have hdyad : ∀ (c : Rn N) (rad : ℝ), 0 < rad → ball c rad ⊆ ball z ρ →
        |locBallAvg g c rad - locBallAvg g c (rad / 2)| ≤
          ((2 : ℝ) ^ (2 * N) / V₁ ^ 2) ^ (1 / p) * (2 : ℝ) ^ r * G *
            rad ^ (r - (N : ℝ) / p) := fun c rad hrad hsub ↦ by
      refine (locBallAvg_diff_le hr0 hr1 hp hgc hgg hrad (half_pos hrad)
        (mul_pos zero_lt_two hrad) hsub
        ((ball_subset_ball (by linarith)).trans hsub)
        (z₁ := c) (z₂ := c) fun a ha b hb ↦ by
          rw [mem_ball, dist_eq_norm] at ha hb
          calc ‖a - b‖ = ‖(a - c) - (b - c)‖ := by abel_nf
            _ ≤ ‖a - c‖ + ‖b - c‖ := norm_sub_le _ _
            _ ≤ 2 * rad := by linarith).trans_eq ?_
      rw [volume_real_ball_rn' c hrad, volume_real_ball_rn' c (half_pos hrad)]
      have hvol : rad ^ N * V₁ * ((rad / 2) ^ N * V₁) =
          rad ^ (2 * N) * (V₁ ^ 2 / (2 : ℝ) ^ N) := by rw [div_pow, pow_mul]; ring
      have h1 : (V₁ ^ 2 / (2 : ℝ) ^ N) ^ (-(1 / p)) = ((2 : ℝ) ^ N / V₁ ^ 2) ^ (1 / p) := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      have h2 : ((2 : ℝ) ^ N / V₁ ^ 2) ^ (1 / p) * (2 : ℝ) ^ (((N : ℝ) + r * p) / p) =
          ((2 : ℝ) ^ (2 * N) / V₁ ^ 2) ^ (1 / p) * (2 : ℝ) ^ r := by
        rw [show (2 : ℝ) ^ (((N : ℝ) + r * p) / p) = ((2 : ℝ) ^ N) ^ (1 / p) * (2 : ℝ) ^ r by
          rw [add_div, mul_div_cancel_right₀ _ hp0.ne', Real.rpow_add zero_lt_two,
            ← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul zero_le_two, mul_one_div],
          ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), div_mul_eq_mul_div,
          ← pow_add, two_mul]
      rw [hvol, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) hrad.le, h1]
      linear_combination G * rad ^ (r - (N : ℝ) / p) * h2 +
        ((2 : ℝ) ^ N / V₁ ^ 2) ^ (1 / p) * (2 : ℝ) ^ (((N : ℝ) + r * p) / p) * G * hrad_pow hrad
    have htele : ∀ c : Rn N, ball c d ⊆ ball z ρ →
        |g c - locBallAvg g c d| ≤
          ((2 : ℝ) ^ (2 * N) / V₁ ^ 2) ^ (1 / p) *
            ((2 : ℝ) ^ r / (1 - (2 : ℝ) ^ (-(r - (N : ℝ) / p)))) *
            G * d ^ (r - (N : ℝ) / p) := fun c hc_sub ↦ by
      let q : ℝ := (2 : ℝ) ^ (-(r - (N : ℝ) / p))
      have hq0 : 0 ≤ q := Real.rpow_nonneg zero_le_two _
      have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
      refine le_of_tendsto (((locBallAvg_tendsto_self hgc c hd).sub tendsto_const_nhds).abs)
        (Eventually.of_forall fun n ↦ ?_)
      let a : ℕ → ℝ := fun k ↦ locBallAvg g c (((2 : ℝ) ^ k)⁻¹ * d)
      change |a n - locBallAvg g c d| ≤ _
      rw [show locBallAvg g c d = a 0 by simp [a], (Finset.sum_range_sub a n).symm]
      calc |∑ k ∈ Finset.range n, (a (k + 1) - a k)|
          ≤ ∑ k ∈ Finset.range n, |a (k + 1) - a k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (2 * N) / V₁ ^ 2) ^ (1 / p) * (2 : ℝ) ^ r *
              G * d ^ (r - (N : ℝ) / p) * q ^ k :=
            Finset.sum_le_sum fun k _ ↦ by
              have hle_d : ((2 : ℝ) ^ k)⁻¹ * d ≤ d := by
                have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
                exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h2k) hd.le).trans_eq
                  (one_mul d)
              have hstep := hdyad c (((2 : ℝ) ^ k)⁻¹ * d) (by positivity)
                ((ball_subset_ball hle_d).trans hc_sub)
              rw [abs_sub_comm] at hstep
              have hrnext : ((2 : ℝ) ^ (k + 1))⁻¹ * d = (((2 : ℝ) ^ k)⁻¹ * d) / 2 := by
                rw [pow_succ, mul_inv]; ring
              change |a (k + 1) - a k| ≤ _; simp only [a, hrnext]
              refine hstep.trans_eq ?_
              rw [Real.mul_rpow (by positivity) hd.le, Real.inv_rpow (by positivity),
                ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
                ← Real.rpow_neg zero_le_two]
              have hqk : (2 : ℝ) ^ (-((k : ℝ) * (r - (N : ℝ) / p))) = q ^ k := by
                simp only [q]
                rw [← Real.rpow_natCast ((2 : ℝ) ^ _) k, ← Real.rpow_mul zero_le_two]
                congr 1; ring
              rw [hqk]; ring
        _ = ((2 : ℝ) ^ (2 * N) / V₁ ^ 2) ^ (1 / p) * (2 : ℝ) ^ r * G *
              d ^ (r - (N : ℝ) / p) * ∑ k ∈ Finset.range n, q ^ k := (Finset.mul_sum ..).symm
        _ ≤ ((2 : ℝ) ^ (2 * N) / V₁ ^ 2) ^ (1 / p) * (2 : ℝ) ^ r * G *
              d ^ (r - (N : ℝ) / p) * (1 - q)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
            exact (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq0 n))
              (sub_pos.mpr hq1).le).trans_eq (one_div _)
        _ = _ := by rw [div_eq_mul_inv]; ring
    have hBx : ball x d ⊆ ball z ρ := fun w hw ↦ by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      calc ‖w - z‖ = ‖(w - x) + (x - z)‖ := by abel_nf
        _ ≤ ‖w - x‖ + ‖x - z‖ := norm_add_le _ _
        _ < ρ := by linarith
    have hBz : ball z d ⊆ ball z ρ := ball_subset_ball (by linarith)
    have hmid : |locBallAvg g x d - locBallAvg g z d| ≤
        ((3 : ℝ) ^ N / V₁ ^ 2) ^ (1 / p) * (3 : ℝ) ^ r * G * d ^ (r - (N : ℝ) / p) := by
      refine (locBallAvg_diff_le hr0 hr1 hp hgc hgg hd hd
        (mul_pos (by norm_num : (0 : ℝ) < 3) hd) hBx hBz
        (z₁ := x) (z₂ := z) fun a ha b hb ↦ by
          rw [mem_ball, dist_eq_norm] at ha hb
          calc ‖a - b‖ = ‖(a - x) + (x - z) - (b - z)‖ := by abel_nf
            _ ≤ ‖(a - x) + (x - z)‖ + ‖b - z‖ := norm_sub_le _ _
            _ ≤ ‖a - x‖ + ‖x - z‖ + ‖b - z‖ := add_le_add_left (norm_add_le _ _) _
            _ ≤ 3 * d := by rw [← hd_def]; linarith).trans_eq ?_
      rw [volume_real_ball_rn' x hd, volume_real_ball_rn' z hd]
      have hvol : d ^ N * V₁ * (d ^ N * V₁) = d ^ (2 * N) * V₁ ^ 2 := by rw [pow_mul]; ring
      have h1 : (V₁ ^ 2) ^ (-(1 / p)) * (3 : ℝ) ^ (((N : ℝ) + r * p) / p) =
          ((3 : ℝ) ^ N / V₁ ^ 2) ^ (1 / p) * (3 : ℝ) ^ r := by
        rw [show (3 : ℝ) ^ (((N : ℝ) + r * p) / p) = ((3 : ℝ) ^ N) ^ (1 / p) * (3 : ℝ) ^ r by
          rw [add_div, mul_div_cancel_right₀ _ hp0.ne', Real.rpow_add (by norm_num),
            ← Real.rpow_natCast (3 : ℝ) N, ← Real.rpow_mul (by norm_num), mul_one_div],
          ← mul_assoc, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity), inv_mul_eq_div]
      rw [hvol, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hd.le]
      linear_combination G * d ^ (r - (N : ℝ) / p) * h1 +
        (V₁ ^ 2) ^ (-(1 / p)) * (3 : ℝ) ^ (((N : ℝ) + r * p) / p) * G * hrad_pow hd
    calc |g x - g z|
        = |(g x - locBallAvg g x d) + (locBallAvg g x d - locBallAvg g z d) -
            (g z - locBallAvg g z d)| := by ring_nf
      _ ≤ |g x - locBallAvg g x d| + |locBallAvg g x d - locBallAvg g z d| +
            |g z - locBallAvg g z d| := (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ morreyConst N r p * G * d ^ (r - (N : ℝ) / p) := by
          rw [morreyConst_def]; linarith [htele x hBx, htele z hBz, hmid]

/-! ### Section 4: Strong Minimum Principle for Weak Supersolutions -/

/-- Strong minimum principle for nonnegative weak supersolutions of $(-\Delta_p)^r w \ge 0$
on a bounded connected open domain $\Omega \subset \mathbb{R}^N$ when $p > N/r$: if $w \ge 0$
in $W_0^{r,p}(\Omega)$ is strictly positive at some point of $\Omega$, then $w > 0$ everywhere
in $\Omega$. -/
theorem strong_min_principle_weak_supersol [NeZero N] (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩconn : IsPreconnected Ω)
    {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp : (N : ℝ) / r < p)
    {w : Rn N → ℝ} (hw : MemW0sp Ω r p w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hpos : ∃ x₀ ∈ Ω, 0 < w x₀)
    (hsuper : ∀ ψ, MemW0sp Ω r p ψ → (∀ x, 0 ≤ ψ x) → 0 ≤ fracPLapPairing r p w ψ) :
    ∀ x ∈ Ω, 0 < w x := by
  have hp1 : 1 < p := by
    have h1 : 1 ≤ (N : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne N))
    exact ((one_lt_div hr0).mpr (hr1.trans_le h1)).trans hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hα : 0 < r - (N : ℝ) / p := by
    rw [sub_pos, div_lt_iff₀ hp0]; exact ((div_lt_iff₀ hr0).mp hp).trans_eq (mul_comm _ _)
  have hwc : Continuous w := ((memC0_iff Ω w).mp ((memW0sp_iff Ω r p w).mp hw).1).1
  let S : Set (Rn N) := {x ∈ Ω | 0 < w x}
  let Z : Set (Rn N) := {x ∈ Ω | w x = 0}
  have hS_open : IsOpen S := hΩo.inter (isOpen_lt continuous_const hwc)
  have hZ_open : IsOpen Z := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzΩ, hwz⟩
    obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.isOpen_iff.mp hΩo z hzΩ
    set ρ : ℝ := ρ₀ / 2
    have hρ : 0 < ρ := half_pos hρ₀
    have hball2 : ball z (2 * ρ) ⊆ Ω := by
      simpa [ρ, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hball₀
    obtain ⟨K, hK0, hK⟩ := log_caccioppoli_ball hΩb hr0 hr1 hp1 hρ hball2 hw hw_nonneg hsuper
    refine ⟨ρ / 2, half_pos hρ, fun x hx ↦ ?_⟩
    refine ⟨hball2 (ball_subset_ball (by linarith) hx), ?_⟩
    by_contra hwx_ne
    have hwx_pos : 0 < w x := lt_of_le_of_ne (hw_nonneg x) (Ne.symm hwx_ne)
    set M : ℝ := morreyConst N r p * K * (ρ / 2) ^ (r - (N : ℝ) / p)
    have hM_bound : ∀ δ : ℝ, 0 < δ → Real.log (w x + δ) - Real.log δ ≤ M := fun δ hδ ↦ by
      have hlogc : Continuous (fun y ↦ Real.log (w y + δ)) :=
        (hwc.add continuous_const).log fun y ↦ (by linarith [hw_nonneg y] : w y + δ ≠ 0)
      have hle_K := hK δ hδ
      have hne_top : MeasureTheory.gagliardoSeminorm N r p (ball z ρ) volume
          (fun y ↦ Real.log (w y + δ)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_K
      have hmor := local_morrey_ball hr0 hr1 hp hρ hlogc hne_top hx
      rw [hwz, zero_add] at hmor
      have hG_le : (MeasureTheory.gagliardoSeminorm N r p (ball z ρ) volume
          (fun y ↦ Real.log (w y + δ))).toReal ≤ K := by
        simpa [ENNReal.toReal_ofReal hK0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_K
      have hx_le : ‖x - z‖ ≤ ρ / 2 := by simpa [mem_ball, dist_eq_norm] using (mem_ball.mp hx).le
      have hV : 0 < volume.real (ball (0 : Rn N) 1) := volume_real_ball_one_pos'
      have h1 : 0 < 1 - (2 : ℝ) ^ (-(r - (N : ℝ) / p)) :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα))
      have hMC : 0 ≤ morreyConst N r p := by rw [morreyConst_def]; positivity
      calc Real.log (w x + δ) - Real.log δ
          ≤ |Real.log (w x + δ) - Real.log δ| := le_abs_self _
        _ ≤ morreyConst N r p *
              (MeasureTheory.gagliardoSeminorm N r p (ball z ρ) volume
                (fun y ↦ Real.log (w y + δ))).toReal *
              ‖x - z‖ ^ (r - (N : ℝ) / p) := hmor
        _ ≤ morreyConst N r p * K * (ρ / 2) ^ (r - (N : ℝ) / p) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hG_le hMC)
              (Real.rpow_le_rpow (norm_nonneg _) hx_le hα.le)
              (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hMC hK0)
    set δ : ℝ := w x / (2 * Real.exp M)
    have hδ : 0 < δ := by positivity
    have hlog_le : Real.log (w x + δ) ≤ Real.log (δ * Real.exp M) := by
      rw [Real.log_mul hδ.ne' (Real.exp_pos M).ne', Real.log_exp]; linarith [hM_bound δ hδ]
    have hle_val : w x + δ ≤ δ * Real.exp M :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
    have hcancel : δ * Real.exp M = w x / 2 := by
      dsimp [δ]; field_simp [(Real.exp_pos M).ne']
    linarith
  obtain ⟨x₀, hx₀Ω, hx₀_pos⟩ := hpos
  have hsub : Ω ⊆ S ∪ Z := fun x hx ↦ by
    rcases eq_or_lt_of_le (hw_nonneg x) with h0 | hgt
    · exact Or.inr ⟨hx, h0.symm⟩
    · exact Or.inl ⟨hx, hgt⟩
  have hdisj : Disjoint S Z := Set.disjoint_left.mpr fun _ ⟨_, hgt⟩ ⟨_, h0⟩ ↦ hgt.ne' h0
  have hΩS : Ω ⊆ S := hΩconn.subset_left_of_subset_union hS_open hZ_open hdisj hsub
    ⟨x₀, hx₀Ω, hx₀Ω, hx₀_pos⟩
  exact fun x hx ↦ (hΩS hx).2

end

end Papers.arxiv_2304_00315
