module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. M. Schütz, "Mesoscale mode coupling
   theory for the weakly asymmetric simple exclusion process", arXiv:2306.14825 (v1),
   https://arxiv.org/abs/2306.14825v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14825.MesoscaleLimits
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Proposition 2 Memory Limits

This module formalizes Proposition 2 of Section 4.2 in Schütz (`arXiv:2306.14825v1`):

- Exact fixed-$\varepsilon$ double change-of-variables identity `rpow_mul_mTildeEps_eq` relating
  $\varepsilon^{\mathring{\theta} - \chi + \mathring{\varphi}} \tilde{m}_\varepsilon(x, y)$ to the
  rescaled integral over $\tau \in (0, \infty)$ and $q \in [-\varepsilon^{\mathring{\varphi} - 1}
  B(x, y), \varepsilon^{\mathring{\varphi} - 1} B(x, y)]$.
- Repaired 9-branch Proposition 2 (`prop_2_repaired` and its $\varepsilon$-independent
  specialization `prop_2_repaired_const`) proving $\varepsilon^{\mathring{\theta} - \chi +
  \mathring{\varphi}} \tilde{m}_\varepsilon(x, y) \to \tilde{m}^\diamond(x, y)$ as
  $\varepsilon \to 0^+$.

## Main declarations

- `Papers.arxiv_2306_14825.rpow_mul_mTildeEps_eq`
- `Papers.arxiv_2306_14825.prop_2_repaired`,
  `Papers.arxiv_2306_14825.prop_2_repaired_const`

## Source correspondence

Corresponds to `PSPDEX_Schuetz_arxiv.tex` (`arXiv:2306.14825v1`):
- `\label{Prop:2}`, `\label{tmpmeps2}`:
  `rpow_mul_mTildeEps_eq`, `prop_2_repaired`, `prop_2_repaired_const`

## Formalization Notes

- In `\label{Prop:2}`, for $\chi < \mathring{\chi}$, the literal printed
  9-branch formula (`mTildeDiamondPrinted`) selects the surviving variable by comparing $\chi_1$ vs
  $\chi_2$ instead of comparing the scaled exponents $(\chi_1 - \chi)/z_1$ vs $(\chi_2 - \chi)/z_2$
  appearing in $\varepsilon^{(\chi_i - \chi)/z_i - \mathring{\varphi}}$ when $z_1 \neq z_2$.
  `prop_2_repaired` proves the corrected 9-branch convergence statement (`not_prop_2_printed` in
  `Papers.arxiv_2306_14825.GaussianWitness` gives a concrete Gaussian counterexample).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_14825

open MeasureTheory Real Filter
open scoped Topology

/-! ### Exact substitution identity and envelope bounds -/

section PropositionTwoHelpers

/-- Exact double change-of-variables identity (proof of `\label{Prop:2}` / `\label{tmpmeps2}`):
substituting $\tau \mapsto \varepsilon^{\chi - \mathring{\theta}} \tau$ and
$q \mapsto \varepsilon^{-\mathring{\varphi}} q$ in $\tilde{m}_\varepsilon(x, y)$. -/
theorem rpow_mul_mTildeEps_eq {ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ x y : ℝ} {sε : ℝ → ℝ → ℝ → ℝ}
    (hε : 0 < ε) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ε ^ (thetaRing χ χ₁ χ₂ - χ + phiRing χ χ₁ χ₂ z₁ z₂) *
        mTildeEps ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ sε x y =
      (1 / (2 * Real.pi)) *
        ∫ τ in Set.Ioi (0 : ℝ),
          Real.exp (-(ε ^ (χ - thetaRing χ χ₁ χ₂) * τ)) *
            ∫ q in (-(ε ^ (phiRing χ χ₁ χ₂ z₁ z₂ - 1) * memBoundB z₁ z₂ l₁ l₂ x y))..
                (ε ^ (phiRing χ χ₁ χ₂ z₁ z₂ - 1) * memBoundB z₁ z₂ l₁ l₂ x y),
              sε ε (q * ε ^ ((χ₁ - thetaRing χ χ₁ χ₂) / z₁ - phiRing χ χ₁ χ₂ z₁ z₂) *
                    (x * τ) ^ (1 / z₁))
                   (q * ε ^ ((χ₂ - thetaRing χ χ₁ χ₂) / z₂ - phiRing χ χ₁ χ₂ z₁ z₂) *
                    (y * τ) ^ (1 / z₂)) *
              sε ε ((ε ^ ((χ₁ - thetaRing χ χ₁ χ₂) / z₁) -
                      q * ε ^ ((χ₁ - thetaRing χ χ₁ χ₂) / z₁ - phiRing χ χ₁ χ₂ z₁ z₂)) *
                    (x * τ) ^ (1 / z₁))
                   ((ε ^ ((χ₂ - thetaRing χ χ₁ χ₂) / z₂) -
                      q * ε ^ ((χ₂ - thetaRing χ χ₁ χ₂) / z₂ - phiRing χ χ₁ χ₂ z₁ z₂)) *
                    (y * τ) ^ (1 / z₂)) := by
  let θ := thetaRing χ χ₁ χ₂
  let φ := phiRing χ χ₁ χ₂ z₁ z₂
  let B := memBoundB z₁ z₂ l₁ l₂ x y
  let a := χ - θ
  have ha_pos : 0 < ε ^ a := Real.rpow_pos_of_pos hε a
  have hb_pos : 0 < ε ^ (-φ) := Real.rpow_pos_of_pos hε (-φ)
  have hpow_split :
      ε ^ (θ - χ + φ) = (ε ^ a)⁻¹ * ε ^ φ := by
    rw [← Real.rpow_neg (le_of_lt hε), ← Real.rpow_add hε]
    congr 1
    dsimp [a]
    ring
  have hq_sub : ∀ (τ : ℝ),
      ε ^ φ *
        ∫ q' in (-(ε⁻¹ * B))..(ε⁻¹ * B),
          sε ε (q' * (ε ^ (χ₁ - χ) * x * (ε ^ a * τ)) ^ (1 / z₁))
               (q' * (ε ^ (χ₂ - χ) * y * (ε ^ a * τ)) ^ (1 / z₂)) *
          sε ε ((1 - q') * (ε ^ (χ₁ - χ) * x * (ε ^ a * τ)) ^ (1 / z₁))
               ((1 - q') * (ε ^ (χ₂ - χ) * y * (ε ^ a * τ)) ^ (1 / z₂)) =
      ∫ q in (-(ε ^ (φ - 1) * B))..(ε ^ (φ - 1) * B),
        sε ε ((ε ^ (-φ) * q) * (ε ^ (χ₁ - χ) * x * (ε ^ a * τ)) ^ (1 / z₁))
             ((ε ^ (-φ) * q) * (ε ^ (χ₂ - χ) * y * (ε ^ a * τ)) ^ (1 / z₂)) *
        sε ε ((1 - ε ^ (-φ) * q) * (ε ^ (χ₁ - χ) * x * (ε ^ a * τ)) ^ (1 / z₁))
             ((1 - ε ^ (-φ) * q) * (ε ^ (χ₂ - χ) * y * (ε ^ a * τ)) ^ (1 / z₂)) := by
    intro τ
    have hsm := intervalIntegral.smul_integral_comp_mul_left
      (fun q' : ℝ ↦
        sε ε (q' * (ε ^ (χ₁ - χ) * x * (ε ^ a * τ)) ^ (1 / z₁))
             (q' * (ε ^ (χ₂ - χ) * y * (ε ^ a * τ)) ^ (1 / z₂)) *
        sε ε ((1 - q') * (ε ^ (χ₁ - χ) * x * (ε ^ a * τ)) ^ (1 / z₁))
             ((1 - q') * (ε ^ (χ₂ - χ) * y * (ε ^ a * τ)) ^ (1 / z₂)))
      (ε ^ (-φ)) (a := -(ε ^ (φ - 1) * B)) (b := ε ^ (φ - 1) * B)
    rw [smul_eq_mul] at hsm
    have hlo : ε ^ (-φ) * -(ε ^ (φ - 1) * B) = -(ε⁻¹ * B) := by
      have hεm : ε ^ (-φ) * ε ^ (φ - 1) = ε⁻¹ := by
        rw [← Real.rpow_add hε, show -φ + (φ - 1) = (-1 : ℝ) by ring, Real.rpow_neg_one]
      calc ε ^ (-φ) * -(ε ^ (φ - 1) * B) = -((ε ^ (-φ) * ε ^ (φ - 1)) * B) := by ring
        _ = -(ε⁻¹ * B) := by rw [hεm]
    have hhi : ε ^ (-φ) * (ε ^ (φ - 1) * B) = ε⁻¹ * B := by
      have hεm : ε ^ (-φ) * ε ^ (φ - 1) = ε⁻¹ := by
        rw [← Real.rpow_add hε, show -φ + (φ - 1) = (-1 : ℝ) by ring, Real.rpow_neg_one]
      calc ε ^ (-φ) * (ε ^ (φ - 1) * B) = (ε ^ (-φ) * ε ^ (φ - 1)) * B := by ring
        _ = ε⁻¹ * B := by rw [hεm]
    rw [hlo, hhi] at hsm
    have hεphi : ε ^ φ * (ε ^ (-φ) *
        ∫ q in (-(ε ^ (φ - 1) * B))..(ε ^ (φ - 1) * B),
          sε ε ((ε ^ (-φ) * q) * (ε ^ (χ₁ - χ) * x * (ε ^ a * τ)) ^ (1 / z₁))
               ((ε ^ (-φ) * q) * (ε ^ (χ₂ - χ) * y * (ε ^ a * τ)) ^ (1 / z₂)) *
          sε ε ((1 - ε ^ (-φ) * q) * (ε ^ (χ₁ - χ) * x * (ε ^ a * τ)) ^ (1 / z₁))
               ((1 - ε ^ (-φ) * q) * (ε ^ (χ₂ - χ) * y * (ε ^ a * τ)) ^ (1 / z₂))) =
        ∫ q in (-(ε ^ (φ - 1) * B))..(ε ^ (φ - 1) * B),
          sε ε ((ε ^ (-φ) * q) * (ε ^ (χ₁ - χ) * x * (ε ^ a * τ)) ^ (1 / z₁))
               ((ε ^ (-φ) * q) * (ε ^ (χ₂ - χ) * y * (ε ^ a * τ)) ^ (1 / z₂)) *
          sε ε ((1 - ε ^ (-φ) * q) * (ε ^ (χ₁ - χ) * x * (ε ^ a * τ)) ^ (1 / z₁))
               ((1 - ε ^ (-φ) * q) * (ε ^ (χ₂ - χ) * y * (ε ^ a * τ)) ^ (1 / z₂)) := by
      have hcancel : ε ^ φ * ε ^ (-φ) = 1 := by
        rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
      rw [← mul_assoc, hcancel, one_mul]
    rw [hsm] at hεphi
    exact hεphi
  have harg_eq : ∀ {χi zi u q : ℝ}, 0 ≤ u →
      (ε ^ (-φ) * q) * (ε ^ (χi - χ) * u * ε ^ a) ^ (1 / zi) =
        q * ε ^ ((χi - θ) / zi - φ) * u ^ (1 / zi) := by
    intro χi zi u q hu
    have hε_add : ε ^ (χi - χ) * ε ^ a = ε ^ (χi - θ) := by
      rw [← Real.rpow_add hε]
      congr 1
      dsimp [a]
      ring
    have hε_re : ε ^ (χi - χ) * u * ε ^ a = ε ^ (χi - θ) * u := by
      rw [mul_right_comm, hε_add]
    rw [hε_re, Real.mul_rpow (Real.rpow_pos_of_pos hε _).le hu, ← Real.rpow_mul hε.le,
      mul_one_div]
    have hε_sub : ε ^ (-φ) * ε ^ ((χi - θ) / zi) = ε ^ ((χi - θ) / zi - φ) := by
      rw [← Real.rpow_add hε, add_comm, ← sub_eq_add_neg]
    calc (ε ^ (-φ) * q) * (ε ^ ((χi - θ) / zi) * u ^ (1 / zi))
        = q * (ε ^ (-φ) * ε ^ ((χi - θ) / zi)) * u ^ (1 / zi) := by ring
      _ = q * ε ^ ((χi - θ) / zi - φ) * u ^ (1 / zi) := by rw [hε_sub]
  have harg_eq2 : ∀ {χi zi u q : ℝ}, 0 ≤ u →
      (1 - ε ^ (-φ) * q) * (ε ^ (χi - χ) * u * ε ^ a) ^ (1 / zi) =
        (ε ^ ((χi - θ) / zi) - q * ε ^ ((χi - θ) / zi - φ)) * u ^ (1 / zi) := by
    intro χi zi u q hu
    have hε_add : ε ^ (χi - χ) * ε ^ a = ε ^ (χi - θ) := by
      rw [← Real.rpow_add hε]
      congr 1
      dsimp [a]
      ring
    have hε_re : ε ^ (χi - χ) * u * ε ^ a = ε ^ (χi - θ) * u := by
      rw [mul_right_comm, hε_add]
    rw [hε_re, Real.mul_rpow (Real.rpow_pos_of_pos hε _).le hu, ← Real.rpow_mul hε.le,
      mul_one_div]
    have hε_sub : ε ^ (-φ) * ε ^ ((χi - θ) / zi) = ε ^ ((χi - θ) / zi - φ) := by
      rw [← Real.rpow_add hε, add_comm, ← sub_eq_add_neg]
    calc (1 - ε ^ (-φ) * q) * (ε ^ ((χi - θ) / zi) * u ^ (1 / zi))
        = (ε ^ ((χi - θ) / zi) - q * (ε ^ (-φ) * ε ^ ((χi - θ) / zi))) * u ^ (1 / zi) := by ring
      _ = (ε ^ ((χi - θ) / zi) - q * ε ^ ((χi - θ) / zi - φ)) * u ^ (1 / zi) := by rw [hε_sub]
  have htau_sub := MeasureTheory.integral_comp_mul_left_Ioi (a := (0 : ℝ)) (b := ε ^ a)
    (fun t ↦ Real.exp (-t) * (1 / (2 * Real.pi)) *
      ∫ q' in (-(ε⁻¹ * B))..(ε⁻¹ * B),
        sε ε (q' * (ε ^ (χ₁ - χ) * x * t) ^ (1 / z₁))
             (q' * (ε ^ (χ₂ - χ) * y * t) ^ (1 / z₂)) *
        sε ε ((1 - q') * (ε ^ (χ₁ - χ) * x * t) ^ (1 / z₁))
             ((1 - q') * (ε ^ (χ₂ - χ) * y * t) ^ (1 / z₂))) ha_pos
  simp only [mul_zero, smul_eq_mul] at htau_sub
  rw [mTildeEps_def, hpow_split]
  change (ε ^ a)⁻¹ * ε ^ φ * ∫ τ in Set.Ioi (0 : ℝ),
      Real.exp (-τ) * (1 / (2 * Real.pi)) *
        ∫ q' in (-(ε⁻¹ * B))..(ε⁻¹ * B),
          sε ε (q' * (ε ^ (χ₁ - χ) * x * τ) ^ (1 / z₁))
               (q' * (ε ^ (χ₂ - χ) * y * τ) ^ (1 / z₂)) *
          sε ε ((1 - q') * (ε ^ (χ₁ - χ) * x * τ) ^ (1 / z₁))
               ((1 - q') * (ε ^ (χ₂ - χ) * y * τ) ^ (1 / z₂)) = _
  rw [mul_assoc, mul_left_comm (ε ^ a)⁻¹ (ε ^ φ), ← htau_sub, ← MeasureTheory.integral_const_mul]
  have hpull_pi :
      (∫ τ in Set.Ioi (0 : ℝ),
        ε ^ φ * (Real.exp (-(ε ^ a * τ)) * (1 / (2 * Real.pi)) *
          ∫ q' in (-(ε⁻¹ * B))..(ε⁻¹ * B),
            sε ε (q' * (ε ^ (χ₁ - χ) * x * (ε ^ a * τ)) ^ (1 / z₁))
                 (q' * (ε ^ (χ₂ - χ) * y * (ε ^ a * τ)) ^ (1 / z₂)) *
            sε ε ((1 - q') * (ε ^ (χ₁ - χ) * x * (ε ^ a * τ)) ^ (1 / z₁))
                 ((1 - q') * (ε ^ (χ₂ - χ) * y * (ε ^ a * τ)) ^ (1 / z₂)))) =
      (1 / (2 * Real.pi)) *
        ∫ τ in Set.Ioi (0 : ℝ),
          Real.exp (-(ε ^ a * τ)) *
            (ε ^ φ * ∫ q' in (-(ε⁻¹ * B))..(ε⁻¹ * B),
              sε ε (q' * (ε ^ (χ₁ - χ) * x * (ε ^ a * τ)) ^ (1 / z₁))
                   (q' * (ε ^ (χ₂ - χ) * y * (ε ^ a * τ)) ^ (1 / z₂)) *
              sε ε ((1 - q') * (ε ^ (χ₁ - χ) * x * (ε ^ a * τ)) ^ (1 / z₁))
                   ((1 - q') * (ε ^ (χ₂ - χ) * y * (ε ^ a * τ)) ^ (1 / z₂))) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by ring
  rw [hpull_pi]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
  have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
  rw [hq_sub τ]
  congr 1
  refine intervalIntegral.integral_congr fun q _ ↦ ?_
  have hxτ : 0 ≤ x * τ := mul_nonneg hx hτpos.le
  have hyτ : 0 ≤ y * τ := mul_nonneg hy hτpos.le
  have h1a : (ε ^ (-φ) * q) * (ε ^ (χ₁ - χ) * x * (ε ^ a * τ)) ^ (1 / z₁) =
      q * ε ^ ((χ₁ - θ) / z₁ - φ) * (x * τ) ^ (1 / z₁) := by
    rw [show ε ^ (χ₁ - χ) * x * (ε ^ a * τ) = ε ^ (χ₁ - χ) * (x * τ) * ε ^ a by ring]
    exact harg_eq hxτ
  have h2a : (ε ^ (-φ) * q) * (ε ^ (χ₂ - χ) * y * (ε ^ a * τ)) ^ (1 / z₂) =
      q * ε ^ ((χ₂ - θ) / z₂ - φ) * (y * τ) ^ (1 / z₂) := by
    rw [show ε ^ (χ₂ - χ) * y * (ε ^ a * τ) = ε ^ (χ₂ - χ) * (y * τ) * ε ^ a by ring]
    exact harg_eq hyτ
  have h1b : (1 - ε ^ (-φ) * q) * (ε ^ (χ₁ - χ) * x * (ε ^ a * τ)) ^ (1 / z₁) =
      (ε ^ ((χ₁ - θ) / z₁) - q * ε ^ ((χ₁ - θ) / z₁ - φ)) * (x * τ) ^ (1 / z₁) := by
    rw [show ε ^ (χ₁ - χ) * x * (ε ^ a * τ) = ε ^ (χ₁ - χ) * (x * τ) * ε ^ a by ring]
    exact harg_eq2 hxτ
  have h2b : (1 - ε ^ (-φ) * q) * (ε ^ (χ₂ - χ) * y * (ε ^ a * τ)) ^ (1 / z₂) =
      (ε ^ ((χ₂ - θ) / z₂) - q * ε ^ ((χ₂ - θ) / z₂ - φ)) * (y * τ) ^ (1 / z₂) := by
    rw [show ε ^ (χ₂ - χ) * y * (ε ^ a * τ) = ε ^ (χ₂ - χ) * (y * τ) * ε ^ a by ring]
    exact harg_eq2 hyτ
  rw [h1a, h2a, h1b, h2b]

private lemma integrable_comp_abs_mul {b : ℝ → ℝ} (hb : IntegrableOn b (Set.Ioi 0))
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun q : ℝ ↦ b (|q| * r)) := by
  have h_Ioi : IntegrableOn (fun q : ℝ ↦ b (|q| * r)) (Set.Ioi 0) := by
    have hcomp := (integrableOn_Ioi_comp_mul_right_iff b 0 hr).mpr (by simpa using hb)
    refine hcomp.congr_fun (fun q hq ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos (Set.mem_Ioi.mp hq)]
  have h_Iic : IntegrableOn (fun q : ℝ ↦ b (|q| * r)) (Set.Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, Set.neg_preimage, Set.neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h_Ioi
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h_Iic.union h_Ioi

private lemma integral_comp_abs_mul (b : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ q : ℝ, b (|q| * r)) = (2 / r) * ∫ w in Set.Ioi (0 : ℝ), b w := by
  have h1 : (∫ q : ℝ, b (|q| * r)) = 2 * ∫ q in Set.Ioi (0 : ℝ), b (q * r) :=
    _root_.integral_comp_abs (f := fun x ↦ b (x * r))
  have h2 := MeasureTheory.integral_comp_mul_right_Ioi b (0 : ℝ) hr
  simp only [zero_mul, smul_eq_mul] at h2
  rw [h1, h2]
  ring

private lemma integrable_comp_abs_one_sub_mul {b : ℝ → ℝ} (hb : IntegrableOn b (Set.Ioi 0))
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun q : ℝ ↦ b (|1 - q| * r)) := by
  have hi := integrable_comp_abs_mul hb hr
  have hsub := hi.comp_sub_left 1
  refine hsub.congr (Eventually.of_forall fun q ↦ ?_)
  simp

private lemma integral_comp_abs_one_sub_mul (b : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ q : ℝ, b (|1 - q| * r)) = (2 / r) * ∫ w in Set.Ioi (0 : ℝ), b w := by
  have hsub : (∫ q : ℝ, b (|1 - q| * r)) = ∫ q : ℝ, b (|q| * r) := by
    simpa [Function.comp_def] using integral_sub_left_eq_self (fun x ↦ b (|x| * r)) volume 1
  rw [hsub, integral_comp_abs_mul b hr]

private lemma antitone_abs_mul_le {b : ℝ → ℝ} {r : ℝ}
    (hb_nn : ∀ u ≥ 0, 0 ≤ b u) (hb_anti : AntitoneOn b (Set.Ici 0)) (hr : 0 < r) (q : ℝ) :
    b (|q| * r) * b (|1 - q| * r) ≤ b (r / 2) * (b (|q| * r) + b (|1 - q| * r)) := by
  have hr2 : 0 ≤ r / 2 := div_nonneg hr.le two_pos.le
  have hq_nn : 0 ≤ |q| * r := mul_nonneg (abs_nonneg q) hr.le
  have h1q_nn : 0 ≤ |1 - q| * r := mul_nonneg (abs_nonneg (1 - q)) hr.le
  have hsum : (1 : ℝ) ≤ |q| + |1 - q| := by
    calc (1 : ℝ) = |q + (1 - q)| := by norm_num
      _ ≤ |q| + |1 - q| := abs_add_le q (1 - q)
  rcases le_or_gt (1 / 2 : ℝ) |q| with hq_ge | hq_lt
  · have hle : r / 2 ≤ |q| * r := by nlinarith
    have hb_le : b (|q| * r) ≤ b (r / 2) := hb_anti hr2 hq_nn hle
    calc b (|q| * r) * b (|1 - q| * r)
        ≤ b (r / 2) * b (|1 - q| * r) :=
          mul_le_mul_of_nonneg_right hb_le (hb_nn _ h1q_nn)
      _ ≤ b (r / 2) * (b (|q| * r) + b (|1 - q| * r)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hb_nn _ hq_nn)) (hb_nn _ hr2)
  · have h1q_ge : (1 / 2 : ℝ) ≤ |1 - q| := by linarith
    have hle : r / 2 ≤ |1 - q| * r := by nlinarith
    have hb_le : b (|1 - q| * r) ≤ b (r / 2) := hb_anti hr2 h1q_nn hle
    calc b (|q| * r) * b (|1 - q| * r)
        ≤ b (|q| * r) * b (r / 2) :=
          mul_le_mul_of_nonneg_left hb_le (hb_nn _ hq_nn)
      _ = b (r / 2) * b (|q| * r) := mul_comm _ _
      _ ≤ b (r / 2) * (b (|q| * r) + b (|1 - q| * r)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hb_nn _ h1q_nn)) (hb_nn _ hr2)

private lemma tendsto_rpow_nhdsGT_zero_atTop {c : ℝ} (hc : c < 0) :
    Tendsto (fun ε : ℝ ↦ ε ^ c) (𝓝[>] (0 : ℝ)) atTop :=
  tendsto_rpow_neg_nhdsGT_zero hc

private lemma tendsto_rpow_pos_at_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ε ^ c) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).rpow_const_nhds_zero hc

private lemma integrableOn_exp_neg_mul_rpow_div {x z : ℝ} (hx : 0 < x) (hz : 1 < z) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) / (x * τ) ^ (1 / z)) (Set.Ioi 0) := by
  have hs : -1 < -(1 / z) := by
    rw [neg_lt_neg_iff, div_lt_one (zero_lt_one.trans hz)]
    exact hz
  have hint := integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos one_pos
  have hint_c : IntegrableOn (fun τ : ℝ ↦ x ^ (-(1 / z)) * (τ ^ (-(1 / z)) *
      Real.exp (-1 * τ ^ (1 : ℝ)))) (Set.Ioi 0) := hint.const_mul (x ^ (-(1 / z)))
  refine IntegrableOn.congr_fun hint_c (fun τ hτ ↦ ?_) measurableSet_Ioi
  have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
  rw [Real.rpow_one, neg_one_mul, ← mul_assoc, ← Real.mul_rpow hx.le hτpos.le,
    Real.rpow_neg (mul_nonneg hx.le hτpos.le)]
  ring

end PropositionTwoHelpers

/-! ### Proposition 2 (repaired 9-branch convergence) -/

section PropositionTwo

/-- **Proposition 2 (repaired)** (`\label{Prop:2}` / `\label{mbull}`): mesoscale limit of the
rescaled memory integral $\lim_{\varepsilon \to 0^+} \varepsilon^{\mathring{\theta} - \chi +
\mathring{\varphi}} \tilde{m}_\varepsilon(x, y) = \tilde{m}^\diamond(x, y)$, using the corrected
subcritical exponent comparison $(\chi_1 - \chi)/z_1$ vs $(\chi_2 - \chi)/z_2$. -/
theorem prop_2_repaired {χ χ₁ χ₂ z₁ z₂ l₁ l₂ x y : ℝ} {s : ℝ → ℝ → ℝ} {sε : ℝ → ℝ → ℝ → ℝ}
    {b₁ b₂ : ℝ → ℝ} {M : ℝ}
    (hz₁ : 1 < z₁) (hz₂ : 1 < z₂) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hx : 0 < x) (hy : 0 < y)
    (hphi : min ((χ₁ - χ) / z₁) ((χ₂ - χ) / z₂) < 1)
    (hsε_cont : ∀ ε > 0, Continuous (Function.uncurry (sε ε)))
    (hs_lim : ∀ u v, Tendsto (fun p : ℝ × ℝ × ℝ ↦ sε p.1 p.2.1 p.2.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (u, v)) (𝓝 (s u v)))
    (hM : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ M)
    (hb₁_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ b₁ |u|)
    (hb₂_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ b₂ |v|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0))
    (hb₂_int : IntegrableOn b₂ (Set.Ioi 0))
    (hb₁_anti : chiRing χ₁ χ₂ < χ → χ₁ ≤ χ₂ → AntitoneOn b₁ (Set.Ici 0))
    (hb₂_anti : chiRing χ₁ χ₂ < χ → χ₂ ≤ χ₁ → AntitoneOn b₂ (Set.Ici 0))
    (hb₁_tau_int : chiRing χ₁ χ₂ < χ → χ₁ ≤ χ₂ →
      IntegrableOn (fun τ ↦ b₁ ((x * τ) ^ (1 / z₁) / 2) / (x * τ) ^ (1 / z₁)) (Set.Ioi 0))
    (hb₂_tau_int : chiRing χ₁ χ₂ < χ → χ₂ ≤ χ₁ →
      IntegrableOn (fun τ ↦ b₂ ((y * τ) ^ (1 / z₂) / 2) / (y * τ) ^ (1 / z₂)) (Set.Ioi 0)) :
    Tendsto
      (fun ε ↦ ε ^ (thetaRing χ χ₁ χ₂ - χ + phiRing χ χ₁ χ₂ z₁ z₂) *
        mTildeEps ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ sε x y)
      (𝓝[>] (0 : ℝ)) (𝓝 (mTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y)) := by
  let θ := thetaRing χ χ₁ χ₂
  let φ := phiRing χ χ₁ χ₂ z₁ z₂
  let B := memBoundB z₁ z₂ l₁ l₂ x y
  have hz₁_pos : 0 < z₁ := zero_lt_one.trans hz₁
  have hz₂_pos : 0 < z₂ := zero_lt_one.trans hz₂
  have hB_pos : 0 < B := memBoundB_pos hl₁ hl₂ hx hy
  have hθ_ring : θ = min χ (chiRing χ₁ χ₂) := by
    dsimp [θ]
    rw [thetaRing_def, chiRing_def]
  have hφ_def : φ = min ((χ₁ - θ) / z₁) ((χ₂ - θ) / z₂) := by
    dsimp [φ, θ]
    rw [phiRing_def]
  have hM_nn : 0 ≤ M := by
    obtain ⟨ε₀, hM₀⟩ := hM.exists
    exact le_trans (abs_nonneg _) (hM₀ 0 0)
  have hb₁_nn : ∀ r ≥ 0, 0 ≤ b₁ r := fun r hr ↦ by
    obtain ⟨ε₀, hb₀⟩ := hb₁_bound.exists
    have h := le_trans (abs_nonneg (sε ε₀ r 0)) (hb₀ r 0)
    rwa [abs_of_nonneg hr] at h
  have hb₂_nn : ∀ r ≥ 0, 0 ≤ b₂ r := fun r hr ↦ by
    obtain ⟨ε₀, hb₀⟩ := hb₂_bound.exists
    have h := le_trans (abs_nonneg (sε ε₀ 0 r)) (hb₀ 0 r)
    rwa [abs_of_nonneg hr] at h
  have hb₁_pos_int : 0 ≤ ∫ w in Set.Ioi (0 : ℝ), b₁ w :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun w hw ↦ hb₁_nn w (Set.mem_Ioi.mp hw).le
  have hb₂_pos_int : 0 ≤ ∫ w in Set.Ioi (0 : ℝ), b₂ w :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun w hw ↦ hb₂_nn w (Set.mem_Ioi.mp hw).le
  let fQ : ℝ → ℝ → ℝ → ℝ := fun ε τ q ↦
    sε ε (q * ε ^ ((χ₁ - θ) / z₁ - φ) * (x * τ) ^ (1 / z₁))
         (q * ε ^ ((χ₂ - θ) / z₂ - φ) * (y * τ) ^ (1 / z₂)) *
    sε ε ((ε ^ ((χ₁ - θ) / z₁) - q * ε ^ ((χ₁ - θ) / z₁ - φ)) * (x * τ) ^ (1 / z₁))
         ((ε ^ ((χ₂ - θ) / z₂) - q * ε ^ ((χ₂ - θ) / z₂ - φ)) * (y * τ) ^ (1 / z₂))
  let Fq : ℝ → ℝ → ℝ → ℝ := fun ε τ q ↦
    (Set.Icc (-(ε ^ (φ - 1) * B)) (ε ^ (φ - 1) * B)).indicator (fQ ε τ) q
  let outer : ℝ → ℝ → ℝ := fun ε τ ↦
    Real.exp (-(ε ^ (χ - θ) * τ)) * ∫ q : ℝ, Fq ε τ q
  have hOuter_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε ^ (θ - χ + φ) * mTildeEps ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ sε x y =
        (1 / (2 * Real.pi)) * ∫ τ in Set.Ioi (0 : ℝ), outer ε τ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := Set.mem_Ioi.mp hε
    have hR : -(ε ^ (φ - 1) * B) ≤ ε ^ (φ - 1) * B := by
      have hRpos : 0 ≤ ε ^ (φ - 1) * B := mul_nonneg (Real.rpow_pos_of_pos hεpos _).le hB_pos.le
      linarith
    rw [rpow_mul_mTildeEps_eq hεpos hx.le hy.le]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    congr 1
    have h_int :
        (∫ q in (-(ε ^ (φ - 1) * B))..(ε ^ (φ - 1) * B), fQ ε τ q) =
          ∫ q : ℝ, Fq ε τ q := by
      rw [intervalIntegral.integral_of_le hR, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
    exact h_int
  have hOuter_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (outer ε) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := Set.mem_Ioi.mp hε
    have hR : -(ε ^ (φ - 1) * B) ≤ ε ^ (φ - 1) * B := by
      have hRpos : 0 ≤ ε ^ (φ - 1) * B := mul_nonneg (Real.rpow_pos_of_pos hεpos _).le hB_pos.le
      linarith
    have hcont_fQ : Continuous (Function.uncurry (fun τ q ↦ fQ ε τ q)) := by
      have hc1 : Continuous (fun p : ℝ × ℝ ↦
          (p.2 * ε ^ ((χ₁ - θ) / z₁ - φ) * (x * p.1) ^ (1 / z₁),
           p.2 * ε ^ ((χ₂ - θ) / z₂ - φ) * (y * p.1) ^ (1 / z₂))) := by
        refine Continuous.prodMk ?_ ?_
        · exact (continuous_snd.mul continuous_const).mul
            ((continuous_const.mul continuous_fst).rpow_const
              (fun _ ↦ Or.inr (one_div_pos.mpr hz₁_pos).le))
        · exact (continuous_snd.mul continuous_const).mul
            ((continuous_const.mul continuous_fst).rpow_const
              (fun _ ↦ Or.inr (one_div_pos.mpr hz₂_pos).le))
      have hc2 : Continuous (fun p : ℝ × ℝ ↦
          ((ε ^ ((χ₁ - θ) / z₁) - p.2 * ε ^ ((χ₁ - θ) / z₁ - φ)) * (x * p.1) ^ (1 / z₁),
           (ε ^ ((χ₂ - θ) / z₂) - p.2 * ε ^ ((χ₂ - θ) / z₂ - φ)) * (y * p.1) ^ (1 / z₂))) := by
        refine Continuous.prodMk ?_ ?_
        · exact (continuous_const.sub (continuous_snd.mul continuous_const)).mul
            ((continuous_const.mul continuous_fst).rpow_const
              (fun _ ↦ Or.inr (one_div_pos.mpr hz₁_pos).le))
        · exact (continuous_const.sub (continuous_snd.mul continuous_const)).mul
            ((continuous_const.mul continuous_fst).rpow_const
              (fun _ ↦ Or.inr (one_div_pos.mpr hz₂_pos).le))
      exact ((hsε_cont ε hεpos).comp hc1).mul ((hsε_cont ε hεpos).comp hc2)
    have hcont_int : Continuous (fun τ : ℝ ↦
        ∫ q in (-(ε ^ (φ - 1) * B))..(ε ^ (φ - 1) * B), fQ ε τ q) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_fQ _ _
    have heq_fun : outer ε = fun τ ↦ Real.exp (-(ε ^ (χ - θ) * τ)) *
        ∫ q in (-(ε ^ (φ - 1) * B))..(ε ^ (φ - 1) * B), fQ ε τ q := by
      ext τ
      dsimp only [outer, Fq]
      congr 1
      rw [intervalIntegral.integral_of_le hR, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
    rw [heq_fun]
    exact ((Real.continuous_exp.comp (by fun_prop)).mul hcont_int).aestronglyMeasurable
  have hFq_meas : ∀ ε > 0, ∀ τ : ℝ, AEStronglyMeasurable (Fq ε τ) volume := by
    intro ε hε τ
    have hc1 : Continuous (fun q : ℝ ↦
        (q * ε ^ ((χ₁ - θ) / z₁ - φ) * (x * τ) ^ (1 / z₁),
         q * ε ^ ((χ₂ - θ) / z₂ - φ) * (y * τ) ^ (1 / z₂))) := by
      refine Continuous.prodMk (continuous_id.mul continuous_const |>.mul continuous_const)
        (continuous_id.mul continuous_const |>.mul continuous_const)
    have hc2 : Continuous (fun q : ℝ ↦
        ((ε ^ ((χ₁ - θ) / z₁) - q * ε ^ ((χ₁ - θ) / z₁ - φ)) * (x * τ) ^ (1 / z₁),
         (ε ^ ((χ₂ - θ) / z₂) - q * ε ^ ((χ₂ - θ) / z₂ - φ)) * (y * τ) ^ (1 / z₂))) := by
      refine Continuous.prodMk
        ((continuous_const.sub (continuous_id.mul continuous_const)).mul continuous_const)
        ((continuous_const.sub (continuous_id.mul continuous_const)).mul continuous_const)
    have hcf : Continuous (fQ ε τ) := ((hsε_cont ε hε).comp hc1).mul ((hsε_cont ε hε).comp hc2)
    exact hcf.aestronglyMeasurable.indicator measurableSet_Icc
  have h_reduce : ∀ (limitFn outerBound : ℝ → ℝ) (mGoal : ℝ),
      mGoal = (1 / (2 * Real.pi)) * ∫ τ in Set.Ioi (0 : ℝ), limitFn τ →
      IntegrableOn outerBound (Set.Ioi 0) →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ᵐ τ ∂(volume.restrict (Set.Ioi 0)), ‖outer ε τ‖ ≤ outerBound τ) →
      (∀ τ ∈ Set.Ioi (0 : ℝ), Tendsto (fun ε ↦ outer ε τ) (𝓝[>] (0 : ℝ)) (𝓝 (limitFn τ))) →
      Tendsto
        (fun ε ↦ ε ^ (θ - χ + φ) * mTildeEps ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ sε x y)
        (𝓝[>] (0 : ℝ)) (𝓝 mGoal) := by
    intro limitFn outerBound mGoal hm_eq hobi hobd hopt
    have h_int_lim : Tendsto (fun ε ↦ ∫ τ in Set.Ioi (0 : ℝ), outer ε τ)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ τ in Set.Ioi (0 : ℝ), limitFn τ)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        outerBound hOuter_meas hobd hobi ?_
      exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hopt)
    have h_scaled := (tendsto_const_nhds (x := (1 / (2 * Real.pi)))).mul h_int_lim
    rw [← hm_eq] at h_scaled
    exact h_scaled.congr' (hOuter_eq.mono fun ε h ↦ h.symm)
  have h_cut_mem : ∀ (hφ_lt : φ < 1) (q : ℝ),
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), q ∈ Set.Icc (-(ε ^ (φ - 1) * B)) (ε ^ (φ - 1) * B) := by
    intro hφ_lt q
    have hlim : Tendsto (fun ε : ℝ ↦ ε ^ (φ - 1) * B) (𝓝[>] (0 : ℝ)) atTop :=
      (tendsto_rpow_nhdsGT_zero_atTop (sub_neg.mpr hφ_lt)).atTop_mul_const hB_pos
    filter_upwards [hlim.eventually_ge_atTop |q|] with ε hε
    exact abs_le.mp hε
  have h_fq_M_x : ∀ {ε τ : ℝ}, 0 < τ → (χ₁ - θ) / z₁ = φ →
      (∀ u v, |sε ε u v| ≤ M) → (∀ u v, |sε ε u v| ≤ b₁ |u|) →
      ∀ q : ℝ, ‖Fq ε τ q‖ ≤ M * b₁ (|q| * (x * τ) ^ (1 / z₁)) := by
    intro ε τ hτpos hφ1 hMε hb1ε q
    have hr_pos : 0 < (x * τ) ^ (1 / z₁) := Real.rpow_pos_of_pos (mul_pos hx hτpos) _
    by_cases hq : q ∈ Set.Icc (-(ε ^ (φ - 1) * B)) (ε ^ (φ - 1) * B)
    · dsimp only [Fq]; rw [Set.indicator_of_mem hq]; dsimp only [fQ]
      have hsub0 : (χ₁ - θ) / z₁ - φ = 0 := sub_eq_zero.mpr hφ1
      rw [hsub0, Real.rpow_zero, mul_one, Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul (hb1ε _ _) (hMε _ _) (abs_nonneg _)
        (hb₁_nn _ (abs_nonneg _))).trans_eq ?_
      rw [abs_mul, abs_of_nonneg hr_pos.le, mul_comm]
    · dsimp only [Fq]; rw [Set.indicator_of_notMem hq, norm_zero]
      exact mul_nonneg hM_nn (hb₁_nn _ (mul_nonneg (abs_nonneg q) hr_pos.le))
  have h_outer_M_x : θ = χ → (χ₁ - θ) / z₁ = φ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ τ ∂(volume.restrict (Set.Ioi 0)),
        ‖outer ε τ‖ ≤ M * (2 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) *
          (Real.exp (-τ) / (x * τ) ^ (1 / z₁)) := by
    intro hθ_eq hφ1
    filter_upwards [hM, hb₁_bound] with ε hMε hb1ε
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
    have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
    have hr_pos : 0 < (x * τ) ^ (1 / z₁) := Real.rpow_pos_of_pos (mul_pos hx hτpos) _
    have hint_bd : Integrable (fun q : ℝ ↦ M * b₁ (|q| * (x * τ) ^ (1 / z₁))) :=
      (integrable_comp_abs_mul hb₁_int hr_pos).const_mul M
    have hnorm_le : ‖∫ q : ℝ, Fq ε τ q‖ ≤ ∫ q : ℝ, M * b₁ (|q| * (x * τ) ^ (1 / z₁)) :=
      (MeasureTheory.norm_integral_le_integral_norm _).trans
        (MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hint_bd (Eventually.of_forall (h_fq_M_x hτpos hφ1 hMε hb1ε)))
    have hcalc : (∫ q : ℝ, M * b₁ (|q| * (x * τ) ^ (1 / z₁))) =
        M * (2 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) / (x * τ) ^ (1 / z₁) := by
      rw [MeasureTheory.integral_const_mul, integral_comp_abs_mul b₁ hr_pos]
      ring
    rw [hcalc] at hnorm_le
    simp only [outer, hθ_eq, sub_self, Real.rpow_zero, one_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-τ) * ‖∫ q : ℝ, Fq ε τ q‖
        ≤ Real.exp (-τ) * (M * (2 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) / (x * τ) ^ (1 / z₁)) :=
          mul_le_mul_of_nonneg_left hnorm_le (Real.exp_pos _).le
      _ = M * (2 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) * (Real.exp (-τ) / (x * τ) ^ (1 / z₁)) := by ring
  have h_fq_M_y : ∀ {ε τ : ℝ}, 0 < τ → (χ₂ - θ) / z₂ = φ →
      (∀ u v, |sε ε u v| ≤ M) → (∀ u v, |sε ε u v| ≤ b₂ |v|) →
      ∀ q : ℝ, ‖Fq ε τ q‖ ≤ M * b₂ (|q| * (y * τ) ^ (1 / z₂)) := by
    intro ε τ hτpos hφ2 hMε hb2ε q
    have hr_pos : 0 < (y * τ) ^ (1 / z₂) := Real.rpow_pos_of_pos (mul_pos hy hτpos) _
    by_cases hq : q ∈ Set.Icc (-(ε ^ (φ - 1) * B)) (ε ^ (φ - 1) * B)
    · dsimp only [Fq]; rw [Set.indicator_of_mem hq]; dsimp only [fQ]
      have hsub0 : (χ₂ - θ) / z₂ - φ = 0 := sub_eq_zero.mpr hφ2
      rw [hsub0, Real.rpow_zero, mul_one, Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul (hb2ε _ _) (hMε _ _) (abs_nonneg _)
        (hb₂_nn _ (abs_nonneg _))).trans_eq ?_
      rw [abs_mul, abs_of_nonneg hr_pos.le, mul_comm]
    · dsimp only [Fq]; rw [Set.indicator_of_notMem hq, norm_zero]
      exact mul_nonneg hM_nn (hb₂_nn _ (mul_nonneg (abs_nonneg q) hr_pos.le))
  have h_outer_M_y : θ = χ → (χ₂ - θ) / z₂ = φ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ τ ∂(volume.restrict (Set.Ioi 0)),
        ‖outer ε τ‖ ≤ M * (2 * ∫ w in Set.Ioi (0 : ℝ), b₂ w) *
          (Real.exp (-τ) / (y * τ) ^ (1 / z₂)) := by
    intro hθ_eq hφ2
    filter_upwards [hM, hb₂_bound] with ε hMε hb2ε
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
    have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
    have hr_pos : 0 < (y * τ) ^ (1 / z₂) := Real.rpow_pos_of_pos (mul_pos hy hτpos) _
    have hint_bd : Integrable (fun q : ℝ ↦ M * b₂ (|q| * (y * τ) ^ (1 / z₂))) :=
      (integrable_comp_abs_mul hb₂_int hr_pos).const_mul M
    have hnorm_le : ‖∫ q : ℝ, Fq ε τ q‖ ≤ ∫ q : ℝ, M * b₂ (|q| * (y * τ) ^ (1 / z₂)) :=
      (MeasureTheory.norm_integral_le_integral_norm _).trans
        (MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hint_bd (Eventually.of_forall (h_fq_M_y hτpos hφ2 hMε hb2ε)))
    have hcalc : (∫ q : ℝ, M * b₂ (|q| * (y * τ) ^ (1 / z₂))) =
        M * (2 * ∫ w in Set.Ioi (0 : ℝ), b₂ w) / (y * τ) ^ (1 / z₂) := by
      rw [MeasureTheory.integral_const_mul, integral_comp_abs_mul b₂ hr_pos]
      ring
    rw [hcalc] at hnorm_le
    simp only [outer, hθ_eq, sub_self, Real.rpow_zero, one_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-τ) * ‖∫ q : ℝ, Fq ε τ q‖
        ≤ Real.exp (-τ) * (M * (2 * ∫ w in Set.Ioi (0 : ℝ), b₂ w) / (y * τ) ^ (1 / z₂)) :=
          mul_le_mul_of_nonneg_left hnorm_le (Real.exp_pos _).le
      _ = M * (2 * ∫ w in Set.Ioi (0 : ℝ), b₂ w) * (Real.exp (-τ) / (y * τ) ^ (1 / z₂)) := by ring
  rcases lt_trichotomy χ (chiRing χ₁ χ₂) with hlt | heq | hgt
  · have hθ_eq : θ = χ := by rw [hθ_ring]; exact min_eq_left (le_of_lt hlt)
    have h1_pos : 0 < (χ₁ - θ) / z₁ := by
      rw [chiRing_def] at hlt
      exact div_pos (sub_pos.mpr (lt_of_lt_of_le (hθ_eq ▸ hlt) (min_le_left _ _))) hz₁_pos
    have h2_pos : 0 < (χ₂ - θ) / z₂ := by
      rw [chiRing_def] at hlt
      exact div_pos (sub_pos.mpr (lt_of_lt_of_le (hθ_eq ▸ hlt) (min_le_right _ _))) hz₂_pos
    have hφ_lt : φ < 1 := by rwa [hφ_def, hθ_eq]
    rcases lt_trichotomy ((χ₁ - χ) / z₁) ((χ₂ - χ) / z₂) with hr | hr | hr
    · have hφ1 : (χ₁ - θ) / z₁ = φ := by rw [hφ_def, hθ_eq]; exact (min_eq_left hr.le).symm
      have he2_pos : 0 < (χ₂ - θ) / z₂ - φ := by rw [← hφ1, hθ_eq]; exact sub_pos.mpr hr
      rw [mTildeDiamond_lt_lt hlt hr]
      refine h_reduce
        (fun τ ↦ Real.exp (-τ) * ∫ q : ℝ,
          s (q * (x * τ) ^ (1 / z₁)) 0 * s (-q * (x * τ) ^ (1 / z₁)) 0)
        (fun τ ↦ M * (2 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) *
          (Real.exp (-τ) / (x * τ) ^ (1 / z₁)))
        (mTildeZero z₁ z₂ s x 0) ?_ ((integrableOn_exp_neg_mul_rpow_div hx hz₁).const_mul _)
        (h_outer_M_x hθ_eq hφ1) ?_
      · rw [mTildeZero_def]
        congr 1
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
        have h0 : ((0 : ℝ) * τ) ^ (1 / z₂) = 0 := by
          rw [zero_mul, Real.zero_rpow (one_div_pos.mpr hz₂_pos).ne']
        simp only [h0, mul_zero]
      · intro τ hτ
        have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
        have hr_pos : 0 < (x * τ) ^ (1 / z₁) := Real.rpow_pos_of_pos (mul_pos hx hτpos) _
        have h_q_lim : Tendsto (fun ε : ℝ ↦ ∫ q : ℝ, Fq ε τ q) (𝓝[>] (0 : ℝ))
            (𝓝 (∫ q : ℝ, s (q * (x * τ) ^ (1 / z₁)) 0 * s (-q * (x * τ) ^ (1 / z₁)) 0)) := by
          refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            (fun q ↦ M * b₁ (|q| * (x * τ) ^ (1 / z₁))) ?_ ?_
            ((integrable_comp_abs_mul hb₁_int hr_pos).const_mul M) ?_
          · filter_upwards [self_mem_nhdsWithin] with ε hε
            exact hFq_meas ε (Set.mem_Ioi.mp hε) τ
          · filter_upwards [hM, hb₁_bound] with ε hMε hb1ε
            exact Eventually.of_forall (h_fq_M_x hτpos hφ1 hMε hb1ε)
          · refine Eventually.of_forall fun q ↦ ?_
            have h1_zero := tendsto_rpow_pos_at_nhdsGT h1_pos
            have he2_zero := tendsto_rpow_pos_at_nhdsGT he2_pos
            have hu1_1 : Tendsto (fun ε : ℝ ↦
                q * ε ^ ((χ₁ - θ) / z₁ - φ) * (x * τ) ^ (1 / z₁)) (𝓝[>] (0 : ℝ))
                (𝓝 (q * (x * τ) ^ (1 / z₁))) := by
              simp only [sub_eq_zero.mpr hφ1, Real.rpow_zero, mul_one]
              exact tendsto_const_nhds
            have hv1_1 : Tendsto (fun ε : ℝ ↦
                q * ε ^ ((χ₂ - θ) / z₂ - φ) * (y * τ) ^ (1 / z₂)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              simpa only [mul_zero, zero_mul] using
                ((tendsto_const_nhds (x := q)).mul he2_zero).mul_const ((y * τ) ^ (1 / z₂))
            have hu1_2 : Tendsto (fun ε : ℝ ↦
                (ε ^ ((χ₁ - θ) / z₁) - q * ε ^ ((χ₁ - θ) / z₁ - φ)) * (x * τ) ^ (1 / z₁))
                (𝓝[>] (0 : ℝ)) (𝓝 (-q * (x * τ) ^ (1 / z₁))) := by
              simp only [sub_eq_zero.mpr hφ1, Real.rpow_zero, mul_one]
              have hsub : Tendsto (fun ε : ℝ ↦ ε ^ ((χ₁ - θ) / z₁) - q)
                  (𝓝[>] (0 : ℝ)) (𝓝 (0 - q)) := h1_zero.sub tendsto_const_nhds
              simpa only [zero_sub] using hsub.mul_const ((x * τ) ^ (1 / z₁))
            have hv1_2 : Tendsto (fun ε : ℝ ↦
                (ε ^ ((χ₂ - θ) / z₂) - q * ε ^ ((χ₂ - θ) / z₂ - φ)) * (y * τ) ^ (1 / z₂))
                (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              have hsub : Tendsto (fun ε : ℝ ↦ ε ^ ((χ₂ - θ) / z₂) - q * ε ^ ((χ₂ - θ) / z₂ - φ))
                  (𝓝[>] (0 : ℝ)) (𝓝 (0 - q * 0)) :=
                (tendsto_rpow_pos_at_nhdsGT h2_pos).sub
                  ((tendsto_const_nhds (x := q)).mul he2_zero)
              simpa [mul_zero, sub_self, zero_mul] using hsub.mul_const ((y * τ) ^ (1 / z₂))
            have hs1 := (hs_lim (q * (x * τ) ^ (1 / z₁)) 0).comp
              (tendsto_id.prodMk (hu1_1.prodMk_nhds hv1_1))
            have hs2 := (hs_lim (-q * (x * τ) ^ (1 / z₁)) 0).comp
              (tendsto_id.prodMk (hu1_2.prodMk_nhds hv1_2))
            refine (hs1.mul hs2).congr' ?_
            filter_upwards [h_cut_mem hφ_lt q] with ε hqmem
            dsimp only [Fq, Function.comp_def, id_eq]
            rw [Set.indicator_of_mem hqmem]
        simpa only [outer, hθ_eq, sub_self, Real.rpow_zero, one_mul] using
          tendsto_const_nhds.mul h_q_lim
    · have hφ1 : (χ₁ - θ) / z₁ = φ := by rw [hφ_def, hθ_eq, hr, min_self]
      have hφ2 : (χ₂ - θ) / z₂ = φ := by rw [← hφ1, hθ_eq, hr]
      rw [mTildeDiamond_lt_eq hlt hr]
      refine h_reduce
        (fun τ ↦ Real.exp (-τ) * ∫ q : ℝ,
          s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
            s (-q * (x * τ) ^ (1 / z₁)) (-q * (y * τ) ^ (1 / z₂)))
        (fun τ ↦ M * (2 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) *
          (Real.exp (-τ) / (x * τ) ^ (1 / z₁)))
        (mTildeZero z₁ z₂ s x y) (by rw [mTildeZero_def])
        ((integrableOn_exp_neg_mul_rpow_div hx hz₁).const_mul _) (h_outer_M_x hθ_eq hφ1) ?_
      · intro τ hτ
        have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
        have hr_pos : 0 < (x * τ) ^ (1 / z₁) := Real.rpow_pos_of_pos (mul_pos hx hτpos) _
        have h_q_lim : Tendsto (fun ε : ℝ ↦ ∫ q : ℝ, Fq ε τ q) (𝓝[>] (0 : ℝ))
            (𝓝 (∫ q : ℝ,
              s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
                s (-q * (x * τ) ^ (1 / z₁)) (-q * (y * τ) ^ (1 / z₂)))) := by
          refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            (fun q ↦ M * b₁ (|q| * (x * τ) ^ (1 / z₁))) ?_ ?_
            ((integrable_comp_abs_mul hb₁_int hr_pos).const_mul M) ?_
          · filter_upwards [self_mem_nhdsWithin] with ε hε
            exact hFq_meas ε (Set.mem_Ioi.mp hε) τ
          · filter_upwards [hM, hb₁_bound] with ε hMε hb1ε
            exact Eventually.of_forall (h_fq_M_x hτpos hφ1 hMε hb1ε)
          · refine Eventually.of_forall fun q ↦ ?_
            have h1_zero := tendsto_rpow_pos_at_nhdsGT h1_pos
            have h2_zero := tendsto_rpow_pos_at_nhdsGT h2_pos
            have hu1_1 : Tendsto (fun ε : ℝ ↦
                q * ε ^ ((χ₁ - θ) / z₁ - φ) * (x * τ) ^ (1 / z₁)) (𝓝[>] (0 : ℝ))
                (𝓝 (q * (x * τ) ^ (1 / z₁))) := by
              simp only [sub_eq_zero.mpr hφ1, Real.rpow_zero, mul_one]
              exact tendsto_const_nhds
            have hv1_1 : Tendsto (fun ε : ℝ ↦
                q * ε ^ ((χ₂ - θ) / z₂ - φ) * (y * τ) ^ (1 / z₂)) (𝓝[>] (0 : ℝ))
                (𝓝 (q * (y * τ) ^ (1 / z₂))) := by
              simp only [sub_eq_zero.mpr hφ2, Real.rpow_zero, mul_one]
              exact tendsto_const_nhds
            have hu1_2 : Tendsto (fun ε : ℝ ↦
                (ε ^ ((χ₁ - θ) / z₁) - q * ε ^ ((χ₁ - θ) / z₁ - φ)) * (x * τ) ^ (1 / z₁))
                (𝓝[>] (0 : ℝ)) (𝓝 (-q * (x * τ) ^ (1 / z₁))) := by
              simp only [sub_eq_zero.mpr hφ1, Real.rpow_zero, mul_one]
              have hsub : Tendsto (fun ε : ℝ ↦ ε ^ ((χ₁ - θ) / z₁) - q)
                  (𝓝[>] (0 : ℝ)) (𝓝 (0 - q)) := h1_zero.sub tendsto_const_nhds
              simpa only [zero_sub] using hsub.mul_const ((x * τ) ^ (1 / z₁))
            have hv1_2 : Tendsto (fun ε : ℝ ↦
                (ε ^ ((χ₂ - θ) / z₂) - q * ε ^ ((χ₂ - θ) / z₂ - φ)) * (y * τ) ^ (1 / z₂))
                (𝓝[>] (0 : ℝ)) (𝓝 (-q * (y * τ) ^ (1 / z₂))) := by
              simp only [sub_eq_zero.mpr hφ2, Real.rpow_zero, mul_one]
              have hsub : Tendsto (fun ε : ℝ ↦ ε ^ ((χ₂ - θ) / z₂) - q)
                  (𝓝[>] (0 : ℝ)) (𝓝 (0 - q)) := h2_zero.sub tendsto_const_nhds
              simpa only [zero_sub] using hsub.mul_const ((y * τ) ^ (1 / z₂))
            have hs1 := (hs_lim (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂))).comp
              (tendsto_id.prodMk (hu1_1.prodMk_nhds hv1_1))
            have hs2 := (hs_lim (-q * (x * τ) ^ (1 / z₁)) (-q * (y * τ) ^ (1 / z₂))).comp
              (tendsto_id.prodMk (hu1_2.prodMk_nhds hv1_2))
            refine (hs1.mul hs2).congr' ?_
            filter_upwards [h_cut_mem hφ_lt q] with ε hqmem
            dsimp only [Fq, Function.comp_def, id_eq]
            rw [Set.indicator_of_mem hqmem]
        simpa only [outer, hθ_eq, sub_self, Real.rpow_zero, one_mul] using
          tendsto_const_nhds.mul h_q_lim
    · have hφ2 : (χ₂ - θ) / z₂ = φ := by rw [hφ_def, hθ_eq]; exact (min_eq_right hr.le).symm
      have he1_pos : 0 < (χ₁ - θ) / z₁ - φ := by rw [← hφ2, hθ_eq]; exact sub_pos.mpr hr
      rw [mTildeDiamond_lt_gt hlt hr]
      refine h_reduce
        (fun τ ↦ Real.exp (-τ) * ∫ q : ℝ,
          s 0 (q * (y * τ) ^ (1 / z₂)) * s 0 (-q * (y * τ) ^ (1 / z₂)))
        (fun τ ↦ M * (2 * ∫ w in Set.Ioi (0 : ℝ), b₂ w) *
          (Real.exp (-τ) / (y * τ) ^ (1 / z₂)))
        (mTildeZero z₁ z₂ s 0 y) ?_ ((integrableOn_exp_neg_mul_rpow_div hy hz₂).const_mul _)
        (h_outer_M_y hθ_eq hφ2) ?_
      · rw [mTildeZero_def]
        congr 1
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
        have h0 : ((0 : ℝ) * τ) ^ (1 / z₁) = 0 := by
          rw [zero_mul, Real.zero_rpow (one_div_pos.mpr hz₁_pos).ne']
        simp only [h0, mul_zero]
      · intro τ hτ
        have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
        have hr_pos : 0 < (y * τ) ^ (1 / z₂) := Real.rpow_pos_of_pos (mul_pos hy hτpos) _
        have h_q_lim : Tendsto (fun ε : ℝ ↦ ∫ q : ℝ, Fq ε τ q) (𝓝[>] (0 : ℝ))
            (𝓝 (∫ q : ℝ, s 0 (q * (y * τ) ^ (1 / z₂)) * s 0 (-q * (y * τ) ^ (1 / z₂)))) := by
          refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            (fun q ↦ M * b₂ (|q| * (y * τ) ^ (1 / z₂))) ?_ ?_
            ((integrable_comp_abs_mul hb₂_int hr_pos).const_mul M) ?_
          · filter_upwards [self_mem_nhdsWithin] with ε hε
            exact hFq_meas ε (Set.mem_Ioi.mp hε) τ
          · filter_upwards [hM, hb₂_bound] with ε hMε hb2ε
            exact Eventually.of_forall (h_fq_M_y hτpos hφ2 hMε hb2ε)
          · refine Eventually.of_forall fun q ↦ ?_
            have he1_zero := tendsto_rpow_pos_at_nhdsGT he1_pos
            have h2_zero := tendsto_rpow_pos_at_nhdsGT h2_pos
            have hu1_1 : Tendsto (fun ε : ℝ ↦
                q * ε ^ ((χ₁ - θ) / z₁ - φ) * (x * τ) ^ (1 / z₁)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              simpa only [mul_zero, zero_mul] using
                ((tendsto_const_nhds (x := q)).mul he1_zero).mul_const ((x * τ) ^ (1 / z₁))
            have hv1_1 : Tendsto (fun ε : ℝ ↦
                q * ε ^ ((χ₂ - θ) / z₂ - φ) * (y * τ) ^ (1 / z₂)) (𝓝[>] (0 : ℝ))
                (𝓝 (q * (y * τ) ^ (1 / z₂))) := by
              simp only [sub_eq_zero.mpr hφ2, Real.rpow_zero, mul_one]
              exact tendsto_const_nhds
            have hu1_2 : Tendsto (fun ε : ℝ ↦
                (ε ^ ((χ₁ - θ) / z₁) - q * ε ^ ((χ₁ - θ) / z₁ - φ)) * (x * τ) ^ (1 / z₁))
                (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              have hsub : Tendsto (fun ε : ℝ ↦ ε ^ ((χ₁ - θ) / z₁) - q * ε ^ ((χ₁ - θ) / z₁ - φ))
                  (𝓝[>] (0 : ℝ)) (𝓝 (0 - q * 0)) :=
                (tendsto_rpow_pos_at_nhdsGT h1_pos).sub
                  ((tendsto_const_nhds (x := q)).mul he1_zero)
              simpa [mul_zero, sub_self, zero_mul] using hsub.mul_const ((x * τ) ^ (1 / z₁))
            have hv1_2 : Tendsto (fun ε : ℝ ↦
                (ε ^ ((χ₂ - θ) / z₂) - q * ε ^ ((χ₂ - θ) / z₂ - φ)) * (y * τ) ^ (1 / z₂))
                (𝓝[>] (0 : ℝ)) (𝓝 (-q * (y * τ) ^ (1 / z₂))) := by
              simp only [sub_eq_zero.mpr hφ2, Real.rpow_zero, mul_one]
              have hsub : Tendsto (fun ε : ℝ ↦ ε ^ ((χ₂ - θ) / z₂) - q)
                  (𝓝[>] (0 : ℝ)) (𝓝 (0 - q)) := h2_zero.sub tendsto_const_nhds
              simpa only [zero_sub] using hsub.mul_const ((y * τ) ^ (1 / z₂))
            have hs1 := (hs_lim 0 (q * (y * τ) ^ (1 / z₂))).comp
              (tendsto_id.prodMk (hu1_1.prodMk_nhds hv1_1))
            have hs2 := (hs_lim 0 (-q * (y * τ) ^ (1 / z₂))).comp
              (tendsto_id.prodMk (hu1_2.prodMk_nhds hv1_2))
            refine (hs1.mul hs2).congr' ?_
            filter_upwards [h_cut_mem hφ_lt q] with ε hqmem
            dsimp only [Fq, Function.comp_def, id_eq]
            rw [Set.indicator_of_mem hqmem]
        simpa only [outer, hθ_eq, sub_self, Real.rpow_zero, one_mul] using
          tendsto_const_nhds.mul h_q_lim
  · have hθ_eq : θ = chiRing χ₁ χ₂ := by rw [hθ_ring]; exact min_eq_right (le_of_eq heq.symm)
    have hθ_eq' : θ = χ := heq ▸ hθ_eq
    have hφ0 : φ = 0 := by dsimp [φ, θ]; exact phiRing_eq_zero_of_ge hz₁_pos hz₂_pos heq.ge
    have hφ_lt : φ < 1 := by rw [hφ0]; exact zero_lt_one
    rcases lt_trichotomy χ₁ χ₂ with h12 | h12 | h12
    · have hθ1 : θ = χ₁ := by rw [hθ_eq, chiRing_def, min_eq_left h12.le]
      have hφ1 : (χ₁ - θ) / z₁ = φ := by rw [hφ0, hθ1, sub_self, zero_div]
      have he2_pos : 0 < (χ₂ - θ) / z₂ := div_pos (sub_pos.mpr (hθ1 ▸ h12)) hz₂_pos
      rw [mTildeDiamond_eq_lt heq h12]
      refine h_reduce
        (fun τ ↦ Real.exp (-τ) * ∫ q : ℝ,
          s (q * (x * τ) ^ (1 / z₁)) 0 * s ((1 - q) * (x * τ) ^ (1 / z₁)) 0)
        (fun τ ↦ M * (2 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) *
          (Real.exp (-τ) / (x * τ) ^ (1 / z₁)))
        (mTildeStar z₁ z₂ s x 0) ?_ ((integrableOn_exp_neg_mul_rpow_div hx hz₁).const_mul _)
        (h_outer_M_x hθ_eq' hφ1) ?_
      · rw [mTildeStar_def]
        congr 1
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
        have h0 : ((0 : ℝ) * τ) ^ (1 / z₂) = 0 := by
          rw [zero_mul, Real.zero_rpow (one_div_pos.mpr hz₂_pos).ne']
        simp only [h0, mul_zero]
      · intro τ hτ
        have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
        have hr_pos : 0 < (x * τ) ^ (1 / z₁) := Real.rpow_pos_of_pos (mul_pos hx hτpos) _
        have h_q_lim : Tendsto (fun ε : ℝ ↦ ∫ q : ℝ, Fq ε τ q) (𝓝[>] (0 : ℝ))
            (𝓝 (∫ q : ℝ,
              s (q * (x * τ) ^ (1 / z₁)) 0 * s ((1 - q) * (x * τ) ^ (1 / z₁)) 0)) := by
          refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            (fun q ↦ M * b₁ (|q| * (x * τ) ^ (1 / z₁))) ?_ ?_
            ((integrable_comp_abs_mul hb₁_int hr_pos).const_mul M) ?_
          · filter_upwards [self_mem_nhdsWithin] with ε hε
            exact hFq_meas ε (Set.mem_Ioi.mp hε) τ
          · filter_upwards [hM, hb₁_bound] with ε hMε hb1ε
            exact Eventually.of_forall (h_fq_M_x hτpos hφ1 hMε hb1ε)
          · refine Eventually.of_forall fun q ↦ ?_
            have he2_zero := tendsto_rpow_pos_at_nhdsGT he2_pos
            have h1_zero : (χ₁ - θ) / z₁ = 0 := by rw [hθ1, sub_self, zero_div]
            have hu1_1 : Tendsto (fun ε : ℝ ↦
                q * ε ^ ((χ₁ - θ) / z₁ - φ) * (x * τ) ^ (1 / z₁)) (𝓝[>] (0 : ℝ))
                (𝓝 (q * (x * τ) ^ (1 / z₁))) := by
              simp only [hφ0, sub_zero, h1_zero, Real.rpow_zero, mul_one]
              exact tendsto_const_nhds
            have hv1_1 : Tendsto (fun ε : ℝ ↦
                q * ε ^ ((χ₂ - θ) / z₂ - φ) * (y * τ) ^ (1 / z₂)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              rw [hφ0, sub_zero]
              simpa only [mul_zero, zero_mul] using
                ((tendsto_const_nhds (x := q)).mul he2_zero).mul_const ((y * τ) ^ (1 / z₂))
            have hu1_2 : Tendsto (fun ε : ℝ ↦
                (ε ^ ((χ₁ - θ) / z₁) - q * ε ^ ((χ₁ - θ) / z₁ - φ)) * (x * τ) ^ (1 / z₁))
                (𝓝[>] (0 : ℝ)) (𝓝 ((1 - q) * (x * τ) ^ (1 / z₁))) := by
              simp only [hφ0, sub_zero, h1_zero, Real.rpow_zero, mul_one]
              exact tendsto_const_nhds
            have hv1_2 : Tendsto (fun ε : ℝ ↦
                (ε ^ ((χ₂ - θ) / z₂) - q * ε ^ ((χ₂ - θ) / z₂ - φ)) * (y * τ) ^ (1 / z₂))
                (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              rw [hφ0, sub_zero]
              have hsub : Tendsto (fun ε : ℝ ↦ ε ^ ((χ₂ - θ) / z₂) - q * ε ^ ((χ₂ - θ) / z₂))
                  (𝓝[>] (0 : ℝ)) (𝓝 (0 - q * 0)) :=
                he2_zero.sub ((tendsto_const_nhds (x := q)).mul he2_zero)
              simpa [mul_zero, sub_self, zero_mul] using hsub.mul_const ((y * τ) ^ (1 / z₂))
            have hs1 := (hs_lim (q * (x * τ) ^ (1 / z₁)) 0).comp
              (tendsto_id.prodMk (hu1_1.prodMk_nhds hv1_1))
            have hs2 := (hs_lim ((1 - q) * (x * τ) ^ (1 / z₁)) 0).comp
              (tendsto_id.prodMk (hu1_2.prodMk_nhds hv1_2))
            refine (hs1.mul hs2).congr' ?_
            filter_upwards [h_cut_mem hφ_lt q] with ε hqmem
            dsimp only [Fq, Function.comp_def, id_eq]
            rw [Set.indicator_of_mem hqmem]
        simpa only [outer, hθ_eq', sub_self, Real.rpow_zero, one_mul] using
          tendsto_const_nhds.mul h_q_lim
    · have hθ1 : θ = χ₁ := by rw [hθ_eq, chiRing_def, h12, min_self]
      have hθ2 : θ = χ₂ := hθ1.trans h12
      have hφ1 : (χ₁ - θ) / z₁ = φ := by rw [hφ0, hθ1, sub_self, zero_div]
      rw [mTildeDiamond_eq_eq heq h12]
      refine h_reduce
        (fun τ ↦ Real.exp (-τ) * ∫ q : ℝ,
          s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
            s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)))
        (fun τ ↦ M * (2 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) *
          (Real.exp (-τ) / (x * τ) ^ (1 / z₁)))
        (mTildeStar z₁ z₂ s x y) (by rw [mTildeStar_def])
        ((integrableOn_exp_neg_mul_rpow_div hx hz₁).const_mul _) (h_outer_M_x hθ_eq' hφ1) ?_
      · intro τ hτ
        have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
        have hr_pos : 0 < (x * τ) ^ (1 / z₁) := Real.rpow_pos_of_pos (mul_pos hx hτpos) _
        have h_q_lim : Tendsto (fun ε : ℝ ↦ ∫ q : ℝ, Fq ε τ q) (𝓝[>] (0 : ℝ))
            (𝓝 (∫ q : ℝ,
              s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
                s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)))) := by
          refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            (fun q ↦ M * b₁ (|q| * (x * τ) ^ (1 / z₁))) ?_ ?_
            ((integrable_comp_abs_mul hb₁_int hr_pos).const_mul M) ?_
          · filter_upwards [self_mem_nhdsWithin] with ε hε
            exact hFq_meas ε (Set.mem_Ioi.mp hε) τ
          · filter_upwards [hM, hb₁_bound] with ε hMε hb1ε
            exact Eventually.of_forall (h_fq_M_x hτpos hφ1 hMε hb1ε)
          · refine Eventually.of_forall fun q ↦ ?_
            have h1_zero : (χ₁ - θ) / z₁ = 0 := by rw [hθ1, sub_self, zero_div]
            have h2_zero : (χ₂ - θ) / z₂ = 0 := by rw [hθ2, sub_self, zero_div]
            have hs1 := (hs_lim (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂))).comp
              (tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))
            have hs2 := (hs_lim ((1 - q) * (x * τ) ^ (1 / z₁))
              ((1 - q) * (y * τ) ^ (1 / z₂))).comp
              (tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))
            refine (hs1.mul hs2).congr' ?_
            filter_upwards [h_cut_mem hφ_lt q] with ε hqmem
            dsimp only [Fq, Function.comp_def, id_eq]
            rw [Set.indicator_of_mem hqmem]
            dsimp only [fQ]
            simp only [hφ0, sub_zero, h1_zero, h2_zero, Real.rpow_zero, mul_one]
        simpa only [outer, hθ_eq', sub_self, Real.rpow_zero, one_mul] using
          tendsto_const_nhds.mul h_q_lim
    · have hθ2 : θ = χ₂ := by rw [hθ_eq, chiRing_def, min_eq_right h12.le]
      have hφ2 : (χ₂ - θ) / z₂ = φ := by rw [hφ0, hθ2, sub_self, zero_div]
      have he1_pos : 0 < (χ₁ - θ) / z₁ := div_pos (sub_pos.mpr (hθ2 ▸ h12)) hz₁_pos
      rw [mTildeDiamond_eq_gt heq h12]
      refine h_reduce
        (fun τ ↦ Real.exp (-τ) * ∫ q : ℝ,
          s 0 (q * (y * τ) ^ (1 / z₂)) * s 0 ((1 - q) * (y * τ) ^ (1 / z₂)))
        (fun τ ↦ M * (2 * ∫ w in Set.Ioi (0 : ℝ), b₂ w) *
          (Real.exp (-τ) / (y * τ) ^ (1 / z₂)))
        (mTildeStar z₁ z₂ s 0 y) ?_ ((integrableOn_exp_neg_mul_rpow_div hy hz₂).const_mul _)
        (h_outer_M_y hθ_eq' hφ2) ?_
      · rw [mTildeStar_def]
        congr 1
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
        have h0 : ((0 : ℝ) * τ) ^ (1 / z₁) = 0 := by
          rw [zero_mul, Real.zero_rpow (one_div_pos.mpr hz₁_pos).ne']
        simp only [h0, mul_zero]
      · intro τ hτ
        have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
        have hr_pos : 0 < (y * τ) ^ (1 / z₂) := Real.rpow_pos_of_pos (mul_pos hy hτpos) _
        have h_q_lim : Tendsto (fun ε : ℝ ↦ ∫ q : ℝ, Fq ε τ q) (𝓝[>] (0 : ℝ))
            (𝓝 (∫ q : ℝ,
              s 0 (q * (y * τ) ^ (1 / z₂)) * s 0 ((1 - q) * (y * τ) ^ (1 / z₂)))) := by
          refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            (fun q ↦ M * b₂ (|q| * (y * τ) ^ (1 / z₂))) ?_ ?_
            ((integrable_comp_abs_mul hb₂_int hr_pos).const_mul M) ?_
          · filter_upwards [self_mem_nhdsWithin] with ε hε
            exact hFq_meas ε (Set.mem_Ioi.mp hε) τ
          · filter_upwards [hM, hb₂_bound] with ε hMε hb2ε
            exact Eventually.of_forall (h_fq_M_y hτpos hφ2 hMε hb2ε)
          · refine Eventually.of_forall fun q ↦ ?_
            have he1_zero := tendsto_rpow_pos_at_nhdsGT he1_pos
            have h2_zero : (χ₂ - θ) / z₂ = 0 := by rw [hθ2, sub_self, zero_div]
            have hu1_1 : Tendsto (fun ε : ℝ ↦
                q * ε ^ ((χ₁ - θ) / z₁ - φ) * (x * τ) ^ (1 / z₁)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              rw [hφ0, sub_zero]
              simpa only [mul_zero, zero_mul] using
                ((tendsto_const_nhds (x := q)).mul he1_zero).mul_const ((x * τ) ^ (1 / z₁))
            have hv1_1 : Tendsto (fun ε : ℝ ↦
                q * ε ^ ((χ₂ - θ) / z₂ - φ) * (y * τ) ^ (1 / z₂)) (𝓝[>] (0 : ℝ))
                (𝓝 (q * (y * τ) ^ (1 / z₂))) := by
              simp only [hφ0, sub_zero, h2_zero, Real.rpow_zero, mul_one]
              exact tendsto_const_nhds
            have hu1_2 : Tendsto (fun ε : ℝ ↦
                (ε ^ ((χ₁ - θ) / z₁) - q * ε ^ ((χ₁ - θ) / z₁ - φ)) * (x * τ) ^ (1 / z₁))
                (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              rw [hφ0, sub_zero]
              have hsub : Tendsto (fun ε : ℝ ↦ ε ^ ((χ₁ - θ) / z₁) - q * ε ^ ((χ₁ - θ) / z₁))
                  (𝓝[>] (0 : ℝ)) (𝓝 (0 - q * 0)) :=
                he1_zero.sub ((tendsto_const_nhds (x := q)).mul he1_zero)
              simpa [mul_zero, sub_self, zero_mul] using hsub.mul_const ((x * τ) ^ (1 / z₁))
            have hv1_2 : Tendsto (fun ε : ℝ ↦
                (ε ^ ((χ₂ - θ) / z₂) - q * ε ^ ((χ₂ - θ) / z₂ - φ)) * (y * τ) ^ (1 / z₂))
                (𝓝[>] (0 : ℝ)) (𝓝 ((1 - q) * (y * τ) ^ (1 / z₂))) := by
              simp only [hφ0, sub_zero, h2_zero, Real.rpow_zero, mul_one]
              exact tendsto_const_nhds
            have hs1 := (hs_lim 0 (q * (y * τ) ^ (1 / z₂))).comp
              (tendsto_id.prodMk (hu1_1.prodMk_nhds hv1_1))
            have hs2 := (hs_lim 0 ((1 - q) * (y * τ) ^ (1 / z₂))).comp
              (tendsto_id.prodMk (hu1_2.prodMk_nhds hv1_2))
            refine (hs1.mul hs2).congr' ?_
            filter_upwards [h_cut_mem hφ_lt q] with ε hqmem
            dsimp only [Fq, Function.comp_def, id_eq]
            rw [Set.indicator_of_mem hqmem]
        simpa only [outer, hθ_eq', sub_self, Real.rpow_zero, one_mul] using
          tendsto_const_nhds.mul h_q_lim
  · have hθ_eq : θ = chiRing χ₁ χ₂ := by rw [hθ_ring]; exact min_eq_right hgt.le
    have hφ0 : φ = 0 := by dsimp [φ, θ]; exact phiRing_eq_zero_of_ge hz₁_pos hz₂_pos hgt.le
    have hφ_lt : φ < 1 := by rw [hφ0]; exact zero_lt_one
    have ha_pos : 0 < χ - θ := sub_pos.mpr (hθ_eq ▸ hgt)
    have hexp_lim : ∀ τ : ℝ,
        Tendsto (fun ε : ℝ ↦ Real.exp (-(ε ^ (χ - θ) * τ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      intro τ
      have h0 : Tendsto (fun ε : ℝ ↦ -(ε ^ (χ - θ) * τ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hr :=
          (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).rpow_const_nhds_zero
            ha_pos
        simpa using (hr.mul_const τ).neg
      simpa only [Function.comp_def, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp h0
    let dom₁ : ℝ → ℝ → ℝ := fun τ q ↦
      b₁ ((x * τ) ^ (1 / z₁) / 2) *
        (b₁ (|q| * (x * τ) ^ (1 / z₁)) + b₁ (|1 - q| * (x * τ) ^ (1 / z₁)))
    let dom₂ : ℝ → ℝ → ℝ := fun τ q ↦
      b₂ ((y * τ) ^ (1 / z₂) / 2) *
        (b₂ (|q| * (y * τ) ^ (1 / z₂)) + b₂ (|1 - q| * (y * τ) ^ (1 / z₂)))
    have h_dom₁_int : ∀ τ > (0 : ℝ), Integrable (dom₁ τ) volume := fun τ hτpos ↦ by
      have hr_pos : 0 < (x * τ) ^ (1 / z₁) := Real.rpow_pos_of_pos (mul_pos hx hτpos) _
      exact ((integrable_comp_abs_mul hb₁_int hr_pos).add
        (integrable_comp_abs_one_sub_mul hb₁_int hr_pos)).const_mul _
    have h_dom₁_val : ∀ τ > (0 : ℝ),
        (∫ q : ℝ, dom₁ τ q) = (4 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) *
          (b₁ ((x * τ) ^ (1 / z₁) / 2) / (x * τ) ^ (1 / z₁)) := fun τ hτpos ↦ by
      have hr_pos : 0 < (x * τ) ^ (1 / z₁) := Real.rpow_pos_of_pos (mul_pos hx hτpos) _
      dsimp [dom₁]
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add (integrable_comp_abs_mul hb₁_int hr_pos)
          (integrable_comp_abs_one_sub_mul hb₁_int hr_pos),
        integral_comp_abs_mul b₁ hr_pos, integral_comp_abs_one_sub_mul b₁ hr_pos]
      ring
    have h_fq₁_le : θ = χ₁ → AntitoneOn b₁ (Set.Ici 0) →
        ∀ {ε : ℝ}, (∀ u v, |sε ε u v| ≤ b₁ |u|) →
          ∀ {τ : ℝ}, 0 < τ → ∀ q : ℝ, ‖Fq ε τ q‖ ≤ dom₁ τ q := by
      intro hθ1 hb1_ant ε hb1ε τ hτpos q
      have hr_pos : 0 < (x * τ) ^ (1 / z₁) := Real.rpow_pos_of_pos (mul_pos hx hτpos) _
      by_cases hq : q ∈ Set.Icc (-(ε ^ (φ - 1) * B)) (ε ^ (φ - 1) * B)
      · dsimp only [Fq]; rw [Set.indicator_of_mem hq]; dsimp only [fQ]
        have h1_0 : (χ₁ - θ) / z₁ = 0 := by rw [hθ1, sub_self, zero_div]
        simp only [hφ0, sub_zero, h1_0, Real.rpow_zero, mul_one, Real.norm_eq_abs, abs_mul]
        refine (mul_le_mul (hb1ε _ _) (hb1ε _ _) (abs_nonneg _)
          (hb₁_nn _ (abs_nonneg _))).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hr_pos.le]
        exact antitone_abs_mul_le hb₁_nn hb1_ant hr_pos q
      · dsimp only [Fq]; rw [Set.indicator_of_notMem hq, norm_zero]
        exact mul_nonneg (hb₁_nn _ (div_nonneg hr_pos.le two_pos.le))
          (add_nonneg (hb₁_nn _ (mul_nonneg (abs_nonneg q) hr_pos.le))
            (hb₁_nn _ (mul_nonneg (abs_nonneg (1 - q)) hr_pos.le)))
    have h_outer₁_bd : θ = χ₁ → AntitoneOn b₁ (Set.Ici 0) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ τ ∂(volume.restrict (Set.Ioi 0)),
          ‖outer ε τ‖ ≤ (4 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) *
            (b₁ ((x * τ) ^ (1 / z₁) / 2) / (x * τ) ^ (1 / z₁)) := by
      intro hθ1 hb1_ant
      filter_upwards [hb₁_bound, self_mem_nhdsWithin] with ε hb1ε hε
      have hεpos : 0 < ε := Set.mem_Ioi.mp hε
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
      have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
      have hnorm_le : ‖∫ q : ℝ, Fq ε τ q‖ ≤ ∫ q : ℝ, dom₁ τ q :=
        (MeasureTheory.norm_integral_le_integral_norm _).trans
          (MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (h_dom₁_int τ hτpos) (Eventually.of_forall (h_fq₁_le hθ1 hb1_ant hb1ε hτpos)))
      have hexp_le : Real.exp (-(ε ^ (χ - θ) * τ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg hεpos.le _) hτpos.le))
      simp only [outer, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-(ε ^ (χ - θ) * τ)) * |∫ q : ℝ, Fq ε τ q|
          ≤ 1 * ‖∫ q : ℝ, Fq ε τ q‖ := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
        _ ≤ (4 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) *
              (b₁ ((x * τ) ^ (1 / z₁) / 2) / (x * τ) ^ (1 / z₁)) := by
            rw [one_mul]; exact hnorm_le.trans_eq (h_dom₁_val τ hτpos)
    have h_dom₂_int : ∀ τ > (0 : ℝ), Integrable (dom₂ τ) volume := fun τ hτpos ↦ by
      have hr_pos : 0 < (y * τ) ^ (1 / z₂) := Real.rpow_pos_of_pos (mul_pos hy hτpos) _
      exact ((integrable_comp_abs_mul hb₂_int hr_pos).add
        (integrable_comp_abs_one_sub_mul hb₂_int hr_pos)).const_mul _
    have h_dom₂_val : ∀ τ > (0 : ℝ),
        (∫ q : ℝ, dom₂ τ q) = (4 * ∫ w in Set.Ioi (0 : ℝ), b₂ w) *
          (b₂ ((y * τ) ^ (1 / z₂) / 2) / (y * τ) ^ (1 / z₂)) := fun τ hτpos ↦ by
      have hr_pos : 0 < (y * τ) ^ (1 / z₂) := Real.rpow_pos_of_pos (mul_pos hy hτpos) _
      dsimp [dom₂]
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add (integrable_comp_abs_mul hb₂_int hr_pos)
          (integrable_comp_abs_one_sub_mul hb₂_int hr_pos),
        integral_comp_abs_mul b₂ hr_pos, integral_comp_abs_one_sub_mul b₂ hr_pos]
      ring
    have h_fq₂_le : θ = χ₂ → AntitoneOn b₂ (Set.Ici 0) →
        ∀ {ε : ℝ}, (∀ u v, |sε ε u v| ≤ b₂ |v|) →
          ∀ {τ : ℝ}, 0 < τ → ∀ q : ℝ, ‖Fq ε τ q‖ ≤ dom₂ τ q := by
      intro hθ2 hb2_ant ε hb2ε τ hτpos q
      have hr_pos : 0 < (y * τ) ^ (1 / z₂) := Real.rpow_pos_of_pos (mul_pos hy hτpos) _
      by_cases hq : q ∈ Set.Icc (-(ε ^ (φ - 1) * B)) (ε ^ (φ - 1) * B)
      · dsimp only [Fq]; rw [Set.indicator_of_mem hq]; dsimp only [fQ]
        have h2_0 : (χ₂ - θ) / z₂ = 0 := by rw [hθ2, sub_self, zero_div]
        simp only [hφ0, sub_zero, h2_0, Real.rpow_zero, mul_one, Real.norm_eq_abs, abs_mul]
        refine (mul_le_mul (hb2ε _ _) (hb2ε _ _) (abs_nonneg _)
          (hb₂_nn _ (abs_nonneg _))).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hr_pos.le]
        exact antitone_abs_mul_le hb₂_nn hb2_ant hr_pos q
      · dsimp only [Fq]; rw [Set.indicator_of_notMem hq, norm_zero]
        exact mul_nonneg (hb₂_nn _ (div_nonneg hr_pos.le two_pos.le))
          (add_nonneg (hb₂_nn _ (mul_nonneg (abs_nonneg q) hr_pos.le))
            (hb₂_nn _ (mul_nonneg (abs_nonneg (1 - q)) hr_pos.le)))
    have h_outer₂_bd : θ = χ₂ → AntitoneOn b₂ (Set.Ici 0) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ τ ∂(volume.restrict (Set.Ioi 0)),
          ‖outer ε τ‖ ≤ (4 * ∫ w in Set.Ioi (0 : ℝ), b₂ w) *
            (b₂ ((y * τ) ^ (1 / z₂) / 2) / (y * τ) ^ (1 / z₂)) := by
      intro hθ2 hb2_ant
      filter_upwards [hb₂_bound, self_mem_nhdsWithin] with ε hb2ε hε
      have hεpos : 0 < ε := Set.mem_Ioi.mp hε
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
      have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
      have hnorm_le : ‖∫ q : ℝ, Fq ε τ q‖ ≤ ∫ q : ℝ, dom₂ τ q :=
        (MeasureTheory.norm_integral_le_integral_norm _).trans
          (MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (h_dom₂_int τ hτpos) (Eventually.of_forall (h_fq₂_le hθ2 hb2_ant hb2ε hτpos)))
      have hexp_le : Real.exp (-(ε ^ (χ - θ) * τ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg hεpos.le _) hτpos.le))
      simp only [outer, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-(ε ^ (χ - θ) * τ)) * |∫ q : ℝ, Fq ε τ q|
          ≤ 1 * ‖∫ q : ℝ, Fq ε τ q‖ := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
        _ ≤ (4 * ∫ w in Set.Ioi (0 : ℝ), b₂ w) *
              (b₂ ((y * τ) ^ (1 / z₂) / 2) / (y * τ) ^ (1 / z₂)) := by
            rw [one_mul]; exact hnorm_le.trans_eq (h_dom₂_val τ hτpos)
    rcases lt_trichotomy χ₁ χ₂ with h12 | h12 | h12
    · have hθ1 : θ = χ₁ := by rw [hθ_eq, chiRing_def, min_eq_left h12.le]
      have he2_pos : 0 < (χ₂ - θ) / z₂ := div_pos (sub_pos.mpr (hθ1 ▸ h12)) hz₂_pos
      have hb1_ant := hb₁_anti hgt h12.le
      rw [mTildeDiamond_gt_lt hgt h12]
      refine h_reduce
        (fun τ ↦ ∫ q : ℝ, s (q * (x * τ) ^ (1 / z₁)) 0 * s ((1 - q) * (x * τ) ^ (1 / z₁)) 0)
        (fun τ ↦ (4 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) *
          (b₁ ((x * τ) ^ (1 / z₁) / 2) / (x * τ) ^ (1 / z₁)))
        (mCheckStar z₁ z₂ s x 0) ?_ ((hb₁_tau_int hgt h12.le).const_mul _)
        (h_outer₁_bd hθ1 hb1_ant) ?_
      · rw [mCheckStar_def]
        congr 1
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
        have h0 : ((0 : ℝ) * τ) ^ (1 / z₂) = 0 := by
          rw [zero_mul, Real.zero_rpow (one_div_pos.mpr hz₂_pos).ne']
        simp only [h0, mul_zero]
      · intro τ hτ
        have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
        have h_q_lim : Tendsto (fun ε : ℝ ↦ ∫ q : ℝ, Fq ε τ q) (𝓝[>] (0 : ℝ))
            (𝓝 (∫ q : ℝ,
              s (q * (x * τ) ^ (1 / z₁)) 0 * s ((1 - q) * (x * τ) ^ (1 / z₁)) 0)) := by
          refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            (dom₁ τ) ?_ ?_ (h_dom₁_int τ hτpos) ?_
          · filter_upwards [self_mem_nhdsWithin] with ε hε
            exact hFq_meas ε (Set.mem_Ioi.mp hε) τ
          · filter_upwards [hb₁_bound] with ε hb1ε
            exact Eventually.of_forall (h_fq₁_le hθ1 hb1_ant hb1ε hτpos)
          · refine Eventually.of_forall fun q ↦ ?_
            have he2_zero := tendsto_rpow_pos_at_nhdsGT he2_pos
            have h1_zero : (χ₁ - θ) / z₁ = 0 := by rw [hθ1, sub_self, zero_div]
            have hu1_1 : Tendsto (fun ε : ℝ ↦
                q * ε ^ ((χ₁ - θ) / z₁ - φ) * (x * τ) ^ (1 / z₁)) (𝓝[>] (0 : ℝ))
                (𝓝 (q * (x * τ) ^ (1 / z₁))) := by
              simp only [hφ0, sub_zero, h1_zero, Real.rpow_zero, mul_one]
              exact tendsto_const_nhds
            have hv1_1 : Tendsto (fun ε : ℝ ↦
                q * ε ^ ((χ₂ - θ) / z₂ - φ) * (y * τ) ^ (1 / z₂)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              rw [hφ0, sub_zero]
              simpa only [mul_zero, zero_mul] using
                ((tendsto_const_nhds (x := q)).mul he2_zero).mul_const ((y * τ) ^ (1 / z₂))
            have hu1_2 : Tendsto (fun ε : ℝ ↦
                (ε ^ ((χ₁ - θ) / z₁) - q * ε ^ ((χ₁ - θ) / z₁ - φ)) * (x * τ) ^ (1 / z₁))
                (𝓝[>] (0 : ℝ)) (𝓝 ((1 - q) * (x * τ) ^ (1 / z₁))) := by
              simp only [hφ0, sub_zero, h1_zero, Real.rpow_zero, mul_one]
              exact tendsto_const_nhds
            have hv1_2 : Tendsto (fun ε : ℝ ↦
                (ε ^ ((χ₂ - θ) / z₂) - q * ε ^ ((χ₂ - θ) / z₂ - φ)) * (y * τ) ^ (1 / z₂))
                (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              rw [hφ0, sub_zero]
              have hsub : Tendsto (fun ε : ℝ ↦ ε ^ ((χ₂ - θ) / z₂) - q * ε ^ ((χ₂ - θ) / z₂))
                  (𝓝[>] (0 : ℝ)) (𝓝 (0 - q * 0)) :=
                he2_zero.sub ((tendsto_const_nhds (x := q)).mul he2_zero)
              simpa [mul_zero, sub_self, zero_mul] using hsub.mul_const ((y * τ) ^ (1 / z₂))
            have hs1 := (hs_lim (q * (x * τ) ^ (1 / z₁)) 0).comp
              (tendsto_id.prodMk (hu1_1.prodMk_nhds hv1_1))
            have hs2 := (hs_lim ((1 - q) * (x * τ) ^ (1 / z₁)) 0).comp
              (tendsto_id.prodMk (hu1_2.prodMk_nhds hv1_2))
            refine (hs1.mul hs2).congr' ?_
            filter_upwards [h_cut_mem hφ_lt q] with ε hqmem
            dsimp only [Fq, Function.comp_def, id_eq]
            rw [Set.indicator_of_mem hqmem]
        simpa only [outer, one_mul] using (hexp_lim τ).mul h_q_lim
    · have hθ1 : θ = χ₁ := by rw [hθ_eq, chiRing_def, h12, min_self]
      have hθ2 : θ = χ₂ := hθ1.trans h12
      have hb1_ant := hb₁_anti hgt h12.le
      rw [mTildeDiamond_gt_eq hgt h12]
      refine h_reduce
        (fun τ ↦ ∫ q : ℝ, s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
          s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)))
        (fun τ ↦ (4 * ∫ w in Set.Ioi (0 : ℝ), b₁ w) *
          (b₁ ((x * τ) ^ (1 / z₁) / 2) / (x * τ) ^ (1 / z₁)))
        (mCheckStar z₁ z₂ s x y) (by rw [mCheckStar_def])
        ((hb₁_tau_int hgt h12.le).const_mul _) (h_outer₁_bd hθ1 hb1_ant) ?_
      · intro τ hτ
        have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
        have h_q_lim : Tendsto (fun ε : ℝ ↦ ∫ q : ℝ, Fq ε τ q) (𝓝[>] (0 : ℝ))
            (𝓝 (∫ q : ℝ, s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
              s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)))) := by
          refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            (dom₁ τ) ?_ ?_ (h_dom₁_int τ hτpos) ?_
          · filter_upwards [self_mem_nhdsWithin] with ε hε
            exact hFq_meas ε (Set.mem_Ioi.mp hε) τ
          · filter_upwards [hb₁_bound] with ε hb1ε
            exact Eventually.of_forall (h_fq₁_le hθ1 hb1_ant hb1ε hτpos)
          · refine Eventually.of_forall fun q ↦ ?_
            have h1_zero : (χ₁ - θ) / z₁ = 0 := by rw [hθ1, sub_self, zero_div]
            have h2_zero : (χ₂ - θ) / z₂ = 0 := by rw [hθ2, sub_self, zero_div]
            have hs1 := (hs_lim (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂))).comp
              (tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))
            have hs2 := (hs_lim ((1 - q) * (x * τ) ^ (1 / z₁))
              ((1 - q) * (y * τ) ^ (1 / z₂))).comp
              (tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))
            refine (hs1.mul hs2).congr' ?_
            filter_upwards [h_cut_mem hφ_lt q] with ε hqmem
            dsimp only [Fq, Function.comp_def, id_eq]
            rw [Set.indicator_of_mem hqmem]
            dsimp only [fQ]
            simp only [hφ0, sub_zero, h1_zero, h2_zero, Real.rpow_zero, mul_one]
        simpa only [outer, one_mul] using (hexp_lim τ).mul h_q_lim
    · have hθ2 : θ = χ₂ := by rw [hθ_eq, chiRing_def, min_eq_right h12.le]
      have he1_pos : 0 < (χ₁ - θ) / z₁ := div_pos (sub_pos.mpr (hθ2 ▸ h12)) hz₁_pos
      have hb2_ant := hb₂_anti hgt h12.le
      rw [mTildeDiamond_gt_gt hgt h12]
      refine h_reduce
        (fun τ ↦ ∫ q : ℝ, s 0 (q * (y * τ) ^ (1 / z₂)) * s 0 ((1 - q) * (y * τ) ^ (1 / z₂)))
        (fun τ ↦ (4 * ∫ w in Set.Ioi (0 : ℝ), b₂ w) *
          (b₂ ((y * τ) ^ (1 / z₂) / 2) / (y * τ) ^ (1 / z₂)))
        (mCheckStar z₁ z₂ s 0 y) ?_ ((hb₂_tau_int hgt h12.le).const_mul _)
        (h_outer₂_bd hθ2 hb2_ant) ?_
      · rw [mCheckStar_def]
        congr 1
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
        have h0 : ((0 : ℝ) * τ) ^ (1 / z₁) = 0 := by
          rw [zero_mul, Real.zero_rpow (one_div_pos.mpr hz₁_pos).ne']
        simp only [h0, mul_zero]
      · intro τ hτ
        have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
        have h_q_lim : Tendsto (fun ε : ℝ ↦ ∫ q : ℝ, Fq ε τ q) (𝓝[>] (0 : ℝ))
            (𝓝 (∫ q : ℝ,
              s 0 (q * (y * τ) ^ (1 / z₂)) * s 0 ((1 - q) * (y * τ) ^ (1 / z₂)))) := by
          refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            (dom₂ τ) ?_ ?_ (h_dom₂_int τ hτpos) ?_
          · filter_upwards [self_mem_nhdsWithin] with ε hε
            exact hFq_meas ε (Set.mem_Ioi.mp hε) τ
          · filter_upwards [hb₂_bound] with ε hb2ε
            exact Eventually.of_forall (h_fq₂_le hθ2 hb2_ant hb2ε hτpos)
          · refine Eventually.of_forall fun q ↦ ?_
            have he1_zero := tendsto_rpow_pos_at_nhdsGT he1_pos
            have h2_zero : (χ₂ - θ) / z₂ = 0 := by rw [hθ2, sub_self, zero_div]
            have hu1_1 : Tendsto (fun ε : ℝ ↦
                q * ε ^ ((χ₁ - θ) / z₁ - φ) * (x * τ) ^ (1 / z₁)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              rw [hφ0, sub_zero]
              simpa only [mul_zero, zero_mul] using
                ((tendsto_const_nhds (x := q)).mul he1_zero).mul_const ((x * τ) ^ (1 / z₁))
            have hv1_1 : Tendsto (fun ε : ℝ ↦
                q * ε ^ ((χ₂ - θ) / z₂ - φ) * (y * τ) ^ (1 / z₂)) (𝓝[>] (0 : ℝ))
                (𝓝 (q * (y * τ) ^ (1 / z₂))) := by
              simp only [hφ0, sub_zero, h2_zero, Real.rpow_zero, mul_one]
              exact tendsto_const_nhds
            have hu1_2 : Tendsto (fun ε : ℝ ↦
                (ε ^ ((χ₁ - θ) / z₁) - q * ε ^ ((χ₁ - θ) / z₁ - φ)) * (x * τ) ^ (1 / z₁))
                (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              rw [hφ0, sub_zero]
              have hsub : Tendsto (fun ε : ℝ ↦ ε ^ ((χ₁ - θ) / z₁) - q * ε ^ ((χ₁ - θ) / z₁))
                  (𝓝[>] (0 : ℝ)) (𝓝 (0 - q * 0)) :=
                he1_zero.sub ((tendsto_const_nhds (x := q)).mul he1_zero)
              simpa [mul_zero, sub_self, zero_mul] using hsub.mul_const ((x * τ) ^ (1 / z₁))
            have hv1_2 : Tendsto (fun ε : ℝ ↦
                (ε ^ ((χ₂ - θ) / z₂) - q * ε ^ ((χ₂ - θ) / z₂ - φ)) * (y * τ) ^ (1 / z₂))
                (𝓝[>] (0 : ℝ)) (𝓝 ((1 - q) * (y * τ) ^ (1 / z₂))) := by
              simp only [hφ0, sub_zero, h2_zero, Real.rpow_zero, mul_one]
              exact tendsto_const_nhds
            have hs1 := (hs_lim 0 (q * (y * τ) ^ (1 / z₂))).comp
              (tendsto_id.prodMk (hu1_1.prodMk_nhds hv1_1))
            have hs2 := (hs_lim 0 ((1 - q) * (y * τ) ^ (1 / z₂))).comp
              (tendsto_id.prodMk (hu1_2.prodMk_nhds hv1_2))
            refine (hs1.mul hs2).congr' ?_
            filter_upwards [h_cut_mem hφ_lt q] with ε hqmem
            dsimp only [Fq, Function.comp_def, id_eq]
            rw [Set.indicator_of_mem hqmem]
        simpa only [outer, one_mul] using (hexp_lim τ).mul h_q_lim

/-- Specialization of `prop_2_repaired` when $s_\varepsilon = s$ is independent of
$\varepsilon$. -/
theorem prop_2_repaired_const {χ χ₁ χ₂ z₁ z₂ l₁ l₂ x y : ℝ} {s : ℝ → ℝ → ℝ}
    {b₁ b₂ : ℝ → ℝ} {M : ℝ}
    (hz₁ : 1 < z₁) (hz₂ : 1 < z₂) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hx : 0 < x) (hy : 0 < y)
    (hphi : min ((χ₁ - χ) / z₁) ((χ₂ - χ) / z₂) < 1)
    (hs_cont : Continuous (Function.uncurry s))
    (hM : ∀ u v, |s u v| ≤ M)
    (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|)
    (hb₂_bound : ∀ u v, |s u v| ≤ b₂ |v|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0))
    (hb₂_int : IntegrableOn b₂ (Set.Ioi 0))
    (hb₁_anti : chiRing χ₁ χ₂ < χ → χ₁ ≤ χ₂ → AntitoneOn b₁ (Set.Ici 0))
    (hb₂_anti : chiRing χ₁ χ₂ < χ → χ₂ ≤ χ₁ → AntitoneOn b₂ (Set.Ici 0))
    (hb₁_tau_int : chiRing χ₁ χ₂ < χ → χ₁ ≤ χ₂ →
      IntegrableOn (fun τ ↦ b₁ ((x * τ) ^ (1 / z₁) / 2) / (x * τ) ^ (1 / z₁)) (Set.Ioi 0))
    (hb₂_tau_int : chiRing χ₁ χ₂ < χ → χ₂ ≤ χ₁ →
      IntegrableOn (fun τ ↦ b₂ ((y * τ) ^ (1 / z₂) / 2) / (y * τ) ^ (1 / z₂)) (Set.Ioi 0)) :
    Tendsto
      (fun ε ↦ ε ^ (thetaRing χ χ₁ χ₂ - χ + phiRing χ χ₁ χ₂ z₁ z₂) *
        mTildeEps ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ (fun _ ↦ s) x y)
      (𝓝[>] (0 : ℝ)) (𝓝 (mTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y)) := by
  refine prop_2_repaired hz₁ hz₂ hl₁ hl₂ hx hy hphi (fun _ _ ↦ hs_cont) ?_
    (Eventually.of_forall fun _ ↦ hM) (Eventually.of_forall fun _ ↦ hb₁_bound)
    (Eventually.of_forall fun _ ↦ hb₂_bound) hb₁_int hb₂_int hb₁_anti hb₂_anti
    hb₁_tau_int hb₂_tau_int
  intro u v
  exact (hs_cont.continuousAt.tendsto (x := (u, v))).comp tendsto_snd

end PropositionTwo

end Papers.arxiv_2306_14825

end

end
