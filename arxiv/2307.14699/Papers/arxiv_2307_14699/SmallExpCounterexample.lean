/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iason Efraimidis, Adrián Llinares, Dragan
   Vukotić, "Korenblum's principle for Bergman spaces with radial weights", arXiv:2307.14699,
   https://arxiv.org/abs/2307.14699, DOI: https://doi.org/10.1007/s40315-024-00543-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14699.WeightedBergman

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Failure of the Korenblum Principle for `0 < p < 1` and Counterexample Weights

This module establishes the failure of the Korenblum domination principle on
`Papers.arxiv_2307_14699.WeightedBergmanSpace p w` when `0 < p < 1` and `w` is a radial weight
satisfying `0 < liminf_{r → 0⁺} w(r)`, together with the indicator weight counterexample showing
that the `liminf` hypothesis cannot in general be dropped.

## Main declarations

* `Papers.arxiv_2307_14699.not_holdsKorenblumPrinciple_of_lt_one`: failure of the Korenblum
  domination principle for `0 < p < 1` whenever `w` is a radial weight with
  `(0 : EReal) < Filter.liminf (fun r : ℝ ↦ (w (r : ℂ) : EReal)) (𝓝[>] 0)`.
* `Papers.arxiv_2307_14699.indicatorRadialWeight`,
  `Papers.arxiv_2307_14699.indicatorRadialWeight_def`,
  `Papers.arxiv_2307_14699.indicatorRadialWeight_of_le`,
  `Papers.arxiv_2307_14699.indicatorRadialWeight_of_lt`: indicator weight vanishing on
  `Metric.ball 0 R` and equal to `1` for `R ≤ ‖z‖`.
* `Papers.arxiv_2307_14699.isRadialWeight_indicatorRadialWeight`: proof that
  `indicatorRadialWeight R` is a radial weight for `0 ≤ R < 1`.
* `Papers.arxiv_2307_14699.liminf_indicatorRadialWeight_eq_zero`: vanishing of the `0⁺` `liminf`
  for `0 < R`.
* `Papers.arxiv_2307_14699.isAdmissibleRadius_indicatorRadialWeight`,
  `Papers.arxiv_2307_14699.holdsKorenblumPrinciple_indicatorRadialWeight`: validity of the
  Korenblum domination principle with admissible radius `R` for every `p > 0` and `0 < R < 1`.

## Source correspondence

Anchored to `main.tex` (arXiv:2307.14699):

*  (, `main.tex` lines 321–395):
  `Papers.arxiv_2307_14699.not_holdsKorenblumPrinciple_of_lt_one`.
*  (`main.tex` lines 399–414):
  `Papers.arxiv_2307_14699.indicatorRadialWeight`,
  `Papers.arxiv_2307_14699.indicatorRadialWeight_def`,
  `Papers.arxiv_2307_14699.indicatorRadialWeight_of_le`,
  `Papers.arxiv_2307_14699.indicatorRadialWeight_of_lt`,
  `Papers.arxiv_2307_14699.isRadialWeight_indicatorRadialWeight`,
  `Papers.arxiv_2307_14699.liminf_indicatorRadialWeight_eq_zero`,
  `Papers.arxiv_2307_14699.isAdmissibleRadius_indicatorRadialWeight`,
  `Papers.arxiv_2307_14699.holdsKorenblumPrinciple_indicatorRadialWeight`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2307_14699

/-! ### Failure of Korenblum's Principle for `0 < p < 1` -/

section SmallExponentFailure

private lemma rpow_one_add_le_one_add_mul {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx : 0 ≤ x) :
    (1 + x) ^ p ≤ 1 + p * x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ p) (Set.Icc 0 x) := by
      refine ContinuousOn.rpow_const
        (continuous_const.add continuous_id).continuousOn fun t ht ↦ ?_
      left; linarith [ht.1]
    have hderiv : ∀ t ∈ Set.Ioo 0 x,
        HasDerivAt (fun t : ℝ ↦ (1 + t) ^ p) (p * (1 + t) ^ (p - 1)) t := fun t ht ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      have hpow : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * (1 + t) ^ (p - 1)) (1 + t) :=
        Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))
      have hcomp : HasDerivAt ((fun u : ℝ ↦ u ^ p) ∘ fun t : ℝ ↦ 1 + t)
          ((p * (1 + t) ^ (p - 1)) * 1) t := hpow.comp t hlin
      rw [mul_one] at hcomp
      exact hcomp
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ (1 + t) ^ p)
      (fun t : ℝ ↦ p * (1 + t) ^ (p - 1)) hx_pos hcont hderiv
    simp only [add_zero, Real.one_rpow, sub_zero] at hslope
    have hpow_le : (1 + ξ) ^ (p - 1) ≤ 1 := by
      have hle := Real.rpow_le_rpow_of_exponent_le (by linarith [hξ.1] : 1 ≤ 1 + ξ)
        (by linarith : p - 1 ≤ 0)
      simpa using hle
    have hdiv_le : ((1 + x) ^ p - 1) / x ≤ p := by
      rw [← hslope]
      exact mul_le_of_le_one_right hp0.le hpow_le
    linarith [(div_le_iff₀ hx_pos).mp hdiv_le]

private lemma rpow_apply_zero_le_circleAverage {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖f 0‖ ^ p ≤ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
  calc ‖f 0‖ ^ p
      = Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 0 := by rw [Real.circleAverage_zero]
    _ = Complex.DiskHardySpace.radialMean p f 0 := radialMean_eq_circleAverage.symm
    _ ≤ Complex.DiskHardySpace.radialMean p f r :=
        Complex.DiskHardySpace.radialMean_mono hp hf le_rfl hr0 hr1
    _ = Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := radialMean_eq_circleAverage

private lemma circleAverage_pow_add_ge_left {p ε r : ℝ} {n : ℕ} (hp : 0 < p) (hn : 1 ≤ n)
    (hε : 0 ≤ ε) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ε ^ ((n : ℝ) * p) ≤ Real.circleAverage (fun z ↦ ‖z ^ n + (ε : ℂ) ^ n‖ ^ p) 0 r := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ n + (ε : ℂ) ^ n) (Metric.ball (0 : ℂ) 1) :=
    ((differentiable_pow n).add_const _).differentiableOn
  have h0 : ‖(0 : ℂ) ^ n + (ε : ℂ) ^ n‖ ^ p = ε ^ ((n : ℝ) * p) := by
    rw [zero_pow (by omega), zero_add, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε,
      ← Real.rpow_natCast ε n, ← Real.rpow_mul hε]
  exact h0 ▸ rpow_apply_zero_le_circleAverage hp hdiff hr0 hr1

private lemma circleAverage_pow_add_ge_right {p ε r : ℝ} {n : ℕ} (hp : 0 < p) (hn : 1 ≤ n)
    (hr0 : 0 < r) (hr1 : r < 1) :
    r ^ ((n : ℝ) * p) ≤ Real.circleAverage (fun z ↦ ‖z ^ n + (ε : ℂ) ^ n‖ ^ p) 0 r := by
  let g : ℂ → ℂ := fun z ↦ (r : ℂ) ^ n + ((ε / r : ℝ) : ℂ) ^ n * z ^ n
  have hdiff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    ((differentiable_const _).add
      ((differentiable_const _).mul (differentiable_pow n))).differentiableOn
  have h0 : ‖g 0‖ ^ p = r ^ ((n : ℝ) * p) := by
    have hn0 : n ≠ 0 := by omega
    dsimp only [g]
    rw [zero_pow hn0, mul_zero, add_zero, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, ← Real.rpow_natCast r n, ← Real.rpow_mul hr0.le]
  have hle := h0 ▸ rpow_apply_zero_le_circleAverage hp hdiff hr0.le hr1
  have havg : Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r =
      Real.circleAverage (fun z ↦ ‖z ^ n + (ε : ℂ) ^ n‖ ^ p) 0 r := by
    rw [Real.circleAverage_def, Real.circleAverage_def]
    congr 1
    have hsub : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖circleMap 0 r θ ^ n + (ε : ℂ) ^ n‖ ^ p =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖circleMap 0 r (2 * Real.pi - θ) ^ n + (ε : ℂ) ^ n‖ ^ p := by
      have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 2 * Real.pi)
        (fun θ ↦ ‖circleMap 0 r θ ^ n + (ε : ℂ) ^ n‖ ^ p) (2 * Real.pi)
      simpa only [sub_self, sub_zero] using h.symm
    rw [hsub]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [g]
    congr 1
    set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
    have hcm1 : circleMap 0 r θ = (r : ℂ) * u := by
      simp [circleMap, u]
    have hcm2 : circleMap 0 r (2 * Real.pi - θ) = (r : ℂ) * u⁻¹ := by
      have hexp : Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) = u⁻¹ := by
        rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, sub_mul,
          Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div]
      rw [circleMap, zero_add, hexp]
    have hmul : ((r : ℂ) ^ n + ((ε / r : ℝ) : ℂ) ^ n * (circleMap 0 r θ) ^ n) =
        ((circleMap 0 r (2 * Real.pi - θ)) ^ n + (ε : ℂ) ^ n) * u ^ n := by
      rw [hcm1, hcm2, mul_pow, mul_pow, inv_pow]
      have hεr : ((ε / r : ℝ) : ℂ) * (r : ℂ) = (ε : ℂ) := by
        rw [← Complex.ofReal_mul, div_mul_cancel₀ ε hr0.ne']
      calc (r : ℂ) ^ n + ((ε / r : ℝ) : ℂ) ^ n * ((r : ℂ) ^ n * u ^ n)
          = (r : ℂ) ^ n + (((ε / r : ℝ) : ℂ) * (r : ℂ)) ^ n * u ^ n := by
            rw [← mul_assoc, ← mul_pow]
        _ = (r : ℂ) ^ n * ((u ^ n)⁻¹ * u ^ n) + (ε : ℂ) ^ n * u ^ n := by
            rw [hεr, inv_mul_cancel₀ (pow_ne_zero n hu_ne), mul_one]
        _ = ((r : ℂ) ^ n * (u ^ n)⁻¹ + (ε : ℂ) ^ n) * u ^ n := by ring
    rw [hmul, norm_mul, norm_pow, hu_norm, one_pow, mul_one]
  exact havg ▸ hle

private lemma exists_pos_lt_liminf_radial {w : ℂ → ℝ}
    (hlim : (0 : EReal) < Filter.liminf (fun r : ℝ ↦ (w (r : ℂ) : EReal)) (𝓝[>] 0)) :
    ∃ δ > 0, ∃ s₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Ioo (0 : ℝ) s₀, δ < w (s : ℂ) := by
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ (δ : EReal) <
      Filter.liminf (fun r : ℝ ↦ (w (r : ℂ) : EReal)) (𝓝[>] 0) := by
    generalize hL : Filter.liminf (fun r : ℝ ↦ (w (r : ℂ) : EReal)) (𝓝[>] 0) = L at hlim ⊢
    induction L using EReal.rec with
    | bot => exact False.elim (not_lt_bot hlim)
    | coe x =>
      have hx : 0 < x := EReal.coe_lt_coe_iff.mp hlim
      exact ⟨x / 2, half_pos hx, EReal.coe_lt_coe_iff.mpr (half_lt_self hx)⟩
    | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
  obtain ⟨δ, hδ0, hδ_lt⟩ := hδ_ex
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, (δ : EReal) < (w (s : ℂ) : EReal) :=
    Filter.eventually_lt_of_lt_liminf hδ_lt
  obtain ⟨u, hu0, husub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨δ, hδ0, min u (1 / 2), ⟨lt_min hu0 (by norm_num),
    (min_le_right u (1 / 2)).trans_lt (by norm_num)⟩, fun s hs ↦ ?_⟩
  exact EReal.coe_lt_coe_iff.mp (husub ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)

private lemma integral_Ioo_sub_rpow_eq {δ ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∫ s in Set.Ioo (0 : ℝ) ε, 2 * s * δ * (ε ^ q - s ^ q) =
      δ * ε ^ (q + 2) * (q / (q + 2)) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε.le]
  have hcongr : ∫ s in (0 : ℝ)..ε, 2 * s * δ * (ε ^ q - s ^ q) =
      ∫ s in (0 : ℝ)..ε, ((2 * δ * ε ^ q) * s - (2 * δ) * s ^ (q + 1)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hε.le] at hs
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · simp [Real.zero_rpow (by linarith : q + 1 ≠ 0)]
    · have hpow : s * s ^ q = s ^ (q + 1) := by
        calc s * s ^ q = s ^ (1 : ℝ) * s ^ q := by rw [Real.rpow_one]
          _ = s ^ (1 + q) := (Real.rpow_add hs_pos _ _).symm
          _ = s ^ (q + 1) := by rw [add_comm]
      calc 2 * s * δ * (ε ^ q - s ^ q)
          = (2 * δ * ε ^ q) * s - (2 * δ) * (s * s ^ q) := by ring
        _ = (2 * δ * ε ^ q) * s - (2 * δ) * s ^ (q + 1) := by rw [hpow]
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ (2 * δ * ε ^ q) * s) volume 0 ε :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 ε
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ (2 * δ) * s ^ (q + 1)) volume 0 ε :=
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦
      Or.inr (by linarith))).intervalIntegrable 0 ε
  rw [hcongr, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_rpow (Or.inl (by linarith))]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Real.zero_rpow (by linarith : q + 1 + 1 ≠ 0)]
  have hadd2 : q + 1 + 1 = q + 2 := by ring
  have hpow2 : ε ^ q * ε ^ (2 : ℕ) = ε ^ (q + 2) := by
    calc ε ^ q * ε ^ (2 : ℕ) = ε ^ q * ε ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ = ε ^ (q + ((2 : ℕ) : ℝ)) := (Real.rpow_add hε _ _).symm
      _ = ε ^ (q + 2) := by norm_num
  rw [hadd2]
  calc (2 * δ * ε ^ q) * (ε ^ 2 / 2) - (2 * δ) * (ε ^ (q + 2) / (q + 2))
      = δ * (ε ^ q * ε ^ (2 : ℕ)) - 2 * δ * (ε ^ (q + 2) / (q + 2)) := by ring
    _ = δ * ε ^ (q + 2) - 2 * δ * (ε ^ (q + 2) / (q + 2)) := by rw [hpow2]
    _ = δ * ε ^ (q + 2) * (q / (q + 2)) := by
        have hq2 : q + 2 ≠ 0 := by linarith
        field_simp; ring

private lemma Ioo_split_ae_eq {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Set.Ioo (0 : ℝ) ε ∪ Set.Ioo ε 1 =ᵐ[volume] Set.Ioo (0 : ℝ) 1 := by
  have hsub : Set.Ioo (0 : ℝ) ε ∪ Set.Ioo ε 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.union_subset (Set.Ioo_subset_Ioo_right hε1) (Set.Ioo_subset_Ioo_left hε0)
  rw [← measure_symmDiff_eq_zero_iff, symmDiff_of_le hsub]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton ε)
  rcases hx with ⟨⟨hx0, hx1⟩, hnot⟩
  rw [Set.mem_union, not_or] at hnot
  simp only [Set.mem_Ioo, not_and, not_lt] at hnot
  exact le_antisymm (not_lt.mp fun hlt ↦ (hnot.2 hlt).not_gt hx1) (hnot.1 hx0)

private lemma integral_circleAverage_pow_add_sub_ge {p δ ε s₀ : ℝ} {w : ℂ → ℝ} {n : ℕ}
    (hp0 : 0 < p) (hn1 : 1 ≤ n) (hw : IsRadialWeight w) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεs₀ : ε < s₀) (hδ_lt : ∀ s ∈ Set.Ioo (0 : ℝ) s₀, δ < w (s : ℂ))
    (hint_A : IntegrableOn (fun r : ℝ ↦ 2 * r * w (r : ℂ) *
      Real.circleAverage (fun z ↦ ‖z ^ n + (ε : ℂ) ^ n‖ ^ p) 0 r) (Set.Ioo (0 : ℝ) 1) volume)
    (hint_C : IntegrableOn (fun r : ℝ ↦ 2 * r * w (r : ℂ) * r ^ ((n : ℝ) * p))
      (Set.Ioo (0 : ℝ) 1) volume) :
    δ * ε ^ ((n : ℝ) * p + 2) * ((n : ℝ) * p / ((n : ℝ) * p + 2)) ≤
      (∫ r in Set.Ioo (0 : ℝ) 1,
        2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖z ^ n + (ε : ℂ) ^ n‖ ^ p) 0 r) -
      (∫ r in Set.Ioo (0 : ℝ) 1, 2 * r * w (r : ℂ) * r ^ ((n : ℝ) * p)) := by
  have hq_pos : 0 < (n : ℝ) * p := mul_pos (Nat.cast_pos.mpr (by omega)) hp0
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) ε) (Set.Ioo ε 1) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ by linarith [hx.2, hy.1]
  have hsplit_ae := Ioo_split_ae_eq hε0.le hε1.le
  have hA_split :
      (∫ r in Set.Ioo (0 : ℝ) ε,
        2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖z ^ n + (ε : ℂ) ^ n‖ ^ p) 0 r) +
      (∫ r in Set.Ioo ε 1,
        2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖z ^ n + (ε : ℂ) ^ n‖ ^ p) 0 r) =
      ∫ r in Set.Ioo (0 : ℝ) 1,
        2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖z ^ n + (ε : ℂ) ^ n‖ ^ p) 0 r := by
    rw [← setIntegral_union hdisj measurableSet_Ioo
      (hint_A.mono_set (Set.Ioo_subset_Ioo_right hε1.le))
      (hint_A.mono_set (Set.Ioo_subset_Ioo_left hε0.le)), setIntegral_congr_set hsplit_ae]
  have hC_split :
      (∫ r in Set.Ioo (0 : ℝ) ε, 2 * r * w (r : ℂ) * r ^ ((n : ℝ) * p)) +
      (∫ r in Set.Ioo ε 1, 2 * r * w (r : ℂ) * r ^ ((n : ℝ) * p)) =
      ∫ r in Set.Ioo (0 : ℝ) 1, 2 * r * w (r : ℂ) * r ^ ((n : ℝ) * p) := by
    rw [← setIntegral_union hdisj measurableSet_Ioo
      (hint_C.mono_set (Set.Ioo_subset_Ioo_right hε1.le))
      (hint_C.mono_set (Set.Ioo_subset_Ioo_left hε0.le)), setIntegral_congr_set hsplit_ae]
  have hint_eps : IntegrableOn (fun r : ℝ ↦ 2 * r * w (r : ℂ) * ε ^ ((n : ℝ) * p))
      (Set.Ioo (0 : ℝ) ε) volume :=
    (hw.integrableOn_mul_radial.mono_set (Set.Ioo_subset_Ioo_right hε1.le)).mul_const _
  have hI_ge : ∫ r in Set.Ioo (0 : ℝ) ε, 2 * r * w (r : ℂ) * ε ^ ((n : ℝ) * p) ≤
      ∫ r in Set.Ioo (0 : ℝ) ε,
        2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖z ^ n + (ε : ℂ) ^ n‖ ^ p) 0 r := by
    refine setIntegral_mono_on hint_eps (hint_A.mono_set (Set.Ioo_subset_Ioo_right hε1.le))
      measurableSet_Ioo fun r hr ↦ ?_
    have hrball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact hr.2.trans hε1
    exact mul_le_mul_of_nonneg_left
      (circleAverage_pow_add_ge_left hp0 hn1 hε0.le hr.1.le (hr.2.trans hε1))
      (mul_nonneg (by linarith [hr.1]) (hw.isWeight.nonneg hrball))
  have hJ_ge : ∫ r in Set.Ioo ε 1, 2 * r * w (r : ℂ) * r ^ ((n : ℝ) * p) ≤
      ∫ r in Set.Ioo ε 1,
        2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖z ^ n + (ε : ℂ) ^ n‖ ^ p) 0 r := by
    refine setIntegral_mono_on (hint_C.mono_set (Set.Ioo_subset_Ioo_left hε0.le))
      (hint_A.mono_set (Set.Ioo_subset_Ioo_left hε0.le)) measurableSet_Ioo fun r hr ↦ ?_
    have hrball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (hε0.trans hr.1).le]
      exact hr.2
    exact mul_le_mul_of_nonneg_left
      (circleAverage_pow_add_ge_right hp0 hn1 (hε0.trans hr.1) hr.2)
      (mul_nonneg (by linarith [hε0, hr.1]) (hw.isWeight.nonneg hrball))
  have hsub_ge : ∫ r in Set.Ioo (0 : ℝ) ε,
      2 * r * w (r : ℂ) * (ε ^ ((n : ℝ) * p) - r ^ ((n : ℝ) * p)) ≤
      (∫ r in Set.Ioo (0 : ℝ) 1,
        2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖z ^ n + (ε : ℂ) ^ n‖ ^ p) 0 r) -
      (∫ r in Set.Ioo (0 : ℝ) 1, 2 * r * w (r : ℂ) * r ^ ((n : ℝ) * p)) := by
    have heq : ∫ r in Set.Ioo (0 : ℝ) ε,
        2 * r * w (r : ℂ) * (ε ^ ((n : ℝ) * p) - r ^ ((n : ℝ) * p)) =
        (∫ r in Set.Ioo (0 : ℝ) ε, 2 * r * w (r : ℂ) * ε ^ ((n : ℝ) * p)) -
        (∫ r in Set.Ioo (0 : ℝ) ε, 2 * r * w (r : ℂ) * r ^ ((n : ℝ) * p)) := by
      rw [← integral_sub hint_eps (hint_C.mono_set (Set.Ioo_subset_Ioo_right hε1.le))]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_; ring
    rw [heq]; linarith
  have hint_δ : IntegrableOn (fun s : ℝ ↦ 2 * s * δ * (ε ^ ((n : ℝ) * p) - s ^ ((n : ℝ) * p)))
      (Set.Ioo (0 : ℝ) ε) volume := by
    have hcont : ContinuousOn (fun s : ℝ ↦ 2 * s * δ * (ε ^ ((n : ℝ) * p) - s ^ ((n : ℝ) * p)))
        (Set.Icc 0 ε) :=
      (continuous_const.mul continuous_id |>.mul continuous_const).continuousOn.mul
        (continuousOn_const.sub (continuous_id.rpow_const fun _ ↦ Or.inr hq_pos.le).continuousOn)
    exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hδ_le : ∫ s in Set.Ioo (0 : ℝ) ε,
      2 * s * δ * (ε ^ ((n : ℝ) * p) - s ^ ((n : ℝ) * p)) ≤
      ∫ r in Set.Ioo (0 : ℝ) ε, 2 * r * w (r : ℂ) * (ε ^ ((n : ℝ) * p) - r ^ ((n : ℝ) * p)) := by
    refine setIntegral_mono_on hint_δ
      ((hint_eps.sub (hint_C.mono_set (Set.Ioo_subset_Ioo_right hε1.le))).congr_fun
        (fun r _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioo)
      measurableSet_Ioo fun s hs ↦ ?_
    have hw_gt : δ < w (s : ℂ) := hδ_lt s ⟨hs.1, hs.2.trans hεs₀⟩
    have hdiff_nn : 0 ≤ ε ^ ((n : ℝ) * p) - s ^ ((n : ℝ) * p) :=
      sub_nonneg.mpr (Real.rpow_le_rpow hs.1.le hs.2.le hq_pos.le)
    have h2s : 0 ≤ 2 * s := by linarith [hs.1]
    nlinarith [mul_nonneg h2s hdiff_nn]
  calc δ * ε ^ ((n : ℝ) * p + 2) * ((n : ℝ) * p / ((n : ℝ) * p + 2))
      = ∫ s in Set.Ioo (0 : ℝ) ε, 2 * s * δ * (ε ^ ((n : ℝ) * p) - s ^ ((n : ℝ) * p)) :=
        (integral_Ioo_sub_rpow_eq hε0 hq_pos).symm
    _ ≤ ∫ r in Set.Ioo (0 : ℝ) ε,
        2 * r * w (r : ℂ) * (ε ^ ((n : ℝ) * p) - r ^ ((n : ℝ) * p)) := hδ_le
    _ ≤ _ := hsub_ge

private lemma coeff_norm_pow_add_le {c ε : ℝ} {n : ℕ} (hc0 : 0 < c) (hε0 : 0 < ε) {z : ℂ}
    (hcz : c ≤ ‖z‖) : (c ^ n / (c ^ n + ε ^ n)) * ‖z ^ n + (ε : ℂ) ^ n‖ ≤ ‖z ^ n‖ := by
  have hden_pos : 0 < c ^ n + ε ^ n := by positivity
  have hcoeff_nn : 0 ≤ c ^ n / (c ^ n + ε ^ n) := div_nonneg (pow_nonneg hc0.le n) hden_pos.le
  have hpow_le : c ^ n ≤ ‖z‖ ^ n := pow_le_pow_left₀ hc0.le hcz n
  have htri : ‖z ^ n + (ε : ℂ) ^ n‖ ≤ ‖z‖ ^ n + ε ^ n := by
    calc ‖z ^ n + (ε : ℂ) ^ n‖ ≤ ‖z ^ n‖ + ‖(ε : ℂ) ^ n‖ := norm_add_le _ _
      _ = ‖z‖ ^ n + ε ^ n := by
          rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε0.le]
  have hnum : c ^ n * (‖z‖ ^ n + ε ^ n) ≤ (c ^ n + ε ^ n) * ‖z‖ ^ n := by
    have hmul : c ^ n * ε ^ n ≤ ‖z‖ ^ n * ε ^ n :=
      mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hε0.le n)
    linarith
  rw [norm_pow]
  calc (c ^ n / (c ^ n + ε ^ n)) * ‖z ^ n + (ε : ℂ) ^ n‖
      ≤ (c ^ n / (c ^ n + ε ^ n)) * (‖z‖ ^ n + ε ^ n) :=
        mul_le_mul_of_nonneg_left htri hcoeff_nn
    _ = (c ^ n * (‖z‖ ^ n + ε ^ n)) / (c ^ n + ε ^ n) := by ring
    _ ≤ ((c ^ n + ε ^ n) * ‖z‖ ^ n) / (c ^ n + ε ^ n) :=
        div_le_div_of_nonneg_right hnum hden_pos.le
    _ = ‖z‖ ^ n := mul_div_cancel_left₀ _ hden_pos.ne'

/-- Failure of the Korenblum domination principle for `0 < p < 1` whenever `w` is a radial
weight with `(0 : EReal) < Filter.liminf (fun r : ℝ ↦ (w (r : ℂ) : EReal)) (𝓝[>] 0)`. -/
theorem not_holdsKorenblumPrinciple_of_lt_one {p : ℝ} {w : ℂ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hw : IsRadialWeight w)
    (hlim : (0 : EReal) < Filter.liminf (fun r : ℝ ↦ (w (r : ℂ) : EReal)) (𝓝[>] 0)) :
    ¬ HoldsKorenblumPrinciple p w := by
  rintro ⟨c, hc⟩
  have hc0 : 0 < c := hc.1.1
  have hc1 : c < 1 := hc.1.2
  obtain ⟨δ, hδ0, s₀, hs₀, hδ_lt⟩ := exists_pos_lt_liminf_radial hlim
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (2 / (1 - p))
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hn_mul : 2 < (n : ℝ) * (1 - p) := (div_lt_iff₀ h1p).mp hn_gt
  have hn_pos : (0 : ℝ) < n := by nlinarith
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  have hq_pos : 0 < (n : ℝ) * p := mul_pos hn_pos hp0
  have : Fact (0 < p) := ⟨hp0⟩
  let g : WeightedBergmanSpace p w := WeightedBergmanSpace.monomial p w hw.isIntegrableWeight n
  have hg_circle : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r = r ^ ((n : ℝ) * p) := fun r hr ↦ by
    have hcongr : Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r =
        Real.circleAverage (fun _ ↦ r ^ ((n : ℝ) * p)) 0 r := by
      refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
      have hnorm : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hz
      have hball : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hnorm]; exact hr.2
      rw [WeightedBergmanSpace.monomial_apply_of_mem _ _ _ _ hball, norm_pow, hnorm,
        ← Real.rpow_natCast r n, ← Real.rpow_mul hr.1.le]
    rw [hcongr, Real.circleAverage_const]
  have hint_C : IntegrableOn (fun r : ℝ ↦ 2 * r * w (r : ℂ) * r ^ ((n : ℝ) * p))
      (Set.Ioo (0 : ℝ) 1) volume :=
    (WeightedBergmanSpace.integrableOn_radial_mul_circleAverage hw g).congr_fun
      (fun r hr ↦ by dsimp only; rw [hg_circle r hr]) measurableSet_Ioo
  let C : ℝ := ∫ r in Set.Ioo (0 : ℝ) 1, 2 * r * w (r : ℂ) * r ^ ((n : ℝ) * p)
  have hC_nonneg : 0 ≤ C := by
    refine setIntegral_nonneg measurableSet_Ioo fun r hr ↦ ?_
    have hrball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hr.1.le) (hw.isWeight.nonneg hrball))
      (Real.rpow_nonneg hr.1.le _)
  have hg_norm : WeightedBergmanSpace.weightedBergmanNorm g ^ p = C := by
    rw [WeightedBergmanSpace.weightedBergmanNorm_rpow_eq_polar hp0 hw g]
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [hg_circle r hr]
  let α : ℝ := (n : ℝ) * (1 - p) - 2
  have hα_pos : 0 < α := sub_pos.mpr hn_mul
  let B : ℝ := δ * ((n : ℝ) * p / ((n : ℝ) * p + 2))
  have hB_pos : 0 < B := mul_pos hδ0 (div_pos hq_pos (by linarith))
  have htend_rpow : Tendsto (fun ε : ℝ ↦ (p / c ^ n) * C * ε ^ α) (𝓝[>] 0) (𝓝 0) := by
    have hc_rpow : Continuous (fun ε : ℝ ↦ (p / c ^ n) * C * ε ^ α) :=
      continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα_pos.le)
    have h0 : (p / c ^ n) * C * (0 : ℝ) ^ α = 0 := by rw [Real.zero_rpow hα_pos.ne', mul_zero]
    simpa [h0] using (hc_rpow.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev_lt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (p / c ^ n) * C * ε ^ α < B :=
    (tendsto_order.mp htend_rpow).2 B hB_pos
  have hev_dom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) (min c s₀) :=
    Ioo_mem_nhdsGT (lt_min hc0 hs₀.1)
  obtain ⟨ε, hε_lt, hε_dom⟩ := (hev_lt.and hev_dom).exists
  have hε0 : 0 < ε := hε_dom.1
  have hεc : ε < c := hε_dom.2.trans_le (min_le_left _ _)
  have hεs₀ : ε < s₀ := hε_dom.2.trans_le (min_le_right _ _)
  have hε1 : ε < 1 := hεc.trans hc1
  let coeff : ℝ := c ^ n / (c ^ n + ε ^ n)
  have hden_pos : 0 < c ^ n + ε ^ n := by positivity
  have hcoeff_pos : 0 < coeff := div_pos (pow_pos hc0 n) hden_pos
  let f₀ : ℂ → ℂ := fun z ↦ (coeff : ℂ) * (z ^ n + (ε : ℂ) ^ n)
  have hf₀_diff : DifferentiableOn ℂ f₀ (Metric.ball (0 : ℂ) 1) :=
    ((differentiable_const _).mul ((differentiable_pow n).add_const _)).differentiableOn
  have hf₀_bd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f₀ z‖ ≤ coeff * (1 + ε ^ n) := fun z hz ↦ by
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ hcoeff_pos.le
    calc ‖z ^ n + (ε : ℂ) ^ n‖ ≤ ‖z ^ n‖ + ‖(ε : ℂ) ^ n‖ := norm_add_le _ _
      _ = ‖z‖ ^ n + ε ^ n := by
          rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε0.le]
      _ ≤ 1 + ε ^ n := by linarith [pow_le_one₀ (n := n) (norm_nonneg z) hz1]
  let f : WeightedBergmanSpace p w :=
    WeightedBergmanSpace.ofBounded p w hw.isIntegrableWeight f₀ hf₀_diff hf₀_bd
  have hdom : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ < 1 → ‖f z‖ ≤ ‖g z‖ := fun z hcz hz1 ↦ by
    have hball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz1
    rw [WeightedBergmanSpace.ofBounded_apply_of_mem _ _ _ _ _ _ hball,
      WeightedBergmanSpace.monomial_apply_of_mem _ _ _ _ hball]
    dsimp only [f₀]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff_pos.le]
    exact coeff_norm_pow_add_le hc0 hε0 hcz
  have hnorm_le : WeightedBergmanSpace.weightedBergmanNorm f ≤
      WeightedBergmanSpace.weightedBergmanNorm g := hc.2 f g hdom
  have hf_circle : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r =
        coeff ^ p * Real.circleAverage (fun z ↦ ‖z ^ n + (ε : ℂ) ^ n‖ ^ p) 0 r := fun r hr ↦ by
    have hcongr : Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r =
        Real.circleAverage (coeff ^ p • fun z ↦ ‖z ^ n + (ε : ℂ) ^ n‖ ^ p) 0 r := by
      refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
      have hnorm : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hz
      have hball : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hnorm]; exact hr.2
      rw [WeightedBergmanSpace.ofBounded_apply_of_mem _ _ _ _ _ _ hball]
      dsimp only [f₀, Pi.smul_apply]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff_pos.le,
        Real.mul_rpow hcoeff_pos.le (norm_nonneg _), smul_eq_mul]
    rw [hcongr, Real.circleAverage_smul, smul_eq_mul]
  have hκ_pos : 0 < coeff ^ p := Real.rpow_pos_of_pos hcoeff_pos p
  have hint_A : IntegrableOn
      (fun r : ℝ ↦ 2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖z ^ n + (ε : ℂ) ^ n‖ ^ p) 0 r)
      (Set.Ioo (0 : ℝ) 1) volume := by
    have h : IntegrableOn
        (fun r : ℝ ↦ (coeff ^ p)⁻¹ *
          (2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r))
        (Set.Ioo (0 : ℝ) 1) volume :=
      (WeightedBergmanSpace.integrableOn_radial_mul_circleAverage hw f).const_mul (coeff ^ p)⁻¹
    refine h.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [hf_circle r hr]
    field_simp [hκ_pos.ne']
  let A : ℝ := ∫ r in Set.Ioo (0 : ℝ) 1,
    2 * r * w (r : ℂ) * Real.circleAverage (fun z ↦ ‖z ^ n + (ε : ℂ) ^ n‖ ^ p) 0 r
  have hf_norm : WeightedBergmanSpace.weightedBergmanNorm f ^ p = coeff ^ p * A := by
    rw [WeightedBergmanSpace.weightedBergmanNorm_rpow_eq_polar hp0 hw f, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [hf_circle r hr]; ring
  have hlow : δ * ε ^ ((n : ℝ) * p + 2) * ((n : ℝ) * p / ((n : ℝ) * p + 2)) ≤ A - C :=
    integral_circleAverage_pow_add_sub_ge hp0 hn1 hw hε0 hε1 hεs₀ hδ_lt hint_A hint_C
  have hpow_eps : ε ^ ((n : ℝ) * p + 2) * ε ^ α = ε ^ (n : ℝ) := by
    rw [← Real.rpow_add hε0]
    congr 1; simp only [α]; ring
  have hupp : p * (ε / c) ^ n * C <
      δ * ε ^ ((n : ℝ) * p + 2) * ((n : ℝ) * p / ((n : ℝ) * p + 2)) := by
    have heps_pos : 0 < ε ^ ((n : ℝ) * p + 2) := Real.rpow_pos_of_pos hε0 _
    have hlhs : p * (ε / c) ^ n * C = ((p / c ^ n) * C * ε ^ α) * ε ^ ((n : ℝ) * p + 2) := by
      rw [div_pow, ← Real.rpow_natCast ε n, ← hpow_eps]
      ring
    rw [hlhs]
    calc ((p / c ^ n) * C * ε ^ α) * ε ^ ((n : ℝ) * p + 2)
        < B * ε ^ ((n : ℝ) * p + 2) := mul_lt_mul_of_pos_right hε_lt heps_pos
      _ = δ * ε ^ ((n : ℝ) * p + 2) * ((n : ℝ) * p / ((n : ℝ) * p + 2)) := by
          simp only [B]; ring
  have hbern : (coeff ^ p)⁻¹ ≤ 1 + p * (ε / c) ^ n := by
    have hinv : (coeff ^ p)⁻¹ = (1 + (ε / c) ^ n) ^ p := by
      rw [← Real.inv_rpow hcoeff_pos.le]
      congr 1
      simp only [coeff, inv_div, div_pow]
      field_simp [(pow_pos hc0 n).ne']
    rw [hinv]
    exact rpow_one_add_le_one_add_mul hp0 hp1 (pow_nonneg (div_nonneg hε0.le hc0.le) n)
  have hinv_C : (coeff ^ p)⁻¹ * C < A := by
    have hmul : (coeff ^ p)⁻¹ * C ≤ (1 + p * (ε / c) ^ n) * C :=
      mul_le_mul_of_nonneg_right hbern hC_nonneg
    linarith [hupp, hlow]
  have hnorm_lt : WeightedBergmanSpace.weightedBergmanNorm g ^ p <
      WeightedBergmanSpace.weightedBergmanNorm f ^ p := by
    rw [hg_norm, hf_norm]
    have h := mul_lt_mul_of_pos_left hinv_C hκ_pos
    rwa [mul_inv_cancel_left₀ hκ_pos.ne'] at h
  have hpow_le : WeightedBergmanSpace.weightedBergmanNorm f ^ p ≤
      WeightedBergmanSpace.weightedBergmanNorm g ^ p :=
    Real.rpow_le_rpow (WeightedBergmanSpace.weightedBergmanNorm_nonneg hw.isWeight f)
      hnorm_le hp0.le
  linarith

end SmallExponentFailure

/-! ### Indicator Radial Weight Counterexample -/

section IndicatorCounterexample

/-- The radial indicator weight vanishing on `Metric.ball (0 : ℂ) R` and equal to `1` for
`R ≤ ‖z‖`. -/
def indicatorRadialWeight (R : ℝ) (z : ℂ) : ℝ :=
  if R ≤ ‖z‖ then 1 else 0

/-- Definitional expansion of `Papers.arxiv_2307_14699.indicatorRadialWeight`. -/
theorem indicatorRadialWeight_def (R : ℝ) (z : ℂ) :
    indicatorRadialWeight R z = if R ≤ ‖z‖ then 1 else 0 := rfl

@[simp, grind =]
theorem indicatorRadialWeight_of_le {R : ℝ} {z : ℂ} (hz : R ≤ ‖z‖) :
    indicatorRadialWeight R z = 1 := by
  simp [indicatorRadialWeight_def, hz]

@[simp, grind =]
theorem indicatorRadialWeight_of_lt {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) :
    indicatorRadialWeight R z = 0 := by
  simp [indicatorRadialWeight_def, hz.not_ge]

private lemma indicatorRadialWeight_nonneg (R : ℝ) (z : ℂ) : 0 ≤ indicatorRadialWeight R z := by
  rw [indicatorRadialWeight_def]; split_ifs <;> norm_num

private lemma indicatorRadialWeight_le_one (R : ℝ) (z : ℂ) : indicatorRadialWeight R z ≤ 1 := by
  rw [indicatorRadialWeight_def]; split_ifs <;> norm_num

private lemma measurable_indicatorRadialWeight (R : ℝ) : Measurable (indicatorRadialWeight R) := by
  have hset : MeasurableSet {z : ℂ | R ≤ ‖z‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  change Measurable (fun z : ℂ ↦ if R ≤ ‖z‖ then (1 : ℝ) else 0)
  exact Measurable.ite hset measurable_const measurable_const

/-- For `0 ≤ R < 1`, `indicatorRadialWeight R` is a radial weight on the open unit disc. -/
theorem isRadialWeight_indicatorRadialWeight {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    IsRadialWeight (indicatorRadialWeight R) := by
  have hmeas : AEStronglyMeasurable (indicatorRadialWeight R) Complex.diskAreaMeasure :=
    (measurable_indicatorRadialWeight R).aestronglyMeasurable
  have hint : Integrable (indicatorRadialWeight R) Complex.diskAreaMeasure := by
    refine (integrable_const (1 : ℝ)).mono' hmeas (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (indicatorRadialWeight_nonneg R z)]
    exact indicatorRadialWeight_le_one R z
  have hlint_pos :
      0 < ∫⁻ z, ENNReal.ofReal (indicatorRadialWeight R z) ∂Complex.diskAreaMeasure := by
    let U : Set ℂ := Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) R
    have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
    have hU_ne : U.Nonempty := by
      refine ⟨(((R + 1) / 2 : ℝ) : ℂ), ?_, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
    have hU_vol : 0 < volume U := hU_open.measure_pos volume hU_ne
    have hU_area : 0 < Complex.diskAreaMeasure U := by
      rw [Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul,
        Measure.restrict_apply hU_open.measurableSet,
        Set.inter_eq_left.mpr Set.sdiff_subset]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne' hU_vol.ne'
    have hle : ∫⁻ z, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂Complex.diskAreaMeasure ≤
        ∫⁻ z, ENNReal.ofReal (indicatorRadialWeight R z) ∂Complex.diskAreaMeasure := by
      refine lintegral_mono fun z ↦ ?_
      by_cases hz : z ∈ U
      · have hzR : R ≤ ‖z‖ := (not_le.mp (mt mem_closedBall_zero_iff.mpr hz.2)).le
        rw [Set.indicator_of_mem hz, indicatorRadialWeight_of_le hzR, ENNReal.ofReal_one]
      · rw [Set.indicator_of_notMem hz]; exact bot_le
    rw [lintegral_indicator hU_open.measurableSet, setLIntegral_const, one_mul] at hle
    exact hU_area.trans_le hle
  refine ⟨⟨⟨hmeas, fun z _ ↦ indicatorRadialWeight_nonneg R z, hlint_pos⟩, hint⟩, fun z _ ↦ ?_⟩
  simp only [indicatorRadialWeight_def, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]

/-- For `0 < R`,
`Filter.liminf (fun r ↦ (indicatorRadialWeight R (r : ℂ) : EReal)) (𝓝[>] 0) = 0`. -/
theorem liminf_indicatorRadialWeight_eq_zero {R : ℝ} (hR : 0 < R) :
    Filter.liminf (fun r : ℝ ↦ (indicatorRadialWeight R (r : ℂ) : EReal)) (𝓝[>] 0) = 0 := by
  have hev : (fun r : ℝ ↦ (indicatorRadialWeight R (r : ℂ) : EReal)) =ᶠ[𝓝[>] 0]
      fun _ ↦ (0 : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have hlt : ‖(r : ℂ)‖ < R := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
    rw [indicatorRadialWeight_of_lt hlt, EReal.coe_zero]
  rw [Filter.liminf_congr hev, Filter.liminf_const]

/-- For every `p > 0` and `0 < R < 1`, `R` is an admissible radius for
`WeightedBergmanSpace p (indicatorRadialWeight R)`. -/
theorem isAdmissibleRadius_indicatorRadialWeight {p R : ℝ} (hp : 0 < p) (hR0 : 0 < R)
    (hR1 : R < 1) : IsAdmissibleRadius p (indicatorRadialWeight R) R := by
  have hw := isRadialWeight_indicatorRadialWeight hR0.le hR1
  refine ⟨⟨hR0, hR1⟩, fun f g hfg ↦ ?_⟩
  rw [WeightedBergmanSpace.weightedBergmanNorm_le_iff_integral_le hp hw.isWeight]
  refine integral_mono_ae f.integrable_rpow_mul g.integrable_rpow_mul ?_
  filter_upwards [Complex.ae_norm_lt_one_diskAreaMeasure] with z hz1
  by_cases hzR : R ≤ ‖z‖
  · rw [indicatorRadialWeight_of_le hzR, mul_one, mul_one]
    exact Real.rpow_le_rpow (norm_nonneg _) (hfg z hzR hz1) hp.le
  · have hzlt : ‖z‖ < R := not_le.mp hzR
    rw [indicatorRadialWeight_of_lt hzlt, mul_zero, mul_zero]

/-- For every `p > 0` and `0 < R < 1`, the Korenblum domination principle holds for
`WeightedBergmanSpace p (indicatorRadialWeight R)`. -/
theorem holdsKorenblumPrinciple_indicatorRadialWeight {p R : ℝ} (hp : 0 < p) (hR0 : 0 < R)
    (hR1 : R < 1) : HoldsKorenblumPrinciple p (indicatorRadialWeight R) :=
  ⟨R, isAdmissibleRadius_indicatorRadialWeight hp hR0 hR1⟩

end IndicatorCounterexample

end Papers.arxiv_2307_14699
