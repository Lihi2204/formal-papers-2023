/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Generalized Fourier
   quasicrystals and almost periodic sets", arXiv:2308.07585, https://arxiv.org/abs/2308.07585.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_07585/README.md.
-/

public import Papers.arxiv_2308_07585.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Spectral Symmetry, Slab Bounds, and Exponential Summability

Formalization of Hermitian spectral symmetry and exponential spectral series summability used in
Proposition 4 (`\label{P4}`, `main.tex:367-445`) and Theorem 2 (`\label{T2}`, `main.tex:451-523`)
from Section 3 of S. Yu. Favorov, *"Generalized Fourier quasicrystals and almost periodic sets"*
(`arXiv:2308.07585`):

1. **Hermitian symmetry (`IsPurePointTemperedFourier.conj_neg`, `b_zero_ofReal`)**:
   since the atomic counting measure `μ_A` is real-valued, its pure-point tempered Fourier
   transform `∑_{γ ∈ Γ} b_γ δ_γ` satisfies `b_{-γ} = conj b_γ` for all `γ ∈ ℝ`, and hence
   `b_0 ∈ ℝ`.
2. **Spectral slab bounds (`IsPurePointTemperedFourier.summable_norm_Ioo`,
   `IsPurePointTemperedFourier.exists_poly_Ioo_bound`, `summable_norm_b_inter_subset_Icc`,
   `summable_b_mul_exp_Ici`, `tsum_norm_b_mul_exp_Ici_le_of_ge`, `summable_norm_b_mul_exp_Ioi`)**:
   temperate growth of `|μ̂| = spectralTotalVariation Γ b` implies local summability and
   polynomial growth `∑_{γ ∈ Γ ∩ (-R, R)} ‖b_γ‖ ≤ C R^κ`, giving unit-slab decomposition
   bounds on `Γ ∩ [m, m + 1)` and absolute convergence of exponential spectral series on
   half-planes.
3. **Half-plane spectral series (`prop4_summable_upper`, `prop4_summable_lower`)**:
   summability of `∑_{γ ∈ Γ ∩ (0, ∞)} b_γ e^{2π i γ z}` for `z.im > 0` and
   `∑_{γ ∈ Γ ∩ (-∞, 0)} b_γ e^{2π i γ z}` for `z.im < 0`.

## Main declarations

* `Papers.arxiv_2308_07585.IsPurePointTemperedFourier.summable_norm_Ioo`,
  `Papers.arxiv_2308_07585.IsPurePointTemperedFourier.exists_poly_Ioo_bound`,
  `Papers.arxiv_2308_07585.IsPurePointTemperedFourier.conj_neg`,
  `Papers.arxiv_2308_07585.b_zero_ofReal`.
* `Papers.arxiv_2308_07585.summable_norm_b_inter_subset_Icc`,
  `Papers.arxiv_2308_07585.summable_norm_b_Ioo_zero_one`,
  `Papers.arxiv_2308_07585.summable_norm_b_Ioc_neg_one_zero`,
  `Papers.arxiv_2308_07585.summable_b_mul_exp_Ici`,
  `Papers.arxiv_2308_07585.tsum_norm_b_mul_exp_Ici_le_of_ge`,
  `Papers.arxiv_2308_07585.summable_norm_b_mul_exp_Ioi`.
* `Papers.arxiv_2308_07585.prop4_summable_upper`,
  `Papers.arxiv_2308_07585.prop4_summable_lower`.

## Source correspondence

* `main.tex` (`arXiv:2308.07585`, `\eqref{s1}`):
  Section 3 spectral slab bounds, Hermitian symmetry `b_{-γ} = conj b_γ`, and exponential series
  convergence.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology SchwartzMap FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2308_07585

/-! ### Section 1: Local Summability, Polynomial Growth, and Hermitian Symmetry -/

private lemma hasTemperateGrowth_spectralTotalVariation_summable {Γ : Set ℝ} {b : ℝ → ℂ}
    (htemp : (spectralTotalVariation Γ b).HasTemperateGrowth) :
    ∃ κ : ℕ, Summable fun γ : Γ ↦ ‖b γ.1‖ * (1 + |γ.1|) ^ (-(κ : ℝ)) := by
  obtain ⟨κ, hκ⟩ := htemp.exists_integrable
  rw [spectralTotalVariation_def] at hκ
  refine ⟨κ, hκ.summable_of_dirac.congr fun γ ↦ ?_⟩
  rw [ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]

public section

/-- Local total-variation summability of `‖b γ‖` on `Γ ∩ (-R, R)` deduced from temperate growth of
`spectralTotalVariation Γ b`. -/
theorem IsPurePointTemperedFourier.summable_norm_Ioo {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) (R : ℝ) :
    Summable fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo (-R) R} ↦ ‖b γ.1‖ := by
  obtain ⟨_, _, _, _, htemp, _⟩ := hft
  obtain ⟨κ, hsum⟩ := hasTemperateGrowth_spectralTotalVariation_summable htemp
  let emb : {γ : ℝ // γ ∈ Γ ∩ Ioo (-R) R} → Γ := fun γ ↦ ⟨γ.1, γ.2.1⟩
  have hinj : Function.Injective emb := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hsub : Summable fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo (-R) R} ↦
      ‖b γ.1‖ * (1 + |γ.1|) ^ (-(κ : ℝ)) := hsum.comp_injective hinj
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun γ ↦ ?_)
    (hsub.mul_left ((1 + max R 0) ^ κ))
  have h1pos : 0 < 1 + |γ.1| := by positivity
  have hγR : |γ.1| ≤ max R 0 := (abs_lt.2 γ.2.2).le.trans (le_max_left R 0)
  have hpow_le : (1 + |γ.1|) ^ κ ≤ (1 + max R 0) ^ κ := by gcongr
  have hpow_eq : (1 + |γ.1|) ^ κ * (1 + |γ.1|) ^ (-(κ : ℝ)) = 1 := by
    rw [← Real.rpow_natCast (1 + |γ.1|) κ, ← Real.rpow_add h1pos, add_neg_cancel, Real.rpow_zero]
  calc ‖b γ.1‖
      = ‖b γ.1‖ * ((1 + |γ.1|) ^ κ * (1 + |γ.1|) ^ (-(κ : ℝ))) := by rw [hpow_eq, mul_one]
    _ = (1 + |γ.1|) ^ κ * (‖b γ.1‖ * (1 + |γ.1|) ^ (-(κ : ℝ))) := by ring
    _ ≤ (1 + max R 0) ^ κ * (‖b γ.1‖ * (1 + |γ.1|) ^ (-(κ : ℝ))) := by gcongr

/-- Polynomial growth `∑' γ ∈ Γ ∩ (-R, R), ‖b γ‖ ≤ C * R ^ κ` for `R ≥ 1` deduced from
temperate growth of `spectralTotalVariation Γ b` (`main.tex:400`). -/
theorem IsPurePointTemperedFourier.exists_poly_Ioo_bound {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) :
    ∃ (κ : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ R : ℝ, 1 ≤ R →
        (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo (-R) R}, ‖b γ.1‖) ≤ C * R ^ κ := by
  have ⟨_, _, _, _, htemp, _⟩ := hft
  obtain ⟨κ, hsum⟩ := hasTemperateGrowth_spectralTotalVariation_summable htemp
  let I : ℝ := ∑' γ : Γ, ‖b γ.1‖ * (1 + |γ.1|) ^ (-(κ : ℝ))
  have hI0 : 0 ≤ I := tsum_nonneg fun _ ↦ by positivity
  refine ⟨κ, 2 ^ κ * I, by positivity, fun R hR ↦ ?_⟩
  let emb : {γ : ℝ // γ ∈ Γ ∩ Ioo (-R) R} → Γ := fun γ ↦ ⟨γ.1, γ.2.1⟩
  have hinj : Function.Injective emb := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hsub : Summable fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo (-R) R} ↦
      ‖b γ.1‖ * (1 + |γ.1|) ^ (-(κ : ℝ)) := hsum.comp_injective hinj
  have hpt : ∀ γ : {γ : ℝ // γ ∈ Γ ∩ Ioo (-R) R},
      ‖b γ.1‖ ≤ (2 ^ κ * R ^ κ) * (‖b γ.1‖ * (1 + |γ.1|) ^ (-(κ : ℝ))) := by
    intro γ
    have h1pos : 0 < 1 + |γ.1| := by positivity
    have hγR : |γ.1| < R := abs_lt.2 γ.2.2
    have h12 : 1 + |γ.1| ≤ 2 * R := by linarith
    have hpow_le : (1 + |γ.1|) ^ κ ≤ 2 ^ κ * R ^ κ := by
      calc (1 + |γ.1|) ^ κ ≤ (2 * R) ^ κ := by gcongr
        _ = 2 ^ κ * R ^ κ := mul_pow 2 R κ
    have hpow_eq : (1 + |γ.1|) ^ κ * (1 + |γ.1|) ^ (-(κ : ℝ)) = 1 := by
      rw [← Real.rpow_natCast (1 + |γ.1|) κ, ← Real.rpow_add h1pos, add_neg_cancel, Real.rpow_zero]
    calc ‖b γ.1‖
        = (1 + |γ.1|) ^ κ * (‖b γ.1‖ * (1 + |γ.1|) ^ (-(κ : ℝ))) := by
          rw [← mul_assoc, mul_comm ((1 + |γ.1|) ^ κ), mul_assoc, hpow_eq, mul_one]
      _ ≤ (2 ^ κ * R ^ κ) * (‖b γ.1‖ * (1 + |γ.1|) ^ (-(κ : ℝ))) := by gcongr
  calc (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo (-R) R}, ‖b γ.1‖)
      ≤ ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo (-R) R},
          (2 ^ κ * R ^ κ) * (‖b γ.1‖ * (1 + |γ.1|) ^ (-(κ : ℝ))) :=
        (hft.summable_norm_Ioo R).tsum_mono (hsub.mul_left _) hpt
    _ = (2 ^ κ * R ^ κ) *
          ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo (-R) R}, ‖b γ.1‖ * (1 + |γ.1|) ^ (-(κ : ℝ)) :=
        tsum_mul_left
    _ ≤ (2 ^ κ * R ^ κ) * I := by
        gcongr
        exact tsum_comp_le_tsum_of_inj hsum (fun _ ↦ by positivity) hinj
    _ = (2 ^ κ * I) * R ^ κ := by ring

/-- Hermitian symmetry `b (-γ₀) = starRingEnd ℂ (b γ₀)` for a pure-point tempered Fourier
transform `∑_{γ ∈ Γ} b_γ δ_γ` of the real-valued atomic counting measure `μ_A`. -/
theorem IsPurePointTemperedFourier.conj_neg {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) (γ₀ : ℝ) :
    b (-γ₀) = starRingEnd ℂ (b γ₀) := by
  classical
  have ⟨_, hμ, _, hsupp, _, hspec⟩ := hft
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let c : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ)
  have hc_pos : ∀ m : ℕ, 0 < c m := fun m ↦ by dsimp only [c]; positivity
  let fPlus : ℕ → ℝ → ℝ := fun m t ↦ χ (c m * (t - γ₀))
  have hfPlus_supp : ∀ m : ℕ, HasCompactSupport (fun t : ℝ ↦ (fPlus m t : ℂ)) := by
    intro m
    let h_aff : ℝ ≃ₜ ℝ :=
      (Homeomorph.addRight (-γ₀)).trans (Homeomorph.mulRight₀ (c m) (hc_pos m).ne')
    have hcomp : fPlus m = χ ∘ h_aff := by
      ext t
      change χ (c m * (t - γ₀)) = χ ((t + -γ₀) * c m)
      congr 1
      ring
    have hsupp0 : HasCompactSupport (fPlus m) := by
      rw [hcomp]
      exact χ.hasCompactSupport.comp_homeomorph h_aff
    exact hsupp0.comp_left Complex.ofReal_zero
  have hfPlus_smooth : ∀ m : ℕ, ContDiff ℝ ∞ (fun t : ℝ ↦ (fPlus m t : ℂ)) := by
    intro m
    refine Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp ?_)
    exact contDiff_const.mul (contDiff_id.sub contDiff_const)
  let ψPlus : ℕ → 𝓢(ℝ, ℂ) := fun m ↦ (hfPlus_supp m).toSchwartzMap (hfPlus_smooth m)
  have hfMinus_supp : ∀ m : ℕ, HasCompactSupport (fun t : ℝ ↦ (fPlus m (-t) : ℂ)) := fun m ↦
    (hfPlus_supp m).comp_homeomorph (Homeomorph.neg ℝ)
  have hfMinus_smooth : ∀ m : ℕ, ContDiff ℝ ∞ (fun t : ℝ ↦ (fPlus m (-t) : ℂ)) := fun m ↦
    (hfPlus_smooth m).comp contDiff_neg
  let ψMinus : ℕ → 𝓢(ℝ, ℂ) := fun m ↦ (hfMinus_supp m).toSchwartzMap (hfMinus_smooth m)
  have hfourier_conj : ∀ (m : ℕ) (x : ℝ),
      (𝓕 (ψMinus m)) x = starRingEnd ℂ ((𝓕 (ψPlus m)) x) := by
    intro m x
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', SchwartzMap.fourier_coe, Real.fourier_eq']
    have hcomp := Measure.integral_comp_mul_left
      (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ⟪t, x⟫) * Complex.I) • (ψMinus m) t)
      (-1 : ℝ)
    simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hcomp
    rw [← hcomp, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hm : (ψMinus m) (-t) = (fPlus m t : ℂ) := by
      change (fPlus m (-(-t)) : ℂ) = (fPlus m t : ℂ)
      rw [neg_neg]
    have hp : (ψPlus m) t = (fPlus m t : ℂ) := rfl
    rw [hm, hp]
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, map_neg, Complex.conj_I]
    congr 2
    push_cast
    ring
  have htsum_conj : ∀ m : ℕ,
      (∑' γ : Γ, b γ.1 * (ψMinus m) γ.1) =
        starRingEnd ℂ (∑' γ : Γ, b γ.1 * (ψPlus m) γ.1) := by
    intro m
    rw [← (hspec (ψMinus m)).2, ← (hspec (ψPlus m)).2,
      TemperedDistribution.fourier_apply, TemperedDistribution.fourier_apply,
      Measure.toTemperedDistribution_apply (μ := multisetMeasure a) (hμ := hμ),
      Measure.toTemperedDistribution_apply (μ := multisetMeasure a) (hμ := hμ),
      ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ hfourier_conj m x)
  let R : ℝ := |γ₀| + 2
  let bound : Γ → ℝ := fun γ ↦ if γ.1 ∈ Ioo (-R) R then ‖b γ.1‖ else 0
  have hbound_summ : Summable bound := by
    let s : Set Γ := {γ : Γ | γ.1 ∈ Ioo (-R) R}
    have heq_ind : bound = s.indicator (fun γ : Γ ↦ ‖b γ.1‖) := by
      ext γ
      simp [bound, s, Set.indicator_apply]
    rw [heq_ind]
    refine (summable_subtype_iff_indicator (f := fun γ : Γ ↦ ‖b γ.1‖) (s := s)).1 ?_
    let e : s ≃ {γ : ℝ // γ ∈ Γ ∩ Ioo (-R) R} :=
      { toFun := fun γ ↦ ⟨γ.1.1, γ.1.2, γ.2⟩
        invFun := fun γ ↦ ⟨⟨γ.1, γ.2.1⟩, γ.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (Equiv.summable_iff e).2 (hft.summable_norm_Ioo R)
  have hfPlus_norm_le : ∀ (m : ℕ) (t : ℝ), ‖(ψPlus m) t‖ ≤ 1 := fun m t ↦ by
    change ‖(fPlus m t : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg χ.nonneg]
    exact χ.le_one
  have hfPlus_zero_outside : ∀ (m : ℕ) {t : ℝ}, t ∉ Ioo (-R) R → (ψPlus m) t = 0 := by
    intro m t ht
    change (fPlus m t : ℂ) = 0
    have hR_le : R ≤ |t| := by
      simp only [mem_Ioo, not_and_or, not_lt] at ht
      rcases ht with hlt | hgt
      · exact le_abs.2 (Or.inr (by linarith))
      · exact hgt.trans (le_abs_self t)
    have h1_le : (1 : ℝ) ≤ |c m * (t - γ₀)| := by
      have htri : |t| - |γ₀| ≤ |t - γ₀| := abs_sub_abs_le_abs_sub t γ₀
      have h2_le : 2 ≤ |t - γ₀| := by dsimp only [R] at hR_le; linarith
      have hc1 : (1 : ℝ) ≤ c m := by dsimp only [c]; push_cast; linarith
      rw [abs_mul, abs_of_pos (hc_pos m)]
      nlinarith
    have hzero : fPlus m t = 0 := χ.zero_of_le_dist (by simpa [Real.dist_eq] using h1_le)
    simp [hzero]
  have hfPlus_tendsto : ∀ t : ℝ,
      Tendsto (fun m : ℕ ↦ (ψPlus m) t) atTop (𝓝 (if t = γ₀ then (1 : ℂ) else 0)) := by
    intro t
    by_cases ht : t = γ₀
    · subst ht
      simp only [↓reduceIte]
      refine tendsto_const_nhds.congr fun m ↦ ?_
      change (1 : ℂ) = (χ (c m * (t - t)) : ℂ)
      rw [sub_self, mul_zero, χ.one_of_mem_closedBall (by simp [χ]), Complex.ofReal_one]
    · simp only [ht, ↓reduceIte]
      have hpos : 0 < |t - γ₀| := abs_pos.2 (sub_ne_zero.2 ht)
      obtain ⟨N, hN⟩ := exists_nat_gt |t - γ₀|⁻¹
      refine tendsto_const_nhds.congr' ?_
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨N, fun m hm ↦ ?_⟩
      change (0 : ℂ) = (χ (c m * (t - γ₀)) : ℂ)
      have hcm : |t - γ₀|⁻¹ < c m := by
        dsimp only [c]
        have h1 : (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm.trans (Nat.le_succ m)
        exact hN.trans_le h1
      have h1_le : χ.rOut ≤ dist (c m * (t - γ₀)) 0 := by
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (hc_pos m)]
        have hmul := (mul_lt_mul_iff_right₀ hpos).2 hcm
        rw [mul_inv_cancel₀ hpos.ne'] at hmul
        have hrout : χ.rOut = 1 := rfl
        nlinarith
      rw [χ.zero_of_le_dist h1_le, Complex.ofReal_zero]
  have htsum_point : ∀ t : ℝ, (∑' γ : Γ, if γ.1 = t then b t else (0 : ℂ)) = b t := by
    intro t
    by_cases ht : t ∈ Γ
    · have hid : (fun γ : Γ ↦ if γ.1 = t then b t else (0 : ℂ)) =
          fun γ : Γ ↦ if γ = ⟨t, ht⟩ then b t else 0 := by
        ext γ
        simp [Subtype.ext_iff]
      rw [hid, tsum_ite_eq]
    · have hb0 : b t = 0 := by by_contra hne; exact ht (hsupp hne)
      simp [hb0]
  have hlim_plus : Tendsto (fun m : ℕ ↦ ∑' γ : Γ, b γ.1 * (ψPlus m) γ.1) atTop (𝓝 (b γ₀)) := by
    rw [← htsum_point γ₀]
    refine tendsto_tsum_of_dominated_convergence hbound_summ (fun γ ↦ ?_) ?_
    · have hlim := (hfPlus_tendsto γ.1).const_mul (b γ.1)
      have heq : b γ.1 * (if γ.1 = γ₀ then (1 : ℂ) else 0) =
          if γ.1 = γ₀ then b γ₀ else 0 := by
        split_ifs with h <;> simp [h]
      rwa [heq] at hlim
    · refine Eventually.of_forall fun m γ ↦ ?_
      dsimp only [bound]
      by_cases hmem : γ.1 ∈ Ioo (-R) R
      · simp only [hmem, ↓reduceIte, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hfPlus_norm_le m γ.1)
      · simp only [hmem, ↓reduceIte]
        rw [hfPlus_zero_outside m hmem, mul_zero, norm_zero]
  have hlim_minus :
      Tendsto (fun m : ℕ ↦ ∑' γ : Γ, b γ.1 * (ψMinus m) γ.1) atTop (𝓝 (b (-γ₀))) := by
    rw [← htsum_point (-γ₀)]
    refine tendsto_tsum_of_dominated_convergence hbound_summ (fun γ ↦ ?_) ?_
    · have hlim := (hfPlus_tendsto (-γ.1)).const_mul (b γ.1)
      have hm_eq : (fun m : ℕ ↦ b γ.1 * (ψMinus m) γ.1) =
          fun m : ℕ ↦ b γ.1 * (ψPlus m) (-γ.1) := by
        ext m; rfl
      have heq : b γ.1 * (if -γ.1 = γ₀ then (1 : ℂ) else 0) =
          if γ.1 = -γ₀ then b (-γ₀) else 0 := by
        simp only [neg_eq_iff_eq_neg]
        split_ifs with h <;> simp [h]
      rw [hm_eq, ← heq]
      exact hlim
    · refine Eventually.of_forall fun m γ ↦ ?_
      have hm_val : (ψMinus m) γ.1 = (ψPlus m) (-γ.1) := rfl
      rw [hm_val]
      dsimp only [bound]
      by_cases hmem : γ.1 ∈ Ioo (-R) R
      · simp only [hmem, ↓reduceIte, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hfPlus_norm_le m (-γ.1))
      · have hneg_mem : -γ.1 ∉ Ioo (-R) R := by
          intro h
          apply hmem
          exact ⟨by linarith [h.2], by linarith [h.1]⟩
        simp only [hmem, ↓reduceIte]
        rw [hfPlus_zero_outside m hneg_mem, mul_zero, norm_zero]
  have hlim_conj :
      Tendsto (fun m : ℕ ↦ starRingEnd ℂ (∑' γ : Γ, b γ.1 * (ψPlus m) γ.1))
        atTop (𝓝 (starRingEnd ℂ (b γ₀))) :=
    Complex.conjCLE.continuous.continuousAt.tendsto.comp hlim_plus
  exact tendsto_nhds_unique hlim_minus (hlim_conj.congr fun m ↦ (htsum_conj m).symm)

end

/-! ### Section 2: Spectral Slab Bounds and Exponential Series Summability -/

private lemma b_zero_im {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) : (b 0).im = 0 := by
  have h0 := hft.conj_neg 0
  rw [neg_zero] at h0
  have him := congrArg Complex.im h0
  simp only [Complex.conj_im] at him
  linarith

public section

/-- By Hermitian symmetry `b(-γ) = conj (b γ)`, the zero-frequency coefficient `b 0` is real. -/
lemma b_zero_ofReal {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) : b 0 = ((b 0).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [b_zero_im hft]

/-- Local summability of `‖b γ‖` on `Γ ∩ S` for any bounded set `S ⊆ [u, v]`. -/
lemma summable_norm_b_inter_subset_Icc {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) {S : Set ℝ} {u v : ℝ} (hS : S ⊆ Icc u v) :
    Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ S} ↦ ‖b γ.1‖) := by
  let R : ℝ := max (max |u| |v|) 1 + 1
  have hsub : S ⊆ Ioo (-R) R := by
    intro x hx
    have hxu : u ≤ x := (hS hx).1
    have hxv : x ≤ v := (hS hx).2
    have hu_le : |u| < R := by
      have : |u| ≤ max |u| |v| := le_max_left _ _
      have : max |u| |v| ≤ max (max |u| |v|) 1 := le_max_left _ _
      dsimp only [R]; linarith
    have hv_le : |v| < R := by
      have : |v| ≤ max |u| |v| := le_max_right _ _
      have : max |u| |v| ≤ max (max |u| |v|) 1 := le_max_left _ _
      dsimp only [R]; linarith
    exact ⟨by linarith [(abs_lt.1 hu_le).1], by linarith [(abs_lt.1 hv_le).2]⟩
  let emb : {γ : ℝ // γ ∈ Γ ∩ S} → {γ : ℝ // γ ∈ Γ ∩ Ioo (-R) R} :=
    fun γ ↦ ⟨γ.1, γ.2.1, hsub γ.2.2⟩
  have hinj : Function.Injective emb := fun γ₁ γ₂ h ↦
    Subtype.ext (congrArg (fun x : {γ : ℝ // γ ∈ Γ ∩ Ioo (-R) R} ↦ x.1) h)
  exact (hft.summable_norm_Ioo R).comp_injective hinj

/-- Summability of `‖b γ‖` over the small positive frequencies `Γ ∩ (0, 1)`. -/
lemma summable_norm_b_Ioo_zero_one {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) :
    Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ↦ ‖b γ.1‖) :=
  summable_norm_b_inter_subset_Icc hft Ioo_subset_Icc_self

/-- Summability of `‖b γ‖` over the small nonpositive frequencies `Γ ∩ (-1, 0]`. -/
lemma summable_norm_b_Ioc_neg_one_zero {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) :
    Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioc (-1) 0} ↦ ‖b γ.1‖) :=
  summable_norm_b_inter_subset_Icc hft Ioc_subset_Icc_self

end

private lemma exists_poly_slab_bound {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) :
    ∃ (κ : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ m : ℕ, 1 ≤ m →
        (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ico (m : ℝ) ((m + 1 : ℕ) : ℝ)}, ‖b γ.1‖) ≤
          C * ((m + 2 : ℕ) : ℝ) ^ κ := by
  obtain ⟨κ, C, hC, hpoly⟩ := hft.exists_poly_Ioo_bound
  refine ⟨κ, C, hC, fun m _ ↦ ?_⟩
  let R : ℝ := ((m + 2 : ℕ) : ℝ)
  have hR1 : 1 ≤ R := by
    dsimp only [R]; push_cast; linarith
  have hsub : Ico (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Ioo (-R) R := by
    intro x hx
    dsimp only [R]
    push_cast at hx ⊢
    exact ⟨by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m], by linarith [hx.2]⟩
  let emb : {γ : ℝ // γ ∈ Γ ∩ Ico (m : ℝ) ((m + 1 : ℕ) : ℝ)} →
      {γ : ℝ // γ ∈ Γ ∩ Ioo (-R) R} :=
    fun γ ↦ ⟨γ.1, γ.2.1, hsub γ.2.2⟩
  have hinj : Function.Injective emb := fun γ₁ γ₂ h ↦
    Subtype.ext (congrArg (fun x : {γ : ℝ // γ ∈ Γ ∩ Ioo (-R) R} ↦ x.1) h)
  calc (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ico (m : ℝ) ((m + 1 : ℕ) : ℝ)}, ‖b γ.1‖)
      ≤ ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo (-R) R}, ‖b γ.1‖ :=
        tsum_comp_le_tsum_of_inj (hft.summable_norm_Ioo R) (fun _ ↦ norm_nonneg _) hinj
    _ ≤ C * R ^ κ := hpoly R hR1

private lemma summable_slab_majorant (κ : ℕ) {C α : ℝ} (hα : 0 < α) :
    Summable (fun m : ℕ ↦ C * ((m + 2 : ℕ) : ℝ) ^ κ * (Real.exp (-2 * Real.pi * α)) ^ m) := by
  let q : ℝ := Real.exp (-2 * Real.pi * α)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have hbase : Summable (fun m : ℕ ↦ (m : ℝ) ^ κ * q ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one κ (by rwa [Real.norm_of_nonneg hq0.le])
  have hshift : Summable (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ κ * q ^ (m + 2)) :=
    (summable_nat_add_iff 2).2 hbase
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0.ne'
  refine (hshift.mul_left (C / q ^ 2)).congr fun m ↦ ?_
  have hpow : q ^ (m + 2) = q ^ m * q ^ 2 := pow_add q m 2
  rw [hpow]
  dsimp only [q]
  field_simp [hq2]

public section

/-- Summability of `‖b γ‖ * exp (-2π γ y)` over `Γ ∩ [N, ∞)` for `y > 0` and `N ≥ 1`. -/
lemma summable_b_mul_exp_Ici {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) {y : ℝ} (hy : 0 < y) (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ici (N : ℝ)} ↦
      ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) := by
  obtain ⟨κ, C, hC, hslab⟩ := exists_poly_slab_bound hft
  let S (k : ℕ) := {γ : ℝ // γ ∈ Γ ∩ Ico ((k + N : ℕ) : ℝ) ((k + N + 1 : ℕ) : ℝ)}
  let equivSigma : {γ : ℝ // γ ∈ Γ ∩ Ici (N : ℝ)} ≃ Σ k : ℕ, S k :=
    { toFun := fun γ ↦
        have hγ0 : 0 ≤ γ.1 := (Nat.cast_nonneg N).trans γ.2.2
        have hN_le : N ≤ ⌊γ.1⌋₊ := (Nat.le_floor_iff hγ0).2 γ.2.2
        ⟨⌊γ.1⌋₊ - N, γ.1, γ.2.1, by
          have hkN : ((⌊γ.1⌋₊ - N + N : ℕ) : ℝ) = (⌊γ.1⌋₊ : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel hN_le
          have hkN1 : ((⌊γ.1⌋₊ - N + N + 1 : ℕ) : ℝ) = (⌊γ.1⌋₊ : ℝ) + 1 := by
            push_cast [hkN]; ring
          exact ⟨hkN ▸ Nat.floor_le hγ0, hkN1 ▸ Nat.lt_floor_add_one γ.1⟩⟩
      invFun := fun p ↦ ⟨p.2.1, p.2.2.1, by
        have hN_le : (N : ℝ) ≤ ((p.1 + N : ℕ) : ℝ) := Nat.cast_le.2 (Nat.le_add_left N p.1)
        exact hN_le.trans p.2.2.2.1⟩
      left_inv := fun γ ↦ Subtype.ext rfl
      right_inv := fun p ↦ by
        rcases p with ⟨k, γ, hγΓ, hγIco⟩
        have hγ0 : 0 ≤ γ := (Nat.cast_nonneg (k + N)).trans hγIco.1
        have hfl : ⌊γ⌋₊ = k + N := (Nat.floor_eq_iff hγ0).2
          ⟨by have h1 := hγIco.1; push_cast at h1 ⊢; linarith,
           by have h2 := hγIco.2; push_cast at h2 ⊢; linarith⟩
        have hk : ⌊γ⌋₊ - N = k := by omega
        subst hk
        rfl }
  rw [← equivSigma.symm.summable_iff]
  refine (summable_sigma_of_nonneg fun p ↦
    mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).2 ⟨fun k ↦ ?_, ?_⟩
  · have hsum0 : Summable (fun γ : S k ↦ ‖b γ.1‖) :=
      summable_norm_b_inter_subset_Icc hft Ico_subset_Icc_self
    have hsum_k : Summable (fun γ : S k ↦ ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
        (fun γ ↦ ?_) (hsum0.mul_right (Real.exp (-2 * Real.pi * ((k + N : ℕ) : ℝ) * y)))
      have h1 : ((k + N : ℕ) : ℝ) * y ≤ γ.1 * y := mul_le_mul_of_nonneg_right γ.2.2.1 hy.le
      have hle : -2 * Real.pi * γ.1 * y ≤ -2 * Real.pi * ((k + N : ℕ) : ℝ) * y := by
        nlinarith [Real.pi_pos]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) (norm_nonneg _)
    exact hsum_k
  · refine Summable.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (fun k ↦ ?_)
      ((summable_nat_add_iff N).2 (summable_slab_majorant κ (C := C) hy))
    have hsum0 : Summable (fun γ : S k ↦ ‖b γ.1‖) :=
      summable_norm_b_inter_subset_Icc hft Ico_subset_Icc_self
    have hsum_k : Summable (fun γ : S k ↦ ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
        (fun γ ↦ ?_) (hsum0.mul_right (Real.exp (-2 * Real.pi * ((k + N : ℕ) : ℝ) * y)))
      have h1 : ((k + N : ℕ) : ℝ) * y ≤ γ.1 * y := mul_le_mul_of_nonneg_right γ.2.2.1 hy.le
      have hle : -2 * Real.pi * γ.1 * y ≤ -2 * Real.pi * ((k + N : ℕ) : ℝ) * y := by
        nlinarith [Real.pi_pos]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) (norm_nonneg _)
    calc (∑' γ : S k, ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y))
        ≤ ∑' γ : S k, ‖b γ.1‖ * Real.exp (-2 * Real.pi * ((k + N : ℕ) : ℝ) * y) := by
          refine hsum_k.tsum_mono
            (hsum0.mul_right (Real.exp (-2 * Real.pi * ((k + N : ℕ) : ℝ) * y))) fun γ ↦ ?_
          have h1 : ((k + N : ℕ) : ℝ) * y ≤ γ.1 * y := mul_le_mul_of_nonneg_right γ.2.2.1 hy.le
          have hle : -2 * Real.pi * γ.1 * y ≤ -2 * Real.pi * ((k + N : ℕ) : ℝ) * y := by
            nlinarith [Real.pi_pos]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) (norm_nonneg _)
      _ = (∑' γ : S k, ‖b γ.1‖) * Real.exp (-2 * Real.pi * ((k + N : ℕ) : ℝ) * y) :=
          tsum_mul_right
      _ ≤ (C * ((k + N + 2 : ℕ) : ℝ) ^ κ) * (Real.exp (-2 * Real.pi * y)) ^ (k + N) := by
          have hexp_eq : Real.exp (-2 * Real.pi * ((k + N : ℕ) : ℝ) * y) =
              (Real.exp (-2 * Real.pi * y)) ^ (k + N) := by
            rw [← Real.exp_nat_mul]
            congr 1; ring
          rw [hexp_eq]
          exact mul_le_mul_of_nonneg_right (hslab (k + N) (by omega)) (by positivity)

/-- Uniform upper bound on `∑'_{γ ∈ Γ ∩ [1, ∞)} ‖b γ‖ * exp (-2π γ y)` for `y ≥ α > 0`. -/
lemma tsum_norm_b_mul_exp_Ici_le_of_ge {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) {α : ℝ} (hα : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, α ≤ y →
      (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)},
        ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) ≤ B := by
  refine ⟨∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)},
      ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * α),
    tsum_nonneg fun _ ↦ by positivity, fun y hy ↦ ?_⟩
  have hsumα : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)} ↦
      ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * α)) := by
    have h := summable_b_mul_exp_Ici hft hα 1 le_rfl
    rwa [Nat.cast_one] at h
  have hsumy : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)} ↦
      ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) := by
    have h := summable_b_mul_exp_Ici hft (hα.trans_le hy) 1 le_rfl
    rwa [Nat.cast_one] at h
  refine hsumy.tsum_mono hsumα fun γ ↦ ?_
  have hγpos : 0 ≤ γ.1 := zero_le_one.trans γ.2.2
  have hγy : γ.1 * α ≤ γ.1 * y := mul_le_mul_of_nonneg_left hy hγpos
  have hle : -2 * Real.pi * γ.1 * y ≤ -2 * Real.pi * γ.1 * α := by
    nlinarith [Real.pi_pos]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) (norm_nonneg _)

/-- Partition equivalence splitting `Γ ∩ (0, ∞)` into `Γ ∩ (0, 1)` and `Γ ∩ [1, ∞)`. -/
noncomputable def equivIoiSplit (Γ : Set ℝ) :
    {γ : ℝ // γ ∈ Γ ∩ Ioi 0} ≃
      {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ⊕ {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)} where
  toFun γ :=
    if h1 : γ.1 < 1 then Sum.inl ⟨γ.1, γ.2.1, γ.2.2, h1⟩
    else Sum.inr ⟨γ.1, γ.2.1, not_lt.1 h1⟩
  invFun s := match s with
    | Sum.inl γ => ⟨γ.1, ⟨γ.2.1, γ.2.2.1⟩⟩
    | Sum.inr γ => ⟨γ.1, ⟨γ.2.1, zero_lt_one.trans_le γ.2.2⟩⟩
  left_inv γ := by by_cases h1 : γ.1 < 1 <;> simp [h1]
  right_inv s := by
    rcases s with γ | γ
    · simp [γ.2.2.2]
    · have hnot : ¬ γ.1 < 1 := not_lt.2 γ.2.2
      simp [hnot]

/-- Partition equivalence splitting `Γ ∩ (-∞, 0)` into `Γ ∩ (-1, 0)` and `Γ ∩ (-∞, -1]`. -/
noncomputable def equivIioSplit (Γ : Set ℝ) :
    {γ : ℝ // γ ∈ Γ ∩ Iio 0} ≃
      {γ : ℝ // γ ∈ Γ ∩ Ioo (-1) 0} ⊕ {γ : ℝ // γ ∈ Γ ∩ Iic (-1 : ℝ)} where
  toFun γ :=
    if h1 : -1 < γ.1 then Sum.inl ⟨γ.1, γ.2.1, h1, γ.2.2⟩
    else Sum.inr ⟨γ.1, γ.2.1, not_lt.1 h1⟩
  invFun s := match s with
    | Sum.inl γ => ⟨γ.1, ⟨γ.2.1, γ.2.2.2⟩⟩
    | Sum.inr γ => ⟨γ.1, ⟨γ.2.1, lt_of_le_of_lt γ.2.2 (by norm_num)⟩⟩
  left_inv γ := by by_cases h1 : -1 < γ.1 <;> simp [h1]
  right_inv s := by
    rcases s with γ | γ
    · simp [γ.2.2.1]
    · have hnot : ¬ -1 < γ.1 := not_lt.2 γ.2.2
      simp [hnot]

/-- Reflection identity reindexing a `ℂ`-valued sum over `Γ ∩ (-1, 0)` to `Γ ∩ (0, 1)`. -/
lemma tsum_neg_Ioo_eq {Γ : Set ℝ} {g : ℝ → ℂ}
    (hg1 : ∀ x : ℝ, x ∉ Γ → g x = 0) (hg2 : ∀ x : ℝ, x ∉ Γ → g (-x) = 0) :
    (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo (-1) 0}, g γ.1) =
      ∑' η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, g (-η.1) := by
  let e₁ : {γ : {γ : ℝ // γ ∈ Ioo (-1) 0} // γ.1 ∈ Γ} ≃ {γ : ℝ // γ ∈ Γ ∩ Ioo (-1) 0} :=
    { toFun := fun γ ↦ ⟨γ.1.1, γ.2, γ.1.2⟩
      invFun := fun γ ↦ ⟨⟨γ.1, γ.2.2⟩, γ.2.1⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  let e₂ : {η : {η : ℝ // η ∈ Ioo 0 1} // η.1 ∈ Γ} ≃ {η : ℝ // η ∈ Γ ∩ Ioo 0 1} :=
    { toFun := fun η ↦ ⟨η.1.1, η.2, η.1.2⟩
      invFun := fun η ↦ ⟨⟨η.1, η.2.2⟩, η.2.1⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  let eNeg : {γ : ℝ // γ ∈ Ioo (-1) 0} ≃ {η : ℝ // η ∈ Ioo 0 1} :=
    { toFun := fun γ ↦ ⟨-γ.1, by linarith [γ.2.2], by linarith [γ.2.1]⟩
      invFun := fun η ↦ ⟨-η.1, by linarith [η.2.2], by linarith [η.2.1]⟩
      left_inv := fun γ ↦ Subtype.ext (neg_neg γ.1)
      right_inv := fun η ↦ Subtype.ext (neg_neg η.1) }
  have h1 : (∑' c : {γ : {γ : ℝ // γ ∈ Ioo (-1) 0} // γ.1 ∈ Γ}, g (e₁ c).1) =
      ∑' γ : {γ : ℝ // γ ∈ Ioo (-1) 0}, g γ.1 :=
    tsum_subtype_eq_of_support_subset (s := {γ : {γ : ℝ // γ ∈ Ioo (-1) 0} | γ.1 ∈ Γ})
      (fun γ hnot ↦ by by_contra hmem; exact hnot (hg1 γ.1 hmem))
  have h2 : (∑' c : {η : {η : ℝ // η ∈ Ioo 0 1} // η.1 ∈ Γ}, g (-(e₂ c).1)) =
      ∑' η : {η : ℝ // η ∈ Ioo 0 1}, g (-η.1) :=
    tsum_subtype_eq_of_support_subset (s := {η : {η : ℝ // η ∈ Ioo 0 1} | η.1 ∈ Γ})
      (fun η hnot ↦ by by_contra hmem; exact hnot (hg2 η.1 hmem))
  have hneg : (∑' γ : {γ : ℝ // γ ∈ Ioo (-1) 0}, g γ.1) =
      ∑' γ : {γ : ℝ // γ ∈ Ioo (-1) 0}, g (-(eNeg γ).1) :=
    tsum_congr fun γ ↦ by simp [eNeg]
  rw [← e₁.tsum_eq, h1, hneg,
    eNeg.tsum_eq (f := fun η : {η : ℝ // η ∈ Ioo 0 1} ↦ g (-η.1)), ← e₂.tsum_eq, h2]

/-- Reflection identity reindexing an `ℝ`-valued sum over `Γ ∩ (-∞, -1]` to `Γ ∩ [1, ∞)`. -/
lemma tsum_neg_Iic_eq {Γ : Set ℝ} {w : ℝ → ℝ}
    (hw1 : ∀ x : ℝ, x ∉ Γ → w x = 0) (hw2 : ∀ x : ℝ, x ∉ Γ → w (-x) = 0) :
    (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Iic (-1 : ℝ)}, w γ.1) =
      ∑' η : {η : ℝ // η ∈ Γ ∩ Ici (1 : ℝ)}, w (-η.1) := by
  let e₁ : {γ : {γ : ℝ // γ ∈ Iic (-1 : ℝ)} // γ.1 ∈ Γ} ≃ {γ : ℝ // γ ∈ Γ ∩ Iic (-1 : ℝ)} :=
    { toFun := fun γ ↦ ⟨γ.1.1, γ.2, γ.1.2⟩
      invFun := fun γ ↦ ⟨⟨γ.1, γ.2.2⟩, γ.2.1⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  let e₂ : {η : {η : ℝ // η ∈ Ici (1 : ℝ)} // η.1 ∈ Γ} ≃ {η : ℝ // η ∈ Γ ∩ Ici (1 : ℝ)} :=
    { toFun := fun η ↦ ⟨η.1.1, η.2, η.1.2⟩
      invFun := fun η ↦ ⟨⟨η.1, η.2.2⟩, η.2.1⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  let eNeg : {γ : ℝ // γ ∈ Iic (-1 : ℝ)} ≃ {η : ℝ // η ∈ Ici (1 : ℝ)} :=
    { toFun := fun γ ↦ ⟨-γ.1, by change 1 ≤ -γ.1; have h := γ.2; simp only [mem_Iic] at h; linarith⟩
      invFun := fun η ↦
        ⟨-η.1, by change -η.1 ≤ -1; have h := η.2; simp only [mem_Ici] at h; linarith⟩
      left_inv := fun γ ↦ Subtype.ext (neg_neg γ.1)
      right_inv := fun η ↦ Subtype.ext (neg_neg η.1) }
  have h1 : (∑' c : {γ : {γ : ℝ // γ ∈ Iic (-1 : ℝ)} // γ.1 ∈ Γ}, w (e₁ c).1) =
      ∑' γ : {γ : ℝ // γ ∈ Iic (-1 : ℝ)}, w γ.1 :=
    tsum_subtype_eq_of_support_subset (s := {γ : {γ : ℝ // γ ∈ Iic (-1 : ℝ)} | γ.1 ∈ Γ})
      (fun γ hnot ↦ by by_contra hmem; exact hnot (hw1 γ.1 hmem))
  have h2 : (∑' c : {η : {η : ℝ // η ∈ Ici (1 : ℝ)} // η.1 ∈ Γ}, w (-(e₂ c).1)) =
      ∑' η : {η : ℝ // η ∈ Ici (1 : ℝ)}, w (-η.1) :=
    tsum_subtype_eq_of_support_subset (s := {η : {η : ℝ // η ∈ Ici (1 : ℝ)} | η.1 ∈ Γ})
      (fun η hnot ↦ by by_contra hmem; exact hnot (hw2 η.1 hmem))
  have hneg : (∑' γ : {γ : ℝ // γ ∈ Iic (-1 : ℝ)}, w γ.1) =
      ∑' γ : {γ : ℝ // γ ∈ Iic (-1 : ℝ)}, w (-(eNeg γ).1) :=
    tsum_congr fun γ ↦ by simp [eNeg]
  rw [← e₁.tsum_eq, h1, hneg,
    eNeg.tsum_eq (f := fun η : {η : ℝ // η ∈ Ici (1 : ℝ)} ↦ w (-η.1)), ← e₂.tsum_eq, h2]

/-- Summability of `‖b γ‖ * exp (-2π γ y)` over positive frequencies `Γ ∩ (0, ∞)`
for `y > 0`. -/
lemma summable_norm_b_mul_exp_Ioi {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) {y : ℝ} (hy : 0 < y) :
    Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioi 0} ↦
      ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) := by
  rw [← (equivIoiSplit Γ).symm.summable_iff]
  have h1 : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ↦
      ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun γ ↦ ?_)
      (summable_norm_b_Ioo_zero_one hft)
    have hγy : 0 < γ.1 * y := mul_pos γ.2.2.1 hy
    have hle : Real.exp (-2 * Real.pi * γ.1 * y) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have h2 : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)} ↦
      ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) := by
    have h := summable_b_mul_exp_Ici hft hy 1 le_rfl
    rwa [Nat.cast_one] at h
  refine summable_of_sum_le
    (c := (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) +
      ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)}, ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y))
    (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) fun s ↦ ?_
  classical
  let s₁ := s.preimage Sum.inl Sum.inl_injective.injOn
  let s₂ := s.preimage Sum.inr Sum.inr_injective.injOn
  let F := (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioi 0} ↦
    ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) ∘ (equivIoiSplit Γ).symm
  have hL : (∑ γ ∈ s₁, ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) =
      ∑ x ∈ s, if x ∈ Set.range Sum.inl then F x else 0 := by
    have hpre := Finset.sum_preimage Sum.inl s Sum.inl_injective.injOn
      (fun x ↦ if x ∈ Set.range Sum.inl then F x else 0)
      (fun x _ hx ↦ ite_eq_right_iff.2 fun h ↦ absurd h hx)
    simpa [s₁, F, equivIoiSplit] using hpre
  have hR : (∑ γ ∈ s₂, ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) =
      ∑ x ∈ s, if x ∉ Set.range Sum.inl then F x else 0 := by
    have hpre := Finset.sum_preimage Sum.inr s Sum.inr_injective.injOn
      (fun x ↦ if x ∉ Set.range Sum.inl then F x else 0) fun x _ hx ↦ by
        simp only [Set.mem_range, not_exists] at hx
        rcases x with a | b
        · simp
        · exact absurd rfl (hx b)
    simpa [s₂, F, equivIoiSplit] using hpre
  have hsplit : (∑ x ∈ s, F x) =
      (∑ γ ∈ s₁, ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) +
        ∑ γ ∈ s₂, ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y) := by
    rw [hL, hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ Set.range Sum.inl <;> simp [hx]
  rw [hsplit]
  exact add_le_add (h1.sum_le_tsum s₁ fun _ _ ↦ by positivity)
    (h2.sum_le_tsum s₂ fun _ _ ↦ by positivity)

/-- Norm identity `‖b γ * exp (2π i γ z)‖ = ‖b γ‖ * exp (-2π γ z.im)`. -/
lemma norm_b_mul_cexp_eq {b : ℝ → ℂ} (γ : ℝ) (z : ℂ) :
    ‖b γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)‖ =
      ‖b γ‖ * Real.exp (-2 * Real.pi * γ * z.im) := by
  have hre : (2 * Real.pi * Complex.I * (γ : ℂ) * z).re = -2 * Real.pi * γ * z.im := by
    simp [Complex.mul_re]
  rw [norm_mul, Complex.norm_exp, hre]

/-- **Proposition 4 (`\label{P4}`, upper half-plane summability):** for `0 < z.im`, the Fourier
series `∑_{γ ∈ Γ ∩ (0, ∞)} b_γ e^{2π i γ z}` is summable. -/
theorem prop4_summable_upper {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0} ↦
      b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z)) := by
  refine Summable.of_norm ((summable_norm_b_mul_exp_Ioi hft hz).congr fun γ ↦ ?_)
  exact (norm_b_mul_cexp_eq γ.1 z).symm

/-- **Proposition 4 (`\label{P4}`, lower half-plane summability):** for `z.im < 0`, the Fourier
series `∑_{γ ∈ Γ ∩ (-∞, 0)} b_γ e^{2π i γ z}` is summable. -/
theorem prop4_summable_lower {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) {z : ℂ} (hz : z.im < 0) :
    Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0} ↦
      b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z)) := by
  have hup := summable_norm_b_mul_exp_Ioi hft (y := -z.im) (neg_pos.2 hz)
  have hconj := hft.conj_neg
  obtain ⟨_, _, _, hsupp, _, _⟩ := hft
  let emb : {γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0} // b γ.1 ≠ 0} →
      {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0} :=
    fun γ ↦ ⟨-γ.1.1, by
      refine hsupp ?_
      rw [Function.mem_support, hconj γ.1.1, map_ne_zero]
      exact γ.2, neg_pos.2 γ.1.2.2⟩
  have hinj : Function.Injective emb := by
    intro γ₁ γ₂ h
    have hval : -γ₁.1.1 = -γ₂.1.1 := congrArg (fun x : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0} ↦ x.1) h
    exact Subtype.ext (Subtype.ext (neg_inj.1 hval))
  have hsub : Summable (fun γ : {γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0} // b γ.1 ≠ 0} ↦
      ‖b γ.1.1‖ * Real.exp (-2 * Real.pi * γ.1.1 * z.im)) := by
    refine (hup.comp_injective hinj).congr fun γ ↦ ?_
    dsimp only [Function.comp_apply, emb]
    have hbnorm : ‖b (-γ.1.1)‖ = ‖b γ.1.1‖ := by
      rw [hconj γ.1.1, Complex.norm_conj]
    rw [hbnorm]
    congr 2
    ring
  have hnorm_sum : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0} ↦
      ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * z.im)) := by
    classical
    refine summable_of_sum_le
      (c := ∑' γ : {γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0} // b γ.1 ≠ 0},
        ‖b γ.1.1‖ * Real.exp (-2 * Real.pi * γ.1.1 * z.im))
      (fun _ ↦ by positivity) fun s ↦ ?_
    let s' : Finset {γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0} // b γ.1 ≠ 0} :=
      s.subtype (fun γ ↦ b γ.1 ≠ 0)
    have hfin : (∑ γ ∈ s, ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * z.im)) =
        ∑ γ ∈ s', ‖b γ.1.1‖ * Real.exp (-2 * Real.pi * γ.1.1 * z.im) := by
      dsimp only [s']
      rw [Finset.sum_subtype_eq_sum_filter
        (f := fun γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0} ↦
          ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * z.im))]
      refine (Finset.sum_subset (Finset.filter_subset _ s) fun γ hγ hnot ↦ ?_).symm
      simp only [Finset.mem_filter, not_and, Classical.not_not] at hnot
      simp [hnot hγ]
    rw [hfin]
    exact hsub.sum_le_tsum s' (fun _ _ ↦ by positivity)
  refine Summable.of_norm (hnorm_sum.congr fun γ ↦ ?_)
  exact (norm_b_mul_cexp_eq γ.1 z).symm

end

end Papers.arxiv_2308_07585
