module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, Aya
   Mohammad Abdelhaq, "New vistas on the Laplace-Runge-Lenz vector", arXiv:2305.04229,
   https://arxiv.org/abs/2305.04229, DOI: https://doi.org/10.1016/j.revip.2023.100084. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import PaperLib.Analysis.SpecialFunctions.CosineIntegral.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import TauCeti.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Elliptic Integrals and Special Functions for Central-Force Trajectories

Formalizes Appendix C and the definite endpoint-singular elliptic, inverse-trigonometric, and
sine/cosine integrals in Sections 4.3, 4.4.1, 4.4.2, 4.7, and 4.8 of `arXiv:2305.04229`, including
repairs and refutations for `(1441)`, `(1537)`, and `(2394)`.
-/

public section

namespace Papers.arxiv_2305_04229

open Filter MeasureTheory Set Topology intervalIntegral Asymptotics
open scoped Real

/-! ### Shared endpoint-singular integrability, FTC, and chain-rule helpers -/

private lemma integral_eq_sub_of_rpow_left {a b : ℝ} (hab : a < b) {f g F : ℝ → ℝ}
    (hf : Measurable f) (hg : ContinuousOn g (Icc a b))
    (hfg : ∀ x ∈ Ioo a b, f x = g x / √(x - a))
    (hF : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (hFa : ContinuousAt F a)
    (hFb : ContinuousAt F b) : ∫ x in a..b, f x = F b - F a := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hi : IntervalIntegrable (fun x : ℝ ↦ C * (x - a) ^ (-1 / 2 : ℝ)) volume a b := by
    simpa only [zero_add, sub_add_cancel] using ((intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := b - a) (by norm_num : (-1 : ℝ) < -1 / 2)).comp_sub_right a).const_mul C
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr <|
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hi).mono' hf.aestronglyMeasurable
      (by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          have hx0 : 0 < x - a := sub_pos.mpr hx.1
          rw [Real.norm_eq_abs, hfg x hx, abs_div, abs_of_pos (Real.sqrt_pos.mpr hx0),
            div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hx0.le,
            show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using hC x ⟨hx.1.le, hx.2.le⟩)
            (Real.rpow_nonneg hx0.le _))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hF hint
    (hFa.tendsto.mono_left nhdsWithin_le_nhds) (hFb.tendsto.mono_left nhdsWithin_le_nhds)

private lemma integral_eq_sub_of_rpow_right {a b : ℝ} (hab : a < b) {f g F : ℝ → ℝ}
    (hf : Measurable f) (hg : ContinuousOn g (Icc a b))
    (hfg : ∀ x ∈ Ioo a b, f x = g x / √(b - x))
    (hF : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (hFa : ContinuousAt F a)
    (hFb : ContinuousAt F b) : ∫ x in a..b, f x = F b - F a := by
  let f' := fun x ↦ -f (-x); let g' := fun x ↦ -g (-x); let F' := fun x ↦ F (-x)
  have hg' : ContinuousOn g' (Icc (-b) (-a)) :=
    (hg.comp continuous_neg.continuousOn fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩).neg
  have h := integral_eq_sub_of_rpow_left (neg_lt_neg hab) (f := f') (g := g') (F := F')
    (hf.comp measurable_neg).neg hg'
    (fun x hx ↦ by dsimp [f', g']; rw [hfg (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      neg_div, show x - (-b) = b - (-x) by ring])
    (fun x hx ↦ ((hF (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x
      (hasDerivAt_neg x)).congr_deriv (by ring))
    ((by simpa only [neg_neg] using hFb : ContinuousAt F (-(-b))).comp continuousAt_neg)
    ((by simpa only [neg_neg] using hFa : ContinuousAt F (-(-a))).comp continuousAt_neg)
  have hcomp : ∫ x in (-b)..(-a), f' x = -∫ x in a..b, f x := by
    dsimp [f']; rw [intervalIntegral.integral_neg,
      ← intervalIntegral.integral_comp_neg (a := a) (b := b) (fun t ↦ f (-t))]
    simp only [neg_neg]
  dsimp [F'] at h; rw [hcomp, neg_neg, neg_neg] at h; linarith

private lemma sin_lt_one_of_lt_pi_div_two {x : ℝ} (hx1 : -(π / 2) ≤ x) (hx2 : x < π / 2) :
    Real.sin x < 1 := by
  simpa only [Real.sin_pi_div_two] using
    Real.strictMonoOn_sin ⟨hx1, hx2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hx2

private lemma sin_mem_Ioo_uIcc {φ t : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) (π / 2))
    (ht : t ∈ uIcc 0 (Real.sin φ)) : t ∈ Ioo (-1 : ℝ) 1 := by
  have h1 := sin_lt_one_of_lt_pi_div_two hφ.1.le hφ.2
  have h2 := sin_lt_one_of_lt_pi_div_two (x := -φ) (by linarith [hφ.2]) (by linarith [hφ.1])
  rw [Real.sin_neg] at h2; rw [mem_uIcc] at ht
  rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith

private lemma hasDerivAt_lin_ratio {A B a b x : ℝ} (hB : B ≠ 0) (hx : x ≠ b) :
    HasDerivAt (fun u ↦ A * (u - a) / (B * (u - b))) (A * (a - b) / (B * (x - b) ^ 2)) x := by
  refine ((((hasDerivAt_id x).sub_const a).const_mul A).div
    (((hasDerivAt_id x).sub_const b).const_mul B)
    (mul_ne_zero hB (sub_ne_zero.mpr hx))).congr_deriv
    (by simp only [id_eq]; field_simp [hB, sub_ne_zero.mpr hx]; ring)

private lemma hasDerivAt_legendrePi_arcsin_signed {s : ℝ → ℝ} {s' x k α2 : ℝ} (σ : ℝ)
    {A W B : ℝ} (hs : HasDerivAt s s' x) (hs0 : 0 < s x) (hs1 : s x < 1) (hk : k ^ 2 < 1)
    (hα : α2 < 1) (hprod : s x * (1 - s x) * (1 - k ^ 2 * s x) = s' ^ 2 * W / (A * B))
    (hσ : σ ^ 2 = 1) (hs' : 0 < σ * s') (hA : 0 < A) (hB : 0 < B) (hW : 0 < W) :
    HasDerivAt (fun t ↦ TauCeti.Real.legendrePi (Real.arcsin √(s t)) k α2)
      ((1 - α2 * s x)⁻¹ * (σ * (1 / 2) * √(A * B / W))) x := by
  have hsqrt_d : HasDerivAt (fun t ↦ √(s t)) (s' / (2 * √(s x))) x := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hs.sqrt hs0.ne'
  have hlt : √(s x) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hs1)
  have h_as0 : HasDerivAt Real.arcsin (1 / √(1 - √(s x) ^ 2)) √(s x) :=
    Real.hasDerivAt_arcsin (by linarith [Real.sqrt_nonneg (s x)]) hlt.ne
  have h_as : HasDerivAt (fun t ↦ Real.arcsin √(s t)) (s' / (2 * √(s x * (1 - s x)))) x := by
    refine (h_as0.comp x hsqrt_d).congr_deriv ?_
    rw [Real.sq_sqrt hs0.le, Real.sqrt_mul hs0.le (1 - s x)]; ring
  have hsin : Real.sin (Real.arcsin √(s x)) = √(s x) := Real.sin_arcsin
    (by linarith [Real.sqrt_nonneg (s x)]) hlt.le
  refine ((TauCeti.Real.hasDerivAt_legendrePi hk hα (Real.arcsin √(s x))).comp x
    h_as).congr_deriv ?_
  have hsqrt : √(s x * (1 - s x)) * √(1 - k ^ 2 * s x) = (σ * s') * √W / (√A * √B) := by
    rw [← Real.sqrt_mul (mul_nonneg hs0.le (by linarith)), hprod,
      show s' ^ 2 = (σ * s') ^ 2 by rw [mul_pow, hσ, one_mul],
      Real.sqrt_div (mul_nonneg (sq_nonneg _) hW.le), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hs'.le, Real.sqrt_mul hA.le]
  rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt, hsin, Real.sq_sqrt hs0.le,
    Real.sqrt_div (mul_nonneg hA.le hB.le), Real.sqrt_mul hA.le]
  have hne : σ * s' ≠ 0 := hs'.ne'
  have ⟨hσ0, hs'0⟩ : σ ≠ 0 ∧ s' ≠ 0 := ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩
  rw [div_eq_mul_inv s', mul_inv]
  calc (1 - α2 * s x)⁻¹ * (√(1 - k ^ 2 * s x))⁻¹ * (s' * ((2 : ℝ)⁻¹ * (√(s x * (1 - s x)))⁻¹))
      = (1 - α2 * s x)⁻¹ * (s' * (2 : ℝ)⁻¹ * (√(s x * (1 - s x)) * √(1 - k ^ 2 * s x))⁻¹) := by
          rw [mul_inv]; ring
    _ = (1 - α2 * s x)⁻¹ * (σ * (1 / 2) * (√A * √B / √W)) := by
          rw [hsqrt, inv_div]; field_simp [hne, hσ0, hs'0, (Real.sqrt_pos.mpr hW).ne']; rw [hσ]

private lemma hasDerivAt_arctan_sqrt {s : ℝ → ℝ} {s' x : ℝ} (hs : HasDerivAt s s' x)
    (hs0 : 0 < s x) :
    HasDerivAt (fun t ↦ Real.arctan √(s t)) (s' / (2 * (1 + s x) * √(s x))) x := by
  have hsqrt : HasDerivAt (fun t ↦ √(s t)) (s' / (2 * √(s x))) x := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hs.sqrt hs0.ne'
  refine hsqrt.arctan.congr_deriv ?_
  rw [Real.sq_sqrt hs0.le]; field_simp [(by linarith : 1 + s x ≠ 0), (Real.sqrt_pos.mpr hs0).ne']

private lemma hasDerivAt_artanh_sqrt {s : ℝ → ℝ} {s' x : ℝ} (hs : HasDerivAt s s' x)
    (hs0 : 0 < s x) (hs1 : s x < 1) :
    HasDerivAt (fun t ↦ Real.artanh √(s t)) (s' / (2 * (1 - s x) * √(s x))) x := by
  have hsqrt : HasDerivAt (fun t ↦ √(s t)) (s' / (2 * √(s x))) x := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hs.sqrt hs0.ne'
  refine (hsqrt.artanh ⟨by linarith [Real.sqrt_nonneg (s x)],
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hs1)⟩).congr_deriv ?_
  rw [Real.sq_sqrt hs0.le]; field_simp [(by linarith : 1 - s x ≠ 0), (Real.sqrt_pos.mpr hs0).ne']

private lemma continuousAt_legendreF_arcsin_sqrt {s : ℝ → ℝ} {a k : ℝ}
    (hs : ContinuousAt s a) (hk : k ^ 2 < 1) :
    ContinuousAt (fun t ↦ TauCeti.Real.legendreF (Real.arcsin √(s t)) k) a :=
  (TauCeti.Real.continuous_legendreF hk).continuousAt.comp
    (Real.continuous_arcsin.continuousAt.comp (Real.continuous_sqrt.continuousAt.comp hs))

private lemma continuousAt_legendrePi_arcsin_sqrt {s : ℝ → ℝ} {a k α2 : ℝ}
    (hs : ContinuousAt s a) (hk : k ^ 2 < 1) (hα : α2 < 1) :
    ContinuousAt (fun t ↦ TauCeti.Real.legendrePi (Real.arcsin √(s t)) k α2) a :=
  (TauCeti.Real.continuous_legendrePi hk hα).continuousAt.comp
    (Real.continuous_arcsin.continuousAt.comp (Real.continuous_sqrt.continuousAt.comp hs))

private lemma legendreF_one_integrand_eq {θ : ℝ} (hc : 0 < Real.cos θ) :
    (1 - (1 : ℝ) ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) = (Real.cos θ)⁻¹ := by
  rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt, one_pow, one_mul,
    ← Real.cos_sq', Real.sqrt_sq hc.le]

/-! ### Appendix C: Special Functions Glossary & Degenerate `κ = 1` Identities -/

/-- `(ultima)` and `(IEI1K)` integral form:
`legendreF φ k = ∫ θ in (0 : ℝ)..φ, 1 / √(1 - k ^ 2 * sin θ ^ 2)`. -/
theorem legendreF_eq_integral_inv_sqrt (φ k : ℝ) :
    TauCeti.Real.legendreF φ k = ∫ θ in (0 : ℝ)..φ, 1 / √(1 - k ^ 2 * Real.sin θ ^ 2) := by
  rw [TauCeti.Real.legendreF_def]
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt, one_div]

/-- Algebraic form `(2365)` of the incomplete elliptic integral of the third kind:
for `φ ∈ (-π / 2, π / 2)`, `k ^ 2 < 1`, and `ξ * sin φ ^ 2 < 1`,
`Π(φ, k, ξ) = ∫ t in 0..(sin φ), 1 / ((1 - ξ * t ^ 2) * √(1 - t ^ 2) * √(1 - k ^ 2 * t ^ 2))`. -/
theorem legendrePi_eq_integral_sin {φ k ξ : ℝ} (hφ : φ ∈ Set.Ioo (-(π / 2)) (π / 2))
    (hk : k ^ 2 < 1) (hξ : ξ * Real.sin φ ^ 2 < 1) :
    TauCeti.Real.legendrePi φ k ξ =
      ∫ t in (0 : ℝ)..(Real.sin φ),
        1 / ((1 - ξ * t ^ 2) * √(1 - t ^ 2) * √(1 - k ^ 2 * t ^ 2)) := by
  have hξt : ∀ t ∈ uIcc 0 (Real.sin φ), 0 < 1 - ξ * t ^ 2 := fun t ht ↦ by
    rcases le_or_gt ξ 0 with hξ0 | hξ0
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hξ0 (sq_nonneg t)]
    · have ht2 : t ^ 2 ≤ Real.sin φ ^ 2 := by
        rcases mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
      nlinarith [mul_le_mul_of_nonneg_left ht2 hξ0.le]
  have hcont : ContinuousOn
      (fun t : ℝ ↦ 1 / ((1 - ξ * t ^ 2) * √(1 - t ^ 2) * √(1 - k ^ 2 * t ^ 2)))
      (uIcc 0 (Real.sin φ)) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ by
      have hm := sin_mem_Ioo_uIcc hφ ht; have ht2 : t ^ 2 < 1 := by nlinarith [hm.1, hm.2]
      exact mul_ne_zero (mul_ne_zero (hξt t ht).ne' (Real.sqrt_pos.mpr (by linarith)).ne')
        (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg k, sq_nonneg t])).ne'
  have hpi_d : ∀ ψ ∈ Ioo (-(π / 2)) (π / 2), ξ * Real.sin ψ ^ 2 < 1 →
      HasDerivAt (fun α ↦ TauCeti.Real.legendrePi α k ξ)
        ((1 - ξ * Real.sin ψ ^ 2)⁻¹ * (1 - k ^ 2 * Real.sin ψ ^ 2) ^ (-1 / 2 : ℝ)) ψ := by
    intro ψ hψ hξψ
    let g : ℝ → ℝ :=
      fun θ ↦ (1 - ξ * Real.sin θ ^ 2)⁻¹ * (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)
    have hsq : ∀ θ ∈ uIcc 0 ψ, Real.sin θ ^ 2 ≤ Real.sin ψ ^ 2 := fun θ hθ ↦ by
      rcases mem_uIcc.mp hθ with ⟨h0, hθψ⟩ | ⟨hψθ, h0⟩
      · have := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [hψ.2]⟩ ⟨hψ.1.le, hψ.2.le⟩ hθψ
        have := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [hψ.2, Real.pi_pos]); nlinarith
      · have := Real.strictMonoOn_sin.monotoneOn ⟨hψ.1.le, hψ.2.le⟩
          ⟨by linarith [hψ.1], by linarith [Real.pi_pos]⟩ hψθ
        have := Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 (by linarith [hψ.1, Real.pi_pos])
        nlinarith
    have hpos : ∀ θ ∈ uIcc 0 ψ, 0 < 1 - ξ * Real.sin θ ^ 2 := fun θ hθ ↦ by
      rcases le_or_gt ξ 0 with hξ0 | hξ0
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg hξ0 (sq_nonneg (Real.sin θ))]
      · nlinarith [hsq θ hθ]
    have hg_cont : ContinuousOn g (uIcc 0 ψ) :=
      ((ContinuousOn.inv₀ (by fun_prop) fun θ hθ ↦ (hpos θ hθ).ne').mul
        (TauCeti.Real.continuous_legendreF_integrand hk).continuousOn).congr fun _ _ ↦ rfl
    have hg_at : ContinuousAt g ψ := by
      change ContinuousAt (fun θ ↦ (1 - ξ * Real.sin θ ^ 2)⁻¹ *
        (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) ψ
      exact (ContinuousAt.inv₀ (by fun_prop) (by linarith)).mul
        (TauCeti.Real.continuous_legendreF_integrand hk).continuousAt
    have hd : HasDerivAt (fun α ↦ ∫ θ in (0 : ℝ)..α, g θ) (g ψ) ψ :=
      intervalIntegral.integral_hasDerivAt_right hg_cont.intervalIntegrable
        ((show Measurable g by fun_prop).stronglyMeasurable.stronglyMeasurableAtFilter) hg_at
    simpa only [TauCeti.Real.legendrePi_def] using hd
  have hderiv : ∀ t ∈ uIcc 0 (Real.sin φ),
      HasDerivAt (fun u ↦ TauCeti.Real.legendrePi (Real.arcsin u) k ξ)
        (1 / ((1 - ξ * t ^ 2) * √(1 - t ^ 2) * √(1 - k ^ 2 * t ^ 2))) t := fun t ht ↦ by
    have hm := sin_mem_Ioo_uIcc hφ ht; have hsin := Real.sin_arcsin hm.1.le hm.2.le
    refine ((hpi_d _ ⟨Real.neg_pi_div_two_lt_arcsin.mpr hm.1, Real.arcsin_lt_pi_div_two.mpr hm.2⟩
      (by rw [hsin]; linarith [hξt t ht])).comp t
      (Real.hasDerivAt_arcsin hm.1.ne' hm.2.ne)).congr_deriv ?_
    rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt, hsin]
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [Real.arcsin_zero, TauCeti.Real.legendrePi_zero, sub_zero,
    Real.arcsin_sin hφ.1.le hφ.2.le] at hftc
  exact hftc.symm

/-- Algebraic form `(IEI1K)` of the incomplete elliptic integral of the first kind:
for `φ ∈ (-π / 2, π / 2)` and `k ^ 2 < 1`,
`F(φ, k) = ∫ t in 0..(sin φ), 1 / (√(1 - t ^ 2) * √(1 - k ^ 2 * t ^ 2))`. -/
theorem legendreF_eq_integral_sin {φ k : ℝ} (hφ : φ ∈ Set.Ioo (-(π / 2)) (π / 2))
    (hk : k ^ 2 < 1) :
    TauCeti.Real.legendreF φ k =
      ∫ t in (0 : ℝ)..(Real.sin φ), 1 / (√(1 - t ^ 2) * √(1 - k ^ 2 * t ^ 2)) := by
  simpa only [TauCeti.Real.legendrePi_zero_characteristic, zero_mul, sub_zero, one_mul] using
    legendrePi_eq_integral_sin hφ hk (by norm_num : (0 : ℝ) * Real.sin φ ^ 2 < 1)

/-- Equation `(2375)`: Jacobi sine elliptic function in terms of Jacobi amplitude. -/
theorem jacobiSn_eq_sin_jacobiAm (k u : ℝ) :
    TauCeti.Real.jacobiSn k u = Real.sin (TauCeti.Real.jacobiAm k u) :=
  TauCeti.Real.jacobiSn_def k u

/-- Equation `(2375)` inversion: `sn(F(φ, k), k) = sin φ` for `k ^ 2 < 1`. -/
theorem jacobiSn_legendreF {φ k : ℝ} (hk : k ^ 2 < 1) :
    TauCeti.Real.jacobiSn k (TauCeti.Real.legendreF φ k) = Real.sin φ := by
  rw [TauCeti.Real.jacobiSn_def, TauCeti.Real.jacobiAm_legendreF hk]

/-- Equation `(1536)`: degenerate modulus `κ = 1` elliptic integral of the first kind,
`F(δ, 1) = artanh (sin δ)` for `0 ≤ δ < π / 2`. -/
theorem legendreF_one_eq_artanh {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < π / 2) :
    TauCeti.Real.legendreF δ 1 = Real.artanh (Real.sin δ) := by
  have hcos : ∀ θ ∈ uIcc 0 δ, 0 < Real.cos θ := fun θ hθ ↦ by
    rw [uIcc_of_le hδ0] at hθ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.trans_lt hδ⟩
  have hcont : ContinuousOn (fun θ ↦ (1 - (1 : ℝ) ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ))
      (uIcc 0 δ) :=
    (ContinuousOn.inv₀ (by fun_prop : ContinuousOn (fun θ ↦ Real.cos θ) _) fun θ hθ ↦
      (hcos θ hθ).ne').congr fun θ hθ ↦ by dsimp; rw [legendreF_one_integrand_eq (hcos θ hθ)]
  have hderiv : ∀ θ ∈ uIcc 0 δ, HasDerivAt (fun ψ ↦ Real.artanh (Real.sin ψ))
      ((1 - (1 : ℝ) ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) θ := fun θ hθ ↦ by
    have hc := hcos θ hθ; rw [uIcc_of_le hδ0] at hθ
    have hsin0 : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, hδ, Real.pi_pos])
    refine ((Real.hasDerivAt_sin θ).artanh ⟨by linarith [hsin0],
      sin_lt_one_of_lt_pi_div_two (by linarith [hθ.1, Real.pi_pos])
        (hθ.2.trans_lt hδ)⟩).congr_deriv ?_
    rw [legendreF_one_integrand_eq hc, ← Real.cos_sq']; field_simp [hc.ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [Real.sin_zero, Real.artanh_zero, sub_zero] at hftc; rw [TauCeti.Real.legendreF_def, ← hftc]

/-- Logarithmic form of `(1536)`: `F(δ, 1) = (1 / 2) * log ((1 + sin δ) / (1 - sin δ))`. -/
theorem legendreF_one_eq_half_log {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < π / 2) :
    TauCeti.Real.legendreF δ 1 = (1 / 2) * Real.log ((1 + Real.sin δ) / (1 - Real.sin δ)) := by
  rw [legendreF_one_eq_artanh hδ0 hδ, Real.artanh_eq_half_log]
  exact ⟨by linarith [Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [hδ, Real.pi_pos])],
    (sin_lt_one_of_lt_pi_div_two (by linarith [hδ0, Real.pi_pos]) hδ).le⟩

/-- Repaired equation `(1537)`: degenerate modulus `κ = 1` elliptic integral of the third kind
with `ξ < 0` and `0 ≤ δ < π / 2` (repairing `arctan (|ξ| * sin δ)` to
`arctan (√(-ξ) * sin δ)`). -/
theorem legendrePi_one_neg_eq {δ ξ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < π / 2) (hξ : ξ < 0) :
    TauCeti.Real.legendrePi δ 1 ξ =
      (√(-ξ) / (1 + (-ξ))) * Real.arctan (√(-ξ) * Real.sin δ) +
        (1 / (1 + (-ξ))) * Real.artanh (Real.sin δ) := by
  let F := fun ψ ↦ (√(-ξ) / (1 + (-ξ))) * Real.arctan (√(-ξ) * Real.sin ψ) +
    (1 / (1 + (-ξ))) * Real.artanh (Real.sin ψ)
  have hcos : ∀ θ ∈ uIcc 0 δ, 0 < Real.cos θ := fun θ hθ ↦ by
    rw [uIcc_of_le hδ0] at hθ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.trans_lt hδ⟩
  have hden : ∀ θ : ℝ, 0 < 1 - ξ * Real.sin θ ^ 2 := fun θ ↦ by nlinarith [sq_nonneg (Real.sin θ)]
  have hcont : ContinuousOn
      (fun θ ↦ (1 - ξ * Real.sin θ ^ 2)⁻¹ * (1 - (1 : ℝ) ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ))
      (uIcc 0 δ) :=
    ((ContinuousOn.inv₀ (by fun_prop) fun θ _ ↦ (hden θ).ne').mul
      (ContinuousOn.inv₀ (by fun_prop : ContinuousOn (fun θ ↦ Real.cos θ) _) fun θ hθ ↦
        (hcos θ hθ).ne')).congr fun θ hθ ↦ by dsimp; rw [legendreF_one_integrand_eq (hcos θ hθ)]
  have hderiv : ∀ θ ∈ uIcc 0 δ, HasDerivAt F
      ((1 - ξ * Real.sin θ ^ 2)⁻¹ * (1 - (1 : ℝ) ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) θ :=
    fun θ hθ ↦ by
      have hc := hcos θ hθ; rw [uIcc_of_le hδ0] at hθ
      have hsin0 : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, hδ, Real.pi_pos])
      refine (((((Real.hasDerivAt_sin θ).const_mul (√(-ξ))).arctan).const_mul
        (√(-ξ) / (1 + (-ξ)))).add (((Real.hasDerivAt_sin θ).artanh
        ⟨by linarith [hsin0],
          sin_lt_one_of_lt_pi_div_two (by linarith [hθ.1, Real.pi_pos])
            (hθ.2.trans_lt hδ)⟩).const_mul (1 / (1 + (-ξ))))).congr_deriv ?_
      rw [legendreF_one_integrand_eq hc]
      have h1d : 1 - Real.sin θ ^ 2 ≠ 0 := by rw [← Real.cos_sq']; exact pow_ne_zero 2 hc.ne'
      field_simp [(by linarith : 1 + (-ξ) ≠ 0),
        (by positivity : 1 + (√(-ξ) * Real.sin θ) ^ 2 ≠ 0),
        hc.ne', (hden θ).ne', h1d]; rw [Real.sq_sqrt (by linarith), Real.cos_sq']; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [show F 0 = 0 by simp [F], sub_zero] at hftc
  dsimp only [F] at hftc; rw [TauCeti.Real.legendrePi_def, hftc]

/-- Counterexample refuting `(1537)` (`arctan (|ξ| * sin δ)` vs `arctan (√(-ξ) * sin δ)`)
at `ξ = -4`, `δ = π / 6`. -/
theorem erratum_legendrePi_one_neg_ne :
    TauCeti.Real.legendrePi (π / 6) 1 (-4) ≠
      (√|(-4 : ℝ)| / (1 + |(-4 : ℝ)|)) * Real.arctan (|(-4 : ℝ)| * Real.sin (π / 6)) +
        (1 / (1 + |(-4 : ℝ)|)) * Real.artanh (Real.sin (π / 6)) := by
  rw [legendrePi_one_neg_eq (by positivity) (by linarith [Real.pi_pos]) (by norm_num)]
  have hsq4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [Real.sin_pi_div_six, hsq4]
  linarith [Real.arctan_one ▸ Real.arctan_strictMono (by norm_num : (1 : ℝ) < 2)]

/-- Universal refutation of `(1537)` under its standing hypotheses `ξ < 0` and `0 ≤ δ < π / 2`. -/
theorem erratum_legendrePi_one_neg_formula_false :
    ¬ (∀ ξ : ℝ, ξ < 0 → ∀ δ : ℝ, 0 ≤ δ → δ < π / 2 →
      TauCeti.Real.legendrePi δ 1 ξ =
        (√|ξ| / (1 + |ξ|)) * Real.arctan (|ξ| * Real.sin δ) +
          (1 / (1 + |ξ|)) * Real.artanh (Real.sin δ)) :=
  fun h ↦ erratum_legendrePi_one_neg_ne
    (h (-4) (by norm_num) (π / 6) (by positivity) (by linarith [Real.pi_pos]))

/-! ### Appendix C: Asymptotic Series for `Si` and `Ci` -/

/-- `N`-term asymptotic approximation of `Real.sineIntegral` matching `(2384)`. -/
noncomputable def sineIntegralAsymp (N : ℕ) (x : ℝ) : ℝ :=
  π / 2 - (Real.cos x / x) *
      ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) / x ^ (2 * n) -
    (Real.sin x / x) *
      ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * ((2 * n + 1).factorial : ℝ) / x ^ (2 * n + 1)

theorem sineIntegralAsymp_def : sineIntegralAsymp = fun N x ↦ π / 2 - (Real.cos x / x) *
    ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) / x ^ (2 * n) -
  (Real.sin x / x) * ∑ n ∈ Finset.range N,
    (-1 : ℝ) ^ n * ((2 * n + 1).factorial : ℝ) / x ^ (2 * n + 1) := by rfl

@[simp, grind =]
theorem sineIntegralAsymp_apply (N : ℕ) (x : ℝ) : sineIntegralAsymp N x = π / 2 -
    (Real.cos x / x) *
      ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) / x ^ (2 * n) -
    (Real.sin x / x) * ∑ n ∈ Finset.range N,
      (-1 : ℝ) ^ n * ((2 * n + 1).factorial : ℝ) / x ^ (2 * n + 1) := by rfl

/-- `N`-term asymptotic approximation of `Real.cosineIntegral` (repaired sign vs `(2394)`). -/
noncomputable def cosineIntegralAsymp (N : ℕ) (x : ℝ) : ℝ :=
  (Real.sin x / x) *
      ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) / x ^ (2 * n) -
    (Real.cos x / x) *
      ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * ((2 * n + 1).factorial : ℝ) / x ^ (2 * n + 1)

theorem cosineIntegralAsymp_def : cosineIntegralAsymp = fun N x ↦ (Real.sin x / x) *
    ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) / x ^ (2 * n) -
  (Real.cos x / x) * ∑ n ∈ Finset.range N,
    (-1 : ℝ) ^ n * ((2 * n + 1).factorial : ℝ) / x ^ (2 * n + 1) := by rfl

@[simp, grind =]
theorem cosineIntegralAsymp_apply (N : ℕ) (x : ℝ) : cosineIntegralAsymp N x =
    (Real.sin x / x) *
        ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) / x ^ (2 * n) -
      (Real.cos x / x) * ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * ((2 * n + 1).factorial : ℝ) / x ^ (2 * n + 1) := by rfl

private lemma integrableOn_inv_pow_Ioi {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    IntegrableOn (fun u : ℝ ↦ 1 / u ^ m) (Ioi x) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_cast; omega : (-(m : ℕ) : ℝ) < -1) hx).congr_fun
    (fun u hu ↦ by dsimp; rw [Real.rpow_neg (hx.trans hu).le, Real.rpow_natCast, one_div])
    measurableSet_Ioi

private lemma integrableOn_trig_div_pow_Ioi {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ u, |f u| ≤ 1) :
    IntegrableOn (fun u : ℝ ↦ f u / u ^ m) (Ioi x) := by
  refine (integrableOn_inv_pow_Ioi hx hm).mono'
    (hf.div (measurable_id.pow_const m)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hx.trans hu) m)]
  exact div_le_div_of_nonneg_right (hb u) (pow_nonneg (hx.trans hu).le m)

private lemma ibp_trig_div_pow_Ioi {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hbf : ∀ u, |f u| ≤ 1) (hbg : ∀ u, |g u| ≤ 1)
    (hderiv : ∀ u, HasDerivAt g (f u) u) :
    ∫ u in Ioi x, f u / u ^ m = -g x / x ^ m + (m : ℝ) * ∫ u in Ioi x, g u / u ^ (m + 1) := by
  have h1 := integrableOn_trig_div_pow_Ioi hx hm hf hbf
  have h2 := integrableOn_trig_div_pow_Ioi hx (by omega : 2 ≤ m + 1) hg hbg
  have hF : ∀ u ∈ Ici x, HasDerivAt (fun t ↦ g t / t ^ m)
      (f u / u ^ m - (m : ℝ) * (g u / u ^ (m + 1))) u := fun u hu ↦ by
    have hu0 : 0 < u := hx.trans_le hu
    refine ((hderiv u).fun_div (hasDerivAt_pow m u) (pow_ne_zero m hu0.ne')).congr_deriv ?_
    rw [pow_succ u m, show u ^ m = u ^ (m - 1) * u by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    field_simp [hu0.ne']
  have htend : Tendsto (fun u : ℝ ↦ g u / u ^ m) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop (by omega : m ≠ 0)) : Tendsto (fun u : ℝ ↦ (1 : ℝ) / u ^ m) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hu m)]
    exact div_le_div_of_nonneg_right (hbg u) (pow_nonneg hu.le m)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hF (h1.sub (h2.const_mul (m : ℝ))) htend
  rw [integral_sub h1 (h2.const_mul (m : ℝ)), MeasureTheory.integral_const_mul,
    zero_sub, ← neg_div] at he; linarith

private lemma abs_integral_trig_div_pow_le_two_div {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hbf : ∀ u, |f u| ≤ 1)
    (hbg : ∀ u, |g u| ≤ 1) (hderiv : ∀ u, HasDerivAt g (f u) u) :
    |∫ u in Ioi x, f u / u ^ m| ≤ 2 / x ^ m := by
  rw [ibp_trig_div_pow_Ioi hx hm hf hg hbf hbg hderiv]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : |-g x / x ^ m| ≤ 1 / x ^ m := by
    rw [abs_div, abs_neg, abs_of_pos (pow_pos hx m)]
    exact div_le_div_of_nonneg_right (hbg x) (pow_nonneg hx.le m)
  have hb : |∫ u in Ioi x, g u / u ^ (m + 1)| ≤ 1 / ((m : ℝ) * x ^ m) := by
    rw [← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on
      (integrableOn_trig_div_pow_Ioi hx (by omega : 2 ≤ m + 1) hg hbg).norm
      (integrableOn_inv_pow_Ioi hx (by omega : 2 ≤ m + 1)) measurableSet_Ioi fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hx.trans hu) _)]
        exact div_le_div_of_nonneg_right (hbg u) (pow_nonneg (hx.trans hu).le _)).trans_eq ?_
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ by
        rw [Real.rpow_neg (hx.trans hu).le, Real.rpow_natCast, one_div] :
        ∀ u ∈ Ioi x, (1 : ℝ) / u ^ (m + 1) = u ^ (-(m + 1 : ℕ) : ℝ)),
      integral_Ioi_rpow_of_lt (by norm_cast; omega : (-(m + 1 : ℕ) : ℝ) < -1) hx,
      show (-(m + 1 : ℕ) : ℝ) + 1 = -(m : ℝ) by push_cast; ring,
      Real.rpow_neg hx.le, Real.rpow_natCast]; field_simp [hm0, pow_ne_zero m hx.ne']
  have h2 : |(m : ℝ) * ∫ u in Ioi x, g u / u ^ (m + 1)| ≤ 1 / x ^ m := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m)).trans_eq (by field_simp [hm0])
  linarith [abs_add_le (-g x / x ^ m) ((m : ℝ) * ∫ u in Ioi x, g u / u ^ (m + 1)),
    show (1 / x ^ m + 1 / x ^ m : ℝ) = 2 / x ^ m by ring]

private lemma trig_asymptotic_series {h k : ℝ → ℝ} (hhm : Measurable h) (hkm : Measurable k)
    (hbh : ∀ u, |h u| ≤ 1) (hbk : ∀ u, |k u| ≤ 1) (hdh : ∀ u, HasDerivAt h (k u) u)
    (hdk : ∀ u, HasDerivAt k (-h u) u) {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    h x / x - ∫ u in Ioi x, h u / u ^ 2 =
      (h x / x) * ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) / x ^ (2 * n) -
        (k x / x) *
          ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * ((2 * n + 1).factorial : ℝ) / x ^ (2 * n + 1) -
        (-1 : ℝ) ^ N * ((2 * N).factorial : ℝ) * ∫ u in Ioi x, k u / u ^ (2 * N + 1) := by
  have hmk_m : Measurable (fun u ↦ -k u) := hkm.neg
  have hmk_d : ∀ u, HasDerivAt (fun t ↦ -k t) (h u) u := fun u ↦
    (hdk u).fun_neg.congr_deriv (neg_neg _)
  have hmk_b : ∀ u, |-k u| ≤ 1 := fun u ↦ by simpa using hbk u
  induction N, hN using Nat.le_induction with
  | base =>
    rw [ibp_trig_div_pow_Ioi hx le_rfl hhm hmk_m hbh hmk_b hmk_d,
      show ∫ u in Ioi x, -k u / u ^ (2 + 1) = -∫ u in Ioi x, k u / u ^ (2 + 1) by
        simp only [neg_div]; exact integral_neg _]
    simp only [Finset.sum_range_one, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, zero_add, Nat.factorial_one, pow_one, mul_one]; ring
  | succ m hm ih =>
    have hibp1 := ibp_trig_div_pow_Ioi hx (by omega : 2 ≤ 2 * m + 1) hkm hhm hbk hbh hdh
    have hibp2 := ibp_trig_div_pow_Ioi hx (by omega : 2 ≤ 2 * m + 2) hhm hmk_m hbh hmk_b hmk_d
    rw [ih, hibp1, hibp2, show ∫ u in Ioi x, -k u / u ^ (2 * m + 2 + 1) =
        -∫ u in Ioi x, k u / u ^ (2 * m + 2 + 1) by simp only [neg_div]; exact integral_neg _,
      Finset.sum_range_succ, Finset.sum_range_succ, show 2 * (m + 1) = 2 * m + 2 by omega,
      show 2 * m + 1 + 1 = 2 * m + 2 by omega, show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega,
      show ((2 * m + 2 : ℕ).factorial : ℝ) = ((2 * m + 1 : ℕ).factorial : ℝ) * (2 * m + 2 : ℝ)
        by rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring,
      show ((2 * m + 1 : ℕ).factorial : ℝ) = ((2 * m : ℕ).factorial : ℝ) * (2 * m + 1 : ℝ) by
        rw [Nat.factorial_succ]; push_cast; ring,
      pow_succ' x (2 * m + 1), pow_succ' x (2 * m), pow_succ (-1 : ℝ) m]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hx.ne', pow_ne_zero (2 * m) hx.ne', pow_ne_zero (2 * m + 1) hx.ne']; ring

private lemma sineIntegral_sub_first_term {x : ℝ} (hx : 0 < x) :
    Real.sineIntegral x = π / 2 - Real.cos x / x + ∫ u in Ioi x, Real.cos u / u ^ 2 := by
  have hint := intervalIntegral_tendsto_integral_Ioi x
    (integrableOn_trig_div_pow_Ioi hx le_rfl Real.continuous_cos.measurable Real.abs_cos_le_one)
    tendsto_id
  have hcos : Tendsto (fun R : ℝ ↦ Real.cos R / R) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R : ℝ ↦ (1 : ℝ) / R) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one R) hR.le
  have hibp : ∀ R ≥ x, Real.sineIntegral R - Real.sineIntegral x =
      Real.cos x / x - Real.cos R / R - ∫ u in x..R, Real.cos u / u ^ 2 := fun R hR ↦ by
    have hpos : ∀ u ∈ uIcc x R, u ≠ 0 := fun u hu ↦ (hx.trans_le ((uIcc_of_le hR ▸ hu).1)).ne'
    have hdiff : Real.sineIntegral R - Real.sineIntegral x = ∫ u in x..R, Real.sin u / u := by
      rw [Real.sineIntegral_def, Real.sineIntegral_def,
        ← intervalIntegral.integral_add_adjacent_intervals
          (Real.continuous_sinc.intervalIntegrable 0 x)
          (Real.continuous_sinc.intervalIntegrable x R), add_sub_cancel_left]
      exact intervalIntegral.integral_congr fun u hu ↦ Real.sinc_of_ne_zero (hpos u hu)
    have h1 : IntervalIntegrable (fun u : ℝ ↦ Real.sin u / u) volume x R :=
      (Real.continuous_sin.continuousOn.div continuousOn_id hpos).intervalIntegrable
    have h2 : IntervalIntegrable (fun u : ℝ ↦ Real.cos u / u ^ 2) volume x R :=
      (Real.continuous_cos.continuousOn.div (continuous_pow 2).continuousOn
        (fun u hu ↦ pow_ne_zero 2 (hpos u hu))).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -Real.cos u / u)
      (fun u hu ↦ ((Real.hasDerivAt_cos u).fun_neg.fun_div (hasDerivAt_id u)
        (hpos u hu)).congr_deriv (by simp only [id_eq]; field_simp [hpos u hu]; ring)) (h1.add h2)
    rw [intervalIntegral.integral_add h1 h2, neg_div, neg_div] at hftc; rw [hdiff]; linarith
  linarith [tendsto_nhds_unique (Real.tendsto_sineIntegral_atTop.sub_const (Real.sineIntegral x))
    (((tendsto_const_nhds.sub hcos).sub hint).congr'
      ((eventually_ge_atTop x).mono fun R hR ↦ (hibp R hR).symm))]

private lemma abs_trig_series_rem_le {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hbf : ∀ u, |f u| ≤ 1)
    (hbg : ∀ u, |g u| ≤ 1) (hd : ∀ u, HasDerivAt g (f u) u) :
    |(-1 : ℝ) ^ N * ((2 * N).factorial : ℝ) * ∫ u in Ioi x, f u / u ^ (2 * N + 1)| ≤
      2 * ((2 * N).factorial : ℝ) / x ^ (2 * N + 1) := by
  have hr := abs_integral_trig_div_pow_le_two_div hx (by omega : 2 ≤ 2 * N + 1) hf hg hbf hbg hd
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans_eq (by ring)

private lemma isBigO_sub_of_abs_le {f g : ℝ → ℝ} {C : ℝ} {k : ℕ}
    (hb : ∀ x, 0 < x → |f x - g x| ≤ C / x ^ k) :
    (fun x ↦ f x - g x) =O[atTop] (fun x ↦ 1 / x ^ k) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos one_pos (pow_pos hx _)), mul_one_div]
  exact hb x hx

/-- Exact `N`-term asymptotic expansion `(2384)` of `Real.sineIntegral` with
integral remainder. -/
theorem sineIntegral_asymptotic_series {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    Real.sineIntegral x =
      sineIntegralAsymp N x -
        (-1 : ℝ) ^ N * ((2 * N).factorial : ℝ) * ∫ u in Ioi x, Real.sin u / u ^ (2 * N + 1) := by
  have hbase := trig_asymptotic_series (h := fun u ↦ -Real.cos u) (k := Real.sin)
    Real.continuous_cos.measurable.neg Real.continuous_sin.measurable
    (fun u ↦ by simpa using Real.abs_cos_le_one u) Real.abs_sin_le_one
    (fun u ↦ (Real.hasDerivAt_cos u).fun_neg.congr_deriv (neg_neg _))
    (fun u ↦ (Real.hasDerivAt_sin u).congr_deriv (neg_neg _).symm) hN hx
  rw [sineIntegral_sub_first_term hx, sineIntegralAsymp_apply]
  rw [show ∫ u in Ioi x, -Real.cos u / u ^ 2 = -∫ u in Ioi x, Real.cos u / u ^ 2 by
    simp only [neg_div]; exact integral_neg _, neg_div] at hbase; linarith

/-- Explicit remainder bound for `sineIntegralAsymp`:
`|Si(x) - sineIntegralAsymp N x| ≤ 2 * (2N)! / x ^ (2N + 1)` for `1 ≤ N`, `x > 0`. -/
theorem abs_sineIntegral_sub_asymptotic_le {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    |Real.sineIntegral x - sineIntegralAsymp N x| ≤
      2 * ((2 * N).factorial : ℝ) / x ^ (2 * N + 1) := by
  rw [sineIntegral_asymptotic_series hN hx, sub_sub_cancel_left, abs_neg]
  exact abs_trig_series_rem_le hN hx Real.continuous_sin.measurable
    Real.continuous_cos.neg.measurable Real.abs_sin_le_one
    (fun u ↦ by simpa using Real.abs_cos_le_one u)
    fun u ↦ (Real.hasDerivAt_cos u).fun_neg.congr_deriv (neg_neg _)

/-- `Big-O` asymptotic remainder for `Real.sineIntegral` matching `(2384)`. -/
theorem isBigO_sineIntegral_sub_asymptotic {N : ℕ} (hN : 1 ≤ N) :
    (fun x : ℝ ↦ Real.sineIntegral x - sineIntegralAsymp N x) =O[atTop]
      (fun x : ℝ ↦ 1 / x ^ (2 * N + 1)) :=
  isBigO_sub_of_abs_le fun _ hx ↦ abs_sineIntegral_sub_asymptotic_le hN hx

/-- Exact `N`-term asymptotic expansion of `Real.cosineIntegral` (repaired sign vs `(2394)`). -/
theorem cosineIntegral_asymptotic_series {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    Real.cosineIntegral x =
      cosineIntegralAsymp N x -
        (-1 : ℝ) ^ N * ((2 * N).factorial : ℝ) * ∫ u in Ioi x, Real.cos u / u ^ (2 * N + 1) := by
  rw [Real.cosineIntegral_eq_sin_div_sub_integral hx, cosineIntegralAsymp_apply]
  exact trig_asymptotic_series Real.continuous_sin.measurable Real.continuous_cos.measurable
    Real.abs_sin_le_one Real.abs_cos_le_one Real.hasDerivAt_sin Real.hasDerivAt_cos hN hx

/-- Explicit remainder bound for `cosineIntegralAsymp`:
`|Ci(x) - cosineIntegralAsymp N x| ≤ 2 * (2N)! / x ^ (2N + 1)` for `1 ≤ N`, `x > 0`. -/
theorem abs_cosineIntegral_sub_asymptotic_le {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    |Real.cosineIntegral x - cosineIntegralAsymp N x| ≤
      2 * ((2 * N).factorial : ℝ) / x ^ (2 * N + 1) := by
  rw [cosineIntegral_asymptotic_series hN hx, sub_sub_cancel_left, abs_neg]
  exact abs_trig_series_rem_le hN hx Real.continuous_cos.measurable Real.continuous_sin.measurable
    Real.abs_cos_le_one Real.abs_sin_le_one Real.hasDerivAt_sin

/-- `Big-O` asymptotic remainder for `Real.cosineIntegral`. -/
theorem isBigO_cosineIntegral_sub_asymptotic {N : ℕ} (hN : 1 ≤ N) :
    (fun x : ℝ ↦ Real.cosineIntegral x - cosineIntegralAsymp N x) =O[atTop]
      (fun x : ℝ ↦ 1 / x ^ (2 * N + 1)) :=
  isBigO_sub_of_abs_le fun _ hx ↦ abs_cosineIntegral_sub_asymptotic_le hN hx

/-- Refutation of the flipped overall sign in `(2394)`. -/
theorem erratum_cosineIntegral_asymptotic_sign :
    ¬ ((fun x : ℝ ↦ Real.cosineIntegral x - (Real.cos x / x ^ 2 - Real.sin x / x)) =O[atTop]
      (fun x : ℝ ↦ 1 / x ^ 2)) := by
  rw [Asymptotics.isBigO_iff]; rintro ⟨C, hC⟩
  obtain ⟨R, hR⟩ := eventually_atTop.mp hC; obtain ⟨k, hk⟩ := exists_nat_gt (max R (|C| + 4))
  let x : ℝ := (2 * (k : ℝ) + 1 / 2) * π
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hper : x = π / 2 + (k : ℕ) * (2 * π) := by dsimp [x]; ring
  have hsin : Real.sin x = 1 := by rw [hper, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hcos : Real.cos x = 0 := by rw [hper, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  have hbound := Real.abs_cosineIntegral_sub_sin_div_le hx0
  have hC_x := hR x (by
    dsimp [x]; nlinarith [Real.two_le_pi, (le_max_left R (|C| + 4)).trans_lt hk])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (pow_pos hx0 2)),
    hsin, hcos] at hC_x; rw [hsin] at hbound
  have htri : 2 / x ≤ (C + 2) / x ^ 2 := calc
    2 / x ≤ |2 / x| := le_abs_self _
    _ = |(Real.cosineIntegral x - (0 / x ^ 2 - 1 / x)) - (Real.cosineIntegral x - 1 / x)| := by
        congr 1; ring
    _ ≤ |Real.cosineIntegral x - (0 / x ^ 2 - 1 / x)| + |Real.cosineIntegral x - 1 / x| :=
        abs_sub _ _
    _ ≤ C * (1 / x ^ 2) + 2 / x ^ 2 := by linarith
    _ = (C + 2) / x ^ 2 := by ring
  have hC_b : 2 * x ≤ C + 2 := by
    nlinarith [pow_pos hx0 2, show (2 / x) * x ^ 2 = 2 * x by field_simp [hx0.ne'],
      show (C + 2) / x ^ 2 * x ^ 2 = C + 2 by field_simp [hx0.ne']]
  dsimp [x] at hC_b; nlinarith [Real.two_le_pi, (le_max_right R (|C| + 4)).trans_lt hk,
    le_abs_self C]

/-! ### Section 4.3: Quartic / Cubic Central-Force Elliptic Integral `(765)` and `(746)` -/

/-- Derivative identity `(765)` for the elliptic amplitude in Section 4.3. -/
theorem hasDerivAt_legendreF_cubic {r₀ r₁ r₂ r : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁)
    (hr₁₂ : r₁ < r₂) (hr : r ∈ Ioo r₁ r₂) :
    HasDerivAt (fun u ↦ TauCeti.Real.legendreF
        (Real.arcsin √(r₁ * (r₂ - u) / ((r₂ - r₁) * u))) √(r₀ * (r₂ - r₁) / (r₁ * (r₂ - r₀))))
      (-(1 / 2) * √(r₁ * (r₂ - r₀) / (r * (r - r₀) * (r - r₁) * (r₂ - r)))) r := by
  have ⟨hr₀₂, hr₁₂p, hr₁p, hrp⟩ : 0 < r₂ - r₀ ∧ 0 < r₂ - r₁ ∧ 0 < r₁ ∧ 0 < r :=
    ⟨by linarith, by linarith, hr₀.trans hr₀₁, (hr₀.trans hr₀₁).trans hr.1⟩
  let κ := √(r₀ * (r₂ - r₁) / (r₁ * (r₂ - r₀)))
  let s : ℝ → ℝ := fun u ↦ r₁ * (r₂ - u) / ((r₂ - r₁) * u)
  have h1s : 1 - s r = r₂ * (r - r₁) / ((r₂ - r₁) * r) := by
    dsimp [s]; field_simp [hr₁₂p.ne', hrp.ne']; ring
  have hs_d : HasDerivAt s (-(r₁ * r₂) / ((r₂ - r₁) * r ^ 2)) r := by
    refine (((((hasDerivAt_const r r₂).fun_sub (hasDerivAt_id r)).const_mul r₁).div
      ((hasDerivAt_id r).const_mul (r₂ - r₁)) (mul_ne_zero hr₁₂p.ne' hrp.ne'))).congr_deriv ?_
    simp only [id_eq]; field_simp [hr₁₂p.ne', hrp.ne']; ring
  have h1κ : 1 - κ ^ 2 * s r = r₂ * (r - r₀) / ((r₂ - r₀) * r) := by
    dsimp [κ, s]; rw [Real.sq_sqrt (by positivity)]
    field_simp [hr₁₂p.ne', hr₀₂.ne', hrp.ne']; ring
  have hW : 0 < r * (r - r₀) * (r - r₁) * (r₂ - r) :=
    mul_pos (mul_pos (mul_pos hrp (by linarith [hr.1])) (by linarith [hr.1])) (by linarith [hr.2])
  have hprod : s r * (1 - s r) * (1 - κ ^ 2 * s r) =
      (-(r₁ * r₂) / ((r₂ - r₁) * r ^ 2)) ^ 2 * (r * (r - r₀) * (r - r₁) * (r₂ - r)) /
        (r₁ * (r₂ - r₀)) := by
    dsimp [s]; rw [h1s, h1κ]; field_simp [hr₁₂p.ne', hr₀₂.ne', hr₁p.ne', hrp.ne']
  have h1s_pos : 0 < 1 - s r := by
    rw [h1s]; exact div_pos (mul_pos (hr₁p.trans hr₁₂) (by linarith [hr.1])) (mul_pos hr₁₂p hrp)
  have hs'_pos : 0 < (-1 : ℝ) * (-(r₁ * r₂) / ((r₂ - r₁) * r ^ 2)) := by
    rw [show (-1 : ℝ) * (-(r₁ * r₂) / ((r₂ - r₁) * r ^ 2)) =
      r₁ * r₂ / ((r₂ - r₁) * r ^ 2) by ring]
    exact div_pos (mul_pos hr₁p (hr₁p.trans hr₁₂)) (mul_pos hr₁₂p (sq_pos_of_pos hrp))
  simpa only [TauCeti.Real.legendrePi_zero_characteristic, zero_mul, sub_zero, inv_one, one_mul,
    neg_one_mul] using hasDerivAt_legendrePi_arcsin_signed (-1) hs_d
    (div_pos (mul_pos hr₁p (by linarith [hr.2])) (mul_pos hr₁₂p hrp)) (by linarith [h1s_pos])
    (by dsimp [κ]; rw [Real.sq_sqrt (by positivity), div_lt_one (by positivity)]; nlinarith)
    zero_lt_one hprod (by norm_num) hs'_pos hr₁p hr₀₂ hW

/-- Definite elliptic integral `(746)` from Section 4.3. -/
theorem integral_inv_sqrt_quartic_sec43 {r₀ r₁ r₂ r : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁)
    (hr₁₂ : r₁ < r₂) (hr : r ∈ Ioo r₁ r₂) :
    ∫ u in r..r₂, 1 / √(u * (u - r₀) * (u - r₁) * (r₂ - u)) =
      (2 / √(r₁ * (r₂ - r₀))) * TauCeti.Real.legendreF
        (Real.arcsin √(r₁ * (r₂ - r) / ((r₂ - r₁) * r)))
        √(r₀ * (r₂ - r₁) / (r₁ * (r₂ - r₀))) := by
  have ⟨hr₁p, hr₀₂, hr₁₂p⟩ : 0 < r₁ ∧ 0 < r₂ - r₀ ∧ 0 < r₂ - r₁ :=
    ⟨hr₀.trans hr₀₁, by linarith, by linarith⟩
  let κ := √(r₀ * (r₂ - r₁) / (r₁ * (r₂ - r₀)))
  let s : ℝ → ℝ := fun u ↦ r₁ * (r₂ - u) / ((r₂ - r₁) * u)
  let F : ℝ → ℝ :=
    fun u ↦ -(2 / √(r₁ * (r₂ - r₀))) * TauCeti.Real.legendreF (Real.arcsin √(s u)) κ
  have hκ2 : κ ^ 2 < 1 := by
    dsimp [κ]; rw [Real.sq_sqrt (by positivity), div_lt_one (by positivity)]; nlinarith
  have hF : ∀ u ∈ Ioo r r₂, HasDerivAt F (1 / √(u * (u - r₀) * (u - r₁) * (r₂ - u))) u :=
    fun u hu ↦ by
      have hum : u ∈ Ioo r₁ r₂ := ⟨hr.1.trans hu.1, hu.2⟩
      have hu_pos : 0 < u * (u - r₀) * (u - r₁) * (r₂ - u) :=
        mul_pos (mul_pos (mul_pos (hr₁p.trans hum.1) (by linarith [hum.1])) (by linarith [hum.1]))
          (by linarith [hum.2])
      refine ((hasDerivAt_legendreF_cubic hr₀ hr₀₁ hr₁₂ hum).const_mul _).congr_deriv ?_
      rw [Real.sqrt_div (mul_nonneg hr₁p.le hr₀₂.le), Real.sqrt_mul hr₁p.le (r₂ - r₀)]
      field_simp [(Real.sqrt_pos.mpr hr₁p).ne', (Real.sqrt_pos.mpr hr₀₂).ne',
        (Real.sqrt_pos.mpr hu_pos).ne']
  have hg : ContinuousOn (fun u ↦ 1 / √(u * (u - r₀) * (u - r₁))) (Icc r r₂) :=
    continuousOn_const.div (by fun_prop) fun u hu ↦ (Real.sqrt_pos.mpr (mul_pos (mul_pos
      (hr₁p.trans (hr.1.trans_le hu.1)) (by linarith [hu.1, hr.1]))
      (by linarith [hu.1, hr.1]))).ne'
  have hfg : ∀ u ∈ Ioo r r₂, 1 / √(u * (u - r₀) * (u - r₁) * (r₂ - u)) =
      (1 / √(u * (u - r₀) * (u - r₁))) / √(r₂ - u) := fun u hu ↦ by
    rw [Real.sqrt_mul (mul_pos (mul_pos (hr₁p.trans (hr.1.trans hu.1)) (by linarith [hu.1, hr.1]))
      (by linarith [hu.1, hr.1])).le, div_div]
  have hsc : ∀ u, u ≠ 0 → ContinuousAt s u := fun u hu ↦
    ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero hr₁₂p.ne' hu)
  simpa only [F, s, sub_self, mul_zero, zero_div, Real.sqrt_zero, Real.arcsin_zero,
    TauCeti.Real.legendreF_zero, mul_zero, neg_zero, zero_sub, neg_mul, neg_neg] using
    integral_eq_sub_of_rpow_right hr.2 (by fun_prop) hg hfg hF
      (continuousAt_const.mul
        (continuousAt_legendreF_arcsin_sqrt (hsc r (hr₁p.trans hr.1).ne') hκ2))
      (continuousAt_const.mul (continuousAt_legendreF_arcsin_sqrt (hsc r₂ (by linarith)) hκ2))

/-! ### Section 4.4.1: Anti-de Sitter Integrals `(1137)`, `(1143)`, `(1148)` -/

private lemma ads_hasDerivAt_legendrePi {a b ξ s : ℝ} (ha : 0 < a) (hb : 0 < b) (hξ : ξ < 1)
    (hs : s ∈ Ioo (-b) b) :
    HasDerivAt (fun t ↦ TauCeti.Real.legendrePi (Real.arccos (t / b))
        (b / √(a ^ 2 + b ^ 2)) ξ)
      (-(√(a ^ 2 + b ^ 2) / ((1 - ξ * (1 - (s / b) ^ 2)) *
        √((a ^ 2 + s ^ 2) * (b ^ 2 - s ^ 2))))) s := by
  have hab : 0 < a ^ 2 + b ^ 2 := by positivity
  have hκ2 : (b / √(a ^ 2 + b ^ 2)) ^ 2 < 1 := by
    rw [div_pow, Real.sq_sqrt hab.le, div_lt_one hab]; nlinarith [sq_pos_of_pos ha]
  have hbs : 0 < b ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hsq_le : (s / b) ^ 2 ≤ 1 := by
    have := (div_lt_one hb).mpr hs.2; have : -1 < s / b := by rw [lt_div_iff₀ hb]; linarith [hs.1]
    nlinarith
  have h_ac : HasDerivAt (fun t ↦ Real.arccos (t / b)) (-1 / √(b ^ 2 - s ^ 2)) s := by
    have hs1 : s / b ≠ -1 := ((by rw [neg_div, div_self hb.ne'] : (-b) / b = -1) ▸
      div_lt_div_of_pos_right hs.1 hb).ne'
    have hs2 : s / b ≠ 1 := ((div_self hb.ne' : b / b = 1) ▸ div_lt_div_of_pos_right hs.2 hb).ne
    refine ((Real.hasDerivAt_arccos hs1 hs2).comp s
      ((hasDerivAt_id s).div_const b)).congr_deriv ?_
    have hmul : b * √(1 - (s / b) ^ 2) = √(b ^ 2 - s ^ 2) := by
      nth_rw 1 [← Real.sqrt_sq hb.le]; rw [← Real.sqrt_mul (sq_nonneg b)]; congr 1
      field_simp [hb.ne']
    rw [← hmul]; ring
  have h1s : 1 - (b / √(a ^ 2 + b ^ 2)) ^ 2 * √(1 - (s / b) ^ 2) ^ 2 =
      (a ^ 2 + s ^ 2) / (a ^ 2 + b ^ 2) := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hsq_le), div_pow, Real.sq_sqrt hab.le]
    field_simp [hab.ne', hb.ne']; ring
  refine ((TauCeti.Real.hasDerivAt_legendrePi hκ2 hξ (Real.arccos (s / b))).comp s
    h_ac).congr_deriv ?_
  rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt, Real.sin_arccos, h1s,
    Real.sq_sqrt (sub_nonneg.mpr hsq_le), Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity)]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < a ^ 2 + s ^ 2)).ne',
    (Real.sqrt_pos.mpr hbs).ne', (Real.sqrt_pos.mpr hab).ne']

/-- First AdS elliptic integral `(1137)` using `Real.arccos (t / b_t)`. -/
theorem integral_inv_sqrt_biquad_ads {a_t b_t t : ℝ} (ha : 0 < a_t) (hb : 0 < b_t)
    (ht : t ∈ Ioo (-b_t) b_t) :
    ∫ s in t..b_t, 1 / √((a_t ^ 2 + s ^ 2) * (b_t ^ 2 - s ^ 2)) =
      TauCeti.Real.legendreF (Real.arccos (t / b_t)) (b_t / √(a_t ^ 2 + b_t ^ 2)) /
        √(a_t ^ 2 + b_t ^ 2) := by
  have hab : 0 < a_t ^ 2 + b_t ^ 2 := by positivity
  have hκ2 : (b_t / √(a_t ^ 2 + b_t ^ 2)) ^ 2 < 1 := by
    rw [div_pow, Real.sq_sqrt hab.le, div_lt_one hab]; nlinarith [sq_pos_of_pos ha]
  let F := fun s ↦ -TauCeti.Real.legendreF (Real.arccos (s / b_t))
    (b_t / √(a_t ^ 2 + b_t ^ 2)) / √(a_t ^ 2 + b_t ^ 2)
  have hF : ∀ s ∈ Ioo t b_t, HasDerivAt F (1 / √((a_t ^ 2 + s ^ 2) * (b_t ^ 2 - s ^ 2))) s :=
    fun s hs ↦ by
      have hd :=
        (ads_hasDerivAt_legendrePi ha hb zero_lt_one ⟨ht.1.trans hs.1, hs.2⟩).neg.div_const
          √(a_t ^ 2 + b_t ^ 2)
      simp only [TauCeti.Real.legendrePi_zero_characteristic, zero_mul, sub_zero, one_mul,
        neg_neg] at hd
      refine hd.congr_deriv ?_; field_simp [(Real.sqrt_pos.mpr hab).ne']
  have hg : ContinuousOn (fun s ↦ 1 / √((a_t ^ 2 + s ^ 2) * (b_t + s))) (Icc t b_t) :=
    continuousOn_const.div (by fun_prop) fun s hs ↦
      (Real.sqrt_pos.mpr (mul_pos (by positivity) (by linarith [ht.1, hs.1]))).ne'
  have hfg : ∀ s ∈ Ioo t b_t, 1 / √((a_t ^ 2 + s ^ 2) * (b_t ^ 2 - s ^ 2)) =
      (1 / √((a_t ^ 2 + s ^ 2) * (b_t + s))) / √(b_t - s) := fun s hs ↦ by
    rw [show (a_t ^ 2 + s ^ 2) * (b_t ^ 2 - s ^ 2) = ((a_t ^ 2 + s ^ 2) * (b_t + s)) * (b_t - s)
      by ring, Real.sqrt_mul (mul_pos (by positivity) (by linarith [ht.1, hs.1])).le, div_div]
  have hcF : Continuous F := ((TauCeti.Real.continuous_legendreF hκ2).comp
    (Real.continuous_arccos.comp (continuous_id.div_const b_t))).neg.div_const _
  simpa only [F, div_self hb.ne', Real.arccos_one, TauCeti.Real.legendreF_zero, neg_zero,
    zero_div, zero_sub, neg_div, neg_neg] using
    integral_eq_sub_of_rpow_right ht.2 (by fun_prop) hg hfg hF hcF.continuousAt hcF.continuousAt

/-- Second AdS elliptic integral `(1143)` using `Real.arccos (t / b_t)`. -/
theorem integral_inv_sub_mul_sqrt_biquad_ads {a_t b_t γ t : ℝ} (ha : 0 < a_t) (hb : 0 < b_t)
    (hγ : b_t ^ 2 < γ) (ht : t ∈ Ioo (-b_t) b_t) :
    ∫ s in t..b_t, 1 / ((s ^ 2 - γ) * √((a_t ^ 2 + s ^ 2) * (b_t ^ 2 - s ^ 2))) =
      -TauCeti.Real.legendrePi (Real.arccos (t / b_t)) (b_t / √(a_t ^ 2 + b_t ^ 2))
        (b_t ^ 2 / (b_t ^ 2 - γ)) / ((γ - b_t ^ 2) * √(a_t ^ 2 + b_t ^ 2)) := by
  have hab : 0 < a_t ^ 2 + b_t ^ 2 := by positivity
  have hγb : 0 < γ - b_t ^ 2 := by linarith
  let κ := b_t / √(a_t ^ 2 + b_t ^ 2); let ξ := b_t ^ 2 / (b_t ^ 2 - γ)
  have hκ2 : κ ^ 2 < 1 := by
    dsimp [κ]; rw [div_pow, Real.sq_sqrt hab.le, div_lt_one hab]; nlinarith [sq_pos_of_pos ha]
  have hξ : ξ < 1 := lt_trans (div_neg_of_pos_of_neg (sq_pos_of_pos hb) (by linarith)) zero_lt_one
  let F := fun s ↦
    TauCeti.Real.legendrePi (Real.arccos (s / b_t)) κ ξ / ((γ - b_t ^ 2) * √(a_t ^ 2 + b_t ^ 2))
  have hF : ∀ s ∈ Ioo t b_t,
      HasDerivAt F (1 / ((s ^ 2 - γ) * √((a_t ^ 2 + s ^ 2) * (b_t ^ 2 - s ^ 2)))) s :=
    fun s hs ↦ by
      have hsm : s ∈ Ioo (-b_t) b_t := ⟨ht.1.trans hs.1, hs.2⟩
      refine ((ads_hasDerivAt_legendrePi ha hb hξ hsm).div_const _).congr_deriv ?_
      rw [show 1 - ξ * (1 - (s / b_t) ^ 2) = (γ - s ^ 2) / (γ - b_t ^ 2) by
        dsimp [ξ]; field_simp [hγb.ne', (by linarith : b_t ^ 2 - γ ≠ 0), hb.ne']; ring]
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < a_t ^ 2 + s ^ 2)).ne',
        (Real.sqrt_pos.mpr (by nlinarith [hsm.1, hsm.2] : 0 < b_t ^ 2 - s ^ 2)).ne',
        (Real.sqrt_pos.mpr hab).ne', hγb.ne', (by nlinarith [hsm.1, hsm.2] : γ - s ^ 2 ≠ 0),
        (by nlinarith [hsm.1, hsm.2] : s ^ 2 - γ ≠ 0)]; ring
  have hg : ContinuousOn (fun s ↦ 1 / ((s ^ 2 - γ) * √((a_t ^ 2 + s ^ 2) * (b_t + s))))
      (Icc t b_t) := continuousOn_const.div (by fun_prop) fun s hs ↦
    mul_ne_zero (by nlinarith [ht.1, hs.1, hs.2])
      (Real.sqrt_pos.mpr (mul_pos (by positivity) (by linarith [ht.1, hs.1]))).ne'
  have hfg : ∀ s ∈ Ioo t b_t, 1 / ((s ^ 2 - γ) * √((a_t ^ 2 + s ^ 2) * (b_t ^ 2 - s ^ 2))) =
      (1 / ((s ^ 2 - γ) * √((a_t ^ 2 + s ^ 2) * (b_t + s)))) / √(b_t - s) := fun s hs ↦ by
    rw [show (a_t ^ 2 + s ^ 2) * (b_t ^ 2 - s ^ 2) = ((a_t ^ 2 + s ^ 2) * (b_t + s)) * (b_t - s)
      by ring, Real.sqrt_mul (mul_pos (by positivity) (by linarith [ht.1, hs.1])).le,
      ← mul_assoc, div_div]
  have hcF : Continuous F := ((TauCeti.Real.continuous_legendrePi hκ2 hξ).comp
    (Real.continuous_arccos.comp (continuous_id.div_const b_t))).div_const _
  simpa only [F, div_self hb.ne', Real.arccos_one, TauCeti.Real.legendrePi_zero, zero_div,
    zero_sub, neg_div] using integral_eq_sub_of_rpow_right ht.2 (by fun_prop) hg hfg hF
    hcF.continuousAt hcF.continuousAt

/-- Third AdS elementary inverse-tangent integral `(1148)`. -/
theorem integral_id_div_sub_mul_sqrt_biquad_ads {a_t b_t γ t : ℝ} (ha : 0 < a_t) (hb : 0 < b_t)
    (hγ : b_t ^ 2 < γ) (ht : t ∈ Ioo (-b_t) b_t) :
    ∫ s in t..b_t, s / ((s ^ 2 - γ) * √((a_t ^ 2 + s ^ 2) * (b_t ^ 2 - s ^ 2))) =
      -Real.arctan √((a_t ^ 2 + γ) * (b_t ^ 2 - t ^ 2) / ((γ - b_t ^ 2) * (t ^ 2 + a_t ^ 2))) /
        √((a_t ^ 2 + γ) * (γ - b_t ^ 2)) := by
  have hγb : 0 < γ - b_t ^ 2 := by linarith
  have haγ : 0 < a_t ^ 2 + γ := by linarith [sq_pos_of_pos ha, sq_nonneg b_t, hγ]
  let q := fun s ↦ (a_t ^ 2 + γ) * (b_t ^ 2 - s ^ 2) / ((γ - b_t ^ 2) * (s ^ 2 + a_t ^ 2))
  let K := √((a_t ^ 2 + γ) * (γ - b_t ^ 2)); let F := fun s ↦ Real.arctan √(q s) / K
  have hF : ∀ s ∈ Ioo t b_t,
      HasDerivAt F (s / ((s ^ 2 - γ) * √((a_t ^ 2 + s ^ 2) * (b_t ^ 2 - s ^ 2)))) s :=
    fun s hs ↦ by
      have hsm : s ∈ Ioo (-b_t) b_t := ⟨ht.1.trans hs.1, hs.2⟩
      have hbs : 0 < b_t ^ 2 - s ^ 2 := by nlinarith [hsm.1, hsm.2]
      have hq_d : HasDerivAt q (-2 * s * (a_t ^ 2 + γ) * (a_t ^ 2 + b_t ^ 2) /
          ((γ - b_t ^ 2) * (s ^ 2 + a_t ^ 2) ^ 2)) s := by
        refine ((((hasDerivAt_const s (b_t ^ 2)).fun_sub (hasDerivAt_pow 2 s)).const_mul _).div
          (((hasDerivAt_pow 2 s).add_const (a_t ^ 2)).const_mul (γ - b_t ^ 2))
          (by positivity)).congr_deriv ?_; field_simp [hγb.ne']; ring
      refine ((hasDerivAt_arctan_sqrt hq_d
        (div_pos (mul_pos haγ hbs) (mul_pos hγb (by positivity)))).div_const K).congr_deriv ?_
      have h1q : 1 + q s =
          (a_t ^ 2 + b_t ^ 2) * (γ - s ^ 2) / ((γ - b_t ^ 2) * (s ^ 2 + a_t ^ 2)) := by
        dsimp [q]; field_simp [hγb.ne']; ring
      have hKq : K * √(q s) =
          (a_t ^ 2 + γ) * √((a_t ^ 2 + s ^ 2) * (b_t ^ 2 - s ^ 2)) / (s ^ 2 + a_t ^ 2) := by
        dsimp [K, q]; rw [← Real.sqrt_mul (by positivity)]
        rw [show (a_t ^ 2 + γ) * (γ - b_t ^ 2) *
            ((a_t ^ 2 + γ) * (b_t ^ 2 - s ^ 2) / ((γ - b_t ^ 2) * (s ^ 2 + a_t ^ 2))) =
            (a_t ^ 2 + γ) ^ 2 * ((a_t ^ 2 + s ^ 2) * (b_t ^ 2 - s ^ 2)) / (s ^ 2 + a_t ^ 2) ^ 2 by
          field_simp [hγb.ne']; ring, Real.sqrt_div (by positivity),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq haγ.le,
          Real.sqrt_sq (by positivity : 0 ≤ s ^ 2 + a_t ^ 2), mul_div_assoc]
      rw [h1q, div_div, mul_assoc _ (√(q s)) K, mul_comm (√(q s)) K, hKq]
      field_simp [hγb.ne', (by positivity : a_t ^ 2 + b_t ^ 2 ≠ 0), haγ.ne',
        (by nlinarith [hsm.1, hsm.2] : γ - s ^ 2 ≠ 0),
        (by nlinarith [hsm.1, hsm.2] : s ^ 2 - γ ≠ 0),
        (Real.sqrt_pos.mpr (by positivity : 0 < (a_t ^ 2 + s ^ 2) * (b_t ^ 2 - s ^ 2))).ne']; ring
  have hg : ContinuousOn (fun s ↦ s / ((s ^ 2 - γ) * √((a_t ^ 2 + s ^ 2) * (b_t + s))))
      (Icc t b_t) := continuousOn_id.div (by fun_prop) fun s hs ↦
    mul_ne_zero (by nlinarith [ht.1, hs.1, hs.2])
      (Real.sqrt_pos.mpr (mul_pos (by positivity) (by linarith [ht.1, hs.1]))).ne'
  have hfg : ∀ s ∈ Ioo t b_t, s / ((s ^ 2 - γ) * √((a_t ^ 2 + s ^ 2) * (b_t ^ 2 - s ^ 2))) =
      (s / ((s ^ 2 - γ) * √((a_t ^ 2 + s ^ 2) * (b_t + s)))) / √(b_t - s) := fun s hs ↦ by
    rw [show (a_t ^ 2 + s ^ 2) * (b_t ^ 2 - s ^ 2) = ((a_t ^ 2 + s ^ 2) * (b_t + s)) * (b_t - s)
      by ring, Real.sqrt_mul (mul_pos (by positivity) (by linarith [ht.1, hs.1])).le,
      ← mul_assoc, div_div]
  have hcF : Continuous F := (Real.continuous_arctan.comp (Real.continuous_sqrt.comp
    ((continuous_const.mul (continuous_const.sub (continuous_pow 2))).div
      (continuous_const.mul ((continuous_pow 2).add continuous_const)) fun x ↦
      (mul_pos hγb (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos ha))).ne'))).div_const K
  simpa only [F, q, sub_self, mul_zero, zero_div, Real.sqrt_zero, Real.arctan_zero,
    zero_sub, neg_div] using
    integral_eq_sub_of_rpow_right ht.2 (by fun_prop) hg hfg hF hcF.continuousAt hcF.continuousAt

/-! ### Section 4.4.2: de Sitter Integrals `(1417)`, `(1441)`, `(1442)`, `(1454)`, `(1541)` -/

private lemma ds_κ_sq_lt_one {r₀ r₁ r₂ r₃ : ℝ} (hr₀ : r₀ < 0) (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) :
    √((r₂ - r₁) * (r₃ - r₀) / ((r₃ - r₁) * (r₂ - r₀))) ^ 2 < 1 := by
  rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) (by linarith))
    (mul_nonneg (by linarith) (by linarith))), div_lt_one (mul_pos (by linarith) (by linarith))]
  nlinarith

private lemma hasDerivAt_ds_left_pi {r₀ r₁ r₂ r₃ r ξ : ℝ} (hr₀ : r₀ < 0) (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂) (hξ : ξ < 1) :
    HasDerivAt (fun u ↦ TauCeti.Real.legendrePi
        (Real.arcsin √((r₂ - r₀) * (u - r₁) / ((r₂ - r₁) * (u - r₀))))
        √((r₂ - r₁) * (r₃ - r₀) / ((r₃ - r₁) * (r₂ - r₀))) ξ)
      ((1 - ξ * ((r₂ - r₀) * (r - r₁) / ((r₂ - r₁) * (r - r₀))))⁻¹ *
        ((1 / 2) * √((r₂ - r₀) * (r₃ - r₁) /
          ((r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r))))) r := by
  have ⟨hr₀₁, hr₀₂, hr₀₃, hr₁₂p, hr₁₃⟩ :
      0 < r₁ - r₀ ∧ 0 < r₂ - r₀ ∧ 0 < r₃ - r₀ ∧ 0 < r₂ - r₁ ∧ 0 < r₃ - r₁ :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have ⟨hrr₀, hrr₁, hr₂r, hr₃r⟩ : 0 < r - r₀ ∧ 0 < r - r₁ ∧ 0 < r₂ - r ∧ 0 < r₃ - r :=
    ⟨by linarith [hr.1], by linarith [hr.1], by linarith [hr.2], by linarith [hr.2]⟩
  have hW : 0 < (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r) := by positivity
  let κ := √((r₂ - r₁) * (r₃ - r₀) / ((r₃ - r₁) * (r₂ - r₀)))
  let s : ℝ → ℝ := fun u ↦ (r₂ - r₀) * (u - r₁) / ((r₂ - r₁) * (u - r₀))
  have h1s : 1 - s r = (r₁ - r₀) * (r₂ - r) / ((r₂ - r₁) * (r - r₀)) := by
    dsimp [s]; field_simp [hr₁₂p.ne', hrr₀.ne']; ring
  have h1κ : 1 - κ ^ 2 * s r = (r₁ - r₀) * (r₃ - r) / ((r₃ - r₁) * (r - r₀)) := by
    dsimp [κ, s]; rw [Real.sq_sqrt (by positivity)]
    field_simp [hr₁₂p.ne', hr₁₃.ne', hr₀₂.ne', hrr₀.ne']; ring
  have hprod : s r * (1 - s r) * (1 - κ ^ 2 * s r) =
      ((r₂ - r₀) * (r₁ - r₀) / ((r₂ - r₁) * (r - r₀) ^ 2)) ^ 2 *
        ((r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r)) / ((r₂ - r₀) * (r₃ - r₁)) := by
    dsimp [s]; rw [h1s, h1κ]; field_simp [hr₁₂p.ne', hr₁₃.ne', hr₀₂.ne', hrr₀.ne']
  simpa only [one_mul] using hasDerivAt_legendrePi_arcsin_signed 1
    (hasDerivAt_lin_ratio hr₁₂p.ne' (sub_ne_zero.mp hrr₀.ne'))
    (div_pos (mul_pos hr₀₂ hrr₁) (mul_pos hr₁₂p hrr₀))
    (by linarith [show 0 < 1 - s r by rw [h1s]; positivity])
    (ds_κ_sq_lt_one hr₀ hr₁ hr₁₂ hr₂₃) hξ hprod (by norm_num) (by positivity) hr₀₂ hr₁₃ hW

/-- Repaired derivative identity `(1441)` (positive `+1/2` sign) for `F(δ̂(r), κ̂)`. -/
theorem hasDerivAt_legendreF_quartic_ds {r₀ r₁ r₂ r₃ r : ℝ} (hr₀ : r₀ < 0) (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂) :
    HasDerivAt (fun u ↦ TauCeti.Real.legendreF
        (Real.arcsin √((r₂ - r₀) * (u - r₁) / ((r₂ - r₁) * (u - r₀))))
        √((r₂ - r₁) * (r₃ - r₀) / ((r₃ - r₁) * (r₂ - r₀))))
      ((1 / 2) * √((r₂ - r₀) * (r₃ - r₁) / ((r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r)))) r := by
  simpa only [TauCeti.Real.legendrePi_zero_characteristic, zero_mul, sub_zero, inv_one, one_mul]
    using hasDerivAt_ds_left_pi hr₀ hr₁ hr₁₂ hr₂₃ hr zero_lt_one

/-- Refutation of the `-1/2` sign printed in `(1441)`: `d/dr F(δ̂(r), κ̂) > 0` on `(r₁, r₂)`. -/
theorem erratum_dS_deriv_legendreF_neg {r₀ r₁ r₂ r₃ r : ℝ} (hr₀ : r₀ < 0) (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂) :
    deriv (fun u ↦ TauCeti.Real.legendreF
        (Real.arcsin √((r₂ - r₀) * (u - r₁) / ((r₂ - r₁) * (u - r₀))))
        √((r₂ - r₁) * (r₃ - r₀) / ((r₃ - r₁) * (r₂ - r₀)))) r ≠
      -(1 / 2) * √((r₂ - r₀) * (r₃ - r₁) / ((r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r))) := by
  rw [(hasDerivAt_legendreF_quartic_ds hr₀ hr₁ hr₁₂ hr₂₃ hr).deriv]
  have hpos : 0 < √((r₂ - r₀) * (r₃ - r₁) / ((r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r))) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) (by linarith))
      (mul_pos (mul_pos (mul_pos (by linarith [hr.1]) (by linarith [hr.1])) (by linarith [hr.2]))
        (by linarith [hr.2])))
  linarith

/-- Derivative identity `(1442)` for `Π(δ̂(r), κ̂, ξ̂)` in Section 4.4.2. -/
theorem hasDerivAt_legendrePi_quartic_ds {r₀ r₁ r₂ r₃ r : ℝ} (hr₀ : r₀ < 0) (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂) :
    HasDerivAt (fun u ↦ TauCeti.Real.legendrePi
        (Real.arcsin √((r₂ - r₀) * (u - r₁) / ((r₂ - r₁) * (u - r₀))))
        √((r₂ - r₁) * (r₃ - r₀) / ((r₃ - r₁) * (r₂ - r₀)))
        (r₀ * (r₂ - r₁) / (r₁ * (r₂ - r₀))))
      ((r₁ * (r - r₀) / (r * (r₁ - r₀))) *
        ((1 / 2) * √((r₂ - r₀) * (r₃ - r₁) /
          ((r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r))))) r := by
  have hξ : r₀ * (r₂ - r₁) / (r₁ * (r₂ - r₀)) < 1 :=
    lt_trans (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hr₀ (by linarith))
      (mul_pos hr₁ (by linarith))) one_pos
  have h1ξ : 1 - (r₀ * (r₂ - r₁) / (r₁ * (r₂ - r₀))) *
      ((r₂ - r₀) * (r - r₁) / ((r₂ - r₁) * (r - r₀))) = r * (r₁ - r₀) / (r₁ * (r - r₀)) := by
    field_simp [(by linarith : r₂ - r₁ ≠ 0), (by linarith : r₂ - r₀ ≠ 0), hr₁.ne',
      (by linarith [hr.1] : r - r₀ ≠ 0)]; ring
  simpa only [h1ξ, inv_div] using hasDerivAt_ds_left_pi hr₀ hr₁ hr₁₂ hr₂₃ hr hξ

/-- Left de Sitter quartic integral `(1417)`. -/
theorem integral_inv_id_mul_sqrt_quartic_ds_left {r₀ r₁ r₂ r₃ r : ℝ} (hr₀ : r₀ < 0)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂) :
    ∫ τ in r₁..r, 1 / (τ * √((τ - r₀) * (τ - r₁) * (r₂ - τ) * (r₃ - τ))) =
      (2 / (r₀ * r₁ * √((r₃ - r₁) * (r₂ - r₀)))) *
        (r₁ * TauCeti.Real.legendreF
            (Real.arcsin √((r₂ - r₀) * (r - r₁) / ((r₂ - r₁) * (r - r₀))))
            √((r₂ - r₁) * (r₃ - r₀) / ((r₃ - r₁) * (r₂ - r₀))) -
          (r₁ - r₀) * TauCeti.Real.legendrePi
            (Real.arcsin √((r₂ - r₀) * (r - r₁) / ((r₂ - r₁) * (r - r₀))))
            √((r₂ - r₁) * (r₃ - r₀) / ((r₃ - r₁) * (r₂ - r₀)))
            (r₀ * (r₂ - r₁) / (r₁ * (r₂ - r₀)))) := by
  have ⟨hr₀₂, hr₁₃⟩ : 0 < r₂ - r₀ ∧ 0 < r₃ - r₁ := ⟨by linarith, by linarith⟩
  let κ := √((r₂ - r₁) * (r₃ - r₀) / ((r₃ - r₁) * (r₂ - r₀)))
  let ξ := r₀ * (r₂ - r₁) / (r₁ * (r₂ - r₀))
  let s : ℝ → ℝ := fun u ↦ (r₂ - r₀) * (u - r₁) / ((r₂ - r₁) * (u - r₀))
  let F := fun u ↦ (2 / (r₀ * r₁ * √((r₃ - r₁) * (r₂ - r₀)))) *
    (r₁ * TauCeti.Real.legendreF (Real.arcsin √(s u)) κ -
      (r₁ - r₀) * TauCeti.Real.legendrePi (Real.arcsin √(s u)) κ ξ)
  have hκ2 := ds_κ_sq_lt_one hr₀ hr₁ hr₁₂ hr₂₃
  have hξ : ξ < 1 := lt_trans (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hr₀ (by linarith))
    (mul_pos hr₁ hr₀₂)) one_pos
  have hF : ∀ u ∈ Ioo r₁ r,
      HasDerivAt F (1 / (u * √((u - r₀) * (u - r₁) * (r₂ - u) * (r₃ - u)))) u := fun u hu ↦ by
    have hum : u ∈ Ioo r₁ r₂ := ⟨hu.1, hu.2.trans hr.2⟩
    have hu_pos : 0 < (u - r₀) * (u - r₁) * (r₂ - u) * (r₃ - u) :=
      mul_pos (mul_pos (mul_pos (by linarith [hum.1]) (by linarith [hum.1]))
        (by linarith [hum.2])) (by linarith [hum.2])
    refine ((((hasDerivAt_legendreF_quartic_ds hr₀ hr₁ hr₁₂ hr₂₃ hum).const_mul r₁).sub
      ((hasDerivAt_legendrePi_quartic_ds hr₀ hr₁ hr₁₂ hr₂₃ hum).const_mul (r₁ - r₀))).const_mul
      _).congr_deriv ?_
    rw [Real.sqrt_div (mul_nonneg hr₀₂.le hr₁₃.le), Real.sqrt_mul hr₀₂.le (r₃ - r₁),
      Real.sqrt_mul hr₁₃.le (r₂ - r₀)]
    field_simp [hr₀.ne, hr₁.ne', (by linarith : r₁ - r₀ ≠ 0), (hr₁.trans hum.1).ne',
      (Real.sqrt_pos.mpr hr₀₂).ne', (Real.sqrt_pos.mpr hr₁₃).ne', (Real.sqrt_pos.mpr hu_pos).ne']
    ring
  have hg : ContinuousOn (fun u ↦ 1 / (u * √((u - r₀) * (r₂ - u) * (r₃ - u)))) (Icc r₁ r) :=
    continuousOn_const.div (by fun_prop) fun u hu ↦ mul_ne_zero (hr₁.trans_le hu.1).ne'
      (Real.sqrt_pos.mpr (mul_pos (mul_pos (by linarith [hu.1]) (by linarith [hu.2, hr.2]))
        (by linarith [hu.2, hr.2]))).ne'
  have hfg : ∀ u ∈ Ioo r₁ r, 1 / (u * √((u - r₀) * (u - r₁) * (r₂ - u) * (r₃ - u))) =
      (1 / (u * √((u - r₀) * (r₂ - u) * (r₃ - u)))) / √(u - r₁) := fun u hu ↦ by
    rw [show (u - r₀) * (u - r₁) * (r₂ - u) * (r₃ - u) =
        ((u - r₀) * (r₂ - u) * (r₃ - u)) * (u - r₁) by ring,
      Real.sqrt_mul (mul_pos (mul_pos (by linarith [hu.1]) (by linarith [hu.2, hr.2]))
        (by linarith [hu.2, hr.2])).le, ← mul_assoc, div_div]
  have hc_at : ∀ u, u ≠ r₀ → ContinuousAt F u := fun u hu ↦
    have hsc : ContinuousAt s u :=
      ContinuousAt.div (by fun_prop) (by fun_prop)
        (mul_ne_zero (by linarith) (sub_ne_zero.mpr hu))
    continuousAt_const.mul (((continuousAt_legendreF_arcsin_sqrt hsc hκ2).const_mul _).sub
      ((continuousAt_legendrePi_arcsin_sqrt hsc hκ2 hξ).const_mul _))
  simpa only [F, s, sub_self, mul_zero, zero_div, Real.sqrt_zero, Real.arcsin_zero,
    TauCeti.Real.legendreF_zero, TauCeti.Real.legendrePi_zero, sub_zero] using
    integral_eq_sub_of_rpow_left hr.1 (by fun_prop) hg hfg hF (hc_at r₁ (by linarith))
      (hc_at r (by linarith [hr.1]))

/-- Right de Sitter quartic integral `(1454)`. -/
theorem integral_inv_id_mul_sqrt_quartic_ds_right {r₀ r₁ r₂ r₃ r : ℝ} (hr₀ : r₀ < 0)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂) :
    ∫ τ in r₂..r, 1 / (τ * √((τ - r₀) * (τ - r₁) * (r₂ - τ) * (r₃ - τ))) =
      -(2 / (r₂ * r₃ * √((r₃ - r₁) * (r₂ - r₀)))) *
        (r₂ * TauCeti.Real.legendreF
            (Real.arcsin √((r₃ - r₁) * (r₂ - r) / ((r₂ - r₁) * (r₃ - r))))
            √((r₂ - r₁) * (r₃ - r₀) / ((r₃ - r₁) * (r₂ - r₀))) +
          (r₃ - r₂) * TauCeti.Real.legendrePi
            (Real.arcsin √((r₃ - r₁) * (r₂ - r) / ((r₂ - r₁) * (r₃ - r))))
            √((r₂ - r₁) * (r₃ - r₀) / ((r₃ - r₁) * (r₂ - r₀)))
            (r₃ * (r₂ - r₁) / (r₂ * (r₃ - r₁)))) := by
  have ⟨hr₀₂, hr₁₂p, hr₁₃, hr₂₃p, hr₂p⟩ :
      0 < r₂ - r₀ ∧ 0 < r₂ - r₁ ∧ 0 < r₃ - r₁ ∧ 0 < r₃ - r₂ ∧ 0 < r₂ :=
    ⟨by linarith, by linarith, by linarith, by linarith, hr₁.trans hr₁₂⟩
  let κ := √((r₂ - r₁) * (r₃ - r₀) / ((r₃ - r₁) * (r₂ - r₀)))
  let ξ := r₃ * (r₂ - r₁) / (r₂ * (r₃ - r₁))
  have hκ2 := ds_κ_sq_lt_one hr₀ hr₁ hr₁₂ hr₂₃
  have hξ : ξ < 1 := by dsimp [ξ]; rw [div_lt_one (mul_pos hr₂p hr₁₃)]; nlinarith
  let s : ℝ → ℝ := fun u ↦ (r₃ - r₁) * (r₂ - u) / ((r₂ - r₁) * (r₃ - u))
  let F := fun u ↦ -(2 / (r₂ * r₃ * √((r₃ - r₁) * (r₂ - r₀)))) *
    (r₂ * TauCeti.Real.legendreF (Real.arcsin √(s u)) κ +
      (r₃ - r₂) * TauCeti.Real.legendrePi (Real.arcsin √(s u)) κ ξ)
  have hF : ∀ u ∈ Ioo r r₂,
      HasDerivAt F (1 / (u * √((u - r₀) * (u - r₁) * (r₂ - u) * (r₃ - u)))) u := fun u hu ↦ by
    have hum : u ∈ Ioo r₁ r₂ := ⟨hr.1.trans hu.1, hu.2⟩
    have ⟨hu₀, hu₁, hr₂u, hr₃u⟩ : 0 < u - r₀ ∧ 0 < u - r₁ ∧ 0 < r₂ - u ∧ 0 < r₃ - u :=
      ⟨by linarith [hum.1], by linarith [hum.1], by linarith [hum.2], by linarith [hum.2]⟩
    have hu_pos : 0 < (u - r₀) * (u - r₁) * (r₂ - u) * (r₃ - u) := by positivity
    have h1s : 1 - s u = (r₃ - r₂) * (u - r₁) / ((r₂ - r₁) * (r₃ - u)) := by
      dsimp [s]; field_simp [hr₁₂p.ne', hr₃u.ne']; ring
    have hs_d : HasDerivAt s (-(r₃ - r₁) * (r₃ - r₂) / ((r₂ - r₁) * (r₃ - u) ^ 2)) u := by
      refine (((((hasDerivAt_const u r₂).fun_sub (hasDerivAt_id u)).const_mul (r₃ - r₁)).div
        (((hasDerivAt_const u r₃).fun_sub (hasDerivAt_id u)).const_mul (r₂ - r₁))
        (mul_ne_zero hr₁₂p.ne' hr₃u.ne'))).congr_deriv ?_
      simp only [id_eq]; field_simp [hr₁₂p.ne', hr₃u.ne']; ring
    have h1ξ : 1 - ξ * s u = (r₃ - r₂) * u / (r₂ * (r₃ - u)) := by
      dsimp [ξ, s]; field_simp [hr₁₂p.ne', hr₁₃.ne', hr₂p.ne', hr₃u.ne']; ring
    have h1κ : 1 - κ ^ 2 * s u = (r₃ - r₂) * (u - r₀) / ((r₂ - r₀) * (r₃ - u)) := by
      dsimp [κ, s]; rw [Real.sq_sqrt (div_nonneg (mul_nonneg hr₁₂p.le (by linarith))
        (mul_nonneg hr₁₃.le hr₀₂.le))]; field_simp [hr₁₂p.ne', hr₁₃.ne', hr₀₂.ne', hr₃u.ne']; ring
    have hprod : s u * (1 - s u) * (1 - κ ^ 2 * s u) =
        (-(r₃ - r₁) * (r₃ - r₂) / ((r₂ - r₁) * (r₃ - u) ^ 2)) ^ 2 *
          ((u - r₀) * (u - r₁) * (r₂ - u) * (r₃ - u)) / ((r₃ - r₁) * (r₂ - r₀)) := by
      dsimp [s]; rw [h1s, h1κ]; field_simp [hr₁₂p.ne', hr₁₃.ne', hr₀₂.ne', hr₃u.ne']
    let hd := fun α2 (hα : α2 < 1) ↦ hasDerivAt_legendrePi_arcsin_signed (-1) hs_d
      (div_pos (mul_pos hr₁₃ hr₂u) (mul_pos hr₁₂p hr₃u))
      (by linarith [show 0 < 1 - s u by rw [h1s]; positivity]) hκ2 hα hprod (by norm_num)
      (by rw [show -1 * (-(r₃ - r₁) * (r₃ - r₂) / ((r₂ - r₁) * (r₃ - u) ^ 2)) =
        (r₃ - r₁) * (r₃ - r₂) / ((r₂ - r₁) * (r₃ - u) ^ 2) by ring]; positivity)
      hr₁₃ hr₀₂ hu_pos
    have hdF := hd 0 zero_lt_one
    simp only [TauCeti.Real.legendrePi_zero_characteristic, zero_mul, sub_zero, inv_one,
      one_mul] at hdF
    refine (((hdF.const_mul r₂).add ((hd ξ hξ).const_mul (r₃ - r₂))).const_mul _).congr_deriv ?_
    rw [h1ξ, Real.sqrt_div (mul_nonneg hr₁₃.le hr₀₂.le)]
    field_simp [hr₂₃p.ne', hr₂p.ne', (hr₂p.trans hr₂₃).ne', (hr₁.trans hum.1).ne',
      (Real.sqrt_pos.mpr (mul_pos hr₁₃ hr₀₂)).ne', (Real.sqrt_pos.mpr hu_pos).ne']; ring
  have hg : ContinuousOn (fun u ↦ 1 / (u * √((u - r₀) * (u - r₁) * (r₃ - u)))) (Icc r r₂) :=
    continuousOn_const.div (by fun_prop) fun u hu ↦
      mul_ne_zero (hr₁.trans (hr.1.trans_le hu.1)).ne'
        (Real.sqrt_pos.mpr (mul_pos (mul_pos (by linarith [hu.1, hr.1])
          (by linarith [hu.1, hr.1])) (by linarith [hu.2]))).ne'
  have hfg : ∀ u ∈ Ioo r r₂, 1 / (u * √((u - r₀) * (u - r₁) * (r₂ - u) * (r₃ - u))) =
      (1 / (u * √((u - r₀) * (u - r₁) * (r₃ - u)))) / √(r₂ - u) := fun u hu ↦ by
    rw [show (u - r₀) * (u - r₁) * (r₂ - u) * (r₃ - u) =
        ((u - r₀) * (u - r₁) * (r₃ - u)) * (r₂ - u) by ring,
      Real.sqrt_mul (mul_pos (mul_pos (by linarith [hu.1, hr.1])
        (by linarith [hu.1, hr.1])) (by linarith [hu.2])).le, ← mul_assoc, div_div]
  have hc_at : ∀ u, u ≠ r₃ → ContinuousAt F u := fun u hu ↦
    have hsc : ContinuousAt s u :=
      ContinuousAt.div (by fun_prop) (by fun_prop)
        (mul_ne_zero hr₁₂p.ne' (sub_ne_zero.mpr hu.symm))
    continuousAt_const.mul (((continuousAt_legendreF_arcsin_sqrt hsc hκ2).const_mul _).add
      ((continuousAt_legendrePi_arcsin_sqrt hsc hκ2 hξ).const_mul _))
  rw [intervalIntegral.integral_symm r r₂]
  simpa only [F, s, sub_self, mul_zero, zero_div, Real.sqrt_zero, Real.arcsin_zero,
    TauCeti.Real.legendreF_zero, TauCeti.Real.legendrePi_zero, add_zero, zero_sub, neg_neg] using
    congrArg Neg.neg (integral_eq_sub_of_rpow_right hr.2 (by fun_prop) hg hfg hF
      (hc_at r (by linarith [hr.2])) (hc_at r₂ (by linarith)))

/-- Degenerate `r₂ = r₃ = r_M` de Sitter critical integral `(1541)`. -/
theorem integral_inv_id_mul_sub_mul_sqrt_ds_critical {r₀ r₁ r_M r : ℝ} (hr₀ : r₀ < 0)
    (hr₁ : 0 < r₁) (hr₁M : r₁ < r_M) (hr : r ∈ Ioo r₁ r_M) :
    ∫ τ in r₁..r, 1 / (τ * (r_M - τ) * √((τ - r₀) * (τ - r₁))) =
      (2 / (r_M * √((-r₀) * r₁))) * Real.arctan √((-r₀) * (r - r₁) / (r₁ * (r - r₀))) +
        (2 / (r_M * √((r_M - r₀) * (r_M - r₁)))) *
          Real.artanh √((r_M - r₀) * (r - r₁) / ((r_M - r₁) * (r - r₀))) := by
  have ⟨hmr₀, hr₀₁, hr_M0, hr_M1⟩ : 0 < -r₀ ∧ 0 < r₁ - r₀ ∧ 0 < r_M - r₀ ∧ 0 < r_M - r₁ :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  let p := fun u ↦ (-r₀) * (u - r₁) / (r₁ * (u - r₀))
  let q := fun u ↦ (r_M - r₀) * (u - r₁) / ((r_M - r₁) * (u - r₀))
  let F := fun u ↦ (2 / (r_M * √((-r₀) * r₁))) * Real.arctan √(p u) +
    (2 / (r_M * √((r_M - r₀) * (r_M - r₁)))) * Real.artanh √(q u)
  have hF : ∀ u ∈ Ioo r₁ r, HasDerivAt F (1 / (u * (r_M - u) * √((u - r₀) * (u - r₁)))) u :=
    fun u hu ↦ by
      have hum : u ∈ Ioo r₁ r_M := ⟨hu.1, hu.2.trans hr.2⟩
      have ⟨hu₀, hu₁, hMu⟩ : 0 < u - r₀ ∧ 0 < u - r₁ ∧ 0 < r_M - u :=
        ⟨by linarith [hum.1], by linarith [hum.1], by linarith [hum.2]⟩
      have h1q : 1 - q u = (r₁ - r₀) * (r_M - u) / ((r_M - r₁) * (u - r₀)) := by
        dsimp [q]; field_simp [hr_M1.ne', hu₀.ne']; ring
      have h1p : 1 + p u = (r₁ - r₀) * u / (r₁ * (u - r₀)) := by
        dsimp [p]; field_simp [hr₁.ne', hu₀.ne']; ring
      have hp_sq : √(p u) = √((-r₀) * r₁) * √((u - r₀) * (u - r₁)) / (r₁ * (u - r₀)) := by
        dsimp [p]
        rw [show (-r₀) * (u - r₁) / (r₁ * (u - r₀)) =
          ((-r₀) * r₁) * ((u - r₀) * (u - r₁)) / (r₁ * (u - r₀)) ^ 2 by
            field_simp [hr₁.ne', hu₀.ne'],
          Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (mul_pos hr₁ hu₀).le]
      have hq_sq : √(q u) =
          √((r_M - r₀) * (r_M - r₁)) * √((u - r₀) * (u - r₁)) / ((r_M - r₁) * (u - r₀)) := by
        dsimp [q]
        rw [show (r_M - r₀) * (u - r₁) / ((r_M - r₁) * (u - r₀)) =
          ((r_M - r₀) * (r_M - r₁)) * ((u - r₀) * (u - r₁)) / ((r_M - r₁) * (u - r₀)) ^ 2 by
            field_simp [hr_M1.ne', hu₀.ne'],
          Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (mul_pos hr_M1 hu₀).le]
      refine (((hasDerivAt_arctan_sqrt (hasDerivAt_lin_ratio hr₁.ne' (sub_ne_zero.mp hu₀.ne'))
        (div_pos (mul_pos hmr₀ hu₁) (mul_pos hr₁ hu₀))).const_mul _).add
        ((hasDerivAt_artanh_sqrt (hasDerivAt_lin_ratio hr_M1.ne' (sub_ne_zero.mp hu₀.ne'))
          (div_pos (mul_pos hr_M0 hu₁) (mul_pos hr_M1 hu₀))
          (by linarith [show 0 < 1 - q u by rw [h1q]; positivity])).const_mul _)).congr_deriv ?_
      rw [h1p, h1q, hp_sq, hq_sq]
      field_simp [(hr₁.trans hr₁M).ne', hmr₀.ne', hr_M0.ne', hr₀₁.ne', (hr₁.trans hum.1).ne',
        hMu.ne', hu₀.ne', hr₁.ne', hr_M1.ne',
        (Real.sqrt_pos.mpr (mul_pos hmr₀ hr₁)).ne', (Real.sqrt_pos.mpr (mul_pos hr_M0 hr_M1)).ne',
        (Real.sqrt_pos.mpr (mul_pos hu₀ hu₁)).ne']
      rw [show -(r₀ * r₁) = (-r₀) * r₁ by ring,
        Real.sq_sqrt (mul_pos hr_M0 hr_M1).le, Real.sq_sqrt (mul_pos hmr₀ hr₁).le]
      field_simp [hr₀.ne', hmr₀.ne', hr₁.ne']
      rw [div_eq_mul_inv, mul_right_comm r₀ _ r₀⁻¹, mul_inv_cancel₀ hr₀.ne, one_mul]
      ring
  have hg : ContinuousOn (fun u ↦ 1 / (u * (r_M - u) * √(u - r₀))) (Icc r₁ r) :=
    continuousOn_const.div (by fun_prop) fun u hu ↦ mul_ne_zero (mul_ne_zero
      (hr₁.trans_le hu.1).ne' (by linarith [hu.2, hr.2]))
      (Real.sqrt_pos.mpr (by linarith [hu.1])).ne'
  have hfg : ∀ u ∈ Ioo r₁ r, 1 / (u * (r_M - u) * √((u - r₀) * (u - r₁))) =
      (1 / (u * (r_M - u) * √(u - r₀))) / √(u - r₁) := fun u hu ↦ by
    rw [Real.sqrt_mul (by linarith [hu.1]), ← mul_assoc, div_div]
  have hqr1 : q r < 1 := by
    have h1qr : 1 - q r = (r₁ - r₀) * (r_M - r) / ((r_M - r₁) * (r - r₀)) := by
      dsimp [q]; field_simp [hr_M1.ne', (by linarith [hr.1] : r - r₀ ≠ 0)]; ring
    linarith [show 0 < 1 - q r by
      rw [h1qr]; exact div_pos (mul_pos hr₀₁ (by linarith [hr.2]))
        (mul_pos hr_M1 (by linarith [hr.1]))]
  have hcF : ∀ a, a ≠ r₀ → √(q a) ∈ Ioo (-1 : ℝ) 1 → ContinuousAt F a := fun a ha hqmem ↦
    have hp : ContinuousAt p a :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero hr₁.ne' (sub_ne_zero.mpr ha))
    have hq : ContinuousAt q a :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero hr_M1.ne' (sub_ne_zero.mpr ha))
    ((Real.continuous_arctan.continuousAt.comp
      (Real.continuous_sqrt.continuousAt.comp hp)).const_mul _).add
      (((Real.continuousAt_artanh hqmem).comp (x := a)
        (Real.continuous_sqrt.continuousAt.comp hq)).const_mul _)
  simpa only [F, p, q, sub_self, mul_zero, zero_div, Real.sqrt_zero, Real.arctan_zero,
    Real.artanh_zero, add_zero, sub_zero] using integral_eq_sub_of_rpow_left hr.1 (by fun_prop)
    hg hfg hF (hcF r₁ (by linarith) (by simp [q]))
    (hcF r (by linarith [hr.1]) ⟨by linarith [Real.sqrt_nonneg (q r)],
      (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hqr1)⟩)

/-! ### Section 4.7: Quadratic Drag Sine/Cosine Integral `(1873)` -/

/-- Exact evaluation `(1873)` of the quadratic-drag trajectory integral via `Si` and `Ci`. -/
theorem integral_sin_sub_div_sq_drag {α β μ φ₀ φ : ℝ} (hα : α ≠ 0)
    (hξ₀ : 0 < β / α - φ₀) (hξ : 0 < β / α - φ) :
    μ * ∫ η in φ₀..φ, Real.sin (φ - η) / (β - α * η) ^ 2 =
      (μ / α ^ 2) * (Real.sin ((β / α - φ) - (β / α - φ₀)) / (β / α - φ₀) -
        (Real.sineIntegral (β / α - φ) - Real.sineIntegral (β / α - φ₀)) *
          Real.sin (β / α - φ) -
        (Real.cosineIntegral (β / α - φ) - Real.cosineIntegral (β / α - φ₀)) *
          Real.cos (β / α - φ)) := by
  let ξ := β / α - φ
  let Φ := fun η ↦ -(Real.sin (ξ - (β / α - η)) / (β / α - η) +
    Real.sineIntegral (β / α - η) * Real.sin ξ + Real.cosineIntegral (β / α - η) * Real.cos ξ) /
      α ^ 2
  have hu_pos : ∀ η ∈ uIcc φ₀ φ, 0 < β / α - η := fun η hη ↦ by
    rw [mem_uIcc] at hη; rcases hη with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hcont : ContinuousOn (fun η : ℝ ↦ Real.sin (φ - η) / (β - α * η) ^ 2) (uIcc φ₀ φ) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun η hη ↦ pow_ne_zero 2 (by
      rw [show β - α * η = α * (β / α - η) by field_simp [hα]]
      exact mul_ne_zero hα (hu_pos η hη).ne')
  have hderiv : ∀ η ∈ uIcc φ₀ φ, HasDerivAt Φ (Real.sin (φ - η) / (β - α * η) ^ 2) η :=
    fun η hη ↦ by
      let u := β / α - η; have hu : 0 < u := hu_pos η hη
      have hu_d : HasDerivAt (fun t ↦ β / α - t) (-1) η := by
        simpa using (hasDerivAt_const η (β / α)).fun_sub (hasDerivAt_id η)
      have hs_d : HasDerivAt (fun t ↦ Real.sin (ξ - (β / α - t)) / (β / α - t))
          ((Real.cos (ξ - u) * u + Real.sin (ξ - u)) / u ^ 2) η := by
        have hsin : HasDerivAt (fun t ↦ Real.sin (ξ - (β / α - t))) (Real.cos (ξ - u)) η := by
          simpa using
            (((hasDerivAt_const η ξ).fun_sub hu_d).congr_deriv (by ring : (0 : ℝ) - (-1) = 1)).sin
        refine (hsin.div hu_d hu.ne').congr_deriv ?_
        rw [show ξ - (β / α - η) = ξ - u by rfl, show β / α - η = u by rfl]
        field_simp [hu.ne']; ring
      have hsi_d : HasDerivAt (fun t ↦ Real.sineIntegral (β / α - t) * Real.sin ξ)
          (-(Real.sin u / u) * Real.sin ξ) η := by
        refine (((Real.hasDerivAt_sineIntegral u).comp η hu_d).mul_const
          (Real.sin ξ)).congr_deriv ?_
        rw [Real.sinc_of_ne_zero hu.ne']; ring
      have hci_d : HasDerivAt (fun t ↦ Real.cosineIntegral (β / α - t) * Real.cos ξ)
          (-(Real.cos u / u) * Real.cos ξ) η := by
        have hci0 : HasDerivAt Real.cosineIntegral (Real.cos u / u) u :=
          Real.hasDerivAt_cosineIntegral hu.ne'
        have hci : HasDerivAt (fun t ↦ Real.cosineIntegral (β / α - t))
            (-(Real.cos u / u)) η := by
          refine (hci0.comp η hu_d).congr_deriv ?_
          ring
        exact hci.mul_const (Real.cos ξ)
      refine (((hs_d.add hsi_d).add hci_d).neg.div_const (α ^ 2)).congr_deriv ?_
      have hba : β - α * η = α * u := by dsimp [u]; field_simp [hα]
      rw [show φ - η = u - ξ by dsimp [u, ξ]; ring, Real.sin_sub u ξ, hba, Real.cos_sub ξ u,
        Real.sin_sub ξ u]
      field_simp [hα, hu.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp [Φ, ξ]; rw [sub_self, Real.sin_zero, zero_div, zero_add]; ring

/-! ### Section 4.8: Cornell Potential Elliptic Integral `(1968)` and `(1952)` -/

/-- Derivative identity `(1968)` for the Cornell elliptic integral
(with `(r₂ - r)` under sqrt). -/
theorem hasDerivAt_legendrePi_cornell {r₀ r₁ r₂ r : ℝ} (hr₀₁ : r₀ < r₁) (hr₁₂ : r₁ < r₂)
    (hr₁ : 0 < r₁) (hr : r ∈ Ioo r₁ r₂) :
    HasDerivAt (fun u ↦ TauCeti.Real.legendrePi
        (Real.arcsin √((r₂ - u) / (r₂ - r₁))) √((r₂ - r₁) / (r₂ - r₀)) (1 - r₁ / r₂))
      (-(r₂ * √(r₂ - r₀)) / (2 * r * √((r - r₀) * (r - r₁) * (r₂ - r)))) r := by
  have ⟨hr₀₂, hr₁₂p, hr₂p⟩ : 0 < r₂ - r₀ ∧ 0 < r₂ - r₁ ∧ 0 < r₂ :=
    ⟨by linarith, by linarith, hr₁.trans hr₁₂⟩
  have ⟨hrr₀, hrr₁, hr₂r⟩ : 0 < r - r₀ ∧ 0 < r - r₁ ∧ 0 < r₂ - r :=
    ⟨by linarith [hr.1], by linarith [hr.1], by linarith [hr.2]⟩
  let κ := √((r₂ - r₁) / (r₂ - r₀)); let ξ := 1 - r₁ / r₂
  let s : ℝ → ℝ := fun u ↦ (r₂ - u) / (r₂ - r₁)
  have h1s : 1 - s r = (r - r₁) / (r₂ - r₁) := by dsimp [s]; field_simp [hr₁₂p.ne']; ring
  have hs_d : HasDerivAt s (-1 / (r₂ - r₁)) r := by
    simpa [neg_div] using ((hasDerivAt_const r r₂).fun_sub (hasDerivAt_id r)).div_const (r₂ - r₁)
  have h1ξ : 1 - ξ * s r = r / r₂ := by dsimp [ξ, s]; field_simp [hr₂p.ne', hr₁₂p.ne']; ring
  have h1κ : 1 - κ ^ 2 * s r = (r - r₀) / (r₂ - r₀) := by
    dsimp [κ, s]; rw [Real.sq_sqrt (by positivity)]; field_simp [hr₀₂.ne', hr₁₂p.ne']; ring
  have hW : 0 < (r - r₀) * (r - r₁) * (r₂ - r) := by positivity
  have hprod : s r * (1 - s r) * (1 - κ ^ 2 * s r) =
      (-1 / (r₂ - r₁)) ^ 2 * ((r - r₀) * (r - r₁) * (r₂ - r)) / (1 * (r₂ - r₀)) := by
    dsimp [s]; rw [h1s, h1κ, one_mul]; field_simp [hr₁₂p.ne', hr₀₂.ne']
  refine (hasDerivAt_legendrePi_arcsin_signed (-1) hs_d (div_pos hr₂r hr₁₂p)
    (by linarith [show 0 < 1 - s r by rw [h1s]; positivity])
    (by dsimp [κ]; rw [Real.sq_sqrt (by positivity), div_lt_one hr₀₂]; linarith)
    (by linarith [div_pos hr₁ hr₂p]) hprod (by norm_num)
    (by rw [show (-1 : ℝ) * (-1 / (r₂ - r₁)) = 1 / (r₂ - r₁) by ring]; positivity)
    one_pos hr₀₂ hW).congr_deriv ?_
  rw [h1ξ, one_mul, Real.sqrt_div hr₀₂.le]; field_simp [hr₂p.ne', (hr₁.trans hr.1).ne']

/-- Definite Cornell elliptic integral `(1952)`
(covering `r₀ < 0 < r₁ < r₂` and `0 < r₀ < r₁ < r₂`). -/
theorem integral_inv_id_mul_sqrt_cubic_cornell {r₀ r₁ r₂ r : ℝ} (hr₀₁ : r₀ < r₁) (hr₁₂ : r₁ < r₂)
    (hr₁ : 0 < r₁) (hr : r ∈ Ioo r₁ r₂) :
    ∫ u in r..r₂, 1 / (u * √((u - r₀) * (u - r₁) * (r₂ - u))) =
      (2 / (r₂ * √(r₂ - r₀))) * TauCeti.Real.legendrePi
        (Real.arcsin √((r₂ - r) / (r₂ - r₁))) √((r₂ - r₁) / (r₂ - r₀)) (1 - r₁ / r₂) := by
  have hr₀₂ : 0 < r₂ - r₀ := by linarith
  have hr₂p : 0 < r₂ := hr₁.trans hr₁₂
  let κ := √((r₂ - r₁) / (r₂ - r₀)); let ξ := 1 - r₁ / r₂
  let s : ℝ → ℝ := fun u ↦ (r₂ - u) / (r₂ - r₁)
  let F := fun u ↦ -(2 / (r₂ * √(r₂ - r₀))) * TauCeti.Real.legendrePi (Real.arcsin √(s u)) κ ξ
  have hκ2 : κ ^ 2 < 1 := by
    dsimp [κ]; rw [Real.sq_sqrt (div_nonneg (by linarith) hr₀₂.le), div_lt_one hr₀₂]; linarith
  have hξ : ξ < 1 := by dsimp [ξ]; linarith [div_pos hr₁ hr₂p]
  have hF : ∀ u ∈ Ioo r r₂, HasDerivAt F (1 / (u * √((u - r₀) * (u - r₁) * (r₂ - u)))) u :=
    fun u hu ↦ by
      have hum : u ∈ Ioo r₁ r₂ := ⟨hr.1.trans hu.1, hu.2⟩
      have hu_pos : 0 < (u - r₀) * (u - r₁) * (r₂ - u) :=
        mul_pos (mul_pos (by linarith [hum.1]) (by linarith [hum.1])) (by linarith [hum.2])
      refine ((hasDerivAt_legendrePi_cornell hr₀₁ hr₁₂ hr₁ hum).const_mul _).congr_deriv ?_
      field_simp [hr₂p.ne', (Real.sqrt_pos.mpr hr₀₂).ne', (hr₁.trans hum.1).ne',
        (Real.sqrt_pos.mpr hu_pos).ne']
  have hg : ContinuousOn (fun u ↦ 1 / (u * √((u - r₀) * (u - r₁)))) (Icc r r₂) :=
    continuousOn_const.div (by fun_prop) fun u hu ↦
      mul_ne_zero (hr₁.trans (hr.1.trans_le hu.1)).ne'
        (Real.sqrt_pos.mpr (mul_pos (by linarith [hu.1, hr.1, hr₀₁])
          (by linarith [hu.1, hr.1]))).ne'
  have hfg : ∀ u ∈ Ioo r r₂, 1 / (u * √((u - r₀) * (u - r₁) * (r₂ - u))) =
      (1 / (u * √((u - r₀) * (u - r₁)))) / √(r₂ - u) := fun u hu ↦ by
    rw [Real.sqrt_mul (mul_pos (by linarith [hu.1, hr.1, hr₀₁]) (by linarith [hu.1, hr.1])).le,
      ← mul_assoc, div_div]
  have hc_at : ∀ u, ContinuousAt F u := fun u ↦ continuousAt_const.mul
    (continuousAt_legendrePi_arcsin_sqrt ((continuousAt_const.sub continuousAt_id).div_const _)
      hκ2 hξ)
  simpa only [F, s, sub_self, zero_div, Real.sqrt_zero, Real.arcsin_zero,
    TauCeti.Real.legendrePi_zero, mul_zero, neg_zero, zero_sub, neg_mul, neg_neg] using
    integral_eq_sub_of_rpow_right hr.2 (by fun_prop) hg hfg hF (hc_at r) (hc_at r₂)

end Papers.arxiv_2305_04229
