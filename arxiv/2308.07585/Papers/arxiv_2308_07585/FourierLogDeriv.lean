/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Generalized Fourier
   quasicrystals and almost periodic sets", arXiv:2308.07585v1,
   https://arxiv.org/abs/2308.07585. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07585.CanonicalProduct
public import Papers.arxiv_2308_07585.SpectralSeries
public import Papers.arxiv_2308_07585.StripAP

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Mollified Half-Line Exponential Kernel (Proposition 4, Eq. (13))

Formalization of the smooth compactly supported mollifier and mollified half-line exponential
kernel used in Proposition 4 (`main.tex:367-445`) from Section 3 of S. Yu. Favorov,
*"Generalized Fourier quasicrystals and almost periodic sets"* (`arXiv:2308.07585v1`):

* **Mollifier (`mollifier`, `mollifierSchwartz`)**: construction of a symmetric unit-mass smooth
  mollifier supported in `[-1, 1]` and its Fourier transform bounds.
* **Mollified half-line exponential kernel (`mollifiedHalfExp`, `fourier_mollifiedHalfExp`,
  `norm_mollifiedHalfExp_le`)**: convolution of `-2π i e^{2π i z t} 𝟏_{(0, ∞)}(t)` with `φ_ε`,
  its Fourier transform `𝓕 φ(ε ξ) / (z - ξ)`, and piecewise exponential decay bounds uniform
  in `0 < ε ≤ 1`.

## Main declarations

* `Papers.arxiv_2308_07585.mollifier`,
  `Papers.arxiv_2308_07585.mollifierSchwartz`,
  `Papers.arxiv_2308_07585.norm_fourier_mollifierSchwartz_le_one`,
  `Papers.arxiv_2308_07585.exists_fourier_mollifierSchwartz_diff_bound`.
* `Papers.arxiv_2308_07585.mollifiedHalfExp`,
  `Papers.arxiv_2308_07585.fourier_mollifiedHalfExp`,
  `Papers.arxiv_2308_07585.norm_mollifiedHalfExp_le`.

## Source correspondence

* `main.tex` (`arXiv:2308.07585v1`, Equations (10), (11), (13), `main.tex:369,373,389`):
  Section 3 mollifier kernel estimates.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology SchwartzMap FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2308_07585

/-! ### Mollifier Construction and Half-Line Exponential Kernel -/

private noncomputable def mollifierBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def mollifierMass : ℝ :=
  ∫ t : ℝ, mollifierBump t

private lemma mollifierMass_pos : 0 < mollifierMass :=
  mollifierBump.integral_pos

public section

/-- Unit-mass symmetric smooth mollifier supported in `[-1, 1]`. -/
noncomputable def mollifier (t : ℝ) : ℝ :=
  mollifierMass⁻¹ * mollifierBump t

/-- Smoothness (`ContDiff ℝ ∞`) of `mollifier`. -/
lemma mollifier_contDiff : ContDiff ℝ ∞ mollifier :=
  contDiff_const.mul mollifierBump.contDiff

/-- Compact support of `mollifier`. -/
lemma mollifier_hasCompactSupport : HasCompactSupport mollifier := by
  change HasCompactSupport (mollifierMass⁻¹ • (mollifierBump : ℝ → ℝ))
  exact mollifierBump.hasCompactSupport.smul_left

end

private lemma hasCompactSupport_mollifier_div {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (fun s : ℝ ↦ mollifier (s / ε)) := by
  simpa only [Function.comp_def, Homeomorph.coe_mulRight₀, div_eq_mul_inv] using
    mollifier_hasCompactSupport.comp_homeomorph (Homeomorph.mulRight₀ ε⁻¹ (inv_ne_zero hε.ne'))

public section

/-- Vanishing of `mollifier t` for `1 ≤ |t|`. -/
lemma mollifier_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : mollifier t = 0 := by
  have hd : mollifierBump.rOut ≤ dist t 0 := by
    simpa [mollifierBump, Real.dist_eq] using ht
  simp [mollifier, mollifierBump.zero_of_le_dist hd]

/-- Even symmetry `mollifier (-t) = mollifier t`. -/
lemma mollifier_neg (t : ℝ) : mollifier (-t) = mollifier t := by
  simp [mollifier, mollifierBump.neg]

/-- Nonnegativity `0 ≤ mollifier t`. -/
lemma mollifier_nonneg (t : ℝ) : 0 ≤ mollifier t :=
  mul_nonneg (inv_nonneg.2 mollifierMass_pos.le) mollifierBump.nonneg

/-- Unit total integral `∫ t, mollifier t = 1`. -/
lemma integral_mollifier : ∫ t : ℝ, mollifier t = 1 := by
  simp only [mollifier, integral_const_mul, mollifierMass]
  exact inv_mul_cancel₀ mollifierMass_pos.ne'

/-- Complex-valued Schwartz function wrapping `mollifier`. -/
@[expose] noncomputable def mollifierSchwartz : 𝓢(ℝ, ℂ) :=
  (mollifier_hasCompactSupport.comp_left rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp mollifier_contDiff)

/-- Pointwise evaluation of `mollifierSchwartz`. -/
@[simp] theorem mollifierSchwartz_apply (t : ℝ) :
    mollifierSchwartz t = (mollifier t : ℂ) := rfl

/-- The Fourier transform of `mollifierSchwartz` at `0` equals `1`. -/
lemma fourier_mollifierSchwartz_zero : (𝓕 mollifierSchwartz) 0 = 1 := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  simp only [RCLike.inner_apply, conj_trivial, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_smul, mollifierSchwartz_apply]
  have h1 := Complex.ofRealCLM.integral_comp_comm
    (mollifier_contDiff.continuous.integrable_of_hasCompactSupport
      (μ := volume) mollifier_hasCompactSupport)
  simpa [integral_mollifier] using h1

end

private lemma fourier_mollifierSchwartz_neg (ξ : ℝ) :
    (𝓕 mollifierSchwartz) (-ξ) = (𝓕 mollifierSchwartz) ξ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  have hcomp := Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ⟪t, -ξ⟫) * Complex.I) • mollifierSchwartz t) (-1 : ℝ)
  simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hcomp
  rw [← hcomp]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [mollifierSchwartz_apply, mollifier_neg, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  congr 2
  push_cast
  ring

private lemma continuous_mollifier_integrand (z : ℂ) (ε : ℝ) :
    Continuous (fun s : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
      ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ)) :=
  (continuous_const.mul Complex.ofRealCLM.continuous).cexp.mul
    (Complex.ofRealCLM.continuous.comp (continuous_const.mul
      (mollifier_contDiff.continuous.comp (continuous_id.div_const ε))))

private lemma integral_inv_mul_mollifier_div {ε : ℝ} (hε : 0 < ε) :
    (∫ s : ℝ, ε⁻¹ * mollifier (s / ε)) = 1 := by
  have hcomp := Measure.integral_comp_mul_left (fun s : ℝ ↦ mollifier (s / ε)) ε
  simp only [mul_div_cancel_left₀ _ hε.ne', integral_mollifier, smul_eq_mul, abs_inv,
    abs_of_pos hε] at hcomp
  rw [integral_const_mul, ← hcomp]

public section

/-- Uniform bound `‖(𝓕 mollifierSchwartz) ξ‖ ≤ 1`. -/
lemma norm_fourier_mollifierSchwartz_le_one (ξ : ℝ) :
    ‖(𝓕 mollifierSchwartz) ξ‖ ≤ 1 := by
  rw [SchwartzMap.fourier_coe]
  calc ‖(𝓕 (mollifierSchwartz : ℝ → ℂ)) ξ‖
      ≤ ∫ v : ℝ, ‖(mollifierSchwartz : ℝ → ℂ) v‖ := Real.norm_fourier_le_integral_norm _ _
    _ = ∫ v : ℝ, mollifier v := by
        refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
        simp [mollifierSchwartz_apply, abs_of_nonneg (mollifier_nonneg v)]
    _ = 1 := integral_mollifier

/-- Uniform `O(1 / (n + 1))` pairing bound for `(𝓕 mollifierSchwartz) (ε * a_{±(n+1)})`. -/
lemma exists_fourier_mollifierSchwartz_diff_bound {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (n : ℕ), 0 < ε →
      ‖(𝓕 mollifierSchwartz) (ε * a ((n : ℤ) + 1)) -
        (𝓕 mollifierSchwartz) (ε * a (-((n : ℤ) + 1)))‖ ≤
          C / ((n + 1 : ℕ) : ℝ) := by
  let ψ : 𝓢(ℝ, ℂ) := 𝓕 mollifierSchwartz
  obtain ⟨C₀, hC₀, hdec0⟩ := ψ.decay 0 1
  obtain ⟨C₁, hC₁, hdec1⟩ := ψ.decay 1 1
  have hderiv_le0 : ∀ u : ℝ, ‖deriv ψ u‖ ≤ C₀ := fun u ↦ by
    have h := hdec0 u
    rw [pow_zero, one_mul, norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv] at h
    exact h
  have hderiv_le1 : ∀ u : ℝ, |u| * ‖deriv ψ u‖ ≤ C₁ := fun u ↦ by
    have h := hdec1 u
    rw [pow_one, Real.norm_eq_abs, norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv] at h
    exact h
  set d : ℝ := multisetDensity a
  have hd : 0 < d := multisetDensity_pos ha
  obtain ⟨M, hM0, hM⟩ := theorem1_bounded_perturbation ha hmono
  let φ : ℤ → ℝ := fun m ↦ a m - (m : ℝ) / d
  let N₀ : ℕ := ⌈2 * d * (M + 1)⌉₊
  let C_tail : ℝ := 4 * d * M * max C₀ C₁
  let C_head : ℝ := 2 * ((N₀ + 1 : ℕ) : ℝ)
  refine ⟨C_tail + C_head, by positivity, fun ε n hε ↦ ?_⟩
  let k : ℝ := ((n + 1 : ℕ) : ℝ)
  have hkpos : 0 < k := by positivity
  by_cases hn : n < N₀
  · have hkn : k ≤ ((N₀ + 1 : ℕ) : ℝ) := by
      dsimp only [k]; exact_mod_cast (by omega : n + 1 ≤ N₀ + 1)
    calc ‖ψ (ε * a ((n : ℤ) + 1)) - ψ (ε * a (-((n : ℤ) + 1)))‖
        ≤ ‖ψ (ε * a ((n : ℤ) + 1))‖ + ‖ψ (ε * a (-((n : ℤ) + 1)))‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_fourier_mollifierSchwartz_le_one _)
          (norm_fourier_mollifierSchwartz_le_one _)
      _ = 2 := by norm_num
      _ ≤ C_head / k := by
          rw [le_div_iff₀ hkpos]
          dsimp only [C_head]
          nlinarith
      _ ≤ (C_tail + C_head) / k :=
          div_le_div_of_nonneg_right (by linarith [show 0 ≤ C_tail by positivity]) hkpos.le
  · push Not at hn
    have hk_ge : 2 * d * (M + 1) ≤ k := by
      have hfl := Nat.le_ceil (2 * d * (M + 1))
      have hle : (N₀ : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast (by omega : N₀ ≤ n + 1)
      linarith
    have hkd : M + 1 ≤ k / (2 * d) := (le_div_iff₀ (by positivity)).2 (by linarith)
    have hk_half : k / (2 * d) + k / (2 * d) = k / d := by field_simp [hd.ne']; ring
    have hφ1 := abs_le.1 (hM ((n : ℤ) + 1))
    have hφ2 := abs_le.1 (hM (-((n : ℤ) + 1)))
    have ha1 : k / (2 * d) ≤ a ((n : ℤ) + 1) := by
      have h1 : a ((n : ℤ) + 1) = k / d + φ ((n : ℤ) + 1) := by
        dsimp only [φ, k]; push_cast; ring
      linarith
    have ha2 : k / (2 * d) ≤ -a (-((n : ℤ) + 1)) := by
      have h2 : a (-((n : ℤ) + 1)) = -(k / d) + φ (-((n : ℤ) + 1)) := by
        dsimp only [φ, k]; push_cast; ring
      linarith
    let x₁ : ℝ := ε * a ((n : ℤ) + 1)
    let x₂ : ℝ := -(ε * a (-((n : ℤ) + 1)))
    have hx_diff : |x₁ - x₂| ≤ 2 * M * ε := by
      have heq : x₁ - x₂ = ε * (φ ((n : ℤ) + 1) + φ (-((n : ℤ) + 1))) := by
        dsimp only [x₁, x₂, φ]
        push_cast
        ring
      rw [heq, abs_mul, abs_of_pos hε]
      calc ε * |φ ((n : ℤ) + 1) + φ (-((n : ℤ) + 1))|
          ≤ ε * (|φ ((n : ℤ) + 1)| + |φ (-((n : ℤ) + 1))|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) hε.le
        _ ≤ ε * (M + M) := mul_le_mul_of_nonneg_left
            (add_le_add (hM _) (hM _)) hε.le
        _ = 2 * M * ε := by ring
    have heven : ψ (ε * a (-((n : ℤ) + 1))) = ψ x₂ := by
      dsimp only [x₂]
      exact (fourier_mollifierSchwartz_neg _).symm
    rw [heven]
    have htail : ‖ψ x₁ - ψ x₂‖ ≤ C_tail / k := by
      by_cases hsmall : ε * (k / (2 * d)) ≤ 1
      · have hlip := (convex_univ).norm_image_sub_le_of_norm_deriv_le
          (fun u _ ↦ ψ.differentiable.differentiableAt) (fun u _ ↦ hderiv_le0 u)
          (Set.mem_univ x₂) (Set.mem_univ x₁)
        rw [Real.norm_eq_abs] at hlip
        have hε_le : ε ≤ 2 * d / k := by
          rw [le_div_iff₀ hkpos]
          have := (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * d)).2 hsmall
          have hc : ε * (k / (2 * d)) * (2 * d) = ε * k := by field_simp [hd.ne']
          linarith
        calc ‖ψ x₁ - ψ x₂‖
            ≤ C₀ * |x₁ - x₂| := hlip
          _ ≤ max C₀ C₁ * (2 * M * ε) :=
              mul_le_mul (le_max_left _ _) hx_diff (abs_nonneg _) (by positivity)
          _ ≤ max C₀ C₁ * (2 * M * (2 * d / k)) := by gcongr
          _ = C_tail / k := by dsimp only [C_tail]; ring
      · push Not at hsmall
        have hlow_pt : ∀ u ∈ segment ℝ x₂ x₁, ε * (k / (2 * d)) ≤ u := by
          intro u hu
          rw [segment_eq_image] at hu
          obtain ⟨t, ht, rfl⟩ := hu
          have hx₁_ge : ε * (k / (2 * d)) ≤ x₁ := mul_le_mul_of_nonneg_left ha1 hε.le
          have hx₂_ge : ε * (k / (2 * d)) ≤ x₂ := by
            have : x₂ = ε * (-a (-((n : ℤ) + 1))) := by dsimp only [x₂]; ring
            rw [this]
            exact mul_le_mul_of_nonneg_left ha2 hε.le
          dsimp only
          rw [smul_eq_mul, smul_eq_mul]
          nlinarith [ht.1, ht.2]
        have hmv := (convex_segment x₂ x₁).norm_image_sub_le_of_norm_deriv_le
          (fun u _ ↦ ψ.differentiable.differentiableAt)
          (fun u hu ↦ by
            have hu_pos : 0 < u :=
              lt_of_lt_of_le (by positivity : (0 : ℝ) < ε * (k / (2 * d))) (hlow_pt u hu)
            have h1 := hderiv_le1 u
            rw [abs_of_pos hu_pos] at h1
            have h2 : ‖deriv ψ u‖ ≤ C₁ / u := (le_div_iff₀' hu_pos).2 h1
            exact h2.trans (div_le_div_of_nonneg_left hC₁.le (by positivity) (hlow_pt u hu)))
          (right_mem_segment ℝ x₂ x₁) (left_mem_segment ℝ x₂ x₁)
        rw [Real.norm_eq_abs, norm_sub_rev (ψ x₂) (ψ x₁), abs_sub_comm x₂ x₁] at hmv
        calc ‖ψ x₁ - ψ x₂‖
            ≤ (C₁ / (ε * (k / (2 * d)))) * |x₁ - x₂| := hmv
          _ ≤ (max C₀ C₁ / (ε * (k / (2 * d)))) * (2 * M * ε) :=
              mul_le_mul (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
                hx_diff (abs_nonneg _) (by positivity)
          _ = C_tail / k := by
              dsimp only [C_tail]
              field_simp [hε.ne', hd.ne', hkpos.ne']
              ring
    exact htail.trans (div_le_div_of_nonneg_right (by linarith [show 0 ≤ C_head by positivity])
      hkpos.le)

/-- Convolution of `-2π i e^{2π i z t} 𝟏_{(0, ∞)}(t)` with the rescaled mollifier `φ_ε`. -/
@[expose] noncomputable def mollifiedHalfExpFun (z : ℂ) (ε t : ℝ) : ℂ :=
  -2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * z * (t : ℂ)) *
    ∫ s in (-1 : ℝ)..t,
      Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) * ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ)

/-- Defining equation for `mollifiedHalfExpFun`. -/
theorem mollifiedHalfExpFun_def (z : ℂ) (ε t : ℝ) :
    mollifiedHalfExpFun z ε t =
      -2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * z * (t : ℂ)) *
        ∫ s in (-1 : ℝ)..t,
          Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
            ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ) := rfl

/-- Smoothness (`ContDiff ℝ ∞`) of `mollifiedHalfExpFun z ε`. -/
lemma contDiff_mollifiedHalfExpFun (z : ℂ) (ε : ℝ) :
    ContDiff ℝ ∞ (mollifiedHalfExpFun z ε) := by
  let g : ℝ → ℂ := fun s ↦
    Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) * ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.mul
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (mollifier_contDiff.comp (contDiff_id.div_const ε))))
  let G : ℝ → ℂ := fun t ↦ ∫ s in (-1 : ℝ)..t, g s
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.stronglyMeasurableAtFilter _ _)
      hg.continuous.continuousAt
  have hG_smooth : ∀ n : ℕ, ContDiff ℝ (n : ℕ∞ω) G := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact Differentiable.continuous fun t ↦ (hG_deriv t).differentiableAt
    | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hG_deriv t).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
      have hdeq : deriv G = g := funext fun t ↦ (hG_deriv t).deriv
      rw [hdeq]
      exact hg.of_le (mod_cast le_top)
  have hG_inf : ContDiff ℝ ∞ G := contDiff_infty.2 hG_smooth
  refine (contDiff_const.mul ?_).mul hG_inf
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

/-- Vanishing of `mollifiedHalfExpFun z ε t` for `t ≤ -ε`. -/
lemma mollifiedHalfExpFun_eq_zero_of_le_neg_eps {z : ℂ} {ε t : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : t ≤ -ε) :
    mollifiedHalfExpFun z ε t = 0 := by
  have h0 : ∀ s ∈ uIcc (-1 : ℝ) t,
      Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
        ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ) = 0 := by
    intro s hs
    have hs_le : s ≤ -ε := by
      rw [mem_uIcc] at hs
      rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
    have hdiv : 1 ≤ |s / ε| := by
      rw [abs_div, abs_of_pos hε, le_div_iff₀ hε, one_mul]
      exact le_abs.2 (Or.inr (by linarith))
    simp [mollifier_eq_zero_of_one_le hdiv]
  rw [mollifiedHalfExpFun, intervalIntegral.integral_congr h0, intervalIntegral.integral_zero,
    mul_zero]

/-- For `t > 1`, `mollifiedHalfExpFun z ε` agrees locally with a pure complex exponential. -/
lemma mollifiedHalfExpFun_eventuallyEq_exp {z : ℂ} {ε t : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : 1 < t) :
    mollifiedHalfExpFun z ε =ᶠ[𝓝 t]
      fun u : ℝ ↦ (-2 * Real.pi * Complex.I *
        ∫ s in (-1 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
          ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * z * (u : ℂ)) := by
  filter_upwards [Ioi_mem_nhds ht] with u hu
  have hu1 : (1 : ℝ) < u := hu
  let g : ℝ → ℂ := fun s ↦
    Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) * ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ)
  have hg_int : Continuous g := continuous_mollifier_integrand z ε
  have hsplit : (∫ s in (-1 : ℝ)..u, g s) = (∫ s in (-1 : ℝ)..1, g s) + (∫ s in (1 : ℝ)..u, g s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_int.intervalIntegrable _ _) (hg_int.intervalIntegrable _ _)).symm
  have htail0 : (∫ s in (1 : ℝ)..u, g s) = 0 := by
    have h0 : ∀ s ∈ uIcc (1 : ℝ) u, g s = 0 := by
      intro s hs
      rw [uIcc_of_le hu1.le] at hs
      have hdiv : 1 ≤ |s / ε| := by
        rw [abs_div, abs_of_pos hε, le_div_iff₀ hε, one_mul]
        exact (by linarith [hs.1] : ε ≤ s).trans (le_abs_self s)
      simp [g, mollifier_eq_zero_of_one_le hdiv]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  dsimp only [mollifiedHalfExpFun]
  change -2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * z * (u : ℂ)) *
    (∫ s in (-1 : ℝ)..u, g s) = _
  rw [hsplit, htail0, add_zero]
  ring

/-- Rapid Schwartz decay estimate for all derivatives of `mollifiedHalfExpFun z ε`. -/
lemma mollifiedHalfExpFun_decay {z : ℂ} (hz : 0 < z.im) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (k n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, ‖t‖ ^ k * ‖iteratedFDeriv ℝ n (mollifiedHalfExpFun z ε) t‖ ≤ C := by
  have hsmooth := contDiff_mollifiedHalfExpFun z ε
  have hcont_mid : Continuous (fun t : ℝ ↦
      ‖t‖ ^ k * ‖iteratedFDeriv ℝ n (mollifiedHalfExpFun z ε) t‖) :=
    (continuous_norm.pow k).mul (hsmooth.continuous_iteratedFDeriv (mod_cast le_top)).norm
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont_mid.continuousOn
  let c : ℂ := 2 * Real.pi * Complex.I * z
  let C₀ : ℂ := -2 * Real.pi * Complex.I *
    ∫ s in (-1 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
      ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ)
  let tailFn : ℝ → ℂ := fun u ↦ C₀ * Complex.exp (c * (u : ℂ))
  have hderiv_tail : deriv tailFn = fun v : ℝ ↦ c * tailFn v := by
    ext v
    have hd : HasDerivAt tailFn (c * tailFn v) v := by
      have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c v := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul c
      convert h1.cexp.const_mul C₀ using 1
      dsimp only [tailFn]; ring
    exact hd.deriv
  have hiter_eq : ∀ (m : ℕ) (u : ℝ), iteratedDeriv m tailFn u = c ^ m * tailFn u := by
    intro m
    induction m with
    | zero => intro u; simp
    | succ m ih =>
      intro u
      rw [iteratedDeriv_succ', hderiv_tail]
      have hconst : iteratedDeriv m (fun v : ℝ ↦ c * tailFn v) u =
          c * iteratedDeriv m tailFn u := by
        change iteratedDeriv m (c • tailFn) u = c * iteratedDeriv m tailFn u
        rw [iteratedDeriv_const_smul_field, smul_eq_mul]
      rw [hconst, ih u, pow_succ']
      ring
  have hiter_tail : ∀ (m : ℕ) (u : ℝ),
      ‖iteratedFDeriv ℝ m tailFn u‖ ≤ ‖C₀‖ * ‖c‖ ^ m * Real.exp (-2 * Real.pi * z.im * u) := by
    intro m u
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hiter_eq m u, norm_mul, norm_pow]
    have hre : (c * (u : ℂ)).re = -2 * Real.pi * z.im * u := by
      dsimp only [c]; simp [Complex.mul_re]
    have htail_norm : ‖tailFn u‖ = ‖C₀‖ * Real.exp (-2 * Real.pi * z.im * u) := by
      dsimp only [tailFn]
      rw [norm_mul, Complex.norm_exp, hre]
    rw [htail_norm]
    ring_nf
    exact le_rfl
  let α : ℝ := 2 * Real.pi * z.im
  have hα : 0 < α := by positivity
  have hlim0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop hα)
  rw [Metric.tendsto_nhds] at hlim0
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1 (hlim0 1 zero_lt_one)
  let R : ℝ := max (max R₀ 2) 2
  have hcont_seg : Continuous (fun t : ℝ ↦ t ^ k * Real.exp (-α * t)) :=
    (continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (2 : ℝ)) (b := R)).exists_bound_of_continuousOn
    hcont_seg.continuousOn
  let B_pow : ℝ := max (max M₂ 1) (α⁻¹ ^ k)
  refine ⟨max (max M₁ 0) (‖C₀‖ * ‖c‖ ^ n * B_pow), fun t ↦ ?_⟩
  rcases lt_trichotomy t (-2) with ht_neg | ht_eq | ht_gt
  · have hev : mollifiedHalfExpFun z ε =ᶠ[𝓝 t] 0 := by
      filter_upwards [Iio_mem_nhds ht_neg] with u hu
      have hu' : u < -2 := mem_Iio.1 hu
      exact mollifiedHalfExpFun_eq_zero_of_le_neg_eps hε hε1 (by linarith)
    have h0 : ‖iteratedFDeriv ℝ n (0 : ℝ → ℂ) t‖ = 0 := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      cases n with
      | zero => simp
      | succ m => simp
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, h0, mul_zero]
    exact (le_max_right M₁ 0).trans (le_max_left _ _)
  · subst ht_eq
    have h1 := hM₁ (-2) ⟨le_rfl, by norm_num⟩
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))] at h1
    exact (h1.trans (le_max_left _ _)).trans (le_max_left _ _)
  · rcases le_or_gt t 2 with ht_le2 | ht_gt2
    · have h1 := hM₁ t ⟨ht_gt.le, ht_le2⟩
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))] at h1
      exact (h1.trans (le_max_left _ _)).trans (le_max_left _ _)
    · have hev := mollifiedHalfExpFun_eventuallyEq_exp (z := z) hε hε1 (by linarith : 1 < t)
      rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
      have ht_nonneg : 0 ≤ t := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
      have hpow_exp : t ^ k * Real.exp (-2 * Real.pi * z.im * t) ≤ B_pow := by
        have harg_eq : -2 * Real.pi * z.im * t = -α * t := by dsimp only [α]; ring
        rw [harg_eq]
        rcases le_or_gt t R with htR | htR
        · have hb := hM₂ t ⟨ht_gt2.le, htR⟩
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht_nonneg k) (Real.exp_nonneg _))] at hb
          exact (hb.trans (le_max_left _ _)).trans (le_max_left _ _)
        · have hb := hR₀ t ((le_max_left _ _).trans ((le_max_left _ _).trans htR.le))
          simp only [Function.comp_apply, id_eq, Real.dist_eq, sub_zero,
            abs_of_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hα.le ht_nonneg) k)
              (Real.exp_nonneg _))] at hb
          have hrew : (α * t) ^ k * Real.exp (-(α * t)) =
              α ^ k * (t ^ k * Real.exp (-α * t)) := by
            rw [mul_pow, ← neg_mul]; ring
          rw [hrew] at hb
          have hdiv : t ^ k * Real.exp (-α * t) ≤ α⁻¹ ^ k := by
            have h1 : α ^ k * (t ^ k * Real.exp (-α * t)) ≤ 1 := hb.le
            have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (inv_nonneg.2 hα.le) k)
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hα.ne', one_pow, one_mul, mul_one] at h2
            exact h2
          exact hdiv.trans (le_max_right _ _)
      calc t ^ k * ‖iteratedFDeriv ℝ n tailFn t‖
          ≤ t ^ k * (‖C₀‖ * ‖c‖ ^ n * Real.exp (-2 * Real.pi * z.im * t)) :=
            mul_le_mul_of_nonneg_left (hiter_tail n t) (pow_nonneg ht_nonneg k)
        _ = (‖C₀‖ * ‖c‖ ^ n) * (t ^ k * Real.exp (-2 * Real.pi * z.im * t)) := by ring
        _ ≤ (‖C₀‖ * ‖c‖ ^ n) * B_pow :=
            mul_le_mul_of_nonneg_left hpow_exp (by positivity)
        _ ≤ max (max M₁ 0) (‖C₀‖ * ‖c‖ ^ n * B_pow) := le_max_right _ _

/-- Schwartz-space element wrapping `mollifiedHalfExpFun z ε` for `z.im > 0` and `0 < ε ≤ 1`. -/
@[expose] noncomputable def mollifiedHalfExp {z : ℂ} (hz : 0 < z.im) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) : 𝓢(ℝ, ℂ) :=
  ⟨mollifiedHalfExpFun z ε, contDiff_mollifiedHalfExpFun z ε,
    mollifiedHalfExpFun_decay hz hε hε1⟩

/-- Pointwise evaluation of `mollifiedHalfExp`. -/
@[simp] theorem mollifiedHalfExp_apply {z : ℂ} (hz : 0 < z.im) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (t : ℝ) :
    (mollifiedHalfExp hz hε hε1) t = mollifiedHalfExpFun z ε t := rfl

end

private lemma mollifiedHalfExpFun_eq_integral_Iio (z : ℂ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (t : ℝ) :
    mollifiedHalfExpFun z ε t =
      -2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * z * (t : ℂ)) *
        ∫ s in Iio t,
          Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
            ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun s ↦
    Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) * ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ)
  have hg_zero : ∀ s ≤ -1, g s = 0 := by
    intro s hs
    have hdiv : 1 ≤ |s / ε| := by
      rw [abs_div, abs_of_pos hε, le_div_iff₀ hε, one_mul]
      exact le_abs.2 (Or.inr (by linarith))
    simp [g, mollifier_eq_zero_of_one_le hdiv]
  have hint_eq : (∫ s in (-1 : ℝ)..t, g s) = ∫ s in Iio t, g s := by
    rcases le_or_gt t (-1) with ht | ht
    · have h0 : ∀ s ∈ uIcc (-1 : ℝ) t, g s = 0 := by
        intro s hs
        rw [uIcc_of_ge ht] at hs
        exact hg_zero s hs.2
      have h1 : (∫ s in (-1 : ℝ)..t, g s) = 0 := by
        rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
      have h2 : (∫ s in Iio t, g s) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hg_zero s (le_trans (le_of_lt hs) ht)
      rw [h1, h2]
    · rw [intervalIntegral.integral_of_le ht.le]
      have hunion : Iic t = Iic (-1) ∪ Ioc (-1) t := (Iic_union_Ioc_eq_Iic ht.le).symm
      have hint_Iic : IntegrableOn g (Iic t) := by
        have hcont : Continuous g := continuous_mollifier_integrand z ε
        have hsupp : HasCompactSupport g := by
          have h1 :
              HasCompactSupport (Complex.ofReal ∘ (ε⁻¹ • fun s : ℝ ↦ mollifier (s / ε))) :=
            ((hasCompactSupport_mollifier_div hε).smul_left).comp_left Complex.ofReal_zero
          exact h1.mul_left
        exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
      have hIic_Iio : (∫ s in Iio t, g s) = ∫ s in Iic t, g s :=
        integral_Iic_eq_integral_Iio.symm
      rw [hIic_Iio, hunion, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (hint_Iic.mono_set (Iic_subset_Iic.2 (by linarith)))
        (hint_Iic.mono_set Ioc_subset_Iic_self)]
      have h0 : (∫ s in Iic (-1 : ℝ), g s) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hg_zero s hs
      rw [h0, zero_add]
  dsimp only [mollifiedHalfExpFun]
  change -2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * z * (t : ℂ)) *
    (∫ s in (-1 : ℝ)..t, g s) = _
  rw [hint_eq]

public section

/-- Fourier transform `(𝓕 (mollifiedHalfExp hz hε hε1)) ξ =
(𝓕 mollifierSchwartz) (ε * ξ) / (z - ξ)`. -/
lemma fourier_mollifiedHalfExp {z : ℂ} (hz : 0 < z.im) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (ξ : ℝ) :
    (𝓕 (mollifiedHalfExp hz hε hε1)) ξ =
      (𝓕 mollifierSchwartz) (ε * ξ) / (z - (ξ : ℂ)) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  let α : ℝ → ℂ := fun u ↦
    if 0 < u then -2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * z * (u : ℂ))
    else 0
  let ψε : ℝ → ℂ := fun s ↦ ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ)
  have hconv : ∀ t : ℝ, (mollifiedHalfExp hz hε hε1) t = ∫ s : ℝ, α (t - s) * ψε s := by
    intro t
    change mollifiedHalfExpFun z ε t = _
    rw [mollifiedHalfExpFun_eq_integral_Iio z hε hε1 t]
    have hset : (∫ s in Iio t,
        Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) * ψε s) =
        ∫ s : ℝ, (Iio t).indicator (fun s ↦
          Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) * ψε s) s :=
      (integral_indicator measurableSet_Iio).symm
    rw [hset, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hst : s < t
    · have hts : 0 < t - s := sub_pos.2 hst
      simp only [α, ψε, hst, mem_Iio, indicator_of_mem, hts, ↓reduceIte]
      calc -2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * z * (t : ℂ)) *
            (Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) * ψε s)
          = -2 * Real.pi * Complex.I *
              (Complex.exp (2 * Real.pi * Complex.I * z * (t : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ))) * ψε s := by ring
        _ = -2 * Real.pi * Complex.I *
              Complex.exp (2 * Real.pi * Complex.I * z * ((t - s : ℝ) : ℂ)) * ψε s := by
            rw [← Complex.exp_add]; congr 3; push_cast; ring
    · have hts : ¬ 0 < t - s := not_lt.2 (sub_nonpos.2 (not_lt.1 hst))
      simp [α, ψε, hst, hts]
  have hα_m : Measurable α :=
    Measurable.ite measurableSet_Ioi
      ((measurable_const.mul Complex.ofRealCLM.measurable).cexp.const_mul _)
      measurable_const
  have hα_int : Integrable α := by
    have hnorm : Integrable (fun u : ℝ ↦ ‖α u‖) := by
      have hdom : Integrable (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator
          (fun u : ℝ ↦ 2 * Real.pi * Real.exp (-(2 * Real.pi * z.im) * u)) u) :=
        IntegrableOn.integrable_indicator
          ((integrableOn_exp_mul_Ioi (by nlinarith [Real.pi_pos] : -(2 * Real.pi * z.im) < 0)
            0).const_mul (2 * Real.pi)) measurableSet_Ioi
      refine hdom.mono' hα_m.norm.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : 0 < u
      · have hre : (2 * Real.pi * Complex.I * z * (u : ℂ)).re = -(2 * Real.pi * z.im) * u := by
          simp [Complex.mul_re]
        simp only [α, hu, ↓reduceIte, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le,
          Real.norm_of_nonneg (Real.exp_nonneg _), Complex.norm_I, mul_one, Complex.norm_exp, hre,
          mem_Ioi, indicator_of_mem]
        exact le_rfl
      · simp [α, hu]
    exact hnorm.mono' hα_m.aestronglyMeasurable (Eventually.of_forall fun _ ↦ le_rfl)
  have hψε_int : Integrable ψε := by
    have hcont : Continuous ψε :=
      Complex.ofRealCLM.continuous.comp (continuous_const.mul
        (mollifier_contDiff.continuous.comp (continuous_id.div_const ε)))
    have hsupp : HasCompactSupport ψε := by
      change HasCompactSupport (Complex.ofReal ∘ (ε⁻¹ • fun s : ℝ ↦ mollifier (s / ε)))
      exact ((hasCompactSupport_mollifier_div hε).smul_left).comp_left Complex.ofReal_zero
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hprod_int : Integrable (Function.uncurry fun t s : ℝ ↦
      𝐞 (-inner ℝ t ξ) • (α (t - s) * ψε s)) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun t s : ℝ ↦
        𝐞 (-inner ℝ t ξ) • (α (t - s) * ψε s)) := by
      have heq : (Function.uncurry fun t s : ℝ ↦ 𝐞 (-inner ℝ t ξ) • (α (t - s) * ψε s)) =
          fun p : ℝ × ℝ ↦ Complex.exp (↑(-2 * Real.pi * (p.1 * ξ)) * Complex.I) *
            (α (p.1 - p.2) * ψε p.2) := by
        ext ⟨t, s⟩
        simp [Function.uncurry, Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply,
          mul_neg, neg_mul, mul_comm t ξ]
      rw [heq]
      refine Measurable.aestronglyMeasurable ?_
      have hψε_snd : Measurable (fun p : ℝ × ℝ ↦ ψε p.2) :=
        (Complex.ofRealCLM.continuous.comp (continuous_const.mul
          (mollifier_contDiff.continuous.comp (continuous_snd.div_const ε)))).measurable
      exact (((Complex.ofRealCLM.measurable.comp
        (measurable_const.mul (measurable_fst.mul measurable_const))).mul_const
        Complex.I).cexp).mul ((hα_m.comp (measurable_fst.sub measurable_snd)).mul hψε_snd)
    have hnorm_eq : ∀ p : ℝ × ℝ,
        ‖Function.uncurry (fun t s : ℝ ↦ 𝐞 (-inner ℝ t ξ) • (α (t - s) * ψε s)) p‖ =
          ‖α (p.1 - p.2)‖ * ‖ψε p.2‖ := fun p ↦ by
      simp [Function.uncurry, Circle.norm_smul]
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod _ _
    have hconv_int : Integrable (fun p : ℝ × ℝ ↦ ‖α (p.1 - p.2)‖ * ‖ψε p.2‖) := by
      rw [hvol] at hmeas ⊢
      rw [integrable_prod_iff' (hmeas.norm.congr (Eventually.of_forall hnorm_eq))]
      refine ⟨Eventually.of_forall fun s ↦ ?_, ?_⟩
      · simp only [sub_eq_add_neg]
        exact (hα_int.norm.comp_add_right (-s)).mul_const ‖ψε s‖
      · have heq_s : ∀ s : ℝ, ∫ t : ℝ, ‖α (t - s)‖ * ‖ψε s‖ =
            (∫ u : ℝ, ‖α u‖) * ‖ψε s‖ := fun s ↦ by
          rw [integral_mul_const]
          congr 1
          simp only [sub_eq_add_neg]
          exact integral_add_right_eq_self (fun u : ℝ ↦ ‖α u‖) (-s)
        refine (hψε_int.norm.const_mul (∫ u : ℝ, ‖α u‖)).congr
          (Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [← heq_s s]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact hconv_int.mono' hmeas (Eventually.of_forall fun p ↦ (hnorm_eq p).le)
  have hswap : (∫ t : ℝ, 𝐞 (-inner ℝ t ξ) • (mollifiedHalfExp hz hε hε1) t) =
      ∫ s : ℝ, ψε s * (∫ u : ℝ, 𝐞 (-inner ℝ (u + s) ξ) • α u) := by
    have hconv_int : (∫ t : ℝ, 𝐞 (-inner ℝ t ξ) • (mollifiedHalfExp hz hε hε1) t) =
        ∫ t : ℝ, ∫ s : ℝ, 𝐞 (-inner ℝ t ξ) • (α (t - s) * ψε s) := by
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [hconv]
      simp only [Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    rw [hconv_int, integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    have hshift : (∫ t : ℝ, 𝐞 (-inner ℝ t ξ) • (α (t - s) * ψε s)) =
        ∫ u : ℝ, 𝐞 (-inner ℝ (u + s) ξ) • (α u * ψε s) := by
      have h1 := (integral_add_right_eq_self (μ := volume)
        (fun t : ℝ ↦ 𝐞 (-inner ℝ t ξ) • (α (t - s) * ψε s)) s).symm
      simpa only [add_sub_cancel_right] using h1
    dsimp only
    rw [hshift, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  have hinner_u : ∀ s : ℝ, (∫ u : ℝ, 𝐞 (-inner ℝ (u + s) ξ) • α u) =
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (s : ℂ)) / (z - (ξ : ℂ)) := by
    intro s
    have hfactor : (∫ u : ℝ, 𝐞 (-inner ℝ (u + s) ξ) • α u) =
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (s : ℂ)) *
          ∫ u : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ)) * α u := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      simp only [Circle.smul_def, RCLike.inner_apply, conj_trivial, Real.fourierChar_apply,
        smul_eq_mul]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hfactor]
    congr 1
    have hIoi : (∫ u : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ)) * α u) =
        ∫ u in Ioi (0 : ℝ),
          -2 * Real.pi * Complex.I *
            Complex.exp (2 * Real.pi * Complex.I * (z - (ξ : ℂ)) * (u : ℂ)) := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : 0 < u
      · simp only [α, hu, ↓reduceIte, mem_Ioi, indicator_of_mem]
        rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
        congr 2
        ring
      · simp [α, hu]
    rw [hIoi, integral_const_mul]
    let c : ℂ := 2 * Real.pi * Complex.I * (z - (ξ : ℂ))
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')) Complex.I_ne_zero) ?_
      intro h0
      have him := congrArg Complex.im h0
      simp at him
      linarith
    have hc_re : c.re < 0 := by
      dsimp only [c]
      simp [Complex.mul_re]
      nlinarith [Real.pi_pos]
    let F : ℝ → ℂ := fun u ↦ c⁻¹ * Complex.exp (c * (u : ℂ))
    have hF_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (Complex.exp (c * (u : ℂ))) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
      convert h1.cexp.const_mul c⁻¹ using 1
      rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    have hF_int : IntegrableOn (fun u : ℝ ↦ Complex.exp (c * (u : ℂ))) (Ioi (0 : ℝ)) := by
      have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)))
          (volume.restrict (Ioi (0 : ℝ))) :=
        (continuous_const.mul Complex.ofRealCLM.continuous).cexp.aestronglyMeasurable
      refine (integrableOn_exp_mul_Ioi hc_re 0).mono' hmeas (Eventually.of_forall fun u ↦ ?_)
      have hre : (c * (u : ℂ)).re = c.re * u := by simp [Complex.mul_re]
      rw [Complex.norm_exp, hre]
    have hF_lim : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim_norm : Tendsto (fun u : ℝ ↦ ‖c⁻¹‖ * Real.exp (c.re * u)) atTop (𝓝 (‖c⁻¹‖ * 0)) :=
        tendsto_const_nhds.mul
          (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc_re))
      rw [mul_zero] at hlim_norm
      refine hlim_norm.congr fun u ↦ ?_
      have hre : (c * (u : ℂ)).re = c.re * u := by simp [Complex.mul_re]
      simp [F, Complex.norm_exp, hre]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hF_int hF_lim
    rw [hftc]
    simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub, c]
    field_simp [hc_ne]
  rw [hswap]
  simp_rw [hinner_u, ← mul_div_assoc]
  rw [integral_div]
  congr 1
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  have hsub_var : (∫ s : ℝ, ψε s * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (s : ℂ))) =
      ∫ u : ℝ, (mollifier u : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((ε * ξ : ℝ) : ℂ) * (u : ℂ)) := by
    have hcomp := Measure.integral_comp_mul_left
      (fun s : ℝ ↦ ψε s * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (s : ℂ))) ε
    rw [← one_smul ℝ (∫ s : ℝ, ψε s * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (s : ℂ))),
      show (1 : ℝ) = |ε| * |ε⁻¹| by rw [← abs_mul, mul_inv_cancel₀ hε.ne', abs_one],
      mul_smul, ← hcomp, abs_of_pos hε, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [ψε, mul_div_cancel_left₀ _ hε.ne', Complex.real_smul, Complex.ofReal_mul]
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hε.ne',
      Complex.ofReal_one, one_mul]
    congr 2
    ring
  rw [hsub_var]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [Circle.smul_def, RCLike.inner_apply, conj_trivial, Real.fourierChar_apply,
    mollifierSchwartz_apply, smul_eq_mul]
  rw [mul_comm (mollifier u : ℂ)]
  congr 2
  push_cast
  ring

/-- Piecewise exponential domination bound for `‖(mollifiedHalfExp hz hε hε1) t‖` uniform in `ε`. -/
lemma norm_mollifiedHalfExp_le {z : ℂ} (hz : 0 < z.im) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (t : ℝ) :
    ‖(mollifiedHalfExp hz hε hε1) t‖ ≤
      if t ≤ -1 then 0
      else if t ≤ 0 then 2 * Real.pi * Real.exp (4 * Real.pi * z.im)
      else 2 * Real.pi * Real.exp (2 * Real.pi * z.im) * Real.exp (-2 * Real.pi * z.im * t) := by
  change ‖mollifiedHalfExpFun z ε t‖ ≤ _
  have hpi_z : 0 < 2 * Real.pi * z.im := by positivity
  have hint_m : Integrable (fun s : ℝ ↦ ε⁻¹ * mollifier (s / ε)) :=
    ((mollifier_contDiff.continuous.comp
      (continuous_id.div_const ε)).integrable_of_hasCompactSupport
      (hasCompactSupport_mollifier_div hε)).const_mul ε⁻¹
  have hint_c := continuous_mollifier_integrand z ε
  split_ifs with ht1 ht0
  · rw [mollifiedHalfExpFun_eq_zero_of_le_neg_eps hε hε1 (by linarith), norm_zero]
  · have hint_le : ‖∫ s in (-1 : ℝ)..t,
        Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
          ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ)‖ ≤ Real.exp (2 * Real.pi * z.im) := by
      rw [intervalIntegral.integral_of_le (not_le.1 ht1).le]
      have hpos_m : ∀ s : ℝ, 0 ≤ ε⁻¹ * mollifier (s / ε) := fun s ↦
        mul_nonneg (inv_nonneg.2 hε.le) (mollifier_nonneg _)
      calc ‖∫ s in Ioc (-1 : ℝ) t,
              Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
                ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ)‖
          ≤ ∫ s in Ioc (-1 : ℝ) t,
              ‖Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
                ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioc (-1 : ℝ) t, Real.exp (2 * Real.pi * z.im) * (ε⁻¹ * mollifier (s / ε)) := by
            refine setIntegral_mono_on hint_c.norm.integrableOn_Ioc
              (hint_m.const_mul _).integrableOn measurableSet_Ioc fun s _ ↦ ?_
            by_cases hs1 : 1 ≤ |s / ε|
            · simp [mollifier_eq_zero_of_one_le hs1]
            · push Not at hs1
              have hs_lt : s ≤ 1 := by
                rw [abs_div, abs_of_pos hε, div_lt_one hε] at hs1
                linarith [(abs_lt.1 hs1).2]
              have hre : (-2 * Real.pi * Complex.I * z * (s : ℂ)).re = 2 * Real.pi * z.im * s := by
                simp [Complex.mul_re]
              rw [norm_mul, Complex.norm_exp, hre, Complex.norm_real,
                Real.norm_of_nonneg (hpos_m s)]
              exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.2 (by nlinarith)) (hpos_m s)
        _ ≤ ∫ s : ℝ, Real.exp (2 * Real.pi * z.im) * (ε⁻¹ * mollifier (s / ε)) :=
            setIntegral_le_integral (hint_m.const_mul _)
              (Eventually.of_forall fun s ↦ mul_nonneg (Real.exp_pos _).le (hpos_m s))
        _ = Real.exp (2 * Real.pi * z.im) * ∫ s : ℝ, ε⁻¹ * mollifier (s / ε) :=
            integral_const_mul _ _
        _ = Real.exp (2 * Real.pi * z.im) := by
            rw [integral_inv_mul_mollifier_div hε, mul_one]
    have hpre_le : ‖-2 * Real.pi * Complex.I *
        Complex.exp (2 * Real.pi * Complex.I * z * (t : ℂ))‖ ≤
        2 * Real.pi * Real.exp (2 * Real.pi * z.im) := by
      have hre : (2 * Real.pi * Complex.I * z * (t : ℂ)).re = -2 * Real.pi * z.im * t := by
        simp [Complex.mul_re]
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_exp, hre]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by nlinarith [not_le.1 ht1])) (by positivity)
    dsimp only [mollifiedHalfExpFun]
    rw [norm_mul]
    calc _ ≤ (2 * Real.pi * Real.exp (2 * Real.pi * z.im)) * Real.exp (2 * Real.pi * z.im) :=
          mul_le_mul hpre_le hint_le (norm_nonneg _) (by positivity)
      _ = 2 * Real.pi * Real.exp (4 * Real.pi * z.im) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
  · have hint_le : ‖∫ s in (-1 : ℝ)..t,
        Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
          ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ)‖ ≤ Real.exp (2 * Real.pi * z.im) := by
      rw [intervalIntegral.integral_of_le (by linarith [not_le.1 ht0])]
      have hpos_m : ∀ s : ℝ, 0 ≤ ε⁻¹ * mollifier (s / ε) := fun s ↦
        mul_nonneg (inv_nonneg.2 hε.le) (mollifier_nonneg _)
      calc ‖∫ s in Ioc (-1 : ℝ) t,
              Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
                ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ)‖
          ≤ ∫ s in Ioc (-1 : ℝ) t,
              ‖Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
                ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioc (-1 : ℝ) t, Real.exp (2 * Real.pi * z.im) * (ε⁻¹ * mollifier (s / ε)) := by
            refine setIntegral_mono_on hint_c.norm.integrableOn_Ioc
              (hint_m.const_mul _).integrableOn measurableSet_Ioc fun s _ ↦ ?_
            by_cases hs1 : 1 ≤ |s / ε|
            · simp [mollifier_eq_zero_of_one_le hs1]
            · push Not at hs1
              have hs_lt : s ≤ 1 := by
                rw [abs_div, abs_of_pos hε, div_lt_one hε] at hs1
                linarith [(abs_lt.1 hs1).2]
              have hre : (-2 * Real.pi * Complex.I * z * (s : ℂ)).re = 2 * Real.pi * z.im * s := by
                simp [Complex.mul_re]
              rw [norm_mul, Complex.norm_exp, hre, Complex.norm_real,
                Real.norm_of_nonneg (hpos_m s)]
              exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.2 (by nlinarith)) (hpos_m s)
        _ ≤ ∫ s : ℝ, Real.exp (2 * Real.pi * z.im) * (ε⁻¹ * mollifier (s / ε)) :=
            setIntegral_le_integral (hint_m.const_mul _)
              (Eventually.of_forall fun s ↦ mul_nonneg (Real.exp_pos _).le (hpos_m s))
        _ = Real.exp (2 * Real.pi * z.im) * ∫ s : ℝ, ε⁻¹ * mollifier (s / ε) :=
            integral_const_mul _ _
        _ = Real.exp (2 * Real.pi * z.im) := by
            rw [integral_inv_mul_mollifier_div hε, mul_one]
    have hre : (2 * Real.pi * Complex.I * z * (t : ℂ)).re = -2 * Real.pi * z.im * t := by
      simp [Complex.mul_re]
    dsimp only [mollifiedHalfExpFun]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_exp, hre]
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)

end

end Papers.arxiv_2308_07585
