/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Kaslik, Emanuel-Attila Kokovics, Anca
   Radulescu, "Stability of coupled Wilson-Cowan systems with distributed delays",
   arXiv:2307.06628, https://arxiv.org/abs/2307.06628. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06628.HopfBifurcation
public import Papers.arxiv_2307_06628.WeakGammaAnalysis

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Weak Gamma Kernel Stability Region, Transversality, and Stability Regain

Section 3.4 and Appendix 1 stability conclusions of `arXiv:2307.06628` under standard Lean
axioms: `\mathcal{R}_Γ` stability, Case 1/2 polar & critical-delay criteria, Hopf
transversality signs, delay ordering, crossings, and large-delay stability regain.

## Source correspondence & errata
- `main2.tex` L448–485, L728–831 (`\label{region_above_parabola}` through `\label{cyan_region}`).
- L465 prints `\omega` in the denominator; `\omega` cancels from `|\rho \sin \theta|'`.
- L471 omits positive prefactor `\omega^2/(\tilde{τ}^*\|G(\omega)\|^2)`.
- L452, L829–830 tacitly intersect `\mathcal{R}_Γ` with `\mathcal{S}`.
-/

public section

namespace Papers.arxiv_2307_06628

open Complex Filter MeasureTheory Set Topology

private lemma lt_sq_nn' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by nlinarith
private lemma le_sq_nn' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by nlinarith

/-! ### 1. Weak Gamma Stability Region `\mathcal{R}_Γ` -/

/-- Weak Gamma delay-independent stability region `\mathcal{R}_Γ ⊂ \mathcal{S}`. -/
def inWeakGammaRegion (α β : ℝ) : Prop :=
  inNoDelayStabilityRegion α β ∧
    if β ≤ α ^ 2 / 4 then -8 < α ∧ -4 * α - 16 < β
    else β < 16 ∧ α < 2 * (8 - 8 * Real.sqrt (Real.sqrt β) + Real.sqrt β)

/-- Equational characterization of `inWeakGammaRegion`. -/
@[simp] lemma inWeakGammaRegion_iff {α β : ℝ} :
    inWeakGammaRegion α β ↔ inNoDelayStabilityRegion α β ∧
      if β ≤ α ^ 2 / 4 then -8 < α ∧ -4 * α - 16 < β
      else β < 16 ∧ α < 2 * (8 - 8 * Real.sqrt (Real.sqrt β) + Real.sqrt β) := Iff.rfl

/-- Definitional unfolding of `inWeakGammaRegion`. -/
lemma inWeakGammaRegion_def (α β : ℝ) :
    inWeakGammaRegion α β = (inNoDelayStabilityRegion α β ∧
      if β ≤ α ^ 2 / 4 then -8 < α ∧ -4 * α - 16 < β
      else β < 16 ∧ α < 2 * (8 - 8 * Real.sqrt (Real.sqrt β) + Real.sqrt β)) :=
  propext inWeakGammaRegion_iff

/-- Inclusion `\mathcal{R}_Γ ⊂ \mathcal{S}`. -/
theorem inWeakGammaRegion.subset_noDelay {α β : ℝ} (h : inWeakGammaRegion α β) :
    inNoDelayStabilityRegion α β := h.1

/-- Inclusion `\mathcal{R} ⊂ \mathcal{R}_Γ` (`main2.tex` line 454). -/
theorem inDelayIndepRegion.subset_weakGamma {α β : ℝ} (h : inDelayIndepRegion α β) :
    inWeakGammaRegion α β := by
  refine ⟨h.subset_noDelay, ?_⟩; rw [inDelayIndepRegion_iff] at h
  have hα := abs_lt.mp (by linarith : |α| < 2)
  split_ifs with hle
  · exact ⟨by linarith, by linarith [abs_nonneg α]⟩
  · have hβ0 : 0 < β := lt_of_le_of_lt (by positivity) (not_le.mp hle)
    have hs : Real.sqrt β < 1 :=
      lt_sq_nn' zero_le_one (by rw [one_pow, Real.sq_sqrt hβ0.le]; exact h.2)
    set t := Real.sqrt (Real.sqrt β)
    have htsq : t ^ 2 = Real.sqrt β := Real.sq_sqrt (Real.sqrt_nonneg β)
    have ht1 : t < 1 := lt_sq_nn' zero_le_one (by rw [one_pow, htsq]; exact hs)
    have : 1 < 8 - 8 * t + Real.sqrt β := by
      rw [← htsq]; nlinarith [mul_pos (sub_pos.mpr ht1) (by linarith : 0 < 7 - t)]
    exact ⟨by linarith, by linarith⟩

/-- Explicit witnesses showing `\mathcal{R} ⊊ \mathcal{R}_Γ` below and above `β = α² / 4`. -/
theorem inWeakGammaRegion_boundary_witness :
    inWeakGammaRegion (-3) (-2) ∧ ¬ inDelayIndepRegion (-3) (-2) ∧
      inWeakGammaRegion 0 (3 / 2) ∧ ¬ inDelayIndepRegion 0 (3 / 2) := by
  have hs1 : 1 < Real.sqrt (3 / 2) :=
    lt_sq_nn' (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hs2 : Real.sqrt (3 / 2) < 81 / 64 :=
    lt_sq_nn' (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have ht : Real.sqrt (Real.sqrt (3 / 2)) < 9 / 8 :=
    lt_sq_nn' (by norm_num) (by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]; linarith)
  refine ⟨?_, by rw [inDelayIndepRegion_iff]; norm_num, ?_,
    by rw [inDelayIndepRegion_iff]; norm_num⟩
  · rw [inWeakGammaRegion_iff, inNoDelayStabilityRegion_iff,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num) h)]; norm_num
  · rw [inWeakGammaRegion_iff, inNoDelayStabilityRegion_iff,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num))]
    exact ⟨by norm_num, by norm_num, by linarith⟩

/-! ### 2. Polar Form, Critical Delays, and Stability on `\mathcal{R}_Γ` -/

/-- Polar representation `(1 + I * ω)⁻¹ = (1 / √(ω² + 1)) * exp (-I * arctan ω)`. -/
theorem weakGamma_polar (ω : ℝ) :
    (1 + Complex.I * (ω : ℂ))⁻¹ = ((1 / Real.sqrt (ω ^ 2 + 1) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (Real.arctan ω : ℂ))) := by
  set r := Real.sqrt (ω ^ 2 + 1)
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show -(Complex.I * (Real.arctan ω : ℂ)) = ((-Real.arctan ω : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan, Real.sin_arctan,
    show Real.sqrt (1 + ω ^ 2) = r by dsimp [r]; rw [add_comm]]
  refine inv_eq_of_mul_eq_one_right ?_
  have hsq : r ^ 2 = ω ^ 2 + 1 := Real.sq_sqrt (by positivity)
  push_cast; field_simp [hr]; rw [← Complex.ofReal_pow, hsq]; push_cast
  ring_nf; rw [Complex.I_sq]; ring

/-- Case 1 critical delay `\tilde{τ}^*(ω) = ω / √(√β / (ω² + 1) - 1)` (`\eqref{ttau_case1}`). -/
@[expose] noncomputable def weakGammaCase1CritDelay (β ω : ℝ) : ℝ :=
  ω / Real.sqrt (Real.sqrt β / (ω ^ 2 + 1) - 1)

/-- Definitional unfolding of `weakGammaCase1CritDelay`. -/
lemma weakGammaCase1CritDelay_def :
    weakGammaCase1CritDelay = fun β ω ↦ ω / Real.sqrt (Real.sqrt β / (ω ^ 2 + 1) - 1) := rfl

/-- Pointwise evaluation of `weakGammaCase1CritDelay`. -/
@[simp] lemma weakGammaCase1CritDelay_apply (β ω : ℝ) :
    weakGammaCase1CritDelay β ω = ω / Real.sqrt (Real.sqrt β / (ω ^ 2 + 1) - 1) := rfl

private lemma weakGamma_rad_pos_iff {β ω : ℝ} (hβ : 1 < β) (hω : 0 ≤ ω) :
    0 < Real.sqrt β / (ω ^ 2 + 1) - 1 ↔ ω < weakGammaOmegaMax β := by
  have hs1 : 1 ≤ Real.sqrt β :=
    le_sq_nn' (Real.sqrt_nonneg _) (by rw [one_pow, Real.sq_sqrt (by linarith)]; linarith)
  rw [sub_pos, one_lt_div (by positivity), weakGammaOmegaMax_def]
  exact ⟨fun h ↦ lt_sq_nn' (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by linarith)]; linarith),
    fun h ↦ by have := pow_lt_pow_left₀ h hω two_ne_zero
               rw [← weakGammaOmegaMax_def, sq_weakGammaOmegaMax hβ.le] at this; linarith⟩

/-- Positivity of `weakGammaCase1CritDelay β ω` on `(0, ω_max)` when `1 < β`. -/
lemma weakGammaCase1CritDelay_pos {β ω : ℝ} (hβ : 1 < β) (hω₀ : 0 < ω)
    (hω₁ : ω < weakGammaOmegaMax β) : 0 < weakGammaCase1CritDelay β ω :=
  div_pos hω₀ (Real.sqrt_pos.mpr ((weakGamma_rad_pos_iff hβ hω₀.le).mpr hω₁))

/-- Case 2 critical delay `\tilde{τ}^*(ω) = ω²` (`\eqref{ttau_case2}`). -/
@[expose] def weakGammaCase2CritDelay (ω : ℝ) : ℝ := ω ^ 2

/-- Definitional unfolding of `weakGammaCase2CritDelay`. -/
lemma weakGammaCase2CritDelay_def : weakGammaCase2CritDelay = fun ω ↦ ω ^ 2 := rfl

/-- Pointwise evaluation of `weakGammaCase2CritDelay`. -/
@[simp] lemma weakGammaCase2CritDelay_apply (ω : ℝ) : weakGammaCase2CritDelay ω = ω ^ 2 := rfl

/-- Trigonometric form `ω * tan (arctan ω) = weakGammaCase2CritDelay ω`. -/
lemma weakGammaCase2CritDelay_eq_mul_tan (ω : ℝ) :
    ω * Real.tan (Real.arctan ω) = weakGammaCase2CritDelay ω := by
  rw [Real.tan_arctan, ← sq, weakGammaCase2CritDelay_apply]

private lemma weakGamma_rho_bounds (ω : ℝ) :
    0 < 1 / Real.sqrt (ω ^ 2 + 1) ∧ 1 / Real.sqrt (ω ^ 2 + 1) ≤ 1 := by
  have hr1 : 1 ≤ Real.sqrt (ω ^ 2 + 1) :=
    le_sq_nn' (Real.sqrt_nonneg _) (by rw [one_pow, Real.sq_sqrt (by positivity)]; nlinarith)
  exact ⟨div_pos one_pos (by linarith), div_le_one_of_le₀ hr1 (by linarith)⟩

private lemma wcNormCharF_weakGamma_conj (ttau α β ω : ℝ) :
    wcNormCharF (fun z ↦ (1 + z)⁻¹) ttau α β (Complex.I * (-ω : ℝ)) =
      starRingEnd ℂ (wcNormCharF (fun z ↦ (1 + z)⁻¹) ttau α β (Complex.I * (ω : ℂ))) := by
  have hH : (1 + Complex.I * ((-ω : ℝ) : ℂ))⁻¹ = starRingEnd ℂ (1 + Complex.I * (ω : ℂ))⁻¹ := by
    simp only [map_inv₀, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring_nf
  have hQ : wcQ (fun z ↦ (1 + z)⁻¹) ttau (Complex.I * (-ω : ℝ)) =
      starRingEnd ℂ (wcQ (fun z ↦ (1 + z)⁻¹) ttau (Complex.I * (ω : ℂ))) := by
    simp only [wcQ_apply, hH, map_pow, map_div₀, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I]; push_cast; ring_nf
  simp only [wcNormCharF_apply, hQ, map_add, map_sub, map_pow, map_mul, Complex.conj_ofReal]

private lemma wcNormCharF_weakGamma_zero_ne {α β ttau : ℝ} (hβ : α - 1 < β) (httau : 0 < ttau) :
    wcNormCharF (fun z ↦ (1 + z)⁻¹) ttau α β (Complex.I * (0 : ℝ)) ≠ 0 := fun hF ↦ by
  simp only [Complex.ofReal_zero, mul_zero, add_zero, inv_one, wcNormCharF_apply, wcQ_apply,
    zero_add, mul_one, div_self (Complex.ofReal_ne_zero.mpr httau.ne'), one_pow] at hF
  have hre := congrArg Complex.re hF; simp at hre; linarith

/-- **Case 1 weak Gamma Hopf root characterization** (`\eqref{alpha_above_parabola}`). -/
theorem weakGamma_wcNormCharF_case1_iff {α β ω ttau : ℝ} (hdisc : α ^ 2 / 4 ≤ β)
    (hω : 0 < ω) (httau : 0 < ttau) :
    wcNormCharF (fun z ↦ (1 + z)⁻¹) ttau α β (Complex.I * (ω : ℂ)) = 0 ↔
      1 < β ∧ ω < weakGammaOmegaMax β ∧ ttau = weakGammaCase1CritDelay β ω ∧
        weakGammaF β ω = α := by
  obtain ⟨hρ0, hρ1⟩ := weakGamma_rho_bounds ω
  rw [hopf_case1_iff (Hhat := fun z ↦ (1 + z)⁻¹) hdisc hω httau hρ0 hρ1 (weakGamma_polar ω)]
  have hsq : Real.sqrt β * (1 / Real.sqrt (ω ^ 2 + 1)) ^ 2 - 1 = Real.sqrt β / (ω ^ 2 + 1) - 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]; ring
  simp only [hsq, ← weakGammaCase1CritDelay_apply]
  refine ⟨fun ⟨hβ, hrad, htt, hcos⟩ ↦ ?_, fun ⟨hβ, hω_max, htt, hf⟩ ↦ ?_⟩
  · have hm := (weakGamma_rad_pos_iff hβ hω.le).mp hrad
    have hs : 2 * Real.sqrt β ≠ 0 := by positivity
    exact ⟨hβ, hm, htt, by rw [← cos_two_arctan_weakGamma hβ hω.le hm.le, hcos]; field_simp [hs]⟩
  · have hs : 2 * Real.sqrt β ≠ 0 := by positivity
    exact ⟨hβ, (weakGamma_rad_pos_iff hβ hω.le).mpr hω_max, htt,
      by rw [← hf, ← cos_two_arctan_weakGamma hβ hω.le hω_max.le]; field_simp [hs]⟩

/-- **Case 2 weak Gamma Hopf root characterization** (`\eqref{omega_case2}`). -/
theorem weakGamma_wcNormCharF_case2_iff {α β ω ttau : ℝ} (hS : inNoDelayStabilityRegion α β)
    (hdisc : β < α ^ 2 / 4) (hω : 0 < ω) (httau : 0 < ttau) :
    wcNormCharF (fun z ↦ (1 + z)⁻¹) ttau α β (Complex.I * (ω : ℂ)) = 0 ↔
      ttau = weakGammaCase2CritDelay ω ∧
        ((quadRootMinus α β < -1 ∧ (ω / (ω ^ 2 + 1)) ^ 2 = -1 / quadRootMinus α β) ∨
          (quadRootPlus α β < -1 ∧ (ω / (ω ^ 2 + 1)) ^ 2 = -1 / quadRootPlus α β)) := by
  obtain ⟨hρ0, hρ1⟩ := weakGamma_rho_bounds ω
  have htan : 0 < Real.tan (Real.arctan ω) := by rwa [Real.tan_arctan]
  have hmul : (1 / Real.sqrt (ω ^ 2 + 1)) ^ 2 * Real.sin (Real.arctan ω) ^ 2 =
      (ω / (ω ^ 2 + 1)) ^ 2 := by
    rw [← mul_pow, Real.sin_arctan, show Real.sqrt (1 + ω ^ 2) = Real.sqrt (ω ^ 2 + 1) by
      rw [add_comm], one_div_mul_eq_div, div_div, Real.mul_self_sqrt (by positivity)]
  constructor
  · intro hF
    obtain ⟨_, hdisj, hre_lt, _, _, htt, hdiv⟩ :=
      hopf_case2_roots (Hhat := fun z ↦ (1 + z)⁻¹) hS hdisc hω httau hρ0 hρ1 (weakGamma_polar ω) hF
    rw [weakGammaCase2CritDelay_eq_mul_tan] at htt; rw [hmul] at hdiv
    have hω_pos : (ω / (ω ^ 2 + 1)) ^ 2 ≠ 0 := by positivity
    have hinv : ∀ r : ℝ, r < -1 → -1 / (ω / (ω ^ 2 + 1)) ^ 2 = r →
        (ω / (ω ^ 2 + 1)) ^ 2 = -1 / r := fun r hr h ↦ by
      field_simp [(by linarith : r ≠ 0), hω_pos] at h ⊢; linarith
    refine ⟨htt, ?_⟩
    rcases hdisj with hQ | hQ <;> rw [hQ, Complex.ofReal_re] at hre_lt hdiv
    · exact Or.inl ⟨hre_lt, hinv _ hre_lt hdiv⟩
    · exact Or.inr ⟨hre_lt, hinv _ hre_lt hdiv⟩
  · rintro ⟨htt, hdisj⟩
    have htt' : ttau = ω * Real.tan (Real.arctan ω) := by
      rw [htt, weakGammaCase2CritDelay_eq_mul_tan]
    obtain ⟨_, _, _, hQ⟩ :=
      wcQ_pureImag_of_tan (Hhat := fun z ↦ (1 + z)⁻¹) hρ0 hω htan htt' (weakGamma_polar ω)
    have hD : 0 ≤ α ^ 2 - 4 * β := by linarith
    have hroot : ∀ r : ℝ, r < -1 → (ω / (ω ^ 2 + 1)) ^ 2 = -1 / r → r ^ 2 - α * r + β = 0 →
        wcNormCharF (fun z ↦ (1 + z)⁻¹) ttau α β (Complex.I * (ω : ℂ)) = 0 := fun r hr he hp ↦ by
      have hQr : wcQ (fun z ↦ (1 + z)⁻¹) ttau (Complex.I * (ω : ℂ)) = (r : ℂ) := by
        rw [hQ, hmul, he]; congr 1; field_simp [(by linarith : r ≠ 0)]
      rw [wcNormCharF_apply, hQr]; exact_mod_cast hp
    rcases hdisj with ⟨hr, heq⟩ | ⟨hr, heq⟩
    · exact hroot _ hr heq (by rw [quadRootMinus_def]; nlinarith [Real.sq_sqrt hD])
    · exact hroot _ hr heq (by rw [quadRootPlus_def]; nlinarith [Real.sq_sqrt hD])

private lemma weakGamma_case2_root_bounds {α β ω ttau : ℝ} (hS : inNoDelayStabilityRegion α β)
    (hdisc : β < α ^ 2 / 4) (hω : 0 < ω) (httau : 0 < ttau)
    (hF : wcNormCharF (fun z ↦ (1 + z)⁻¹) ttau α β (Complex.I * (ω : ℂ)) = 0) :
    let A₁ := |α - Real.sqrt (α ^ 2 - 4 * β)|
    ttau = weakGammaCase2CritDelay ω ∧ 8 ≤ A₁ ∧
      ((ω = weakGammaCyanMinus A₁ ∨ ω = weakGammaCyanPlus A₁) ∨
        (let A₂ := |α + Real.sqrt (α ^ 2 - 4 * β)|
         8 ≤ A₂ ∧ A₂ < A₁ ∧ (ω = weakGammaCyanMinus A₂ ∨ ω = weakGammaCyanPlus A₂))) := by
  obtain ⟨htt, hdisj⟩ := (weakGamma_wcNormCharF_case2_iff hS hdisc hω httau).mp hF
  have hd_pos : 0 < Real.sqrt (α ^ 2 - 4 * β) := Real.sqrt_pos.mpr (by linarith)
  have hle_q : (ω / (ω ^ 2 + 1)) ^ 2 ≤ 1 / 4 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (ω ^ 2 - 1)]
  have hstep : ∀ x : ℝ, x < -2 → (ω / (ω ^ 2 + 1)) ^ 2 = -1 / (x / 2) →
      8 ≤ |x| ∧ (ω = weakGammaCyanMinus |x| ∨ ω = weakGammaCyanPlus |x|) := fun x hx heq ↦ by
    have hAx : |x| = -x := abs_of_neg (by linarith)
    have h2A : -1 / (x / 2) = 2 / |x| := by rw [hAx]; field_simp [hx.ne]
    have h8 : 8 ≤ |x| := by
      rw [h2A] at heq; rw [heq, div_le_div_iff₀ (by linarith) (by norm_num)] at hle_q; linarith
    rcases eq_or_lt_of_le h8 with h8eq | h8lt
    · have hsq : (ω ^ 2 - 1) ^ 2 = 0 := by
        rw [h2A, ← h8eq, div_pow, div_eq_div_iff (by positivity) (by norm_num)] at heq; linarith
      have hω1 : ω = 1 := by have := sq_eq_zero_iff.mp hsq; nlinarith
      refine ⟨h8, Or.inl ?_⟩
      rw [hω1, ← h8eq, weakGammaCyanMinus_def, show (-8 + (8 : ℝ)) = 0 by norm_num, Real.sqrt_zero,
        neg_zero, zero_add, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]; field_simp
    · exact ⟨h8, (weakGammaCase2_roots_iff h8lt hω).mp (h2A ▸ heq)⟩
  rcases hdisj with ⟨hr1, heq1⟩ | ⟨hr2, heq2⟩
  · rw [quadRootMinus_def] at hr1 heq1; obtain ⟨h8, hω1⟩ := hstep _ (by linarith) heq1
    exact ⟨htt, h8, Or.inl hω1⟩
  · rw [quadRootPlus_def] at hr2 heq2; obtain ⟨h8, hω2⟩ := hstep _ (by linarith) heq2
    have hA_lt : |α + Real.sqrt (α ^ 2 - 4 * β)| < |α - Real.sqrt (α ^ 2 - 4 * β)| := by
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    exact ⟨htt, h8.trans hA_lt.le, Or.inr ⟨h8, hA_lt, hω2⟩⟩

/-- Inside `\mathcal{R}_Γ`, `wcNormCharF (fun z ↦ (1 + z)⁻¹) ttau α β` has no imaginary roots. -/
theorem weakGamma_no_imag_roots_of_inWeakGammaRegion {α β ttau : ℝ}
    (hR : inWeakGammaRegion α β) (httau : 0 < ttau) :
    ∀ ω : ℝ, wcNormCharF (fun z ↦ (1 + z)⁻¹) ttau α β (Complex.I * (ω : ℂ)) ≠ 0 := by
  have hpos : ∀ {ω : ℝ}, 0 < ω →
      wcNormCharF (fun z ↦ (1 + z)⁻¹) ttau α β (Complex.I * (ω : ℂ)) ≠ 0 := fun {ω} hω hF ↦ by
    have hS := hR.subset_noDelay; rw [inNoDelayStabilityRegion_iff] at hS
    rcases le_or_gt (α ^ 2 / 4) β with hdisc | hdisc
    · obtain ⟨hβ, hω_max, _, hfeq⟩ := (weakGamma_wcNormCharF_case1_iff hdisc hω httau).mp hF
      rw [inWeakGammaRegion_iff] at hR
      rcases eq_or_lt_of_le hdisc with rfl | hstrict
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl (α ^ 2 / 4)) h)] at hR
        have hβ16 : α ^ 2 / 4 < 16 := by nlinarith [hR.2.1, hS.1]
        have hs_eq : Real.sqrt (α ^ 2 / 4) = -α / 2 := by
          rw [← Real.sqrt_sq (by nlinarith [hS.1, hβ] : 0 ≤ -α / 2)]; congr 1; ring
        have hg := weakGammaG_pos_of_lt_sixteen hβ hβ16 ω ⟨hω.le, hω_max.le⟩
        rw [weakGammaF_eq_four_sq hβ hω.le hω_max.le, hs_eq] at hfeq; nlinarith [hg]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hstrict))] at hR
        exact weakGammaCase1_no_roots hβ hR.2.1 hR.2.2 ω ⟨hω.le, hω_max.le⟩ hfeq
    · obtain ⟨_, h8A₁, _⟩ := weakGamma_case2_root_bounds hR.subset_noDelay hdisc hω httau hF
      rw [inWeakGammaRegion_iff, ite_eq_left_iff.mpr (fun h ↦ absurd hdisc.le h)] at hR
      linarith [(case2_no_root_region_iff hS.1 hS.2.1 hdisc).mpr ⟨hR.2.1, by linarith [hR.2.2]⟩]
  intro ω hF
  rcases lt_trichotomy ω 0 with hneg | rfl | hω_pos
  · exact hpos (neg_pos.mpr hneg) (by rw [wcNormCharF_weakGamma_conj, hF, map_zero])
  · exact wcNormCharF_weakGamma_zero_ne (inNoDelayStabilityRegion_iff.mp hR.subset_noDelay).2.1
      httau hF
  · exact hpos hω_pos hF

private noncomputable def wgHomotopyPoly (α β c : ℝ) (w : ℂ) : ℂ :=
  ((1 + (c : ℂ) * w) * (1 + w)) ^ 4 - (α : ℂ) * ((1 + (c : ℂ) * w) * (1 + w)) ^ 2 + (β : ℂ)

private lemma wgHomotopyPoly_wcReduced {τbar τ α β : ℝ} (hτbar : 0 < τbar) {z : ℂ}
    (hz : 0 ≤ z.re) (hτ : 0 < τ)
    (hred : wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0) :
    wgHomotopyPoly α β (τ / τbar) ((τbar : ℂ) * z) = 0 ∧
      wgHomotopyPoly α β (τbar / τ) ((τ : ℂ) * z) = 0 := by
  have hL := laplaceTransform_weakGammaMeasure hτ (lt_of_lt_of_le (neg_neg_iff_pos.mpr
    (inv_pos.mpr hτ)) hz)
  rw [hL, wcReducedCharExpr_def] at hred
  have hτbarc : (τbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτbar.ne'
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have h1τz : 1 + (τ : ℂ) * z ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; nlinarith
  have hmul := congrArg ((τbar : ℂ) ^ 4 * (1 + (τ : ℂ) * z) ^ 4 * ·) hred; rw [mul_zero] at hmul
  refine ⟨?_, ?_⟩ <;> rw [← hmul, wgHomotopyPoly] <;> push_cast <;>
    [field_simp [hτbarc, h1τz]; field_simp [hτbarc, hτc, h1τz]] <;> ring

private lemma wgHomotopyPoly_imag_eq (α β c ω : ℝ) (hc : 0 < c) :
    wgHomotopyPoly α β c (Complex.I * (ω : ℂ)) =
      wcNormCharF (fun ζ ↦ (1 + ζ)⁻¹) c α β (Complex.I * ((c * ω : ℝ) : ℂ)) ∧
    wgHomotopyPoly α β c (Complex.I * (ω : ℂ)) =
      wcNormCharF (fun ζ ↦ (1 + ζ)⁻¹) c⁻¹ α β (Complex.I * (ω : ℂ)) := by
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  constructor
  · have hQ' : wcQ (fun ζ ↦ (1 + ζ)⁻¹) c (Complex.I * ((c * ω : ℝ) : ℂ)) =
        ((1 + (c : ℂ) * (Complex.I * (ω : ℂ))) * (1 + Complex.I * (ω : ℂ))) ^ 2 := by
      rw [wcQ_apply, div_mul_eq_div_div, div_inv_eq_mul]; push_cast; field_simp [hcc]; ring
    rw [wgHomotopyPoly, wcNormCharF_apply, hQ']; ring
  · have hQ' : wcQ (fun ζ ↦ (1 + ζ)⁻¹) c⁻¹ (Complex.I * (ω : ℂ)) =
        ((1 + (c : ℂ) * (Complex.I * (ω : ℂ))) * (1 + Complex.I * (ω : ℂ))) ^ 2 := by
      rw [wcQ_apply, div_mul_eq_div_div, div_inv_eq_mul]; push_cast; field_simp [hcc]; ring
    rw [wgHomotopyPoly, wcNormCharF_apply, hQ']; ring

private lemma forall_re_neg_wgHomotopyPoly {α β c₁ : ℝ} (hS : inNoDelayStabilityRegion α β)
    (hc₁ : 0 < c₁)
    (himag : ∀ c ∈ Ioc 0 c₁, ∀ ω : ℝ, wgHomotopyPoly α β c (Complex.I * (ω : ℂ)) ≠ 0) :
    ∀ w : ℂ, wgHomotopyPoly α β c₁ w = 0 → w.re < 0 := by
  let q : ℝ → ℂ → ℂ := fun s w ↦ wgHomotopyPoly α β (min c₁ (max 0 s)) w
  let R : ℝ := 2 + |α| + |β|
  have hq_cont : Continuous (Function.uncurry q) := by
    have hc : Continuous (fun p : ℝ × ℂ ↦ ((min c₁ (max 0 p.1) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.min (continuous_const.max continuous_fst))
    have hu : Continuous (fun p : ℝ × ℂ ↦
        (1 + ((min c₁ (max 0 p.1) : ℝ) : ℂ) * p.2) * (1 + p.2)) :=
      (continuous_const.add (hc.mul continuous_snd)).mul (continuous_const.add continuous_snd)
    exact ((hu.pow 4).sub (continuous_const.mul (hu.pow 2))).add continuous_const
  have hq_diff : ∀ s : ℝ, 0 ≤ s → DifferentiableOn ℂ (q s) {w : ℂ | 0 < w.re} := fun s _ ↦ by
    have hu : Differentiable ℂ
        (fun w : ℂ ↦ (1 + ((min c₁ (max 0 s) : ℝ) : ℂ) * w) * (1 + w)) :=
      ((differentiable_const _).add ((differentiable_const _).mul differentiable_id)).mul
        ((differentiable_const _).add differentiable_id)
    exact (((hu.pow 4).sub ((differentiable_const _).mul (hu.pow 2))).add
      (differentiable_const _)).differentiableOn
  have hq_bdd : ∀ s : ℝ, 0 ≤ s → ∀ w : ℂ, 0 ≤ w.re → q s w = 0 → ‖w‖ ≤ R := fun s _ w hw hw0 ↦ by
    set c := min c₁ (max 0 s); have hc0 : 0 ≤ c := le_min hc₁.le (le_max_left _ _)
    set U := (1 + (c : ℂ) * w) * (1 + w)
    have h1cw : 1 ≤ ‖1 + (c : ℂ) * w‖ := (by simp; nlinarith : 1 ≤ (1 + (c : ℂ) * w).re).trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have h1w : 1 ≤ ‖1 + w‖ := (by simp [hw] : 1 ≤ (1 + w).re).trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have hU_ge : ‖1 + w‖ ≤ ‖U‖ := by
      simpa only [U, norm_mul, one_mul] using mul_le_mul_of_nonneg_right h1cw (norm_nonneg (1 + w))
    have hU1 : 1 ≤ ‖U‖ := h1w.trans hU_ge
    have hU4 : U ^ 4 = (α : ℂ) * U ^ 2 - (β : ℂ) := by
      dsimp only [q, wgHomotopyPoly] at hw0; change U ^ 4 - (α : ℂ) * U ^ 2 + (β : ℂ) = 0 at hw0
      linear_combination hw0
    have hU_ineq : ‖U‖ ^ 4 ≤ |α| * ‖U‖ ^ 2 + |β| :=
      calc ‖U‖ ^ 4 = ‖(α : ℂ) * U ^ 2 - (β : ℂ)‖ := by rw [← norm_pow U 4, hU4]
        _ ≤ |α| * ‖U‖ ^ 2 + |β| := (norm_sub_le _ _).trans_eq (by simp [norm_pow])
    have hU_le : ‖U‖ ≤ 1 + |α| + |β| := by
      by_contra hgt; push Not at hgt
      have hU23 : ‖U‖ ^ 2 ≤ ‖U‖ ^ 3 := by nlinarith
      have h13 : 1 ≤ ‖U‖ ^ 3 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hU23 (abs_nonneg α),
        le_mul_of_one_le_right (abs_nonneg β) h13,
        mul_lt_mul_of_pos_right hgt (by positivity : 0 < ‖U‖ ^ 3)]
    have hw_norm : ‖w‖ ≤ ‖1 + w‖ + 1 := by
      simpa only [add_sub_cancel_left, norm_one] using norm_sub_le (1 + w) 1
    dsimp only [R]; linarith
  have hq_nc : ∀ s : ℝ, 0 ≤ s → ¬ ∀ w ∈ {w : ℂ | 0 < w.re}, q s w = 0 := fun s hs hall ↦ by
    have hR : 0 < R := by dsimp [R]; positivity
    have hle := hq_bdd s hs ((R + 1 : ℝ) : ℂ) (by simp; linarith) (hall _ (by simp; linarith))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hle; linarith
  have h0_wg : ∀ w : ℂ, wgHomotopyPoly α β 0 w = 0 → w.re < 0 := fun w hw0 ↦ by
    have hred : wcReducedCharExpr 1 α β 1 w = 0 := by
      rw [wcReducedCharExpr_def]; rw [wgHomotopyPoly] at hw0; push_cast at hw0 ⊢
      linear_combination hw0
    exact (forall_re_neg_wcReducedCharExpr_one_iff one_pos α β).mpr hS w hred
  have h0 : ∀ w : ℂ, q 0 w = 0 → w.re < 0 := fun w hw0 ↦
    h0_wg w (by dsimp only [q] at hw0; rwa [max_self, min_eq_right hc₁.le] at hw0)
  have himag' : ∀ s : ℝ, 0 ≤ s → ∀ ω : ℝ, q s (Complex.I * (ω : ℂ)) ≠ 0 := fun s _ ω ↦ by
    rcases eq_or_lt_of_le (le_min hc₁.le (le_max_left 0 s)) with hc0 | hc_pos
    · intro h0_eq
      have hw_lt := h0_wg (Complex.I * (ω : ℂ)) (by dsimp only [q] at h0_eq; rwa [← hc0] at h0_eq)
      simp at hw_lt
    · exact himag _ ⟨hc_pos, min_le_left _ _⟩ ω
  exact fun w hw ↦ ODE.forall_re_neg_of_homotopy_no_imag_roots hq_cont hq_diff hq_nc hq_bdd h0
    himag' c₁ hc₁.le w (by simpa only [q, max_eq_right hc₁.le, min_self] using hw)

/-- **Weak Gamma delay-independent stability on `\mathcal{R}_Γ`** (`main2.tex` L452–455). -/
theorem thm_weakGamma_delayIndep_stability {τbar τ α β : ℝ} (hτbar : 0 < τbar) (hτ : 0 < τ)
    (hR : inWeakGammaRegion α β) :
    ∀ z : ℂ, wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0 →
      z.re < 0 := fun z hz ↦ by
  by_contra hge; push Not at hge
  have hw := forall_re_neg_wgHomotopyPoly hR.subset_noDelay (div_pos hτ hτbar)
    (fun c hc ω ↦ by
      rw [(wgHomotopyPoly_imag_eq α β c ω hc.1).1]
      exact weakGamma_no_imag_roots_of_inWeakGammaRegion hR hc.1 (c * ω))
    ((τbar : ℂ) * z) (wgHomotopyPoly_wcReduced hτbar hge hτ hz).1
  rw [Complex.re_ofReal_mul] at hw; nlinarith

/-! ### 3. Hopf Transversality Signs and Strict Delay Ordering -/

private lemma hasDerivAt_weakGamma_polar (ω : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 / Real.sqrt (u ^ 2 + 1)) (-ω / (ω ^ 2 + 1) ^ (3 / 2 : ℝ)) ω ∧
      HasDerivAt Real.arctan (1 / (ω ^ 2 + 1)) ω := by
  have hpos : 0 < ω ^ 2 + 1 := by positivity
  have hr_pos : 0 < Real.sqrt (ω ^ 2 + 1) := Real.sqrt_pos.mpr hpos
  have hpow : (ω ^ 2 + 1) ^ (3 / 2 : ℝ) = (ω ^ 2 + 1) * Real.sqrt (ω ^ 2 + 1) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hd : HasDerivAt (fun u : ℝ ↦ (Real.sqrt (u ^ 2 + 1))⁻¹)
      (-ω / (ω ^ 2 + 1) ^ (3 / 2 : ℝ)) ω := by
    refine (((hasDerivAt_pow 2 ω).add_const 1).sqrt hpos.ne').inv hr_pos.ne' |>.congr_deriv ?_
    have hsq : Real.sqrt (ω ^ 2 + 1) ^ 2 = ω ^ 2 + 1 := Real.sq_sqrt hpos.le
    rw [hpow, Nat.add_one_sub_one, pow_one]; field_simp [hr_pos.ne']; rw [hsq]; ring
  exact ⟨hd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ one_div (Real.sqrt (u ^ 2 + 1))),
    by simpa only [one_div, add_comm] using Real.hasDerivAt_arctan ω⟩

private lemma weakGamma_deriv_div_rho (ω : ℝ) :
    (-ω / (ω ^ 2 + 1) ^ (3 / 2 : ℝ)) / (1 / Real.sqrt (ω ^ 2 + 1)) = -ω / (ω ^ 2 + 1) := by
  have hpos : 0 < ω ^ 2 + 1 := by positivity
  rw [show (ω ^ 2 + 1) ^ (3 / 2 : ℝ) = (ω ^ 2 + 1) * Real.sqrt (ω ^ 2 + 1) by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]]
  field_simp [(Real.sqrt_pos.mpr hpos).ne', hpos.ne']

/-- Nonvanishing of `hopfTransversalityG` for the weak Gamma kernel (`Re(G) > 1`). -/
theorem weakGamma_G_ne_zero (ω : ℝ) {ttau : ℝ} (httau : 0 < ttau) :
    hopfTransversalityG ω ttau (1 / Real.sqrt (ω ^ 2 + 1))
      (-ω / (ω ^ 2 + 1) ^ (3 / 2 : ℝ)) (1 / (ω ^ 2 + 1)) ≠ 0 := fun h0 ↦ by
  set G := hopfTransversalityG ω ttau (1 / Real.sqrt (ω ^ 2 + 1))
    (-ω / (ω ^ 2 + 1) ^ (3 / 2 : ℝ)) (1 / (ω ^ 2 + 1))
  have hre : G.re = 1 + (ttau + ω ^ 2) / (ω ^ 2 + 1) := by
    dsimp only [G]; rw [hopfTransversalityG_def, weakGamma_deriv_div_rho]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_add, add_zero,
      Complex.add_im, Complex.mul_im]
    field_simp [(by positivity : ω ^ 2 + 1 ≠ 0)]; ring
  have hre0 : G.re = 0 := by rw [h0]; simp
  have hpos : 0 < (ttau + ω ^ 2) / (ω ^ 2 + 1) := div_pos (by positivity) (by positivity)
  linarith

/-- **Case 2 weak Gamma Hopf transversality formula** (`main2.tex` line 465 corrected). -/
theorem weakGamma_case2_transversality {ω : ℝ} (hω : 0 < ω) :
    let ttau := weakGammaCase2CritDelay ω
    let G := hopfTransversalityG ω ttau (1 / Real.sqrt (ω ^ 2 + 1))
      (-ω / (ω ^ 2 + 1) ^ (3 / 2 : ℝ)) (1 / (ω ^ 2 + 1))
    G ≠ 0 ∧ ((Complex.I * (ω : ℂ)) / ((ttau : ℂ) * G)).re =
        (1 - ω ^ 2) / ((1 + ω ^ 2) * ‖G‖ ^ 2) ∧
      (0 < ((Complex.I * (ω : ℂ)) / ((ttau : ℂ) * G)).re ↔ ω < 1) ∧
      (((Complex.I * (ω : ℂ)) / ((ttau : ℂ) * G)).re < 0 ↔ 1 < ω) := by
  set ttau := weakGammaCase2CritDelay ω
  set G := hopfTransversalityG ω ttau (1 / Real.sqrt (ω ^ 2 + 1))
    (-ω / (ω ^ 2 + 1) ^ (3 / 2 : ℝ)) (1 / (ω ^ 2 + 1))
  have httau : 0 < ttau := by dsimp only [ttau]; rw [weakGammaCase2CritDelay_apply]; positivity
  have hG_ne : G ≠ 0 := weakGamma_G_ne_zero ω httau
  have hform := hopf_transversality_formula httau (G := G) rfl hG_ne
  rw [weakGamma_deriv_div_rho] at hform
  have heq : ((Complex.I * (ω : ℂ)) / ((ttau : ℂ) * G)).re =
      (1 - ω ^ 2) / ((1 + ω ^ 2) * ‖G‖ ^ 2) := by
    rw [hform]; dsimp only [ttau]; rw [weakGammaCase2CritDelay_apply]
    field_simp [hω.ne', (norm_pos_iff.mpr hG_ne).ne', (by positivity : ω ^ 2 + 1 ≠ 0)]; ring
  have hden : 0 < (1 + ω ^ 2) * ‖G‖ ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hG_ne))
  refine ⟨hG_ne, heq, ?_, ?_⟩
  · rw [heq, div_pos_iff_of_pos_right hden, sub_pos]
    exact ⟨fun h ↦ lt_sq_nn' zero_le_one (by linarith), fun h ↦ by nlinarith⟩
  · rw [heq, div_neg_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ False.elim (by linarith)) (fun h2 ↦ by nlinarith),
      fun h ↦ Or.inr ⟨by nlinarith, hden⟩⟩

/-- **Case 1 weak Gamma Hopf transversality formula** (`main2.tex` line 471 corrected). -/
theorem weakGamma_case1_transversality {β ω : ℝ} (hβ : 1 < β) (hω₀ : 0 < ω)
    (hω₁ : ω < weakGammaOmegaMax β) :
    let ttau := weakGammaCase1CritDelay β ω
    let G := hopfTransversalityG ω ttau (1 / Real.sqrt (ω ^ 2 + 1))
      (-ω / (ω ^ 2 + 1) ^ (3 / 2 : ℝ)) (1 / (ω ^ 2 + 1))
    let rad := Real.sqrt (Real.sqrt β / (ω ^ 2 + 1) - 1)
    G ≠ 0 ∧ ((Complex.I * (ω : ℂ)) / ((ttau : ℂ) * G)).re =
        (ω ^ 2 / (ttau * ‖G‖ ^ 2)) * (1 / (ω ^ 2 + 1)) * (1 - ω / rad) ∧
      (0 < ((Complex.I * (ω : ℂ)) / ((ttau : ℂ) * G)).re ↔ ω < weakGammaU2 β) ∧
      (((Complex.I * (ω : ℂ)) / ((ttau : ℂ) * G)).re = 0 ↔ ω = weakGammaU2 β) ∧
      (((Complex.I * (ω : ℂ)) / ((ttau : ℂ) * G)).re < 0 ↔ weakGammaU2 β < ω) := by
  set ttau := weakGammaCase1CritDelay β ω
  set G := hopfTransversalityG ω ttau (1 / Real.sqrt (ω ^ 2 + 1))
    (-ω / (ω ^ 2 + 1) ^ (3 / 2 : ℝ)) (1 / (ω ^ 2 + 1))
  set rad := Real.sqrt (Real.sqrt β / (ω ^ 2 + 1) - 1)
  have httau : 0 < ttau := weakGammaCase1CritDelay_pos hβ hω₀ hω₁
  have hG_ne : G ≠ 0 := weakGamma_G_ne_zero ω httau
  have hform := hopf_transversality_formula httau (G := G) rfl hG_ne
  rw [weakGamma_deriv_div_rho] at hform
  have hrad_pos : 0 < rad := Real.sqrt_pos.mpr ((weakGamma_rad_pos_iff hβ hω₀.le).mpr hω₁)
  have heq : ((Complex.I * (ω : ℂ)) / ((ttau : ℂ) * G)).re =
      (ω ^ 2 / (ttau * ‖G‖ ^ 2)) * (1 / (ω ^ 2 + 1)) * (1 - ω / rad) := by
    rw [hform]; dsimp only [ttau, rad]; rw [weakGammaCase1CritDelay_apply]
    field_simp [hω₀.ne', hrad_pos.ne', (norm_pos_iff.mpr hG_ne).ne',
      (by positivity : ω ^ 2 + 1 ≠ 0)]; ring
  have hpref : 0 < (ω ^ 2 / (ttau * ‖G‖ ^ 2)) * (1 / (ω ^ 2 + 1)) := by positivity
  have hrad_sq : rad ^ 2 = Real.sqrt β / (ω ^ 2 + 1) - 1 :=
    Real.sq_sqrt ((weakGamma_rad_pos_iff hβ hω₀.le).mpr hω₁).le
  have hu2_pos : 0 < weakGammaU2 β := (weakGammaU2_bounds hβ).1
  have hu2_4 : (weakGammaU2 β ^ 2 + 1) ^ 2 = Real.sqrt β := by
    have h1 : 1 < Real.sqrt (Real.sqrt β) := lt_sq_nn' (Real.sqrt_nonneg _) (by
      rw [one_pow, Real.sq_sqrt (Real.sqrt_nonneg β)]
      exact lt_sq_nn' (Real.sqrt_nonneg _) (by rw [one_pow, Real.sq_sqrt (by linarith)]; linarith))
    rw [weakGammaU2_def, Real.sq_sqrt (by linarith), neg_add_cancel_comm,
      Real.sq_sqrt (Real.sqrt_nonneg β)]
  have hdiff_eq : (rad - ω) * ((rad + ω) * (ω ^ 2 + 1)) =
      (weakGammaU2 β - ω) * ((weakGammaU2 β + ω) * (weakGammaU2 β ^ 2 + ω ^ 2 + 2)) := by
    have h1 : (rad ^ 2 - ω ^ 2) * (ω ^ 2 + 1) = Real.sqrt β - (ω ^ 2 + 1) ^ 2 := by
      rw [hrad_sq]; field_simp [(by positivity : ω ^ 2 + 1 ≠ 0)]; ring
    rw [← hu2_4] at h1; linear_combination h1
  have hsign : ∀ x y a b : ℝ, 0 < a → 0 < b → x * a = y * b →
      (0 < x ↔ 0 < y) ∧ (x = 0 ↔ y = 0) ∧ (x < 0 ↔ y < 0) := fun x y a b ha hb hxy ↦
    ⟨by rw [← mul_pos_iff_of_pos_right ha, hxy, mul_pos_iff_of_pos_right hb],
     by rw [← mul_eq_zero_iff_right ha.ne', hxy, mul_eq_zero_iff_right hb.ne'],
     ⟨fun hx ↦ by by_contra hy; push Not at hy; nlinarith [mul_nonneg hy hb.le,
        mul_neg_of_neg_of_pos hx ha],
      fun hy ↦ by by_contra hx; push Not at hx; nlinarith [mul_nonneg hx ha.le,
        mul_neg_of_neg_of_pos hy hb]⟩⟩
  obtain ⟨h1, h2, h3⟩ := hsign (rad - ω) (weakGammaU2 β - ω) ((rad + ω) * (ω ^ 2 + 1))
    ((weakGammaU2 β + ω) * (weakGammaU2 β ^ 2 + ω ^ 2 + 2)) (by positivity) (by positivity) hdiff_eq
  obtain ⟨h1', h2', h3'⟩ := hsign ((ω ^ 2 / (ttau * ‖G‖ ^ 2)) * (1 / (ω ^ 2 + 1)) * (1 - ω / rad))
    (rad - ω) rad ((ω ^ 2 / (ttau * ‖G‖ ^ 2)) * (1 / (ω ^ 2 + 1))) hrad_pos hpref
    (by field_simp [hrad_pos.ne'])
  rw [← heq] at h1' h2' h3'
  refine ⟨hG_ne, heq, h1'.trans (h1.trans sub_pos),
    h2'.trans (h2.trans (sub_eq_zero.trans eq_comm)), h3'.trans (h3.trans sub_neg)⟩

/-- Strict monotonicity of `weakGammaCase1CritDelay β` on `(0, ω_max)` (`main2.tex` line 474). -/
theorem weakGammaCase1CritDelay_strictMonoOn {β : ℝ} (hβ : 1 < β) :
    StrictMonoOn (weakGammaCase1CritDelay β) (Ioo 0 (weakGammaOmegaMax β)) := by
  intro ω₁ h₁ ω₂ h₂ hlt
  have hr₂ := (weakGamma_rad_pos_iff hβ h₂.1.le).mpr h₂.2
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr (by linarith)
  have hden_lt : Real.sqrt β / (ω₂ ^ 2 + 1) - 1 < Real.sqrt β / (ω₁ ^ 2 + 1) - 1 := by
    gcongr; nlinarith [h₁.1]
  have hsqrt_lt := Real.sqrt_lt_sqrt hr₂.le hden_lt
  rw [weakGammaCase1CritDelay_apply, weakGammaCase1CritDelay_apply]
  calc ω₁ / Real.sqrt (Real.sqrt β / (ω₁ ^ 2 + 1) - 1)
      < ω₂ / Real.sqrt (Real.sqrt β / (ω₁ ^ 2 + 1) - 1) :=
        div_lt_div_of_pos_right hlt (Real.sqrt_pos.mpr (hr₂.trans hden_lt))
    _ ≤ ω₂ / Real.sqrt (Real.sqrt β / (ω₂ ^ 2 + 1) - 1) :=
        div_le_div_of_nonneg_left h₂.1.le (Real.sqrt_pos.mpr hr₂) hsqrt_lt.le

/-- Strict ordering `0 < \tilde{τ}^*(ω_-) < \tilde{τ}^*(ω_+)` in the Case 1 gray region. -/
theorem weakGammaCase1_gray_delay_order {α β : ℝ} (hβ₁ : 1 < β)
    (hα₁ : 2 * (8 - 8 * Real.sqrt (Real.sqrt β) + Real.sqrt β) < α)
    (hα₂ : α < 4 - 2 * Real.sqrt β) :
    0 < weakGammaCase1CritDelay β (weakGammaOmegaMinus α β) ∧
      weakGammaCase1CritDelay β (weakGammaOmegaMinus α β) <
        weakGammaCase1CritDelay β (weakGammaOmegaPlus α β) := by
  obtain ⟨hωm, hmu2, hu2p, hωp, _⟩ := weakGammaCase1_gray_roots hβ₁ hα₁ hα₂
  have hbu := weakGammaU2_bounds hβ₁
  exact ⟨weakGammaCase1CritDelay_pos hβ₁ hωm (hmu2.trans hbu.2),
    weakGammaCase1CritDelay_strictMonoOn hβ₁ ⟨hωm, hmu2.trans hbu.2⟩ ⟨hbu.1.trans hu2p, hωp⟩
      (hmu2.trans hu2p)⟩

/-- Strict ordering `0 < \tilde{τ}^*(ω_-) < \tilde{τ}^*(v_-) < \tilde{τ}^*(v_+) < \tilde{τ}^*(ω_+)`
in the Case 1 pink region (`main2.tex` line 474). -/
theorem weakGammaCase1_pink_delay_order {α β : ℝ} (hβ : 16 < β) (hα₁ : -2 * Real.sqrt β < α)
    (hα₂ : α < min (4 - 2 * Real.sqrt β)
      (2 * (8 - 8 * Real.sqrt (Real.sqrt β) + Real.sqrt β))) :
    0 < weakGammaCase1CritDelay β (weakGammaOmegaMinus α β) ∧
      weakGammaCase1CritDelay β (weakGammaOmegaMinus α β) <
        weakGammaCase1CritDelay β (weakGammaVMinus α β) ∧
      weakGammaCase1CritDelay β (weakGammaVMinus α β) <
        weakGammaCase1CritDelay β (weakGammaVPlus α β) ∧
      weakGammaCase1CritDelay β (weakGammaVPlus α β) <
        weakGammaCase1CritDelay β (weakGammaOmegaPlus α β) := by
  obtain ⟨hωm, hmu1, hu1vm, hvm, hvp, hvpu3, hu3ωp, hωp, _⟩ :=
    weakGammaCase1_pink_roots hβ hα₁ hα₂
  have hβ₁ : 1 < β := by linarith;
  have hbu := weakGammaU2_bounds hβ₁; have hmono := weakGammaCase1CritDelay_strictMonoOn hβ₁
  have hm_lt := hmu1.trans hu1vm
  refine ⟨weakGammaCase1CritDelay_pos hβ₁ hωm (hm_lt.trans (hvm.trans hbu.2)),
    hmono ⟨hωm, hm_lt.trans (hvm.trans hbu.2)⟩ ⟨hωm.trans hm_lt, hvm.trans hbu.2⟩ hm_lt,
    hmono ⟨hωm.trans hm_lt, hvm.trans hbu.2⟩ ⟨hbu.1.trans hvp, hωp.trans' (hvpu3.trans hu3ωp)⟩
      (hvm.trans hvp),
    hmono ⟨hbu.1.trans hvp, hωp.trans' (hvpu3.trans hu3ωp)⟩
      ⟨hbu.1.trans (hvp.trans (hvpu3.trans hu3ωp)), hωp⟩ (hvpu3.trans hu3ωp)⟩

/-! ### 4. Hopf Crossings, Stability Before Onset, and Large-Delay Stability Regain -/

private noncomputable def wgG (ω ttau : ℝ) : ℂ :=
  hopfTransversalityG ω ttau (1 / Real.sqrt (ω ^ 2 + 1))
    (-ω / (ω ^ 2 + 1) ^ (3 / 2 : ℝ)) (1 / (ω ^ 2 + 1))

private lemma weakGamma_crossing_core {τbar α β ω₀ ttau₀ : ℝ} (hτbar : 0 < τbar)
    (hdisc_ne : α ^ 2 / 4 ≠ β) (httau₀ : 0 < ttau₀)
    (hF0 : wcNormCharF (fun z ↦ (1 + z)⁻¹) ttau₀ α β (Complex.I * (ω₀ : ℂ)) = 0)
    (hG_ne : wgG ω₀ ttau₀ ≠ 0) :
    (0 < ((Complex.I * (ω₀ : ℂ)) / ((ttau₀ : ℂ) * wgG ω₀ ttau₀)).re →
      ∀ δ > 0, ∃ τ ∈ Ioo (τbar * ttau₀) (τbar * ttau₀ + δ), ∃ z : ℂ,
        0 < z.re ∧ wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0) ∧
    (((Complex.I * (ω₀ : ℂ)) / ((ttau₀ : ℂ) * wgG ω₀ ttau₀)).re < 0 →
      ∀ δ > 0, ∃ τ ∈ Ioo (τbar * ttau₀ - δ) (τbar * ttau₀), ∃ z : ℂ,
        0 < z.re ∧ wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0) := by
  have hz₀s : Complex.I * (ω₀ : ℂ) ∈ {z : ℂ | -1 < z.re} := by simp
  have h1z : ∀ z ∈ {z : ℂ | -1 < z.re}, 1 + z ≠ 0 := fun z hz h0 ↦ by
    have hre := congrArg Complex.re h0; have : -1 < z.re := hz; simp at hre; linarith
  have hQ_ne : 2 * wcQ (fun z ↦ (1 + z)⁻¹) ttau₀ (Complex.I * (ω₀ : ℂ)) - (α : ℂ) ≠ 0 := by
    intro h0; set Q := wcQ (fun z ↦ (1 + z)⁻¹) ttau₀ (Complex.I * (ω₀ : ℂ))
    have hsq : (2 * Q - (α : ℂ)) ^ 2 =
        4 * (Q ^ 2 - (α : ℂ) * Q + (β : ℂ)) + ((α ^ 2 - 4 * β : ℝ) : ℂ) := by push_cast; ring
    rw [wcNormCharF_apply] at hF0
    rw [h0, zero_pow two_ne_zero, hF0, mul_zero, zero_add, eq_comm, Complex.ofReal_eq_zero] at hsq
    exact hdisc_ne (by linarith)
  have hd_fn : ∀ z₀ : ℂ, 1 + z₀ ≠ 0 → HasDerivAt (fun z : ℂ ↦ (1 + z)⁻¹) (-((1 + z₀) ^ 2)⁻¹) z₀ :=
    fun z₀ hz ↦ by
      have hd := ((hasDerivAt_id z₀).const_add 1).inv hz
      change HasDerivAt (fun z : ℂ ↦ (1 + z)⁻¹) _ z₀ at hd
      exact hd.congr_deriv (by simp [neg_div, one_div])
  have hHd := hd_fn _ (h1z _ hz₀s)
  obtain ⟨hρ_deriv, hθ_deriv⟩ := hasDerivAt_weakGamma_polar ω₀
  have hdH := hasDerivAt_polar_imag hHd hρ_deriv hθ_deriv (Eventually.of_forall weakGamma_polar)
  have hG_eq := hopf_transversality_G_eq (ω₀ := ω₀) (ttau₀ := ttau₀)
    (weakGamma_rho_bounds ω₀).1.ne' (weakGamma_polar ω₀) hdH
  have hs_open : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hH_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 + z)⁻¹) {z : ℂ | -1 < z.re} :=
    fun z hz ↦ (hd_fn z (h1z z hz)).differentiableAt.differentiableWithinAt
  have hH_ne : (1 + Complex.I * (ω₀ : ℂ))⁻¹ ≠ 0 := inv_ne_zero (h1z _ hz₀s)
  have hlift : ∀ {ttau : ℝ} {z : ℂ}, 0 < ttau → 0 < z.re →
      wcNormCharF (fun w ↦ (1 + w)⁻¹) ttau α β z = 0 →
      0 < (z / ((τbar * ttau : ℝ) : ℂ)).re ∧ wcReducedCharExpr τbar α β
        (laplaceTransform (weakGammaMeasure (τbar * ttau)) (z / ((τbar * ttau : ℝ) : ℂ)))
        (z / ((τbar * ttau : ℝ) : ℂ)) = 0 := fun {ttau z} htt hz_re hF ↦ by
    set τ := τbar * ttau; have hτ : 0 < τ := mul_pos hτbar htt
    have hnorm := normLaplaceTransform_weakGammaMeasure hτ (by linarith)
    have hH0 : normLaplaceTransform (weakGammaMeasure τ) τ z ≠ 0 := by
      rw [hnorm]; apply inv_ne_zero; intro h0
      have hre := congrArg Complex.re h0; simp at hre; linarith
    have hF' : wcNormCharF (normLaplaceTransform (weakGammaMeasure τ) τ)
        (τ / τbar) α β z = 0 := by
      rw [wcNormCharF_apply, wcQ_apply, hnorm,
        show τ / τbar = ttau by dsimp [τ]; field_simp [hτbar.ne']]
      simpa only [wcNormCharF_apply, wcQ_apply] using hF
    exact ⟨by rw [Complex.div_ofReal_re]; exact div_pos hz_re hτ,
      (wcNormCharF_eq_zero_iff_wcReducedCharExpr hτbar.ne' hτ.ne' hH0).mp hF'⟩
  refine ⟨fun hcross δ hδ ↦ ?_, fun hcross δ hδ ↦ ?_⟩
  · obtain ⟨ttau, htt, z, hz_re, hz_eq⟩ := thm_hopf_transverse_crossing_pos hs_open hz₀s hH_diff
      hH_ne httau₀ hF0 hQ_ne hHd (hG_eq.symm ▸ hG_ne) (hG_eq.symm ▸ hcross) (δ / τbar)
      (div_pos hδ hτbar)
    obtain ⟨hz'_re, hz'_eq⟩ := hlift (httau₀.trans htt.1) hz_re hz_eq
    have h2 := mul_lt_mul_of_pos_left htt.2 hτbar; rw [mul_add, mul_div_cancel₀ _ hτbar.ne'] at h2
    exact ⟨τbar * ttau, ⟨mul_lt_mul_of_pos_left htt.1 hτbar, h2⟩, _, hz'_re, hz'_eq⟩
  · obtain ⟨ttau, htt, z, hz_re, hz_eq⟩ := thm_hopf_transverse_crossing_neg hs_open hz₀s hH_diff
      hH_ne httau₀ hF0 hQ_ne hHd (hG_eq.symm ▸ hG_ne) (hG_eq.symm ▸ hcross)
      (min (δ / τbar) (ttau₀ / 2)) (lt_min (div_pos hδ hτbar) (half_pos httau₀))
    obtain ⟨hz'_re, hz'_eq⟩ := hlift (by linarith [htt.1, min_le_right (δ / τbar) (ttau₀ / 2)])
      hz_re hz_eq
    have h2 := mul_lt_mul_of_pos_left (lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) ttau₀)
      htt.1) hτbar; rw [mul_sub, mul_div_cancel₀ _ hτbar.ne'] at h2
    exact ⟨τbar * ttau, ⟨h2, mul_lt_mul_of_pos_left htt.2 hτbar⟩, _, hz'_re, hz'_eq⟩

private lemma wg_case1_cross {τbar α β ω : ℝ} (hτbar : 0 < τbar) (hdisc : α ^ 2 / 4 < β)
    (hβ : 1 < β) (hω₀ : 0 < ω) (hω₁ : ω < weakGammaOmegaMax β) (hf : weakGammaF β ω = α) :
    let ttau := weakGammaCase1CritDelay β ω
    (ω < weakGammaU2 β → ∀ δ > 0, ∃ τ ∈ Ioo (τbar * ttau) (τbar * ttau + δ), ∃ z : ℂ,
      0 < z.re ∧ wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0) ∧
    (weakGammaU2 β < ω → ∀ δ > 0, ∃ τ ∈ Ioo (τbar * ttau - δ) (τbar * ttau), ∃ z : ℂ,
      0 < z.re ∧ wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0) :=
  let htt := weakGammaCase1CritDelay_pos hβ hω₀ hω₁
  let ht := weakGamma_case1_transversality hβ hω₀ hω₁
  let hF := (weakGamma_wcNormCharF_case1_iff hdisc.le hω₀ htt).mpr ⟨hβ, hω₁, rfl, hf⟩
  let hc := weakGamma_crossing_core hτbar hdisc.ne htt hF ht.1
  ⟨fun h ↦ hc.1 (ht.2.2.1.mpr h), fun h ↦ hc.2 (ht.2.2.2.2.mpr h)⟩

/-- **Case 1 gray-region Hopf crossings** (`main2.tex` L458, L474). -/
theorem weakGamma_case1_gray_crossing {τbar α β : ℝ} (hτbar : 0 < τbar) (hdisc : α ^ 2 / 4 < β)
    (hβ₁ : 1 < β)
    (hα₁ : 2 * (8 - 8 * Real.sqrt (Real.sqrt β) + Real.sqrt β) < α)
    (hα₂ : α < 4 - 2 * Real.sqrt β) :
    let ttau_m := weakGammaCase1CritDelay β (weakGammaOmegaMinus α β)
    let ttau_p := weakGammaCase1CritDelay β (weakGammaOmegaPlus α β)
    (∀ δ > 0, ∃ τ ∈ Ioo (τbar * ttau_m) (τbar * ttau_m + δ), ∃ z : ℂ,
      0 < z.re ∧ wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0) ∧
    (∀ δ > 0, ∃ τ ∈ Ioo (τbar * ttau_p - δ) (τbar * ttau_p), ∃ z : ℂ,
      0 < z.re ∧ wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0) := by
  obtain ⟨hωm, hmu2, hu2p, hωp, hiff⟩ := weakGammaCase1_gray_roots hβ₁ hα₁ hα₂
  have hbu := weakGammaU2_bounds hβ₁
  exact ⟨(wg_case1_cross hτbar hdisc hβ₁ hωm (hmu2.trans hbu.2)
      ((hiff _ ⟨hωm.le, (hmu2.trans hbu.2).le⟩).mpr (Or.inl rfl))).1 hmu2,
    (wg_case1_cross hτbar hdisc hβ₁ (hbu.1.trans hu2p) hωp
      ((hiff _ ⟨(hbu.1.trans hu2p).le, hωp.le⟩).mpr (Or.inr rfl))).2 hu2p⟩

/-- **Case 1 pink-region Hopf crossings** (`main2.tex` L458, L474). -/
theorem weakGamma_case1_pink_crossing {τbar α β : ℝ} (hτbar : 0 < τbar) (hdisc : α ^ 2 / 4 < β)
    (hβ : 16 < β) (hα₁ : -2 * Real.sqrt β < α)
    (hα₂ : α < min (4 - 2 * Real.sqrt β)
      (2 * (8 - 8 * Real.sqrt (Real.sqrt β) + Real.sqrt β))) :
    let ttau_m := weakGammaCase1CritDelay β (weakGammaOmegaMinus α β)
    let ttau_vm := weakGammaCase1CritDelay β (weakGammaVMinus α β)
    let ttau_vp := weakGammaCase1CritDelay β (weakGammaVPlus α β)
    let ttau_p := weakGammaCase1CritDelay β (weakGammaOmegaPlus α β)
    (∀ δ > 0, ∃ τ ∈ Ioo (τbar * ttau_m) (τbar * ttau_m + δ), ∃ z : ℂ,
      0 < z.re ∧ wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0) ∧
    (∀ δ > 0, ∃ τ ∈ Ioo (τbar * ttau_vm) (τbar * ttau_vm + δ), ∃ z : ℂ,
      0 < z.re ∧ wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0) ∧
    (∀ δ > 0, ∃ τ ∈ Ioo (τbar * ttau_vp - δ) (τbar * ttau_vp), ∃ z : ℂ,
      0 < z.re ∧ wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0) ∧
    (∀ δ > 0, ∃ τ ∈ Ioo (τbar * ttau_p - δ) (τbar * ttau_p), ∃ z : ℂ,
      0 < z.re ∧ wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0) := by
  obtain ⟨hωm, hmu1, hu1vm, hvm, hvp, hvpu3, hu3ωp, hωp, hiff⟩ :=
    weakGammaCase1_pink_roots hβ hα₁ hα₂
  have hβ₁ : 1 < β := by linarith
  have hbu := weakGammaU2_bounds hβ₁
  have hωm_u2 := hmu1.trans (hu1vm.trans hvm); have hvm_pos := hωm.trans (hmu1.trans hu1vm)
  have hvp_max := hωp.trans' (hvpu3.trans hu3ωp); have hu2_ωp := hvp.trans (hvpu3.trans hu3ωp)
  exact ⟨(wg_case1_cross hτbar hdisc hβ₁ hωm (hωm_u2.trans hbu.2)
      ((hiff _ ⟨hωm.le, (hωm_u2.trans hbu.2).le⟩).mpr (Or.inl rfl))).1 hωm_u2,
    (wg_case1_cross hτbar hdisc hβ₁ hvm_pos (hvm.trans hbu.2)
      ((hiff _ ⟨hvm_pos.le, (hvm.trans hbu.2).le⟩).mpr (Or.inr (Or.inl rfl)))).1 hvm,
    (wg_case1_cross hτbar hdisc hβ₁ (hbu.1.trans hvp) hvp_max
      ((hiff _ ⟨(hbu.1.trans hvp).le, hvp_max.le⟩).mpr (Or.inr (Or.inr (Or.inl rfl))))).2 hvp,
    (wg_case1_cross hτbar hdisc hβ₁ (hbu.1.trans hu2_ωp) hωp
      ((hiff _ ⟨(hbu.1.trans hu2_ωp).le, hωp.le⟩).mpr (Or.inr (Or.inr (Or.inr rfl))))).2 hu2_ωp⟩

/-- **Case 2 cyan-region Hopf crossings** (`main2.tex` L462–468). -/
theorem weakGamma_case2_crossing {τbar α β : ℝ} (hτbar : 0 < τbar)
    (hS : inNoDelayStabilityRegion α β) (hdisc : β < α ^ 2 / 4)
    (hr1 : quadRootMinus α β < -1) (hA8 : 8 < |α - Real.sqrt (α ^ 2 - 4 * β)|) :
    let A := |α - Real.sqrt (α ^ 2 - 4 * β)|
    let ttau_m := weakGammaCase2CritDelay (weakGammaCyanMinus A)
    let ttau_p := weakGammaCase2CritDelay (weakGammaCyanPlus A)
    (∀ δ > 0, ∃ τ ∈ Ioo (τbar * ttau_m) (τbar * ttau_m + δ), ∃ z : ℂ,
      0 < z.re ∧ wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0) ∧
    (∀ δ > 0, ∃ τ ∈ Ioo (τbar * ttau_p - δ) (τbar * ttau_p), ∃ z : ℂ,
      0 < z.re ∧ wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0) := by
  set A := |α - Real.sqrt (α ^ 2 - 4 * β)|
  obtain ⟨hωm_pos, hωm_lt1, hωp_gt1, _⟩ := weakGammaCyan_bounds hA8
  have hωp_pos : 0 < weakGammaCyanPlus A := lt_trans zero_lt_one hωp_gt1
  have hneg : α - Real.sqrt (α ^ 2 - 4 * β) < -2 := by rw [quadRootMinus_def] at hr1; linarith
  have hA_eq : A = -(α - Real.sqrt (α ^ 2 - 4 * β)) := abs_of_neg (by linarith)
  have h2A : 2 / A = -1 / quadRootMinus α β := by
    rw [hA_eq, quadRootMinus_def]; field_simp [hneg.ne]
  have httm : 0 < weakGammaCase2CritDelay (weakGammaCyanMinus A) := by
    rw [weakGammaCase2CritDelay_apply]; positivity
  have http : 0 < weakGammaCase2CritDelay (weakGammaCyanPlus A) := by
    rw [weakGammaCase2CritDelay_apply]; positivity
  have hFm : wcNormCharF (fun z ↦ (1 + z)⁻¹) _ α β (Complex.I * (weakGammaCyanMinus A : ℂ)) = 0 :=
    (weakGamma_wcNormCharF_case2_iff hS hdisc hωm_pos httm).mpr
      ⟨rfl, Or.inl ⟨hr1, ((weakGammaCase2_roots_iff hA8 hωm_pos).mpr (Or.inl rfl)).trans h2A⟩⟩
  have hFp : wcNormCharF (fun z ↦ (1 + z)⁻¹) _ α β (Complex.I * (weakGammaCyanPlus A : ℂ)) = 0 :=
    (weakGamma_wcNormCharF_case2_iff hS hdisc hωp_pos http).mpr
      ⟨rfl, Or.inl ⟨hr1, ((weakGammaCase2_roots_iff hA8 hωp_pos).mpr (Or.inr rfl)).trans h2A⟩⟩
  have htm := weakGamma_case2_transversality hωm_pos
  have htp := weakGamma_case2_transversality hωp_pos
  exact ⟨(weakGamma_crossing_core hτbar hdisc.ne' httm hFm htm.1).1
      (htm.2.2.1.mpr hωm_lt1),
    (weakGamma_crossing_core hτbar hdisc.ne' http hFp htp.1).2
      (htp.2.2.2.mpr hωp_gt1)⟩

/-- Smallest normalized critical delay `\tilde{τ}_{\min}` on `\mathcal{S} \setminus \mathcal{R}_Γ`.
-/
@[expose] noncomputable def weakGammaCritDelayMin (α β : ℝ) : ℝ :=
  if α ^ 2 / 4 ≤ β then weakGammaCase1CritDelay β (weakGammaOmegaMinus α β)
  else weakGammaCase2CritDelay (weakGammaCyanMinus |α - Real.sqrt (α ^ 2 - 4 * β)|)

/-- Definitional unfolding of `weakGammaCritDelayMin`. -/
lemma weakGammaCritDelayMin_def : weakGammaCritDelayMin = fun α β ↦
    if α ^ 2 / 4 ≤ β then weakGammaCase1CritDelay β (weakGammaOmegaMinus α β)
    else weakGammaCase2CritDelay (weakGammaCyanMinus |α - Real.sqrt (α ^ 2 - 4 * β)|) := rfl

/-- Pointwise evaluation of `weakGammaCritDelayMin`. -/
@[simp] lemma weakGammaCritDelayMin_apply (α β : ℝ) : weakGammaCritDelayMin α β =
    if α ^ 2 / 4 ≤ β then weakGammaCase1CritDelay β (weakGammaOmegaMinus α β)
    else weakGammaCase2CritDelay (weakGammaCyanMinus |α - Real.sqrt (α ^ 2 - 4 * β)|) := rfl

/-- Largest normalized critical delay `\tilde{τ}_{\max}` on `\mathcal{S} \setminus \mathcal{R}_Γ`.
-/
@[expose] noncomputable def weakGammaCritDelayMax (α β : ℝ) : ℝ :=
  if α ^ 2 / 4 ≤ β then weakGammaCase1CritDelay β (weakGammaOmegaPlus α β)
  else weakGammaCase2CritDelay (weakGammaCyanPlus |α - Real.sqrt (α ^ 2 - 4 * β)|)

/-- Definitional unfolding of `weakGammaCritDelayMax`. -/
lemma weakGammaCritDelayMax_def : weakGammaCritDelayMax = fun α β ↦
    if α ^ 2 / 4 ≤ β then weakGammaCase1CritDelay β (weakGammaOmegaPlus α β)
    else weakGammaCase2CritDelay (weakGammaCyanPlus |α - Real.sqrt (α ^ 2 - 4 * β)|) := rfl

/-- Pointwise evaluation of `weakGammaCritDelayMax`. -/
@[simp] lemma weakGammaCritDelayMax_apply (α β : ℝ) : weakGammaCritDelayMax α β =
    if α ^ 2 / 4 ≤ β then weakGammaCase1CritDelay β (weakGammaOmegaPlus α β)
    else weakGammaCase2CritDelay (weakGammaCyanPlus |α - Real.sqrt (α ^ 2 - 4 * β)|) := rfl

private lemma case1_roots_interval {α β : ℝ} (hS : inNoDelayStabilityRegion α β)
    (hdisc : α ^ 2 / 4 ≤ β) (hnot : ¬ inWeakGammaRegion α β) :
    1 < β ∧ 0 < weakGammaOmegaMinus α β ∧ weakGammaOmegaMinus α β ≤ weakGammaU2 β ∧
      weakGammaU2 β ≤ weakGammaOmegaPlus α β ∧ weakGammaOmegaPlus α β < weakGammaOmegaMax β ∧
      ∀ ω ∈ Icc 0 (weakGammaOmegaMax β), weakGammaF β ω = α →
        weakGammaOmegaMinus α β ≤ ω ∧ ω ≤ weakGammaOmegaPlus α β := by
  have hS' := inNoDelayStabilityRegion_iff.mp hS
  have hβ1 : 1 < β := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hdisc with rfl | hstrict
    · exact hnot ⟨hS, ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl (α ^ 2 / 4)) h) ▸
        ⟨by nlinarith, by nlinarith [sq_nonneg (α + 8)]⟩⟩
    · have hs : Real.sqrt β ≤ 1 := le_sq_nn' zero_le_one
        (by rw [one_pow, Real.sq_sqrt (lt_of_le_of_lt (by positivity) hstrict).le]; exact hle)
      set t := Real.sqrt (Real.sqrt β)
      have htsq : t ^ 2 = Real.sqrt β := Real.sq_sqrt (Real.sqrt_nonneg β)
      have ht1 : t ≤ 1 := le_sq_nn' zero_le_one (by rw [one_pow, htsq]; exact hs)
      have : 1 ≤ 8 - 8 * t + Real.sqrt β := by
        rw [← htsq]; nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (by linarith : 0 ≤ 7 - t)]
      exact hnot ⟨hS, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hstrict)) ▸
        ⟨by linarith, by linarith⟩⟩
  have hsβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr (by linarith)
  have hsβ_sq : Real.sqrt β ^ 2 = β := Real.sq_sqrt (by linarith)
  have hα_ge : -2 * Real.sqrt β ≤ α := by
    have : α ^ 2 ≤ (2 * Real.sqrt β) ^ 2 := by rw [mul_pow, hsβ_sq]; linarith
    nlinarith [hsβ_pos]
  have hα_lt : α < 4 - 2 * Real.sqrt β := by
    have : (2 * Real.sqrt β) ^ 2 < (4 - α) ^ 2 := by rw [mul_pow, hsβ_sq]; linarith [hS'.2.2]
    nlinarith [hsβ_pos, hS'.1]
  set c := (1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := by
    have : Real.sqrt (α + 2 * Real.sqrt β) < 2 :=
      lt_sq_nn' (by norm_num) (by rw [Real.sq_sqrt (by linarith)]; linarith)
    dsimp [c]; linarith
  have hbu := weakGammaU2_bounds hβ1
  have hgu2_le : weakGammaG β (weakGammaU2 β) ≤ c := by
    rcases le_or_gt 16 β with h16 | hlt16
    · have hs4 : 4 ≤ Real.sqrt β :=
        le_sq_nn' (Real.sqrt_nonneg β) (by rw [Real.sq_sqrt (by linarith)]; linarith)
      have hr2 : 2 ≤ Real.sqrt (Real.sqrt β) :=
        le_sq_nn' (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (Real.sqrt_nonneg β)]; linarith)
      rw [weakGammaG_u2 hβ1]; linarith
    · have hstrict : α ^ 2 / 4 < β := lt_of_le_of_ne hdisc fun heq ↦ hnot ⟨hS,
        ite_eq_left_iff.mpr (fun hne ↦ absurd heq.symm.le hne) ▸
          ⟨by nlinarith, by nlinarith [sq_pos_of_ne_zero (by nlinarith : α + 8 ≠ 0)]⟩⟩
      have hα_not : 2 * (8 - 8 * Real.sqrt (Real.sqrt β) + Real.sqrt β) ≤ α := by
        by_contra hlt; exact hnot ⟨hS, ite_eq_right_iff.mpr (fun h ↦ absurd h
          (not_le.mpr hstrict)) ▸ ⟨hlt16, not_le.mp hlt⟩⟩
      have hfu2 := weakGammaF_eq_four_sq hβ1 hbu.1.le hbu.2.le; rw [weakGammaF_u2 hβ1] at hfu2
      exact le_sq_nn' hc0 (by dsimp [c]; rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith)
  set B := 1 - Real.sqrt β + (1 - c) ^ 2; set C := (1 - c) ^ 2; set D := 16 * (B ^ 2 - 4 * C)
  have h1g_nn : ∀ ω : ℝ, 0 ≤ ω → 0 ≤ 1 - weakGammaG β ω := fun ω hω0 ↦ by
    rw [weakGammaG_def, sub_sub_cancel]; exact mul_nonneg hω0 (Real.sqrt_nonneg _)
  have hquad_rel : ∀ ω : ℝ, 0 ≤ ω → ω ≤ weakGammaOmegaMax β →
      (ω ^ 2) ^ 2 + B * ω ^ 2 + C =
        (1 + ω ^ 2) * ((weakGammaG β ω - c) * ((1 - c) + (1 - weakGammaG β ω))) := fun ω h0 h1 ↦ by
    have hrad : 0 ≤ -1 + Real.sqrt β / (1 + ω ^ 2) := by
      have hsq : ω ^ 2 ≤ weakGammaOmegaMax β ^ 2 := by nlinarith
      rw [sq_weakGammaOmegaMax hβ1.le] at hsq
      linarith [(one_le_div (by positivity : 0 < 1 + ω ^ 2)).mpr
        (by linarith : 1 + ω ^ 2 ≤ Real.sqrt β)]
    have h1g_sq : (1 - weakGammaG β ω) ^ 2 = ω ^ 2 * (-1 + Real.sqrt β / (1 + ω ^ 2)) := by
      rw [weakGammaG_def, sub_sub_cancel, mul_pow, Real.sq_sqrt hrad]
    have hden : 1 + ω ^ 2 ≠ 0 := by positivity
    dsimp [B, C]; rw [show (weakGammaG β ω - c) * ((1 - c) + (1 - weakGammaG β ω)) =
      (1 - c) ^ 2 - (1 - weakGammaG β ω) ^ 2 by ring, h1g_sq]; field_simp; ring
  have hPm : (weakGammaU2 β ^ 2) ^ 2 + B * weakGammaU2 β ^ 2 + C ≤ 0 := by
    rw [hquad_rel (weakGammaU2 β) hbu.1.le hbu.2.le]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgu2_le) (by linarith [h1g_nn _ hbu.1.le]))
  have hPr : 0 < (weakGammaOmegaMax β ^ 2) ^ 2 + B * weakGammaOmegaMax β ^ 2 + C := by
    rw [hquad_rel _ (weakGammaOmegaMax_pos hβ1).le le_rfl, weakGammaG_omegaMax hβ1.le]
    exact mul_pos (by positivity) (mul_pos (sub_pos.mpr hc1) (by linarith))
  have hD_nn : 0 ≤ D := by
    have : (2 * weakGammaU2 β ^ 2 + B) ^ 2 =
        4 * ((weakGammaU2 β ^ 2) ^ 2 + B * weakGammaU2 β ^ 2 + C) + (B ^ 2 - 4 * C) := by ring
    dsimp [D]; nlinarith [sq_nonneg (2 * weakGammaU2 β ^ 2 + B)]
  set x1 := (-4 * B - Real.sqrt D) / 8; set x2 := (-4 * B + Real.sqrt D) / 8
  have hfact : ∀ x : ℝ, x ^ 2 + B * x + C = (x - x1) * (x - x2) := fun x ↦ by
    rw [show C = (16 * B ^ 2 - Real.sqrt D ^ 2) / 64 by
      rw [Real.sq_sqrt hD_nn, show D = 16 * (B ^ 2 - 4 * C) from rfl]; ring]; dsimp [x1, x2]; ring
  have hx12 : x1 ≤ x2 := by dsimp [x1, x2]; linarith [Real.sqrt_nonneg D]
  have hm_prod := hfact (weakGammaU2 β ^ 2) ▸ hPm
  have hx1m : x1 ≤ weakGammaU2 β ^ 2 := by nlinarith
  have hmx2 : weakGammaU2 β ^ 2 ≤ x2 := by nlinarith
  have hx1_pos : 0 < x1 := by
    have h0 := hfact 0; nlinarith [sq_pos_of_pos (sub_pos.mpr hc1), sq_pos_of_pos hbu.1, hmx2]
  have hx2r : x2 < weakGammaOmegaMax β ^ 2 := by
    have hlt := pow_lt_pow_left₀ hbu.2 hbu.1.le two_ne_zero
    have hpr := hfact (weakGammaOmegaMax β ^ 2) ▸ hPr; nlinarith
  have hRsq := Real.sq_sqrt (by linarith : 0 ≤ α + 2 * Real.sqrt β)
  have hc_sq : (1 - c) ^ 2 = 1 - Real.sqrt (α + 2 * Real.sqrt β) + (α + 2 * Real.sqrt β) / 4 := by
    dsimp [c]; linear_combination hRsq / 4
  have hB_eq : -4 * B = -8 - α + 4 * Real.sqrt (α + 2 * Real.sqrt β) + 2 * Real.sqrt β := by
    dsimp [B]; rw [hc_sq]; ring
  have hD_eq : D = (α - 2 * Real.sqrt β) *
      (16 + α - 8 * Real.sqrt (α + 2 * Real.sqrt β) - 2 * Real.sqrt β) := by
    dsimp [D, B, C]; rw [hc_sq]; linear_combination 16 * hRsq
  have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hωm_eq : weakGammaOmegaMinus α β = Real.sqrt x1 := by
    have hx : -8 - α - Real.sqrt ((α - 2 * Real.sqrt β) * (16 + α - 8 * Real.sqrt
        (α + 2 * Real.sqrt β) - 2 * Real.sqrt β)) + 4 * Real.sqrt (α + 2 * Real.sqrt β) +
        2 * Real.sqrt β = -4 * B - Real.sqrt D := by rw [hB_eq, hD_eq]; ring
    rw [weakGammaOmegaMinus_def, Real.sqrt_div' _ (by norm_num), hs8, hx]
  have hωp_eq : weakGammaOmegaPlus α β = Real.sqrt x2 := by
    have hx : -8 - α + Real.sqrt ((α - 2 * Real.sqrt β) * (16 + α - 8 * Real.sqrt
        (α + 2 * Real.sqrt β) - 2 * Real.sqrt β)) + 4 * Real.sqrt (α + 2 * Real.sqrt β) +
        2 * Real.sqrt β = -4 * B + Real.sqrt D := by rw [hB_eq, hD_eq]; ring
    rw [weakGammaOmegaPlus_def, Real.sqrt_div' _ (by norm_num), hs8, hx]
  have hωm_pos : 0 < weakGammaOmegaMinus α β := hωm_eq ▸ Real.sqrt_pos.mpr hx1_pos
  have hωm_sq : weakGammaOmegaMinus α β ^ 2 = x1 := hωm_eq ▸ Real.sq_sqrt hx1_pos.le
  have hωp_sq : weakGammaOmegaPlus α β ^ 2 = x2 :=
    hωp_eq ▸ Real.sq_sqrt (le_trans (sq_nonneg _) hmx2)
  have hωm_u2 := le_sq_nn' hbu.1.le (hωm_sq.symm ▸ hx1m)
  have hu2_ωp := le_sq_nn' (hωp_eq ▸ Real.sqrt_nonneg _) (hωp_sq.symm ▸ hmx2)
  have hωp_max := lt_sq_nn' (weakGammaOmegaMax_pos hβ1).le (hωp_sq.symm ▸ hx2r)
  have hg_eq_c : ∀ ω₀ : ℝ, 0 ≤ ω₀ → ω₀ ≤ weakGammaOmegaMax β →
      (ω₀ ^ 2) ^ 2 + B * ω₀ ^ 2 + C = 0 → weakGammaG β ω₀ = c := fun ω₀ h0 h1 hq ↦ by
    have hE := hquad_rel ω₀ h0 h1; rw [hq] at hE
    have hp1 : (1 + ω₀ ^ 2) ≠ 0 := by positivity
    have hp2 : (1 - c) + (1 - weakGammaG β ω₀) ≠ 0 := by linarith [h1g_nn _ h0]
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hE.symm).resolve_left hp1)).resolve_right
      hp2)
  refine ⟨hβ1, hωm_pos, hωm_u2, hu2_ωp, hωp_max, fun ω hω hfeq ↦ ?_⟩
  rw [weakGammaF_eq_four_sq hβ1 hω.1 hω.2] at hfeq
  have hg_le : weakGammaG β ω ≤ c := le_sq_nn' hc0 (by
    dsimp [c]; rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith)
  rcases le_total ω (weakGammaU2 β) with hle | hge
  · refine ⟨?_, hle.trans hu2_ωp⟩; by_contra hlt; push Not at hlt
    have hgm := hg_eq_c _ hωm_pos.le (hωm_u2.trans hbu.2.le) (by rw [hωm_sq, hfact]; simp)
    linarith [strictAntiOn_weakGammaG hβ1 ⟨hω.1, hle⟩ ⟨hωm_pos.le, hωm_u2⟩ hlt]
  · refine ⟨hωm_u2.trans hge, ?_⟩; by_contra hlt; push Not at hlt
    have hgp := hg_eq_c _ (hbu.1.le.trans hu2_ωp) hωp_max.le (by rw [hωp_sq, hfact]; simp)
    linarith [strictMonoOn_weakGammaG hβ1 ⟨hu2_ωp, hωp_max.le⟩ ⟨hge, hω.2⟩ hlt]

private lemma cyan_bounds_le {A₂ A₁ : ℝ} (hA₂ : 8 ≤ A₂) (hle : A₂ ≤ A₁) :
    0 < weakGammaCyanMinus A₁ ∧ weakGammaCyanMinus A₁ ≤ weakGammaCyanMinus A₂ ∧
      weakGammaCyanMinus A₂ ≤ 1 ∧ 1 ≤ weakGammaCyanPlus A₂ ∧
      weakGammaCyanPlus A₂ ≤ weakGammaCyanPlus A₁ := by
  have hprod : ∀ A : ℝ, 8 ≤ A → weakGammaCyanMinus A * weakGammaCyanPlus A = 1 ∧
      0 < weakGammaCyanMinus A ∧ weakGammaCyanMinus A ≤ 1 ∧ 1 ≤ weakGammaCyanPlus A := fun A hA ↦ by
    have hAsq := Real.sq_sqrt (by linarith : 0 ≤ A)
    have hqsq := Real.sq_sqrt (by linarith : 0 ≤ -8 + A)
    have hq_lt_A : Real.sqrt (-8 + A) < Real.sqrt A :=
      lt_sq_nn' (Real.sqrt_nonneg A) (by rw [hqsq, hAsq]; linarith)
    have hp : weakGammaCyanMinus A * weakGammaCyanPlus A = 1 := by
      rw [weakGammaCyanMinus_def, weakGammaCyanPlus_def]; field_simp
      linear_combination hAsq - hqsq - 4 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hm_pos : 0 < weakGammaCyanMinus A := by
      rw [weakGammaCyanMinus_def]; exact div_pos (by linarith) (by positivity)
    have hm_le_p : weakGammaCyanMinus A ≤ weakGammaCyanPlus A := by
      rw [weakGammaCyanMinus_def, weakGammaCyanPlus_def]
      gcongr; linarith [Real.sqrt_nonneg (-8 + A)]
    exact ⟨hp, hm_pos, by nlinarith, by nlinarith⟩
  have h1 := hprod A₁ (hA₂.trans hle); have h2 := hprod A₂ hA₂
  have hplus : weakGammaCyanPlus A₂ ≤ weakGammaCyanPlus A₁ := by
    rw [weakGammaCyanPlus_def, weakGammaCyanPlus_def]; gcongr
  exact ⟨h1.2.1, by nlinarith, h2.2.2.1, h2.2.2.2, hplus⟩

private lemma critDelay_bounds_of_outside {α β : ℝ} (hS : inNoDelayStabilityRegion α β)
    (hnot : ¬ inWeakGammaRegion α β) :
    0 < weakGammaCritDelayMin α β ∧ weakGammaCritDelayMin α β ≤ weakGammaCritDelayMax α β ∧
      ∀ ttau > (0 : ℝ), ∀ ω : ℝ,
        wcNormCharF (fun z ↦ (1 + z)⁻¹) ttau α β (Complex.I * (ω : ℂ)) = 0 →
        weakGammaCritDelayMin α β ≤ ttau ∧ ttau ≤ weakGammaCritDelayMax α β := by
  have hroot_pos : ∀ {ttau ω : ℝ}, 0 < ttau → 0 < ω →
      wcNormCharF (fun z ↦ (1 + z)⁻¹) ttau α β (Complex.I * (ω : ℂ)) = 0 →
      weakGammaCritDelayMin α β ≤ ttau ∧ ttau ≤ weakGammaCritDelayMax α β :=
    fun {ttau ω} httau hω hF ↦ by
      rcases le_or_gt (α ^ 2 / 4) β with hdisc | hdisc
      · obtain ⟨hβ, hω_max, htt, hfeq⟩ := (weakGamma_wcNormCharF_case1_iff hdisc hω httau).mp hF
        obtain ⟨_, hωm_pos, hωm_u2, hu2_ωp, hωp_max, hb⟩ := case1_roots_interval hS hdisc hnot
        have hbu := weakGammaU2_bounds hβ; obtain ⟨hlo, hhi⟩ := hb ω ⟨hω.le, hω_max.le⟩ hfeq
        have hmono := weakGammaCase1CritDelay_strictMonoOn hβ
        simp only [weakGammaCritDelayMin_apply, weakGammaCritDelayMax_apply,
          ite_eq_left_iff.mpr (fun h ↦ absurd hdisc h), htt]
        exact ⟨hmono.monotoneOn ⟨hωm_pos, hωm_u2.trans_lt hbu.2⟩ ⟨hω, hω_max⟩ hlo,
          hmono.monotoneOn ⟨hω, hω_max⟩ ⟨hbu.1.trans_le hu2_ωp, hωp_max⟩ hhi⟩
      · obtain ⟨htt, h8A₁, hdisj⟩ := weakGamma_case2_root_bounds hS hdisc hω httau hF
        simp only [weakGammaCritDelayMin_apply, weakGammaCritDelayMax_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hdisc)), htt,
          weakGammaCase2CritDelay_apply]
        set A₁ := |α - Real.sqrt (α ^ 2 - 4 * β)|
        have hsq : ∀ {A : ℝ}, 8 ≤ A → A ≤ A₁ →
            (ω = weakGammaCyanMinus A ∨ ω = weakGammaCyanPlus A) →
            weakGammaCyanMinus A₁ ^ 2 ≤ ω ^ 2 ∧ ω ^ 2 ≤ weakGammaCyanPlus A₁ ^ 2 :=
          fun h8A hle hω_eq ↦ by
            have hcb := cyan_bounds_le h8A hle
            rcases hω_eq with rfl | rfl <;>
              exact ⟨by nlinarith [hcb.1, hcb.2.1, hcb.2.2.1, hcb.2.2.2.1],
                by nlinarith [hcb.1, hcb.2.1, hcb.2.2.1, hcb.2.2.2.1, hcb.2.2.2.2]⟩
        rcases hdisj with hω₁ | ⟨h8A₂, hA₂_lt, hω₂⟩
        · exact hsq h8A₁ le_rfl hω₁
        · exact hsq h8A₂ hA₂_lt.le hω₂
  have hmin_le : 0 < weakGammaCritDelayMin α β ∧
      weakGammaCritDelayMin α β ≤ weakGammaCritDelayMax α β := by
    rcases le_or_gt (α ^ 2 / 4) β with hdisc | hdisc
    · obtain ⟨hβ, hωm_pos, hωm_u2, hu2_ωp, hωp_max, _⟩ := case1_roots_interval hS hdisc hnot
      have hbu := weakGammaU2_bounds hβ
      simp only [weakGammaCritDelayMin_apply, weakGammaCritDelayMax_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd hdisc h)]
      exact ⟨weakGammaCase1CritDelay_pos hβ hωm_pos (hωm_u2.trans_lt hbu.2),
        (weakGammaCase1CritDelay_strictMonoOn hβ).monotoneOn
          ⟨hωm_pos, hωm_u2.trans_lt hbu.2⟩ ⟨hbu.1.trans_le hu2_ωp, hωp_max⟩ (hωm_u2.trans hu2_ωp)⟩
    · have hS' := inNoDelayStabilityRegion_iff.mp hS
      have h8A₁ : 8 ≤ |α - Real.sqrt (α ^ 2 - 4 * β)| := by
        by_contra hlt; push Not at hlt
        have hc := (case2_no_root_region_iff hS'.1 hS'.2.1 hdisc).mp hlt
        exact hnot ⟨hS, ite_eq_left_iff.mpr (fun h ↦ absurd hdisc.le h) ▸
          ⟨hc.1, by linarith [hc.2]⟩⟩
      have hcb := cyan_bounds_le h8A₁ le_rfl
      simp only [weakGammaCritDelayMin_apply, weakGammaCritDelayMax_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hdisc)), weakGammaCase2CritDelay_apply]
      exact ⟨pow_pos hcb.1 2, by nlinarith [hcb.1, hcb.2.2.1, hcb.2.2.2.1]⟩
  refine ⟨hmin_le.1, hmin_le.2, fun ttau httau ω hF ↦ ?_⟩
  rcases lt_trichotomy ω 0 with hneg | rfl | hω_pos
  · exact hroot_pos httau (neg_pos.mpr hneg) (by rw [wcNormCharF_weakGamma_conj, hF, map_zero])
  · exact False.elim (wcNormCharF_weakGamma_zero_ne (inNoDelayStabilityRegion_iff.mp hS).2.1
      httau hF)
  · exact hroot_pos httau hω_pos hF

/-- **Weak Gamma stability before onset and large-delay stability regain** (`main2.tex` L458–485).
-/
theorem thm_weakGamma_stability_below_and_large_delay {τbar α β : ℝ} (hτbar : 0 < τbar)
    (hS : inNoDelayStabilityRegion α β) (hnot : ¬ inWeakGammaRegion α β) :
    0 < weakGammaCritDelayMin α β ∧ weakGammaCritDelayMin α β ≤ weakGammaCritDelayMax α β ∧
      (∀ τ : ℝ, 0 ≤ τ → τ < τbar * weakGammaCritDelayMin α β →
        ∀ z : ℂ, wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0 →
          z.re < 0) ∧
      (∀ τ : ℝ, τbar * weakGammaCritDelayMax α β < τ →
        ∀ z : ℂ, wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0 →
          z.re < 0) := by
  obtain ⟨hmin_pos, hmin_le, hroot_bnds⟩ := critDelay_bounds_of_outside hS hnot
  refine ⟨hmin_pos, hmin_le, ?_, ?_⟩
  · intro τ hτ0 hτ_lt z hz
    rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
    · have hL0 : laplaceTransform (weakGammaMeasure 0) z = 0 := by
        simp [laplaceTransform_def, weakGammaMeasure_def]
      rw [hL0, wcReducedCharExpr_def] at hz
      simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
        sub_zero, add_zero, pow_eq_zero_iff (by norm_num : 4 ≠ 0), add_eq_zero_iff_eq_neg] at hz
      rw [hz]; simp [inv_pos.mpr hτbar]
    · by_contra hge; push Not at hge
      have hlt_min : τ / τbar < weakGammaCritDelayMin α β := (div_lt_iff₀ hτbar).mpr (by linarith)
      have hw := forall_re_neg_wgHomotopyPoly hS (div_pos hτ_pos hτbar)
        (fun c hc ω hF ↦ by
          rw [(wgHomotopyPoly_imag_eq α β c ω hc.1).1] at hF
          linarith [(hroot_bnds c hc.1 (c * ω) hF).1, hc.2])
        ((τbar : ℂ) * z) (wgHomotopyPoly_wcReduced hτbar hge hτ_pos hz).1
      rw [Complex.re_ofReal_mul] at hw; nlinarith
  · intro τ hτ_gt z hz
    have hτ_pos : 0 < τ := lt_trans (mul_pos hτbar (lt_of_lt_of_le hmin_pos hmin_le)) hτ_gt
    by_contra hge; push Not at hge
    have hgt_max : weakGammaCritDelayMax α β < τ / τbar := (lt_div_iff₀ hτbar).mpr (by linarith)
    have hw := forall_re_neg_wgHomotopyPoly hS (div_pos hτbar hτ_pos)
      (fun c hc ω hF ↦ by
        rw [(wgHomotopyPoly_imag_eq α β c ω hc.1).2] at hF
        have hc_inv : τ / τbar ≤ c⁻¹ :=
          le_inv_of_le_inv₀ hc.1 (by simpa [inv_div] using hc.2)
        linarith [(hroot_bnds c⁻¹ (inv_pos.mpr hc.1) ω hF).2, hc_inv])
      ((τ : ℂ) * z) (wgHomotopyPoly_wcReduced hτbar hge hτ_pos hz).2
    rw [Complex.re_ofReal_mul] at hw; nlinarith

/-- Non-vacuity witnesses for Section 3.4: `\mathcal{R}_Γ \ \mathcal{R}` at `(-3, -2)` and
`(0, 3 / 2)`, Case 2 cyan window + regain at `(-5, 0)`, and Case 1 gray window + regain at
`(-2, 4)`. -/
theorem weakGammaStability_witnesses :
    (∀ τbar τ : ℝ, 0 < τbar → 0 < τ →
      (∀ z : ℂ, wcReducedCharExpr τbar (-3) (-2) (laplaceTransform (weakGammaMeasure τ) z) z = 0 →
        z.re < 0) ∧
      (∀ z : ℂ, wcReducedCharExpr τbar 0 (3 / 2) (laplaceTransform (weakGammaMeasure τ) z) z = 0 →
        z.re < 0)) ∧
    (inNoDelayStabilityRegion (-5) 0 ∧ ¬ inWeakGammaRegion (-5) 0 ∧
      (∀ τ : ℝ, 0 ≤ τ → τ < weakGammaCritDelayMin (-5) 0 →
        ∀ z : ℂ, wcReducedCharExpr 1 (-5) 0 (laplaceTransform (weakGammaMeasure τ) z) z = 0 →
          z.re < 0) ∧
      (∀ τ : ℝ, weakGammaCritDelayMax (-5) 0 < τ →
        ∀ z : ℂ, wcReducedCharExpr 1 (-5) 0 (laplaceTransform (weakGammaMeasure τ) z) z = 0 →
          z.re < 0)) ∧
    (inNoDelayStabilityRegion (-2) 4 ∧ ¬ inWeakGammaRegion (-2) 4 ∧
      (∀ δ > (0 : ℝ), ∃ τ ∈ Ioo (weakGammaCase1CritDelay 4 (weakGammaOmegaMinus (-2) 4))
        (weakGammaCase1CritDelay 4 (weakGammaOmegaMinus (-2) 4) + δ), ∃ z : ℂ,
          0 < z.re ∧ wcReducedCharExpr 1 (-2) 4 (laplaceTransform (weakGammaMeasure τ) z) z = 0) ∧
      (∀ τ : ℝ, weakGammaCritDelayMax (-2) 4 < τ →
        ∀ z : ℂ, wcReducedCharExpr 1 (-2) 4 (laplaceTransform (weakGammaMeasure τ) z) z = 0 →
          z.re < 0)) := by
  have hw := inWeakGammaRegion_boundary_witness
  have hS5 : inNoDelayStabilityRegion (-5) 0 := by rw [inNoDelayStabilityRegion_iff]; norm_num
  have hnot5 : ¬ inWeakGammaRegion (-5) 0 := by
    rw [inWeakGammaRegion_iff, ite_eq_left_iff.mpr (fun h ↦ absurd h (by norm_num))]; norm_num
  have h5 := thm_weakGamma_stability_below_and_large_delay one_pos hS5 hnot5
  have hS2 : inNoDelayStabilityRegion (-2) 4 := by rw [inNoDelayStabilityRegion_iff]; norm_num
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs2 : 22 < 16 * Real.sqrt 2 :=
    lt_sq_nn' (by positivity) (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hnot2 : ¬ inWeakGammaRegion (-2) 4 := by
    rw [inWeakGammaRegion_iff, ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num))]
    rintro ⟨_, _, hlt⟩; rw [hs4] at hlt; linarith
  have h2 := thm_weakGamma_stability_below_and_large_delay one_pos hS2 hnot2
  have hgray2 := weakGamma_case1_gray_crossing one_pos (by norm_num : (-2 : ℝ) ^ 2 / 4 < 4)
    (by norm_num) (by rw [hs4]; linarith) (by rw [hs4]; norm_num)
  refine ⟨fun τbar τ hτbar hτ ↦ ⟨thm_weakGamma_delayIndep_stability hτbar hτ hw.1,
      thm_weakGamma_delayIndep_stability hτbar hτ hw.2.2.1⟩,
    ⟨hS5, hnot5, by simpa using h5.2.2.1, by simpa using h5.2.2.2⟩,
    ⟨hS2, hnot2, by simpa using hgray2.1, by simpa using h2.2.2.2⟩⟩

end Papers.arxiv_2307_06628
