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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dirac Discrete-Delay Stability and Critical Delay Analysis

Formalization of Section 3.3 of Kaslik–Kökövics–Rădulescu (`arXiv:2307.06628`, `main2.tex`
lines 406–446) under standard Lean axioms (`diracCase1Omega`, `diracCase1CritDelay`,
`diracCase2Omega`, `diracCase2OmegaR2`, `diracCase2FirstDelay`, `diracCase1_roots_iff`,
`diracCase1_ordering`, `diracCase2_firstDelay_eq`, `diracCase2_roots_and_ordering`,
`dirac_transversality_pos`, `thm_dirac_stability_below_crit`, `thm_dirac_instability_above_crit`,
`thm_dirac_criticalDelays_instability`, `diracStability_witnesses`).

## Source correspondence

- `main2.tex` lines 406–446 (Section 3.3, "Illustration for the Dirac kernel").

## Formalization Notes

- None affecting lines 406–446; in Case 2 (`main2.tex` line 426), solving
  `|sin ω| = √(2 / |α - √(α² - 4β)|)` yields both `ω_k^±`, of which only `ω_k^+` (`k ≥ 0`)
  satisfies `0 < tan ω` and yields positive delays `ttau > 0`.
-/

public section

namespace Papers.arxiv_2307_06628

open Complex Filter MeasureTheory Set Topology

/-! ### 1. Critical Frequency / Delay Definitions and Dirac Laplace Bridge -/

/-- Case 1 (`β ≥ α² / 4`, `β > 1`) critical frequency branch `ω_k^±` for the Dirac kernel. -/
@[expose] noncomputable def diracCase1Omega (α β : ℝ) (k : ℤ) (s : ℝ) : ℝ :=
  s * (1 / 2 * Real.arccos (α / (2 * Real.sqrt β))) + (k : ℝ) * Real.pi -
    Real.arctan (Real.sqrt (Real.sqrt β - 1))

/-- Definitional unfolding of `diracCase1Omega`. -/
lemma diracCase1Omega_def (α β : ℝ) (k : ℤ) (s : ℝ) : diracCase1Omega α β k s =
    s * (1 / 2 * Real.arccos (α / (2 * Real.sqrt β))) + (k : ℝ) * Real.pi -
      Real.arctan (Real.sqrt (Real.sqrt β - 1)) := rfl

/-- Case 1 critical normalized delay `\tilde{τ}^*(ω) = ω / √(√β - 1)` for the Dirac kernel. -/
@[expose] noncomputable def diracCase1CritDelay (β ω : ℝ) : ℝ := ω / Real.sqrt (Real.sqrt β - 1)

/-- Definitional unfolding of `diracCase1CritDelay`. -/
lemma diracCase1CritDelay_def (β ω : ℝ) :
    diracCase1CritDelay β ω = ω / Real.sqrt (Real.sqrt β - 1) := rfl

/-- Case 2 (`β < α² / 4`) `r₁` critical frequency branch `ω_k^±` for the Dirac kernel. -/
@[expose] noncomputable def diracCase2Omega (α β : ℝ) (k : ℤ) (s : ℝ) : ℝ :=
  s * Real.arcsin (Real.sqrt (2 / |α - Real.sqrt (α ^ 2 - 4 * β)|)) + (k : ℝ) * Real.pi

/-- Definitional unfolding of `diracCase2Omega`. -/
lemma diracCase2Omega_def (α β : ℝ) (k : ℤ) (s : ℝ) : diracCase2Omega α β k s =
    s * Real.arcsin (Real.sqrt (2 / |α - Real.sqrt (α ^ 2 - 4 * β)|)) + (k : ℝ) * Real.pi := rfl

/-- Case 2(ii) `r₂` critical frequency branch for the Dirac kernel. -/
@[expose] noncomputable def diracCase2OmegaR2 (α β : ℝ) (k : ℤ) (s : ℝ) : ℝ :=
  s * Real.arcsin (Real.sqrt (2 / |α + Real.sqrt (α ^ 2 - 4 * β)|)) + (k : ℝ) * Real.pi

/-- Definitional unfolding of `diracCase2OmegaR2`. -/
lemma diracCase2OmegaR2_def (α β : ℝ) (k : ℤ) (s : ℝ) : diracCase2OmegaR2 α β k s =
    s * Real.arcsin (Real.sqrt (2 / |α + Real.sqrt (α ^ 2 - 4 * β)|)) + (k : ℝ) * Real.pi := rfl

/-- Case 2 first critical normalized delay `\tilde{τ}^*(ω₀⁺)` (`main2.tex` line 430). -/
@[expose] noncomputable def diracCase2FirstDelay (α β : ℝ) : ℝ :=
  Real.arcsin (Real.sqrt (2 / |α - Real.sqrt (α ^ 2 - 4 * β)|)) *
    Real.sqrt (2 / (|α - Real.sqrt (α ^ 2 - 4 * β)| - 2))

/-- Definitional unfolding of `diracCase2FirstDelay`. -/
lemma diracCase2FirstDelay_def (α β : ℝ) : diracCase2FirstDelay α β =
    Real.arcsin (Real.sqrt (2 / |α - Real.sqrt (α ^ 2 - 4 * β)|)) *
      Real.sqrt (2 / (|α - Real.sqrt (α ^ 2 - 4 * β)| - 2)) := rfl

private lemma dirac_exp_pureImag (ω : ℝ) :
    (fun z : ℂ ↦ Complex.exp (-z)) (Complex.I * (ω : ℂ)) =
      ((1 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ))) := by simp

/-- Normalized characteristic function specialization to `diracDelayMeasure τ` (`τ > 0`). -/
theorem wcNormCharF_diracDelayMeasure {τ : ℝ} (hτ : 0 < τ) (ttau α β : ℝ) (z : ℂ) :
    wcNormCharF (normLaplaceTransform (diracDelayMeasure τ) τ) ttau α β z =
      wcNormCharF (fun w ↦ Complex.exp (-w)) ttau α β z := by
  simp only [wcNormCharF_apply, wcQ_apply, normLaplaceTransform_diracDelayMeasure hτ]

/-- Scaling equivalence between `wcReducedCharExpr` and `wcNormCharF` for `diracDelayMeasure`. -/
theorem wcReducedCharExpr_diracDelayMeasure_iff {τbar τ α β : ℝ} (hτbar : τbar ≠ 0)
    (hτ : 0 < τ) (z : ℂ) :
    wcReducedCharExpr τbar α β (laplaceTransform (diracDelayMeasure τ) z) z = 0 ↔
      wcNormCharF (fun w ↦ Complex.exp (-w)) (τ / τbar) α β ((τ : ℂ) * z) = 0 := by
  have heq := wcNormCharF_eq_zero_iff_wcReducedCharExpr (μ := diracDelayMeasure τ)
    (α := α) (β := β) hτbar hτ.ne' (z := (τ : ℂ) * z)
    (by rw [normLaplaceTransform_diracDelayMeasure hτ]; exact Complex.exp_ne_zero _)
  rw [wcNormCharF_diracDelayMeasure hτ,
    mul_div_cancel_left₀ z (Complex.ofReal_ne_zero.mpr hτ.ne')] at heq
  exact heq.symm

/-! ### 2. Private Trigonometric and Algebraic Helpers -/

private lemma cos_eq_cos_iff_int (x y : ℝ) : Real.cos x = Real.cos y ↔
    ∃ k : ℤ, x = 2 * (k : ℝ) * Real.pi + y ∨ x = 2 * (k : ℝ) * Real.pi - y := by
  rw [← sub_eq_zero, Real.cos_sub_cos]
  simp only [mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, false_or, Real.sin_eq_zero_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨k, _⟩ ↦ ⟨k, Or.inr (by linarith)⟩)
      (fun ⟨k, _⟩ ↦ ⟨k, Or.inl (by linarith)⟩),
    fun ⟨k, h⟩ ↦ h.elim (fun _ ↦ Or.inr ⟨k, by linarith⟩) (fun _ ↦ Or.inl ⟨k, by linarith⟩)⟩

private lemma abs_sin_eq_iff_int (x θ : ℝ) : |Real.sin x| = |Real.sin θ| ↔
    ∃ k : ℤ, x = θ + (k : ℝ) * Real.pi ∨ x = -θ + (k : ℝ) * Real.pi := by
  have hsq : |Real.sin x| = |Real.sin θ| ↔ Real.cos (2 * x) = Real.cos (2 * θ) := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs, Real.cos_two_mul',
      Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq x; have := Real.sin_sq_add_cos_sq θ
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  rw [hsq, cos_eq_cos_iff_int]
  exact ⟨fun ⟨k, h⟩ ↦ ⟨k, h.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩,
    fun ⟨k, h⟩ ↦ ⟨k, h.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩⟩

private lemma inNoDelay_case1_omega0_pos {α β : ℝ} (hS : inNoDelayStabilityRegion α β)
    (hdisc : α ^ 2 / 4 ≤ β) (hβ : 1 < β) :
    0 < diracCase1Omega α β 0 1 ∧ α / (2 * Real.sqrt β) < 1 := by
  rw [inNoDelayStabilityRegion_iff] at hS
  have hsqrtβ_gt1 : 1 < Real.sqrt β := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hβ_sq : Real.sqrt β ^ 2 = β := Real.sq_sqrt (by linarith)
  have h4α : 2 * Real.sqrt β < 4 - α := by
    have : (2 * Real.sqrt β) ^ 2 < (4 - α) ^ 2 := by nlinarith [hS.2.2, hβ_sq]
    nlinarith [hS.1]
  let t : ℝ := Real.sqrt (Real.sqrt β - 1); let A : ℝ := Real.arctan t
  have hcos2A : Real.cos (2 * A) = (4 - 2 * Real.sqrt β) / (2 * Real.sqrt β) := by
    have hcosA : Real.cos A ^ 2 = 1 / Real.sqrt β := by
      dsimp only [A]; rw [Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity),
        show 1 + t ^ 2 = Real.sqrt β by dsimp only [t]; rw [Real.sq_sqrt (by linarith)]; ring]
    rw [Real.cos_two_mul, hcosA]; field_simp [(by linarith : 0 < Real.sqrt β).ne']; ring
  have hneg : -2 * Real.sqrt β ≤ α := by
    have : α ^ 2 ≤ (2 * Real.sqrt β) ^ 2 := by rw [mul_pow, hβ_sq]; linarith
    nlinarith [hsqrtβ_gt1]
  have harc_gt : 2 * A < Real.arccos (α / (2 * Real.sqrt β)) := by
    have hle : -1 ≤ α / (2 * Real.sqrt β) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hlt : α / (2 * Real.sqrt β) < Real.cos (2 * A) := by
      rw [hcos2A]; exact div_lt_div_of_pos_right (by linarith) (by positivity)
    have h1 := Real.arccos_lt_arccos hle hlt (Real.cos_le_one _)
    rwa [Real.arccos_cos (by linarith [Real.arctan_pos.mpr (Real.sqrt_pos.mpr (by linarith) :
      0 < t)]) (by linarith [Real.arctan_lt_pi_div_two t])] at h1
  refine ⟨?_, (div_lt_one (by positivity)).mpr (by linarith [hS.1])⟩
  rw [diracCase1Omega_def]; simp only [Int.cast_zero, zero_mul, add_zero, one_mul]; linarith

private lemma case2_root_signs {α β : ℝ} (hdisc : β < α ^ 2 / 4) :
    ((1 + α + β < 0 ∨ α < -2) → α - Real.sqrt (α ^ 2 - 4 * β) < -2) ∧
    (0 ≤ 1 + α + β → -2 ≤ α → -1 ≤ quadRootMinus α β ∧ -1 ≤ quadRootPlus α β) ∧
    (0 < 1 + α + β → α < -2 →
      α - Real.sqrt (α ^ 2 - 4 * β) < α + Real.sqrt (α ^ 2 - 4 * β) ∧
        α + Real.sqrt (α ^ 2 - 4 * β) < -2) := by
  set s : ℝ := Real.sqrt (α ^ 2 - 4 * β)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hprod : (α - s + 2) * (α + s + 2) = 4 * (1 + α + β) := by
    linear_combination -(Real.sq_sqrt (by linarith : 0 ≤ α ^ 2 - 4 * β))
  refine ⟨fun hc ↦ hc.elim (fun _ ↦ by nlinarith) (fun _ ↦ by linarith),
    fun _ _ ↦ ?_, fun _ _ ↦ ⟨by linarith, by nlinarith⟩⟩
  rw [quadRootMinus_def, quadRootPlus_def]; exact ⟨by nlinarith, by nlinarith⟩

/-! ### 3. Case 1 (`β ≥ α² / 4`, `1 < β`): Roots and Strict Ordering -/

/-- **Dirac Case 1 critical frequencies and delays** (`main2.tex` lines 410–413). -/
theorem diracCase1_roots_iff {α β ω ttau : ℝ} (hdisc : α ^ 2 / 4 ≤ β) (hβ : 1 < β)
    (hω : 0 < ω) (httau : 0 < ttau) :
    wcNormCharF (fun z ↦ Complex.exp (-z)) ttau α β (Complex.I * (ω : ℂ)) = 0 ↔
      ∃ k : ℤ, (ω = diracCase1Omega α β k 1 ∨ ω = diracCase1Omega α β k (-1)) ∧
        ttau = diracCase1CritDelay β ω := by
  rw [hopf_case1_iff hdisc hω httau zero_lt_one le_rfl (dirac_exp_pureImag ω)]
  have hsqrtβ_gt1 : 1 < Real.sqrt β := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hc_mem : α / (2 * Real.sqrt β) ∈ Set.Icc (-1 : ℝ) 1 := by
    have hsq : α ^ 2 ≤ (2 * Real.sqrt β) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
    have habs := abs_le.mp ((sq_le_sq₀ (abs_nonneg α)
      (by positivity : 0 ≤ 2 * Real.sqrt β)).mp (by rwa [sq_abs]))
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  rw [show Real.sqrt β * 1 ^ 2 - 1 = Real.sqrt β - 1 by ring]
  simp only [hβ, show 0 < Real.sqrt β - 1 by linarith, true_and, ← diracCase1CritDelay_def]
  rw [← Real.cos_arccos hc_mem.1 hc_mem.2, cos_eq_cos_iff_int]
  exact ⟨fun ⟨ht, k, hk⟩ ↦ ⟨k, hk.imp (fun _ ↦ by rw [diracCase1Omega_def]; linarith)
      (fun _ ↦ by rw [diracCase1Omega_def]; linarith), ht⟩,
    fun ⟨k, hk, ht⟩ ↦ ⟨ht, k, hk.imp (fun h ↦ by rw [diracCase1Omega_def] at h; linarith)
      (fun h ↦ by rw [diracCase1Omega_def] at h; linarith)⟩⟩

/-- **Dirac Case 1 ordering and minimum critical delay** (`main2.tex` lines 414–423). -/
theorem diracCase1_ordering {α β : ℝ} (hS : inNoDelayStabilityRegion α β)
    (hdisc : α ^ 2 / 4 ≤ β) (hβ : 1 < β) :
    diracCase1Omega α β 0 (-1) < 0 ∧ 0 < diracCase1Omega α β 0 1 ∧
    0 < diracCase1CritDelay β (diracCase1Omega α β 0 1) ∧
    wcNormCharF (fun z ↦ Complex.exp (-z))
      (diracCase1CritDelay β (diracCase1Omega α β 0 1)) α β
      (Complex.I * (diracCase1Omega α β 0 1 : ℂ)) = 0 ∧
    (∀ k : ℤ, diracCase1Omega α β k 1 ≤ diracCase1Omega α β (k + 1) (-1) ∧
      diracCase1Omega α β (k + 1) (-1) < diracCase1Omega α β (k + 1) 1) ∧
    (α ^ 2 / 4 < β →
      ∀ k : ℤ, diracCase1Omega α β k 1 < diracCase1Omega α β (k + 1) (-1) ∧
        diracCase1Omega α β (k + 1) (-1) < diracCase1Omega α β (k + 1) 1) ∧
    (∀ k : ℤ, k < 0 → diracCase1Omega α β k 1 < 0 ∧ diracCase1Omega α β k (-1) < 0) ∧
    (∀ ω ttau : ℝ, 0 < ω → 0 < ttau →
      wcNormCharF (fun z ↦ Complex.exp (-z)) ttau α β (Complex.I * (ω : ℂ)) = 0 →
      diracCase1Omega α β 0 1 ≤ ω ∧
        diracCase1CritDelay β (diracCase1Omega α β 0 1) ≤ ttau) := by
  obtain ⟨hω0_pos, hc_lt1⟩ := inNoDelay_case1_omega0_pos hS hdisc hβ
  have hsqrtβ_gt1 : 1 < Real.sqrt β := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hrad_pos : 0 < Real.sqrt (Real.sqrt β - 1) := Real.sqrt_pos.mpr (by linarith)
  have hA_pos : 0 < Real.arctan (Real.sqrt (Real.sqrt β - 1)) := Real.arctan_pos.mpr hrad_pos
  have harc_pos : 0 < Real.arccos (α / (2 * Real.sqrt β)) := Real.arccos_pos.mpr hc_lt1
  have harc_le : Real.arccos (α / (2 * Real.sqrt β)) ≤ Real.pi := Real.arccos_le_pi _
  have httau0_pos := div_pos hω0_pos hrad_pos
  have hneg_k : ∀ k : ℤ, k < 0 → diracCase1Omega α β k 1 < 0 ∧ diracCase1Omega α β k (-1) < 0 :=
    fun k hk ↦ by
      have hkpi : (k : ℝ) * Real.pi ≤ -Real.pi :=
        by nlinarith [Real.pi_pos, (by exact_mod_cast Int.le_sub_one_of_lt hk : (k : ℝ) ≤ -1)]
      simp only [diracCase1Omega_def]; exact ⟨by linarith, by linarith⟩
  refine ⟨by simp only [diracCase1Omega_def, Int.cast_zero, zero_mul, add_zero]; linarith,
    hω0_pos, httau0_pos,
    (diracCase1_roots_iff hdisc hβ hω0_pos httau0_pos).mpr ⟨0, Or.inl rfl, rfl⟩,
    fun k ↦ by
      simp only [diracCase1Omega_def, Int.cast_add, Int.cast_one]; exact ⟨by linarith, by linarith⟩,
    fun hlt k ↦ by
      have hsq : α ^ 2 < (2 * Real.sqrt β) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
      have habs := abs_lt.mp ((sq_lt_sq₀ (abs_nonneg α)
        (by positivity : 0 ≤ 2 * Real.sqrt β)).mp (by rwa [sq_abs]))
      have harc_lt := Real.arccos_lt_pi.mpr
        (show -1 < α / (2 * Real.sqrt β) from (lt_div_iff₀ (by positivity)).mpr (by linarith))
      simp only [diracCase1Omega_def, Int.cast_add, Int.cast_one]; exact ⟨by linarith, by linarith⟩,
    hneg_k, fun ω ttau hω httau hF ↦ ?_⟩
  obtain ⟨k, hω_eq, rfl⟩ := (diracCase1_roots_iff hdisc hβ hω httau).mp hF
  have hk_ge : 0 ≤ k := by
    by_contra hlt; push Not at hlt
    rcases hω_eq with rfl | rfl <;> linarith [(hneg_k k hlt).1, (hneg_k k hlt).2]
  have hω_ge : diracCase1Omega α β 0 1 ≤ ω := by
    rcases eq_or_lt_of_le hk_ge with rfl | hk_pos
    · rcases hω_eq with rfl | rfl
      · exact le_rfl
      · exfalso
        simp only [diracCase1Omega_def, Int.cast_zero, zero_mul, add_zero] at hω
        linarith
    · have hkpi1 : Real.pi ≤ (k : ℝ) * Real.pi :=
        by nlinarith [Real.pi_pos, (by exact_mod_cast (hk_pos : 1 ≤ k) : (1 : ℝ) ≤ k)]
      rcases hω_eq with rfl | rfl <;>
        simp only [diracCase1Omega_def, Int.cast_zero, zero_mul, add_zero] <;> linarith
  exact ⟨hω_ge, div_le_div_of_nonneg_right hω_ge hrad_pos.le⟩

/-! ### 4. Case 2 (`β < α² / 4`): First Critical Delay, Roots, and Strict Ordering -/

private lemma diracCase2_branch_props {D : ℝ} (hD : 2 < D) :
    let θ : ℝ := Real.arcsin (Real.sqrt (2 / D))
    0 < θ ∧ θ < Real.pi / 2 ∧ Real.sin θ = Real.sqrt (2 / D) ∧
      Real.tan θ = Real.sqrt (2 / (D - 2)) ∧
      (∀ k : ℤ, Real.tan (θ + (k : ℝ) * Real.pi) = Real.tan θ ∧
        Real.tan (-θ + (k : ℝ) * Real.pi) = -Real.tan θ) := by
  intro θ
  have hx_lt : Real.sqrt (2 / D) < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by rw [one_pow]; exact (div_lt_one (by linarith)).mpr hD)
  have htan : Real.tan θ = Real.sqrt (2 / (D - 2)) := by
    have h1m : 1 - Real.sqrt (2 / D) ^ 2 = (D - 2) / D := by
      rw [Real.sq_sqrt (by positivity)]; field_simp [show D ≠ 0 by linarith]
    dsimp only [θ]; rw [Real.tan_arcsin, h1m, Real.sqrt_div (by positivity),
      Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
    field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < D - 2)).ne',
      (Real.sqrt_pos.mpr (by linarith : 0 < D)).ne']
  refine ⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr (by positivity)),
    Real.arcsin_lt_pi_div_two.mpr hx_lt,
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg (2 / D)]) hx_lt.le, htan,
    fun k ↦ ⟨Real.tan_add_int_mul_pi θ k, by rw [Real.tan_add_int_mul_pi, Real.tan_neg]⟩⟩

private lemma diracCase2_branch_order {D : ℝ} (hD : 2 < D) (f : ℤ → ℝ → ℝ)
    (hf : ∀ k s, f k s = s * Real.arcsin (Real.sqrt (2 / D)) + (k : ℝ) * Real.pi) :
    f 0 (-1) < 0 ∧ 0 < f 0 1 ∧ f 0 1 < Real.pi / 2 ∧
      (∀ k : ℤ, f k 1 < f (k + 1) (-1) ∧ f (k + 1) (-1) < f (k + 1) 1) ∧
      (∀ k : ℤ, k < 0 → f k 1 < 0 ∧ f k (-1) < 0) ∧
      (∀ k : ℤ, Real.tan (f k (-1)) < 0 ∧ 0 < Real.tan (f k 1)) := by
  obtain ⟨hθ0, hθpi, _, _, htan_k⟩ := diracCase2_branch_props hD
  have htan_pos := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθpi
  refine ⟨by rw [hf]; simp only [Int.cast_zero, zero_mul, add_zero, neg_one_mul]; linarith,
    by rw [hf]; simp only [Int.cast_zero, zero_mul, add_zero, one_mul]; exact hθ0,
    by rw [hf]; simp only [Int.cast_zero, zero_mul, add_zero, one_mul]; exact hθpi,
    fun k ↦ by simp only [hf, Int.cast_add, Int.cast_one]; exact ⟨by linarith, by linarith⟩,
    fun k hk ↦ ?_, fun k ↦ ?_⟩
  · have hkpi : (k : ℝ) * Real.pi ≤ -Real.pi :=
      by nlinarith [Real.pi_pos, (by exact_mod_cast Int.le_sub_one_of_lt hk : (k : ℝ) ≤ -1)]
    simp only [hf]; exact ⟨by linarith, by linarith⟩
  · simp only [hf, one_mul, neg_one_mul]; rw [(htan_k k).2, (htan_k k).1]
    exact ⟨neg_lt_zero.mpr htan_pos, htan_pos⟩

private lemma diracCase2_of_root_branch {α β r ω ttau : ℝ} (hr : r < -1)
    (hquad : r ^ 2 - α * r + β = 0) (hω : 0 < ω) (httau : 0 < ttau) :
    let θ : ℝ := Real.arcsin (Real.sqrt (2 / (-2 * r)))
    (wcQ (fun z ↦ Complex.exp (-z)) ttau (Complex.I * (ω : ℂ)) = (r : ℂ) ∧
      0 < Real.tan ω ∧ ttau = ω * Real.tan ω ∧ -1 / Real.sin ω ^ 2 = r →
      ∃ k : ℕ, ω = θ + (k : ℝ) * Real.pi ∧ ttau = ω * Real.tan ω) ∧
    ((∃ k : ℕ, ω = θ + (k : ℝ) * Real.pi ∧ ttau = ω * Real.tan ω) →
      wcNormCharF (fun z ↦ Complex.exp (-z)) ttau α β (Complex.I * (ω : ℂ)) = 0) := by
  intro θ
  have hD_pos : 0 < 2 / (-2 * r) := div_pos two_pos (by linarith)
  obtain ⟨hθ0, hθpi, hsin, _, htan_k⟩ := diracCase2_branch_props (by linarith : 2 < -2 * r)
  have htan_pos := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθpi
  constructor
  · rintro ⟨_, htan_ω, httau_eq, hdiv⟩
    have hsin_ne : Real.sin ω ≠ 0 := fun hs ↦ by
      rw [Real.tan_eq_sin_div_cos, hs, zero_div] at htan_ω; exact lt_irrefl 0 htan_ω
    have hsin_sq : Real.sin ω ^ 2 = 2 / (-2 * r) := by
      field_simp [hsin_ne, show r ≠ 0 by linarith] at hdiv ⊢; linarith
    have habs : |Real.sin ω| = |Real.sin θ| := by
      rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs, hsin_sq, hsin,
        Real.sq_sqrt hD_pos.le]
    obtain ⟨k, hk | hk⟩ := (abs_sin_eq_iff_int ω θ).mp habs
    · have hk_nn : 0 ≤ k := by
        by_contra hlt; push Not at hlt
        have hkpi : (k : ℝ) * Real.pi ≤ -Real.pi :=
          by nlinarith [Real.pi_pos, (by exact_mod_cast Int.le_sub_one_of_lt hlt : (k : ℝ) ≤ -1)]
        linarith
      exact ⟨k.toNat, by rw [hk, (by exact_mod_cast Int.toNat_of_nonneg hk_nn :
        ((k.toNat : ℕ) : ℝ) = (k : ℝ))], httau_eq⟩
    · exact absurd htan_ω (not_lt.mpr (by rw [hk, (htan_k k).2]; linarith))
  · rintro ⟨k, rfl, rfl⟩
    obtain ⟨_, _, _, hQ⟩ := wcQ_pureImag_of_tan (Hhat := fun z ↦ Complex.exp (-z)) one_pos hω
      (by rw [Real.tan_add_nat_mul_pi]; exact htan_pos) rfl (dirac_exp_pureImag _)
    have hneg1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have hsin_k : Real.sin (θ + (k : ℝ) * Real.pi) ^ 2 = 2 / (-2 * r) := by
      rw [Real.sin_add_nat_mul_pi, mul_pow, hneg1, one_mul, hsin, Real.sq_sqrt hD_pos.le]
    have hQ_r : wcQ (fun z ↦ Complex.exp (-z))
        ((θ + (k : ℝ) * Real.pi) * Real.tan (θ + (k : ℝ) * Real.pi))
        (Complex.I * ((θ + (k : ℝ) * Real.pi : ℝ) : ℂ)) = (r : ℂ) := by
      rw [hQ, one_pow, one_mul, hsin_k]; congr 1; field_simp [show r ≠ 0 by linarith]
    rw [wcNormCharF_apply, hQ_r]; exact_mod_cast hquad

/-- **Dirac Case 2 first critical frequency & delay** (`main2.tex` lines 428–430). -/
theorem diracCase2_firstDelay_eq {α β : ℝ}
    (hdisc : β < α ^ 2 / 4) (hcase : 1 + α + β < 0 ∨ α < -2) :
    2 < |α - Real.sqrt (α ^ 2 - 4 * β)| ∧
    0 < diracCase2Omega α β 0 1 ∧ diracCase2Omega α β 0 1 < Real.pi / 2 ∧
    0 < diracCase2FirstDelay α β ∧
    diracCase2FirstDelay α β =
      diracCase2Omega α β 0 1 * Real.tan (diracCase2Omega α β 0 1) ∧
    wcNormCharF (fun z ↦ Complex.exp (-z)) (diracCase2FirstDelay α β) α β
      (Complex.I * (diracCase2Omega α β 0 1 : ℂ)) = 0 := by
  have hdiff := (case2_root_signs hdisc).1 hcase
  have hD : 2 < |α - Real.sqrt (α ^ 2 - 4 * β)| := by rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨hθ0, hθpi, _, htan, _⟩ := diracCase2_branch_props hD
  have hω_eq : diracCase2Omega α β 0 1 =
      Real.arcsin (Real.sqrt (2 / |α - Real.sqrt (α ^ 2 - 4 * β)|)) := by
    rw [diracCase2Omega_def]; simp only [Int.cast_zero, zero_mul, add_zero, one_mul]
  have hfirst_eq : diracCase2FirstDelay α β =
      diracCase2Omega α β 0 1 * Real.tan (diracCase2Omega α β 0 1) := by
    rw [diracCase2FirstDelay_def, hω_eq, htan]
  have httau_pos : 0 < diracCase2FirstDelay α β := hfirst_eq ▸
    mul_pos (hω_eq ▸ hθ0) (Real.tan_pos_of_pos_of_lt_pi_div_two (hω_eq ▸ hθ0) (hω_eq ▸ hθpi))
  have hquad : quadRootMinus α β ^ 2 - α * quadRootMinus α β + β = 0 := by
    rw [quadRootMinus_def]
    linear_combination (Real.sq_sqrt (by linarith : 0 ≤ α ^ 2 - 4 * β)) / 4
  have hD_eq : -2 * quadRootMinus α β = |α - Real.sqrt (α ^ 2 - 4 * β)| := by
    rw [quadRootMinus_def, abs_of_neg (by linarith)]; ring
  exact ⟨hD, hω_eq ▸ hθ0, hω_eq ▸ hθpi, httau_pos, hfirst_eq,
    (diracCase2_of_root_branch (by rw [quadRootMinus_def]; linarith) hquad (hω_eq ▸ hθ0)
      httau_pos).2 ⟨0, by rw [hω_eq, hD_eq]; simp, hfirst_eq⟩⟩

private lemma diracCase2_r2_min {α β : ℝ}
    (hdisc : β < α ^ 2 / 4) (hP : 0 < 1 + α + β) (hα : α < -2) :
    2 < |α + Real.sqrt (α ^ 2 - 4 * β)| ∧
    diracCase2Omega α β 0 1 < diracCase2OmegaR2 α β 0 1 ∧
    diracCase2OmegaR2 α β 0 1 < Real.pi / 2 ∧
    diracCase2FirstDelay α β <
      diracCase2OmegaR2 α β 0 1 * Real.tan (diracCase2OmegaR2 α β 0 1) := by
  obtain ⟨_, hθ1_pos, _, _, hfirst_eq, _⟩ := diracCase2_firstDelay_eq hdisc (Or.inr hα)
  obtain ⟨hlt_s, hsum_lt⟩ := (case2_root_signs hdisc).2.2 hP hα
  set D₁ : ℝ := |α - Real.sqrt (α ^ 2 - 4 * β)|; set D₂ : ℝ := |α + Real.sqrt (α ^ 2 - 4 * β)|
  have hD2 : 2 < D₂ := by dsimp only [D₂]; rw [abs_of_neg (by linarith)]; linarith
  have hD2_lt : D₂ < D₁ := by
    dsimp only [D₂, D₁]; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  have hθ2_eq : diracCase2OmegaR2 α β 0 1 = Real.arcsin (Real.sqrt (2 / D₂)) := by
    rw [diracCase2OmegaR2_def]; simp [D₂]
  have hθ12 : diracCase2Omega α β 0 1 < diracCase2OmegaR2 α β 0 1 := by
    rw [show diracCase2Omega α β 0 1 = Real.arcsin (Real.sqrt (2 / D₁)) by
      rw [diracCase2Omega_def]; simp [D₁], hθ2_eq]
    exact Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg (2 / D₁)])
      (Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_left two_pos (by linarith) hD2_lt))
      (Real.sqrt_le_one.mpr ((div_le_one (by linarith)).mpr hD2.le))
  have hθ2_pi : diracCase2OmegaR2 α β 0 1 < Real.pi / 2 :=
    hθ2_eq ▸ (diracCase2_branch_props hD2).2.1
  exact ⟨hD2, hθ12, hθ2_pi, by
    rw [hfirst_eq]; exact mul_lt_mul' hθ12.le
      (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hθ1_pos.le hθ2_pi hθ12)
      (Real.tan_pos_of_pos_of_lt_pi_div_two hθ1_pos (hθ12.trans hθ2_pi)).le
      (hθ1_pos.trans hθ12)⟩

/-- **Dirac Case 2 full root classification and strict ordering** (`main2.tex` lines 425–430). -/
theorem diracCase2_roots_and_ordering {α β : ℝ} (hS : inNoDelayStabilityRegion α β)
    (hdisc : β < α ^ 2 / 4) :
    ((0 ≤ 1 + α + β ∧ -2 ≤ α) →
      ∀ ω ttau : ℝ, 0 < ω → 0 < ttau →
        wcNormCharF (fun z ↦ Complex.exp (-z)) ttau α β (Complex.I * (ω : ℂ)) ≠ 0) ∧
    ((1 + α + β < 0 ∨ α < -2) →
      diracCase2Omega α β 0 (-1) < 0 ∧
      0 < diracCase2Omega α β 0 1 ∧ diracCase2Omega α β 0 1 < Real.pi / 2 ∧
      (∀ k : ℤ, diracCase2Omega α β k 1 < diracCase2Omega α β (k + 1) (-1) ∧
        diracCase2Omega α β (k + 1) (-1) < diracCase2Omega α β (k + 1) 1) ∧
      (∀ k : ℤ, k < 0 → diracCase2Omega α β k 1 < 0 ∧ diracCase2Omega α β k (-1) < 0) ∧
      (∀ k : ℤ, Real.tan (diracCase2Omega α β k (-1)) < 0 ∧
        0 < Real.tan (diracCase2Omega α β k 1)) ∧
      ((0 < 1 + α + β ∧ α < -2) →
        2 < |α + Real.sqrt (α ^ 2 - 4 * β)| ∧
        diracCase2Omega α β 0 1 < diracCase2OmegaR2 α β 0 1 ∧
        diracCase2OmegaR2 α β 0 1 < Real.pi / 2 ∧ diracCase2OmegaR2 α β 0 (-1) < 0 ∧
        (∀ k : ℤ, diracCase2OmegaR2 α β k 1 < diracCase2OmegaR2 α β (k + 1) (-1) ∧
          diracCase2OmegaR2 α β (k + 1) (-1) < diracCase2OmegaR2 α β (k + 1) 1) ∧
        (∀ k : ℤ, k < 0 →
          diracCase2OmegaR2 α β k 1 < 0 ∧ diracCase2OmegaR2 α β k (-1) < 0) ∧
        (∀ k : ℤ, Real.tan (diracCase2OmegaR2 α β k (-1)) < 0 ∧
          0 < Real.tan (diracCase2OmegaR2 α β k 1)) ∧
        diracCase2FirstDelay α β <
          diracCase2OmegaR2 α β 0 1 * Real.tan (diracCase2OmegaR2 α β 0 1)) ∧
      (∀ ω ttau : ℝ, 0 < ω → 0 < ttau →
        (1 + α + β ≤ 0 →
          (wcNormCharF (fun z ↦ Complex.exp (-z)) ttau α β (Complex.I * (ω : ℂ)) = 0 ↔
            ∃ k : ℕ, ω = diracCase2Omega α β k 1 ∧ ttau = ω * Real.tan ω)) ∧
        (0 < 1 + α + β →
          (wcNormCharF (fun z ↦ Complex.exp (-z)) ttau α β (Complex.I * (ω : ℂ)) = 0 ↔
            ∃ k : ℕ, (ω = diracCase2Omega α β k 1 ∨ ω = diracCase2OmegaR2 α β k 1) ∧
              ttau = ω * Real.tan ω)) ∧
        (wcNormCharF (fun z ↦ Complex.exp (-z)) ttau α β (Complex.I * (ω : ℂ)) = 0 →
          diracCase2Omega α β 0 1 ≤ ω ∧ diracCase2FirstDelay α β ≤ ttau ∧
          (ω ≠ diracCase2Omega α β 0 1 →
            diracCase2Omega α β 0 1 < ω ∧ diracCase2FirstDelay α β < ttau)))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hP, hα⟩ ω ttau hω httau hF
    obtain ⟨_, hdisj, hre, _⟩ := hopf_case2_roots hS hdisc hω httau zero_lt_one le_rfl
      (dirac_exp_pureImag ω) hF
    obtain ⟨_, _⟩ := (case2_root_signs hdisc).2.1 hP hα
    rcases hdisj with h | h <;> rw [h, Complex.ofReal_re] at hre <;> linarith
  · intro hcase
    obtain ⟨hD1, hθ1_pos, hθ1_pi, _, hfirst_eq, _⟩ := diracCase2_firstDelay_eq hdisc hcase
    set θ₁ : ℝ := diracCase2Omega α β 0 1
    have htan1_pos := Real.tan_pos_of_pos_of_lt_pi_div_two hθ1_pos hθ1_pi
    obtain ⟨hm0_1, _, _, hord1, hneg1, htan1_all⟩ :=
      diracCase2_branch_order hD1 (diracCase2Omega α β) (diracCase2Omega_def α β)
    have hsqD : Real.sqrt (α ^ 2 - 4 * β) ^ 2 = α ^ 2 - 4 * β := Real.sq_sqrt (by linarith)
    have hdiff_neg := (case2_root_signs hdisc).1 hcase
    have hD1_eq : -2 * quadRootMinus α β = |α - Real.sqrt (α ^ 2 - 4 * β)| := by
      rw [quadRootMinus_def, abs_of_neg (by linarith)]; ring
    have hquad1 : quadRootMinus α β ^ 2 - α * quadRootMinus α β + β = 0 := by
      rw [quadRootMinus_def]; linear_combination hsqD / 4
    have hquad2 : quadRootPlus α β ^ 2 - α * quadRootPlus α β + β = 0 := by
      rw [quadRootPlus_def]; linear_combination hsqD / 4
    refine ⟨hm0_1, hθ1_pos, hθ1_pi, hord1, hneg1, htan1_all, fun ⟨hP, hα⟩ ↦ ?_,
      fun ω ttau hω httau ↦ ?_⟩
    · obtain ⟨hD2, hθ12, hθ2_pi, hτ12⟩ := diracCase2_r2_min hdisc hP hα
      obtain ⟨hm0_2, _, _, hord2, hneg2, htan2_all⟩ :=
        diracCase2_branch_order hD2 (diracCase2OmegaR2 α β) (diracCase2OmegaR2_def α β)
      exact ⟨hD2, hθ12, hθ2_pi, hm0_2, hord2, hneg2, htan2_all, hτ12⟩
    · have hbr1 := diracCase2_of_root_branch (by rw [quadRootMinus_def]; linarith) hquad1 hω httau
      have hfrom1 : ∀ k : ℕ, ω = diracCase2Omega α β k 1 → ttau = ω * Real.tan ω →
          wcNormCharF (fun z ↦ Complex.exp (-z)) ttau α β (Complex.I * (ω : ℂ)) = 0 := by
        rintro k rfl rfl
        exact hbr1.2 ⟨k, by rw [hD1_eq, diracCase2Omega_def, one_mul]; simp, rfl⟩
      have hr2_data : 0 < 1 + α + β → α < -2 ∧ quadRootPlus α β < -1 ∧
          -2 * quadRootPlus α β = |α + Real.sqrt (α ^ 2 - 4 * β)| := fun hP ↦ by
        have hα := hcase.resolve_left (by linarith)
        have hsum := ((case2_root_signs hdisc).2.2 hP hα).2
        exact ⟨hα, by rw [quadRootPlus_def]; linarith,
          by rw [quadRootPlus_def, abs_of_neg (by linarith)]; ring⟩
      have hto : wcNormCharF (fun z ↦ Complex.exp (-z)) ttau α β (Complex.I * (ω : ℂ)) = 0 →
          (∃ k : ℕ, ω = diracCase2Omega α β k 1 ∧ ttau = ω * Real.tan ω) ∨
          (0 < 1 + α + β ∧ α < -2 ∧
            ∃ k : ℕ, ω = diracCase2OmegaR2 α β k 1 ∧ ttau = ω * Real.tan ω) := by
        intro hF
        obtain ⟨_, hdisj, hre, _, htan_pos, httau_eq, hdiv⟩ :=
          hopf_case2_roots hS hdisc hω httau zero_lt_one le_rfl (dirac_exp_pureImag ω) hF
        rw [one_pow, one_mul] at hdiv
        rcases hdisj with hQm | hQp
        · rw [hQm, Complex.ofReal_re] at hdiv
          obtain ⟨k, hk, hτ⟩ := hbr1.1 ⟨hQm, htan_pos, httau_eq, hdiv⟩
          exact Or.inl ⟨k, by
            rw [diracCase2Omega_def, one_mul, ← hD1_eq, Int.cast_natCast]; exact hk, hτ⟩
        · rw [hQp, Complex.ofReal_re] at hdiv hre
          have hprod : (quadRootMinus α β + 1) * (quadRootPlus α β + 1) = 1 + α + β := by
            rw [quadRootMinus_def, quadRootPlus_def]; nlinarith [hsqD]
          have hP : 0 < 1 + α + β := by nlinarith
          obtain ⟨hα, _, hD2_eq⟩ := hr2_data hP
          obtain ⟨k, hk, hτ⟩ :=
            (diracCase2_of_root_branch hre hquad2 hω httau).1 ⟨hQp, htan_pos, httau_eq, hdiv⟩
          exact Or.inr ⟨hP, hα, k, by
            rw [diracCase2OmegaR2_def, one_mul, ← hD2_eq, Int.cast_natCast]; exact hk, hτ⟩
      refine ⟨fun hPle ↦ ⟨fun hF ↦ (hto hF).elim id fun ⟨hP, _⟩ ↦ absurd hP (not_lt.mpr hPle),
          fun ⟨k, h1, h2⟩ ↦ hfrom1 k h1 h2⟩,
        fun hPpos ↦ ⟨fun hF ↦ (hto hF).elim (fun ⟨k, h1, h2⟩ ↦ ⟨k, Or.inl h1, h2⟩)
            (fun ⟨_, _, k, h1, h2⟩ ↦ ⟨k, Or.inr h1, h2⟩),
          fun ⟨k, hω_eq, httau_eq⟩ ↦ hω_eq.elim (fun h ↦ hfrom1 k h httau_eq) fun h ↦ by
            obtain ⟨_, hrp_lt, hD2_eq⟩ := hr2_data hPpos
            rcases h with rfl; rcases httau_eq with rfl
            exact (diracCase2_of_root_branch hrp_lt hquad2 hω httau).2
              ⟨k, by rw [hD2_eq, diracCase2OmegaR2_def, one_mul]; simp, rfl⟩⟩, fun hF ↦ ?_⟩
      rcases hto hF with ⟨k, rfl, rfl⟩ | ⟨hP, hα, k, rfl, rfl⟩
      · have hk_eq : diracCase2Omega α β (k : ℤ) 1 = θ₁ + (k : ℝ) * Real.pi := by
          dsimp only [θ₁]; rw [diracCase2Omega_def, one_mul, diracCase2Omega_def]; simp
        have hge : θ₁ ≤ diracCase2Omega α β k 1 := by
          rw [hk_eq]; linarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) Real.pi_pos.le]
        have htan_eq : Real.tan (diracCase2Omega α β k 1) = Real.tan θ₁ := by
          rw [hk_eq, Real.tan_add_nat_mul_pi]
        refine ⟨hge, by
            rw [hfirst_eq, htan_eq]; exact mul_le_mul_of_nonneg_right hge htan1_pos.le,
          fun hne ↦ ?_⟩
        have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [h0, θ₁])
        have hlt : θ₁ < diracCase2Omega α β k 1 := by
          rw [hk_eq]; linarith [mul_pos (Nat.cast_pos.mpr hk_pos : (0 : ℝ) < k) Real.pi_pos]
        exact ⟨hlt, by rw [hfirst_eq, htan_eq]; exact mul_lt_mul_of_pos_right hlt htan1_pos⟩
      · obtain ⟨_, hθ12, hθ2_pi, hτ12⟩ := diracCase2_r2_min hdisc hP hα
        set θ₂ : ℝ := diracCase2OmegaR2 α β 0 1
        have hk_eq : diracCase2OmegaR2 α β (k : ℤ) 1 = θ₂ + (k : ℝ) * Real.pi := by
          dsimp only [θ₂]; rw [diracCase2OmegaR2_def, one_mul, diracCase2OmegaR2_def]; simp
        have hge : θ₂ ≤ diracCase2OmegaR2 α β k 1 := by
          rw [hk_eq]; linarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) Real.pi_pos.le]
        have hlt_ω : θ₁ < diracCase2OmegaR2 α β k 1 := lt_of_lt_of_le hθ12 hge
        have htan2_pos := Real.tan_pos_of_pos_of_lt_pi_div_two (hθ1_pos.trans hθ12) hθ2_pi
        have hlt_τ : diracCase2FirstDelay α β <
            diracCase2OmegaR2 α β k 1 * Real.tan (diracCase2OmegaR2 α β k 1) :=
          lt_of_lt_of_le hτ12 (by
            rw [hk_eq, Real.tan_add_nat_mul_pi, ← hk_eq]
            exact mul_le_mul_of_nonneg_right hge htan2_pos.le)
        exact ⟨hlt_ω.le, hlt_τ.le, fun _ ↦ ⟨hlt_ω, hlt_τ⟩⟩

/-! ### 5. Transversality, Stability Below `τ_crit`, and Instability Above `τ_crit` -/

/-- **Dirac transversality positivity** (`main2.tex` lines 432–436, `\eqref{434}`). -/
theorem dirac_transversality_pos {ω ttau : ℝ} (hω : 0 < ω) (httau : 0 < ttau) :
    let G : ℂ := hopfTransversalityG ω ttau 1 0 1
    G = 1 + (ttau : ℂ) + Complex.I * (ω : ℂ) ∧ G ≠ 0 ∧
    1 - (Complex.I * (ω : ℂ) + (ttau : ℂ)) *
      ((-Complex.exp (-(Complex.I * (ω : ℂ)))) / Complex.exp (-(Complex.I * (ω : ℂ)))) = G ∧
    ((Complex.I * (ω : ℂ)) / ((ttau : ℂ) * G)).re = ω ^ 2 / (ttau * ‖G‖ ^ 2) ∧
    0 < ((Complex.I * (ω : ℂ)) / ((ttau : ℂ) * G)).re := by
  intro G
  have hG_eq : G = 1 + (ttau : ℂ) + Complex.I * (ω : ℂ) := by
    dsimp only [G]; rw [hopfTransversalityG_def]; simp; ring
  have hG_ne : G ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; rw [hG_eq] at hre; simp at hre; linarith
  have hG_alg : 1 - (Complex.I * (ω : ℂ) + (ttau : ℂ)) *
      ((-Complex.exp (-(Complex.I * (ω : ℂ)))) / Complex.exp (-(Complex.I * (ω : ℂ)))) = G := by
    rw [hG_eq]; field_simp [Complex.exp_ne_zero _]; ring
  have hre : ((Complex.I * (ω : ℂ)) / ((ttau : ℂ) * G)).re = ω ^ 2 / (ttau * ‖G‖ ^ 2) := by
    rw [hopf_transversality_formula httau rfl hG_ne]; ring
  exact ⟨hG_eq, hG_ne, hG_alg, hre, hre ▸
    div_pos (sq_pos_of_pos hω) (mul_pos httau (sq_pos_of_pos (norm_pos_iff.mpr hG_ne)))⟩

private lemma dirac_forall_re_neg_of_no_pos_imag {τbar τ α β : ℝ} (hτbar : 0 < τbar)
    (hτ : 0 ≤ τ) (hS : inNoDelayStabilityRegion α β)
    (hno : ∀ s : ℝ, 0 < s → s ≤ τ → ∀ ω : ℝ, 0 < ω →
      wcNormCharF (fun w ↦ Complex.exp (-w)) (s / τbar) α β (Complex.I * (ω : ℂ)) ≠ 0) :
    ∀ z : ℂ, wcReducedCharExpr τbar α β (laplaceTransform (diracDelayMeasure τ) z) z = 0 →
      z.re < 0 := by
  let σ : ℝ → ℝ := fun t ↦ min (max 0 t) τ
  let q : ℝ → ℂ → ℂ := fun t z ↦ wcReducedCharExpr τbar α β (Complex.exp (-z * (σ t : ℂ))) z
  let R : ℝ := 1 + |α| * τbar⁻¹ ^ 2 + |β| * τbar⁻¹ ^ 4 + τbar⁻¹
  have hσ_nn : ∀ t, 0 ≤ σ t := fun t ↦ le_min (le_max_left 0 t) hτ
  have hq_cont : Continuous (Function.uncurry q) := by
    have hH : Continuous (fun p : ℝ × ℂ ↦ Complex.exp (-p.2 * (σ p.1 : ℂ))) :=
      Complex.continuous_exp.comp (continuous_snd.neg.mul (Complex.continuous_ofReal.comp
        (((continuous_const.max continuous_id).min continuous_const).comp continuous_fst)))
    simp only [Function.uncurry_def, q, wcReducedCharExpr_def]
    exact (((continuous_snd.add continuous_const).pow 4).sub ((continuous_const.mul
      ((continuous_snd.add continuous_const).pow 2)).mul ((continuous_const.mul hH).pow 2))).add
      (continuous_const.mul ((continuous_const.mul hH).pow 4))
  have hq_diff : ∀ t : ℝ, 0 ≤ t → DifferentiableOn ℂ (q t) {z : ℂ | 0 < z.re} := fun t _ ↦ by
    have hH := ((differentiable_id (𝕜 := ℂ)).neg.mul_const ((σ t : ℂ))).cexp
    simp only [q, wcReducedCharExpr_def]
    exact ((((differentiable_id.add_const _).pow 4).sub
      ((((differentiable_id.add_const _).pow 2).const_mul _).mul ((hH.const_mul _).pow 2))).add
      (((hH.const_mul _).pow 4).const_mul _)).differentiableOn
  have hq_bdd : ∀ t : ℝ, 0 ≤ t → ∀ z : ℂ, 0 ≤ z.re → q t z = 0 → ‖z‖ ≤ R := by
    intro t _ z hzre hz
    have hH : ‖Complex.exp (-z * (σ t : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, show (-z * (σ t : ℂ)).re = -(z.re * σ t) by simp]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hzre (hσ_nn t)))
    set A : ℂ := z + (τbar⁻¹ : ℂ); set B : ℂ := (τbar⁻¹ : ℂ) * Complex.exp (-z * (σ t : ℂ))
    have hB : ‖B‖ ≤ τbar⁻¹ := by
      simpa [B, norm_mul, norm_inv, Complex.norm_real, abs_of_pos hτbar] using
        mul_le_of_le_one_right (inv_pos.mpr hτbar).le hH
    have hA4 : A ^ 4 = (α : ℂ) * A ^ 2 * B ^ 2 - (β : ℂ) * B ^ 4 := by
      dsimp only [q, A, B] at hz ⊢; rw [wcReducedCharExpr_def] at hz; linear_combination hz
    have hAb : ‖A‖ ^ 4 ≤ (|α| * τbar⁻¹ ^ 2) * ‖A‖ ^ 2 + |β| * τbar⁻¹ ^ 4 :=
      calc ‖A‖ ^ 4 = ‖(α : ℂ) * A ^ 2 * B ^ 2 - (β : ℂ) * B ^ 4‖ := by rw [← norm_pow A 4, hA4]
        _ ≤ |α| * ‖A‖ ^ 2 * ‖B‖ ^ 2 + |β| * ‖B‖ ^ 4 := (norm_sub_le _ _).trans_eq
            (by simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs])
        _ ≤ (|α| * τbar⁻¹ ^ 2) * ‖A‖ ^ 2 + |β| * τbar⁻¹ ^ 4 := by
            rw [mul_right_comm (|α|) (‖A‖ ^ 2)]; gcongr
    have hA : ‖A‖ ≤ 1 + |α| * τbar⁻¹ ^ 2 + |β| * τbar⁻¹ ^ 4 := by
      by_contra hgt; push Not at hgt
      have h0 : 0 ≤ |α| * τbar⁻¹ ^ 2 + |β| * τbar⁻¹ ^ 4 := by positivity
      have h1 : 1 ≤ ‖A‖ := by linarith
      nlinarith [mul_lt_mul_of_pos_right hgt (by positivity : 0 < ‖A‖ ^ 3),
        mul_le_mul_of_nonneg_left (by nlinarith : ‖A‖ ^ 2 ≤ ‖A‖ ^ 3)
          (by positivity : 0 ≤ |α| * τbar⁻¹ ^ 2),
        le_mul_of_one_le_right (by positivity : 0 ≤ |β| * τbar⁻¹ ^ 4)
          (by nlinarith : 1 ≤ ‖A‖ ^ 3)]
    have hz_sub := norm_sub_le A (τbar⁻¹ : ℂ)
    simp only [A, add_sub_cancel_right, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hτbar] at hz_sub
    dsimp only [R]; linarith
  have hq_nc : ∀ t : ℝ, 0 ≤ t → ¬ ∀ z ∈ {z : ℂ | 0 < z.re}, q t z = 0 := fun t ht hall ↦ by
    have hR_pos : 0 < R := by positivity
    have hle := hq_bdd t ht ((R + 1 : ℝ) : ℂ) (by simp; linarith) (hall _ (by simp; linarith))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hle; linarith
  have h0 : ∀ z : ℂ, q 0 z = 0 → z.re < 0 := fun z hz ↦ by
    simp only [q, show σ 0 = 0 by simp [σ, hτ], Complex.ofReal_zero, mul_zero,
      Complex.exp_zero] at hz
    exact (forall_re_neg_wcReducedCharExpr_one_iff hτbar α β).mpr hS z hz
  have himag : ∀ t : ℝ, 0 ≤ t → ∀ ω : ℝ, q t (Complex.I * (ω : ℂ)) ≠ 0 := by
    intro t _ ω hq0
    rcases eq_or_lt_of_le (hσ_nn t) with hs0 | hs_pos
    · exact absurd ((forall_re_neg_wcReducedCharExpr_one_iff hτbar α β).mpr hS _
        (by simpa [q, ← hs0] using hq0)) (by simp)
    · by_cases hω0 : ω = 0
      · exact absurd ((forall_re_neg_wcReducedCharExpr_one_iff hτbar α β).mpr hS _
          (by simpa [q, hω0] using hq0)) (by simp)
      · wlog hpos : 0 < ω generalizing ω with H
        · have hconj : q t (Complex.I * ((-ω : ℝ) : ℂ)) =
              starRingEnd ℂ (q t (Complex.I * (ω : ℂ))) := by
            rw [show Complex.I * ((-ω : ℝ) : ℂ) = starRingEnd ℂ (Complex.I * (ω : ℂ)) by
              apply Complex.ext <;> simp]
            simp only [q, wcReducedCharExpr_def, map_add, map_sub, map_pow, map_mul, map_inv₀,
              Complex.conj_ofReal, ← Complex.exp_conj, map_neg]
          exact H (-ω) (by rw [hconj, hq0, map_zero]) (neg_ne_zero.mpr hω0)
            (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hω0))
        · have hsc : Complex.I * ((σ t * ω : ℝ) : ℂ) = (σ t : ℂ) * (Complex.I * (ω : ℂ)) := by
            push_cast; ring
          have hmul := wcReducedCharExpr_div_tau_eq (Hhat := fun w ↦ Complex.exp (-w))
            hτbar.ne' hs_pos.ne' (Complex.exp_ne_zero _) (α := α) (β := β)
            (z := Complex.I * ((σ t * ω : ℝ) : ℂ))
          rw [show Complex.I * ((σ t * ω : ℝ) : ℂ) / (σ t : ℂ) = Complex.I * (ω : ℂ) by
              rw [hsc]; exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hs_pos.ne'),
            show -(Complex.I * ((σ t * ω : ℝ) : ℂ)) = -(Complex.I * (ω : ℂ)) * (σ t : ℂ) by
              rw [hsc]; ring] at hmul
          change q t (Complex.I * (ω : ℂ)) = _ at hmul; rw [hq0, zero_eq_mul] at hmul
          exact hno (σ t) hs_pos (min_le_right _ _) (σ t * ω) (mul_pos hs_pos hpos)
            (hmul.resolve_left (pow_ne_zero 4 (mul_ne_zero
              (inv_ne_zero (Complex.ofReal_ne_zero.mpr hτbar.ne')) (Complex.exp_ne_zero _))))
  intro z hz
  exact ODE.forall_re_neg_of_homotopy_no_imag_roots hq_cont hq_diff hq_nc hq_bdd h0 himag τ hτ z
    (by simpa [q, show σ τ = τ by simp [σ, hτ], laplaceTransform_diracDelayMeasure] using hz)

/-- **Theorem (Dirac delay stability below the first critical delay)** (`main2.tex` lines
418–437). -/
theorem thm_dirac_stability_below_crit {τbar τ α β : ℝ} (hτbar : 0 < τbar) (hτ : 0 ≤ τ)
    (hS : inNoDelayStabilityRegion α β) :
    (α ^ 2 / 4 ≤ β → 1 < β →
      τ < τbar * diracCase1CritDelay β (diracCase1Omega α β 0 1) →
      ∀ z : ℂ, wcReducedCharExpr τbar α β (laplaceTransform (diracDelayMeasure τ) z) z = 0 →
        z.re < 0) ∧
    (β < α ^ 2 / 4 → (1 + α + β < 0 ∨ α < -2) →
      τ < τbar * diracCase2FirstDelay α β →
      ∀ z : ℂ, wcReducedCharExpr τbar α β (laplaceTransform (diracDelayMeasure τ) z) z = 0 →
        z.re < 0) ∧
    (((α ^ 2 / 4 ≤ β ∧ β ≤ 1) ∨ (β < α ^ 2 / 4 ∧ 0 ≤ 1 + α + β ∧ -2 ≤ α)) →
      ∀ z : ℂ, wcReducedCharExpr τbar α β (laplaceTransform (diracDelayMeasure τ) z) z = 0 →
        z.re < 0) := by
  refine ⟨fun hdisc hβ hlt ↦
      dirac_forall_re_neg_of_no_pos_imag hτbar hτ hS fun s hs _ ω hω hF ↦ ?_,
    fun hdisc hcase hlt ↦
      dirac_forall_re_neg_of_no_pos_imag hτbar hτ hS fun s hs _ ω hω hF ↦ ?_,
    fun hor ↦ dirac_forall_re_neg_of_no_pos_imag hτbar hτ hS fun s hs _ ω hω hF ↦ ?_⟩
  · have hst_lt : s / τbar < diracCase1CritDelay β (diracCase1Omega α β 0 1) :=
      (div_lt_iff₀ hτbar).mpr (by linarith)
    linarith [((diracCase1_ordering hS hdisc hβ).2.2.2.2.2.2.2 ω (s / τbar) hω
      (div_pos hs hτbar) hF).2]
  · have hst_lt : s / τbar < diracCase2FirstDelay α β := (div_lt_iff₀ hτbar).mpr (by linarith)
    linarith [((((diracCase2_roots_and_ordering hS hdisc).2 hcase).2.2.2.2.2.2.2 ω (s / τbar) hω
      (div_pos hs hτbar)).2.2 hF).2.1]
  · rcases hor with ⟨hdisc, hβ⟩ | ⟨hdisc, hP, hα⟩
    · exact absurd ((hopf_case1_iff hdisc hω (div_pos hs hτbar) zero_lt_one le_rfl
        (dirac_exp_pureImag ω)).mp hF).1 (not_lt.mpr hβ)
    · exact (diracCase2_roots_and_ordering hS hdisc).1 ⟨hP, hα⟩ ω (s / τbar) hω
        (div_pos hs hτbar) hF

/-- **Theorem (Dirac transverse crossing and instability above every positive critical delay)**
(`main2.tex` lines 432–438), handling BOTH `β ≠ α² / 4` and `β = α² / 4`. -/
theorem thm_dirac_instability_above_crit {τbar α β ω₀ ttau₀ : ℝ} (hτbar : 0 < τbar)
    (hω₀ : 0 < ω₀) (httau₀ : 0 < ttau₀)
    (hF0 : wcNormCharF (fun w ↦ Complex.exp (-w)) ttau₀ α β (Complex.I * (ω₀ : ℂ)) = 0) :
    (∀ δ > 0, ∃ ttau ∈ Set.Ioo ttau₀ (ttau₀ + δ), ∃ z : ℂ,
      0 < z.re ∧ wcNormCharF (fun w ↦ Complex.exp (-w)) ttau α β z = 0) ∧
    (∀ δ > 0, ∃ τ ∈ Set.Ioo (τbar * ttau₀) (τbar * ttau₀ + δ), ∃ z : ℂ,
      0 < z.re ∧
        wcReducedCharExpr τbar α β (laplaceTransform (diracDelayMeasure τ) z) z = 0) := by
  let Hhat : ℂ → ℂ := fun w ↦ Complex.exp (-w); let z₀ : ℂ := Complex.I * (ω₀ : ℂ)
  obtain ⟨_, hG_ne, hG_alg, _, hcross⟩ := dirac_transversality_pos hω₀ httau₀
  set G : ℂ := hopfTransversalityG ω₀ ttau₀ 1 0 1
  have hHd : HasDerivAt Hhat (-Complex.exp (-z₀)) z₀ := by
    simpa [Hhat] using ((hasDerivAt_id z₀).neg).cexp
  have httau_c : (ttau₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr httau₀.ne'
  have hH_ne : Hhat z₀ ≠ 0 := Complex.exp_ne_zero _
  have hz_add : z₀ + (ttau₀ : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp [z₀] at hre; linarith
  have hcross_ttau : ∀ δ > 0, ∃ ttau ∈ Set.Ioo ttau₀ (ttau₀ + δ), ∃ z : ℂ,
      0 < z.re ∧ wcNormCharF Hhat ttau α β z = 0 := by
    by_cases hpar : β = α ^ 2 / 4
    · have hfac : ∀ t z, wcNormCharF Hhat t α β z = (wcQ Hhat t z - ((α / 2 : ℝ) : ℂ)) ^ 2 :=
        fun t z ↦ by rw [wcNormCharF_apply, hpar]; push_cast; ring
      let q : ℝ → ℂ → ℂ := fun t z ↦ wcQ Hhat t z - ((α / 2 : ℝ) : ℂ)
      have hH_cdR : ContDiffAt ℝ 1 (fun p : ℝ × ℂ ↦ Hhat p.2) (ttau₀, z₀) :=
        ((Complex.contDiff_exp.comp (contDiff_id (𝕜 := ℂ)).neg).restrict_scalars
          ℝ).contDiffAt.comp (ttau₀, z₀) contDiffAt_snd
      have hfst : ContDiffAt ℝ 1 (fun p : ℝ × ℂ ↦ (p.1 : ℂ)) (ttau₀, z₀) :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp (ttau₀, z₀) contDiffAt_fst
      have hq_cd : ContDiffAt ℝ 1 (Function.uncurry q) (ttau₀, z₀) := by
        have hdiv : ContDiffAt ℝ 1
            (fun p : ℝ × ℂ ↦ ((p.2 + (p.1 : ℂ)) * ((p.1 : ℂ) * Hhat p.2)⁻¹) ^ 2)
            (ttau₀, z₀) := by
          convert ((contDiffAt_snd.add hfst).mul ((hfst.mul hH_cdR).inv
            (mul_ne_zero httau_c hH_ne))).pow 2
        simpa only [Function.uncurry_def, q, wcQ_apply, div_eq_mul_inv] using
          hdiv.sub contDiffAt_const
      let u0 : ℂ := (z₀ + (ttau₀ : ℂ)) / ((ttau₀ : ℂ) * Hhat z₀)
      have hu0_ne : u0 ≠ 0 := div_ne_zero hz_add (mul_ne_zero httau_c hH_ne)
      let dz : ℂ := 2 * u0 ^ 2 * (G / (z₀ + (ttau₀ : ℂ)))
      let dτ : ℂ := -2 * u0 ^ 2 * (z₀ / ((ttau₀ : ℂ) * (z₀ + (ttau₀ : ℂ))))
      have hquot_z : HasDerivAt (fun z : ℂ ↦ (z + (ttau₀ : ℂ)) / ((ttau₀ : ℂ) * Hhat z))
          (u0 * (G / (z₀ + (ttau₀ : ℂ)))) z₀ := by
        refine (((hasDerivAt_id z₀).add_const _).div (hHd.const_mul _)
          (mul_ne_zero httau_c hH_ne)).congr_deriv ?_
        have hG' : 1 - (z₀ + (ttau₀ : ℂ)) *
            (-Complex.exp (-z₀) / Complex.exp (-z₀)) = G := hG_alg
        have hexp : Complex.exp (-z₀) ≠ 0 := Complex.exp_ne_zero _
        dsimp only [u0, Hhat]; rw [← hG']; field_simp [httau_c, hexp, hz_add]; simp only [id_eq]
      have hq_z : HasDerivAt (q ttau₀) dz z₀ := by
        refine ((hquot_z.pow 2).sub_const _).congr_deriv ?_
        change (2 : ℂ) * u0 ^ (2 - 1) * (u0 * (G / (z₀ + (ttau₀ : ℂ)))) = dz
        dsimp only [dz]; ring
      have hquot_τ : HasDerivAt (fun t : ℝ ↦ (z₀ + (t : ℂ)) / ((t : ℂ) * Hhat z₀))
          (u0 * (-z₀ / ((ttau₀ : ℂ) * (z₀ + (ttau₀ : ℂ))))) ttau₀ := by
        refine (((hasDerivAt_id ttau₀).ofReal_comp.const_add z₀).div
          ((hasDerivAt_id ttau₀).ofReal_comp.mul_const _)
          (mul_ne_zero httau_c hH_ne)).congr_deriv ?_
        dsimp only [u0]; simp only [Complex.ofReal_one, id_eq]
        field_simp [httau_c, hH_ne, hz_add]; ring
      have hq_τ : HasDerivAt (fun t : ℝ ↦ q t z₀) dτ ttau₀ := by
        refine ((hquot_τ.pow 2).sub_const _).congr_deriv ?_
        change (2 : ℂ) * u0 ^ (2 - 1) * (u0 * (-z₀ / ((ttau₀ : ℂ) * (z₀ + (ttau₀ : ℂ))))) = dτ
        dsimp only [dτ]; ring
      have hdz_ne : dz ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hu0_ne)) (div_ne_zero hG_ne hz_add)
      have hratio : -(dτ / dz) = z₀ / ((ttau₀ : ℂ) * G) := by
        rw [← neg_div, div_eq_div_iff hdz_ne (mul_ne_zero httau_c hG_ne)]
        dsimp only [dτ, dz]; field_simp [hu0_ne, hz_add, httau_c]
      intro δ hδ
      obtain ⟨ttau, httau_mem, z, hz_re, hqz⟩ :=
        ODE.exists_root_re_pos_of_transverse_crossing hq_cd hq_z hq_τ
          (sq_eq_zero_iff.mp (hfac ttau₀ z₀ ▸ hF0)) hdz_ne (hratio.symm ▸ hcross) δ hδ
      exact ⟨ttau, httau_mem, z, hz_re,
        by rw [hfac]; change q ttau z ^ 2 = 0; rw [hqz, zero_pow two_ne_zero]⟩
    · have hQ_ne : 2 * wcQ Hhat ttau₀ z₀ - (α : ℂ) ≠ 0 := fun h0 ↦ by
        have hQ_eq : wcQ Hhat ttau₀ z₀ = (α : ℂ) / 2 := by linear_combination h0 / 2
        rw [wcNormCharF_apply, hQ_eq] at hF0
        have hre := congrArg Complex.re hF0
        simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
        norm_num at hre; exact hpar (by linarith)
      exact thm_hopf_transverse_crossing_pos isOpen_univ (mem_univ _)
        (differentiable_id.neg.cexp).differentiableOn hH_ne httau₀ hF0 hQ_ne hHd
        (hG_alg.symm ▸ hG_ne) (hG_alg.symm ▸ hcross)
  refine ⟨hcross_ttau, fun δ hδ ↦ ?_⟩
  obtain ⟨ttau, httau_mem, z, hz_re, hz_eq⟩ := hcross_ttau (δ / τbar) (div_pos hδ hτbar)
  have hτ_pos : 0 < τbar * ttau := mul_pos hτbar (httau₀.trans httau_mem.1)
  refine ⟨τbar * ttau, ⟨mul_lt_mul_of_pos_left httau_mem.1 hτbar, by
      have := mul_lt_mul_of_pos_left httau_mem.2 hτbar
      rwa [mul_add, mul_div_cancel₀ _ hτbar.ne'] at this⟩,
    z / ((τbar * ttau : ℝ) : ℂ), by rw [Complex.div_ofReal_re]; exact div_pos hz_re hτ_pos, ?_⟩
  exact (wcReducedCharExpr_diracDelayMeasure_iff hτbar.ne' hτ_pos
    (z / ((τbar * ttau : ℝ) : ℂ))).mpr (by
    rwa [show τbar * ttau / τbar = ttau by field_simp [hτbar.ne'],
      mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hτ_pos.ne')])

/-- **Persistent instability across all Case 1 and Case 2 Dirac critical delays**
(`main2.tex` lines 410–438). -/
theorem thm_dirac_criticalDelays_instability {τbar α β : ℝ} (hτbar : 0 < τbar)
    (hS : inNoDelayStabilityRegion α β) :
    (α ^ 2 / 4 ≤ β → 1 < β → ∀ k : ℤ, ∀ s : ℝ, s = 1 ∨ s = -1 →
      0 < diracCase1Omega α β k s →
      let ttau₀ : ℝ := diracCase1CritDelay β (diracCase1Omega α β k s)
      (∀ δ > 0, ∃ ttau ∈ Set.Ioo ttau₀ (ttau₀ + δ), ∃ z : ℂ,
        0 < z.re ∧ wcNormCharF (fun w ↦ Complex.exp (-w)) ttau α β z = 0) ∧
      (∀ δ > 0, ∃ τ ∈ Set.Ioo (τbar * ttau₀) (τbar * ttau₀ + δ), ∃ z : ℂ,
        0 < z.re ∧
          wcReducedCharExpr τbar α β (laplaceTransform (diracDelayMeasure τ) z) z = 0)) ∧
    (β < α ^ 2 / 4 → (1 + α + β < 0 ∨ α < -2) →
      (let ttau₀ : ℝ := diracCase2FirstDelay α β
      (∀ δ > 0, ∃ ttau ∈ Set.Ioo ttau₀ (ttau₀ + δ), ∃ z : ℂ,
        0 < z.re ∧ wcNormCharF (fun w ↦ Complex.exp (-w)) ttau α β z = 0) ∧
      (∀ δ > 0, ∃ τ ∈ Set.Ioo (τbar * ttau₀) (τbar * ttau₀ + δ), ∃ z : ℂ,
        0 < z.re ∧
          wcReducedCharExpr τbar α β (laplaceTransform (diracDelayMeasure τ) z) z = 0)) ∧
      (∀ k : ℕ, let ω : ℝ := diracCase2Omega α β k 1; let ttau₀ : ℝ := ω * Real.tan ω
        0 < ttau₀ ∧
        (∀ δ > 0, ∃ ttau ∈ Set.Ioo ttau₀ (ttau₀ + δ), ∃ z : ℂ,
          0 < z.re ∧ wcNormCharF (fun w ↦ Complex.exp (-w)) ttau α β z = 0) ∧
        (∀ δ > 0, ∃ τ ∈ Set.Ioo (τbar * ttau₀) (τbar * ttau₀ + δ), ∃ z : ℂ,
          0 < z.re ∧
            wcReducedCharExpr τbar α β (laplaceTransform (diracDelayMeasure τ) z) z = 0)) ∧
      (0 < 1 + α + β → ∀ k : ℕ,
        let ω : ℝ := diracCase2OmegaR2 α β k 1; let ttau₀ : ℝ := ω * Real.tan ω
        0 < ttau₀ ∧
        (∀ δ > 0, ∃ ttau ∈ Set.Ioo ttau₀ (ttau₀ + δ), ∃ z : ℂ,
          0 < z.re ∧ wcNormCharF (fun w ↦ Complex.exp (-w)) ttau α β z = 0) ∧
        (∀ δ > 0, ∃ τ ∈ Set.Ioo (τbar * ttau₀) (τbar * ttau₀ + δ), ∃ z : ℂ,
          0 < z.re ∧
            wcReducedCharExpr τbar α β (laplaceTransform (diracDelayMeasure τ) z) z = 0))) := by
  refine ⟨?_, ?_⟩
  · intro hdisc hβ k s hs hω ttau₀
    have hsqrtβ_gt1 : 1 < Real.sqrt β := (Real.lt_sqrt zero_le_one).mpr (by linarith)
    have httau_pos : 0 < ttau₀ := div_pos hω (Real.sqrt_pos.mpr (by linarith))
    exact thm_dirac_instability_above_crit hτbar hω httau_pos
      ((diracCase1_roots_iff hdisc hβ hω httau_pos).mpr
        ⟨k, hs.imp (fun h ↦ by rw [h]) (fun h ↦ by rw [h]), rfl⟩)
  · intro hdisc hcase
    obtain ⟨_, hθ1_pos, _, hfirst_pos, _, hfirst_root⟩ := diracCase2_firstDelay_eq hdisc hcase
    obtain ⟨_, _, _, _, _, htan1_all, hr2_props, hroots⟩ :=
      (diracCase2_roots_and_ordering hS hdisc).2 hcase
    refine ⟨thm_dirac_instability_above_crit hτbar hθ1_pos hfirst_pos hfirst_root,
      fun k ↦ ?_, fun hP k ↦ ?_⟩
    · set ω : ℝ := diracCase2Omega α β k 1
      have hω_pos : 0 < ω := by
        dsimp only [ω]; rw [diracCase2Omega_def]; rw [diracCase2Omega_def] at hθ1_pos
        simp only [Int.cast_zero, zero_mul, add_zero, one_mul, Int.cast_natCast] at hθ1_pos ⊢
        linarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) Real.pi_pos.le]
      have httau_pos := mul_pos hω_pos (htan1_all k).2
      have hF0 : wcNormCharF (fun w ↦ Complex.exp (-w)) (ω * Real.tan ω) α β
          (Complex.I * (ω : ℂ)) = 0 := by
        rcases le_or_gt (1 + α + β) 0 with hPle | hPpos
        · exact ((hroots ω (ω * Real.tan ω) hω_pos httau_pos).1 hPle).mpr ⟨k, rfl, rfl⟩
        · exact ((hroots ω (ω * Real.tan ω) hω_pos httau_pos).2.1 hPpos).mpr ⟨k, Or.inl rfl, rfl⟩
      exact ⟨httau_pos, thm_dirac_instability_above_crit hτbar hω_pos httau_pos hF0⟩
    · have hα : α < -2 := hcase.resolve_left (by linarith)
      obtain ⟨_, hθ12, _, _, _, _, htan2_all, _⟩ := hr2_props ⟨hP, hα⟩
      set ω : ℝ := diracCase2OmegaR2 α β k 1
      have hω_pos : 0 < ω := by
        have h0 := hθ1_pos.trans hθ12
        dsimp only [ω]; rw [diracCase2OmegaR2_def]; rw [diracCase2OmegaR2_def] at h0
        simp only [Int.cast_zero, zero_mul, add_zero, one_mul, Int.cast_natCast] at h0 ⊢
        linarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) Real.pi_pos.le]
      have httau_pos := mul_pos hω_pos (htan2_all k).2
      have hF0 := ((hroots ω (ω * Real.tan ω) hω_pos httau_pos).2.1 hP).mpr ⟨k, Or.inr rfl, rfl⟩
      exact ⟨httau_pos, thm_dirac_instability_above_crit hτbar hω_pos httau_pos hF0⟩

/-- Non-vacuity witnesses for Section 3.3 across Case 1 (`(-4, 4)` and `(-1, 4)`), Case 2(iii)
(`(-3, 1)`), and Case 2(ii) (`(-5, 5)`). -/
theorem diracStability_witnesses :
    (inNoDelayStabilityRegion (-4) 4 ∧ (4 : ℝ) = (-4 : ℝ) ^ 2 / 4 ∧
      diracCase1Omega (-4) 4 0 1 = Real.pi / 4 ∧
      diracCase1CritDelay 4 (Real.pi / 4) = Real.pi / 4 ∧
      (∀ τ : ℝ, 0 ≤ τ → τ < Real.pi / 4 → ∀ z : ℂ,
        wcReducedCharExpr 1 (-4) 4 (laplaceTransform (diracDelayMeasure τ) z) z = 0 → z.re < 0) ∧
      (∀ δ > 0, ∃ τ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 4 + δ), ∃ z : ℂ,
        0 < z.re ∧ wcReducedCharExpr 1 (-4) 4 (laplaceTransform (diracDelayMeasure τ) z) z = 0)) ∧
    (inNoDelayStabilityRegion (-1) 4 ∧ (-1 : ℝ) ^ 2 / 4 < 4 ∧
      (∀ τ : ℝ, 0 ≤ τ → τ < diracCase1CritDelay 4 (diracCase1Omega (-1) 4 0 1) → ∀ z : ℂ,
        wcReducedCharExpr 1 (-1) 4 (laplaceTransform (diracDelayMeasure τ) z) z = 0 → z.re < 0)) ∧
    (inNoDelayStabilityRegion (-3) 1 ∧ (1 : ℝ) < (-3 : ℝ) ^ 2 / 4 ∧ 1 + (-3 : ℝ) + 1 < 0 ∧
      (∀ τ : ℝ, 0 ≤ τ → τ < diracCase2FirstDelay (-3) 1 → ∀ z : ℂ,
        wcReducedCharExpr 1 (-3) 1 (laplaceTransform (diracDelayMeasure τ) z) z = 0 → z.re < 0) ∧
      (∀ δ > 0, ∃ τ ∈ Set.Ioo (diracCase2FirstDelay (-3) 1) (diracCase2FirstDelay (-3) 1 + δ),
        ∃ z : ℂ, 0 < z.re ∧
          wcReducedCharExpr 1 (-3) 1 (laplaceTransform (diracDelayMeasure τ) z) z = 0)) ∧
    (inNoDelayStabilityRegion (-5) 5 ∧ (5 : ℝ) < (-5 : ℝ) ^ 2 / 4 ∧
      0 < 1 + (-5 : ℝ) + 5 ∧ (-5 : ℝ) < -2 ∧
      diracCase2Omega (-5) 5 0 1 < diracCase2OmegaR2 (-5) 5 0 1) := by
  have hS1 : inNoDelayStabilityRegion (-4) 4 := by rw [inNoDelayStabilityRegion_iff]; norm_num
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hω4 : diracCase1Omega (-4) 4 0 1 = Real.pi / 4 := by
    rw [diracCase1Omega_def, hs4]; norm_num [Real.arccos_neg_one, Real.arctan_one]; ring
  have hτ4 : diracCase1CritDelay 4 (Real.pi / 4) = Real.pi / 4 := by
    rw [diracCase1CritDelay_def, hs4]; norm_num
  have hS1' : inNoDelayStabilityRegion (-1) 4 := by rw [inNoDelayStabilityRegion_iff]; norm_num
  have hS23 : inNoDelayStabilityRegion (-3) 1 := by rw [inNoDelayStabilityRegion_iff]; norm_num
  have hS22 : inNoDelayStabilityRegion (-5) 5 := by rw [inNoDelayStabilityRegion_iff]; norm_num
  refine ⟨⟨hS1, by norm_num, hω4, hτ4, fun τ hτ hlt ↦
      (thm_dirac_stability_below_crit one_pos hτ hS1).1 (by norm_num) (by norm_num)
        (by rwa [one_mul, hω4, hτ4]), by
      simpa [one_mul, hω4, hτ4] using ((thm_dirac_criticalDelays_instability one_pos hS1).1
        (by norm_num) (by norm_num) 0 1 (Or.inl rfl) (by rw [hω4]; positivity)).2⟩,
    ⟨hS1', by norm_num, fun τ hτ hlt ↦ (thm_dirac_stability_below_crit one_pos hτ hS1').1
      (by norm_num) (by norm_num) (by rwa [one_mul])⟩,
    ⟨hS23, by norm_num, by norm_num, fun τ hτ hlt ↦
      (thm_dirac_stability_below_crit one_pos hτ hS23).2.1 (by norm_num) (Or.inl (by norm_num))
        (by rwa [one_mul]), by
      simpa [one_mul] using ((thm_dirac_criticalDelays_instability one_pos hS23).2
        (by norm_num) (Or.inl (by norm_num))).1.2⟩,
    ⟨hS22, by norm_num, by norm_num, by norm_num,
      (((diracCase2_roots_and_ordering hS22 (by norm_num)).2 (Or.inr (by norm_num))).2.2.2.2.2.2.1
        ⟨by norm_num, by norm_num⟩).2.1⟩⟩

end Papers.arxiv_2307_06628
