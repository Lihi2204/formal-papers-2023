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

public import Papers.arxiv_2307_06628.DiracStability
public import Papers.arxiv_2307_06628.WeakGammaStability

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Dirac vs. Weak Gamma Stability Regions, Critical Delays, and Persistent Instability

Formalization of the kernel comparison theorems in Sections 3.3–3.4 of Kaslik–Kökövics–Rădulescu
(`arXiv:2307.06628`, `main2.tex` lines 437–485) under standard Lean axioms:

1. **Exact Dirac delay-independent region and strict nesting (`R ⊊ R_D ⊊ R_Γ ⊊ S`)**:
   `inDiracRegion`, `inDelayIndepRegion.subset_dirac`, `inDiracRegion.subset_weakGamma`,
   `thm_dirac_delayIndep_stability`.
2. **Strict critical delay ordering**: `diracCritDelayMin`,
   `diracCritDelayMin_lt_weakGammaCritDelayMin` (`\tilde{τ}_{D,\min} < \tilde{τ}_{Γ,\min}` on all
   of `\mathcal{S} \setminus \mathcal{R}_Γ`).
3. **Persistent Dirac instability and contrast with Weak Gamma regain**:
   `thm_dirac_persistent_instability` (every delay above `τbar * diracCritDelayMin α β` admits a
   root in `{z | 0 < z.re}`), `thm_dirac_vs_weakGamma_contrast`, and `kernelComparison_witnesses`.

## Source correspondence

- `main2.tex` lines 437–485, 581–649 (comparing Dirac persistent oscillations with Weak Gamma
  onset/stop windows and larger stability region).
-/

public section

namespace Papers.arxiv_2307_06628

open Complex Filter MeasureTheory Set Topology

private lemma lt_sq_nn'' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by nlinarith
private lemma le_sq_nn'' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by nlinarith

/-! ### 1. Exact Dirac Stability Region and Nesting `R ⊊ R_D ⊊ R_Γ ⊊ S` -/

/-- Exact delay-independent stability region `\mathcal{R}_D ⊂ \mathcal{S}` for the Dirac
discrete-delay kernel. -/
def inDiracRegion (α β : ℝ) : Prop :=
  inNoDelayStabilityRegion α β ∧
    if α ^ 2 / 4 ≤ β then β ≤ 1 else 0 ≤ 1 + α + β ∧ -2 ≤ α

/-- Equational characterization of `inDiracRegion`. -/
@[simp] lemma inDiracRegion_iff {α β : ℝ} :
    inDiracRegion α β ↔ inNoDelayStabilityRegion α β ∧
      if α ^ 2 / 4 ≤ β then β ≤ 1 else 0 ≤ 1 + α + β ∧ -2 ≤ α := Iff.rfl

/-- Definitional unfolding of `inDiracRegion`. -/
lemma inDiracRegion_def (α β : ℝ) :
    inDiracRegion α β = (inNoDelayStabilityRegion α β ∧
      if α ^ 2 / 4 ≤ β then β ≤ 1 else 0 ≤ 1 + α + β ∧ -2 ≤ α) :=
  propext inDiracRegion_iff

/-- Inclusion `\mathcal{R}_D ⊂ \mathcal{S}`. -/
theorem inDiracRegion.subset_noDelay {α β : ℝ} (h : inDiracRegion α β) :
    inNoDelayStabilityRegion α β := h.1

/-- Inclusion `\mathcal{R} ⊂ \mathcal{R}_D`. -/
theorem inDelayIndepRegion.subset_dirac {α β : ℝ} (h : inDelayIndepRegion α β) :
    inDiracRegion α β := by
  refine ⟨h.subset_noDelay, ?_⟩
  rw [inDelayIndepRegion_iff] at h
  have hα := abs_lt.mp (by linarith : |α| < 2)
  split_ifs with hdisc
  · exact h.2.le
  · have : -α - 1 < β := lt_of_le_of_lt (by linarith [neg_le_abs α]) h.1
    exact ⟨by linarith, by linarith⟩

/-- Strict inclusion `\mathcal{R}_D ⊂ \mathcal{R}_Γ` (`main2.tex` line 454). -/
theorem inDiracRegion.subset_weakGamma {α β : ℝ} (h : inDiracRegion α β) :
    inWeakGammaRegion α β := by
  have hS := h.1; rw [inNoDelayStabilityRegion_iff] at hS
  rw [inDiracRegion_iff] at h; rw [inWeakGammaRegion_iff]
  refine ⟨h.1, ?_⟩
  rcases lt_or_ge (α ^ 2 / 4) β with hgt | hle
  · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hgt.le h0] at h
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (not_le.mpr hgt)]
    have hβ1 : β ≤ 1 := h.2
    have hβ_pos : 0 < β := lt_of_le_of_lt (by positivity) hgt
    have hs : Real.sqrt β ≤ 1 :=
      le_sq_nn'' zero_le_one (by rw [one_pow, Real.sq_sqrt hβ_pos.le]; exact hβ1)
    set t : ℝ := Real.sqrt (Real.sqrt β)
    have htsq : t ^ 2 = Real.sqrt β := Real.sq_sqrt (Real.sqrt_nonneg β)
    have ht1 : t ≤ 1 := le_sq_nn'' zero_le_one (by rw [one_pow, htsq]; exact hs)
    have ht_ineq : 1 ≤ 8 - 8 * t + Real.sqrt β := by
      rw [← htsq]; nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (by linarith : 0 ≤ 7 - t)]
    exact ⟨by linarith, by linarith [hS.1]⟩
  · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hle h0]
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd heq.symm.le h0] at h
      have hβ1 : β ≤ 1 := h.2
      have hα_bd : α ^ 2 ≤ 4 := by linarith
      have hα_ge : -2 ≤ α := by nlinarith
      have : (α + 4) ^ 2 ≥ 0 := sq_nonneg _
      exact ⟨by linarith, by nlinarith⟩
    · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (not_le.mpr hlt)] at h
      exact ⟨by linarith [h.2.2], by linarith [h.2.1, h.2.2]⟩

/-- **Dirac delay-independent stability on `\mathcal{R}_D`**: for every `τbar > 0`, `τ ≥ 0`,
and `(α, β) ∈ \mathcal{R}_D`, all characteristic roots have strictly negative real part. -/
theorem thm_dirac_delayIndep_stability {τbar τ α β : ℝ} (hτbar : 0 < τbar) (hτ : 0 ≤ τ)
    (hD : inDiracRegion α β) :
    ∀ z : ℂ, wcReducedCharExpr τbar α β (laplaceTransform (diracDelayMeasure τ) z) z = 0 →
      z.re < 0 := by
  have hS := hD.1; rw [inDiracRegion_iff] at hD
  refine (thm_dirac_stability_below_crit hτbar hτ hS).2.2 ?_
  rcases le_or_gt (α ^ 2 / 4) β with hdisc | hdisc
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdisc h] at hD
    exact Or.inl ⟨hdisc, hD.2⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdisc)] at hD
    exact Or.inr ⟨hdisc, hD.2.1, hD.2.2⟩

/-! ### 2. Strict Critical-Delay Comparison `\tilde{τ}_{D,\min} < \tilde{τ}_{Γ,\min}` -/

/-- First positive normalized critical delay `\tilde{τ}_{D,\min}` of the Dirac kernel on
`\mathcal{S} \setminus \mathcal{R}_D`. -/
@[expose] noncomputable def diracCritDelayMin (α β : ℝ) : ℝ :=
  if α ^ 2 / 4 ≤ β then diracCase1CritDelay β (diracCase1Omega α β 0 1)
  else diracCase2FirstDelay α β

/-- Definitional unfolding of `diracCritDelayMin`. -/
lemma diracCritDelayMin_def : diracCritDelayMin = fun α β ↦
    if α ^ 2 / 4 ≤ β then diracCase1CritDelay β (diracCase1Omega α β 0 1)
    else diracCase2FirstDelay α β := rfl

/-- Pointwise evaluation of `diracCritDelayMin`. -/
@[simp] lemma diracCritDelayMin_apply (α β : ℝ) : diracCritDelayMin α β =
    if α ^ 2 / 4 ≤ β then diracCase1CritDelay β (diracCase1Omega α β 0 1)
    else diracCase2FirstDelay α β := rfl

/-- Positivity and root property of `diracCritDelayMin` on
`\mathcal{S} \setminus \mathcal{R}_D`. -/
theorem diracCritDelayMin_pos_and_root {α β : ℝ} (hS : inNoDelayStabilityRegion α β)
    (hnot : ¬ inDiracRegion α β) :
    0 < diracCritDelayMin α β ∧
      ∃ ω₀ > (0 : ℝ), wcNormCharF (fun w ↦ Complex.exp (-w)) (diracCritDelayMin α β) α β
        (Complex.I * (ω₀ : ℂ)) = 0 := by
  rcases le_or_gt (α ^ 2 / 4) β with hdisc | hdisc
  · have hβ : 1 < β := by
      by_contra hle; push Not at hle
      exact hnot (by
        rw [inDiracRegion_iff, ite_eq_left_iff.mpr fun h ↦ absurd hdisc h]; exact ⟨hS, hle⟩)
    have hord := diracCase1_ordering hS hdisc hβ
    rw [diracCritDelayMin_apply, ite_eq_left_iff.mpr fun h ↦ absurd hdisc h]
    exact ⟨hord.2.2.1, diracCase1Omega α β 0 1, hord.2.1, hord.2.2.2.1⟩
  · have hcase : 1 + α + β < 0 ∨ α < -2 := by
      by_contra hneg; push Not at hneg
      exact hnot (by
        rw [inDiracRegion_iff, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdisc)]
        exact ⟨hS, hneg⟩)
    have hfd := diracCase2_firstDelay_eq hdisc hcase
    rw [diracCritDelayMin_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdisc)]
    exact ⟨hfd.2.2.2.1, diracCase2Omega α β 0 1, hfd.2.1, hfd.2.2.2.2.2⟩

private lemma dirac_lt_wg_case1 {α β : ℝ} (hS : inNoDelayStabilityRegion α β)
    (hdisc : α ^ 2 / 4 ≤ β) (hnot : ¬ inWeakGammaRegion α β) :
    diracCase1CritDelay β (diracCase1Omega α β 0 1) <
      weakGammaCase1CritDelay β (weakGammaOmegaMinus α β) := by
  have hS' := inNoDelayStabilityRegion_iff.mp hS
  have hβ1 : 1 < β := by
    by_contra hle; push Not at hle
    exact hnot (inDiracRegion.subset_weakGamma (by
      rw [inDiracRegion_iff, ite_eq_left_iff.mpr fun h ↦ absurd hdisc h]; exact ⟨hS, hle⟩))
  have hsβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr (by linarith)
  have hsβ_sq : Real.sqrt β ^ 2 = β := Real.sq_sqrt (by linarith)
  have hα_ge : -2 * Real.sqrt β ≤ α := by
    have : α ^ 2 ≤ (2 * Real.sqrt β) ^ 2 := by rw [mul_pow, hsβ_sq]; linarith
    nlinarith [hsβ_pos]
  have hα_lt : α < 4 - 2 * Real.sqrt β := by
    have : (2 * Real.sqrt β) ^ 2 < (4 - α) ^ 2 := by rw [mul_pow, hsβ_sq]; linarith [hS'.2.2]
    nlinarith [hsβ_pos, hS'.1]
  have hω_props : 0 < weakGammaOmegaMinus α β ∧
      weakGammaOmegaMinus α β ≤ weakGammaOmegaMax β ∧
      weakGammaF β (weakGammaOmegaMinus α β) = α ∧
      0 ≤ weakGammaG β (weakGammaOmegaMinus α β) := by
    set c : ℝ := (1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β)
    have hc0 : 0 ≤ c := by positivity
    have hc1 : c < 1 := by
      have : Real.sqrt (α + 2 * Real.sqrt β) < 2 :=
        lt_sq_nn'' (by norm_num) (by rw [Real.sq_sqrt (by linarith)]; linarith)
      dsimp [c]; linarith
    have hbu := weakGammaU2_bounds hβ1
    have hgu2_le : weakGammaG β (weakGammaU2 β) ≤ c := by
      rcases le_or_gt 16 β with h16 | hlt16
      · have hs4 : 4 ≤ Real.sqrt β :=
          le_sq_nn'' (Real.sqrt_nonneg β) (by rw [hsβ_sq]; linarith)
        have hr2 : 2 ≤ Real.sqrt (Real.sqrt β) :=
          le_sq_nn'' (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (Real.sqrt_nonneg β)]; linarith)
        rw [weakGammaG_u2 hβ1]; linarith
      · have hstrict : α ^ 2 / 4 < β := lt_of_le_of_ne hdisc fun heq ↦ hnot (by
          rw [inWeakGammaRegion_iff, ite_eq_left_iff.mpr fun hne ↦ absurd heq.symm.le hne]
          exact ⟨hS, by nlinarith, by nlinarith [sq_pos_of_ne_zero (by nlinarith : α + 8 ≠ 0)]⟩)
        have hα_not : 2 * (8 - 8 * Real.sqrt (Real.sqrt β) + Real.sqrt β) ≤ α := by
          by_contra hlt; push Not at hlt
          exact hnot (by
            rw [inWeakGammaRegion_iff,
              ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hstrict)]
            exact ⟨hS, hlt16, hlt⟩)
        have hfu2 := weakGammaF_eq_four_sq hβ1 hbu.1.le hbu.2.le; rw [weakGammaF_u2 hβ1] at hfu2
        exact le_sq_nn'' hc0 (by dsimp [c]; rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith)
    set B : ℝ := 1 - Real.sqrt β + (1 - c) ^ 2; set C : ℝ := (1 - c) ^ 2
    set D : ℝ := 16 * (B ^ 2 - 4 * C)
    have h1g_nn : ∀ ω : ℝ, 0 ≤ ω → 0 ≤ 1 - weakGammaG β ω := fun ω hω0 ↦ by
      rw [weakGammaG_def, sub_sub_cancel]; exact mul_nonneg hω0 (Real.sqrt_nonneg _)
    have hquad_rel : ∀ ω : ℝ, 0 ≤ ω → ω ≤ weakGammaOmegaMax β →
        (ω ^ 2) ^ 2 + B * ω ^ 2 + C = (1 + ω ^ 2) *
          ((weakGammaG β ω - c) * ((1 - c) + (1 - weakGammaG β ω))) := fun ω h0 h1 ↦ by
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
    have hD_nn : 0 ≤ D := by
      have : (2 * weakGammaU2 β ^ 2 + B) ^ 2 =
          4 * ((weakGammaU2 β ^ 2) ^ 2 + B * weakGammaU2 β ^ 2 + C) + (B ^ 2 - 4 * C) := by ring
      dsimp [D]; nlinarith [sq_nonneg (2 * weakGammaU2 β ^ 2 + B)]
    set x1 : ℝ := (-4 * B - Real.sqrt D) / 8; set x2 : ℝ := (-4 * B + Real.sqrt D) / 8
    have hfact : ∀ x : ℝ, x ^ 2 + B * x + C = (x - x1) * (x - x2) := fun x ↦ by
      rw [show C = (16 * B ^ 2 - Real.sqrt D ^ 2) / 64 by
        rw [Real.sq_sqrt hD_nn, show D = 16 * (B ^ 2 - 4 * C) from rfl]; ring]
      dsimp [x1, x2]; ring
    have hx12 : x1 ≤ x2 := by dsimp [x1, x2]; linarith [Real.sqrt_nonneg D]
    have hm_prod := hfact (weakGammaU2 β ^ 2) ▸ hPm
    have hx1m : x1 ≤ weakGammaU2 β ^ 2 := by nlinarith
    have hmx2 : weakGammaU2 β ^ 2 ≤ x2 := by nlinarith
    have hx1_pos : 0 < x1 := by
      have h0 := hfact 0; nlinarith [sq_pos_of_pos (sub_pos.mpr hc1), sq_pos_of_pos hbu.1, hmx2]
    have hRsq := Real.sq_sqrt (by linarith : 0 ≤ α + 2 * Real.sqrt β)
    have hc_sq :
        (1 - c) ^ 2 = 1 - Real.sqrt (α + 2 * Real.sqrt β) + (α + 2 * Real.sqrt β) / 4 := by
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
    have hωm_pos : 0 < weakGammaOmegaMinus α β := hωm_eq ▸ Real.sqrt_pos.mpr hx1_pos
    have hωm_sq : weakGammaOmegaMinus α β ^ 2 = x1 := hωm_eq ▸ Real.sq_sqrt hx1_pos.le
    have hωm_u2 := le_sq_nn'' hbu.1.le (hωm_sq.symm ▸ hx1m)
    have hωm_max : weakGammaOmegaMinus α β ≤ weakGammaOmegaMax β := hωm_u2.trans hbu.2.le
    have hE := hquad_rel _ hωm_pos.le hωm_max
    have hx1_root :
        (weakGammaOmegaMinus α β ^ 2) ^ 2 + B * weakGammaOmegaMinus α β ^ 2 + C = 0 := by
      rw [hωm_sq, hfact]; simp
    rw [hx1_root] at hE
    have hp1 : 1 + weakGammaOmegaMinus α β ^ 2 ≠ 0 := by positivity
    have hp2 : (1 - c) + (1 - weakGammaG β (weakGammaOmegaMinus α β)) ≠ 0 := by
      linarith [h1g_nn _ hωm_pos.le]
    have hg_eq : weakGammaG β (weakGammaOmegaMinus α β) = c :=
      sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hE.symm).resolve_left hp1)).resolve_right
        hp2)
    have hf_eq : weakGammaF β (weakGammaOmegaMinus α β) = α := by
      rw [weakGammaF_eq_four_sq hβ1 hωm_pos.le hωm_max, hg_eq]
      dsimp [c]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    exact ⟨hωm_pos, hωm_max, hf_eq, hg_eq ▸ hc0⟩
  obtain ⟨hωm_pos, hωm_max, hf_eq, hg_nn⟩ := hω_props
  set ωm := weakGammaOmegaMinus α β
  have hrad_nn : 0 ≤ Real.sqrt β / (ωm ^ 2 + 1) - 1 := by
    have hsq : ωm ^ 2 ≤ weakGammaOmegaMax β ^ 2 := pow_le_pow_left₀ hωm_pos.le hωm_max 2
    rw [sq_weakGammaOmegaMax hβ1.le] at hsq
    rw [sub_nonneg, one_le_div (by positivity : 0 < ωm ^ 2 + 1)]; linarith
  set x : ℝ := Real.sqrt (Real.sqrt β / (ωm ^ 2 + 1) - 1)
  have hx_lt : x < Real.sqrt (Real.sqrt β - 1) := by
    refine Real.sqrt_lt_sqrt hrad_nn ?_
    exact sub_lt_sub_right (div_lt_self hsβ_pos (by nlinarith [sq_pos_of_pos hωm_pos])) 1
  set φ : ℝ := Real.arctan x + Real.arctan ωm
  have hφ_pos : 0 < φ :=
    add_pos_of_nonneg_of_pos (Real.arctan_nonneg.mpr (Real.sqrt_nonneg _))
      (Real.arctan_pos.mpr hωm_pos)
  have hcosφ_nn : 0 ≤ Real.cos φ := by
    have hsqrt : Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + ωm ^ 2) = Real.sqrt (Real.sqrt β) := by
      have hden : ωm ^ 2 + 1 ≠ 0 := by positivity
      rw [← Real.sqrt_mul (by positivity), show (1 + x ^ 2) * (1 + ωm ^ 2) = Real.sqrt β by
        rw [show 1 + x ^ 2 = Real.sqrt β / (ωm ^ 2 + 1) by rw [Real.sq_sqrt hrad_nn]; ring]
        field_simp; ring]
    have hcos_eq : Real.cos φ = weakGammaG β ωm / Real.sqrt (Real.sqrt β) := by
      dsimp only [φ]
      rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan, Real.cos_arctan, Real.sin_arctan,
        weakGammaG_def, show Real.sqrt (-1 + Real.sqrt β / (1 + ωm ^ 2)) = x by
          dsimp [x]; ring_nf, ← hsqrt]; ring
    rw [hcos_eq]; exact div_nonneg hg_nn (Real.sqrt_nonneg _)
  have hφ_lt_pi : φ < Real.pi :=
    add_lt_add (Real.arctan_lt_pi_div_two x) (Real.arctan_lt_pi_div_two ωm) |>.trans_eq
      (add_halves Real.pi)
  have hφ_le_half : φ ≤ Real.pi / 2 := by
    by_contra hgt; push Not at hgt
    have hsin : Real.sin (φ - Real.pi / 2) > 0 :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi_div_two] at hsin; linarith
  have hcos2φ : Real.cos (2 * φ) = α / (2 * Real.sqrt β) := by
    have hcos := cos_two_arctan_weakGamma hβ1 hωm_pos.le hωm_max
    rw [hf_eq] at hcos
    rw [eq_div_iff (by positivity : 2 * Real.sqrt β ≠ 0), mul_comm]
    exact hcos
  have harc_eq : 1 / 2 * Real.arccos (α / (2 * Real.sqrt β)) = φ := by
    rw [← hcos2φ, Real.arccos_cos (by linarith) (by linarith)]; ring
  have hωD_lt : diracCase1Omega α β 0 1 < ωm := by
    rw [diracCase1Omega_def, Int.cast_zero, zero_mul, add_zero, one_mul, harc_eq]
    dsimp only [φ]
    have h1 := Real.arctan_lt_arctan_iff.mpr hx_lt
    have h2 := Real.arctan_lt_self hωm_pos
    linarith
  have hωD_pos := (diracCase1_ordering hS hdisc hβ1).2.1
  have hrad_pos : 0 < x := by
    dsimp only [x]; refine Real.sqrt_pos.mpr ?_
    have hsq : ωm ^ 2 < weakGammaOmegaMax β ^ 2 := by
      have : ωm < weakGammaOmegaMax β := by
        by_contra hge; push Not at hge
        have hweq : ωm = weakGammaOmegaMax β := le_antisymm hωm_max hge
        rw [hweq, weakGammaF_omegaMax hβ1] at hf_eq; linarith
      exact pow_lt_pow_left₀ this hωm_pos.le two_ne_zero
    rw [sq_weakGammaOmegaMax hβ1.le] at hsq
    rw [sub_pos, one_lt_div (by positivity : 0 < ωm ^ 2 + 1)]; linarith
  rw [diracCase1CritDelay_def, weakGammaCase1CritDelay_apply]
  calc diracCase1Omega α β 0 1 / Real.sqrt (Real.sqrt β - 1)
      < ωm / Real.sqrt (Real.sqrt β - 1) :=
        div_lt_div_of_pos_right hωD_lt (Real.sqrt_pos.mpr (by linarith [one_lt_sqrt_of_gt hβ1]))
    _ < ωm / x := div_lt_div_of_pos_left hωm_pos hrad_pos hx_lt
where
  one_lt_sqrt_of_gt {x : ℝ} (hx : 1 < x) : 1 < Real.sqrt x :=
    lt_sq_nn'' (Real.sqrt_nonneg x) (by rw [one_pow, Real.sq_sqrt (by linarith)]; exact hx)

private lemma dirac_lt_wg_case2 {α β : ℝ} (hS : inNoDelayStabilityRegion α β)
    (hdisc : β < α ^ 2 / 4) (hnot : ¬ inWeakGammaRegion α β) :
    diracCase2FirstDelay α β <
      weakGammaCase2CritDelay (weakGammaCyanMinus |α - Real.sqrt (α ^ 2 - 4 * β)|) := by
  have hS' := inNoDelayStabilityRegion_iff.mp hS
  set A : ℝ := |α - Real.sqrt (α ^ 2 - 4 * β)|
  have h8le : 8 ≤ A := by
    by_contra hlt; push Not at hlt
    have hc := (case2_no_root_region_iff hS'.1 hS'.2.1 hdisc).mp hlt
    exact hnot (by
      rw [inWeakGammaRegion_iff, ite_eq_left_iff.mpr fun h ↦ absurd hdisc.le h]
      exact ⟨hS, hc.1, by linarith⟩)
  set u : ℝ := weakGammaCyanMinus A
  have hu_pos : 0 < u := by
    have hAsq := Real.sq_sqrt (by linarith : 0 ≤ A)
    have hqsq := Real.sq_sqrt (by linarith : 0 ≤ -8 + A)
    have hlt : Real.sqrt (-8 + A) < Real.sqrt A :=
      lt_sq_nn'' (Real.sqrt_nonneg A) (by rw [hqsq, hAsq]; linarith)
    rw [show u = weakGammaCyanMinus A from rfl, weakGammaCyanMinus_def]
    exact div_pos (by linarith) (by positivity)
  have hu_sq : (u / (u ^ 2 + 1)) ^ 2 = 2 / A := by
    rcases eq_or_lt_of_le h8le with h8eq | h8lt
    · have hu1 : u = 1 := by
        dsimp only [u]; rw [← h8eq, weakGammaCyanMinus_def]
        have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
          rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
        rw [show (-8 + (8 : ℝ)) = 0 by norm_num, Real.sqrt_zero, neg_zero, zero_add, hs8]
        field_simp
      rw [hu1, ← h8eq]; norm_num
    · exact (weakGammaCase2_roots_iff h8lt hu_pos).mpr (Or.inl rfl)
  set θ : ℝ := Real.arcsin (Real.sqrt (2 / A))
  have hsin_lt1 : Real.sqrt (2 / A) < 1 :=
    (Real.sqrt_lt' one_pos).mpr
      (by rw [one_pow]; exact (div_lt_one (by linarith)).mpr (by linarith))
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hθpi : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hsin_lt1
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθpi
  have hθ_lt_tan : θ < Real.tan θ := by
    have := Real.arctan_lt_self htan_pos
    rwa [Real.arctan_tan (by linarith [Real.pi_pos]) hθpi] at this
  have hdirac_eq : diracCase2FirstDelay α β = θ * Real.tan θ := by
    have hsin_sq : 1 - Real.sqrt (2 / A) ^ 2 = (A - 2) / A := by
      rw [Real.sq_sqrt (by positivity)]; field_simp [show A ≠ 0 by linarith]
    rw [diracCase2FirstDelay_def]
    change θ * Real.sqrt (2 / (A - 2)) = θ * Real.tan θ
    congr 1; symm
    rw [show θ = Real.arcsin (Real.sqrt (2 / A)) from rfl, Real.tan_arcsin, hsin_sq,
      Real.sqrt_div (by linarith : 0 ≤ A - 2), Real.sqrt_div (by norm_num),
      Real.sqrt_div (by norm_num)]
    field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < A - 2)).ne',
      (Real.sqrt_pos.mpr (by linarith : 0 < A)).ne']
  have htan_sq : Real.tan θ ^ 2 = u ^ 2 / (1 + u ^ 2 + u ^ 4) := by
    have hsinθ : Real.sin θ ^ 2 = u ^ 2 / (u ^ 2 + 1) ^ 2 := by
      rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (2 / A)]) hsin_lt1.le,
        Real.sq_sqrt (by positivity), ← hu_sq, div_pow]
    have hcos_ne : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθpi⟩).ne'
    have hcosθ : Real.cos θ ^ 2 = (1 + u ^ 2 + u ^ 4) / (u ^ 2 + 1) ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [hsinθ] at this
      have hden : (u ^ 2 + 1) ^ 2 ≠ 0 := by positivity
      field_simp at this ⊢; linarith
    rw [Real.tan_eq_sin_div_cos, div_pow, hsinθ, hcosθ]
    have hden1 : (u ^ 2 + 1) ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + u ^ 2 + u ^ 4 ≠ 0 := by positivity
    field_simp
  have hlt_u2 : Real.tan θ ^ 2 < u ^ 2 := by
    rw [htan_sq, div_lt_iff₀ (by positivity : 0 < 1 + u ^ 2 + u ^ 4)]
    have hu4 : 0 < u ^ 4 := pow_pos hu_pos 4
    nlinarith [sq_pos_of_pos hu_pos]
  calc diracCase2FirstDelay α β = θ * Real.tan θ := hdirac_eq
    _ < Real.tan θ * Real.tan θ := mul_lt_mul_of_pos_right hθ_lt_tan htan_pos
    _ = Real.tan θ ^ 2 := (sq _).symm
    _ < u ^ 2 := hlt_u2
    _ = weakGammaCase2CritDelay (weakGammaCyanMinus A) := rfl

/-- **Strict onset-delay comparison on `\mathcal{S} \setminus \mathcal{R}_Γ`**: for every
parameter pair `(α, β)` in `\mathcal{S} \setminus \mathcal{R}_Γ`, the first critical normalized
delay for the Dirac kernel is strictly smaller than that for the Weak Gamma kernel. -/
theorem diracCritDelayMin_lt_weakGammaCritDelayMin {α β : ℝ} (hS : inNoDelayStabilityRegion α β)
    (hnot : ¬ inWeakGammaRegion α β) :
    diracCritDelayMin α β < weakGammaCritDelayMin α β := by
  rw [diracCritDelayMin_apply, weakGammaCritDelayMin_apply]
  rcases le_or_gt (α ^ 2 / 4) β with hdisc | hdisc
  · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hdisc h]
    exact dirac_lt_wg_case1 hS hdisc hnot
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdisc)]
    exact dirac_lt_wg_case2 hS hdisc hnot

/-! ### 3. Persistent Dirac Instability Beyond `diracCritDelayMin` -/

private lemma dirac_wcQ_contDiffAt (ts : ℝ) (hts : 0 < ts) (w₀ : ℂ) :
    let Hhat : ℂ → ℂ := fun w ↦ Complex.exp (-w)
    ContDiffAt ℝ 1 (Function.uncurry (fun t w ↦ wcQ Hhat t w)) (ts, w₀) := by
  intro Hhat
  have hH_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℂ ↦ Hhat p.2) (ts, w₀) :=
    ((Complex.contDiff_exp.comp (contDiff_id (𝕜 := ℂ)).neg).restrict_scalars
      ℝ).contDiffAt.comp (ts, w₀) contDiffAt_snd
  have hfst : ContDiffAt ℝ 1 (fun p : ℝ × ℂ ↦ (p.1 : ℂ)) (ts, w₀) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (ts, w₀) contDiffAt_fst
  have hdiv : ContDiffAt ℝ 1
      (fun p : ℝ × ℂ ↦ ((p.2 + (p.1 : ℂ)) * ((p.1 : ℂ) * Hhat p.2)⁻¹) ^ 2) (ts, w₀) := by
    convert ((contDiffAt_snd.add hfst).mul ((hfst.mul hH_cd).inv
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hts.ne') (Complex.exp_ne_zero _)))).pow 2
  simpa only [Function.uncurry_def, wcQ_apply, div_eq_mul_inv] using hdiv

private lemma no_seq_below_of_transverse_dirac {q : ℝ → ℂ → ℂ} {ts ω₀ : ℝ} {dτ dz : ℂ}
    (hq_cd : ContDiffAt ℝ 1 (Function.uncurry q) (ts, Complex.I * (ω₀ : ℂ)))
    (hq_z : HasDerivAt (q ts) dz (Complex.I * (ω₀ : ℂ)))
    (hq_τ : HasDerivAt (fun t : ℝ ↦ q t (Complex.I * (ω₀ : ℂ))) dτ ts)
    (hq_zero : q ts (Complex.I * (ω₀ : ℂ)) = 0)
    (hdz_ne : dz ≠ 0) (hcross : 0 < (-(dτ / dz)).re)
    {tseq : ℕ → ℝ} {wseq : ℕ → ℂ}
    (ht_tend : Tendsto tseq atTop (𝓝 ts))
    (ht_lt : ∀ n, tseq n < ts)
    (hw_tend : Tendsto wseq atTop (𝓝 (Complex.I * (ω₀ : ℂ))))
    (hw_re : ∀ n, 0 < (wseq n).re)
    (hq_eq : ∀ n, q (tseq n) (wseq n) = 0) : False := by
  let w₀ : ℂ := Complex.I * (ω₀ : ℂ)
  let f : ℝ × ℂ → ℂ := Function.uncurry q
  let mulDz : ℂ →L[ℝ] ℂ :=
    { toLinearMap := LinearMap.mul ℝ ℂ dz
      cont := continuous_const.mul continuous_id }
  let invDz : ℂ →L[ℝ] ℂ :=
    { toLinearMap := LinearMap.mul ℝ ℂ dz⁻¹
      cont := continuous_const.mul continuous_id }
  let equivDz : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.equivOfInverse mulDz invDz
    (fun w ↦ by change dz⁻¹ * (dz * w) = w; rw [← mul_assoc, inv_mul_cancel₀ hdz_ne, one_mul])
    (fun w ↦ by change dz * (dz⁻¹ * w) = w; rw [← mul_assoc, mul_inv_cancel₀ hdz_ne, one_mul])
  have hfd_inr :
      (equivDz : ℂ →L[ℝ] ℂ) = fderiv ℝ f (ts, w₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ := by
    have h_line : HasFDerivAt (q ts) mulDz w₀ := by
      have h1 : HasFDerivAt (q ts) (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) dz) w₀ :=
        hq_z.hasFDerivAt
      convert h1.restrictScalars ℝ using 1; ext w; change dz * w = w * dz; ring
    have h_diff := (hq_cd.differentiableAt one_ne_zero).hasFDerivAt
    have h_comp : HasFDerivAt (fun w ↦ f (ts, w))
        (fderiv ℝ f (ts, w₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ) w₀ :=
      h_diff.comp w₀ (hasFDerivAt_prodMk_right ts w₀)
    exact (h_comp.unique h_line).symm
  have hinv_inr : (fderiv ℝ f (ts, w₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible :=
    ⟨equivDz, hfd_inr⟩
  let lam : ℝ → ℂ := hq_cd.implicitFunction one_ne_zero hinv_inr
  have hlam0 : lam ts = w₀ := hq_cd.implicitFunction_apply_self one_ne_zero hinv_inr
  have hlam_ev : ∀ᶠ t in 𝓝 ts, q t (lam t) = 0 := by
    simpa [f, w₀, hq_zero] using hq_cd.eventually_apply_implicitFunction one_ne_zero hinv_inr
  have hlam_uniq : ∀ᶠ v in 𝓝 (ts, w₀), f v = 0 ↔ lam v.1 = v.2 := by
    simpa only [f, w₀, Function.uncurry_apply_pair, hq_zero] using
      hq_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv_inr
  have hlam_cd : ContDiffAt ℝ 1 lam ts := hq_cd.contDiffAt_implicitFunction one_ne_zero hinv_inr
  have hlam_deriv : HasDerivAt lam (-(dτ / dz)) ts := by
    have hL := (hlam_cd.differentiableAt one_ne_zero).hasDerivAt
    have h_diff := (hq_cd.differentiableAt one_ne_zero).hasFDerivAt
    have h_pair : HasDerivAt (fun t ↦ (t, lam t)) (1, deriv lam ts) ts :=
      (hasDerivAt_id ts).prodMk hL
    have h_diff' : HasFDerivAt f (fderiv ℝ f (ts, w₀)) (ts, lam ts) := hlam0.symm ▸ h_diff
    have h_comp : HasDerivAt (fun t ↦ q t (lam t)) (fderiv ℝ f (ts, w₀) (1, deriv lam ts)) ts := by
      simpa only [Function.comp_def, f, Function.uncurry_apply_pair] using
        h_diff'.comp_hasDerivAt ts h_pair
    have h_zero : HasDerivAt (fun t ↦ q t (lam t)) 0 ts :=
      (hasDerivAt_const ts (0 : ℂ)).congr_of_eventuallyEq hlam_ev
    have h_sum_zero : fderiv ℝ f (ts, w₀) (1, deriv lam ts) = 0 := h_comp.unique h_zero
    have h_inl : fderiv ℝ f (ts, w₀) (1, 0) = dτ := by
      have h_left : HasDerivAt (fun t ↦ f (t, w₀))
          ((fderiv ℝ f (ts, w₀) ∘L ContinuousLinearMap.inl ℝ ℝ ℂ) (1 : ℝ)) ts := by
        simpa only [Function.comp_def] using
          (h_diff.comp ts (hasFDerivAt_prodMk_left ts w₀)).hasDerivAt
      exact h_left.unique hq_τ
    have h_inr_apply : fderiv ℝ f (ts, w₀) (0, deriv lam ts) = dz * deriv lam ts := by
      change (fderiv ℝ f (ts, w₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ) (deriv lam ts) =
        mulDz (deriv lam ts)
      exact congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T (deriv lam ts)) hfd_inr.symm
    have h_split : fderiv ℝ f (ts, w₀) (1, deriv lam ts) =
        fderiv ℝ f (ts, w₀) (1, 0) + fderiv ℝ f (ts, w₀) (0, deriv lam ts) := by
      rw [← map_add]; congr 1; ext <;> simp
    rw [h_split, h_inl, h_inr_apply] at h_sum_zero
    have h_eq : deriv lam ts = -(dτ / dz) := by field_simp [hdz_ne]; linear_combination h_sum_zero
    exact h_eq ▸ hL
  have hre_deriv : HasDerivAt (fun t ↦ (lam t).re) (-(dτ / dz)).re ts :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt ts hlam_deriv
  have hre_neg : ∀ᶠ t in 𝓝[<] ts, (lam t).re < 0 := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hre_deriv).mono_left
      (nhdsWithin_mono ts fun _ ht ↦ ne_of_lt (mem_Iio.mp ht))
    filter_upwards [hslope.eventually (Ioi_mem_nhds hcross), self_mem_nhdsWithin] with
      t ht_sl ht_lt
    have hre0 : (lam ts).re = 0 := by simp [hlam0, w₀]
    rw [slope_def_field, hre0, sub_zero] at ht_sl
    rcases div_pos_iff.mp ht_sl with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact False.elim (by linarith [sub_neg.mpr (mem_Iio.mp ht_lt)])
    · exact h1
  have ht_within : Tendsto tseq atTop (𝓝[<] ts) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht_tend, Eventually.of_forall ht_lt⟩
  obtain ⟨n, hn1, hn2⟩ := ((ht_within.eventually hre_neg).and
    ((ht_tend.prodMk_nhds hw_tend).eventually hlam_uniq)).exists
  have hweq : lam (tseq n) = wseq n := hn2.mp (hq_eq n)
  linarith [hw_re n, hweq ▸ hn1]

private lemma dirac_persistent_contradiction {ts ω₀ : ℝ} {α β : ℝ} (hts : 0 < ts) (hω₀ : 0 < ω₀)
    (hF0 : wcNormCharF (fun w ↦ Complex.exp (-w)) ts α β (Complex.I * (ω₀ : ℂ)) = 0)
    {tseq : ℕ → ℝ} {wseq : ℕ → ℂ} (ht_tend : Tendsto tseq atTop (𝓝 ts)) (ht_lt : ∀ n, tseq n < ts)
    (hw_tend : Tendsto wseq atTop (𝓝 (Complex.I * (ω₀ : ℂ)))) (hw_re : ∀ n, 0 < (wseq n).re)
    (hF_eq : ∀ n, wcNormCharF (fun w ↦ Complex.exp (-w)) (tseq n) α β (wseq n) = 0) : False := by
  let Hhat : ℂ → ℂ := fun w ↦ Complex.exp (-w)
  let w₀ : ℂ := Complex.I * (ω₀ : ℂ)
  obtain ⟨hG_eq, hG_ne, hG_alg, _, hcross⟩ := dirac_transversality_pos hω₀ hts
  set G : ℂ := hopfTransversalityG ω₀ ts 1 0 1
  have hHd : HasDerivAt Hhat (-Complex.exp (-w₀)) w₀ := by
    simpa [Hhat] using ((hasDerivAt_id w₀).neg).cexp
  have hts_c : (ts : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hts.ne'
  have hH_ne : Hhat w₀ ≠ 0 := Complex.exp_ne_zero _
  have hw_add : w₀ + (ts : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp [w₀] at hre; linarith
  let u0 : ℂ := (w₀ + (ts : ℂ)) / ((ts : ℂ) * Hhat w₀)
  have hu0_ne : u0 ≠ 0 := div_ne_zero hw_add (mul_ne_zero hts_c hH_ne)
  let dz₁ : ℂ := 2 * u0 ^ 2 * (G / (w₀ + (ts : ℂ)))
  let dτ₁ : ℂ := -2 * u0 ^ 2 * (w₀ / ((ts : ℂ) * (w₀ + (ts : ℂ))))
  have hquot_z : HasDerivAt (fun w : ℂ ↦ (w + (ts : ℂ)) / ((ts : ℂ) * Hhat w))
      (u0 * (G / (w₀ + (ts : ℂ)))) w₀ := by
    refine (((hasDerivAt_id w₀).add_const _).div (hHd.const_mul _)
      (mul_ne_zero hts_c hH_ne)).congr_deriv ?_
    have hG' : 1 - (w₀ + (ts : ℂ)) * (-Complex.exp (-w₀) / Complex.exp (-w₀)) = G := hG_alg
    have hexp : Complex.exp (-w₀) ≠ 0 := Complex.exp_ne_zero _
    dsimp only [u0, Hhat]; rw [← hG']; field_simp [hts_c, hexp, hw_add]; simp only [id_eq]
  have hQ_z : HasDerivAt (wcQ Hhat ts) dz₁ w₀ := by
    refine ((hquot_z.pow 2).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ (wcQ_apply Hhat ts w).symm)).congr_deriv ?_
    change (2 : ℂ) * u0 ^ (2 - 1) * (u0 * (G / (w₀ + (ts : ℂ)))) = dz₁
    dsimp only [dz₁]; ring
  have hquot_τ : HasDerivAt (fun t : ℝ ↦ (w₀ + (t : ℂ)) / ((t : ℂ) * Hhat w₀))
      (u0 * (-w₀ / ((ts : ℂ) * (w₀ + (ts : ℂ))))) ts := by
    refine (((hasDerivAt_id ts).ofReal_comp.const_add w₀).div
      ((hasDerivAt_id ts).ofReal_comp.mul_const _) (mul_ne_zero hts_c hH_ne)).congr_deriv ?_
    dsimp only [u0]; simp only [Complex.ofReal_one, id_eq]
    field_simp [hts_c, hH_ne, hw_add]; ring
  have hQ_τ : HasDerivAt (fun t : ℝ ↦ wcQ Hhat t w₀) dτ₁ ts := by
    refine ((hquot_τ.pow 2).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (wcQ_apply Hhat t w₀).symm)).congr_deriv ?_
    change (2 : ℂ) * u0 ^ (2 - 1) * (u0 * (-w₀ / ((ts : ℂ) * (w₀ + (ts : ℂ))))) = dτ₁
    dsimp only [dτ₁]; ring
  have hQ_cd := dirac_wcQ_contDiffAt ts hts w₀
  have hdz₁_ne : dz₁ ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hu0_ne)) (div_ne_zero hG_ne hw_add)
  have hratio₁ : -(dτ₁ / dz₁) = w₀ / ((ts : ℂ) * G) := by
    rw [← neg_div, div_eq_div_iff hdz₁_ne (mul_ne_zero hts_c hG_ne)]
    dsimp only [dτ₁, dz₁]; field_simp [hu0_ne, hw_add, hts_c]
  by_cases hpar : β = α ^ 2 / 4
  · have hfac : ∀ t w, wcNormCharF Hhat t α β w = (wcQ Hhat t w - ((α / 2 : ℝ) : ℂ)) ^ 2 :=
      fun t w ↦ by rw [wcNormCharF_apply, hpar]; push_cast; ring
    exact no_seq_below_of_transverse_dirac (q := fun t w ↦ wcQ Hhat t w - ((α / 2 : ℝ) : ℂ))
      (hQ_cd.sub contDiffAt_const) (hQ_z.sub_const _) (hQ_τ.sub_const _)
      (sq_eq_zero_iff.mp (hfac ts w₀ ▸ hF0)) hdz₁_ne (hratio₁.symm ▸ hcross) ht_tend ht_lt
      hw_tend hw_re fun n ↦ sq_eq_zero_iff.mp (hfac (tseq n) (wseq n) ▸ hF_eq n)
  · set c : ℂ := 2 * wcQ Hhat ts w₀ - (α : ℂ)
    have hc_ne : c ≠ 0 := fun h0 ↦ by
      have hQ_eq : wcQ Hhat ts w₀ = (α : ℂ) / 2 := by linear_combination h0 / 2
      rw [wcNormCharF_apply, hQ_eq] at hF0
      have hre := congrArg Complex.re hF0
      simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re] at hre
      norm_num at hre; exact hpar (by linarith)
    have hF_cd : ContDiffAt ℝ 1 (Function.uncurry (fun t w ↦ wcNormCharF Hhat t α β w))
        (ts, w₀) := by
      simpa only [Function.uncurry_def, wcNormCharF_apply] using
        ((hQ_cd.pow 2).sub (contDiffAt_const.mul hQ_cd)).add contDiffAt_const
    have hF_z : HasDerivAt (wcNormCharF Hhat ts α β) (c * dz₁) w₀ := by
      refine (((hQ_z.pow 2).sub (hQ_z.const_mul (α : ℂ))).add_const (β : ℂ)).congr_deriv ?_
      simp only [Nat.cast_ofNat, c]; ring
    have hF_τ : HasDerivAt (fun t : ℝ ↦ wcNormCharF Hhat t α β w₀) (c * dτ₁) ts := by
      refine (((hQ_τ.pow 2).sub (hQ_τ.const_mul (α : ℂ))).add_const (β : ℂ)).congr_deriv ?_
      simp only [Nat.cast_ofNat, c]; ring
    have hratio : -(c * dτ₁ / (c * dz₁)) = w₀ / ((ts : ℂ) * G) := by
      rw [mul_div_mul_left _ _ hc_ne]; exact hratio₁
    exact no_seq_below_of_transverse_dirac hF_cd hF_z hF_τ hF0 (mul_ne_zero hc_ne hdz₁_ne)
      (hratio.symm ▸ hcross) ht_tend ht_lt hw_tend hw_re hF_eq

/-- **Persistent instability for Dirac delays (`main2.tex` lines 437–438)**: whenever
`0 < τbar`, `(α, β) ∈ \mathcal{S} \setminus \mathcal{R}_D`, and `τ > τbar * diracCritDelayMin α β`,
the characteristic expression admits an unstable root `z` with `0 < z.re`. -/
theorem thm_dirac_persistent_instability {τbar α β : ℝ} (hτbar : 0 < τbar)
    (hS : inNoDelayStabilityRegion α β) (hnot : ¬ inDiracRegion α β) :
    ∀ τ : ℝ, τbar * diracCritDelayMin α β < τ →
      ∃ z : ℂ, 0 < z.re ∧
        wcReducedCharExpr τbar α β (laplaceTransform (diracDelayMeasure τ) z) z = 0 := by
  obtain ⟨httau₀, ω₀, hω₀, hF0⟩ := diracCritDelayMin_pos_and_root hS hnot
  set τ₀ := τbar * diracCritDelayMin α β
  intro τ₁ hτ₁
  by_contra hno_instab; push Not at hno_instab
  let p : ℝ → ℂ → ℂ := fun τ z ↦ wcReducedCharExpr τbar α β (Complex.exp (-z * (τ : ℂ))) z
  have hp_eq : ∀ τ z, p τ z =
      wcReducedCharExpr τbar α β (laplaceTransform (diracDelayMeasure τ) z) z := fun τ z ↦ by
    simp only [p, laplaceTransform_diracDelayMeasure]
  let S : Set ℝ := {τ : ℝ | τ₀ < τ ∧ τ < τ₁ ∧ ∃ z : ℂ, 0 < z.re ∧ p τ z = 0}
  have hS_ne : S.Nonempty := by
    obtain ⟨τ, hτ_mem, z, hz_re, hz_eq⟩ :=
      (thm_dirac_instability_above_crit hτbar hω₀ httau₀ hF0).2 (τ₁ - τ₀) (sub_pos.mpr hτ₁)
    refine ⟨τ, hτ_mem.1, by linarith [hτ_mem.2], z, hz_re, by rwa [hp_eq]⟩
  have hS_bdd : BddAbove S := ⟨τ₁, fun _ hτ ↦ hτ.2.1.le⟩
  set τs : ℝ := sSup S
  have hτ₀_lt_τs : τ₀ < τs := by
    obtain ⟨t₀, ht₀⟩ := hS_ne; exact lt_of_lt_of_le ht₀.1 (le_csSup hS_bdd ht₀)
  have hτs_pos : 0 < τs := lt_trans (mul_pos hτbar httau₀) hτ₀_lt_τs
  have hτs_le : τs ≤ τ₁ := csSup_le hS_ne fun _ hτ ↦ hτ.2.1.le
  have hp_cont : Continuous (Function.uncurry p) := by
    have hH : Continuous (fun q : ℝ × ℂ ↦ Complex.exp (-q.2 * (q.1 : ℂ))) :=
      Complex.continuous_exp.comp (continuous_snd.neg.mul
        (Complex.continuous_ofReal.comp continuous_fst))
    simp only [Function.uncurry_def, p, wcReducedCharExpr_def]
    exact (((continuous_snd.add continuous_const).pow 4).sub ((continuous_const.mul
      ((continuous_snd.add continuous_const).pow 2)).mul ((continuous_const.mul hH).pow 2))).add
      (continuous_const.mul ((continuous_const.mul hH).pow 4))
  have hp_diff : ∀ τ : ℝ, Differentiable ℂ (p τ) := fun τ ↦ by
    have hH : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (-z * (τ : ℂ))) :=
      ((differentiable_id (𝕜 := ℂ)).neg.mul_const (τ : ℂ)).cexp
    simp only [p, wcReducedCharExpr_def]
    exact (((differentiable_id.add_const _).pow 4).sub
      ((((differentiable_id.add_const _).pow 2).const_mul _).mul ((hH.const_mul _).pow 2))).add
      (((hH.const_mul _).pow 4).const_mul _)
  let R : ℝ := 1 + |α| * τbar⁻¹ ^ 2 + |β| * τbar⁻¹ ^ 4 + τbar⁻¹
  have hp_bdd : ∀ τ : ℝ, 0 ≤ τ → ∀ z : ℂ, 0 ≤ z.re → p τ z = 0 → ‖z‖ ≤ R := by
    intro τ hτ z hzre hz
    have hH : ‖Complex.exp (-z * (τ : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, show (-z * (τ : ℂ)).re = -(z.re * τ) by simp]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hzre hτ))
    set A : ℂ := z + (τbar⁻¹ : ℂ); set B : ℂ := (τbar⁻¹ : ℂ) * Complex.exp (-z * (τ : ℂ))
    have hB : ‖B‖ ≤ τbar⁻¹ := by
      simpa [B, norm_mul, norm_inv, Complex.norm_real, abs_of_pos hτbar] using
        mul_le_of_le_one_right (inv_pos.mpr hτbar).le hH
    have hA4 : A ^ 4 = (α : ℂ) * A ^ 2 * B ^ 2 - (β : ℂ) * B ^ 4 := by
      dsimp only [p, A, B] at hz ⊢; rw [wcReducedCharExpr_def] at hz; linear_combination hz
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
  have hτs_no_pos : ∀ z : ℂ, 0 < z.re → p τs z ≠ 0 := by
    rcases eq_or_lt_of_le hτs_le with hτs_eq | hτs_lt
    · intro z hz hp0; exact absurd (hp_eq τ₁ z ▸ (hτs_eq ▸ hp0)) (hno_instab z hz)
    · intro z₀ hz₀ hpz₀
      let Ω : Set ℂ := {z : ℂ | 0 < z.re}
      have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
      have hΩ_conv : Convex ℝ Ω := fun x hx y hy a b ha hb hab ↦ by
        change 0 < (a • x + b • y).re
        rw [Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
          Complex.re_ofReal_mul]
        change 0 < x.re at hx; change 0 < y.re at hy
        rcases eq_or_lt_of_le ha with rfl | _
        · rw [zero_mul, zero_add]; nlinarith
        · nlinarith [mul_pos ‹0 < a› hx, mul_nonneg hb hy.le]
      have hΩ_conn : IsPreconnected Ω := hΩ_conv.isPreconnected
      have hp_nc : ¬ ∀ z ∈ Ω, p τs z = 0 := fun hall ↦ by
        have hR : 0 < R := by positivity
        have hw_re : 0 ≤ (((R + 1 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; linarith
        have hw_mem : ((R + 1 : ℝ) : ℂ) ∈ Ω := by
          change 0 < ((R + 1 : ℝ) : ℂ).re; rw [Complex.ofReal_re]; linarith
        have hle := hp_bdd τs hτs_pos.le ((R + 1 : ℝ) : ℂ) hw_re (hall _ hw_mem)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hle; linarith
      let seq : ℕ → ℝ := fun k ↦ τs + (τ₁ - τs) / ((k : ℝ) + 2)
      have hseq_tend : Tendsto seq atTop (𝓝 τs) := by
        have hdiv : Tendsto (fun k : ℕ ↦ (τ₁ - τs) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [add_zero] using tendsto_const_nhds.add hdiv
      have hseq_mem : ∀ k : ℕ, τs < seq k ∧ seq k < τ₁ := fun k ↦ by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
        have hdiv : 0 < (τ₁ - τs) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr hτs_lt) (by linarith)
        refine ⟨by dsimp [seq]; linarith, ?_⟩
        dsimp [seq]
        have hle : (τ₁ - τs) / ((k : ℝ) + 2) ≤ (τ₁ - τs) / 2 :=
          div_le_div_of_nonneg_left (sub_pos.mpr hτs_lt).le (by norm_num) hk2
        linarith
      have hconv : TendstoLocallyUniformlyOn (fun k z ↦ p (seq k) z) (p τs) atTop Ω := by
        rw [tendstoLocallyUniformlyOn_iff_filter]; intro z _
        rw [Metric.tendstoUniformlyOnFilter_iff]; intro ε hε
        have hcont_at : ContinuousAt (Function.uncurry p) (τs, z) := hp_cont.continuousAt
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_at (ε / 2) (half_pos hε)
        refine Filter.eventually_prod_iff.mpr ⟨_, hseq_tend (Metric.ball_mem_nhds τs hδ), _,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds z hδ), @fun a ha b hb ↦ ?_⟩
        have h1 : dist (seq a, b) (τs, z) < δ := by rw [Prod.dist_eq]; exact max_lt ha hb
        have h2 : dist (τs, b) (τs, z) < δ := by rw [Prod.dist_eq, dist_self]; exact max_lt hδ hb
        have hb1 : dist (Function.uncurry p (seq a, b))
            (Function.uncurry p (τs, z)) < ε / 2 := hball h1
        have hb2 : dist (Function.uncurry p (τs, b))
            (Function.uncurry p (τs, z)) < ε / 2 := hball h2
        simpa only [Function.uncurry_apply_pair] using
          calc dist (Function.uncurry p (τs, b)) (Function.uncurry p (seq a, b))
              ≤ dist (Function.uncurry p (τs, b)) (Function.uncurry p (τs, z)) +
                  dist (Function.uncurry p (τs, z)) (Function.uncurry p (seq a, b)) :=
                dist_triangle _ _ _
            _ = dist (Function.uncurry p (τs, b)) (Function.uncurry p (τs, z)) +
                  dist (Function.uncurry p (seq a, b)) (Function.uncurry p (τs, z)) := by
                rw [dist_comm (Function.uncurry p (τs, z))]
            _ < ε / 2 + ε / 2 := add_lt_add hb2 hb1
            _ = ε := add_halves ε
      obtain ⟨k, z, ⟨hz_re, _⟩, hz_eq⟩ :=
        (TauCeti.hurwitz_eventually_exists_eq_zero hΩ_open hΩ_conn
          (Eventually.of_forall fun k ↦ (hp_diff (seq k)).differentiableOn) hconv hz₀ hpz₀ hp_nc
          zero_lt_one).exists
      have hk_S : seq k ∈ S := ⟨hτ₀_lt_τs.trans (hseq_mem k).1, (hseq_mem k).2, z, hz_re, hz_eq⟩
      exact absurd (le_csSup hS_bdd hk_S) (not_le.mpr (hseq_mem k).1)
  obtain ⟨u, _, hu_tend, hu_mem⟩ := exists_seq_tendsto_sSup hS_ne hS_bdd
  have hK : IsCompact {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R} := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) R)
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le continuous_norm continuous_const)) fun z hz ↦ ?_
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2
  choose zs hzs_re hzs_eq using fun n ↦ (hu_mem n).2.2
  have hzs_K : ∀ n, zs n ∈ {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R} := fun n ↦
    ⟨(hzs_re n).le, hp_bdd (u n) (lt_trans (mul_pos hτbar httau₀) (hu_mem n).1).le (zs n)
      (hzs_re n).le (hzs_eq n)⟩
  obtain ⟨zlim, hzlim_K, φ, hφ_mono, hφ_tend⟩ := hK.isSeqCompact hzs_K
  have hzlim_eq0 : p τs zlim = 0 := by
    have hcomp : Tendsto (fun k ↦ p (u (φ k)) (zs (φ k))) atTop (𝓝 (p τs zlim)) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        (hp_cont.continuousAt (x := (τs, zlim))).tendsto.comp
          ((hu_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_tend)
    exact tendsto_nhds_unique hcomp (tendsto_const_nhds.congr fun k ↦ (hzs_eq (φ k)).symm)
  have hzlim_re0 : zlim.re = 0 :=
    le_antisymm (not_lt.mp fun h ↦ hτs_no_pos zlim h hzlim_eq0) hzlim_K.1
  have hzlim_im_ne : zlim.im ≠ 0 := fun him0 ↦ by
    have hz0 : zlim = 0 := Complex.ext hzlim_re0 him0
    rw [hz0] at hzlim_eq0
    have h1 := (forall_re_neg_wcReducedCharExpr_one_iff hτbar α β).mpr hS 0
      (by simpa [p] using hzlim_eq0)
    simp at h1
  have hp_conj : ∀ τ z, p τ (starRingEnd ℂ z) = starRingEnd ℂ (p τ z) := fun τ z ↦ by
    simp only [p, wcReducedCharExpr_def, map_add, map_sub, map_pow, map_mul, map_inv₀,
      Complex.conj_ofReal, ← Complex.exp_conj, map_neg]
  have hτk_lt : ∀ k : ℕ, u (φ k) < τs := fun k ↦ by
    refine lt_of_le_of_ne (le_csSup hS_bdd (hu_mem (φ k))) fun heq ↦ ?_
    exact hτs_no_pos (zs (φ k)) (hzs_re (φ k)) (heq ▸ hzs_eq (φ k))
  let ωs : ℝ := |zlim.im|
  have hωs_pos : 0 < ωs := abs_pos.mpr hzlim_im_ne
  let zseq : ℕ → ℂ :=
    if 0 < zlim.im then fun k ↦ zs (φ k) else fun k ↦ starRingEnd ℂ (zs (φ k))
  have hzseq_tend : Tendsto zseq atTop (𝓝 (Complex.I * (ωs : ℂ))) := by
    by_cases hpos : 0 < zlim.im
    · have hzs_eq_I : zlim = Complex.I * (ωs : ℂ) := by
        apply Complex.ext <;> simp [hzlim_re0, ωs, abs_of_pos hpos]
      have hzseq_fn : zseq = fun k ↦ zs (φ k) := by simp [zseq, hpos]
      rwa [hzseq_fn, ← hzs_eq_I]
    · have hneg : zlim.im < 0 := lt_of_le_of_ne (not_lt.mp hpos) hzlim_im_ne
      have hzs_eq_I : starRingEnd ℂ zlim = Complex.I * (ωs : ℂ) := by
        apply Complex.ext <;> simp [hzlim_re0, ωs, abs_of_neg hneg]
      have hzseq_fn : zseq = fun k ↦ starRingEnd ℂ (zs (φ k)) := by simp [zseq, hpos]
      rw [hzseq_fn, ← hzs_eq_I]
      exact (Complex.continuous_conj.tendsto zlim).comp hφ_tend
  have hzseq_re : ∀ k, 0 < (zseq k).re := fun k ↦ by
    by_cases hpos : 0 < zlim.im <;> simp [zseq, hpos, hzs_re]
  have hzseq_eq : ∀ k, p (u (φ k)) (zseq k) = 0 := fun k ↦ by
    by_cases hpos : 0 < zlim.im
    · simp [zseq, hpos, hzs_eq]
    · simp [zseq, hpos, hp_conj, hzs_eq]
  have hp_Iωs : p τs (Complex.I * (ωs : ℂ)) = 0 := by
    by_cases hpos : 0 < zlim.im
    · rwa [show Complex.I * (ωs : ℂ) = zlim by apply Complex.ext <;> simp [hzlim_re0, ωs,
        abs_of_pos hpos]]
    · have hneg : zlim.im < 0 := lt_of_le_of_ne (not_lt.mp hpos) hzlim_im_ne
      rw [show Complex.I * (ωs : ℂ) = starRingEnd ℂ zlim by
        apply Complex.ext <;> simp [hzlim_re0, ωs, abs_of_neg hneg], hp_conj, hzlim_eq0, map_zero]
  set ts : ℝ := τs / τbar
  set ω₀ : ℝ := τs * ωs
  have hts_pos : 0 < ts := div_pos hτs_pos hτbar
  have hω₀_pos : 0 < ω₀ := mul_pos hτs_pos hωs_pos
  let tseq : ℕ → ℝ := fun k ↦ u (φ k) / τbar
  let wseq : ℕ → ℂ := fun k ↦ (u (φ k) : ℂ) * zseq k
  have hup_pos : ∀ k, 0 < u (φ k) := fun k ↦
    lt_trans (mul_pos hτbar httau₀) (hu_mem (φ k)).1
  have hF0' : wcNormCharF (fun w ↦ Complex.exp (-w)) ts α β (Complex.I * (ω₀ : ℂ)) = 0 := by
    have hmul : (τs : ℂ) * (Complex.I * (ωs : ℂ)) = Complex.I * (ω₀ : ℂ) := by
      dsimp [ω₀]; push_cast; ring
    have h1 := (wcReducedCharExpr_diracDelayMeasure_iff hτbar.ne' hτs_pos
      (Complex.I * (ωs : ℂ))).mp (by simpa only [hp_eq] using hp_Iωs)
    rwa [hmul] at h1
  have ht_tend : Tendsto tseq atTop (𝓝 ts) :=
    (hu_tend.comp hφ_mono.tendsto_atTop).div_const τbar
  have hw_tend : Tendsto wseq atTop (𝓝 (Complex.I * (ω₀ : ℂ))) := by
    have hmul : (τs : ℂ) * (Complex.I * (ωs : ℂ)) = Complex.I * (ω₀ : ℂ) := by
      dsimp [ω₀]; push_cast; ring
    rw [← hmul]
    exact ((Complex.continuous_ofReal.tendsto τs).comp (hu_tend.comp hφ_mono.tendsto_atTop)).mul
      hzseq_tend
  refine dirac_persistent_contradiction hts_pos hω₀_pos hF0' ht_tend
    (fun k ↦ div_lt_div_of_pos_right (hτk_lt k) hτbar) hw_tend
    (fun k ↦ by simp only [wseq, Complex.re_ofReal_mul]; exact mul_pos (hup_pos k) (hzseq_re k))
    fun k ↦ ?_
  exact (wcReducedCharExpr_diracDelayMeasure_iff hτbar.ne' (hup_pos k) (zseq k)).mp
    (by simpa only [hp_eq] using hzseq_eq k)

/-- **Qualitative contrast between Dirac and Weak Gamma kernels on `\mathcal{S} \setminus
\mathcal{R}_Γ`** (`main2.tex` lines 483–485):
1. In the intermediate window `τbar * diracCritDelayMin α β < τ < τbar * weakGammaCritDelayMin α β`
   (which is nonempty by `diracCritDelayMin_lt_weakGammaCritDelayMin`), the Dirac system is already
   unstable while the Weak Gamma system has all characteristic roots in `{z | z.re < 0}`.
2. For all sufficiently large delays `τ > τbar * weakGammaCritDelayMax α β`, the Dirac system
   remains persistently unstable whereas the Weak Gamma system regains stability. -/
theorem thm_dirac_vs_weakGamma_contrast {τbar α β : ℝ} (hτbar : 0 < τbar)
    (hS : inNoDelayStabilityRegion α β) (hnot : ¬ inWeakGammaRegion α β) :
    (τbar * diracCritDelayMin α β < τbar * weakGammaCritDelayMin α β) ∧
      (∀ τ : ℝ, τbar * diracCritDelayMin α β < τ → τ < τbar * weakGammaCritDelayMin α β →
        (∃ z : ℂ, 0 < z.re ∧
          wcReducedCharExpr τbar α β (laplaceTransform (diracDelayMeasure τ) z) z = 0) ∧
        (∀ z : ℂ, wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0 →
          z.re < 0)) ∧
      (∀ τ : ℝ, τbar * weakGammaCritDelayMax α β < τ →
        (∃ z : ℂ, 0 < z.re ∧
          wcReducedCharExpr τbar α β (laplaceTransform (diracDelayMeasure τ) z) z = 0) ∧
        (∀ z : ℂ, wcReducedCharExpr τbar α β (laplaceTransform (weakGammaMeasure τ) z) z = 0 →
          z.re < 0)) := by
  have hnotD : ¬ inDiracRegion α β := fun hD ↦ hnot hD.subset_weakGamma
  have hlt := diracCritDelayMin_lt_weakGammaCritDelayMin hS hnot
  have hwg := thm_weakGamma_stability_below_and_large_delay hτbar hS hnot
  have hD_pos := (diracCritDelayMin_pos_and_root hS hnotD).1
  refine ⟨mul_lt_mul_of_pos_left hlt hτbar, fun τ hgt hlt' ↦ ⟨?_, ?_⟩, fun τ hgt ↦ ⟨?_, ?_⟩⟩
  · exact thm_dirac_persistent_instability hτbar hS hnotD τ hgt
  · have hτ0 : 0 ≤ τ := (mul_pos hτbar hD_pos).le.trans hgt.le
    exact hwg.2.2.1 τ hτ0 hlt'
  · have hτ_gt_D : τbar * diracCritDelayMin α β < τ :=
      (mul_lt_mul_of_pos_left (hlt.trans_le hwg.2.1) hτbar).trans hgt
    exact thm_dirac_persistent_instability hτbar hS hnotD τ hτ_gt_D
  · exact hwg.2.2.2 τ hgt

/-- Strict nesting `\mathcal{R} ⊊ \mathcal{R}_D ⊊ \mathcal{R}_Γ ⊊ \mathcal{S}` and kernel
comparison witnesses at `(0, 1)`, `(-3, -2)`, `(0, 3 / 2)`, `(-5, 0)`, and `(-2, 4)`. -/
theorem kernelComparison_witnesses :
    (inDiracRegion 0 1 ∧ ¬ inDelayIndepRegion 0 1) ∧
    (inWeakGammaRegion (-3) (-2) ∧ ¬ inDiracRegion (-3) (-2) ∧
      inWeakGammaRegion 0 (3 / 2) ∧ ¬ inDiracRegion 0 (3 / 2)) ∧
    (inNoDelayStabilityRegion (-5) 0 ∧ ¬ inWeakGammaRegion (-5) 0 ∧
      diracCritDelayMin (-5) 0 < weakGammaCritDelayMin (-5) 0 ∧
      (∀ τ : ℝ, weakGammaCritDelayMax (-5) 0 < τ →
        (∃ z : ℂ, 0 < z.re ∧
          wcReducedCharExpr 1 (-5) 0 (laplaceTransform (diracDelayMeasure τ) z) z = 0) ∧
        (∀ z : ℂ, wcReducedCharExpr 1 (-5) 0 (laplaceTransform (weakGammaMeasure τ) z) z = 0 →
          z.re < 0))) ∧
    (inNoDelayStabilityRegion (-2) 4 ∧ ¬ inWeakGammaRegion (-2) 4 ∧
      diracCritDelayMin (-2) 4 < weakGammaCritDelayMin (-2) 4 ∧
      (∀ τ : ℝ, weakGammaCritDelayMax (-2) 4 < τ →
        (∃ z : ℂ, 0 < z.re ∧
          wcReducedCharExpr 1 (-2) 4 (laplaceTransform (diracDelayMeasure τ) z) z = 0) ∧
        (∀ z : ℂ, wcReducedCharExpr 1 (-2) 4 (laplaceTransform (weakGammaMeasure τ) z) z = 0 →
          z.re < 0))) := by
  have hw := inWeakGammaRegion_boundary_witness
  have hwg := weakGammaStability_witnesses
  have hD01 : inDiracRegion 0 1 := by
    rw [inDiracRegion_iff, inNoDelayStabilityRegion_iff,
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) ^ 2 / 4 ≤ 1) h]
    norm_num
  have hc5 := thm_dirac_vs_weakGamma_contrast one_pos hwg.2.1.1 hwg.2.1.2.1
  have hc2 := thm_dirac_vs_weakGamma_contrast one_pos hwg.2.2.1 hwg.2.2.2.1
  refine ⟨⟨hD01, by rw [inDelayIndepRegion_iff]; norm_num⟩,
    ⟨hw.1, fun h ↦ hw.2.1 (by
      rw [inDiracRegion_iff] at h
      have h2 := (ite_eq_right_iff.mpr fun hle ↦ absurd hle (by norm_num)).mp h.2
      norm_num at h2),
     hw.2.2.1, fun h ↦ hw.2.2.2 (by
      rw [inDiracRegion_iff] at h
      have h2 := (ite_eq_left_iff.mpr fun hne ↦ absurd (by norm_num : (0 : ℝ) ^ 2 / 4 ≤ 3 / 2)
        hne).mp h.2
      norm_num at h2)⟩,
    ⟨hwg.2.1.1, hwg.2.1.2.1, by simpa using hc5.1, by simpa using hc5.2.2⟩,
    ⟨hwg.2.2.1, hwg.2.2.2.1, by simpa using hc2.1, by simpa using hc2.2.2⟩⟩

end Papers.arxiv_2307_06628
