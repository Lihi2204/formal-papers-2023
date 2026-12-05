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

public import Papers.arxiv_2307_06628.NoDelayAndGeneral
public import Papers.arxiv_2307_06628.WeakGammaAnalysis

/-!
# Errata Counterexamples for Kaslik–Kökövics–Rădulescu (`arXiv:2307.06628`)

Compiling genuine-carrier counterexamples under standard Lean axioms witnessing all errata in
`main2.tex`: `erratum_app1_u1_u3_formula` (L752),
`erratum_app1_cases_BC_range` (L764–774), `erratum_app1_case2_missing_square_and_four_roots`
(L813, L800), `erratum_laplace_matrix_omits_inv_taubar` (L130), `erratum_saddleNode_line_sign`
(L275), `erratum_weakGamma_case1_transversality_factor` (L471), and
`erratum_minor_wang_table3_caption` (L565, L692, L444).
-/

public section

namespace Papers.arxiv_2307_06628

open Complex MeasureTheory

private lemma sqrt_twentyFive : Real.sqrt 25 = 5 := by
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_hundred : Real.sqrt 100 = 10 := by
  rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma omegaMax_25 : weakGammaOmegaMax 25 = 2 := by
  rw [weakGammaOmegaMax_def, sqrt_twentyFive, show (5 - 1 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma omegaMax_100 : weakGammaOmegaMax 100 = 3 := by
  rw [weakGammaOmegaMax_def, sqrt_hundred, show (10 - 1 : ℝ) = 3 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- **Erratum (Appendix 1, `main2.tex` line 752)**: at `β = 25`, `weakGammaOmegaMax 25 = 2`,
the printed `u3_print` exceeds `ω_max = 2`, and `u1_print` neither solves
`u⁴ + (2 - √25) u² + 1 = 0` nor gives `weakGammaF 25 u1_print = -2√25`, whereas `weakGammaU1 25`
and `weakGammaU3 25` lie in `(0, 2)` and satisfy `weakGammaG 25 u = 0` and
`weakGammaF 25 u = -10`. -/
theorem erratum_app1_u1_u3_formula :
    let u1_print : ℝ := (-1 + Real.sqrt 25 - Real.sqrt (-4 * Real.sqrt 25 + 25)) / Real.sqrt 2
    let u3_print : ℝ := (-1 + Real.sqrt 25 + Real.sqrt (-4 * Real.sqrt 25 + 25)) / Real.sqrt 2
    weakGammaOmegaMax 25 = 2 ∧
      weakGammaOmegaMax 25 < u3_print ∧
      u1_print ^ 4 + (2 - Real.sqrt 25) * u1_print ^ 2 + 1 ≠ 0 ∧
      weakGammaF 25 u1_print ≠ -2 * Real.sqrt 25 ∧
      0 < weakGammaU1 25 ∧ weakGammaU3 25 < 2 ∧
      weakGammaG 25 (weakGammaU1 25) = 0 ∧ weakGammaG 25 (weakGammaU3 25) = 0 ∧
      weakGammaF 25 (weakGammaU1 25) = -10 ∧ weakGammaF 25 (weakGammaU3 25) = -10 := by
  intro u1_print u3_print
  have hmax : weakGammaOmegaMax 25 = 2 := omegaMax_25
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs5_gt2 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hu3_gt2 : weakGammaOmegaMax 25 < u3_print := by
    rw [hmax]; dsimp only [u3_print]; rw [sqrt_twentyFive, show (-4 * 5 + 25 : ℝ) = 5 by norm_num]
    exact (lt_div_iff₀ hs2_pos).mpr (by nlinarith [Real.sqrt_nonneg 2])
  have hu1_pos : 0 < u1_print := by
    dsimp only [u1_print]; rw [sqrt_twentyFive, show (-4 * 5 + 25 : ℝ) = 5 by norm_num]
    have hs5_lt4 : Real.sqrt 5 < 4 := by nlinarith [Real.sqrt_nonneg 5]
    exact div_pos (by linarith) hs2_pos
  have hu1_le_max : u1_print ≤ weakGammaOmegaMax 25 := by
    rw [hmax]; dsimp only [u1_print]; rw [sqrt_twentyFive, show (-4 * 5 + 25 : ℝ) = 5 by norm_num]
    exact (div_le_iff₀ hs2_pos).mpr (by linarith)
  have hpoly : u1_print ^ 4 + (2 - Real.sqrt 25) * u1_print ^ 2 + 1 ≠ 0 := by
    have hu1_sq : u1_print ^ 2 = (21 - 8 * Real.sqrt 5) / 2 := by
      dsimp only [u1_print]
      rw [sqrt_twentyFive, show (-4 * 5 + 25 : ℝ) = 5 by norm_num, div_pow, hs2_sq]
      linear_combination hs5_sq / 2
    have hval : u1_print ^ 4 + (2 - Real.sqrt 25) * u1_print ^ 2 + 1 =
        (639 - 288 * Real.sqrt 5) / 4 := by
      rw [sqrt_twentyFive, show u1_print ^ 4 = (u1_print ^ 2) ^ 2 by ring, hu1_sq]
      linear_combination 16 * hs5_sq
    have hneg : 639 - 288 * Real.sqrt 5 < 0 := by
      have hsq : (639 : ℝ) ^ 2 < (288 * Real.sqrt 5) ^ 2 := by rw [mul_pow, hs5_sq]; norm_num
      nlinarith [Real.sqrt_nonneg 5]
    rw [hval]; linarith
  have hf_ne : weakGammaF 25 u1_print ≠ -2 * Real.sqrt 25 := by
    intro heq
    have hf4 := weakGammaF_eq_four_sq (by norm_num : (1 : ℝ) < 25) hu1_pos.le hu1_le_max
    have hg0 : weakGammaG 25 u1_print = 0 := by nlinarith
    rw [weakGammaG_def] at hg0
    have hrad_nn : 0 ≤ -1 + Real.sqrt 25 / (1 + u1_print ^ 2) := by
      rw [hmax] at hu1_le_max; rw [sqrt_twentyFive]
      linarith [(one_le_div (by positivity : (0 : ℝ) < 1 + u1_print ^ 2)).mpr
        (by nlinarith : (1 : ℝ) + u1_print ^ 2 ≤ 5)]
    have h1 : u1_print * Real.sqrt (-1 + Real.sqrt 25 / (1 + u1_print ^ 2)) = 1 := by linarith
    have hsq1 : u1_print ^ 2 * (-1 + Real.sqrt 25 / (1 + u1_print ^ 2)) = 1 := by
      have h2 := congrArg (· ^ 2) h1
      rwa [mul_pow, Real.sq_sqrt hrad_nn, one_pow] at h2
    have h3 := congrArg (· * (1 + u1_print ^ 2)) hsq1
    field_simp at h3
    exact hpoly (by linarith)
  obtain ⟨hu1, _, _, hu3, _, hg1, hg3, hf1, hf3⟩ :=
    weakGammaU1_u3_props (by norm_num : (16 : ℝ) ≤ 25)
  rw [hmax] at hu3; rw [sqrt_twentyFive] at hf1 hf3
  refine ⟨hmax, hu3_gt2, hpoly, hf_ne, hu1, hu3, hg1, hg3, ?_, ?_⟩ <;> linarith

private lemma case1_pink_witness {α β bmax : ℝ} (hβ : 16 < β) (hmax : weakGammaOmegaMax β = bmax)
    (hα₁ : -2 * Real.sqrt β < α)
    (hα₂ : α < min (4 - 2 * Real.sqrt β)
      (2 * (8 - 8 * Real.sqrt (Real.sqrt β) + Real.sqrt β))) :
    0 < weakGammaOmegaMinus α β ∧ weakGammaOmegaMinus α β < weakGammaVMinus α β ∧
      weakGammaVMinus α β < weakGammaVPlus α β ∧
      weakGammaVPlus α β < weakGammaOmegaPlus α β ∧
      weakGammaOmegaPlus α β < bmax ∧
      weakGammaF β (weakGammaOmegaMinus α β) = α ∧
      weakGammaF β (weakGammaVMinus α β) = α ∧
      weakGammaF β (weakGammaVPlus α β) = α ∧
      weakGammaF β (weakGammaOmegaPlus α β) = α := by
  obtain ⟨hm, hmu1, huvm, hvmu2, huvp, hvpu3, hu3p, hp, hiff⟩ :=
    weakGammaCase1_pink_roots hβ hα₁ hα₂
  have hm_vm := hmu1.trans huvm; have hvm_vp := hvmu2.trans huvp; have hvp_p := hvpu3.trans hu3p
  exact ⟨hm, hm_vm, hvm_vp, hvp_p, hmax ▸ hp,
    (hiff _ ⟨hm.le, (hm_vm.trans (hvm_vp.trans (hvp_p.trans hp))).le⟩).mpr (Or.inl rfl),
    (hiff _ ⟨(hm.trans hm_vm).le, (hvm_vp.trans (hvp_p.trans hp)).le⟩).mpr (Or.inr (Or.inl rfl)),
    (hiff _ ⟨(hm.trans (hm_vm.trans hvm_vp)).le, (hvp_p.trans hp).le⟩).mpr
      (Or.inr (Or.inr (Or.inl rfl))),
    (hiff _ ⟨(hm.trans (hm_vm.trans (hvm_vp.trans hvp_p))).le, hp.le⟩).mpr
      (Or.inr (Or.inr (Or.inr rfl)))⟩

/-- **Erratum (Appendix 1, `main2.tex` lines 764–774)**: for all `β > 16`, the printed Cases B
and C interval `0 < α < 4 - 2√β` is empty. At `β = 25` (`16 < 25 < 81`), `(-8, 25)` satisfies
`inNoDelayStabilityRegion`, `(-8)² / 4 < 25`, and `-2√25 < -8 < 4 - 2√25` with two roots in
`(0, 2)` (`weakGammaCase1_gray_roots`), while `(-99 / 10, 25)` yields four distinct roots in
`(0, 2)` via `weakGammaCase1_pink_roots` (and `(-18, 100)` witnesses Case C with four roots). -/
theorem erratum_app1_cases_BC_range :
    (∀ β : ℝ, 16 < β → ¬ ∃ α : ℝ, 0 < α ∧ α < 4 - 2 * Real.sqrt β) ∧
      (inNoDelayStabilityRegion (-8) 25 ∧ (-8 : ℝ) ^ 2 / 4 < 25 ∧
        (-2 * Real.sqrt 25 < (-8 : ℝ) ∧ (-8 : ℝ) < 4 - 2 * Real.sqrt 25) ∧
        0 < weakGammaOmegaMinus (-8) 25 ∧
        weakGammaOmegaMinus (-8) 25 < weakGammaOmegaPlus (-8) 25 ∧
        weakGammaOmegaPlus (-8) 25 < 2 ∧ weakGammaF 25 (weakGammaOmegaMinus (-8) 25) = -8 ∧
        weakGammaF 25 (weakGammaOmegaPlus (-8) 25) = -8) ∧
      (inNoDelayStabilityRegion (-99 / 10) 25 ∧ (-99 / 10 : ℝ) ^ 2 / 4 < 25 ∧
        (-2 * Real.sqrt 25 < (-99 / 10 : ℝ) ∧ (-99 / 10 : ℝ) < 4 - 2 * Real.sqrt 25) ∧
        0 < weakGammaOmegaMinus (-99 / 10) 25 ∧
        weakGammaOmegaMinus (-99 / 10) 25 < weakGammaVMinus (-99 / 10) 25 ∧
        weakGammaVMinus (-99 / 10) 25 < weakGammaVPlus (-99 / 10) 25 ∧
        weakGammaVPlus (-99 / 10) 25 < weakGammaOmegaPlus (-99 / 10) 25 ∧
        weakGammaOmegaPlus (-99 / 10) 25 < 2 ∧
        weakGammaF 25 (weakGammaOmegaMinus (-99 / 10) 25) = -99 / 10 ∧
        weakGammaF 25 (weakGammaVMinus (-99 / 10) 25) = -99 / 10 ∧
        weakGammaF 25 (weakGammaVPlus (-99 / 10) 25) = -99 / 10 ∧
        weakGammaF 25 (weakGammaOmegaPlus (-99 / 10) 25) = -99 / 10) ∧
      (inNoDelayStabilityRegion (-18) 100 ∧ (-18 : ℝ) ^ 2 / 4 < 100 ∧
        (-2 * Real.sqrt 100 < (-18 : ℝ) ∧ (-18 : ℝ) < 4 - 2 * Real.sqrt 100) ∧
        0 < weakGammaOmegaMinus (-18) 100 ∧
        weakGammaOmegaMinus (-18) 100 < weakGammaVMinus (-18) 100 ∧
        weakGammaVMinus (-18) 100 < weakGammaVPlus (-18) 100 ∧
        weakGammaVPlus (-18) 100 < weakGammaOmegaPlus (-18) 100 ∧
        weakGammaOmegaPlus (-18) 100 < 3 ∧
        weakGammaF 100 (weakGammaOmegaMinus (-18) 100) = -18 ∧
        weakGammaF 100 (weakGammaVMinus (-18) 100) = -18 ∧
        weakGammaF 100 (weakGammaVPlus (-18) 100) = -18 ∧
        weakGammaF 100 (weakGammaOmegaPlus (-18) 100) = -18) := by
  have hempty : ∀ β : ℝ, 16 < β → ¬ ∃ α : ℝ, 0 < α ∧ α < 4 - 2 * Real.sqrt β := by
    rintro β hβ ⟨α, h0, hlt⟩
    nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ β), Real.sqrt_nonneg β]
  have hs5_sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hgray_lo : 2 * (8 - 8 * Real.sqrt (Real.sqrt 25) + Real.sqrt 25) < -8 := by
    rw [sqrt_twentyFive]; nlinarith [Real.sqrt_nonneg 5]
  obtain ⟨hm8, hm8u, hu8p, hp8, hiff8⟩ := weakGammaCase1_gray_roots
    (by norm_num : (1 : ℝ) < 25) hgray_lo (by rw [sqrt_twentyFive]; norm_num)
  have hpink_hi : (-99 / 10 : ℝ) <
      min (4 - 2 * Real.sqrt 25) (2 * (8 - 8 * Real.sqrt (Real.sqrt 25) + Real.sqrt 25)) := by
    rw [sqrt_twentyFive]; exact lt_min (by norm_num) (by nlinarith [Real.sqrt_nonneg 5])
  have hpink100_hi : (-18 : ℝ) <
      min (4 - 2 * Real.sqrt 100) (2 * (8 - 8 * Real.sqrt (Real.sqrt 100) + Real.sqrt 100)) := by
    rw [sqrt_hundred]
    exact lt_min (by norm_num)
      (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10), Real.sqrt_nonneg 10])
  refine ⟨hempty,
    ⟨inNoDelayStabilityRegion_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num,
      ⟨by rw [sqrt_twentyFive]; norm_num, by rw [sqrt_twentyFive]; norm_num⟩,
      hm8, hm8u.trans hu8p, omegaMax_25 ▸ hp8,
      (hiff8 _ ⟨hm8.le, ((hm8u.trans hu8p).trans hp8).le⟩).mpr (Or.inl rfl),
      (hiff8 _ ⟨(hm8.trans (hm8u.trans hu8p)).le, hp8.le⟩).mpr (Or.inr rfl)⟩,
    ⟨inNoDelayStabilityRegion_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num,
      ⟨by rw [sqrt_twentyFive]; norm_num, by rw [sqrt_twentyFive]; norm_num⟩,
      case1_pink_witness (by norm_num : (16 : ℝ) < 25) omegaMax_25
        (by rw [sqrt_twentyFive]; norm_num) hpink_hi⟩,
    ⟨inNoDelayStabilityRegion_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num,
      ⟨by rw [sqrt_hundred]; norm_num, by rw [sqrt_hundred]; norm_num⟩,
      case1_pink_witness (by norm_num : (16 : ℝ) < 100) omegaMax_100
        (by rw [sqrt_hundred]; norm_num) hpink100_hi⟩⟩

private lemma wcQ_weakGamma_case2 {ω : ℝ} (hω : 0 < ω) :
    wcQ (normLaplaceTransform (weakGammaMeasure 1) 1) (ω ^ 2) (Complex.I * (ω : ℂ)) =
      (-(((ω ^ 2 + 1) / ω) ^ 2 : ℝ) : ℂ) := by
  have hre : (-1 : ℝ) < (Complex.I * (ω : ℂ)).re := by simp
  rw [wcQ_apply, normLaplaceTransform_weakGammaMeasure one_pos hre]
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have h1c : 1 + Complex.I * (ω : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hratio : (Complex.I * (ω : ℂ) + ((ω ^ 2 : ℝ) : ℂ)) /
      (((ω ^ 2 : ℝ) : ℂ) * (1 + Complex.I * (ω : ℂ))⁻¹) =
      Complex.I * (((ω ^ 2 + 1) / ω : ℝ) : ℂ) := by
    push_cast; field_simp [hωc, h1c]
    ring_nf; simp only [Complex.I_sq]; ring
  rw [hratio, mul_pow, Complex.I_sq]; push_cast; ring

private lemma wcNormCharF_weakGamma_neg12_35 {ω : ℝ} (hω : 0 < ω) :
    wcNormCharF (normLaplaceTransform (weakGammaMeasure 1) 1) (ω ^ 2) (-12) 35
        (Complex.I * (ω : ℂ)) =
      ((((ω ^ 2 + 1) / ω) ^ 2 - 7 : ℝ) : ℂ) * ((((ω ^ 2 + 1) / ω) ^ 2 - 5 : ℝ) : ℂ) := by
  rw [wcNormCharF_apply, wcQ_weakGamma_case2 hω]
  set r : ℝ := ((ω ^ 2 + 1) / ω) ^ 2
  rw [show ((-12 : ℝ) : ℂ) = -(12 : ℂ) by norm_num, show ((35 : ℝ) : ℂ) = (35 : ℂ) by norm_num,
    show ((r - 7 : ℝ) : ℂ) = (r : ℂ) - 7 by push_cast; ring,
    show ((r - 5 : ℝ) : ℂ) = (r : ℂ) - 5 by push_cast; ring]
  ring

private lemma reducedChar_of_normChar_weakGamma {α β ω : ℝ} (hω : 0 < ω)
    (hF : wcNormCharF (normLaplaceTransform (weakGammaMeasure 1) 1) (ω ^ 2) α β
      (Complex.I * (ω : ℂ)) = 0) :
    wcReducedCharExpr 1 α β
      (laplaceTransform (weakGammaMeasure (ω ^ 2)) (Complex.I * (ω : ℂ) / ((ω ^ 2 : ℝ) : ℂ)))
      (Complex.I * (ω : ℂ) / ((ω ^ 2 : ℝ) : ℂ)) = 0 := by
  set ttau : ℝ := ω ^ 2
  have httau : 0 < ttau := sq_pos_of_pos hω
  have hre : (-1 : ℝ) < (Complex.I * (ω : ℂ)).re := by simp
  have hH_eq : normLaplaceTransform (weakGammaMeasure ttau) ttau (Complex.I * (ω : ℂ)) =
      normLaplaceTransform (weakGammaMeasure 1) 1 (Complex.I * (ω : ℂ)) := by
    rw [normLaplaceTransform_weakGammaMeasure httau hre,
      normLaplaceTransform_weakGammaMeasure one_pos hre]
  have hH_ne : normLaplaceTransform (weakGammaMeasure ttau) ttau (Complex.I * (ω : ℂ)) ≠ 0 := by
    rw [normLaplaceTransform_weakGammaMeasure httau hre]
    exact inv_ne_zero fun h0 ↦ by have := congrArg Complex.re h0; simp at this
  have hF' : wcNormCharF (normLaplaceTransform (weakGammaMeasure ttau) ttau) (ttau / 1) α β
      (Complex.I * (ω : ℂ)) = 0 := by
    simpa [wcNormCharF_apply, wcQ_apply, hH_eq, div_one] using hF
  exact (wcNormCharF_eq_zero_iff_wcReducedCharExpr one_ne_zero httau.ne' hH_ne).mp hF'

/-- **Erratum (Appendix 1, `main2.tex` lines 813 and 800)**: at `(α, β) = (-12, 35)` in Case 2
(`inNoDelayStabilityRegion (-12) 35`, `β < α² / 4`, `α < -8`, `-16 - 4α < β`, `1 + α + β > 0`),
`A₁ = 14`, `A₂ = 10`. Any `ω > 0` solving the printed unsquared equation `ω / (ω² + 1) = 2 / A₁`
(which is satisfiable) fails to annihilate `wcNormCharF`, whereas all four roots
`0 < ω₁m < ω₂m < 1 < ω₂p < ω₁p` from `weakGammaCase2_four_roots` yield four distinct positive
delays `ttau = ω²` where both `wcNormCharF` and `wcReducedCharExpr` vanish, refuting Figure 13's
caption asserting two critical delays. -/
theorem erratum_app1_case2_missing_square_and_four_roots :
    let A₁ : ℝ := |(-12 : ℝ) - Real.sqrt ((-12) ^ 2 - 4 * 35)|
    let A₂ : ℝ := |(-12 : ℝ) + Real.sqrt ((-12) ^ 2 - 4 * 35)|
    let ω₁m : ℝ := weakGammaCyanMinus A₁
    let ω₂m : ℝ := weakGammaCyanMinus A₂
    let ω₂p : ℝ := weakGammaCyanPlus A₂
    let ω₁p : ℝ := weakGammaCyanPlus A₁
    inNoDelayStabilityRegion (-12) 35 ∧ (35 : ℝ) < (-12 : ℝ) ^ 2 / 4 ∧
      (-12 : ℝ) < -8 ∧ -16 - 4 * (-12 : ℝ) < 35 ∧ (0 : ℝ) < 1 + (-12 : ℝ) + 35 ∧
      A₁ = 14 ∧ A₂ = 10 ∧
      (∃ ω : ℝ, 0 < ω ∧ ω / (ω ^ 2 + 1) = 2 / A₁) ∧
      (∀ ω : ℝ, 0 < ω → ω / (ω ^ 2 + 1) = 2 / A₁ →
        wcNormCharF (normLaplaceTransform (weakGammaMeasure 1) 1) (ω ^ 2) (-12) 35
          (Complex.I * (ω : ℂ)) ≠ 0) ∧
      (0 < ω₁m ∧ ω₁m < ω₂m ∧ ω₂m < 1 ∧ 1 < ω₂p ∧ ω₂p < ω₁p) ∧
      (0 < ω₁m ^ 2 ∧ ω₁m ^ 2 < ω₂m ^ 2 ∧ ω₂m ^ 2 < 1 ∧ 1 < ω₂p ^ 2 ∧ ω₂p ^ 2 < ω₁p ^ 2) ∧
      ∀ ω ∈ ({ω₁m, ω₂m, ω₂p, ω₁p} : Set ℝ),
        let ttau : ℝ := ω ^ 2
        wcNormCharF (normLaplaceTransform (weakGammaMeasure 1) 1) ttau (-12) 35
            (Complex.I * (ω : ℂ)) = 0 ∧
          wcReducedCharExpr 1 (-12) 35
            (laplaceTransform (weakGammaMeasure ttau) (Complex.I * (ω : ℂ) / (ttau : ℂ)))
            (Complex.I * (ω : ℂ) / (ttau : ℂ)) = 0 := by
  intro A₁ A₂ ω₁m ω₂m ω₂p ω₁p
  have hrad : Real.sqrt ((-12 : ℝ) ^ 2 - 4 * 35) = 2 := by
    rw [show (-12 : ℝ) ^ 2 - 4 * 35 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hA₁ : A₁ = 14 := by dsimp only [A₁]; rw [hrad]; norm_num
  have hA₂ : A₂ = 10 := by dsimp only [A₂]; rw [hrad]; norm_num
  have hex : ∃ ω : ℝ, 0 < ω ∧ ω / (ω ^ 2 + 1) = 2 / A₁ := by
    have h45 : Real.sqrt 45 ^ 2 = 45 := Real.sq_sqrt (by norm_num)
    have hpos2 : 0 < 7 - Real.sqrt 45 := by
      have : Real.sqrt 45 < 7 := by nlinarith [Real.sqrt_nonneg 45]
      linarith
    refine ⟨(7 - Real.sqrt 45) / 2, half_pos hpos2, ?_⟩
    have hquad : ((7 - Real.sqrt 45) / 2) ^ 2 + 1 = 7 * ((7 - Real.sqrt 45) / 2) := by
      linear_combination h45 / 4
    rw [hquad, hA₁]; field_simp [hpos2.ne']; norm_num
  have hprint_ne : ∀ ω : ℝ, 0 < ω → ω / (ω ^ 2 + 1) = 2 / A₁ →
      wcNormCharF (normLaplaceTransform (weakGammaMeasure 1) 1) (ω ^ 2) (-12) 35
        (Complex.I * (ω : ℂ)) ≠ 0 := by
    intro ω hω heq h0
    rw [hA₁] at heq
    have hinv : (ω ^ 2 + 1) / ω = 7 := by
      have hden : ω ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hω.ne'] at heq ⊢; linarith
    rw [wcNormCharF_weakGamma_neg12_35 hω, hinv] at h0; norm_num at h0
  obtain ⟨_, _, h1m, h12m, h2m1, h12p, h21p, hsq1m, hsq1p, hsq2m, hsq2p⟩ :=
    weakGammaCase2_four_roots (by norm_num : (-12 : ℝ) < -8)
      (by norm_num : -16 - 4 * (-12 : ℝ) < 35) (by norm_num)
  have hω2m_pos := h1m.trans h12m
  have hω2p_pos := zero_lt_one.trans h12p
  have hω1p_pos := zero_lt_one.trans (h12p.trans h21p)
  have hnorm_of_sq : ∀ {ω A : ℝ}, 0 < ω → (A = 14 ∨ A = 10) →
      (ω / (ω ^ 2 + 1)) ^ 2 = 2 / A →
      wcNormCharF (normLaplaceTransform (weakGammaMeasure 1) 1) (ω ^ 2) (-12) 35
        (Complex.I * (ω : ℂ)) = 0 := by
    intro ω A hω hA hsq
    have hinv : ((ω ^ 2 + 1) / ω) ^ 2 = A / 2 := by
      have hden : ω ^ 2 + 1 ≠ 0 := by positivity
      rw [div_pow] at hsq ⊢
      rcases hA with rfl | rfl <;> field_simp [hω.ne'] at hsq ⊢ <;> linarith
    rw [wcNormCharF_weakGamma_neg12_35 hω, hinv]
    rcases hA with rfl | rfl <;> norm_num
  refine ⟨inNoDelayStabilityRegion_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, hA₁, hA₂, hex, hprint_ne,
    ⟨h1m, h12m, h2m1, h12p, h21p⟩,
    ⟨sq_pos_of_pos h1m, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩, ?_⟩
  rintro ω (rfl | rfl | rfl | rfl)
  · have hF := hnorm_of_sq h1m (Or.inl rfl) (hA₁ ▸ hsq1m)
    exact ⟨hF, reducedChar_of_normChar_weakGamma h1m hF⟩
  · have hF := hnorm_of_sq hω2m_pos (Or.inr rfl) (hA₂ ▸ hsq2m)
    exact ⟨hF, reducedChar_of_normChar_weakGamma hω2m_pos hF⟩
  · have hF := hnorm_of_sq hω2p_pos (Or.inr rfl) (hA₂ ▸ hsq2p)
    exact ⟨hF, reducedChar_of_normChar_weakGamma hω2p_pos hF⟩
  · have hF := hnorm_of_sq hω1p_pos (Or.inl rfl) (hA₁ ▸ hsq1p)
    exact ⟨hF, reducedChar_of_normChar_weakGamma hω1p_pos hF⟩

/-- **Erratum (`main2.tex` line 130, `\eqref{sys.laplace.matrix}`)**: the matrix form omits
`1 / τbar` in front of `H(z) C_Φ`, disagreeing with the linearized system at `τbar = 15`. -/
theorem erratum_laplace_matrix_omits_inv_taubar :
    let C : Matrix (Fin 4) (Fin 4) ℝ := schemeAMatrix (-2) 1 (-2) 1 1 1
    let φ : Fin 4 → ℝ := fun _ ↦ 1 / 4
    wcCharMatrix 15 C φ 1 0 0 1 ≠
      ((0 + (15⁻¹ : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (1 : ℂ) • (Matrix.diagonal φ * C).map (algebraMap ℝ ℂ)) 0 1 := by
  intro C φ h
  have hr := congrArg Complex.re h
  have hC01 : C 0 1 = -2 := rfl
  have hdiag : (Matrix.diagonal φ * C) 0 1 = -1 / 2 := by
    rw [Matrix.diagonal_mul, hC01]; dsimp only [φ]; norm_num
  simp only [wcCharMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, smul_eq_mul, Complex.coe_algebraMap, hdiag] at hr
  norm_num at hr

/-- **Erratum (`main2.tex` line 275)**: the saddle-node line is `β = α - 1`, not `β = 1 - α`:
at `(α, β) = (3, -2)` (`β = 1 - α`), `z = 0` is not a root, whereas at `(α, β) = (3, 2)`
(`β = α - 1`), `z = 0` is a root. -/
theorem erratum_saddleNode_line_sign :
    wcNormCharF (normLaplaceTransform (weakGammaMeasure 1) 1) 1 3 (-2) 0 ≠ 0 ∧
      wcNormCharF (normLaplaceTransform (weakGammaMeasure 1) 1) 1 3 2 0 = 0 := by
  have hprob : IsProbabilityMeasure (weakGammaMeasure 1) :=
    (isDelayKernel_iff.mp (isDelayKernel_weakGammaMeasure one_pos)).1
  constructor
  · intro h
    have hr := congrArg Complex.re h
    simp [wcNormCharF_apply, wcQ_apply] at hr
    norm_num at hr
  · simp [wcNormCharF_apply, wcQ_apply]; norm_num

/-- **Erratum (`main2.tex` line 471)**: in Case 1 for the weak Gamma kernel, the printed RHS
for `Re(dz / dτ̃)` drops the positive prefactor `ω² / (τ̃ ‖G‖²)`. At `β = 4`, `ω = 1 / 2`,
`α = weakGammaF 4 (1 / 2)`, and `τ̃ = (1 / 2) / √(3 / 5)` (a genuine Case 1 Hopf point),
`Re(dz / dτ̃)` differs from the printed RHS and equals `(ω² / (τ̃ ‖G‖²))` times it. -/
theorem erratum_weakGamma_case1_transversality_factor :
    let β : ℝ := 4
    let ω : ℝ := 1 / 2
    let α : ℝ := weakGammaF β ω
    let ttau : ℝ := ω / Real.sqrt (Real.sqrt β / (ω ^ 2 + 1) - 1)
    let G : ℂ := 1 + (Complex.I * (ω : ℂ) + (ttau : ℂ)) / (1 + Complex.I * (ω : ℂ))
    let dzdtau : ℂ := (Complex.I * (ω : ℂ)) / ((ttau : ℂ) * G)
    let printedRHS : ℝ :=
      (1 / (ω ^ 2 + 1)) * (1 - ω / Real.sqrt (Real.sqrt β / (ω ^ 2 + 1) - 1))
    inNoDelayStabilityRegion α β ∧ α ^ 2 / 4 < β ∧
      wcNormCharF (normLaplaceTransform (weakGammaMeasure 1) 1) ttau α β
        (Complex.I * (ω : ℂ)) = 0 ∧
      dzdtau.re ≠ printedRHS ∧
      dzdtau.re = (ω ^ 2 / (ttau * ‖G‖ ^ 2)) * printedRHS := by
  intro β ω α ttau G dzdtau printedRHS
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set s : ℝ := Real.sqrt (3 / 5)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hs_bounds : (7 : ℝ) / 10 < s ∧ s < 4 / 5 := ⟨by nlinarith [hs_sq], by nlinarith [hs_sq]⟩
  have hrad : Real.sqrt 4 / ((1 / 2 : ℝ) ^ 2 + 1) - 1 = 3 / 5 := by rw [hs4]; norm_num
  have hα_val : α = 3 / 5 - 4 * s := by
    dsimp only [α, β, ω]; rw [weakGammaF_def, hs4]
    rw [show (-1 + 2 / (1 + (1 / 2 : ℝ) ^ 2) : ℝ) = 3 / 5 by norm_num]
    change -(2 * (-2 + 4 / (1 + (1 / 2) ^ 2)) + 4 * (-1 + (1 / 2) ^ 2 + 2 * (1 / 2) * s)) = _
    ring
  have httau_eq : ttau = (1 / 2) / s := by dsimp only [ttau, β, ω]; rw [hrad]
  have httau_pos : 0 < ttau := by rw [httau_eq]; positivity
  have httau_bounds : (1 : ℝ) / 2 < ttau ∧ ttau < 1 := by
    rw [httau_eq]
    exact ⟨(lt_div_iff₀ hs_pos).mpr (by linarith [hs_bounds.2]),
      (div_lt_one hs_pos).mpr (by linarith [hs_bounds.1])⟩
  have hreg : inNoDelayStabilityRegion α β := by
    rw [inNoDelayStabilityRegion_iff, hα_val]; dsimp only [β]
    exact ⟨by linarith [hs_bounds.1], by linarith [hs_bounds.2],
      by nlinarith [hs_bounds.1, hs_bounds.2]⟩
  have hcase1 : α ^ 2 / 4 < β := by
    rw [hα_val]; dsimp only [β]; nlinarith [hs_bounds.1, hs_bounds.2]
  have hchar0 : wcNormCharF (normLaplaceTransform (weakGammaMeasure 1) 1) ttau α β
      (Complex.I * (ω : ℂ)) = 0 := by
    have hre : (-1 : ℝ) < (Complex.I * (ω : ℂ)).re := by simp
    rw [wcNormCharF_apply, wcQ_apply, normLaplaceTransform_weakGammaMeasure one_pos hre]
    have hQ : ((Complex.I * (ω : ℂ) + (ttau : ℂ)) /
        ((ttau : ℂ) * (1 + Complex.I * (ω : ℂ))⁻¹)) ^ 2 =
        ((((1 - s / 2 : ℝ) : ℂ) + Complex.I * ((s + 1 / 2 : ℝ) : ℂ))) ^ 2 := by
      dsimp only [ω]; rw [httau_eq]
      have h1c : 1 + Complex.I * ((1 / 2 : ℝ) : ℂ) ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this
      have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hlin : (Complex.I * (s : ℂ) + 1) * (2 + Complex.I) =
          (2 - (s : ℂ)) + Complex.I * (2 * (s : ℂ) + 1) := by
        linear_combination (s : ℂ) * Complex.I_sq
      push_cast; field_simp [h1c, hs_c]; rw [← mul_pow, hlin]
    rw [hQ]
    set Q : ℂ := (((1 - s / 2 : ℝ) : ℂ) + Complex.I * ((s + 1 / 2 : ℝ) : ℂ)) ^ 2
    have hs_four : s ^ 4 = 9 / 25 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq]; norm_num
    have hQre : 2 * Q.re = α := by rw [hα_val]; simp [Q, sq]; linarith [hs_sq]
    have hQnorm : Q.re ^ 2 + Q.im ^ 2 = β := by
      dsimp only [β]; simp [Q, sq]; linarith [hs_sq, hs_four]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, sq, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re]
      dsimp only [β] at hQnorm; linear_combination -hQnorm + Q.re * hQre
    · simp only [Complex.sub_im, Complex.add_im, sq, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_im]
      linear_combination Q.im * hQre
  have hG_re_im : G.re = 1 + (ω ^ 2 + ttau) / (1 + ω ^ 2) ∧
      G.im = ω * (1 - ttau) / (1 + ω ^ 2) := by
    dsimp only [G]
    have hden : Complex.normSq (1 + Complex.I * (ω : ℂ)) = 1 + ω ^ 2 := by
      simp [Complex.normSq_apply]; ring
    constructor
    · rw [Complex.add_re, Complex.one_re, Complex.div_re, hden]; simp; ring
    · rw [Complex.add_im, Complex.one_im, Complex.div_im, hden]; simp; ring
  have hGre : 1 < G.re := by
    rw [hG_re_im.1]; linarith [show 0 < (ω ^ 2 + ttau) / (1 + ω ^ 2) by positivity]
  have hnorm_gt1 : 1 < ‖G‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [hGre, sq_nonneg G.im]
  have hdz_re : dzdtau.re = (ω ^ 2 / (ttau * ‖G‖ ^ 2)) * printedRHS := by
    dsimp only [dzdtau]
    rw [Complex.div_re, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
      show printedRHS = (1 / (ω ^ 2 + 1)) * (1 - ttau) from rfl]
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.mul_im, zero_mul, mul_zero, sub_self, sub_zero, zero_div, one_mul, zero_add,
      add_zero, hG_re_im.2]
    field_simp [httau_pos.ne']; ring
  have hne : dzdtau.re ≠ printedRHS := by
    rw [hdz_re]
    have hRHS_pos : 0 < printedRHS := by
      dsimp only [printedRHS]; rw [hrad]
      exact mul_pos (by dsimp only [ω]; norm_num) (by linarith [httau_eq, httau_bounds.2])
    have hden_gt : ω ^ 2 < ttau * ‖G‖ ^ 2 := by
      have hω2 : ω ^ 2 = 1 / 4 := by dsimp only [ω]; norm_num
      have h1 := mul_lt_mul httau_bounds.1 hnorm_gt1.le (by norm_num) httau_pos.le
      norm_num at h1; rw [hω2]; linarith
    have hfac_lt1 : ω ^ 2 / (ttau * ‖G‖ ^ 2) < 1 :=
      (div_lt_one (mul_pos httau_pos (by linarith))).mpr hden_gt
    nlinarith
  exact ⟨hreg, hcase1, hchar0, hne, hdz_re⟩

/-- **Errata (`main2.tex` lines 565, 692, 444)**:
1. Line 565: `3.9492 / 15 > 0.26` and `3.9492 / 15 ≠ 0.0026`.
2. Line 692 (Table 3) and lines 703/711: Scheme C (`MODEL A`) has entry `(1, 2)` equal to
   `wI1E2` (on which `wcCharDet` depends) and entry `(2, 1)` equal to `0` (`w_{E₂I₁}` is absent).
3. Line 444 (Fig. 3C caption): for Case 2 (`8 < A`),
   `weakGammaCyanMinus A < weakGammaCyanPlus A` and
   `weakGammaCyanMinus A ^ 2 < 1 < weakGammaCyanPlus A ^ 2` (`ω_-` onset, `ω_+` stop). -/
theorem erratum_minor_wang_table3_caption :
    ((3.9492 : ℝ) / 15 > 0.26 ∧ (3.9492 : ℝ) / 15 ≠ 0.0026) ∧
      (∀ wE1I1 wI1E1 wE2I2 wI2E2 wI1E2 wI2E1 : ℝ,
        schemeCMatrix wE1I1 wI1E1 wE2I2 wI2E2 wI1E2 wI2E1 2 1 = 0 ∧
        schemeCMatrix wE1I1 wI1E1 wE2I2 wI2E2 wI1E2 wI2E1 1 2 = wI1E2) ∧
      (wcCharDet 1 (schemeCMatrix (-16) 2 (-16) 2 0 1) (fun _ ↦ 1) 1 0 ≠
        wcCharDet 1 (schemeCMatrix (-16) 2 (-16) 2 1 1) (fun _ ↦ 1) 1 0) ∧
      (∀ A : ℝ, 8 < A →
        weakGammaCyanMinus A < weakGammaCyanPlus A ∧
        weakGammaCyanMinus A ^ 2 < 1 ∧ 1 < weakGammaCyanPlus A ^ 2) := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩, ?_, fun A hA ↦ ?_⟩
  · intro h
    have hr := congrArg Complex.re h
    rw [wcCharDet_schemeC, wcCharDet_schemeC] at hr
    simp [schemeCAlpha_def, schemeCBeta_def, wcReducedCharExpr_def] at hr
    norm_num at hr
  · obtain ⟨hm0, hm1, h1p, _⟩ := weakGammaCyan_bounds hA
    exact ⟨hm1.trans h1p, by nlinarith, by nlinarith⟩

end Papers.arxiv_2307_06628
