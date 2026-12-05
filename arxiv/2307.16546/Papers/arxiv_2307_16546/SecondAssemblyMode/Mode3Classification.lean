module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Siegele, Martin Pfurner, "An
   Overconstrained Vertical Darboux Mechanism", arXiv:2307.16546 (v1),
   https://arxiv.org/abs/2307.16546v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2307_16546.SecondAssemblyMode.SpecialElimination
public import Papers.arxiv_2307_16546.SecondAssemblyMode.Modes12

/-!
# Second Assembly Mode: Operation Mode 3, Classification, and Figure 2 Witnesses

This module formalizes the biquadratic characterization of operation mode 3
(`v₄ = (v₃ ^ 2 - 1) / (2 * v₃)`), complete classification on the special parameter circle,
`(q₁, q₂)`-independence, and concrete Figure 2 witnesses from Section 4.2 of Johannes Siegele and
Martin Pfurner, *An Overconstrained Vertical Darboux Mechanism* (`arXiv:2307.16546v1`).

## Main declarations

* `Papers.arxiv_2307_16546.secondMode3_denom_ne_zero`,
  `Papers.arxiv_2307_16546.secondClosure_mode3_iff`,
  `Papers.arxiv_2307_16546.secondClosure_special_iff`,
  `Papers.arxiv_2307_16546.secondClosure_special_indep_q`
* `Papers.arxiv_2307_16546.fig2_left_witness`, `Papers.arxiv_2307_16546.fig2_right_witness`
-/

public section

namespace Papers.arxiv_2307_16546

open Quaternion TrivSqZeroExt DualNumber

/-! ### 6. Operation mode 3, complete classification, parameter independence, and witnesses -/

private lemma specialDualRePoly_mode3 {v₃ : ℝ} (hv₃ : v₃ ≠ 0) (b c z₃ v₁ : ℝ) :
    specialDualRePoly b c z₃ v₁ v₃ ((v₃ ^ 2 - 1) / (2 * v₃)) =
      ((v₃ ^ 2 + 1) ^ 2 / (4 * v₃ ^ 2)) * secondMode3Quad b c z₃ v₁ v₃ := by
  simp only [specialDualRePoly_def, secondMode3Quad_def]
  field_simp [hv₃]
  ring

/-- Non-vanishing of the cylindrical denominator `v₃ * v₄ + 1` along operation mode 3
`v₄ = (v₃ ^ 2 - 1) / (2 * v₃)`. -/
theorem secondMode3_denom_ne_zero {v₃ : ℝ} (hv₃ : v₃ ≠ 0) :
    v₃ * ((v₃ ^ 2 - 1) / (2 * v₃)) + 1 ≠ 0 := by
  have h : v₃ * ((v₃ ^ 2 - 1) / (2 * v₃)) + 1 = (v₃ ^ 2 + 1) / 2 := by
    field_simp [hv₃]; ring
  rw [h]
  positivity

/-- Biquadratic characterization of operation mode 3 (`v₄ = (v₃ ^ 2 - 1) / (2 * v₃)`): closure
holds if and only if `secondMode3Quad b c z₃ v₁ v₃ = 0`. -/
theorem secondClosure_mode3_iff (b c q₁ q₂ z z₃ v₁ v₃ : ℝ)
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hbcq : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2))
    (hv₃ : v₃ ≠ 0)
    (hv₁ : v₁ ≠ 0) :
    let v₄ := (v₃ ^ 2 - 1) / (2 * v₃)
    SecondClosureCondition b c q₁ q₂
      (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
        v₁ (-1 / v₁) v₃ v₄ (secondModeTau v₃ v₄) (secondModeS b c z v₁)) ↔
      secondMode3Quad b c z₃ v₁ v₃ = 0 := by
  dsimp only
  set v₄ := (v₃ ^ 2 - 1) / (2 * v₃)
  have hv₃₄ : v₃ * v₄ + 1 ≠ 0 := secondMode3_denom_ne_zero hv₃
  rw [special_chain_iff_core z z₃ v₁ (-1 / v₁) v₃ v₄ (secondModeTau v₃ v₄)
    (secondModeS b c z v₁) hq hbcq, specialDualRePoly_mode3 hv₃]
  have heq2 : (b * v₄ - c) * (v₃ ^ 2 - 2 * v₃ * v₄ - 1) = 0 := by
    have : v₃ ^ 2 - 2 * v₃ * v₄ - 1 = 0 := by simp only [v₄]; field_simp [hv₃]; ring
    rw [this, mul_zero]
  have hpref : (v₃ ^ 2 + 1) ^ 2 / (4 * v₃ ^ 2) ≠ 0 :=
    div_ne_zero (by positivity) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hv₃))
  constructor
  · rintro ⟨_, _, _, _, _, _, hq0⟩
    exact (mul_eq_zero.mp hq0).resolve_left hpref
  · intro hq0
    exact ⟨hv₁, rfl, hv₃₄, rfl, rfl, heq2, mul_eq_zero_of_right _ hq0⟩

/-- Exhaustive classification of all real solutions `(v₁, v₂, v₃, v₄, τ, s)` to
`SecondClosureCondition` in the special parameter regime `b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2)`
into operation modes 1–2 (`v₄ = c / b`) and operation mode 3 (`v₄ = (v₃ ^ 2 - 1) / (2 * v₃)`). -/
theorem secondClosure_special_iff (b c q₁ q₂ z z₃ v₁ v₂ v₃ v₄ τ s : ℝ)
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hbcq : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2)) :
    SecondClosureCondition b c q₁ q₂
      (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s) ↔
      v₁ ≠ 0 ∧ v₂ = -1 / v₁ ∧ v₃ * v₄ + 1 ≠ 0 ∧ τ = secondModeTau v₃ v₄ ∧
        s = secondModeS b c z v₁ ∧
        ((b ≠ 0 ∧ v₄ = c / b ∧ (b - 2 * z₃) * v₁ ^ 2 + 2 * c * v₁ + (3 * b - 2 * z₃) = 0) ∨
          (v₃ ≠ 0 ∧ v₄ = (v₃ ^ 2 - 1) / (2 * v₃) ∧ secondMode3Quad b c z₃ v₁ v₃ = 0)) := by
  rcases special_circle_unit hq hbcq with ⟨_, hS_pos, _⟩
  rw [special_chain_iff_core z z₃ v₁ v₂ v₃ v₄ τ s hq hbcq]
  constructor
  · rintro ⟨hv₁, hv₂, hv₃₄, hτ, hs, heq2, hd0⟩
    refine ⟨hv₁, hv₂, hv₃₄, hτ, hs, ?_⟩
    rcases mul_eq_zero.mp heq2 with hfac1 | hfac2
    · left
      have hb : b ≠ 0 := by
        intro hb0
        rw [hb0, zero_mul, zero_sub, neg_eq_zero] at hfac1
        rw [hb0, hfac1] at hS_pos
        norm_num at hS_pos
      have hv₄ : v₄ = c / b := by field_simp [hb]; linarith
      rw [hv₄, specialDualRePoly_mode12 hb] at hd0
      have hpref : (b ^ 2 + c ^ 2) * (v₃ ^ 2 + 1) / (2 * b ^ 2) ≠ 0 := by positivity
      exact ⟨hb, hv₄, (mul_eq_zero.mp hd0).resolve_left hpref⟩
    · right
      have hv₃ : v₃ ≠ 0 := by
        intro hv0; rw [hv0] at hfac2; norm_num at hfac2
      have hv₄ : v₄ = (v₃ ^ 2 - 1) / (2 * v₃) := by field_simp [hv₃]; linarith
      rw [hv₄, specialDualRePoly_mode3 hv₃] at hd0
      have hpref : (v₃ ^ 2 + 1) ^ 2 / (4 * v₃ ^ 2) ≠ 0 :=
        div_ne_zero (by positivity) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hv₃))
      exact ⟨hv₃, hv₄, (mul_eq_zero.mp hd0).resolve_left hpref⟩
  · rintro ⟨hv₁, hv₂, hv₃₄, hτ, hs,
      ⟨hb, hv₄, hq12⟩ | ⟨hv₃, hv₄, hq3⟩⟩
    · refine ⟨hv₁, hv₂, hv₃₄, hτ, hs, ?_, ?_⟩
      · rw [hv₄]
        have : b * (c / b) - c = 0 := by field_simp [hb]; ring
        rw [this, zero_mul]
      · rw [hv₄, specialDualRePoly_mode12 hb, hq12, mul_zero]
    · refine ⟨hv₁, hv₂, hv₃₄, hτ, hs, ?_, ?_⟩
      · rw [hv₄]
        have : v₃ ^ 2 - 2 * v₃ * ((v₃ ^ 2 - 1) / (2 * v₃)) - 1 = 0 := by
          field_simp [hv₃]; ring
        rw [this, mul_zero]
      · rw [hv₄, specialDualRePoly_mode3 hv₃, hq3, mul_zero]

/-- Independence of the second assembly mode solutions from `(q₁, q₂)`: any two parameter pairs
`(q₁, q₂)` and `(q₁', q₂')` on the circle `b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2)` yield the
exact same solution set `(v₁, v₂, v₃, v₄, τ, s)`. -/
theorem secondClosure_special_indep_q (b c q₁ q₂ q₁' q₂' z z₃ v₁ v₂ v₃ v₄ τ s : ℝ)
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) (hbcq : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2))
    (hq' : q₁' ≠ 0 ∨ q₂' ≠ 0) (hbcq' : b ^ 2 + c ^ 2 = 4 * (q₁' ^ 2 + q₂' ^ 2)) :
    SecondClosureCondition b c q₁ q₂
      (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s) ↔
    SecondClosureCondition b c q₁' q₂'
      (chainEval (P1SpecialPoly b c q₁' q₂' z z₃)
        (P2SpecialPoly b c q₁' q₂' (z1Special b c q₁' q₂' z) (z2Special b c q₁' q₂' z) z₃)
        (P3Poly b c q₁' q₂') (P4Poly q₁' q₂') v₁ v₂ v₃ v₄ τ s) :=
  (secondClosure_special_iff b c q₁ q₂ z z₃ v₁ v₂ v₃ v₄ τ s hq hbcq).trans
    (secondClosure_special_iff b c q₁' q₂' z z₃ v₁ v₂ v₃ v₄ τ s hq' hbcq').symm

/-- Parameter witness `b = c = √2`, `q₁ = 1`, `q₂ = 0`, `z = z₃ = 0`: the discriminant
`secondModeDisc` is negative (`-4 < 0`), so operation modes 1 and 2 admit no real solutions,
whereas operation mode 3 admits an explicit real solution at
`(v₁, v₂, v₃, v₄) = (-1, 1, -1, 0)`. -/
theorem fig2_left_witness :
    let b := Real.sqrt 2
    let c := Real.sqrt 2
    let q₁ : ℝ := 1
    let q₂ : ℝ := 0
    let z : ℝ := 0
    let z₃ : ℝ := 0
    b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2) ∧
      secondModeDisc b c z₃ < 0 ∧
      (∀ v₁ v₂ v₃ τ s : ℝ,
        ¬ SecondClosureCondition b c q₁ q₂
          (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
            (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
            (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₃ (c / b) τ s)) ∧
      SecondClosureCondition b c q₁ q₂
        (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
          (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
          (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
          (-1) 1 (-1) 0 (secondModeTau (-1) 0) (secondModeS b c z (-1))) := by
  dsimp only
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hbcq : (Real.sqrt 2) ^ 2 + (Real.sqrt 2) ^ 2 = 4 * ((1 : ℝ) ^ 2 + 0 ^ 2) := by
    rw [hsq2]; norm_num
  have hdisc : secondModeDisc (Real.sqrt 2) (Real.sqrt 2) 0 < 0 := by
    rw [secondModeDisc_def, hsq2]; norm_num
  have hb_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨hbcq, hdisc, ?_, ?_⟩
  · intro v₁ v₂ v₃ τ s
    exact secondClosure_mode12_no_real_of_disc_neg
      (Real.sqrt 2) (Real.sqrt 2) 1 0 0 0 v₁ v₂ v₃ τ s
      (Or.inl one_ne_zero) hbcq hb_ne hdisc
  · have hm3 := secondClosure_mode3_iff (Real.sqrt 2) (Real.sqrt 2) 1 0 0 0 (-1) (-1)
      (Or.inl one_ne_zero) hbcq (by norm_num) (by norm_num)
    dsimp only at hm3
    have hv4 : ((-1 : ℝ) ^ 2 - 1) / (2 * (-1)) = 0 := by norm_num
    have hv2 : (-1 : ℝ) / (-1) = 1 := by norm_num
    rw [hv4, hv2] at hm3
    rw [hm3, secondMode3Quad_def]
    ring

/-- Parameter witness `b = 1`, `c = 2`, `q₁ = 1/2`, `q₂ = 1`, `z = z₃ = 0`: `secondModeDisc > 0`,
operation modes 1 and 2 admit two distinct real solutions (`v₁ = -1` and `v₁ = -3` at `v₄ = 2`),
and operation mode 3 also admits two distinct real solutions (`v₁ = 2 + √5` and `v₁ = 2 - √5` at
`v₃ = -1`, `v₄ = 0`). -/
theorem fig2_right_witness :
    let b : ℝ := 1
    let c : ℝ := 2
    let q₁ : ℝ := 1 / 2
    let q₂ : ℝ := 1
    let z : ℝ := 0
    let z₃ : ℝ := 0
    b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2) ∧
      0 < secondModeDisc b c z₃ ∧
      (-1 : ℝ) ≠ -3 ∧
      (∀ v₃ : ℝ, v₃ * 2 + 1 ≠ 0 →
        SecondClosureCondition b c q₁ q₂
          (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
            (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
            (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
            (-1) 1 v₃ 2 (secondModeTau v₃ 2) (secondModeS b c z (-1))) ∧
        SecondClosureCondition b c q₁ q₂
          (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
            (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
            (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
            (-3) (1 / 3) v₃ 2 (secondModeTau v₃ 2) (secondModeS b c z (-3)))) ∧
      (2 + Real.sqrt 5 ≠ 2 - Real.sqrt 5 ∧
        SecondClosureCondition b c q₁ q₂
          (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
            (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
            (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
            (2 + Real.sqrt 5) (-1 / (2 + Real.sqrt 5)) (-1) 0
            (secondModeTau (-1) 0) (secondModeS b c z (2 + Real.sqrt 5))) ∧
        SecondClosureCondition b c q₁ q₂
          (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
            (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
            (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
            (2 - Real.sqrt 5) (-1 / (2 - Real.sqrt 5)) (-1) 0
            (secondModeTau (-1) 0) (secondModeS b c z (2 - Real.sqrt 5)))) := by
  dsimp only
  have hbcq : (1 : ℝ) ^ 2 + 2 ^ 2 = 4 * ((1 / 2 : ℝ) ^ 2 + 1 ^ 2) := by norm_num
  have hq : (1 / 2 : ℝ) ≠ 0 ∨ (1 : ℝ) ≠ 0 := Or.inl (by norm_num)
  have hdisc : 0 < secondModeDisc 1 2 0 := by rw [secondModeDisc_def]; norm_num
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨hbcq, hdisc, by norm_num, ?_, ?_⟩
  · intro v₃ hv₃₄
    have hv4 : (2 : ℝ) / 1 = 2 := by norm_num
    constructor
    · have hm := secondClosure_mode12_iff 1 2 (1 / 2) 1 0 0 (-1) v₃ hq hbcq one_ne_zero
        (by norm_num) (by simpa [hv4] using hv₃₄)
      have hv2 : (-1 : ℝ) / (-1) = 1 := by norm_num
      rw [hv4, hv2] at hm
      exact hm.mpr (by norm_num)
    · have hm := secondClosure_mode12_iff 1 2 (1 / 2) 1 0 0 (-3) v₃ hq hbcq one_ne_zero
        (by norm_num) (by simpa [hv4] using hv₃₄)
      have hv2 : (-1 : ℝ) / (-3) = 1 / 3 := by norm_num
      rw [hv4, hv2] at hm
      exact hm.mpr (by norm_num)
  · have hv4 : ((-1 : ℝ) ^ 2 - 1) / (2 * (-1)) = 0 := by norm_num
    have hv1p_ne : 2 + Real.sqrt 5 ≠ 0 := by linarith
    have hv1m_ne : 2 - Real.sqrt 5 ≠ 0 := by
      intro h0
      have : Real.sqrt 5 = 2 := by linarith
      have : (Real.sqrt 5) ^ 2 = 4 := by rw [this]; norm_num
      linarith
    refine ⟨by linarith, ?_, ?_⟩
    · have hm3 := secondClosure_mode3_iff 1 2 (1 / 2) 1 0 0 (2 + Real.sqrt 5) (-1)
        hq hbcq (by norm_num) hv1p_ne
      dsimp only at hm3
      rw [hv4] at hm3
      rw [hm3, secondMode3Quad_def]
      linear_combination -hsq5
    · have hm3 := secondClosure_mode3_iff 1 2 (1 / 2) 1 0 0 (2 - Real.sqrt 5) (-1)
        hq hbcq (by norm_num) hv1m_ne
      dsimp only at hm3
      rw [hv4] at hm3
      rw [hm3, secondMode3Quad_def]
      linear_combination -hsq5

end Papers.arxiv_2307_16546
