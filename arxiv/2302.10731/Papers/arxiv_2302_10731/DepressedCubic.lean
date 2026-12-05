module

/- Source paper attribution (adapted work):
Title: Real roots of real cubics and optimization
Authors: Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
Source: arXiv:2302.10731 (v1, staged 230220.tex, Feb 20, 2023), https://arxiv.org/abs/2302.10731v1
Copyright: Copyright (c) 2023 Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2302_10731.DepressedCubicBasic

import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# The Depressed Cubic: Root Classification and Trichotomy

This module completes the formalization of Section 2 ("The depressed cubic") of Bauschke, Krishan
Lal, and Wang, *Real roots of real cubics and optimization* (`arXiv:2302.10731v1`, staged
`230220.tex`), establishing all root-classification cases of Theorem `\label{t:roots}`, the
trichotomy Corollary `\label{c:roots}`, and concrete non-vacuity examples across all branches.

## Main declarations

* `Papers.arxiv_2302_10731.depressedCubic_neg_p_pos_delta`,
  `Papers.arxiv_2302_10731.depressedCubic_neg_p_zero_delta`,
  `Papers.arxiv_2302_10731.depressedCubic_neg_p_neg_delta`,
  `Papers.arxiv_2302_10731.cardanoRoot_zero_p`,
  `Papers.arxiv_2302_10731.depressedCubic_zero_p`,
  `Papers.arxiv_2302_10731.depressedCubic_pos_p`: all root-classification branches of Theorem
  `\label{t:roots}` (`\label{t:roots1a}`–`\label{t:roots3}`).
* `Papers.arxiv_2302_10731.depressedCubic_trichotomy_exclusive`,
  `Papers.arxiv_2302_10731.depressedCubic_trichotomy_rootSet`: exact trichotomy corollary and
  non-vacuity examples.

## Source correspondence

* `230220.tex` (`arXiv:2302.10731v1`), Section `\label{sec:depcubic}`
  (lines 717–1041):
  - Subcases `\label{t:roots1a}`,
    `\label{t:roots3}` of Theorem `\label{t:roots}`.
  - Corollary `\label{c:roots}` (lines 1014–1041).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_10731

open Polynomial Real Complex

/-! ### Case 1 (`p < 0`) root subcases (`\label{t:roots1a}`–`\label{t:roots1c}`) -/

section CaseNegP

/-- Case 1(a): when `p < 0` and `0 < Δ`, `g` has a unique real root
`r = u_- + u_+`, which lies outside `[z_-, z_+]` (`r < -√(-p / 3) ∨ √(-p / 3) < r`) and is
simple, and two conjugate nonreal simple complex roots
`- (u_- + u_+) / 2 ± i * (√3 / 2) * (u_- - u_+)`. -/
theorem depressedCubic_neg_p_pos_delta {p q : ℝ} (hp : p < 0) (hΔ : 0 < depressedDelta p q) :
    let uNeg := cardanoUNeg p q
    let uPos := cardanoUPos p q
    let r := uNeg + uPos
    let c₁ : ℂ := -((r : ℂ) / 2) + Complex.I * (√3 / 2 : ℂ) * (uNeg - uPos : ℂ)
    let c₂ : ℂ := -((r : ℂ) / 2) - Complex.I * (√3 / 2 : ℂ) * (uNeg - uPos : ℂ)
    (r < -√(-p / 3) ∨ √(-p / 3) < r) ∧
      (∀ z : ℝ, Real.depressedCubic p q z = 0 ↔ z = r) ∧
      (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity r = 1 ∧
      deriv (Real.depressedCubic p q) r ≠ 0 ∧
      c₁.im ≠ 0 ∧ c₂.im ≠ 0 ∧ starRingEnd ℂ c₁ = c₂ ∧ c₁ ≠ c₂ ∧
      ((cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ)).roots = {(r : ℂ), c₁, c₂} ∧
      ((cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ)).rootMultiplicity (r : ℂ) = 1 ∧
      ((cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ)).rootMultiplicity c₁ = 1 ∧
      ((cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ)).rootMultiplicity c₂ = 1 := by
  intro uNeg uPos r c₁ c₂
  have hbase := depressedCubic_of_pos_delta hΔ
  have hr : Real.depressedCubic p q r = 0 := (hbase.1 r).mpr rfl
  have hanti : StrictAntiOn (Real.depressedCubic p q) (Set.Icc (-√(-p / 3)) (√(-p / 3))) :=
    (depressedCubic_neg_p_monotonicity hp q).2.2.2.2.2.1
  have hmul :
      Real.depressedCubic p q (-√(-p / 3)) * Real.depressedCubic p q (√(-p / 3)) =
        4 * depressedDelta p q :=
    depressedCubic_neg_p_extrema_mul hp.le q
  have hloc : r < -√(-p / 3) ∨ √(-p / 3) < r := by
    by_contra hnot
    push Not at hnot
    have hne_neg : Real.depressedCubic p q (-√(-p / 3)) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      linarith
    have hne_pos : Real.depressedCubic p q (√(-p / 3)) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      linarith
    have hlt_neg : -√(-p / 3) < r := lt_of_le_of_ne hnot.1 (fun h ↦ hne_neg (h ▸ hr))
    have hlt_pos : r < √(-p / 3) := lt_of_le_of_ne hnot.2 (fun h ↦ hne_pos (h ▸ hr))
    have hmem_neg : -√(-p / 3) ∈ Set.Icc (-√(-p / 3)) (√(-p / 3)) :=
      ⟨le_rfl, by linarith⟩
    have hmem_r : r ∈ Set.Icc (-√(-p / 3)) (√(-p / 3)) := hnot
    have hmem_pos : √(-p / 3) ∈ Set.Icc (-√(-p / 3)) (√(-p / 3)) :=
      ⟨by linarith, le_rfl⟩
    have hg_neg_pos : 0 < Real.depressedCubic p q (-√(-p / 3)) := by
      simpa [hr] using hanti hmem_neg hmem_r hlt_neg
    have hg_pos_neg : Real.depressedCubic p q (√(-p / 3)) < 0 := by
      simpa [hr] using hanti hmem_r hmem_pos hlt_pos
    nlinarith
  exact ⟨hloc, hbase⟩

/-- Case 1(b): when `p < 0` and `Δ = 0`, `q ≠ 0`, `3q/p = 2 * (-q/2)^(1/3)`
is a simple real root, `-3q/(2p) = -(-q/2)^(1/3)` is a double real root, the real root set is
`{3q/p, -3q/(2p)}`, and for `q > 0` (resp. `q < 0`) these equal `2z_-, z_+` (resp. `2z_+, z_-`). -/
theorem depressedCubic_neg_p_zero_delta {p q : ℝ} (hp : p < 0) (hΔ : depressedDelta p q = 0) :
    q ≠ 0 ∧
      3 * q / p = 2 * Real.signedCbrt (-q / 2) ∧
      -3 * q / (2 * p) = -Real.signedCbrt (-q / 2) ∧
      3 * q / p ≠ -3 * q / (2 * p) ∧
      (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity (3 * q / p) = 1 ∧
      deriv (Real.depressedCubic p q) (3 * q / p) ≠ 0 ∧
      (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity (-3 * q / (2 * p)) = 2 ∧
      {z : ℝ | Real.depressedCubic p q z = 0} = {3 * q / p, -3 * q / (2 * p)} ∧
      (cubicPoly (1 : ℝ) 0 p q).roots = {3 * q / p, -3 * q / (2 * p), -3 * q / (2 * p)} ∧
      (0 < q →
        (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity (2 * (-√(-p / 3))) = 1 ∧
          (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity (√(-p / 3)) = 2) ∧
      (q < 0 →
        (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity (2 * √(-p / 3)) = 1 ∧
          (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity (-√(-p / 3)) = 2) := by
  have h4p3 : 4 * p ^ 3 + 27 * q ^ 2 = 0 := by
    rw [depressedDelta_def] at hΔ
    linarith
  have hq_sq : (q / 2) ^ 2 = (-p / 3) ^ 3 := by
    rw [depressedDelta_def] at hΔ
    linarith
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0] at h4p3
    have hp3 : p ^ 3 = 0 := by linarith
    exact hp.ne (eq_zero_of_pow_eq_zero hp3)
  set r₁ := 3 * q / p
  set r₂ := -3 * q / (2 * p)
  have hr_ne : r₁ ≠ r₂ := by
    intro h
    have hdiff : r₁ - r₂ = 0 := sub_eq_zero.mpr h
    have hval : r₁ - r₂ = 9 * q / (2 * p) := by dsimp [r₁, r₂]; field_simp [hp.ne]; ring
    rw [hval, div_eq_zero_iff] at hdiff
    rcases hdiff with h9q | h2p
    · exact hq_ne (by linarith)
    · exact hp.ne (by linarith)
  have hcube_r2 : r₂ ^ 3 = q / 2 := by
    dsimp [r₂]
    have hq2 : 27 * q ^ 2 = -4 * p ^ 3 := by linarith
    calc
      (-3 * q / (2 * p)) ^ 3 = -(27 * q ^ 2) * q / (8 * p ^ 3) := by ring
      _ = -(-4 * p ^ 3) * q / (8 * p ^ 3) := by rw [hq2]
      _ = q / 2 := by field_simp [hp.ne]; ring
  have hcbrt_r2 : Real.signedCbrt (-q / 2) = -r₂ := by
    have hneg : (-r₂) ^ 3 = -q / 2 := by linarith [hcube_r2]
    rw [← hneg, Real.signedCbrt_cube]
  have hr1_cbrt : r₁ = 2 * Real.signedCbrt (-q / 2) := by
    rw [hcbrt_r2]
    dsimp [r₁, r₂]
    field_simp [hp.ne]
  have hr2_cbrt : r₂ = -Real.signedCbrt (-q / 2) := by
    rw [hcbrt_r2, neg_neg]
  have hfac : cubicPoly (1 : ℝ) 0 p q = (X - C r₁) * (X - C r₂) ^ 2 := by
    rw [cubicPoly_def, C_1, one_mul, C_0, zero_mul, add_zero]
    have hsum : r₁ + 2 * r₂ = 0 := by
      dsimp [r₁, r₂]; field_simp [hp.ne]; ring
    have hprod2 : 2 * r₁ * r₂ + r₂ ^ 2 = p := by
      dsimp [r₁, r₂]
      have h27 : 27 * q ^ 2 = -4 * p ^ 3 := by linarith
      calc
        2 * (3 * q / p) * (-3 * q / (2 * p)) + (-3 * q / (2 * p)) ^ 2
            = -(27 * q ^ 2) / (4 * p ^ 2) := by field_simp [hp.ne]; ring
        _ = -(-4 * p ^ 3) / (4 * p ^ 2) := by rw [h27]
        _ = p := by field_simp [hp.ne]
    have hprod3 : r₁ * r₂ ^ 2 = -q := by
      dsimp [r₁, r₂]
      have h27 : 27 * q ^ 2 = -4 * p ^ 3 := by linarith
      calc
        3 * q / p * (-3 * q / (2 * p)) ^ 2 = (27 * q ^ 2) * q / (4 * p ^ 3) := by
          field_simp [hp.ne]; ring
        _ = (-4 * p ^ 3) * q / (4 * p ^ 3) := by rw [h27]
        _ = -q := by field_simp [hp.ne]
    have hmul_expand : (X - C r₁) * (X - C r₂) ^ 2 =
        X ^ 3 - C (r₁ + 2 * r₂) * X ^ 2 + C (2 * r₁ * r₂ + r₂ ^ 2) * X - C (r₁ * r₂ ^ 2) := by
      simp only [C_add, C_mul, map_ofNat, map_pow]
      ring
    rw [hmul_expand, hsum, hprod2, hprod3]
    simp [sub_eq_add_neg]
  have hroots : (cubicPoly (1 : ℝ) 0 p q).roots = {r₁, r₂, r₂} := by
    rw [hfac, pow_two]
    have h2 : (X - C r₂) * (X - C r₂) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) h2), roots_mul h2,
      roots_X_sub_C, roots_X_sub_C]
    ext x
    simp [Multiset.count_cons]
    ring
  have hmult1 : (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity r₁ = 1 := by
    rw [← count_roots, hroots]
    simp [hr_ne]
  have hmult2 : (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity r₂ = 2 := by
    rw [← count_roots, hroots]
    simp [hr_ne.symm]
  have hroot1 : Real.depressedCubic p q r₁ = 0 := by
    rw [← eval_cubicPoly_one_zero, hfac]
    simp
  have hderiv1 : deriv (Real.depressedCubic p q) r₁ ≠ 0 := by
    intro hd
    have h1 : (cubicPoly (1 : ℝ) 0 p q).IsRoot r₁ := by
      rwa [IsRoot, eval_cubicPoly_one_zero]
    have h2 : (cubicPoly (1 : ℝ) 0 p q).derivative.IsRoot r₁ := by
      rw [IsRoot, derivative_cubicPoly_one_zero]
      simpa [deriv_depressedCubic] using hd
    have hgt := (one_lt_rootMultiplicity_iff_isRoot (cubicPoly_one_zero_ne_zero p q)).mpr ⟨h1, h2⟩
    omega
  have hset : {z : ℝ | Real.depressedCubic p q z = 0} = {r₁, r₂} := by
    ext z
    rw [Set.mem_ofPred_eq, ← eval_cubicPoly_one_zero, ← IsRoot.def,
      ← mem_roots (cubicPoly_one_zero_ne_zero p q), hroots]
    simp
  have ha : 0 < -p / 3 := by linarith
  have hr2_sq : r₂ ^ 2 = -p / 3 := by
    have h27 : 27 * q ^ 2 = -4 * p ^ 3 := by linarith
    dsimp [r₂]
    calc
      (-3 * q / (2 * p)) ^ 2 = (27 * q ^ 2) / (12 * p ^ 2) := by field_simp [hp.ne]; ring
      _ = (-4 * p ^ 3) / (12 * p ^ 2) := by rw [h27]
      _ = -p / 3 := by field_simp [hp.ne]; ring
  have hpos_q : 0 < q →
      (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity (2 * (-√(-p / 3))) = 1 ∧
        (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity (√(-p / 3)) = 2 := by
    intro hq
    have hr2_pos : 0 < r₂ := by
      dsimp [r₂]
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    have hr2_eq : r₂ = √(-p / 3) := by
      rw [← Real.sqrt_sq hr2_pos.le, hr2_sq]
    have hr1_eq : r₁ = 2 * (-√(-p / 3)) := by
      rw [← hr2_eq]
      dsimp [r₁, r₂]
      field_simp [hp.ne]
    rw [← hr1_eq, ← hr2_eq]
    exact ⟨hmult1, hmult2⟩
  have hneg_q : q < 0 →
      (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity (2 * √(-p / 3)) = 1 ∧
        (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity (-√(-p / 3)) = 2 := by
    intro hq
    have hr2_neg : r₂ < 0 := by
      dsimp [r₂]
      exact div_neg_of_pos_of_neg (by linarith) (by linarith)
    have hr2_eq : r₂ = -√(-p / 3) := by
      have hneg : -r₂ = √(-p / 3) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ -r₂), neg_sq, hr2_sq]
      linarith
    have hr1_eq : r₁ = 2 * √(-p / 3) := by
      have hr2_pos : -r₂ = √(-p / 3) := by linarith [hr2_eq]
      rw [← hr2_pos]
      dsimp [r₁, r₂]
      field_simp [hp.ne]
    rw [← hr1_eq, ← hr2_eq]
    exact ⟨hmult1, hmult2⟩
  exact ⟨hq_ne, hr1_cbrt, hr2_cbrt, hr_ne, hmult1, hderiv1, hmult2, hset, hroots, hpos_q, hneg_q⟩

/-- Case 1(c): when `p < 0` and `Δ < 0`, `θ ∈ (0, π)` and `g` has three
simple real roots `r_- < z_- < r_0 < z_+ < r_+` given by `r_- = z_1`, `r_0 = z_2`, `r_+ = z_0`. -/
theorem depressedCubic_neg_p_neg_delta {p q : ℝ} (hp : p < 0) (hΔ : depressedDelta p q < 0) :
    let rNeg := depressedTrigRoot p q 1
    let rZero := depressedTrigRoot p q 2
    let rPos := depressedTrigRoot p q 0
    depressedTrigAngle p q ∈ Set.Ioo 0 Real.pi ∧
      rNeg < -√(-p / 3) ∧ -√(-p / 3) < rZero ∧ rZero < √(-p / 3) ∧ √(-p / 3) < rPos ∧
      Real.depressedCubic p q rNeg = 0 ∧
      Real.depressedCubic p q rZero = 0 ∧
      Real.depressedCubic p q rPos = 0 ∧
      (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity rNeg = 1 ∧
      (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity rZero = 1 ∧
      (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity rPos = 1 ∧
      deriv (Real.depressedCubic p q) rNeg ≠ 0 ∧
      deriv (Real.depressedCubic p q) rZero ≠ 0 ∧
      deriv (Real.depressedCubic p q) rPos ≠ 0 ∧
      {z : ℝ | Real.depressedCubic p q z = 0} = {rNeg, rZero, rPos} ∧
      (cubicPoly (1 : ℝ) 0 p q).roots = {rNeg, rZero, rPos} := by
  intro rNeg rZero rPos
  have ha : 0 < -p / 3 := by linarith
  have hden_pos : 0 < (-p / 3) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos ha _
  have hden_sq : ((-p / 3) ^ ((3 : ℝ) / 2)) ^ 2 = (-p / 3) ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha.le]
    norm_num
  have hq_lt : (q / 2) ^ 2 < (-p / 3) ^ 3 := by
    rw [depressedDelta_def] at hΔ
    linarith
  set x := (-q / 2) / ((-p / 3) ^ ((3 : ℝ) / 2))
  have hx_sq : x ^ 2 < 1 := by
    dsimp [x]
    rw [div_pow, neg_div, neg_sq, hden_sq, div_lt_one (pow_pos ha 3)]
    exact hq_lt
  have hx_Ioo : -1 < x ∧ x < 1 := by
    constructor <;> nlinarith [hx_sq]
  set θ := depressedTrigAngle p q
  have hθ_Ioo : θ ∈ Set.Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.mpr hx_Ioo.2, Real.arccos_lt_pi.mpr hx_Ioo.1⟩
  have hcos_θ : Real.cos θ = x := Real.cos_arccos hx_Ioo.1.le hx_Ioo.2.le
  have hcos_0 : 1 / 2 < Real.cos (θ / 3) := by
    have hmem1 : θ / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [hθ_Ioo.1, Real.pi_pos], by linarith [hθ_Ioo.2, Real.pi_pos]⟩
    have hmem2 : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos hmem1 hmem2 (by linarith [hθ_Ioo.2])
  have hcos_1 : Real.cos ((θ + 2 * Real.pi) / 3) < -1 / 2 := by
    have hmem1 : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hmem2 : (θ + 2 * Real.pi) / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [hθ_Ioo.1, Real.pi_pos], by linarith [hθ_Ioo.2, Real.pi_pos]⟩
    have h2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    simpa [h2pi3] using Real.strictAntiOn_cos hmem1 hmem2 (by linarith [hθ_Ioo.1])
  have hcos_2 : -1 / 2 < Real.cos ((θ + 4 * Real.pi) / 3) ∧
      Real.cos ((θ + 4 * Real.pi) / 3) < 1 / 2 := by
    have heq : Real.cos ((θ + 4 * Real.pi) / 3) = Real.cos ((2 * Real.pi - θ) / 3) := by
      rw [← Real.cos_two_pi_sub]
      congr 1
      ring
    rw [heq]
    have hmem1 : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hmem : (2 * Real.pi - θ) / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [hθ_Ioo.2, Real.pi_pos], by linarith [hθ_Ioo.1, Real.pi_pos]⟩
    have hmem2 : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    refine ⟨?_, ?_⟩
    · simpa [h2pi3] using Real.strictAntiOn_cos hmem hmem2 (by linarith [hθ_Ioo.1])
    · simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos hmem1 hmem (by linarith [hθ_Ioo.2])
  have hrpow_half : (-p / 3) ^ ((1 : ℝ) / 2) = √(-p / 3) := by
    rw [Real.sqrt_eq_rpow]
  have hs_pos : 0 < √(-p / 3) := Real.sqrt_pos.mpr ha
  have hrNeg_lt : rNeg < -√(-p / 3) := by
    dsimp [rNeg]
    rw [depressedTrigRoot_def, hrpow_half]
    push_cast
    change 2 * √(-p / 3) * Real.cos ((θ + 2 * 1 * Real.pi) / 3) < -√(-p / 3)
    have hmul := mul_lt_mul_of_pos_left hcos_1 (by linarith : 0 < 2 * √(-p / 3))
    linarith
  have hzNeg_lt_rZero : -√(-p / 3) < rZero := by
    dsimp [rZero]
    rw [depressedTrigRoot_def, hrpow_half]
    push_cast
    change -√(-p / 3) < 2 * √(-p / 3) * Real.cos ((θ + 2 * 2 * Real.pi) / 3)
    have h1 : (θ + 2 * (2 : ℝ) * Real.pi) / 3 = (θ + 4 * Real.pi) / 3 := by ring
    rw [h1]
    have hmul := mul_lt_mul_of_pos_left hcos_2.1 (by linarith : 0 < 2 * √(-p / 3))
    linarith
  have hrZero_lt_zPos : rZero < √(-p / 3) := by
    dsimp [rZero]
    rw [depressedTrigRoot_def, hrpow_half]
    push_cast
    change 2 * √(-p / 3) * Real.cos ((θ + 2 * 2 * Real.pi) / 3) < √(-p / 3)
    have h1 : (θ + 2 * (2 : ℝ) * Real.pi) / 3 = (θ + 4 * Real.pi) / 3 := by ring
    rw [h1]
    have hmul := mul_lt_mul_of_pos_left hcos_2.2 (by linarith : 0 < 2 * √(-p / 3))
    linarith
  have hzPos_lt_rPos : √(-p / 3) < rPos := by
    dsimp [rPos]
    rw [depressedTrigRoot_def, hrpow_half]
    push_cast
    change √(-p / 3) < 2 * √(-p / 3) * Real.cos ((θ + 2 * 0 * Real.pi) / 3)
    have h1 : (θ + 2 * (0 : ℝ) * Real.pi) / 3 = θ / 3 := by ring
    rw [h1]
    have hmul := mul_lt_mul_of_pos_left hcos_0 (by linarith : 0 < 2 * √(-p / 3))
    linarith
  have hroot_k : ∀ k : ℕ, Real.depressedCubic p q (depressedTrigRoot p q k) = 0 := by
    intro k
    rw [depressedTrigRoot_def, hrpow_half, Real.depressedCubic_def]
    set s := √(-p / 3)
    set c := Real.cos ((θ + 2 * ↑k * Real.pi) / 3)
    have hs2 : s ^ 2 = -p / 3 := Real.sq_sqrt ha.le
    have hs3 : s ^ 3 = (-p / 3) ^ ((3 : ℝ) / 2) := by
      rw [show s = (-p / 3) ^ ((1 : ℝ) / 2) from hrpow_half.symm,
        ← Real.rpow_natCast ((-p / 3) ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul ha.le]
      norm_num
    have hcos_k : 4 * c ^ 3 - 3 * c = Real.cos θ := by
      have h3 : 3 * ((θ + 2 * ↑k * Real.pi) / 3) = θ + ↑k * (2 * Real.pi) := by ring
      have hper : Real.cos (θ + ↑k * (2 * Real.pi)) = Real.cos θ :=
        Real.cos_periodic.nat_mul k θ
      rw [← hper, ← h3, Real.cos_three_mul]
    calc
      (2 * s * c) ^ 3 + p * (2 * s * c) + q
          = 2 * s ^ 3 * (4 * c ^ 3 - 3 * c) + (6 * s ^ 2 + 2 * p) * s * c + q := by ring
      _ = 2 * ((-p / 3) ^ ((3 : ℝ) / 2)) * Real.cos θ + (6 * (-p / 3) + 2 * p) * s * c + q := by
        rw [hs3, hs2, hcos_k]
      _ = 2 * ((-p / 3) ^ ((3 : ℝ) / 2)) * ((-q / 2) / ((-p / 3) ^ ((3 : ℝ) / 2))) + q := by
        rw [hcos_θ]; ring
      _ = 0 := by
        rw [mul_assoc, mul_div_cancel₀ _ hden_pos.ne']
        ring
  have hroot_rNeg : Real.depressedCubic p q rNeg = 0 := hroot_k 1
  have hroot_rZero : Real.depressedCubic p q rZero = 0 := hroot_k 2
  have hroot_rPos : Real.depressedCubic p q rPos = 0 := hroot_k 0
  have hne_12 : rNeg ≠ rZero := by linarith
  have hne_10 : rNeg ≠ rPos := by linarith
  have hne_20 : rZero ≠ rPos := by linarith
  have hsub : ({rNeg, rZero, rPos} : Multiset ℝ) ≤ (cubicPoly (1 : ℝ) 0 p q).roots := by
    rw [Multiset.le_iff_subset (by simp [hne_12, hne_10, hne_20])]
    intro z hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rw [mem_roots (cubicPoly_one_zero_ne_zero p q), IsRoot, eval_cubicPoly_one_zero]
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard : (cubicPoly (1 : ℝ) 0 p q).roots.card ≤
      ({rNeg, rZero, rPos} : Multiset ℝ).card := by
    have hle := (cubicPoly (1 : ℝ) 0 p q).card_roots'
    rw [natDegree_cubicPoly_one_zero] at hle
    simpa using hle
  have hroots : (cubicPoly (1 : ℝ) 0 p q).roots = {rNeg, rZero, rPos} :=
    (Multiset.eq_of_le_of_card_le hsub hcard).symm
  have hmult_rNeg : (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity rNeg = 1 := by
    rw [← count_roots, hroots]
    simp [hne_12, hne_10]
  have hmult_rZero : (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity rZero = 1 := by
    rw [← count_roots, hroots]
    simp [hne_12.symm, hne_20]
  have hmult_rPos : (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity rPos = 1 := by
    rw [← count_roots, hroots]
    simp [hne_10.symm, hne_20.symm]
  have hderiv_ne : ∀ r : ℝ, (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity r = 1 →
      Real.depressedCubic p q r = 0 → deriv (Real.depressedCubic p q) r ≠ 0 := by
    intro r hm hr hdr
    have h1 : (cubicPoly (1 : ℝ) 0 p q).IsRoot r := by rwa [IsRoot, eval_cubicPoly_one_zero]
    have h2 : (cubicPoly (1 : ℝ) 0 p q).derivative.IsRoot r := by
      rw [IsRoot, derivative_cubicPoly_one_zero]
      simpa [deriv_depressedCubic] using hdr
    have hgt := (one_lt_rootMultiplicity_iff_isRoot (cubicPoly_one_zero_ne_zero p q)).mpr ⟨h1, h2⟩
    omega
  have hset : {z : ℝ | Real.depressedCubic p q z = 0} = {rNeg, rZero, rPos} := by
    ext z
    rw [Set.mem_ofPred_eq, ← eval_cubicPoly_one_zero, ← IsRoot.def,
      ← mem_roots (cubicPoly_one_zero_ne_zero p q), hroots]
    simp
  exact ⟨hθ_Ioo, hrNeg_lt, hzNeg_lt_rZero, hrZero_lt_zPos, hzPos_lt_rPos,
    hroot_rNeg, hroot_rZero, hroot_rPos,
    hmult_rNeg, hmult_rZero, hmult_rPos,
    hderiv_ne rNeg hmult_rNeg hroot_rNeg,
    hderiv_ne rZero hmult_rZero hroot_rZero,
    hderiv_ne rPos hmult_rPos hroot_rPos,
    hset, hroots⟩

end CaseNegP

/-! ### Case 2 (`p = 0`) and Case 3 (`0 < p`) -/

/-- Evaluation of `Real.cardanoRoot` at `p = 0`: `Real.cardanoRoot 0 q = Real.signedCbrt (-q)`. -/
theorem cardanoRoot_zero_p (q : ℝ) :
    Real.cardanoRoot 0 q = Real.signedCbrt (-q) := by
  have h : Real.depressedCubic 0 q (Real.signedCbrt (-q)) = 0 := by
    rw [Real.depressedCubic_def, Real.signedCbrt_pow_three]
    ring
  exact ((Real.depressedCubic_eq_zero_iff_eq_cardanoRoot le_rfl q _).mp h).symm

/-- Case 2: when `p = 0`, `g'` has a double root at `0`, `g` is strictly
increasing on `ℝ`, and the unique real root is `r = (-q)^(1/3)`. If `q = 0`, then `r = 0` is a
triple root; if `q ≠ 0`, then `r` is a simple root and the two remaining nonreal simple complex
roots are `-r / 2 ± i * (√3 / 2) * r`. -/
theorem depressedCubic_zero_p (q : ℝ) :
    let r := Real.signedCbrt (-q)
    (cubicPoly (1 : ℝ) 0 0 q).derivative.rootMultiplicity 0 = 2 ∧
      (cubicPoly (1 : ℝ) 0 0 q).derivative.roots = {0, 0} ∧
      StrictMono (Real.depressedCubic 0 q) ∧
      (∀ z : ℝ, Real.depressedCubic 0 q z = 0 ↔ z = r) ∧
      (q = 0 → (cubicPoly (1 : ℝ) 0 0 q).rootMultiplicity 0 = 3 ∧
        (cubicPoly (1 : ℝ) 0 0 q).roots = {0, 0, 0}) ∧
      (q ≠ 0 →
        let c₁ : ℂ := -((r : ℂ) / 2) + Complex.I * (√3 / 2 : ℂ) * (r : ℂ)
        let c₂ : ℂ := -((r : ℂ) / 2) - Complex.I * (√3 / 2 : ℂ) * (r : ℂ)
        (cubicPoly (1 : ℝ) 0 0 q).rootMultiplicity r = 1 ∧
          deriv (Real.depressedCubic 0 q) r ≠ 0 ∧
          c₁.im ≠ 0 ∧ c₂.im ≠ 0 ∧ starRingEnd ℂ c₁ = c₂ ∧ c₁ ≠ c₂ ∧
          ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).roots = {(r : ℂ), c₁, c₂} ∧
          ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).rootMultiplicity (r : ℂ) = 1 ∧
          ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).rootMultiplicity c₁ = 1 ∧
          ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).rootMultiplicity c₂ = 1) := by
  intro r
  have hder : (cubicPoly (1 : ℝ) 0 0 q).derivative = C (3 : ℝ) * (X - C 0) ^ 2 := by
    rw [derivative_cubicPoly_one_zero]
    simp
  have hder_roots : (cubicPoly (1 : ℝ) 0 0 q).derivative.roots = {0, 0} := by
    rw [hder, pow_two, ← mul_assoc,
      roots_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (by norm_num)) (X_sub_C_ne_zero _))
        (X_sub_C_ne_zero _)),
      roots_mul (mul_ne_zero (C_ne_zero.mpr (by norm_num)) (X_sub_C_ne_zero _)),
      roots_C, roots_X_sub_C]
    ext x
    simp [Multiset.count_cons]
  have hder_mult : (cubicPoly (1 : ℝ) 0 0 q).derivative.rootMultiplicity 0 = 2 := by
    rw [← count_roots, hder_roots]
    simp
  have hmono : StrictMono (Real.depressedCubic 0 q) :=
    Real.strictMono_depressedCubic le_rfl q
  have huniq : ∀ z : ℝ, Real.depressedCubic 0 q z = 0 ↔ z = r := by
    intro z
    rw [Real.depressedCubic_eq_zero_iff_eq_cardanoRoot le_rfl q z, cardanoRoot_zero_p]
  have hq0 : q = 0 → (cubicPoly (1 : ℝ) 0 0 q).rootMultiplicity 0 = 3 ∧
      (cubicPoly (1 : ℝ) 0 0 q).roots = {0, 0, 0} := by
    intro hq
    subst hq
    have hp : cubicPoly (1 : ℝ) 0 0 0 = (X - C (0 : ℝ)) ^ 3 := by
      rw [cubicPoly_def]
      simp
    have hroots : (cubicPoly (1 : ℝ) 0 0 0).roots = {0, 0, 0} := by
      rw [hp, pow_three, ← mul_assoc,
        roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
          (X_sub_C_ne_zero _)),
        roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
        roots_X_sub_C]
      ext x
      simp [Multiset.count_cons]
    refine ⟨?_, hroots⟩
    rw [← count_roots, hroots]
    simp
  have hqne : q ≠ 0 →
      let c₁ : ℂ := -((r : ℂ) / 2) + Complex.I * (√3 / 2 : ℂ) * (r : ℂ);
      let c₂ : ℂ := -((r : ℂ) / 2) - Complex.I * (√3 / 2 : ℂ) * (r : ℂ);
      (cubicPoly (1 : ℝ) 0 0 q).rootMultiplicity r = 1 ∧
        deriv (Real.depressedCubic 0 q) r ≠ 0 ∧
        c₁.im ≠ 0 ∧ c₂.im ≠ 0 ∧ starRingEnd ℂ c₁ = c₂ ∧ c₁ ≠ c₂ ∧
        ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).roots = {(r : ℂ), c₁, c₂} ∧
        ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).rootMultiplicity (r : ℂ) = 1 ∧
        ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).rootMultiplicity c₁ = 1 ∧
        ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).rootMultiplicity c₂ = 1 := by
    intro hq c₁ c₂
    have hΔ : 0 < depressedDelta 0 q := by
      rw [depressedDelta_def]
      positivity
    have hsum := depressedCubic_of_pos_delta hΔ
    have hcard_u : cardanoUNeg 0 q + cardanoUPos 0 q = r := by
      rw [cardanoUNeg_add_cardanoUPos, cardanoRoot_zero_p]
    have hdiff_u : cardanoUNeg 0 q - cardanoUPos 0 q = r ∨
        cardanoUNeg 0 q - cardanoUPos 0 q = -r := by
      have hs : √(depressedDelta 0 q) = |q / 2| := by
        rw [depressedDelta_def]
        simpa using Real.sqrt_sq_eq_abs (q / 2)
      rw [cardanoUNeg_def, cardanoUPos_def, hs]
      rcases le_or_gt 0 q with hqp | hqn
      · rw [abs_of_nonneg (by linarith)]
        have h1 : -q / 2 - q / 2 = -q := by ring
        have h2 : -q / 2 + q / 2 = 0 := by ring
        rw [h1, h2, Real.signedCbrt_zero, sub_zero]
        exact Or.inl rfl
      · rw [abs_of_neg (by linarith)]
        have h1 : -q / 2 - -(q / 2) = 0 := by ring
        have h2 : -q / 2 + -(q / 2) = -q := by ring
        rw [h1, h2, Real.signedCbrt_zero, zero_sub]
        exact Or.inr rfl
    dsimp only at hsum
    rcases hdiff_u with hdiff | hdiff
    · rcases hsum with ⟨_, hmR, hdr, him1, him2, hst, hne, hrc, hmC_r, hmC_1, hmC_2⟩
      have hd : ((cardanoUNeg 0 q - cardanoUPos 0 q : ℝ) : ℂ) = (r : ℂ) := by
        exact_mod_cast hdiff
      have h1eq : -(((cardanoUNeg 0 q + cardanoUPos 0 q : ℝ) : ℂ) / 2) +
            Complex.I * (√3 / 2 : ℂ) * ((cardanoUNeg 0 q - cardanoUPos 0 q : ℝ) : ℂ) = c₁ := by
        rw [hcard_u, hd]
      have h2eq : -(((cardanoUNeg 0 q + cardanoUPos 0 q : ℝ) : ℂ) / 2) -
            Complex.I * (√3 / 2 : ℂ) * ((cardanoUNeg 0 q - cardanoUPos 0 q : ℝ) : ℂ) = c₂ := by
        rw [hcard_u, hd]
      rw [hcard_u] at hmR hdr hrc hmC_r
      have h1' : -(((cardanoUNeg 0 q + cardanoUPos 0 q : ℝ) : ℂ) / 2) +
          Complex.I * (√3 / 2 : ℂ) * ((cardanoUNeg 0 q : ℂ) - (cardanoUPos 0 q : ℂ)) = c₁ := by
        simpa [Complex.ofReal_sub] using h1eq
      have h2' : -(((cardanoUNeg 0 q + cardanoUPos 0 q : ℝ) : ℂ) / 2) -
          Complex.I * (√3 / 2 : ℂ) * ((cardanoUNeg 0 q : ℂ) - (cardanoUPos 0 q : ℂ)) = c₂ := by
        simpa [Complex.ofReal_sub] using h2eq
      have him1' : c₁.im ≠ 0 := h1' ▸ him1
      have him2' : c₂.im ≠ 0 := h2' ▸ him2
      have hst' : starRingEnd ℂ c₁ = c₂ := by rw [← h1', ← h2']; exact hst
      have hne' : c₁ ≠ c₂ := by rw [← h1', ← h2']; exact hne
      have hrc' : ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).roots =
          {(r : ℂ), c₁, c₂} := by
        rw [hrc]
        congr 2
        · simpa [hcard_u] using h1'
        · congr 1; simpa [hcard_u] using h2'
      have hmC_1' :
          ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).rootMultiplicity c₁ = 1 := by
        rw [← h1']; exact hmC_1
      have hmC_2' :
          ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).rootMultiplicity c₂ = 1 := by
        rw [← h2']; exact hmC_2
      exact ⟨hmR, hdr, him1', him2', hst', hne', hrc', hmC_r, hmC_1', hmC_2'⟩
    · rcases hsum with ⟨_, hmR, hdr, him1, him2, hst, hne, hrc, hmC_r, hmC_1, hmC_2⟩
      have hd : (cardanoUNeg 0 q : ℂ) - (cardanoUPos 0 q : ℂ) = -(r : ℂ) := by
        exact_mod_cast hdiff
      have h1eq : -(((cardanoUNeg 0 q + cardanoUPos 0 q : ℝ) : ℂ) / 2) +
          Complex.I * (√3 / 2 : ℂ) * ((cardanoUNeg 0 q : ℂ) - (cardanoUPos 0 q : ℂ)) = c₂ := by
        rw [hcard_u, hd]; simp only [c₂]; ring
      have h2eq : -(((cardanoUNeg 0 q + cardanoUPos 0 q : ℝ) : ℂ) / 2) -
          Complex.I * (√3 / 2 : ℂ) * ((cardanoUNeg 0 q : ℂ) - (cardanoUPos 0 q : ℂ)) = c₁ := by
        rw [hcard_u, hd]; simp only [c₁]; ring
      rw [hcard_u] at hmR hdr hrc hmC_r
      have him1' : c₂.im ≠ 0 := h1eq ▸ him1
      have him2' : c₁.im ≠ 0 := h2eq ▸ him2
      have hconj' : starRingEnd ℂ c₁ = c₂ := by
        have hst2 : starRingEnd ℂ c₂ = c₁ := by rw [← h1eq, ← h2eq]; exact hst
        simpa using (congr_arg (starRingEnd ℂ) hst2).symm
      have hne' : c₁ ≠ c₂ := by
        rw [← h1eq, ← h2eq]
        exact Ne.symm hne
      have hrc' : ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).roots =
          {(r : ℂ), c₁, c₂} := by
        have hrc0 : ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).roots =
            {(r : ℂ), c₂, c₁} := by
          rw [hrc]
          congr 2
          · simpa [hcard_u] using h1eq
          · congr 1; simpa [hcard_u] using h2eq
        rw [hrc0]
        ext z
        simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
        ring
      have hmC_1' :
          ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).rootMultiplicity c₁ = 1 := by
        rw [← h2eq]; exact hmC_2
      have hmC_2' :
          ((cubicPoly (1 : ℝ) 0 0 q).map (algebraMap ℝ ℂ)).rootMultiplicity c₂ = 1 := by
        rw [← h1eq]; exact hmC_1
      exact ⟨hmR, hdr, him2', him1', hconj', hne', hrc', hmC_r, hmC_1', hmC_2'⟩
  exact ⟨hder_mult, hder_roots, hmono, huniq, hq0, hqne⟩

/-- Case 3: when `0 < p`, `g'` has no real root, `g` is strictly increasing on
`ℝ`, `0 < Δ`, and `g` has a unique real root `r = u_- + u_+`, which is simple, together with two
conjugate nonreal simple complex roots `-(u_- + u_+)/2 ± i * (√3 / 2) * (u_- - u_+)`. -/
theorem depressedCubic_pos_p {p : ℝ} (hp : 0 < p) (q : ℝ) :
    let uNeg := cardanoUNeg p q
    let uPos := cardanoUPos p q
    let r := uNeg + uPos
    let c₁ : ℂ := -((r : ℂ) / 2) + Complex.I * (√3 / 2 : ℂ) * (uNeg - uPos : ℂ)
    let c₂ : ℂ := -((r : ℂ) / 2) - Complex.I * (√3 / 2 : ℂ) * (uNeg - uPos : ℂ)
    (∀ z : ℝ, deriv (Real.depressedCubic p q) z ≠ 0) ∧
      (cubicPoly (1 : ℝ) 0 p q).derivative.roots = 0 ∧
      StrictMono (Real.depressedCubic p q) ∧
      0 < depressedDelta p q ∧
      (∀ z : ℝ, Real.depressedCubic p q z = 0 ↔ z = r) ∧
      (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity r = 1 ∧
      deriv (Real.depressedCubic p q) r ≠ 0 ∧
      c₁.im ≠ 0 ∧ c₂.im ≠ 0 ∧ starRingEnd ℂ c₁ = c₂ ∧ c₁ ≠ c₂ ∧
      ((cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ)).roots = {(r : ℂ), c₁, c₂} ∧
      ((cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ)).rootMultiplicity (r : ℂ) = 1 ∧
      ((cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ)).rootMultiplicity c₁ = 1 ∧
      ((cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ)).rootMultiplicity c₂ = 1 := by
  have hder_pos : ∀ z : ℝ, 0 < 3 * z ^ 2 + p := fun z ↦ by positivity
  have hder_ne : ∀ z : ℝ, deriv (Real.depressedCubic p q) z ≠ 0 := by
    intro z
    rw [deriv_depressedCubic]
    exact (hder_pos z).ne'
  have hder_poly_ne : (cubicPoly (1 : ℝ) 0 p q).derivative ≠ 0 := by
    rw [derivative_cubicPoly_one_zero]
    intro h
    have hev := congr_arg (fun P : ℝ[X] ↦ P.eval 0) h
    simp at hev
    linarith
  have hder_roots : (cubicPoly (1 : ℝ) 0 p q).derivative.roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro z hz
    rw [mem_roots hder_poly_ne, IsRoot, derivative_cubicPoly_one_zero] at hz
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hz
    exact (hder_pos z).ne' hz
  have hmono : StrictMono (Real.depressedCubic p q) :=
    Real.strictMono_depressedCubic hp.le q
  have hΔ : 0 < depressedDelta p q := by
    rw [depressedDelta_def]
    positivity
  exact ⟨hder_ne, hder_roots, hmono, hΔ, depressedCubic_of_pos_delta hΔ⟩

/-! ### Trichotomy corollary and non-vacuity examples -/

/-- Exact exclusivity and exhaustiveness of the three depressed-cubic regimes:
`(p = 0 ∨ 0 < Δ)`, `(p < 0 ∧ Δ = 0)`, and `(Δ < 0)`. -/
theorem depressedCubic_trichotomy_exclusive (p q : ℝ) :
    ((p = 0 ∨ 0 < depressedDelta p q) ∨
        (p < 0 ∧ depressedDelta p q = 0) ∨
        depressedDelta p q < 0) ∧
      ¬ ((p = 0 ∨ 0 < depressedDelta p q) ∧ (p < 0 ∧ depressedDelta p q = 0)) ∧
      ¬ ((p = 0 ∨ 0 < depressedDelta p q) ∧ depressedDelta p q < 0) ∧
      ¬ ((p < 0 ∧ depressedDelta p q = 0) ∧ depressedDelta p q < 0) := by
  have hΔ_lt_imp_p : depressedDelta p q < 0 → p < 0 := by
    intro hΔ
    rw [depressedDelta_def] at hΔ
    have hq : 0 ≤ (q / 2) ^ 2 := sq_nonneg _
    have hp3 : (p / 3) ^ 3 < 0 := by linarith
    by_contra hp_nn
    push Not at hp_nn
    have : 0 ≤ (p / 3) ^ 3 := pow_nonneg (by linarith) 3
    linarith
  have hΔ_zero_of_nonneg : 0 ≤ p → depressedDelta p q = 0 → p = 0 := by
    intro hp hΔ
    rw [depressedDelta_def] at hΔ
    have hp3 : 0 ≤ (p / 3) ^ 3 := pow_nonneg (by linarith) 3
    have hq2 : 0 ≤ (q / 2) ^ 2 := sq_nonneg _
    have hp3_zero : (p / 3) ^ 3 = 0 := by linarith
    have hp3' : p / 3 = 0 := eq_zero_of_pow_eq_zero hp3_zero
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases lt_trichotomy (depressedDelta p q) 0 with hneg | hzero | hpos
    · exact Or.inr (Or.inr hneg)
    · rcases lt_or_ge p 0 with hp | hp
      · exact Or.inr (Or.inl ⟨hp, hzero⟩)
      · exact Or.inl (Or.inl (hΔ_zero_of_nonneg hp hzero))
    · exact Or.inl (Or.inr hpos)
  · rintro ⟨hp | hΔ, hp', hΔ'⟩ <;> linarith
  · rintro ⟨rfl | hΔ, hΔ'⟩
    · exact absurd (hΔ_lt_imp_p hΔ') (lt_irrefl 0)
    · linarith
  · rintro ⟨⟨_, hΔ⟩, hΔ'⟩
    linarith

/-- Root-set trichotomy for the depressed cubic:
1. `p = 0 ∨ 0 < Δ`: `g` has exactly one real root, equal to `u_+ + u_-`;
2. `p < 0 ∧ Δ = 0`: `g` has exactly two distinct real roots `3q/p = 2(-q/2)^(1/3)` and
   `-3q/(2p) = -(-q/2)^(1/3)`;
3. `Δ < 0`: `p < 0` and `g` has exactly three distinct real roots `z₁ < z₂ < z₀` given by the
   trigonometric formula `depressedTrigRoot`. -/
theorem depressedCubic_trichotomy_rootSet (p q : ℝ) :
    ((p = 0 ∨ 0 < depressedDelta p q) →
        {z : ℝ | Real.depressedCubic p q z = 0} = {cardanoUPos p q + cardanoUNeg p q}) ∧
      ((p < 0 ∧ depressedDelta p q = 0) →
        3 * q / p = 2 * Real.signedCbrt (-q / 2) ∧
          -3 * q / (2 * p) = -Real.signedCbrt (-q / 2) ∧
          3 * q / p ≠ -3 * q / (2 * p) ∧
          {z : ℝ | Real.depressedCubic p q z = 0} = {3 * q / p, -3 * q / (2 * p)}) ∧
      (depressedDelta p q < 0 →
        p < 0 ∧
          depressedTrigRoot p q 1 < depressedTrigRoot p q 2 ∧
          depressedTrigRoot p q 2 < depressedTrigRoot p q 0 ∧
          {z : ℝ | Real.depressedCubic p q z = 0} =
            {depressedTrigRoot p q 1, depressedTrigRoot p q 2, depressedTrigRoot p q 0}) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (rfl | hΔ)
    · have h := (depressedCubic_zero_p q).2.2.2.1
      ext z
      rw [Set.mem_ofPred_eq, h, Set.mem_singleton_iff, add_comm, cardanoUNeg_add_cardanoUPos,
        cardanoRoot_zero_p]
    · have h : ∀ z : ℝ, Real.depressedCubic p q z = 0 ↔
          z = cardanoUNeg p q + cardanoUPos p q := (depressedCubic_of_pos_delta hΔ).1
      ext z
      rw [Set.mem_ofPred_eq, h, Set.mem_singleton_iff, add_comm]
  · rintro ⟨hp, hΔ⟩
    rcases depressedCubic_neg_p_zero_delta hp hΔ with
      ⟨_, h1, h2, hne, _, _, _, hset, _, _, _⟩
    exact ⟨h1, h2, hne, hset⟩
  · intro hΔ
    have hp : p < 0 := by
      rw [depressedDelta_def] at hΔ
      have hq : 0 ≤ (q / 2) ^ 2 := sq_nonneg _
      have hp3 : (p / 3) ^ 3 < 0 := by linarith
      by_contra hp_nn
      push Not at hp_nn
      have : 0 ≤ (p / 3) ^ 3 := pow_nonneg (by linarith) 3
      linarith
    rcases depressedCubic_neg_p_neg_delta hp hΔ with
      ⟨_, h1, h2, h3, h4, _, _, _, _, _, _, _, _, _, hset, _⟩
    exact ⟨hp, h1.trans h2, h3.trans h4, hset⟩

/-! ### Non-vacuity examples for each branch of `\label{c:roots}` -/

/-- Non-vacuity example for Branch 1 (`p = 0 ∨ 0 < Δ`) of `depressedCubic_trichotomy_rootSet`:
for `p = 0, q = -8`, `g(z) = z^3 - 8` has unique real root `2`. -/
example :
    ((0 : ℝ) = 0 ∨ 0 < depressedDelta 0 (-8)) ∧
      {z : ℝ | Real.depressedCubic 0 (-8) z = 0} = {2} := by
  refine ⟨Or.inl rfl, ?_⟩
  have h := (depressedCubic_trichotomy_rootSet 0 (-8)).1 (Or.inl rfl)
  rw [h, add_comm, cardanoUNeg_add_cardanoUPos, cardanoRoot_zero_p]
  have h8 : Real.signedCbrt (-(-8 : ℝ)) = 2 := by
    rw [show -(-8 : ℝ) = 2 ^ 3 by norm_num, Real.signedCbrt_cube]
  rw [h8]

/-- Non-vacuity example for Branch 1 (`0 < Δ` with `p < 0`) of
`depressedCubic_trichotomy_rootSet`: for `p = -3, q = -4`, `Δ = 3 > 0` and
`cardanoUPos (-3) (-4) + cardanoUNeg (-3) (-4)` is the unique real root. -/
example :
    0 < depressedDelta (-3) (-4) ∧
      {z : ℝ | Real.depressedCubic (-3) (-4) z = 0} =
        {cardanoUPos (-3) (-4) + cardanoUNeg (-3) (-4)} := by
  have hΔ : 0 < depressedDelta (-3) (-4) := by
    rw [depressedDelta_def]
    norm_num
  exact ⟨hΔ, (depressedCubic_trichotomy_rootSet (-3) (-4)).1 (Or.inr hΔ)⟩

/-- Non-vacuity example for Branch 2 (`p < 0 ∧ Δ = 0`) of `depressedCubic_trichotomy_rootSet`:
for `p = -3, q = 2`, `Δ = 0` and `g(z) = z^3 - 3z + 2` has exact real root set `{-2, 1}` with
`-2` simple and `1` double. -/
example :
    (((-3 : ℝ) < 0 ∧ depressedDelta (-3) 2 = 0) ∧
      {z : ℝ | Real.depressedCubic (-3) 2 z = 0} = {-2, 1}) ∧
      (cubicPoly (1 : ℝ) 0 (-3) 2).rootMultiplicity (-2) = 1 ∧
      (cubicPoly (1 : ℝ) 0 (-3) 2).rootMultiplicity 1 = 2 := by
  have hΔ : depressedDelta (-3) 2 = 0 := by rw [depressedDelta_def]; norm_num
  have hp : (-3 : ℝ) < 0 := by norm_num
  have h := (depressedCubic_trichotomy_rootSet (-3) 2).2.1 ⟨hp, hΔ⟩
  have hdeg := depressedCubic_neg_p_zero_delta hp hΔ
  have h1 : (3 * (2 : ℝ) / (-3)) = -2 := by norm_num
  have h2 : (-3 * (2 : ℝ) / (2 * (-3))) = 1 := by norm_num
  have hset : {z : ℝ | Real.depressedCubic (-3) 2 z = 0} = {-2, 1} := by
    rw [h.2.2.2, h1, h2]
  have hm1 : (cubicPoly (1 : ℝ) 0 (-3) 2).rootMultiplicity (-2) = 1 := by
    rw [← h1]
    exact hdeg.2.2.2.2.1
  have hm2 : (cubicPoly (1 : ℝ) 0 (-3) 2).rootMultiplicity 1 = 2 := by
    have hm2' := hdeg.2.2.2.2.2.2.1
    rw [h2] at hm2'
    exact hm2'
  exact ⟨⟨⟨hp, hΔ⟩, hset⟩, hm1, hm2⟩

/-- Non-vacuity example for Branch 3 (`Δ < 0`) of `depressedCubic_trichotomy_rootSet`:
for `p = -3, q = 0`, `Δ = -1 < 0` and `g(z) = z^3 - 3z` has exact real root set
`{-√3, 0, √3}`. -/
example :
    depressedDelta (-3) 0 < 0 ∧
      {z : ℝ | Real.depressedCubic (-3) 0 z = 0} = {-√3, 0, √3} := by
  have hΔ : depressedDelta (-3) 0 < 0 := by
    rw [depressedDelta_def]
    norm_num
  have hθ : depressedTrigAngle (-3) 0 = Real.pi / 2 := by
    rw [depressedTrigAngle_def]
    simp
  have hr1 : depressedTrigRoot (-3) 0 1 = -√3 := by
    rw [depressedTrigRoot_def, hθ]
    have ha : -(-3 : ℝ) / 3 = 1 := by norm_num
    rw [ha, Real.one_rpow]
    have hang : (Real.pi / 2 + 2 * (1 : ℕ) * Real.pi) / 3 = Real.pi - Real.pi / 6 := by
      push_cast; ring
    rw [hang, Real.cos_pi_sub, Real.cos_pi_div_six]
    ring
  have hr2 : depressedTrigRoot (-3) 0 2 = 0 := by
    rw [depressedTrigRoot_def, hθ]
    have ha : -(-3 : ℝ) / 3 = 1 := by norm_num
    rw [ha, Real.one_rpow]
    have hang : (Real.pi / 2 + 2 * (2 : ℕ) * Real.pi) / 3 = Real.pi / 2 + Real.pi := by
      push_cast; ring
    have hcos32 : Real.cos (Real.pi / 2 + Real.pi) = 0 := by
      rw [Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    rw [hang, hcos32]
    ring
  have hr0 : depressedTrigRoot (-3) 0 0 = √3 := by
    rw [depressedTrigRoot_def, hθ]
    have ha : -(-3 : ℝ) / 3 = 1 := by norm_num
    rw [ha, Real.one_rpow]
    have hang : (Real.pi / 2 + 2 * (0 : ℕ) * Real.pi) / 3 = Real.pi / 6 := by
      push_cast; ring
    rw [hang, Real.cos_pi_div_six]
    ring
  have h := (depressedCubic_trichotomy_rootSet (-3) 0).2.2 hΔ
  rw [hr1, hr2, hr0] at h
  exact ⟨hΔ, h.2.2.2⟩

end Papers.arxiv_2302_10731

end
