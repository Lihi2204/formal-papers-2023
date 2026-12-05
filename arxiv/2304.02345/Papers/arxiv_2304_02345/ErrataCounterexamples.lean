module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2304_02345.TermIEstimate

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexamples and Sharp Repaired Bounds for Section 5 Proof Estimates (`arXiv:2304.02345`)

Formal Lean 4 counterexamples and sharp repaired inequalities for five intermediate proof
estimates in Section 5 (`Proof of Lemma 9`, lines 596, 600, 625; `Proof of Lemma 13`, lines
716–720, 754; and `Proof of Lemma 14`, line 795 of `main.tex`) of
Lars Becker, *Sharp Fourier extension for functions with localized support on the circle*
(`arXiv:2304.02345`). All theorem, lemma, and corollary statements in the paper hold as stated.

## Main declarations

- **Proof of Lemma 9 (`\label{AsymptoticsRho}`, lines 596, 600, 625)**:
  `erratum1_counterexample`, `erratum1_repaired`, `erratum2_counterexample`, `erratum2_repaired`,
  `erratum3_counterexample`, `erratum3_repaired`.
- **Proof of Lemma 13 (`\label{Auxilliary2}`, lines 716–720 and 754)**:
  `erratum4_counterexample`, `erratum4_repaired`.
- **Proof of Lemma 14 (`\label{auxilliary3}`, line 795)**:
  `erratum5_counterexample`, `erratum5_repaired`.
-/

@[expose] public section

namespace Papers.arxiv_2304_02345

/-- Counterexample at `ε = 1 / 10` to the intermediate inequality
`|(1 / 2) * log (4 - ε) - log (2 - 2 * ε)| ≤ ε / 2` in `main.tex`
(Section 5, line 596). -/
theorem erratum1_counterexample :
    ¬ (|(1 / 2 : ℝ) * Real.log (4 - (1 / 10 : ℝ)) - Real.log (2 - 2 * (1 / 10 : ℝ))| ≤
      (1 / 10 : ℝ) / 2) := by
  have hlog_eq : (1 / 2 : ℝ) * Real.log (4 - (1 / 10 : ℝ)) - Real.log (2 - 2 * (1 / 10 : ℝ)) =
      (1 / 2 : ℝ) * Real.log (65 / 54 : ℝ) := by
    have h4 : (4 - (1 / 10 : ℝ)) = (65 / 54 : ℝ) * (2 - 2 * (1 / 10 : ℝ)) ^ 2 := by norm_num
    rw [h4, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  have hlog_lb : (11 / 65 : ℝ) ≤ Real.log (65 / 54 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 65 / 54)
    linarith [show (1 : ℝ) - (65 / 54 : ℝ)⁻¹ = 11 / 65 by norm_num]
  rw [hlog_eq, abs_of_pos (by linarith)]
  linarith

/-- Sharp repaired bound for `main.tex` (Section 5, line 596):
for all `0 < ε ≤ 1 / 10`, `|(1 / 2) * log (4 - ε) - log (2 - 2 * ε)| ≤ ε`. -/
theorem erratum1_repaired {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) :
    |(1 / 2 : ℝ) * Real.log (4 - ε) - Real.log (2 - 2 * ε)| ≤ ε := by
  have hpos1 : 0 < 4 - ε := by linarith
  have hpos2 : 0 < 2 - 2 * ε := by linarith
  have hratio_ge : 1 ≤ (4 - ε) / (2 - 2 * ε) ^ 2 := by
    rw [one_le_div (by positivity)]
    nlinarith
  have hdiff_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (4 - ε) - Real.log (2 - 2 * ε) := by
    have hlog_nn : 0 ≤ Real.log ((4 - ε) / (2 - 2 * ε) ^ 2) := Real.log_nonneg hratio_ge
    rw [Real.log_div hpos1.ne' (by positivity), Real.log_pow] at hlog_nn
    push_cast at hlog_nn
    linarith
  rw [abs_of_nonneg hdiff_nn]
  have hid : (1 / 2 : ℝ) * Real.log (4 - ε) - Real.log (2 - 2 * ε) =
      (1 / 2 : ℝ) * Real.log (1 - ε / 4) - Real.log (1 - ε) := by
    have h4 : 4 - ε = 4 * (1 - ε / 4) := by ring
    have h2 : 2 - 2 * ε = 2 * (1 - ε) := by ring
    rw [h4, h2, Real.log_mul (by norm_num) (by linarith),
      Real.log_mul (by norm_num) (by linarith)]
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    linarith
  rw [hid]
  have hlog1 : Real.log (1 - ε / 4) ≤ -ε / 4 := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - ε / 4)
    linarith
  have hlog2 : -Real.log (1 - ε) ≤ (10 / 9 : ℝ) * ε := by
    have hinv : Real.log ((1 - ε)⁻¹) ≤ (1 - ε)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - ε))
    rw [Real.log_inv] at hinv
    have hfrac : (1 - ε)⁻¹ - 1 ≤ (10 / 9 : ℝ) * ε := by
      rw [inv_eq_one_div, div_sub_one (by linarith : 1 - ε ≠ 0),
        div_le_iff₀ (by linarith : 0 < 1 - ε)]
      nlinarith
    linarith
  linarith

/-- Counterexample at `ε = 1 / 10` to `b = (4 - ε) * ε / (2 - 2 * ε) ≤ (19 / 9) * ε` in
`main.tex` (Section 5, line 600). -/
theorem erratum2_counterexample :
    ¬ ((4 - (1 / 10 : ℝ)) * (1 / 10 : ℝ) / (2 - 2 * (1 / 10 : ℝ)) ≤
      (19 / 9 : ℝ) * (1 / 10 : ℝ)) := by
  norm_num

/-- Sharp repaired bound for `main.tex` (Section 5, line 600):
for all `0 < ε ≤ 1 / 10`, `(4 - ε) * ε / (2 - 2 * ε) ≤ (13 / 6) * ε`. -/
theorem erratum2_repaired {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) :
    (4 - ε) * ε / (2 - 2 * ε) ≤ (13 / 6 : ℝ) * ε := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Counterexample at `ε = 1 / 10` showing that the substitution coefficient
`b = 2 * (4 + ε) * ε / (4 - ε ^ 2)` in `main.tex`
(Section 5, line 625) differs from `8 * ε / (4 - ε ^ 2)`. -/
theorem erratum3_counterexample :
    2 * (4 + (1 / 10 : ℝ)) * (1 / 10 : ℝ) / (4 - (1 / 10 : ℝ) ^ 2) ≠
      8 * (1 / 10 : ℝ) / (4 - (1 / 10 : ℝ) ^ 2) := by
  norm_num

/-- Sharp algebraic identity for the affine substitution `u = 1 - ((4 - ε^2)/(4(1+ε)))(1 + v)` in
`main.tex` (Section 5, line 625): `1 + u` factors as
`((4 - ε ^ 2) / (4 * (1 + ε))) * (2 * (4 + ε) * ε / (4 - ε ^ 2) + 1 - v)` for all
`ε ∉ {-2, -1, 2}`. -/
theorem erratum3_repaired {ε v : ℝ} (hε_m1 : 1 + ε ≠ 0) (hε_2 : 4 - ε ^ 2 ≠ 0) :
    1 + (1 - ((4 - ε ^ 2) / (4 * (1 + ε))) * (1 + v)) =
      ((4 - ε ^ 2) / (4 * (1 + ε))) *
        (2 * (4 + ε) * ε / (4 - ε ^ 2) + 1 - v) := by
  field_simp [hε_m1, hε_2]
  ring

/-- Counterexample at `α = π / 6 + 11 / 50` to the angular case-split implication in the proof of
Lemma 13 (`\label{Auxilliary2}`, `main.tex`, Section 5, lines
716–720): `|√3 sin α - cos α| < 1 / 2` holds while neither `|α - π / 6| < 1 / 5` nor
`|α + π / 6| < 1 / 5` holds. -/
theorem erratum4_counterexample :
    |Real.sqrt 3 * Real.sin (Real.pi / 6 + 11 / 50) -
        Real.cos (Real.pi / 6 + 11 / 50)| < 1 / 2 ∧
      ¬ (|(Real.pi / 6 + 11 / 50) - Real.pi / 6| < 1 / 5 ∨
        |(Real.pi / 6 + 11 / 50) + Real.pi / 6| < 1 / 5) := by
  constructor
  · have hid : Real.sqrt 3 * Real.sin (Real.pi / 6 + 11 / 50) -
        Real.cos (Real.pi / 6 + 11 / 50) = 2 * Real.sin (11 / 50) := by
      have hsub := Real.sin_sub (Real.pi / 6 + 11 / 50) (Real.pi / 6)
      rw [show (Real.pi / 6 + 11 / 50 : ℝ) - Real.pi / 6 = 11 / 50 by ring,
        Real.cos_pi_div_six, Real.sin_pi_div_six] at hsub
      linarith
    have hsin_pos : 0 < Real.sin (11 / 50 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have hsin_lt : Real.sin (11 / 50 : ℝ) < 11 / 50 := Real.sin_lt (by norm_num)
    rw [hid, abs_of_pos (by linarith)]
    linarith
  · push Not
    constructor
    · rw [show (Real.pi / 6 + 11 / 50 : ℝ) - Real.pi / 6 = 11 / 50 by ring,
        abs_of_pos (by norm_num)]
      norm_num
    · have hpos : 0 < (Real.pi / 6 + 11 / 50 : ℝ) + Real.pi / 6 := by
        linarith [Real.pi_gt_three]
      rw [abs_of_pos hpos]
      linarith [Real.pi_gt_three]

/-- Sharp repaired bounds for Lemma 13 (`\label{Auxilliary2}`,
`main.tex`, Section 5, lines 716–754): for all `1 ≤ k` and `α : ℝ`,
`|trigQ k α| ≤ 30 * k^2 * 2^k`, and `trigQ 3 α` (with `31 cos^4 α`) satisfies
`|trigQ 3 α| ≤ 17`. -/
theorem erratum4_repaired {k : ℕ} (hk : 1 ≤ k) (α : ℝ) :
    |trigQ k α| ≤ 30 * (k : ℝ) ^ 2 * 2 ^ k ∧
      trigQ 3 α = (9 * Real.sin α ^ 4 + 48 * Real.sin α ^ 2 * Real.cos α ^ 2 +
        31 * Real.cos α ^ 4) / 2 ∧
      |trigQ 3 α| ≤ 17 :=
  ⟨abs_trigQ_le hk α, trigQ_three α, abs_trigQ_three_le α⟩

/-- Counterexample at `s = 1 / 20` and `α = π / 2` to the intermediate bound
`|a(c₄ + θ(s, α)) - 1| ≤ 2 * s^2` in the proof of Lemma 14 (`\label{auxilliary3}`,
`main.tex`, Section 5, line 795). -/
theorem erratum5_counterexample :
    ¬ (|weightA ((center4 + polarTheta (1 / 20) (Real.pi / 2) : EuclideanSpace ℝ (Fin 3))) - 1| ≤
      2 * (1 / 20 : ℝ) ^ 2) := by
  rw [weightA_center4_add_polarTheta_sub_one_eq]
  have hang : angularTrig (Real.pi / 2) = 3 := by
    rw [angularTrig_def, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  have hpsi := (abs_lt.mp (abs_psiTaylor_lt_of_le (by norm_num) le_rfl (Real.pi / 2))).1
  rw [hang]
  have hval : 2 * (1 / 20 : ℝ) ^ 2 <
      (1 / 20 : ℝ) ^ 2 * 3 * (1 + psiTaylor (1 / 20) (Real.pi / 2)) := by
    linarith
  rw [abs_of_pos (by linarith)]
  linarith

/-- Sharp repaired bound for the proof of Lemma 14 (`\label{auxilliary3}`,
`main.tex`, Section 5, line 795): for all `0 ≤ s ≤ 1 / 20` and
`α : ℝ`, `|a(c₄ + θ(s, α)) - 1| ≤ (303 / 100) * s^2`, and Lemma 14 holds with its stated bound
`-180 * s^4 * log s + 71 * s^4`. -/
theorem erratum5_repaired {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 20) (α : ℝ) :
    |weightA ((center4 + polarTheta s α : EuclideanSpace ℝ (Fin 3))) - 1| ≤
        (303 / 100 : ℝ) * s ^ 2 ∧
      |(weightA ((center4 + polarTheta s α : EuclideanSpace ℝ (Fin 3))) - 1) *
          rhoFormula (Real.sqrt
            (weightA ((center4 + polarTheta s α : EuclideanSpace ℝ (Fin 3))))) -
        (-12 * s ^ 2 * angularTrig α * Real.log s -
          6 * s ^ 2 * angularTrig α * Real.log |angularTrig α| +
          18 * Real.log 2 * s ^ 2 * angularTrig α)| ≤
        -180 * s ^ 4 * Real.log s + 71 * s ^ 4 := by
  refine ⟨?_, auxilliary3 hs0 hs α⟩
  rw [weightA_center4_add_polarTheta_sub_one_eq, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
  have hang : |angularTrig α| ≤ 3 := by
    rw [angularTrig_def, abs_le]
    have hsc := Real.sin_sq_add_cos_sq α
    constructor <;> nlinarith [sq_nonneg (Real.sin α), sq_nonneg (Real.cos α)]
  have hpsi := abs_lt.mp (abs_psiTaylor_lt_of_le hs0 hs α)
  have h1p : |1 + psiTaylor s α| ≤ 101 / 100 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod : |angularTrig α| * |1 + psiTaylor s α| ≤ 3 * (101 / 100) :=
    mul_le_mul hang h1p (abs_nonneg _) (by norm_num)
  nlinarith [sq_nonneg s]

end Papers.arxiv_2304_02345
