module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Integral representations
   and zeros of the Lommel function and the hypergeometric $_1F_2$ function", arXiv:2312.00426v3,
   https://arxiv.org/abs/2312.00426v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GeneralizedOneTwo
public import Papers.arxiv_2312_00426.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2312_00426.Hypergeometric1F2LP
import Papers.arxiv_2312_00426.Hypergeometric1F2Zeros

/-!
# Pólya--Hille Proposition and Laguerre--Pólya Regions (`arXiv:2312.00426v3`, Section 4)

Formalization of the Pólya--Hille Proposition (`Lommel.tex:518-520`) and Proposition `\ref{reg}`
/ Figure `\ref{fig3}` (`Lommel.tex:533-543`) for `₁F₂(a₁; b₁, b₂; z)` from Federico Zullo's
*Integral representations and zeros of the Lommel function and the hypergeometric $_1F_2$ function*
(`arXiv:2312.00426v3`).

## Main declarations

* `Papers.arxiv_2312_00426.polya_hille_only_real_zeros_band1`: for `ν = 1 / 2` and
  `μ ∈ (-5 / 2, -1 / 2)`, every complex zero `w` of `₁F₂(1; (μ - ν + 3)/2, (μ + ν + 3)/2; z)`
  satisfies `w.im = 0 ∧ w.re < 0`.
* `Papers.arxiv_2312_00426.polya_hille_only_real_zeros_band2`: for `ν = 1 / 2` and
  `μ ∈ (-7 / 2, -5 / 2)`, every complex zero `w` satisfies `w.im = 0`.
* `Papers.arxiv_2312_00426.polya_hille_only_complex_zeros`: for `ν = 1 / 2` and `μ > 1 / 2`,
  `₁F₂` is strictly positive on `ℝ` and every complex zero satisfies `w.im ≠ 0`.
* `Papers.arxiv_2312_00426.polya_hille_infinitely_many_real_zeros`: for `ν = 1 / 2` and
  `μ < 1 / 2` outside the nonpositive-integer lower-parameter poles `μ = -5 / 2 - k` (`k : ℕ`),
  `₁F₂` has unbounded-below (hence infinitely many) negative real zeros.
* `Papers.arxiv_2312_00426.InLPRegionText`, `Papers.arxiv_2312_00426.InLPRegionOpen`,
  `Papers.arxiv_2312_00426.InLPRegionClosed`: the literal text region, the Figure 3 open
  trapezoids (`b₁ + b₂ < 7 / 2` at `δ = 1 / 2`), and their closure in `(0, ∞)²`.
* `Papers.arxiv_2312_00426.prop_reg_open`, `Papers.arxiv_2312_00426.prop_reg_repaired`,
  `Papers.arxiv_2312_00426.prop_reg_text_formula_strict_subset`,
  `Papers.arxiv_2312_00426.prop_reg_a1_eq_one_necessary`: proof of `LaguerrePolyaPlus` on
  `InLPRegionOpen` and `InLPRegionClosed` for `a₁ = 1`, proof that `(5 / 4, 2)` lies in Figure 3
  and `LP⁺` while failing `b₁ + b₂ < 5 / 2 + 1 / 2 = 3`, and verification that the `a₁ = 1`
  hypothesis stated at `Lommel.tex:533` cannot be omitted (`(a₁, b₁, b₂) = (1 / 2, 5 / 4, 13 / 8)`).

## Source correspondence

* `Lommel.tex:518-520` (Pólya--Hille Proposition): `polya_hille_only_real_zeros_band1`,
  `polya_hille_only_real_zeros_band2`, `polya_hille_only_complex_zeros`,
  `polya_hille_infinitely_many_real_zeros`, `polya_hille_proposition`.
* `Lommel.tex:533-543` (`\label{reg}`, Figure `\ref{fig3}`): `InLPRegionText`, `InLPRegionOpen`,
  `InLPRegionClosed`, `prop_reg_open`, `prop_reg_repaired`, `prop_reg_text_formula_strict_subset`,
  `prop_reg_a1_eq_one_necessary`.

## Formalization notes

* `Lommel.tex:519-520`: for `ν = 1 / 2` and `μ < 1 / 2`, lower parameters hit `-ℕ` at
  `μ = -5 / 2 - k` (`k : ℕ`).
* `Lommel.tex:533-543`: with `a₁ = 1` fixed at `Lommel.tex:533`, the displayed boundary
  `b₁ + b₂ = 5 / 2 + δ` yields `b₁ + b₂ = 3` at `δ = 1 / 2` rather than `5 / 2 + 2 * δ = 7 / 2`
  as depicted in Figure `\ref{fig3}` (`prop_reg_text_formula_strict_subset`).
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped Real

namespace Papers.arxiv_2312_00426

/-! ### 1. Pólya--Hille Proposition (`Lommel.tex:518-520`) -/

private lemma real_pos_add_nat_ne_zero' {b : ℝ} (hb : 0 < b) (n : ℕ) : b + n ≠ 0 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private lemma real_neg_half_band_add_nat_ne_zero {b : ℝ} (hlo : -1 / 2 < b) (hhi : b < 0)
    (n : ℕ) : b + n ≠ 0 := by
  rcases n with _ | k
  · simpa using hhi.ne
  · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    push_cast
    linarith

private lemma polyaHille_nu_half_symm (μ : ℝ) (z : ℂ) :
    Complex.hypergeometric1F2 1 ((((μ + 1 : ℝ) : ℂ) - 1 / 2 + 3) / 2)
        ((((μ + 1 : ℝ) : ℂ) + 1 / 2 + 3) / 2) z =
      Complex.hypergeometric1F2 1 ((((μ : ℂ) - 1 / 2 + 3) / 2) + 1)
        (((μ : ℂ) + 1 / 2 + 3) / 2) z := by
  rw [Complex.hypergeometric1F2_symm_lower]
  congr 2 <;> push_cast <;> ring

private lemma real_polyaHille_nu_half_symm (μ x : ℝ) :
    Real.hypergeometric1F2 1 (((μ + 1) - 1 / 2 + 3) / 2) (((μ + 1) + 1 / 2 + 3) / 2) x =
      Real.hypergeometric1F2 1 ((μ - 1 / 2 + 3) / 2 + 1) ((μ + 1 / 2 + 3) / 2) x := by
  rw [Real.hypergeometric1F2_symm_lower]
  congr 2 <;> ring

private lemma polyaHille_band1_inner {μ : ℝ} (hlo : -3 / 2 ≤ μ) (hhi : μ < -1 / 2) :
    (∀ w : ℂ,
      Complex.hypergeometric1F2 1 (((μ : ℂ) - 1 / 2 + 3) / 2)
          (((μ : ℂ) + 1 / 2 + 3) / 2) w = 0 →
        w.im = 0 ∧ w.re < 0) ∧
    (∃ w₀ : ℂ,
      Complex.hypergeometric1F2 1 (((μ : ℂ) - 1 / 2 + 3) / 2)
        (((μ : ℂ) + 1 / 2 + 3) / 2) w₀ = 0) := by
  rcases eq_or_lt_of_le hlo with rfl | hgt
  · have hb1 : ((((-3 / 2 : ℝ) : ℂ) - 1 / 2 + 3) / 2) = (1 / 2 : ℂ) := by norm_num
    have hb2 : ((((-3 / 2 : ℝ) : ℂ) + 1 / 2 + 3) / 2) = (1 : ℂ) := by norm_num
    rw [hb1, hb2]
    obtain ⟨hz, hunb⟩ := hypergeometric1F2_half_one_zeros
    obtain ⟨x₀, _, _, hx₀⟩ := hunb 0
    exact ⟨fun w hw ↦ ⟨(hz w hw).1, (hz w hw).2.1⟩, ⟨(x₀ : ℂ), hx₀⟩⟩
  · have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
    have hν_lo : |μ + 1| < |(1 / 2 : ℝ)| := by
      rw [h12, abs_lt]
      constructor <;> linarith
    have hν_hi : |(1 / 2 : ℝ)| < μ + 2 := by
      rw [h12]
      linarith
    obtain ⟨hz, _, hk, _⟩ := corhy4_hypergeometric1F2 hgt hhi hν_lo hν_hi
    push_cast at hz hk
    obtain ⟨x₀, ⟨_, hx₀⟩, _⟩ := hk 0
    exact ⟨fun w hw ↦ ⟨(hz w hw).1, (hz w hw).2.1⟩, ⟨(x₀ : ℂ), hx₀⟩⟩

private lemma polyaHille_band1_neg_zeros {μ : ℝ} (hlo : -5 / 2 < μ) (hhi : μ < -1 / 2) :
    (∀ w : ℂ,
      Complex.hypergeometric1F2 1 (((μ : ℂ) - 1 / 2 + 3) / 2)
          (((μ : ℂ) + 1 / 2 + 3) / 2) w = 0 →
        w.im = 0 ∧ w.re < 0) ∧
    (∃ w₀ : ℂ,
      Complex.hypergeometric1F2 1 (((μ : ℂ) - 1 / 2 + 3) / 2)
        (((μ : ℂ) + 1 / 2 + 3) / 2) w₀ = 0) := by
  by_cases hmid : -3 / 2 ≤ μ
  · exact polyaHille_band1_inner hmid hhi
  · push Not at hmid
    let b₁ : ℝ := (μ - 1 / 2 + 3) / 2
    let b₂ : ℝ := (μ + 1 / 2 + 3) / 2
    have hb₁_pos : 0 < b₁ := by dsimp [b₁]; linarith
    have hb₂_pos : 0 < b₂ := by dsimp [b₂]; linarith
    have hb₁ : ∀ n : ℕ, b₁ + n ≠ 0 := real_pos_add_nat_ne_zero' hb₁_pos
    have hb₂ : ∀ n : ℕ, b₂ + n ≠ 0 := real_pos_add_nat_ne_zero' hb₂_pos
    obtain ⟨hzeros', hex'⟩ := polyaHille_band1_inner (μ := μ + 1) (by linarith) (by linarith)
    have hzeros : ∀ w : ℂ,
        Complex.hypergeometric1F2 1 ((b₁ : ℂ) + 1) (b₂ : ℂ) w = 0 → w.im = 0 ∧ w.re < 0 := by
      intro w hw
      apply hzeros' w
      have hsymm := polyaHille_nu_half_symm μ w
      have hb1c : (((μ : ℂ) - 1 / 2 + 3) / 2) = (b₁ : ℂ) := by dsimp [b₁]; push_cast; ring
      have hb2c : (((μ : ℂ) + 1 / 2 + 3) / 2) = (b₂ : ℂ) := by dsimp [b₂]; push_cast; ring
      rw [hb1c, hb2c] at hsymm
      exact hsymm.trans hw
    have hex : ∃ w₀ : ℂ, Complex.hypergeometric1F2 1 ((b₁ : ℂ) + 1) (b₂ : ℂ) w₀ = 0 := by
      obtain ⟨w₀, hw₀⟩ := hex'
      refine ⟨w₀, ?_⟩
      have hsymm := polyaHille_nu_half_symm μ w₀
      have hb1c : (((μ : ℂ) - 1 / 2 + 3) / 2) = (b₁ : ℂ) := by dsimp [b₁]; push_cast; ring
      have hb2c : (((μ : ℂ) + 1 / 2 + 3) / 2) = (b₂ : ℂ) := by dsimp [b₂]; push_cast; ring
      rw [hb1c, hb2c] at hsymm
      exact hsymm.symm.trans hw₀
    have him : ∀ w : ℂ, Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) w = 0 → w.im = 0 :=
      hypergeometric1F2_zeros_real_shift_down hb₁ hb₂ hex hzeros
    have hneg_re : ∀ w : ℂ,
        Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) w = 0 → w.im = 0 ∧ w.re < 0 := by
      intro w hw
      have hw_im := him w hw
      refine ⟨hw_im, ?_⟩
      by_contra hge
      push Not at hge
      have hweq : w = (w.re : ℂ) := Complex.ext rfl hw_im
      have hr0 : Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) (w.re : ℂ) = 0 := hweq ▸ hw
      have hofR : Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) (w.re : ℂ) =
          (Real.hypergeometric1F2 1 b₁ b₂ w.re : ℂ) := by
        simpa using Real.complex_hypergeometric1F2_ofReal 1 b₁ b₂ w.re
      rw [hofR, Complex.ofReal_eq_zero] at hr0
      exact (Real.hypergeometric1F2_pos_of_nonneg zero_le_one hb₁_pos hb₂_pos hge).ne' hr0
    have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
    have hν_lo : |(μ + 1) + 1| < |(1 / 2 : ℝ)| := by
      rw [h12, abs_lt]
      constructor <;> linarith
    have hν_hi : |(1 / 2 : ℝ)| < (μ + 1) + 2 := by
      rw [h12]
      linarith
    obtain ⟨_, _, hk4, _⟩ :=
      corhy4_hypergeometric1F2 (μ := μ + 1) (ν := 1 / 2) (by linarith) (by linarith) hν_lo hν_hi
    push_cast at hk4
    have hunb' : ∀ M : ℝ, ∃ x : ℝ, x < M ∧ x < 0 ∧ Real.hypergeometric1F2 1 (b₁ + 1) b₂ x = 0 := by
      intro M
      let k : ℕ := Nat.floor (max 0 (Real.sqrt (max 0 (-M)))) + 1
      obtain ⟨x, ⟨hx_mem, hx_zero⟩, _⟩ := hk4 k
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by
        dsimp [k]
        exact_mod_cast Nat.succ_pos _
      have hrt_le : Real.sqrt (max 0 (-M)) ≤ (k : ℝ) := by
        have h1 := Nat.lt_floor_add_one (max 0 (Real.sqrt (max 0 (-M))))
        have h2 : Real.sqrt (max 0 (-M)) ≤ max 0 (Real.sqrt (max 0 (-M))) := le_max_right _ _
        dsimp [k]
        push_cast
        linarith
      have hsq_le : max 0 (-M) ≤ (k : ℝ) ^ 2 := by
        calc max 0 (-M) = (Real.sqrt (max 0 (-M))) ^ 2 :=
              (Real.sq_sqrt (le_max_left 0 (-M))).symm
          _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_le 2
      have hx_M : x < M := by
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
        have h1 : (k : ℝ) ^ 2 < (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16 := by nlinarith
        have h2 : -((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16) < -(k : ℝ) ^ 2 := by linarith
        have h3 : -(k : ℝ) ^ 2 ≤ M := by linarith [le_max_right (0 : ℝ) (-M)]
        linarith [hx_mem.2]
      have hx_neg : x < 0 := by
        have hpos : 0 < (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16 := by positivity
        linarith [hx_mem.2]
      have hreal : Real.hypergeometric1F2 1 (b₁ + 1) b₂ x = 0 := by
        have hsymm := polyaHille_nu_half_symm μ (x : ℂ)
        push_cast at hsymm
        have hb1c : (((μ : ℂ) - 1 / 2 + 3) / 2) = (b₁ : ℂ) := by dsimp [b₁]; push_cast; ring
        have hb2c : (((μ : ℂ) + 1 / 2 + 3) / 2) = (b₂ : ℂ) := by dsimp [b₂]; push_cast; ring
        rw [hb1c, hb2c] at hsymm
        have hcx : Complex.hypergeometric1F2 1 ((b₁ : ℂ) + 1) (b₂ : ℂ) (x : ℂ) = 0 :=
          hsymm.symm.trans hx_zero
        have hofR : Complex.hypergeometric1F2 1 ((b₁ : ℂ) + 1) (b₂ : ℂ) (x : ℂ) =
            (Real.hypergeometric1F2 1 (b₁ + 1) b₂ x : ℂ) := by
          simpa using Real.complex_hypergeometric1F2_ofReal 1 (b₁ + 1) b₂ x
        rw [hofR, Complex.ofReal_eq_zero] at hcx
        exact hcx
      exact ⟨x, hx_M, hx_neg, hreal⟩
    obtain ⟨x₀, _, _, hx₀⟩ :=
      exists_neg_zeros_hypergeometric1F2_shift_down hb₁_pos.ne' hb₁ hb₂ hunb' 0
    have hcx₀ : Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) (x₀ : ℂ) = 0 := by
      have hofR : Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) (x₀ : ℂ) =
          (Real.hypergeometric1F2 1 b₁ b₂ x₀ : ℂ) := by
        simpa using Real.complex_hypergeometric1F2_ofReal 1 b₁ b₂ x₀
      rw [hofR, hx₀, Complex.ofReal_zero]
    have hb1c : (((μ : ℂ) - 1 / 2 + 3) / 2) = (b₁ : ℂ) := by dsimp [b₁]; push_cast; ring
    have hb2c : (((μ : ℂ) + 1 / 2 + 3) / 2) = (b₂ : ℂ) := by dsimp [b₂]; push_cast; ring
    rw [hb1c, hb2c]
    exact ⟨hneg_re, ⟨(x₀ : ℂ), hcx₀⟩⟩

/-- **Pólya--Hille Proposition, Band 1 (`Lommel.tex:518-519`)**:
For `ν = 1 / 2` and `μ ∈ (-5 / 2, -1 / 2)`, every complex zero `w` of
`₁F₂(1; (μ - ν + 3)/2, (μ + ν + 3)/2; z)` is strictly negative real (`w.im = 0 ∧ w.re < 0`). -/
theorem polya_hille_only_real_zeros_band1 {μ : ℝ} (hμ : μ ∈ Set.Ioo (-5 / 2) (-1 / 2)) :
    ∀ w : ℂ,
      Complex.hypergeometric1F2 1 (((μ : ℂ) - 1 / 2 + 3) / 2)
          (((μ : ℂ) + 1 / 2 + 3) / 2) w = 0 →
        w.im = 0 ∧ w.re < 0 :=
  (polyaHille_band1_neg_zeros hμ.1 hμ.2).1

/-- **Pólya--Hille Proposition, Band 2 (`Lommel.tex:518-519`)**:
For `ν = 1 / 2` and `μ ∈ (-7 / 2, -5 / 2)`, every complex zero `w` of
`₁F₂(1; (μ - ν + 3)/2, (μ + ν + 3)/2; z)` is real (`w.im = 0`). -/
theorem polya_hille_only_real_zeros_band2 {μ : ℝ} (hμ : μ ∈ Set.Ioo (-7 / 2) (-5 / 2)) :
    ∀ w : ℂ,
      Complex.hypergeometric1F2 1 (((μ : ℂ) - 1 / 2 + 3) / 2)
          (((μ : ℂ) + 1 / 2 + 3) / 2) w = 0 →
        w.im = 0 := by
  let b₁ : ℝ := (μ - 1 / 2 + 3) / 2
  let b₂ : ℝ := (μ + 1 / 2 + 3) / 2
  have hb₁ : ∀ n : ℕ, b₁ + n ≠ 0 :=
    real_neg_half_band_add_nat_ne_zero (by dsimp [b₁]; linarith [hμ.1])
      (by dsimp [b₁]; linarith [hμ.2])
  have hb₂ : ∀ n : ℕ, b₂ + n ≠ 0 :=
    real_pos_add_nat_ne_zero' (by dsimp [b₂]; linarith [hμ.1])
  obtain ⟨hzeros', hex'⟩ :=
    polyaHille_band1_neg_zeros (μ := μ + 1) (by linarith [hμ.1]) (by linarith [hμ.2])
  have hb1c : (((μ : ℂ) - 1 / 2 + 3) / 2) = (b₁ : ℂ) := by dsimp [b₁]; push_cast; ring
  have hb2c : (((μ : ℂ) + 1 / 2 + 3) / 2) = (b₂ : ℂ) := by dsimp [b₂]; push_cast; ring
  have hzeros : ∀ w : ℂ,
      Complex.hypergeometric1F2 1 ((b₁ : ℂ) + 1) (b₂ : ℂ) w = 0 → w.im = 0 ∧ w.re < 0 := by
    intro w hw
    apply hzeros' w
    have hsymm := polyaHille_nu_half_symm μ w
    rw [hb1c, hb2c] at hsymm
    exact hsymm.trans hw
  have hex : ∃ w₀ : ℂ, Complex.hypergeometric1F2 1 ((b₁ : ℂ) + 1) (b₂ : ℂ) w₀ = 0 := by
    obtain ⟨w₀, hw₀⟩ := hex'
    refine ⟨w₀, ?_⟩
    have hsymm := polyaHille_nu_half_symm μ w₀
    rw [hb1c, hb2c] at hsymm
    exact hsymm.symm.trans hw₀
  rw [hb1c, hb2c]
  exact hypergeometric1F2_zeros_real_shift_down hb₁ hb₂ hex hzeros

/-- **Pólya--Hille Proposition, Non-real Zero Regime (`Lommel.tex:519`)**:
For `ν = 1 / 2` and `μ > 1 / 2`, `₁F₂(1; (μ - ν + 3)/2, (μ + ν + 3)/2; z)` is strictly positive on
all of `ℝ` and has no real zeros (`w.im ≠ 0` for every complex zero `w`). -/
theorem polya_hille_only_complex_zeros {μ : ℝ} (hμ : 1 / 2 < μ) :
    (∀ x : ℝ, 0 < Real.hypergeometric1F2 1 ((μ - 1 / 2 + 3) / 2) ((μ + 1 / 2 + 3) / 2) x) ∧
    (∀ w : ℂ,
      Complex.hypergeometric1F2 1 (((μ : ℂ) - 1 / 2 + 3) / 2)
          (((μ : ℂ) + 1 / 2 + 3) / 2) w = 0 →
        w.im ≠ 0) := by
  have hν : |(1 / 2 : ℝ)| ≤ μ := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact hμ.le
  have h := corhy2_hypergeometric1F2 hμ hν
  push_cast at h
  exact h

private lemma polyaHille_unb_neg_zeros_above :
    ∀ m : ℕ, ∀ μ : ℝ, -5 / 2 - (m : ℝ) < μ → μ < 1 / 2 → (∀ k : ℕ, μ ≠ -5 / 2 - k) →
      ∀ M : ℝ, ∃ x : ℝ, x < M ∧ x < 0 ∧
        Real.hypergeometric1F2 1 ((μ - 1 / 2 + 3) / 2) ((μ + 1 / 2 + 3) / 2) x = 0 := by
  intro m
  induction m with
  | zero =>
    intro μ hlo hhi _ M
    simp only [Nat.cast_zero, sub_zero] at hlo
    by_cases h1 : -1 / 2 < μ
    · have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
      have hν_lo : |μ| ≤ |(1 / 2 : ℝ)| := by rw [h12, abs_le]; constructor <;> linarith
      have hν_hi : |(1 / 2 : ℝ)| < μ + 1 := by rw [h12]; linarith
      obtain ⟨_, _, hk, _⟩ := corhy1_hypergeometric1F2 h1 hhi hν_lo hν_hi
      push_cast at hk
      let k : ℕ := Nat.floor (max 0 (Real.sqrt (max 0 (-M)))) + 1
      obtain ⟨x, ⟨hx_mem, hx_zero⟩, _⟩ := hk k (Nat.succ_pos _)
      have hrt_le : Real.sqrt (max 0 (-M)) ≤ (k : ℝ) := by
        have h1' := Nat.lt_floor_add_one (max 0 (Real.sqrt (max 0 (-M))))
        have h2' : Real.sqrt (max 0 (-M)) ≤ max 0 (Real.sqrt (max 0 (-M))) := le_max_right _ _
        dsimp [k]
        push_cast
        linarith
      have hsq_le : max 0 (-M) ≤ (k : ℝ) ^ 2 := by
        calc max 0 (-M) = (Real.sqrt (max 0 (-M))) ^ 2 :=
              (Real.sq_sqrt (le_max_left 0 (-M))).symm
          _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_le 2
      have hx_M : x < M := by
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        have h1' : (k : ℝ) ^ 2 < (k : ℝ) ^ 2 * Real.pi ^ 2 / 4 := by nlinarith
        have h2' : -((k : ℝ) ^ 2 * Real.pi ^ 2 / 4) < -(k : ℝ) ^ 2 := by linarith
        have h3' : -(k : ℝ) ^ 2 ≤ M := by linarith [le_max_right (0 : ℝ) (-M)]
        linarith [hx_mem.2]
      have hx_neg : x < 0 := by
        have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        have hpos : 0 < (k : ℝ) ^ 2 * Real.pi ^ 2 / 4 := by positivity
        linarith [hx_mem.2]
      have hreal : Real.hypergeometric1F2 1 ((μ - 1 / 2 + 3) / 2) ((μ + 1 / 2 + 3) / 2) x = 0 := by
        have hb1r : (((μ - 1 / 2 + 3) / 2 : ℝ) : ℂ) = (((μ : ℂ) - 1 / 2 + 3) / 2) := by
          push_cast; ring
        have hb2r : (((μ + 1 / 2 + 3) / 2 : ℝ) : ℂ) = (((μ : ℂ) + 1 / 2 + 3) / 2) := by
          push_cast; ring
        have hcx : Complex.hypergeometric1F2 1 (((μ - 1 / 2 + 3) / 2 : ℝ) : ℂ)
            (((μ + 1 / 2 + 3) / 2 : ℝ) : ℂ) (x : ℂ) = 0 := by
          rw [hb1r, hb2r]
          exact hx_zero
        have hofR : Complex.hypergeometric1F2 1 (((μ - 1 / 2 + 3) / 2 : ℝ) : ℂ)
            (((μ + 1 / 2 + 3) / 2 : ℝ) : ℂ) (x : ℂ) =
            (Real.hypergeometric1F2 1 ((μ - 1 / 2 + 3) / 2) ((μ + 1 / 2 + 3) / 2) x : ℂ) := by
          simpa using Real.complex_hypergeometric1F2_ofReal 1
            ((μ - 1 / 2 + 3) / 2) ((μ + 1 / 2 + 3) / 2) x
        rw [hofR, Complex.ofReal_eq_zero] at hcx
        exact hcx
      exact ⟨x, hx_M, hx_neg, hreal⟩
    · push Not at h1
      rcases eq_or_lt_of_le h1 with rfl | h2
      · obtain ⟨x, hx_M, hx_neg, hx_zero⟩ := hypergeometric1F2_one_three_halves_zeros.2 M
        have hb1 : ((-1 / 2 : ℝ) - 1 / 2 + 3) / 2 = 1 := by norm_num
        have hb2 : ((-1 / 2 : ℝ) + 1 / 2 + 3) / 2 = 3 / 2 := by norm_num
        rw [hb1, hb2]
        have hcx : Complex.hypergeometric1F2 1 ((1 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ) (x : ℂ) = 0 := by
          simpa using hx_zero
        have hofR : Complex.hypergeometric1F2 1 ((1 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ) (x : ℂ) =
            (Real.hypergeometric1F2 1 1 (3 / 2) x : ℂ) := by
          simpa using Real.complex_hypergeometric1F2_ofReal 1 1 (3 / 2) x
        rw [hofR, Complex.ofReal_eq_zero] at hcx
        exact ⟨x, hx_M, hx_neg, hcx⟩
      · by_cases h3 : -3 / 2 < μ
        · have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
          have hν_lo : |μ + 1| < |(1 / 2 : ℝ)| := by rw [h12, abs_lt]; constructor <;> linarith
          have hν_hi : |(1 / 2 : ℝ)| < μ + 2 := by rw [h12]; linarith
          obtain ⟨_, _, hk, _⟩ := corhy4_hypergeometric1F2 h3 h2 hν_lo hν_hi
          push_cast at hk
          let k : ℕ := Nat.floor (max 0 (Real.sqrt (max 0 (-M)))) + 1
          obtain ⟨x, ⟨hx_mem, hx_zero⟩, _⟩ := hk k
          have hrt_le : Real.sqrt (max 0 (-M)) ≤ (k : ℝ) := by
            have h1' := Nat.lt_floor_add_one (max 0 (Real.sqrt (max 0 (-M))))
            have h2' : Real.sqrt (max 0 (-M)) ≤ max 0 (Real.sqrt (max 0 (-M))) :=
              le_max_right _ _
            dsimp [k]
            push_cast
            linarith
          have hsq_le : max 0 (-M) ≤ (k : ℝ) ^ 2 := by
            calc max 0 (-M) = (Real.sqrt (max 0 (-M))) ^ 2 :=
                  (Real.sq_sqrt (le_max_left 0 (-M))).symm
              _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_le 2
          have hx_M : x < M := by
            have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
            have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
            have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have h1' : (k : ℝ) ^ 2 < (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16 := by nlinarith
            have h2' : -((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16) < -(k : ℝ) ^ 2 := by
              linarith
            have h3' : -(k : ℝ) ^ 2 ≤ M := by linarith [le_max_right (0 : ℝ) (-M)]
            linarith [hx_mem.2]
          have hx_neg : x < 0 := by
            have hpos : 0 < (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16 := by positivity
            linarith [hx_mem.2]
          have hreal :
              Real.hypergeometric1F2 1 ((μ - 1 / 2 + 3) / 2) ((μ + 1 / 2 + 3) / 2) x = 0 := by
            have hb1r : (((μ - 1 / 2 + 3) / 2 : ℝ) : ℂ) = (((μ : ℂ) - 1 / 2 + 3) / 2) := by
              push_cast; ring
            have hb2r : (((μ + 1 / 2 + 3) / 2 : ℝ) : ℂ) = (((μ : ℂ) + 1 / 2 + 3) / 2) := by
              push_cast; ring
            have hcx : Complex.hypergeometric1F2 1 (((μ - 1 / 2 + 3) / 2 : ℝ) : ℂ)
                (((μ + 1 / 2 + 3) / 2 : ℝ) : ℂ) (x : ℂ) = 0 := by
              rw [hb1r, hb2r]
              exact hx_zero
            have hofR : Complex.hypergeometric1F2 1 (((μ - 1 / 2 + 3) / 2 : ℝ) : ℂ)
                (((μ + 1 / 2 + 3) / 2 : ℝ) : ℂ) (x : ℂ) =
                (Real.hypergeometric1F2 1 ((μ - 1 / 2 + 3) / 2) ((μ + 1 / 2 + 3) / 2) x : ℂ) := by
              simpa using Real.complex_hypergeometric1F2_ofReal 1
                ((μ - 1 / 2 + 3) / 2) ((μ + 1 / 2 + 3) / 2) x
            rw [hofR, Complex.ofReal_eq_zero] at hcx
            exact hcx
          exact ⟨x, hx_M, hx_neg, hreal⟩
        · push Not at h3
          rcases eq_or_lt_of_le h3 with rfl | h4
          · obtain ⟨x, hx_M, hx_neg, hx_zero⟩ := hypergeometric1F2_half_one_zeros.2 M
            have hb1 : ((-3 / 2 : ℝ) - 1 / 2 + 3) / 2 = 1 / 2 := by norm_num
            have hb2 : ((-3 / 2 : ℝ) + 1 / 2 + 3) / 2 = 1 := by norm_num
            rw [hb1, hb2]
            have hcx : Complex.hypergeometric1F2 1 ((1 / 2 : ℝ) : ℂ) ((1 : ℝ) : ℂ) (x : ℂ) = 0 := by
              simpa using hx_zero
            have hofR : Complex.hypergeometric1F2 1 ((1 / 2 : ℝ) : ℂ) ((1 : ℝ) : ℂ) (x : ℂ) =
                (Real.hypergeometric1F2 1 (1 / 2) 1 x : ℂ) := by
              simpa using Real.complex_hypergeometric1F2_ofReal 1 (1 / 2) 1 x
            rw [hofR, Complex.ofReal_eq_zero] at hcx
            exact ⟨x, hx_M, hx_neg, hcx⟩
          · let b₁ : ℝ := (μ - 1 / 2 + 3) / 2
            let b₂ : ℝ := (μ + 1 / 2 + 3) / 2
            have hb₁_pos : 0 < b₁ := by dsimp [b₁]; linarith
            have hb₂_pos : 0 < b₂ := by dsimp [b₂]; linarith
            have hb₁ := real_pos_add_nat_ne_zero' hb₁_pos
            have hb₂ := real_pos_add_nat_ne_zero' hb₂_pos
            have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
            have hν_lo : |(μ + 1) + 1| < |(1 / 2 : ℝ)| := by
              rw [h12, abs_lt]
              constructor <;> linarith
            have hν_hi : |(1 / 2 : ℝ)| < (μ + 1) + 2 := by rw [h12]; linarith
            obtain ⟨_, _, hk4, _⟩ :=
              corhy4_hypergeometric1F2 (μ := μ + 1) (ν := 1 / 2)
                (by linarith) (by linarith) hν_lo hν_hi
            push_cast at hk4
            have hunb' :
                ∀ N : ℝ, ∃ x : ℝ, x < N ∧ x < 0 ∧ Real.hypergeometric1F2 1 (b₁ + 1) b₂ x = 0 := by
              intro N
              let k : ℕ := Nat.floor (max 0 (Real.sqrt (max 0 (-N)))) + 1
              obtain ⟨x, ⟨hx_mem, hx_zero⟩, _⟩ := hk4 k
              have hrt_le : Real.sqrt (max 0 (-N)) ≤ (k : ℝ) := by
                have h1' := Nat.lt_floor_add_one (max 0 (Real.sqrt (max 0 (-N))))
                have h2' : Real.sqrt (max 0 (-N)) ≤ max 0 (Real.sqrt (max 0 (-N))) :=
                  le_max_right _ _
                dsimp [k]
                push_cast
                linarith
              have hsq_le : max 0 (-N) ≤ (k : ℝ) ^ 2 := by
                calc max 0 (-N) = (Real.sqrt (max 0 (-N))) ^ 2 :=
                      (Real.sq_sqrt (le_max_left 0 (-N))).symm
                  _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_le 2
              have hx_N : x < N := by
                have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
                have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
                have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                have h1' : (k : ℝ) ^ 2 < (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16 := by nlinarith
                have h2' : -((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16) < -(k : ℝ) ^ 2 := by
                  linarith
                have h3' : -(k : ℝ) ^ 2 ≤ N := by linarith [le_max_right (0 : ℝ) (-N)]
                linarith [hx_mem.2]
              have hx_neg : x < 0 := by
                have hpos : 0 < (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16 := by positivity
                linarith [hx_mem.2]
              have hreal : Real.hypergeometric1F2 1 (b₁ + 1) b₂ x = 0 := by
                have hsymm := polyaHille_nu_half_symm μ (x : ℂ)
                push_cast at hsymm
                have hb1c : (((μ : ℂ) - 1 / 2 + 3) / 2) = (b₁ : ℂ) := by
                  dsimp [b₁]; push_cast; ring
                have hb2c : (((μ : ℂ) + 1 / 2 + 3) / 2) = (b₂ : ℂ) := by
                  dsimp [b₂]; push_cast; ring
                rw [hb1c, hb2c] at hsymm
                have hcx : Complex.hypergeometric1F2 1 ((b₁ : ℂ) + 1) (b₂ : ℂ) (x : ℂ) = 0 :=
                  hsymm.symm.trans hx_zero
                have hofR : Complex.hypergeometric1F2 1 ((b₁ : ℂ) + 1) (b₂ : ℂ) (x : ℂ) =
                    (Real.hypergeometric1F2 1 (b₁ + 1) b₂ x : ℂ) := by
                  simpa using Real.complex_hypergeometric1F2_ofReal 1 (b₁ + 1) b₂ x
                rw [hofR, Complex.ofReal_eq_zero] at hcx
                exact hcx
              exact ⟨x, hx_N, hx_neg, hreal⟩
            exact exists_neg_zeros_hypergeometric1F2_shift_down hb₁_pos.ne' hb₁ hb₂ hunb' M
  | succ m ih =>
    intro μ hlo hhi hpole M
    by_cases habove : -5 / 2 - (m : ℝ) < μ
    · exact ih μ habove hhi hpole M
    · push Not at habove
      have hlt_step : μ < -5 / 2 - (m : ℝ) := lt_of_le_of_ne habove (hpole m)
      let b₁ : ℝ := (μ - 1 / 2 + 3) / 2
      let b₂ : ℝ := (μ + 1 / 2 + 3) / 2
      have hb₁_neg : b₁ < 0 := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        dsimp [b₁]
        linarith
      have hb₁ : ∀ n : ℕ, b₁ + n ≠ 0 := by
        intro n hn
        apply hpole (2 * n)
        dsimp [b₁] at hn
        push_cast
        linarith
      have hb₂ : ∀ n : ℕ, b₂ + n ≠ 0 := by
        intro n hn
        apply hpole (2 * n + 1)
        dsimp [b₂] at hn
        push_cast
        linarith
      have hlo1 : -5 / 2 - (m : ℝ) < μ + 1 := by
        push_cast at hlo
        linarith
      have hhi1 : μ + 1 < 1 / 2 := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      have hpole1 : ∀ k : ℕ, μ + 1 ≠ -5 / 2 - k := fun k hk ↦ by
        apply hpole (k + 1)
        push_cast
        linarith
      have ih1 := ih (μ + 1) hlo1 hhi1 hpole1
      have hunb' : ∀ N : ℝ, ∃ x : ℝ, x < N ∧ x < 0 ∧
        Real.hypergeometric1F2 1 (b₁ + 1) b₂ x = 0 := by
        intro N
        obtain ⟨x, hxN, hxneg, hzero⟩ := ih1 N
        refine ⟨x, hxN, hxneg, ?_⟩
        have hsymm := real_polyaHille_nu_half_symm μ x
        dsimp [b₁, b₂]
        exact hsymm.symm.trans hzero
      exact exists_neg_zeros_hypergeometric1F2_shift_down hb₁_neg.ne hb₁ hb₂ hunb' M

/-- **Pólya--Hille Proposition, Infinitely Many Real Zeros (`Lommel.tex:519-520`)**:
For `ν = 1 / 2` and any `μ < 1 / 2` away from the lower-parameter poles `μ = -5 / 2 - k`
(`k : ℕ`), `Real.hypergeometric1F2 1 ((μ - 1 / 2 + 3) / 2) ((μ + 1 / 2 + 3) / 2)` possesses
unbounded-below negative real zeros and hence infinitely many real zeros. -/
theorem polya_hille_infinitely_many_real_zeros {μ : ℝ} (hμ : μ < 1 / 2)
    (hμ_pole : ∀ k : ℕ, μ ≠ -5 / 2 - k) :
    (∀ M : ℝ, ∃ x : ℝ, x < M ∧ x < 0 ∧
      Real.hypergeometric1F2 1 ((μ - 1 / 2 + 3) / 2) ((μ + 1 / 2 + 3) / 2) x = 0) ∧
    {x : ℝ |
      Real.hypergeometric1F2 1 ((μ - 1 / 2 + 3) / 2) ((μ + 1 / 2 + 3) / 2) x = 0}.Infinite := by
  let m : ℕ := Nat.floor (max 0 (-μ)) + 3
  have hm_lt : max 0 (-μ) < (m : ℝ) := by
    dsimp [m]
    push_cast
    linarith [Nat.lt_floor_add_one (max 0 (-μ))]
  have hlo : -5 / 2 - (m : ℝ) < μ := by
    have : -μ ≤ max 0 (-μ) := le_max_right 0 (-μ)
    linarith
  have hunb := polyaHille_unb_neg_zeros_above m μ hlo hμ hμ_pole
  refine ⟨hunb, Set.infinite_of_not_bddBelow fun hbdd ↦ ?_⟩
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨x, hxM, _, hx0⟩ := hunb M
  exact (not_le_of_gt hxM) (hM hx0)

/-- **Pólya--Hille Proposition (`Lommel.tex:518-520`)**:
Complete summary of the zero distribution of `₁F₂(1; (μ - ν + 3)/2, (μ + ν + 3)/2; z)` at
`ν = 1 / 2`:
1. If `μ ∈ (-5 / 2, -1 / 2)`, all complex zeros are strictly negative real (`w.im = 0 ∧ w.re < 0`).
2. If `μ ∈ (-7 / 2, -5 / 2)`, all complex zeros are real (`w.im = 0`).
3. If `μ > 1 / 2`, the function is strictly positive on `ℝ` and has only non-real zeros.
4. If `μ < 1 / 2` and `∀ k : ℕ, μ ≠ -5 / 2 - k`, there are infinitely many real zeros. -/
theorem polya_hille_proposition :
    (∀ μ ∈ Set.Ioo (-5 / 2 : ℝ) (-1 / 2), ∀ w : ℂ,
      Complex.hypergeometric1F2 1 (((μ : ℂ) - 1 / 2 + 3) / 2)
          (((μ : ℂ) + 1 / 2 + 3) / 2) w = 0 →
        w.im = 0 ∧ w.re < 0) ∧
    (∀ μ ∈ Set.Ioo (-7 / 2 : ℝ) (-5 / 2), ∀ w : ℂ,
      Complex.hypergeometric1F2 1 (((μ : ℂ) - 1 / 2 + 3) / 2)
          (((μ : ℂ) + 1 / 2 + 3) / 2) w = 0 →
        w.im = 0) ∧
    (∀ μ : ℝ, 1 / 2 < μ →
      (∀ x : ℝ, 0 < Real.hypergeometric1F2 1 ((μ - 1 / 2 + 3) / 2) ((μ + 1 / 2 + 3) / 2) x) ∧
      (∀ w : ℂ,
        Complex.hypergeometric1F2 1 (((μ : ℂ) - 1 / 2 + 3) / 2)
            (((μ : ℂ) + 1 / 2 + 3) / 2) w = 0 →
          w.im ≠ 0)) ∧
    (∀ μ : ℝ, μ < 1 / 2 → (∀ k : ℕ, μ ≠ -5 / 2 - k) →
      {x : ℝ |
        Real.hypergeometric1F2 1 ((μ - 1 / 2 + 3) / 2) ((μ + 1 / 2 + 3) / 2) x = 0}.Infinite) :=
  ⟨fun _ hμ ↦ polya_hille_only_real_zeros_band1 hμ,
   fun _ hμ ↦ polya_hille_only_real_zeros_band2 hμ,
   fun _ hμ ↦ polya_hille_only_complex_zeros hμ,
   fun _ hμ hpole ↦ (polya_hille_infinitely_many_real_zeros hμ hpole).2⟩

/-! ### 2. Laguerre--Pólya Parameter Regions (`Proposition \ref{reg}`, `Lommel.tex:534-543`) -/

/-- The open parameter region in `(b₁, b₂) ∈ ℝ²` literally enclosed by the text lines of
Proposition `\ref{reg}` (`Lommel.tex:535`): `b₁ = 1/2 + δ`, `b₁ = 1 + δ`, `b₂ = 1 + δ`,
`b₁ + b₂ = 5/2 + δ` for `δ = 0, 1/2` (giving `b₁ + b₂ < 3` at `δ = 1/2`), together with the
`b₁ ↔ b₂` reflections. -/
def InLPRegionText (b₁ b₂ : ℝ) : Prop :=
  (1 / 2 < b₁ ∧ b₁ < 1 ∧ 1 < b₂ ∧ b₁ + b₂ < 5 / 2) ∨
  (1 / 2 < b₂ ∧ b₂ < 1 ∧ 1 < b₁ ∧ b₁ + b₂ < 5 / 2) ∨
  (1 < b₁ ∧ b₁ < 3 / 2 ∧ 3 / 2 < b₂ ∧ b₁ + b₂ < 3) ∨
  (1 < b₂ ∧ b₂ < 3 / 2 ∧ 3 / 2 < b₁ ∧ b₁ + b₂ < 3)

/-- The full open parameter region in `(b₁, b₂) ∈ ℝ²` corresponding to Figure `\ref{fig3}`
(`Lommel.tex:538-543`) and the image of Corollaries `\ref{corhy4}` (`δ = 0`) and `\ref{corhy1}`
(`δ = 1 / 2`, where `b₁ + b₂ < 7 / 2`). -/
def InLPRegionOpen (b₁ b₂ : ℝ) : Prop :=
  (1 / 2 < b₁ ∧ b₁ < 1 ∧ 1 < b₂ ∧ b₁ + b₂ < 5 / 2) ∨
  (1 / 2 < b₂ ∧ b₂ < 1 ∧ 1 < b₁ ∧ b₁ + b₂ < 5 / 2) ∨
  (1 < b₁ ∧ b₁ < 3 / 2 ∧ 3 / 2 < b₂ ∧ b₁ + b₂ < 7 / 2) ∨
  (1 < b₂ ∧ b₂ < 3 / 2 ∧ 3 / 2 < b₁ ∧ b₁ + b₂ < 7 / 2)

/-- The closed parameter region in `(b₁, b₂) ∈ (0, ∞)²` obtained by taking the closure of
`InLPRegionOpen` (`Lommel.tex:534-543`). -/
def InLPRegionClosed (b₁ b₂ : ℝ) : Prop :=
  (1 / 2 ≤ b₁ ∧ b₁ ≤ 1 ∧ 1 ≤ b₂ ∧ b₁ + b₂ ≤ 5 / 2) ∨
  (1 / 2 ≤ b₂ ∧ b₂ ≤ 1 ∧ 1 ≤ b₁ ∧ b₁ + b₂ ≤ 5 / 2) ∨
  (1 ≤ b₁ ∧ b₁ ≤ 3 / 2 ∧ 3 / 2 ≤ b₂ ∧ b₁ + b₂ ≤ 7 / 2) ∨
  (1 ≤ b₂ ∧ b₂ ≤ 3 / 2 ∧ 3 / 2 ≤ b₁ ∧ b₁ + b₂ ≤ 7 / 2)

/-- The literal open text region `InLPRegionText` is a subset of `InLPRegionOpen`. -/
theorem inLPRegionText_subset_open {b₁ b₂ : ℝ} (h : InLPRegionText b₁ b₂) :
    InLPRegionOpen b₁ b₂ := by
  rcases h with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl ⟨h3.1, h3.2.1, h3.2.2.1, by linarith [h3.2.2.2]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h4.1, h4.2.1, h4.2.2.1, by linarith [h4.2.2.2]⟩))

/-- `InLPRegionOpen` is a subset of `InLPRegionClosed`. -/
theorem inLPRegionOpen_subset_closed {b₁ b₂ : ℝ} (h : InLPRegionOpen b₁ b₂) :
    InLPRegionClosed b₁ b₂ := by
  rcases h with h1 | h2 | h3 | h4
  · exact Or.inl ⟨h1.1.le, h1.2.1.le, h1.2.2.1.le, h1.2.2.2.le⟩
  · exact Or.inr (Or.inl ⟨h2.1.le, h2.2.1.le, h2.2.2.1.le, h2.2.2.2.le⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3.1.le, h3.2.1.le, h3.2.2.1.le, h3.2.2.2.le⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h4.1.le, h4.2.1.le, h4.2.2.1.le, h4.2.2.2.le⟩))

private lemma prop_reg_trap0 {b₁ b₂ : ℝ} (hb₁_lo : 1 / 2 < b₁) (hb₁_hi : b₁ < 1)
    (hb₂_lo : 1 < b₂) (hsum : b₁ + b₂ < 5 / 2) :
    (∀ w : ℂ, Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) w = 0 → w.im = 0 ∧ w.re < 0) ∧
    LaguerrePolyaPlus (Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ)) := by
  let μ : ℝ := b₁ + b₂ - 3
  let ν : ℝ := b₂ - b₁
  have hμ_lo : -3 / 2 < μ := by dsimp [μ]; linarith
  have hμ_hi : μ < -1 / 2 := by dsimp [μ]; linarith
  have hν_pos : 0 < ν := by dsimp [ν]; linarith
  have hν_lo : |μ + 1| < |ν| := by
    rw [abs_of_pos hν_pos, abs_lt]
    dsimp [μ, ν]
    constructor <;> linarith
  have hν_hi : |ν| < μ + 2 := by
    rw [abs_of_pos hν_pos]
    dsimp [μ, ν]
    linarith
  obtain ⟨hzeros, _, _, _⟩ := corhy4_hypergeometric1F2 hμ_lo hμ_hi hν_lo hν_hi
  have hb1c : (((μ : ℂ) - ν + 3) / 2) = (b₁ : ℂ) := by dsimp [μ, ν]; push_cast; ring
  have hb2c : (((μ : ℂ) + ν + 3) / 2) = (b₂ : ℂ) := by dsimp [μ, ν]; push_cast; ring
  have hz' : ∀ w : ℂ, Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) w = 0 →
    w.im = 0 ∧ w.re < 0 := by
    intro w hw
    rw [← hb1c, ← hb2c] at hw
    exact ⟨(hzeros w hw).1, (hzeros w hw).2.1⟩
  have hb₁_pos : 0 < b₁ := by linarith
  have hb₂_pos : 0 < b₂ := by linarith
  have hb₁c' : ∀ n : ℕ, (b₁ : ℂ) + n ≠ 0 := by
    have := real_pos_add_nat_ne_zero' hb₁_pos
    exact_mod_cast this
  have hb₂c' : ∀ n : ℕ, (b₂ : ℂ) + n ≠ 0 := by
    have := real_pos_add_nat_ne_zero' hb₂_pos
    exact_mod_cast this
  have hdiff : Differentiable ℂ (Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ)) :=
    analyticOnNhd_univ_iff_differentiable.mp (Complex.analyticOnNhd_hypergeometric1F2 1 hb₁c' hb₂c')
  have h0_im : (Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) 0).im = 0 := by simp
  have h0_re : 0 < (Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) 0).re := by simp
  have hord : TauCeti.OrderLE (Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ)) (1 / 2) :=
    orderLE_hypergeometric1F2 hb₁c' hb₂c'
  exact ⟨hz', laguerrePolyaPlus_of_orderLE_lt_one (by norm_num) (by norm_num)
    hdiff h0_im h0_re hord hz'⟩

private lemma prop_reg_trap1 {b₁ b₂ : ℝ} (hb₁_lo : 1 < b₁) (hb₁_hi : b₁ < 3 / 2)
    (hb₂_lo : 3 / 2 < b₂) (hsum : b₁ + b₂ < 7 / 2) :
    (∀ w : ℂ, Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) w = 0 → w.im = 0 ∧ w.re < 0) ∧
    LaguerrePolyaPlus (Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ)) := by
  let μ : ℝ := b₁ + b₂ - 3
  let ν : ℝ := b₂ - b₁
  have hμ_lo : -1 / 2 < μ := by dsimp [μ]; linarith
  have hμ_hi : μ < 1 / 2 := by dsimp [μ]; linarith
  have hν_pos : 0 < ν := by dsimp [ν]; linarith
  have hν_lo : |μ| ≤ |ν| := by
    rw [abs_of_pos hν_pos, abs_le]
    dsimp [μ, ν]
    constructor <;> linarith
  have hν_hi : |ν| < μ + 1 := by
    rw [abs_of_pos hν_pos]
    dsimp [μ, ν]
    linarith
  obtain ⟨hzeros, _, _, _⟩ := corhy1_hypergeometric1F2 hμ_lo hμ_hi hν_lo hν_hi
  have hb1c : (((μ : ℂ) - ν + 3) / 2) = (b₁ : ℂ) := by dsimp [μ, ν]; push_cast; ring
  have hb2c : (((μ : ℂ) + ν + 3) / 2) = (b₂ : ℂ) := by dsimp [μ, ν]; push_cast; ring
  have hz' : ∀ w : ℂ, Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) w = 0 →
    w.im = 0 ∧ w.re < 0 := by
    intro w hw
    rw [← hb1c, ← hb2c] at hw
    exact ⟨(hzeros w hw).1, (hzeros w hw).2.1⟩
  have hb₁_pos : 0 < b₁ := by linarith
  have hb₂_pos : 0 < b₂ := by linarith
  have hb₁c' : ∀ n : ℕ, (b₁ : ℂ) + n ≠ 0 := by
    have := real_pos_add_nat_ne_zero' hb₁_pos
    exact_mod_cast this
  have hb₂c' : ∀ n : ℕ, (b₂ : ℂ) + n ≠ 0 := by
    have := real_pos_add_nat_ne_zero' hb₂_pos
    exact_mod_cast this
  have hdiff : Differentiable ℂ (Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ)) :=
    analyticOnNhd_univ_iff_differentiable.mp (Complex.analyticOnNhd_hypergeometric1F2 1 hb₁c' hb₂c')
  have h0_im : (Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) 0).im = 0 := by simp
  have h0_re : 0 < (Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) 0).re := by simp
  have hord : TauCeti.OrderLE (Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ)) (1 / 2) :=
    orderLE_hypergeometric1F2 hb₁c' hb₂c'
  exact ⟨hz', laguerrePolyaPlus_of_orderLE_lt_one (by norm_num) (by norm_num)
    hdiff h0_im h0_re hord hz'⟩

private lemma symm_lower_lp_transfer {b₁ b₂ : ℝ}
    (h : (∀ w : ℂ, Complex.hypergeometric1F2 1 (b₂ : ℂ) (b₁ : ℂ) w = 0 → w.im = 0 ∧ w.re < 0) ∧
      LaguerrePolyaPlus (Complex.hypergeometric1F2 1 (b₂ : ℂ) (b₁ : ℂ))) :
    (∀ w : ℂ, Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) w = 0 → w.im = 0 ∧ w.re < 0) ∧
    LaguerrePolyaPlus (Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ)) := by
  have heq : Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) =
      Complex.hypergeometric1F2 1 (b₂ : ℂ) (b₁ : ℂ) :=
    funext (Complex.hypergeometric1F2_symm_lower 1 (b₁ : ℂ) (b₂ : ℂ))
  rw [heq]
  exact h

/-- **Proposition `\ref{reg}`, Open Figure `\ref{fig3}` Regions (`Lommel.tex:534-543`)**:
For every `(b₁, b₂) ∈ InLPRegionOpen` (hence also for every `(b₁, b₂) ∈ InLPRegionText`),
`Complex.hypergeometric1F2 1 b₁ b₂` has only strictly negative real zeros and belongs to the
Laguerre--Pólya class `LaguerrePolyaPlus`. -/
theorem prop_reg_open {b₁ b₂ : ℝ} (h : InLPRegionOpen b₁ b₂) :
    (∀ w : ℂ, Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) w = 0 → w.im = 0 ∧ w.re < 0) ∧
    LaguerrePolyaPlus (Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ)) := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact prop_reg_trap0 h1 h2 h3 h4
  · exact symm_lower_lp_transfer (prop_reg_trap0 h1 h2 h3 (by linarith))
  · exact prop_reg_trap1 h1 h2 h3 h4
  · exact symm_lower_lp_transfer (prop_reg_trap1 h1 h2 h3 (by linarith))

private lemma tendsto_convex_left (x p : ℝ) :
    Tendsto (fun k : ℕ ↦ (1 - (1 : ℝ) / ((k : ℝ) + 2)) * x + (1 : ℝ) / ((k : ℝ) + 2) * p)
      atTop (𝓝 x) := by
  have ht : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun k : ℕ ↦ (1 - (1 : ℝ) / ((k : ℝ) + 2)) * x +
      (1 : ℝ) / ((k : ℝ) + 2) * p) atTop (𝓝 ((1 - 0) * x + 0 * p)) :=
    ((tendsto_const_nhds.sub ht).mul_const x).add (ht.mul_const p)
  simpa using h1

private lemma prop_reg_closed_trap0 {b₁₀ b₂₀ : ℝ} (hb₁_lo : 1 / 2 ≤ b₁₀) (hb₁_hi : b₁₀ ≤ 1)
    (hb₂_lo : 1 ≤ b₂₀) (hsum : b₁₀ + b₂₀ ≤ 5 / 2) :
    (∀ w : ℂ, Complex.hypergeometric1F2 1 (b₁₀ : ℂ) (b₂₀ : ℂ) w = 0 → w.im = 0 ∧ w.re < 0) ∧
    LaguerrePolyaPlus (Complex.hypergeometric1F2 1 (b₁₀ : ℂ) (b₂₀ : ℂ)) := by
  let t : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 2)
  let b₁ : ℕ → ℝ := fun k ↦ (1 - t k) * b₁₀ + t k * (3 / 4)
  let b₂ : ℕ → ℝ := fun k ↦ (1 - t k) * b₂₀ + t k * (5 / 4)
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have ht_lt : ∀ k : ℕ, t k < 1 := fun k ↦ by
    dsimp [t]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hb₁_pos : ∀ k : ℕ, 0 < b₁ k := fun k ↦ by
    dsimp [b₁]
    nlinarith [ht_pos k, ht_lt k]
  have hb₂_pos : ∀ k : ℕ, 0 < b₂ k := fun k ↦ by
    dsimp [b₂]
    nlinarith [ht_pos k, ht_lt k]
  have hzeros : ∀ k (w : ℂ),
      Complex.hypergeometric1F2 1 (b₁ k : ℂ) (b₂ k : ℂ) w = 0 → w.im = 0 := by
    intro k w hw
    have hk1 : 1 / 2 < b₁ k := by dsimp [b₁]; nlinarith [ht_pos k, ht_lt k]
    have hk2 : b₁ k < 1 := by dsimp [b₁]; nlinarith [ht_pos k, ht_lt k]
    have hk3 : 1 < b₂ k := by dsimp [b₂]; nlinarith [ht_pos k, ht_lt k]
    have hk4 : b₁ k + b₂ k < 5 / 2 := by dsimp [b₁, b₂]; nlinarith [ht_pos k, ht_lt k]
    exact ((prop_reg_trap0 hk1 hk2 hk3 hk4).1 w hw).1
  exact hypergeometric1F2_lp_of_tendsto (by linarith) (by linarith) hb₁_pos hb₂_pos
    (tendsto_convex_left b₁₀ (3 / 4)) (tendsto_convex_left b₂₀ (5 / 4)) hzeros

private lemma prop_reg_closed_trap1 {b₁₀ b₂₀ : ℝ} (hb₁_lo : 1 ≤ b₁₀) (hb₁_hi : b₁₀ ≤ 3 / 2)
    (hb₂_lo : 3 / 2 ≤ b₂₀) (hsum : b₁₀ + b₂₀ ≤ 7 / 2) :
    (∀ w : ℂ, Complex.hypergeometric1F2 1 (b₁₀ : ℂ) (b₂₀ : ℂ) w = 0 → w.im = 0 ∧ w.re < 0) ∧
    LaguerrePolyaPlus (Complex.hypergeometric1F2 1 (b₁₀ : ℂ) (b₂₀ : ℂ)) := by
  let t : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 2)
  let b₁ : ℕ → ℝ := fun k ↦ (1 - t k) * b₁₀ + t k * (5 / 4)
  let b₂ : ℕ → ℝ := fun k ↦ (1 - t k) * b₂₀ + t k * (7 / 4)
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have ht_lt : ∀ k : ℕ, t k < 1 := fun k ↦ by
    dsimp [t]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hb₁_pos : ∀ k : ℕ, 0 < b₁ k := fun k ↦ by
    dsimp [b₁]
    nlinarith [ht_pos k, ht_lt k]
  have hb₂_pos : ∀ k : ℕ, 0 < b₂ k := fun k ↦ by
    dsimp [b₂]
    nlinarith [ht_pos k, ht_lt k]
  have hzeros : ∀ k (w : ℂ),
      Complex.hypergeometric1F2 1 (b₁ k : ℂ) (b₂ k : ℂ) w = 0 → w.im = 0 := by
    intro k w hw
    have hk1 : 1 < b₁ k := by dsimp [b₁]; nlinarith [ht_pos k, ht_lt k]
    have hk2 : b₁ k < 3 / 2 := by dsimp [b₁]; nlinarith [ht_pos k, ht_lt k]
    have hk3 : 3 / 2 < b₂ k := by dsimp [b₂]; nlinarith [ht_pos k, ht_lt k]
    have hk4 : b₁ k + b₂ k < 7 / 2 := by dsimp [b₁, b₂]; nlinarith [ht_pos k, ht_lt k]
    exact ((prop_reg_trap1 hk1 hk2 hk3 hk4).1 w hw).1
  exact hypergeometric1F2_lp_of_tendsto (by linarith) (by linarith) hb₁_pos hb₂_pos
    (tendsto_convex_left b₁₀ (5 / 4)) (tendsto_convex_left b₂₀ (7 / 4)) hzeros

/-- **Repaired Proposition `\ref{reg}` (`Lommel.tex:534-543`)**:
For `a₁ = 1` and every `(b₁, b₂)` in the closed Figure `\ref{fig3}` region `InLPRegionClosed`,
`Complex.hypergeometric1F2 1 b₁ b₂` has only strictly negative real zeros and belongs to the
Laguerre--Pólya class `LaguerrePolyaPlus`. -/
theorem prop_reg_repaired {b₁ b₂ : ℝ} (h : InLPRegionClosed b₁ b₂) :
    (∀ w : ℂ, Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) w = 0 → w.im = 0 ∧ w.re < 0) ∧
    LaguerrePolyaPlus (Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ)) := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact prop_reg_closed_trap0 h1 h2 h3 h4
  · exact symm_lower_lp_transfer (prop_reg_closed_trap0 h1 h2 h3 (by linarith))
  · exact prop_reg_closed_trap1 h1 h2 h3 h4
  · exact symm_lower_lp_transfer (prop_reg_closed_trap1 h1 h2 h3 (by linarith))

/-- Note on `Lommel.tex:535`: writing `b₁ + b₂ = 5 / 2 + δ` at `δ = 1 / 2` gives `b₁ + b₂ = 3`
instead of Figure 3's `b₁ + b₂ = 7 / 2` (`5 / 2 + 2 * δ`). The point `(b₁, b₂) = (5 / 4, 2)`
lies in Figure 3 (`InLPRegionOpen` and `InLPRegionClosed`) and yields `₁F₂(1; 5/4, 2; z) ∈ LP⁺`,
while lying outside `InLPRegionText`. -/
theorem prop_reg_text_formula_strict_subset :
    InLPRegionOpen (5 / 4) 2 ∧
    InLPRegionClosed (5 / 4) 2 ∧
    ¬ InLPRegionText (5 / 4) 2 ∧
    LaguerrePolyaPlus (Complex.hypergeometric1F2 1 ((5 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ)) := by
  have hopen : InLPRegionOpen (5 / 4) 2 :=
    Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩))
  have hclosed : InLPRegionClosed (5 / 4) 2 := inLPRegionOpen_subset_closed hopen
  have hnot : ¬ InLPRegionText (5 / 4) 2 := by
    rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;>
      linarith
  exact ⟨hopen, hclosed, hnot, (prop_reg_open hopen).2⟩

/-- **Necessity of the `a₁ = 1` specialization in Proposition `\ref{reg}` (`Lommel.tex:533-536`)**:
The sentence immediately preceding Proposition `\ref{reg}` (`Lommel.tex:533`) fixes `a₁ = 1`.
This hypothesis cannot be relaxed to arbitrary `a₁ : ℝ`: at `(a₁, b₁, b₂) = (1/2, 5/4, 13/8)`
(an interior point of both `InLPRegionText` and `InLPRegionOpen`), `₁F₂(1/2; 5/4, 13/8; z)`
violates Laguerre's inequality `(deriv f 0).re ^ 2 ≥ (f 0).re * (deriv (deriv f) 0).re`
(`(16 / 65) ^ 2 = 256 / 4225 < 256 / 4095`). -/
theorem prop_reg_a1_eq_one_necessary :
    ¬ ∀ a₁ b₁ b₂ : ℝ, InLPRegionText b₁ b₂ →
      LaguerrePolyaPlus (Complex.hypergeometric1F2 (a₁ : ℂ) (b₁ : ℂ) (b₂ : ℂ)) := by
  intro hall
  have htext : InLPRegionText (5 / 4) (13 / 8) :=
    Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩))
  have hlp := hall (1 / 2) (5 / 4) (13 / 8) htext
  have hineq := laguerre_inequality_of_laguerrePolyaPlus hlp
  let a₁ : ℂ := ((1 / 2 : ℝ) : ℂ)
  let b₁ : ℂ := ((5 / 4 : ℝ) : ℂ)
  let b₂ : ℂ := ((13 / 8 : ℝ) : ℂ)
  have hb₁ : ∀ n : ℕ, b₁ + n ≠ 0 := by
    intro n
    dsimp [b₁]
    exact_mod_cast (by positivity : (5 / 4 : ℝ) + n ≠ 0)
  have hb₂ : ∀ n : ℕ, b₂ + n ≠ 0 := by
    intro n
    dsimp [b₂]
    exact_mod_cast (by positivity : (13 / 8 : ℝ) + n ≠ 0)
  have hb₁1 : ∀ n : ℕ, (b₁ + 1) + n ≠ 0 := by
    intro n
    dsimp [b₁]
    exact_mod_cast (by positivity : (5 / 4 : ℝ) + 1 + n ≠ 0)
  have hb₂1 : ∀ n : ℕ, (b₂ + 1) + n ≠ 0 := by
    intro n
    dsimp [b₂]
    exact_mod_cast (by positivity : (13 / 8 : ℝ) + 1 + n ≠ 0)
  have hf0 : Complex.hypergeometric1F2 a₁ b₁ b₂ 0 = 1 :=
    Complex.hypergeometric1F2_zero_right a₁ b₁ b₂
  have hd1 : deriv (Complex.hypergeometric1F2 a₁ b₁ b₂) 0 = a₁ / (b₁ * b₂) := by
    rw [Complex.deriv_hypergeometric1F2 a₁ hb₁ hb₂ 0,
      Complex.hypergeometric1F2_zero_right, mul_one]
  have hd_fun : deriv (Complex.hypergeometric1F2 a₁ b₁ b₂) =
      fun z : ℂ ↦ (a₁ / (b₁ * b₂)) * Complex.hypergeometric1F2 (a₁ + 1) (b₁ + 1) (b₂ + 1) z :=
    funext (Complex.deriv_hypergeometric1F2 a₁ hb₁ hb₂)
  have hd2 : deriv (deriv (Complex.hypergeometric1F2 a₁ b₁ b₂)) 0 =
      (a₁ / (b₁ * b₂)) * ((a₁ + 1) / ((b₁ + 1) * (b₂ + 1))) := by
    rw [hd_fun]
    have hdiff := (Complex.analyticOnNhd_hypergeometric1F2 (a₁ + 1) hb₁1 hb₂1 0
      (Set.mem_univ 0)).differentiableAt
    rw [deriv_const_mul _ hdiff, Complex.deriv_hypergeometric1F2 (a₁ + 1) hb₁1 hb₂1 0,
      Complex.hypergeometric1F2_zero_right, mul_one]
  change (Complex.hypergeometric1F2 a₁ b₁ b₂ 0).re *
      (deriv (deriv (Complex.hypergeometric1F2 a₁ b₁ b₂)) 0).re ≤
      (deriv (Complex.hypergeometric1F2 a₁ b₁ b₂) 0).re ^ 2 at hineq
  rw [hf0, hd1, hd2] at hineq
  have hre0 : ((1 : ℂ)).re = 1 := Complex.one_re
  have hre1 : (a₁ / (b₁ * b₂)).re = 16 / 65 := by
    have hval : a₁ / (b₁ * b₂) = ((16 / 65 : ℝ) : ℂ) := by
      dsimp [a₁, b₁, b₂]
      push_cast
      norm_num
    rw [hval, Complex.ofReal_re]
  have hre2 : ((a₁ / (b₁ * b₂)) * ((a₁ + 1) / ((b₁ + 1) * (b₂ + 1)))).re = 256 / 4095 := by
    have hval : (a₁ / (b₁ * b₂)) * ((a₁ + 1) / ((b₁ + 1) * (b₂ + 1))) =
        ((256 / 4095 : ℝ) : ℂ) := by
      dsimp [a₁, b₁, b₂]
      push_cast
      norm_num
    rw [hval, Complex.ofReal_re]
  rw [hre0, hre1, hre2] at hineq
  norm_num at hineq

end Papers.arxiv_2312_00426

end
