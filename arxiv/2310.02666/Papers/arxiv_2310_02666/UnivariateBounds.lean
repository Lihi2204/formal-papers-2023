module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswajit Rath, K. Sanjay Kumar, D. Vamshee
   Krishna, "The sharp bound of the third order Hankel determinant for inverse of Ozaki
   close-to-convex functions", arXiv:2310.02666, https://arxiv.org/abs/2310.02666. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Univariate Coefficient Polynomial Bounds

Defines the five degree-six univariate polynomials `psi1`, `psi2`, `psi3`, `psi4`, and `psi5`
arising on the boundary face `y = 1` of the third-order Hankel determinant upper bound for
inverses of Ozaki close-to-convex functions, and proves their sign and numerical bounds on
subintervals of `[0, 2]` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_02666.psi1`, `psi2`, `psi3`, `psi4`, `psi5`: degree-six univariate
  coefficient polynomials $\psi_1(c), \dots, \psi_5(c)$.
- `Papers.arxiv_2310_02666.psi1_nonpos`, `psi1_add_psi2_nonpos`,
  `psi1_add_psi2_add_psi3_nonpos`, `psi1_add_psi2_add_psi3_add_06_psi4_nonpos`, `psi5_nonpos`:
  the five subinterval sign bounds of Lemma 1.2 (a)–(e).
- `Papers.arxiv_2310_02666.psi4_pos_on_Icc`, `psi1_add_psi2_add_psi3_le_neg_23`,
  `psi4_le_63`, `psi5_le_neg_53`, `psi1_add_psi2_add_psi3_add_psi4_neg`: auxiliary univariate
  bounds used in Lemmas 1.3, 1.5, 1.7, and 1.8.

## Source correspondence

In `main.tex` (`arXiv:2310.02666`):
- Lemma 1.2 (`main.tex` lines 155–213): `psi1`–`psi5`, `psi1_nonpos`, `psi1_add_psi2_nonpos`,
  `psi1_add_psi2_add_psi3_nonpos`, `psi1_add_psi2_add_psi3_add_06_psi4_nonpos`, `psi5_nonpos`.
- Proof steps of Lemmas 1.3, 1.5, 1.7, and 1.8 (`main.tex` lines 222, 274, 305–308, 317):
  `psi4_pos_on_Icc`, `psi1_add_psi2_add_psi3_add_06_psi4_neg_of_Ioc`,
  `psi1_add_psi2_add_psi3_le_neg_23`, `psi4_le_63`, `psi5_le_neg_53`,
  `psi1_add_psi2_add_psi3_add_psi4_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_02666

noncomputable section

/-- First degree-six univariate coefficient polynomial $\psi_1(c)$ on $[0, 2]$. -/
def psi1 (c : ℝ) : ℝ :=
  -160 * c ^ 2 + 16 * c ^ 3 + 20 * c ^ 4 - 4 * c ^ 5 + 5 / 4 * c ^ 6

/-- Second degree-six univariate coefficient polynomial $\psi_2(c)$ on $[0, 2]$. -/
def psi2 (c : ℝ) : ℝ :=
  32 * c + 48 * c ^ 2 + 32 * c ^ 3 + 14 * c ^ 4 - 10 * c ^ 5 - 13 / 2 * c ^ 6

/-- Third degree-six univariate coefficient polynomial $\psi_3(c)$ on $[0, 2]$. -/
def psi3 (c : ℝ) : ℝ :=
  -256 + 64 * c + 276 * c ^ 2 - 48 * c ^ 3 - 82 * c ^ 4 + 8 * c ^ 5 + 29 / 4 * c ^ 6

/-- Fourth degree-six univariate coefficient polynomial $\psi_4(c)$ on $[0, 2]$. -/
def psi4 (c : ℝ) : ℝ :=
  320 - 32 * c - 272 * c ^ 2 - 32 * c ^ 3 + 76 * c ^ 4 + 10 * c ^ 5 - 7 * c ^ 6

/-- Fifth degree-six univariate coefficient polynomial $\psi_5(c)$ on $[0, 2]$. -/
def psi5 (c : ℝ) : ℝ :=
  -64 - 64 * c + 48 * c ^ 2 + 32 * c ^ 3 - 12 * c ^ 4 - 4 * c ^ 5 + c ^ 6

/-- Definitional formula for `psi1`. -/
theorem psi1_def (c : ℝ) :
    psi1 c = -160 * c ^ 2 + 16 * c ^ 3 + 20 * c ^ 4 - 4 * c ^ 5 + 5 / 4 * c ^ 6 := by
  rw [psi1]

/-- Definitional formula for `psi2`. -/
theorem psi2_def (c : ℝ) :
    psi2 c = 32 * c + 48 * c ^ 2 + 32 * c ^ 3 + 14 * c ^ 4 - 10 * c ^ 5 - 13 / 2 * c ^ 6 := by
  rw [psi2]

/-- Definitional formula for `psi3`. -/
theorem psi3_def (c : ℝ) :
    psi3 c =
      -256 + 64 * c + 276 * c ^ 2 - 48 * c ^ 3 - 82 * c ^ 4 + 8 * c ^ 5 + 29 / 4 * c ^ 6 := by
  rw [psi3]

/-- Definitional formula for `psi4`. -/
theorem psi4_def (c : ℝ) :
    psi4 c = 320 - 32 * c - 272 * c ^ 2 - 32 * c ^ 3 + 76 * c ^ 4 + 10 * c ^ 5 - 7 * c ^ 6 := by
  rw [psi4]

/-- Definitional formula for `psi5`. -/
theorem psi5_def (c : ℝ) :
    psi5 c = -64 - 64 * c + 48 * c ^ 2 + 32 * c ^ 3 - 12 * c ^ 4 - 4 * c ^ 5 + c ^ 6 := by
  rw [psi5]

private theorem poly_neg_of_bernstein6 {a b c P B₀ B₁ B₂ B₃ B₄ B₅ B₆ : ℝ}
    (hab : a < b) (hc : c ∈ Set.Icc a b)
    (hB₀ : B₀ < 0) (hB₁ : B₁ < 0) (hB₂ : B₂ < 0) (hB₃ : B₃ < 0)
    (hB₄ : B₄ < 0) (hB₅ : B₅ < 0) (hB₆ : B₆ < 0)
    (hid : (b - a) ^ 6 * P =
      B₀ * (b - c) ^ 6 +
      B₁ * (c - a) * (b - c) ^ 5 +
      B₂ * (c - a) ^ 2 * (b - c) ^ 4 +
      B₃ * (c - a) ^ 3 * (b - c) ^ 3 +
      B₄ * (c - a) ^ 4 * (b - c) ^ 2 +
      B₅ * (c - a) ^ 5 * (b - c) +
      B₆ * (c - a) ^ 6) :
    P < 0 := by
  have hca : 0 ≤ c - a := sub_nonneg.mpr hc.1
  have hbc : 0 ≤ b - c := sub_nonneg.mpr hc.2
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht₁ : B₁ * (c - a) * (b - c) ^ 5 ≤ 0 := by
    rw [mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₁) (by positivity)
  have ht₂ : B₂ * (c - a) ^ 2 * (b - c) ^ 4 ≤ 0 := by
    rw [mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₂) (by positivity)
  have ht₃ : B₃ * (c - a) ^ 3 * (b - c) ^ 3 ≤ 0 := by
    rw [mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₃) (by positivity)
  have ht₄ : B₄ * (c - a) ^ 4 * (b - c) ^ 2 ≤ 0 := by
    rw [mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₄) (by positivity)
  have ht₅ : B₅ * (c - a) ^ 5 * (b - c) ≤ 0 := by
    rw [mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₅) (by positivity)
  have hsum : (b - a) ^ 6 * P < 0 := by
    rcases eq_or_lt_of_le hca with hca0 | hca_pos
    · have hbc_pos : 0 < b - c := by linarith
      have ht₀ : B₀ * (b - c) ^ 6 < 0 := mul_neg_of_neg_of_pos hB₀ (by positivity)
      have ht₆ : B₆ * (c - a) ^ 6 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₆) (by positivity)
      linarith
    · have ht₀ : B₀ * (b - c) ^ 6 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₀) (by positivity)
      have ht₆ : B₆ * (c - a) ^ 6 < 0 := mul_neg_of_neg_of_pos hB₆ (by positivity)
      linarith
  by_contra hP
  push Not at hP
  have hpos : 0 ≤ (b - a) ^ 6 * P := by positivity
  linarith

private theorem poly_nonpos_of_bernstein6 {a b c P B₀ B₁ B₂ B₃ B₄ B₅ B₆ : ℝ}
    (hab : a < b) (hc : c ∈ Set.Icc a b)
    (hB₀ : B₀ ≤ 0) (hB₁ : B₁ ≤ 0) (hB₂ : B₂ ≤ 0) (hB₃ : B₃ ≤ 0)
    (hB₄ : B₄ ≤ 0) (hB₅ : B₅ ≤ 0) (hB₆ : B₆ ≤ 0)
    (hid : (b - a) ^ 6 * P =
      B₀ * (b - c) ^ 6 +
      B₁ * (c - a) * (b - c) ^ 5 +
      B₂ * (c - a) ^ 2 * (b - c) ^ 4 +
      B₃ * (c - a) ^ 3 * (b - c) ^ 3 +
      B₄ * (c - a) ^ 4 * (b - c) ^ 2 +
      B₅ * (c - a) ^ 5 * (b - c) +
      B₆ * (c - a) ^ 6) :
    P ≤ 0 := by
  have hca : 0 ≤ c - a := sub_nonneg.mpr hc.1
  have hbc : 0 ≤ b - c := sub_nonneg.mpr hc.2
  have hba : 0 < (b - a) ^ 6 := pow_pos (sub_pos.mpr hab) 6
  have ht₀ : B₀ * (b - c) ^ 6 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB₀ (by positivity)
  have ht₁ : B₁ * (c - a) * (b - c) ^ 5 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hB₁ (by positivity)
  have ht₂ : B₂ * (c - a) ^ 2 * (b - c) ^ 4 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hB₂ (by positivity)
  have ht₃ : B₃ * (c - a) ^ 3 * (b - c) ^ 3 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hB₃ (by positivity)
  have ht₄ : B₄ * (c - a) ^ 4 * (b - c) ^ 2 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hB₄ (by positivity)
  have ht₅ : B₅ * (c - a) ^ 5 * (b - c) ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hB₅ (by positivity)
  have ht₆ : B₆ * (c - a) ^ 6 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB₆ (by positivity)
  have hsum : (b - a) ^ 6 * P ≤ 0 := by linarith
  by_contra hP
  push Not at hP
  have hpos : 0 < (b - a) ^ 6 * P := mul_pos hba hP
  linarith

/-- Nonpositivity of $\psi_1(c)$ on $[0, 2]$. -/
theorem psi1_nonpos : ∀ c ∈ Set.Icc (0 : ℝ) 2, psi1 c ≤ 0 := by
  intro c hc
  have hdecomp : psi1 c = -48 * c ^ 2 - 3 / 4 * c ^ 6 -
      2 * c ^ 2 * (4 - c ^ 2) * ((c - 1) ^ 2 + 13) := by
    rw [psi1_def]
    ring
  have h4c2 : 0 ≤ 4 - c ^ 2 := by
    have h1 : 0 ≤ 2 - c := sub_nonneg.mpr hc.2
    have h2 : 0 ≤ 2 + c := by linarith [hc.1]
    have hmul : 0 ≤ (2 - c) * (2 + c) := mul_nonneg h1 h2
    linarith [show (2 - c) * (2 + c) = 4 - c ^ 2 by ring]
  have hterm : 0 ≤ 2 * c ^ 2 * (4 - c ^ 2) * ((c - 1) ^ 2 + 13) := by positivity
  have hc2 : 0 ≤ c ^ 2 := by positivity
  have hc6 : 0 ≤ c ^ 6 := by positivity
  linarith

private theorem psi1_add_psi2_neg_left :
    ∀ c ∈ Set.Icc (87137 / 250000 : ℝ) 1, psi1 c + psi2 c < 0 := by
  intro c hc
  refine poly_neg_of_bernstein6
    (B₀ := -3134453215553403118711896789 / 976562500000000000000000000000000)
    (B₁ := -30558779629508972181213110587 / 1953125000000000000000000000)
    (B₂ := -1514889959610400617786699 / 15625000000000000000000)
    (B₃ := -3295413267930101533 / 15625000000000000)
    (B₄ := -51864066882939 / 250000000000)
    (B₅ := -47352699 / 500000)
    (B₆ := -69 / 4)
    (by norm_num) hc (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rw [psi1_def, psi2_def]
  ring

private theorem psi1_add_psi2_neg_right :
    ∀ c ∈ Set.Icc (1 : ℝ) 2, psi1 c + psi2 c < 0 := by
  intro c hc
  refine poly_neg_of_bernstein6
    (B₀ := -69 / 4) (B₁ := -117) (B₂ := -309) (B₃ := -472)
    (B₄ := -588) (B₅ := -560) (B₆ := -240)
    (by norm_num) hc (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rw [psi1_def, psi2_def]
  ring

/-- Nonpositivity of $\psi_1(c) + \psi_2(c)$ on $[87137 / 250000, 2]$. -/
theorem psi1_add_psi2_nonpos_Icc :
    ∀ c ∈ Set.Icc (87137 / 250000 : ℝ) 2, psi1 c + psi2 c ≤ 0 := by
  intro c hc
  rcases le_or_gt c 1 with hc1 | hc1
  · exact le_of_lt (psi1_add_psi2_neg_left c ⟨hc.1, hc1⟩)
  · exact le_of_lt (psi1_add_psi2_neg_right c ⟨le_of_lt hc1, hc.2⟩)

/-- Nonpositivity of $\psi_1(c) + \psi_2(c)$ on $(87137 / 250000, 2]$. -/
theorem psi1_add_psi2_nonpos :
    ∀ c ∈ Set.Ioc (87137 / 250000 : ℝ) 2, psi1 c + psi2 c ≤ 0 := by
  intro c hc
  exact psi1_add_psi2_nonpos_Icc c ⟨le_of_lt hc.1, hc.2⟩

/-- Nonpositivity of $\psi_1(c) + \psi_2(c) + \psi_3(c)$ on $[87137 / 250000, 4511 / 4000]$. -/
theorem psi1_add_psi2_add_psi3_nonpos_Icc :
    ∀ c ∈ Set.Icc (87137 / 250000 : ℝ) (4511 / 4000), psi1 c + psi2 c + psi3 c ≤ 0 := by
  intro c hc
  refine le_of_lt (poly_neg_of_bernstein6
    (B₀ := -24823173345029425317793296434945391 / 122070312500000000000000000000000)
    (B₁ := -1037945045266046579046057808135419 / 976562500000000000000000000000)
    (B₂ := -13668439784679433087611982656957 / 6250000000000000000000000000)
    (B₃ := -55514507770689712690565277657 / 25000000000000000000000000)
    (B₄ := -1821648329512077276173415213 / 1600000000000000000000000)
    (B₅ := -17246270043231504073984539 / 64000000000000000000000)
    (B₆ := -48392924291642592713439 / 2048000000000000000000)
    (by norm_num) hc (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_)
  rw [psi1_def, psi2_def, psi3_def]
  ring

/-- Nonpositivity of $\psi_1(c) + \psi_2(c) + \psi_3(c)$ on $(87137 / 250000, 4511 / 4000]$. -/
theorem psi1_add_psi2_add_psi3_nonpos :
    ∀ c ∈ Set.Ioc (87137 / 250000 : ℝ) (4511 / 4000), psi1 c + psi2 c + psi3 c ≤ 0 := by
  intro c hc
  exact psi1_add_psi2_add_psi3_nonpos_Icc c ⟨le_of_lt hc.1, hc.2⟩

/-- Nonpositivity of $\psi_1(c) + \psi_2(c) + \psi_3(c) + \frac{3}{5}\psi_4(c)$ on
$[4511 / 4000, 2]$. -/
theorem psi1_add_psi2_add_psi3_add_06_psi4_nonpos :
    ∀ c ∈ Set.Icc (4511 / 4000 : ℝ) 2, psi1 c + psi2 c + psi3 c + 3 / 5 * psi4 c ≤ 0 := by
  intro c hc
  refine le_of_lt (poly_neg_of_bernstein6
    (B₀ := -252266857480913164884171 / 20480000000000000000000)
    (B₁ := -130886396885793141183 / 1280000000000000000)
    (B₂ := -17194694840785461 / 40000000000000)
    (B₃ := -10050808580691 / 10000000000)
    (B₄ := -207920967 / 160000)
    (B₅ := -1091733 / 1250)
    (B₆ := -240)
    (by norm_num) hc (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_)
  rw [psi1_def, psi2_def, psi3_def, psi4_def]
  ring

/-- Nonpositivity of $\psi_5(c)$ on $[0, 2]$. -/
theorem psi5_nonpos : ∀ c ∈ Set.Icc (0 : ℝ) 2, psi5 c ≤ 0 := by
  intro c hc
  have hdecomp : psi5 c = -(4 - c ^ 2) ^ 2 * (8 - (c - 2) ^ 2) := by
    rw [psi5_def]
    ring
  have hsq1 : 0 ≤ (4 - c ^ 2) ^ 2 := by positivity
  have hcm2_sq : (c - 2) ^ 2 ≤ 4 := by
    have hnonneg : 0 ≤ (2 - c) ^ 2 := by positivity
    linarith [show (c - 2) ^ 2 = (2 - c) ^ 2 by ring,
      show 4 - (2 - c) ^ 2 = c * (4 - c) by ring,
      mul_nonneg hc.1 (show 0 ≤ 4 - c by linarith [hc.2])]
  have hpos2 : 0 ≤ 8 - (c - 2) ^ 2 := by linarith
  have hprod : 0 ≤ (4 - c ^ 2) ^ 2 * (8 - (c - 2) ^ 2) := mul_nonneg hsq1 hpos2
  linarith

/-- Strict positivity of $\psi_4(c)$ on $[0, 4511 / 4000]$. -/
theorem psi4_pos_on_Icc : ∀ c ∈ Set.Icc (0 : ℝ) (4511 / 4000), 0 < psi4 c := by
  intro c hc
  have hneg : -psi4 c < 0 := poly_neg_of_bernstein6
    (B₀ := -320)
    (B₁ := -235489 / 125)
    (B₂ := -4273624943 / 1000000)
    (B₃ := -9218964659169 / 2000000000)
    (B₄ := -150319956952204179 / 64000000000000)
    (B₅ := -49380668470102056351 / 102400000000000000)
    (B₆ := -77220795145170920750073 / 4096000000000000000000)
    (by norm_num) hc (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  · linarith
  · rw [psi4_def]
    ring

/-- Nonpositivity of $\psi_1(c) + \psi_2(c)$ on $(87137 / 250000, 4511 / 4000]$. -/
theorem psi1_add_psi2_nonpos_of_le_cb :
    ∀ c ∈ Set.Ioc (87137 / 250000 : ℝ) (4511 / 4000), psi1 c + psi2 c ≤ 0 := by
  intro c hc
  have hle2 : c ≤ 2 := by linarith [hc.2]
  exact psi1_add_psi2_nonpos c ⟨hc.1, hle2⟩

/-- Strict negativity of $\psi_1(c) + \psi_2(c) + \psi_3(c) + \frac{3}{5}\psi_4(c)$ on
$(87137 / 250000, 4511 / 4000]$. -/
theorem psi1_add_psi2_add_psi3_add_06_psi4_neg_of_Ioc :
    ∀ c ∈ Set.Ioc (87137 / 250000 : ℝ) (4511 / 4000),
      psi1 c + psi2 c + psi3 c + 3 / 5 * psi4 c < 0 := by
  intro c hc
  refine poly_neg_of_bernstein6
    (B₀ := -46370468492064320362814504735850699 / 1220703125000000000000000000000000)
    (B₁ := -1693994633686700272519156074047391 / 9765625000000000000000000000000)
    (B₂ := -19411659697696891193017636645473 / 62500000000000000000000000000)
    (B₃ := -69744345127304618473884478773 / 250000000000000000000000000)
    (B₄ := -2250009771832718370347778657 / 16000000000000000000000000)
    (B₅ := -31092310200062820747655071 / 640000000000000000000000)
    (B₆ := -252266857480913164884171 / 20480000000000000000000)
    (by norm_num) ⟨le_of_lt hc.1, hc.2⟩ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rw [psi1_def, psi2_def, psi3_def, psi4_def]
  ring

/-- Upper bound $\psi_1(c) + \psi_2(c) + \psi_3(c) \le -23$ on $[1, 4511 / 4000]$. -/
theorem psi1_add_psi2_add_psi3_le_neg_23 :
    ∀ c ∈ Set.Icc (1 : ℝ) (4511 / 4000), psi1 c + psi2 c + psi3 c ≤ -23 := by
  intro c hc
  have hneg : psi1 c + psi2 c + psi3 c + 23 < 0 := poly_neg_of_bernstein6
    (B₀ := -25)
    (B₁ := -245323 / 2000)
    (B₂ := -1926566317 / 8000000)
    (B₃ := -3793762476043 / 16000000000)
    (B₄ := -1888536176658923 / 16000000000000)
    (B₅ := -12652550231700281347 / 512000000000000000)
    (B₆ := -1288924291642592713439 / 2048000000000000000000)
    (by norm_num) hc (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  · linarith
  · rw [psi1_def, psi2_def, psi3_def]
    ring

/-- Upper bound $\psi_4(c) \le 63$ on $[1, 4511 / 4000]$. -/
theorem psi4_le_63 :
    ∀ c ∈ Set.Icc (1 : ℝ) (4511 / 4000), psi4 c ≤ 63 := by
  intro c hc
  have hle : psi4 c - 63 ≤ 0 := poly_nonpos_of_bernstein6
    (B₀ := 0)
    (B₁ := -4599 / 100)
    (B₂ := -3657526957 / 16000000)
    (B₃ := -3631984361901 / 8000000000)
    (B₄ := -115280879002786539 / 256000000000000)
    (B₅ := -7138257905998898301 / 32000000000000000)
    (B₆ := -180827204854829079249927 / 4096000000000000000000)
    (by norm_num) hc (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  · linarith
  · rw [psi4_def]
    ring

/-- Upper bound $\psi_5(c) \le -53$ on $[1, 4511 / 4000]$. -/
theorem psi5_le_neg_53 :
    ∀ c ∈ Set.Icc (1 : ℝ) (4511 / 4000), psi5 c ≤ -53 := by
  intro c hc
  have hneg : psi5 c + 53 < 0 := poly_neg_of_bernstein6
    (B₀ := -10)
    (B₁ := -103137 / 2000)
    (B₂ := -1713207313 / 16000000)
    (B₃ := -1803070147479 / 16000000000)
    (B₄ := -15695984161994897 / 256000000000000)
    (B₅ := -7684343711881324449 / 512000000000000000)
    (B₆ := -3608446925435854917439 / 4096000000000000000000)
    (by norm_num) hc (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  · linarith
  · rw [psi5_def]
    ring

/-- Strict negativity of $\psi_1(c) + \psi_2(c) + \psi_3(c) + \psi_4(c)$ on
$[4511 / 4000, 2]$. -/
theorem psi1_add_psi2_add_psi3_add_psi4_neg :
    ∀ c ∈ Set.Icc (4511 / 4000 : ℝ) 2, psi1 c + psi2 c + psi3 c + psi4 c < 0 := by
  intro c hc
  refine poly_neg_of_bernstein6
    (B₀ := -3913010687622852935361 / 819200000000000000000)
    (B₁ := -21914199222826816857 / 128000000000000000)
    (B₂ := -26719990105970589 / 32000000000000)
    (B₃ := -1722322232817 / 1000000000)
    (B₄ := -7293266367 / 4000000)
    (B₅ := -251841 / 250)
    (B₆ := -240)
    (by norm_num) hc (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rw [psi1_def, psi2_def, psi3_def, psi4_def]
  ring

end

end Papers.arxiv_2310_02666
