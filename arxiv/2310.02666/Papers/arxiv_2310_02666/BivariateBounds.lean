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

public import Papers.arxiv_2310_02666.Defs
public import Papers.arxiv_2310_02666.UnivariateBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Polynomial Bounds and the Boundary Face $y = 1$

Defines the bivariate polynomials `Psi`, `Phi`, and `Gamma` together with their univariate
coefficient families `phi1`–`phi7` and `gamma1`–`gamma7`, proves the six regional bounds on
`[0, 2] × [0, 1]`, and establishes the uniform upper bound `vartheta c x 1 ≤ 320` across the
entire `y = 1` face of the cuboid `[0, 2] × [0, 1] × [0, 1]` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_02666.Psi`, `vartheta_one_eq_Psi`: boundary face polynomial
  $\Psi(c, x) = \vartheta(c, x, 1)$.
- `Papers.arxiv_2310_02666.phi1`–`phi7`, `Phi`, `Psi_sub_320_eq_Phi`: shifted face polynomial
  $\Phi(c, x) = \Psi(c, x) - 320$ expanded in powers of $c$.
- `Papers.arxiv_2310_02666.gamma1`–`gamma7`, `Gamma`, `upper_quad_eq_Gamma`: upper degree-four
  tail polynomial $\Gamma(c, x)$ expanded in powers of $c$.
- `Papers.arxiv_2310_02666.psi_le_320_region1`, `psi_le_320_region1_Icc`, `phi_neg_region2`,
  `phi_nonpos_region2_Icc`, `psi_le_320_region3`, `psi_le_320_region3_Icc`, `gamma_neg_region4`,
  `gamma_phi7_neg_region4`, `phi_neg_region4`, `psi_le_320_region5`, `psi_le_320_region6`:
  regional bounds partitioning `[0, 2] × [0, 1]`.
- `Papers.arxiv_2310_02666.vartheta_le_320_of_y_eq_one`: global bound $\vartheta(c, x, 1) \le
  320$ for $(c, x) \in [0, 2] \times [0, 1]$.

## Source correspondence

In `main.tex` (`arXiv:2310.02666`):
- Lemma 1.3 (`main.tex` lines 214–250): `Psi`, `psi_le_320_region1_Icc`, `psi_le_320_region1`.
- Lemma 1.4 (`main.tex` lines 251–269): `phi1`–`phi7`, `Phi`, `Psi_sub_320_eq_Phi`,
  `phi_neg_region2`, `phi_nonpos_region2_Icc`.
- Lemma 1.5 (`main.tex` lines 270–281): `psi_le_320_region3_Icc`, `psi_le_320_region3`.
- Lemma 1.6 (`main.tex` lines 282–300): `gamma1`–`gamma7`, `Gamma`, `upper_quad_eq_Gamma`,
  `gamma_neg_region4`, `gamma_phi7_neg_region4`, `phi_neg_region4` (covering both the $\gamma_7$
  expansion `Gamma`, the $+\phi_7(x) c^6$ display on line 285, and the conclusion $\Phi(c, x) < 0$
  on line 293).
- Lemma 1.7 (`main.tex` lines 301–312): `psi_le_320_region5`.
- Lemma 1.8 (`main.tex` lines 313–324): `psi_le_320_region6`.
- Theorem 2.1, Case C(vi) (`main.tex` lines 544–547): `vartheta_one_eq_Psi`,
  `vartheta_le_320_of_y_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_02666

noncomputable section

/-! ### Bivariate polynomial definitions and bridge identities -/

/-- The bivariate polynomial $\Psi(c, x) = 320 + \sum_{k=1}^5 \psi_k(c) x^{k-1}$ representing
$\vartheta(c, x, 1)$ on the boundary face $y = 1$. -/
def Psi (c x : ℝ) : ℝ :=
  320 + psi1 c + psi2 c * x + psi3 c * x ^ 2 + psi4 c * x ^ 3 + psi5 c * x ^ 4

/-- Definitional formula for `Psi`. -/
theorem Psi_def (c x : ℝ) :
    Psi c x = 320 + psi1 c + psi2 c * x + psi3 c * x ^ 2 + psi4 c * x ^ 3 + psi5 c * x ^ 4 := by
  rw [Psi]

/-- Constant-in-$c$ coefficient polynomial $\phi_1(x)$ of $\Phi(c, x)$. -/
def phi1 (x : ℝ) : ℝ :=
  -256 * x ^ 2 + 320 * x ^ 3 - 64 * x ^ 4

/-- Linear-in-$c$ coefficient polynomial $\phi_2(x)$ of $\Phi(c, x)$. -/
def phi2 (x : ℝ) : ℝ :=
  32 * x + 64 * x ^ 2 - 32 * x ^ 3 - 64 * x ^ 4

/-- Degree-two-in-$c$ coefficient polynomial $\phi_3(x)$ of $\Phi(c, x)$. -/
def phi3 (x : ℝ) : ℝ :=
  -160 + 48 * x + 276 * x ^ 2 - 272 * x ^ 3 + 48 * x ^ 4

/-- Degree-three-in-$c$ coefficient polynomial $\phi_4(x)$ of $\Phi(c, x)$. -/
def phi4 (x : ℝ) : ℝ :=
  16 + 32 * x - 48 * x ^ 2 - 32 * x ^ 3 + 32 * x ^ 4

/-- Degree-four-in-$c$ coefficient polynomial $\phi_5(x)$ of $\Phi(c, x)$. -/
def phi5 (x : ℝ) : ℝ :=
  20 + 14 * x - 82 * x ^ 2 + 76 * x ^ 3 - 12 * x ^ 4

/-- Degree-five-in-$c$ coefficient polynomial $\phi_6(x)$ of $\Phi(c, x)$. -/
def phi6 (x : ℝ) : ℝ :=
  -4 - 10 * x + 8 * x ^ 2 + 10 * x ^ 3 - 4 * x ^ 4

/-- Degree-six-in-$c$ coefficient polynomial $\phi_7(x)$ of $\Phi(c, x)$. -/
def phi7 (x : ℝ) : ℝ :=
  5 / 4 - 13 / 2 * x + 29 / 4 * x ^ 2 - 7 * x ^ 3 + x ^ 4

/-- Definitional formula for `phi1`. -/
theorem phi1_def (x : ℝ) : phi1 x = -256 * x ^ 2 + 320 * x ^ 3 - 64 * x ^ 4 := by
  rw [phi1]

/-- Definitional formula for `phi2`. -/
theorem phi2_def (x : ℝ) : phi2 x = 32 * x + 64 * x ^ 2 - 32 * x ^ 3 - 64 * x ^ 4 := by
  rw [phi2]

/-- Definitional formula for `phi3`. -/
theorem phi3_def (x : ℝ) :
    phi3 x = -160 + 48 * x + 276 * x ^ 2 - 272 * x ^ 3 + 48 * x ^ 4 := by
  rw [phi3]

/-- Definitional formula for `phi4`. -/
theorem phi4_def (x : ℝ) : phi4 x = 16 + 32 * x - 48 * x ^ 2 - 32 * x ^ 3 + 32 * x ^ 4 := by
  rw [phi4]

/-- Definitional formula for `phi5`. -/
theorem phi5_def (x : ℝ) : phi5 x = 20 + 14 * x - 82 * x ^ 2 + 76 * x ^ 3 - 12 * x ^ 4 := by
  rw [phi5]

/-- Definitional formula for `phi6`. -/
theorem phi6_def (x : ℝ) : phi6 x = -4 - 10 * x + 8 * x ^ 2 + 10 * x ^ 3 - 4 * x ^ 4 := by
  rw [phi6]

/-- Definitional formula for `phi7`. -/
theorem phi7_def (x : ℝ) :
    phi7 x = 5 / 4 - 13 / 2 * x + 29 / 4 * x ^ 2 - 7 * x ^ 3 + x ^ 4 := by
  rw [phi7]

/-- The shifted bivariate polynomial $\Phi(c, x) = \sum_{k=1}^7 \phi_k(x) c^{k-1}$ equal to
$\Psi(c, x) - 320$. -/
def Phi (c x : ℝ) : ℝ :=
  phi1 x + phi2 x * c + phi3 x * c ^ 2 + phi4 x * c ^ 3 + phi5 x * c ^ 4 +
    phi6 x * c ^ 5 + phi7 x * c ^ 6

/-- Definitional formula for `Phi`. -/
theorem Phi_def (c x : ℝ) :
    Phi c x = phi1 x + phi2 x * c + phi3 x * c ^ 2 + phi4 x * c ^ 3 + phi5 x * c ^ 4 +
      phi6 x * c ^ 5 + phi7 x * c ^ 6 := by
  rw [Phi]

/-- Constant-in-$c$ coefficient polynomial $\gamma_1(x)$ of $\Gamma(c, x)$. -/
def gamma1 (x : ℝ) : ℝ :=
  -256 * x ^ 2 + 320 * x ^ 3 - 64 * x ^ 4

/-- Linear-in-$c$ coefficient polynomial $\gamma_2(x)$ of $\Gamma(c, x)$. -/
def gamma2 (x : ℝ) : ℝ :=
  96 * x ^ 2 - 32 * x ^ 3 - 64 * x ^ 4

/-- Degree-two-in-$c$ coefficient polynomial $\gamma_3(x)$ of $\Gamma(c, x)$. -/
def gamma3 (x : ℝ) : ℝ :=
  164 * x ^ 2 - 272 * x ^ 3 + 48 * x ^ 4

/-- Degree-three-in-$c$ coefficient polynomial $\gamma_4(x)$ of $\Gamma(c, x)$. -/
def gamma4 (x : ℝ) : ℝ :=
  -32 * x ^ 3 + 32 * x ^ 4

/-- Degree-four-in-$c$ coefficient polynomial $\gamma_5(x)$ of $\Gamma(c, x)$. -/
def gamma5 (x : ℝ) : ℝ :=
  -48 * x ^ 2 + 76 * x ^ 3 - 12 * x ^ 4

/-- Degree-five-in-$c$ coefficient polynomial $\gamma_6(x)$ of $\Gamma(c, x)$. -/
def gamma6 (x : ℝ) : ℝ :=
  -6 * x ^ 2 + 10 * x ^ 3 - 4 * x ^ 4

/-- Degree-six-in-$c$ coefficient polynomial $\gamma_7(x)$ of $\Gamma(c, x)$. -/
def gamma7 (x : ℝ) : ℝ :=
  2 * x ^ 2 - 7 * x ^ 3 + x ^ 4

/-- Definitional formula for `gamma1`. -/
theorem gamma1_def (x : ℝ) : gamma1 x = -256 * x ^ 2 + 320 * x ^ 3 - 64 * x ^ 4 := by
  rw [gamma1]

/-- Definitional formula for `gamma2`. -/
theorem gamma2_def (x : ℝ) : gamma2 x = 96 * x ^ 2 - 32 * x ^ 3 - 64 * x ^ 4 := by
  rw [gamma2]

/-- Definitional formula for `gamma3`. -/
theorem gamma3_def (x : ℝ) : gamma3 x = 164 * x ^ 2 - 272 * x ^ 3 + 48 * x ^ 4 := by
  rw [gamma3]

/-- Definitional formula for `gamma4`. -/
theorem gamma4_def (x : ℝ) : gamma4 x = -32 * x ^ 3 + 32 * x ^ 4 := by
  rw [gamma4]

/-- Definitional formula for `gamma5`. -/
theorem gamma5_def (x : ℝ) : gamma5 x = -48 * x ^ 2 + 76 * x ^ 3 - 12 * x ^ 4 := by
  rw [gamma5]

/-- Definitional formula for `gamma6`. -/
theorem gamma6_def (x : ℝ) : gamma6 x = -6 * x ^ 2 + 10 * x ^ 3 - 4 * x ^ 4 := by
  rw [gamma6]

/-- Definitional formula for `gamma7`. -/
theorem gamma7_def (x : ℝ) : gamma7 x = 2 * x ^ 2 - 7 * x ^ 3 + x ^ 4 := by
  rw [gamma7]

/-- The bivariate polynomial $\Gamma(c, x) = \sum_{k=1}^7 \gamma_k(x) c^{k-1}$ equal to
$(\psi_1(c) + \psi_2(c) + \psi_3(c)) x^2 + \psi_4(c) x^3 + \psi_5(c) x^4$. -/
def Gamma (c x : ℝ) : ℝ :=
  gamma1 x + gamma2 x * c + gamma3 x * c ^ 2 + gamma4 x * c ^ 3 + gamma5 x * c ^ 4 +
    gamma6 x * c ^ 5 + gamma7 x * c ^ 6

/-- Definitional formula for `Gamma`. -/
theorem Gamma_def (c x : ℝ) :
    Gamma c x = gamma1 x + gamma2 x * c + gamma3 x * c ^ 2 + gamma4 x * c ^ 3 +
      gamma5 x * c ^ 4 + gamma6 x * c ^ 5 + gamma7 x * c ^ 6 := by
  rw [Gamma]

/-- On the face $y = 1$, the three-variable polynomial `vartheta c x 1` coincides with `Psi c x`. -/
theorem vartheta_one_eq_Psi (c x : ℝ) : vartheta c x 1 = Psi c x := by
  rw [vartheta_def, Psi_def, psi1_def, psi2_def, psi3_def, psi4_def, psi5_def]
  ring

/-- Algebraic equivalence between `Psi c x - 320` and `Phi c x`. -/
theorem Psi_sub_320_eq_Phi (c x : ℝ) : Psi c x - 320 = Phi c x := by
  rw [Psi_def, Phi_def, psi1_def, psi2_def, psi3_def, psi4_def, psi5_def,
    phi1_def, phi2_def, phi3_def, phi4_def, phi5_def, phi6_def, phi7_def]
  ring

/-- Algebraic equivalence between the quadratic-to-quartic tail
$(\psi_1(c) + \psi_2(c) + \psi_3(c)) x^2 + \psi_4(c) x^3 + \psi_5(c) x^4$ and `Gamma c x`. -/
theorem upper_quad_eq_Gamma (c x : ℝ) :
    (psi1 c + psi2 c + psi3 c) * x ^ 2 + psi4 c * x ^ 3 + psi5 c * x ^ 4 = Gamma c x := by
  rw [Gamma_def, psi1_def, psi2_def, psi3_def, psi4_def, psi5_def,
    gamma1_def, gamma2_def, gamma3_def, gamma4_def, gamma5_def, gamma6_def, gamma7_def]
  ring

/-! ### Private Bernstein positivity helpers -/

private theorem poly_neg_of_bernstein4 {a b t P B₀ B₁ B₂ B₃ B₄ : ℝ}
    (hab : a < b) (ht : t ∈ Set.Icc a b)
    (hB₀ : B₀ < 0) (hB₁ : B₁ < 0) (hB₂ : B₂ < 0) (hB₃ : B₃ < 0) (hB₄ : B₄ < 0)
    (hid : (b - a) ^ 4 * P =
      B₀ * (b - t) ^ 4 +
      B₁ * (t - a) * (b - t) ^ 3 +
      B₂ * (t - a) ^ 2 * (b - t) ^ 2 +
      B₃ * (t - a) ^ 3 * (b - t) +
      B₄ * (t - a) ^ 4) :
    P < 0 := by
  have hta : 0 ≤ t - a := sub_nonneg.mpr ht.1
  have hbt : 0 ≤ b - t := sub_nonneg.mpr ht.2
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht₁ : B₁ * (t - a) * (b - t) ^ 3 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₁) (by positivity)
  have ht₂ : B₂ * (t - a) ^ 2 * (b - t) ^ 2 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₂) (by positivity)
  have ht₃ : B₃ * (t - a) ^ 3 * (b - t) ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₃) (by positivity)
  have hsum : (b - a) ^ 4 * P < 0 := by
    rcases eq_or_lt_of_le hta with hta0 | hta_pos
    · have hbt_pos : 0 < b - t := by linarith
      have ht₀ : B₀ * (b - t) ^ 4 < 0 := mul_neg_of_neg_of_pos hB₀ (by positivity)
      have ht₄ : B₄ * (t - a) ^ 4 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₄) (by positivity)
      linarith
    · have ht₀ : B₀ * (b - t) ^ 4 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₀) (by positivity)
      have ht₄ : B₄ * (t - a) ^ 4 < 0 := mul_neg_of_neg_of_pos hB₄ (by positivity)
      linarith
  by_contra hP
  push Not at hP
  have hpos : 0 ≤ (b - a) ^ 4 * P := by positivity
  linarith

private theorem poly_nonpos_of_bernstein4 {a b t P B₀ B₁ B₂ B₃ B₄ : ℝ}
    (hab : a < b) (ht : t ∈ Set.Icc a b)
    (hB₀ : B₀ ≤ 0) (hB₁ : B₁ ≤ 0) (hB₂ : B₂ ≤ 0) (hB₃ : B₃ ≤ 0) (hB₄ : B₄ ≤ 0)
    (hid : (b - a) ^ 4 * P =
      B₀ * (b - t) ^ 4 +
      B₁ * (t - a) * (b - t) ^ 3 +
      B₂ * (t - a) ^ 2 * (b - t) ^ 2 +
      B₃ * (t - a) ^ 3 * (b - t) +
      B₄ * (t - a) ^ 4) :
    P ≤ 0 := by
  have hta : 0 ≤ t - a := sub_nonneg.mpr ht.1
  have hbt : 0 ≤ b - t := sub_nonneg.mpr ht.2
  have hba : 0 < (b - a) ^ 4 := pow_pos (sub_pos.mpr hab) 4
  have ht₀ : B₀ * (b - t) ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB₀ (by positivity)
  have ht₁ : B₁ * (t - a) * (b - t) ^ 3 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hB₁ (by positivity)
  have ht₂ : B₂ * (t - a) ^ 2 * (b - t) ^ 2 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hB₂ (by positivity)
  have ht₃ : B₃ * (t - a) ^ 3 * (b - t) ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hB₃ (by positivity)
  have ht₄ : B₄ * (t - a) ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB₄ (by positivity)
  have hsum : (b - a) ^ 4 * P ≤ 0 := by linarith
  by_contra hP
  push Not at hP
  have hpos : 0 < (b - a) ^ 4 * P := mul_pos hba hP
  linarith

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
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₁) (by positivity)
  have ht₂ : B₂ * (c - a) ^ 2 * (b - c) ^ 4 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₂) (by positivity)
  have ht₃ : B₃ * (c - a) ^ 3 * (b - c) ^ 3 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₃) (by positivity)
  have ht₄ : B₄ * (c - a) ^ 4 * (b - c) ^ 2 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₄) (by positivity)
  have ht₅ : B₅ * (c - a) ^ 5 * (b - c) ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₅) (by positivity)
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

private theorem poly_neg_of_bernstein8 {a b c P B₀ B₁ B₂ B₃ B₄ B₅ B₆ B₇ B₈ : ℝ}
    (hab : a < b) (hc : c ∈ Set.Icc a b)
    (hB₀ : B₀ < 0) (hB₁ : B₁ < 0) (hB₂ : B₂ < 0) (hB₃ : B₃ < 0) (hB₄ : B₄ < 0)
    (hB₅ : B₅ < 0) (hB₆ : B₆ < 0) (hB₇ : B₇ < 0) (hB₈ : B₈ < 0)
    (hid : (b - a) ^ 8 * P =
      B₀ * (b - c) ^ 8 +
      B₁ * (c - a) * (b - c) ^ 7 +
      B₂ * (c - a) ^ 2 * (b - c) ^ 6 +
      B₃ * (c - a) ^ 3 * (b - c) ^ 5 +
      B₄ * (c - a) ^ 4 * (b - c) ^ 4 +
      B₅ * (c - a) ^ 5 * (b - c) ^ 3 +
      B₆ * (c - a) ^ 6 * (b - c) ^ 2 +
      B₇ * (c - a) ^ 7 * (b - c) +
      B₈ * (c - a) ^ 8) :
    P < 0 := by
  have hca : 0 ≤ c - a := sub_nonneg.mpr hc.1
  have hbc : 0 ≤ b - c := sub_nonneg.mpr hc.2
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht₁ : B₁ * (c - a) * (b - c) ^ 7 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₁) (by positivity)
  have ht₂ : B₂ * (c - a) ^ 2 * (b - c) ^ 6 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₂) (by positivity)
  have ht₃ : B₃ * (c - a) ^ 3 * (b - c) ^ 5 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₃) (by positivity)
  have ht₄ : B₄ * (c - a) ^ 4 * (b - c) ^ 4 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₄) (by positivity)
  have ht₅ : B₅ * (c - a) ^ 5 * (b - c) ^ 3 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₅) (by positivity)
  have ht₆ : B₆ * (c - a) ^ 6 * (b - c) ^ 2 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₆) (by positivity)
  have ht₇ : B₇ * (c - a) ^ 7 * (b - c) ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₇) (by positivity)
  have hsum : (b - a) ^ 8 * P < 0 := by
    rcases eq_or_lt_of_le hca with hca0 | hca_pos
    · have hbc_pos : 0 < b - c := by linarith
      have ht₀ : B₀ * (b - c) ^ 8 < 0 := mul_neg_of_neg_of_pos hB₀ (by positivity)
      have ht₈ : B₈ * (c - a) ^ 8 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₈) (by positivity)
      linarith
    · have ht₀ : B₀ * (b - c) ^ 8 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt hB₀) (by positivity)
      have ht₈ : B₈ * (c - a) ^ 8 < 0 := mul_neg_of_neg_of_pos hB₈ (by positivity)
      linarith
  by_contra hP
  push Not at hP
  have hpos : 0 ≤ (b - a) ^ 8 * P := by positivity
  linarith

/-! ### Regional bivariate bounds -/

private theorem region1_quartic_pos {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) (87137 / 250000)) :
    0 < 88 - 28 * c - 82 * c ^ 2 + 21 * c ^ 3 + 11 * c ^ 4 := by
  have hneg : -(88 - 28 * c - 82 * c ^ 2 + 21 * c ^ 3 + 11 * c ^ 4) < 0 :=
    poly_neg_of_bernstein4
      (B₀ := -88)
      (B₁ := -21390041 / 62500)
      (B₂ := -15273754372471 / 31250000000)
      (B₃ := -4745117616436887413 / 15625000000000000)
      (B₄ := -270821836263406893562971 / 3906250000000000000000)
      (by norm_num) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by ring)
  linarith

private theorem region1_discriminant_pos {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) (87137 / 250000)) :
    0 < 111616 - 50176 * c - 120064 * c ^ 2 + 39936 * c ^ 3 + 19856 * c ^ 4 -
      7816 * c ^ 5 + 80 * c ^ 6 + 662 * c ^ 7 + 59 * c ^ 8 := by
  have hneg : -(111616 - 50176 * c - 120064 * c ^ 2 + 39936 * c ^ 3 + 19856 * c ^ 4 -
      7816 * c ^ 5 + 80 * c ^ 6 + 662 * c ^ 7 + 59 * c ^ 8) < 0 :=
    poly_neg_of_bernstein8
      (B₀ := -111616)
      (B₁ := -13678738368 / 15625)
      (B₂ := -729550959175339 / 244140625)
      (B₃ := -88461411134903058767 / 15258789062500)
      (B₄ := -1706780093641287656817127001 / 244140625000000000000)
      (B₅ := -654871957709497217525172359010511 / 122070312500000000000000000)
      (B₆ := -7805608004785156042014610373946129609 /
        3051757812500000000000000000000)
      (B₇ := -21133358167128906028757869135314278470977323 /
        30517578125000000000000000000000000000)
      (B₈ := -1243372240787571937558306077053090759345539350939 /
        15258789062500000000000000000000000000000000)
      (by norm_num) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
  linarith

/-- Upper bound $\Psi(c, x) \le 320$ on the closed first rectangle
$c \in [0, 87137 / 250000]$ and $x \in [0, 1 / 4]$. -/
theorem psi_le_320_region1_Icc {c x : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) (87137 / 250000)) (hx : x ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    Psi c x ≤ 320 := by
  have hpsi4 : 0 < psi4 c := psi4_pos_on_Icc c ⟨hc.1, by linarith [hc.2]⟩
  have hpsi5 : psi5 c ≤ 0 := psi5_nonpos c ⟨hc.1, by linarith [hc.2]⟩
  have hx_sub : 0 ≤ 1 / 4 - x := sub_nonneg.mpr hx.2
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have hcub_diff : 0 ≤ psi4 c * x ^ 2 * (1 / 4 - x) := by positivity
  have hquart_nonpos : psi5 c * x ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpsi5 hx4
  let A₂ : ℝ := psi3 c + 1 / 4 * psi4 c
  have hstep1 : Psi c x - 320 ≤ psi1 c + psi2 c * x + A₂ * x ^ 2 := by
    have hid : Psi c x - 320 = psi1 c + psi2 c * x + A₂ * x ^ 2 -
        psi4 c * x ^ 2 * (1 / 4 - x) + psi5 c * x ^ 4 := by
      dsimp only [A₂]
      rw [Psi_def]
      ring
    linarith
  have h4c2 : 0 < 4 - c ^ 2 := by
    have h1 : 0 < 2 - c := by linarith [hc.2]
    have h2 : 0 < 2 + c := by linarith [hc.1]
    have hmul : 0 < (2 - c) * (2 + c) := mul_pos h1 h2
    linarith [show (2 - c) * (2 + c) = 4 - c ^ 2 by ring]
  have hQ4 : 0 < 88 - 28 * c - 82 * c ^ 2 + 21 * c ^ 3 + 11 * c ^ 4 := region1_quartic_pos hc
  have hA2_fact : A₂ =
      -(1 / 2) * (4 - c ^ 2) * (88 - 28 * c - 82 * c ^ 2 + 21 * c ^ 3 + 11 * c ^ 4) := by
    dsimp only [A₂]
    rw [psi3_def, psi4_def]
    ring
  have hA2_neg : A₂ < 0 := by
    have hprod : 0 < (1 / 2) * (4 - c ^ 2) *
        (88 - 28 * c - 82 * c ^ 2 + 21 * c ^ 3 + 11 * c ^ 4) := by positivity
    linarith
  have hD8 : 0 < 111616 - 50176 * c - 120064 * c ^ 2 + 39936 * c ^ 3 + 19856 * c ^ 4 -
      7816 * c ^ 5 + 80 * c ^ 6 + 662 * c ^ 7 + 59 * c ^ 8 := region1_discriminant_pos hc
  have hdisc_fact : 4 * A₂ * psi1 c - psi2 c ^ 2 =
      1 / 4 * c ^ 2 * (4 - c ^ 2) *
        (111616 - 50176 * c - 120064 * c ^ 2 + 39936 * c ^ 3 + 19856 * c ^ 4 -
          7816 * c ^ 5 + 80 * c ^ 6 + 662 * c ^ 7 + 59 * c ^ 8) := by
    dsimp only [A₂]
    rw [psi1_def, psi2_def, psi3_def, psi4_def]
    ring
  have hdisc_nonneg : 0 ≤ 4 * A₂ * psi1 c - psi2 c ^ 2 := by
    rw [hdisc_fact]
    positivity
  have hsq : 0 ≤ (2 * A₂ * x + psi2 c) ^ 2 := by positivity
  have hcomp_sq : 4 * (-A₂) * (psi1 c + psi2 c * x + A₂ * x ^ 2) =
      -(2 * A₂ * x + psi2 c) ^ 2 - (4 * A₂ * psi1 c - psi2 c ^ 2) := by ring
  have hprod_nonpos : 4 * (-A₂) * (psi1 c + psi2 c * x + A₂ * x ^ 2) ≤ 0 := by linarith
  have hquad_nonpos : psi1 c + psi2 c * x + A₂ * x ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have h4A2 : 0 < 4 * (-A₂) := by linarith
    have hm : 0 < 4 * (-A₂) * (psi1 c + psi2 c * x + A₂ * x ^ 2) := mul_pos h4A2 hpos
    linarith
  linarith

/-- Upper bound $\Psi(c, x) \le 320$ for $c \in [0, 87137 / 250000]$ and $x \in (0, 1 / 4)$. -/
theorem psi_le_320_region1 {c x : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) (87137 / 250000)) (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    Psi c x ≤ 320 :=
  psi_le_320_region1_Icc hc ⟨le_of_lt hx.1, le_of_lt hx.2⟩

private theorem region2_partial_bounds {x : ℝ} (hx : x ∈ Set.Icc (1 / 4 : ℝ) 1) :
    phi1 x ≤ 0 ∧
      phi1 x + phi2 x ≤ 0 ∧
      phi1 x + phi2 x + phi3 x < 0 ∧
      phi1 x + phi2 x + phi3 x + phi4 x < 0 ∧
      phi1 x + phi2 x + phi3 x + phi4 x + phi5 x < 0 ∧
      phi6 x ≤ 0 ∧
      phi7 x < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine poly_nonpos_of_bernstein4 (B₀ := -45 / 4) (B₁ := -99) (B₂ := -252) (B₃ := -144)
      (B₄ := 0) (by norm_num) hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_
    rw [phi1_def]; ring
  · refine poly_nonpos_of_bernstein4 (B₀ := 0) (B₁ := -27 / 2) (B₂ := -54) (B₃ := 0) (B₄ := 0)
      (by norm_num) hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    rw [phi1_def, phi2_def]; ring
  · refine poly_neg_of_bernstein4 (B₀ := -2157 / 16) (B₁ := -1797 / 4) (B₂ := -2007 / 4)
      (B₃ := -222) (B₄ := -60) (by norm_num) hx (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    rw [phi1_def, phi2_def, phi3_def]; ring
  · refine poly_neg_of_bernstein4 (B₀ := -1827 / 16) (B₁ := -1455 / 4) (B₂ := -1611 / 4)
      (B₃ := -198) (B₄ := -60) (by norm_num) hx (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    rw [phi1_def, phi2_def, phi3_def, phi4_def]; ring
  · refine poly_neg_of_bernstein4 (B₀ := -6059 / 64) (B₁ := -4733 / 16) (B₂ := -2661 / 8)
      (B₃ := -313 / 2) (B₄ := -44) (by norm_num) hx (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    rw [phi1_def, phi2_def, phi3_def, phi4_def, phi5_def]; ring
  · refine poly_nonpos_of_bernstein4 (B₀ := -375 / 64) (B₁ := -855 / 32) (B₂ := -297 / 8)
      (B₃ := -15) (B₄ := 0) (by norm_num) hx (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    rw [phi6_def]; ring
  · refine poly_neg_of_bernstein4 (B₀ := -7 / 256) (B₁ := -205 / 64) (B₂ := -519 / 64)
      (B₃ := -37 / 4) (B₄ := -4) (by norm_num) hx (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    rw [phi7_def]; ring

/-- Strict negativity $\Phi(c, x) < 0$ for $c \in [0, 87137 / 250000]$ and $x \in [1 / 4, 1)$. -/
theorem phi_neg_region2 {c x : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) (87137 / 250000)) (hx : x ∈ Set.Ico (1 / 4 : ℝ) 1) :
    Phi c x < 0 := by
  obtain ⟨_, hs12, hs123, hs1234, hs12345, hp6, hp7⟩ :=
    region2_partial_bounds ⟨hx.1, le_of_lt hx.2⟩
  have hphi1_neg : phi1 x < 0 := by
    have hfact : phi1 x = -(64 * x ^ 2 * (4 - x) * (1 - x)) := by
      rw [phi1_def]; ring
    have hx_pos : 0 < x := by linarith [hx.1]
    have h4x : 0 < 4 - x := by linarith [hx.2]
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hprod : 0 < 64 * x ^ 2 * (4 - x) * (1 - x) := by positivity
    linarith
  have hc0 : 0 ≤ c := hc.1
  have h1c : 0 < 1 - c := by linarith [hc.2]
  have hcc2 : 0 ≤ c - c ^ 2 := by
    linarith [show c - c ^ 2 = c * (1 - c) by ring, mul_nonneg hc0 (le_of_lt h1c)]
  have hc23 : 0 ≤ c ^ 2 - c ^ 3 := by
    linarith [show c ^ 2 - c ^ 3 = c ^ 2 * (1 - c) by ring,
      mul_nonneg (sq_nonneg c) (le_of_lt h1c)]
  have hc34 : 0 ≤ c ^ 3 - c ^ 4 := by
    have hc3 : 0 ≤ c ^ 3 := by positivity
    linarith [show c ^ 3 - c ^ 4 = c ^ 3 * (1 - c) by ring, mul_nonneg hc3 (le_of_lt h1c)]
  have ht1 : phi1 x * (1 - c) < 0 := mul_neg_of_neg_of_pos hphi1_neg h1c
  have ht2 : (phi1 x + phi2 x) * (c - c ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs12 hcc2
  have ht3 : (phi1 x + phi2 x + phi3 x) * (c ^ 2 - c ^ 3) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt hs123) hc23
  have ht4 : (phi1 x + phi2 x + phi3 x + phi4 x) * (c ^ 3 - c ^ 4) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt hs1234) hc34
  have ht5 : (phi1 x + phi2 x + phi3 x + phi4 x + phi5 x) * c ^ 4 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt hs12345) (by positivity)
  have ht6 : phi6 x * c ^ 5 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp6 (by positivity)
  have ht7 : phi7 x * c ^ 6 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hp7) (by positivity)
  have hid : Phi c x = phi1 x * (1 - c) + (phi1 x + phi2 x) * (c - c ^ 2) +
      (phi1 x + phi2 x + phi3 x) * (c ^ 2 - c ^ 3) +
      (phi1 x + phi2 x + phi3 x + phi4 x) * (c ^ 3 - c ^ 4) +
      (phi1 x + phi2 x + phi3 x + phi4 x + phi5 x) * c ^ 4 +
      phi6 x * c ^ 5 + phi7 x * c ^ 6 := by
    rw [Phi_def]; ring
  linarith

/-- Nonpositivity $\Phi(c, x) \le 0$ on the closed second rectangle
$c \in [0, 87137 / 250000]$ and $x \in [1 / 4, 1]$. -/
theorem phi_nonpos_region2_Icc {c x : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) (87137 / 250000)) (hx : x ∈ Set.Icc (1 / 4 : ℝ) 1) :
    Phi c x ≤ 0 := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · have h1 : Phi c 1 = -c ^ 2 * (60 - 16 * c ^ 2 + 4 * c ^ 4) := by
      rw [Phi_def, phi1_def, phi2_def, phi3_def, phi4_def, phi5_def, phi6_def, phi7_def]
      ring
    have hpos : 0 ≤ c ^ 2 * (4 * (c ^ 2 - 2) ^ 2 + 44) := by positivity
    linarith [show c ^ 2 * (60 - 16 * c ^ 2 + 4 * c ^ 4) =
      c ^ 2 * (4 * (c ^ 2 - 2) ^ 2 + 44) by ring]
  · exact le_of_lt (phi_neg_region2 hc ⟨hx.1, hx_lt⟩)

/-- Upper bound $\Psi(c, x) \le 320$ on $c \in (87137 / 250000, 4511 / 4000]$ and
$x \in [0, 3 / 5]$. -/
theorem psi_le_320_region3_Icc {c x : ℝ}
    (hc : c ∈ Set.Ioc (87137 / 250000 : ℝ) (4511 / 4000)) (hx : x ∈ Set.Icc (0 : ℝ) (3 / 5)) :
    Psi c x ≤ 320 := by
  have hc_Icc2 : c ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hp1 : psi1 c ≤ 0 := psi1_nonpos c hc_Icc2
  have hp12 : psi1 c + psi2 c ≤ 0 := psi1_add_psi2_nonpos_of_le_cb c hc
  have hp1234 : psi1 c + psi2 c + psi3 c + 3 / 5 * psi4 c < 0 :=
    psi1_add_psi2_add_psi3_add_06_psi4_neg_of_Ioc c hc
  have hp4 : 0 < psi4 c := psi4_pos_on_Icc c ⟨by linarith [hc.1], hc.2⟩
  have hp5 : psi5 c ≤ 0 := psi5_nonpos c hc_Icc2
  have hx0 : 0 ≤ x := hx.1
  have h1x : 0 ≤ 1 - x := by linarith [hx.2]
  have hxx2 : 0 ≤ x - x ^ 2 := by
    linarith [show x - x ^ 2 = x * (1 - x) by ring, mul_nonneg hx0 h1x]
  have h35x : 0 ≤ 3 / 5 - x := sub_nonneg.mpr hx.2
  have ht1 : psi1 c * (1 - x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp1 h1x
  have ht2 : (psi1 c + psi2 c) * (x - x ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp12 hxx2
  have ht3 : (psi1 c + psi2 c + psi3 c + 3 / 5 * psi4 c) * x ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt hp1234) (by positivity)
  have ht4 : 0 ≤ psi4 c * x ^ 2 * (3 / 5 - x) := by positivity
  have ht5 : psi5 c * x ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp5 (by positivity)
  have hid : Psi c x - 320 =
      psi1 c * (1 - x) + (psi1 c + psi2 c) * (x - x ^ 2) +
        (psi1 c + psi2 c + psi3 c + 3 / 5 * psi4 c) * x ^ 2 -
        psi4 c * x ^ 2 * (3 / 5 - x) + psi5 c * x ^ 4 := by
    rw [Psi_def]; ring
  linarith

/-- Upper bound $\Psi(c, x) \le 320$ for $c \in (87137 / 250000, 4511 / 4000]$ and
$x \in (0, 3 / 5)$. -/
theorem psi_le_320_region3 {c x : ℝ}
    (hc : c ∈ Set.Ioc (87137 / 250000 : ℝ) (4511 / 4000)) (hx : x ∈ Set.Ioo (0 : ℝ) (3 / 5)) :
    Psi c x ≤ 320 :=
  psi_le_320_region3_Icc hc ⟨le_of_lt hx.1, le_of_lt hx.2⟩

private theorem region4_partial_bounds {x : ℝ} (hx : x ∈ Set.Icc (3 / 5 : ℝ) 1) :
    gamma1 x ≤ 0 ∧
      gamma1 x + gamma2 x ≤ 0 ∧
      gamma1 x + gamma2 x + gamma3 x < 0 ∧
      gamma4 x ≤ 0 ∧
      gamma1 x + gamma2 x + gamma3 x + gamma4 x + gamma5 x < 0 ∧
      gamma6 x ≤ 0 ∧
      gamma7 x < 0 ∧
      phi7 x < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine poly_nonpos_of_bernstein4 (B₀ := -19584 / 625) (B₁ := -16512 / 125)
      (B₂ := -896 / 5) (B₃ := -384 / 5) (B₄ := 0) (by norm_num) hx (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_
    rw [gamma1_def]; ring
  · refine poly_nonpos_of_bernstein4 (B₀ := -7488 / 625) (B₁ := -5568 / 125)
      (B₂ := -1216 / 25) (B₃ := -64 / 5) (B₄ := 0) (by norm_num) hx (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_
    rw [gamma1_def, gamma2_def]; ring
  · refine poly_neg_of_bernstein4 (B₀ := -684 / 125) (B₁ := -5088 / 125)
      (B₂ := -2792 / 25) (B₃ := -672 / 5) (B₄ := -60) (by norm_num) hx (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_
    rw [gamma1_def, gamma2_def, gamma3_def]; ring
  · have hx0 : 0 ≤ x := by linarith [hx.1]
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hprod : 0 ≤ 32 * x ^ 3 * (1 - x) := by positivity
    linarith [show gamma4 x = -(32 * x ^ 3 * (1 - x)) by rw [gamma4_def]; ring]
  · refine poly_neg_of_bernstein4 (B₀ := -1332 / 125) (B₁ := -1464 / 25)
      (B₂ := -3056 / 25) (B₃ := -584 / 5) (B₄ := -44) (by norm_num) hx (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_
    rw [gamma1_def, gamma2_def, gamma3_def, gamma4_def, gamma5_def]; ring
  · refine poly_nonpos_of_bernstein4 (B₀ := -324 / 625) (B₁ := -252 / 125)
      (B₂ := -12 / 5) (B₃ := -4 / 5) (B₄ := 0) (by norm_num) hx (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_
    rw [gamma6_def]; ring
  · refine poly_neg_of_bernstein4 (B₀ := -414 / 625) (B₁ := -546 / 125)
      (B₂ := -262 / 25) (B₃ := -54 / 5) (B₄ := -4) (by norm_num) hx (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_
    rw [gamma7_def]; ring
  · refine poly_neg_of_bernstein4 (B₀ := -889 / 625) (B₁ := -936 / 125)
      (B₂ := -361 / 25) (B₃ := -62 / 5) (B₄ := -4) (by norm_num) hx (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_
    rw [phi7_def]; ring

private theorem region4_prefix_neg {c x : ℝ}
    (hc : c ∈ Set.Ioc (87137 / 250000 : ℝ) 1) (hx : x ∈ Set.Icc (3 / 5 : ℝ) 1) :
    gamma1 x + gamma2 x * c + gamma3 x * c ^ 2 + gamma4 x * c ^ 3 +
      gamma5 x * c ^ 4 + gamma6 x * c ^ 5 < 0 := by
  obtain ⟨hg1, hg12, hg123, hg4, hg12345, hg6, _, _⟩ := region4_partial_bounds hx
  have hc_pos : 0 < c := by linarith [hc.1]
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc.2
  have hcc2 : 0 ≤ c - c ^ 2 := by
    linarith [show c - c ^ 2 = c * (1 - c) by ring, mul_nonneg (le_of_lt hc_pos) h1c]
  have hc24 : 0 ≤ c ^ 2 - c ^ 4 := by
    have h1pc : 0 ≤ c ^ 2 * (1 + c) := by positivity
    linarith [show c ^ 2 - c ^ 4 = c ^ 2 * (1 + c) * (1 - c) by ring, mul_nonneg h1pc h1c]
  have hc34 : 0 ≤ c ^ 3 - c ^ 4 := by
    have hc3 : 0 ≤ c ^ 3 := by positivity
    linarith [show c ^ 3 - c ^ 4 = c ^ 3 * (1 - c) by ring, mul_nonneg hc3 h1c]
  have ht1 : gamma1 x * (1 - c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg1 h1c
  have ht2 : (gamma1 x + gamma2 x) * (c - c ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg12 hcc2
  have ht3 : (gamma1 x + gamma2 x + gamma3 x) * (c ^ 2 - c ^ 4) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt hg123) hc24
  have ht4 : gamma4 x * (c ^ 3 - c ^ 4) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg4 hc34
  have ht5 : (gamma1 x + gamma2 x + gamma3 x + gamma4 x + gamma5 x) * c ^ 4 < 0 :=
    mul_neg_of_neg_of_pos hg12345 (by positivity)
  have ht6 : gamma6 x * c ^ 5 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg6 (by positivity)
  have hid : gamma1 x + gamma2 x * c + gamma3 x * c ^ 2 + gamma4 x * c ^ 3 +
      gamma5 x * c ^ 4 + gamma6 x * c ^ 5 =
      gamma1 x * (1 - c) + (gamma1 x + gamma2 x) * (c - c ^ 2) +
        (gamma1 x + gamma2 x + gamma3 x) * (c ^ 2 - c ^ 4) +
        gamma4 x * (c ^ 3 - c ^ 4) +
        (gamma1 x + gamma2 x + gamma3 x + gamma4 x + gamma5 x) * c ^ 4 +
        gamma6 x * c ^ 5 := by ring
  linarith

/-- Strict negativity $\Gamma(c, x) < 0$ for $c \in (87137 / 250000, 1]$ and $x \in [3 / 5, 1]$. -/
theorem gamma_neg_region4 {c x : ℝ}
    (hc : c ∈ Set.Ioc (87137 / 250000 : ℝ) 1) (hx : x ∈ Set.Icc (3 / 5 : ℝ) 1) :
    Gamma c x < 0 := by
  have hpref := region4_prefix_neg hc hx
  have hg7 : gamma7 x < 0 := (region4_partial_bounds hx).2.2.2.2.2.2.1
  have hc_pos : 0 < c := by linarith [hc.1]
  have ht7 : gamma7 x * c ^ 6 < 0 := mul_neg_of_neg_of_pos hg7 (by positivity)
  rw [Gamma_def]
  linarith

/-- Strict negativity of $\sum_{k=1}^6 \gamma_k(x) c^{k-1} + \phi_7(x) c^6$ for
$c \in (87137 / 250000, 1]$ and $x \in [3 / 5, 1]$. -/
theorem gamma_phi7_neg_region4 {c x : ℝ}
    (hc : c ∈ Set.Ioc (87137 / 250000 : ℝ) 1) (hx : x ∈ Set.Icc (3 / 5 : ℝ) 1) :
    gamma1 x + gamma2 x * c + gamma3 x * c ^ 2 + gamma4 x * c ^ 3 +
      gamma5 x * c ^ 4 + gamma6 x * c ^ 5 + phi7 x * c ^ 6 < 0 := by
  have hpref := region4_prefix_neg hc hx
  have hp7 : phi7 x < 0 := (region4_partial_bounds hx).2.2.2.2.2.2.2
  have hc_pos : 0 < c := by linarith [hc.1]
  have ht7 : phi7 x * c ^ 6 < 0 := mul_neg_of_neg_of_pos hp7 (by positivity)
  linarith

/-- Strict negativity $\Phi(c, x) < 0$ for $c \in (87137 / 250000, 1]$ and $x \in [3 / 5, 1]$. -/
theorem phi_neg_region4 {c x : ℝ}
    (hc : c ∈ Set.Ioc (87137 / 250000 : ℝ) 1) (hx : x ∈ Set.Icc (3 / 5 : ℝ) 1) :
    Phi c x < 0 := by
  have hp1 : psi1 c ≤ 0 := psi1_nonpos c ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hp12 : psi1 c + psi2 c ≤ 0 := psi1_add_psi2_nonpos c ⟨hc.1, by linarith [hc.2]⟩
  have hgam : Gamma c x < 0 := gamma_neg_region4 hc hx
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hxx2 : 0 ≤ x - x ^ 2 := by
    linarith [show x - x ^ 2 = x * (1 - x) by ring, mul_nonneg hx0 h1x]
  have ht1 : psi1 c * (1 - x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp1 h1x
  have ht2 : (psi1 c + psi2 c) * (x - x ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp12 hxx2
  have hid : Phi c x = psi1 c * (1 - x) + (psi1 c + psi2 c) * (x - x ^ 2) + Gamma c x := by
    rw [← Psi_sub_320_eq_Phi, ← upper_quad_eq_Gamma, Psi_def]
    ring
  linarith

/-- Upper bound $\Psi(c, x) \le 320$ for $c \in (1, 4511 / 4000]$ and $x \in [3 / 5, 1]$. -/
theorem psi_le_320_region5 {c x : ℝ}
    (hc : c ∈ Set.Ioc (1 : ℝ) (4511 / 4000)) (hx : x ∈ Set.Icc (3 / 5 : ℝ) 1) :
    Psi c x ≤ 320 := by
  have hc_Icc1 : c ∈ Set.Icc (1 : ℝ) (4511 / 4000) := ⟨le_of_lt hc.1, hc.2⟩
  have hp1 : psi1 c ≤ 0 := psi1_nonpos c ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hp12 : psi1 c + psi2 c ≤ 0 :=
    psi1_add_psi2_nonpos_of_le_cb c ⟨by linarith [hc.1], hc.2⟩
  have hp123 : psi1 c + psi2 c + psi3 c ≤ -23 := psi1_add_psi2_add_psi3_le_neg_23 c hc_Icc1
  have hp4 : psi4 c ≤ 63 := psi4_le_63 c hc_Icc1
  have hp5 : psi5 c ≤ -53 := psi5_le_neg_53 c hc_Icc1
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hxx2 : 0 ≤ x - x ^ 2 := by
    linarith [show x - x ^ 2 = x * (1 - x) by ring, mul_nonneg hx0 h1x]
  have ht1 : psi1 c * (1 - x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp1 h1x
  have ht2 : (psi1 c + psi2 c) * (x - x ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp12 hxx2
  have ht3 : (psi1 c + psi2 c + psi3 c) * x ^ 2 ≤ -23 * x ^ 2 :=
    mul_le_mul_of_nonneg_right hp123 (by positivity)
  have ht4 : psi4 c * x ^ 3 ≤ 63 * x ^ 3 := mul_le_mul_of_nonneg_right hp4 (by positivity)
  have ht5 : psi5 c * x ^ 4 ≤ -53 * x ^ 4 := mul_le_mul_of_nonneg_right hp5 (by positivity)
  have hquart : -23 * x ^ 2 + 63 * x ^ 3 - 53 * x ^ 4 < 0 :=
    poly_neg_of_bernstein4 (B₀ := -963 / 625) (B₁ := -1038 / 125) (B₂ := -488 / 25)
      (B₃ := -122 / 5) (B₄ := -13) (by norm_num) hx (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by ring)
  have hid : Psi c x - 320 =
      psi1 c * (1 - x) + (psi1 c + psi2 c) * (x - x ^ 2) +
        (psi1 c + psi2 c + psi3 c) * x ^ 2 + psi4 c * x ^ 3 + psi5 c * x ^ 4 := by
    rw [Psi_def]; ring
  linarith

private theorem psi1_add_psi2_add_psi3_neg_region6 {c : ℝ}
    (hc : c ∈ Set.Icc (4511 / 4000 : ℝ) 2) :
    psi1 c + psi2 c + psi3 c < 0 := by
  rcases le_or_gt c (7 / 5) with hmid | hmid
  · refine poly_neg_of_bernstein6
      (B₀ := -48392924291642592713439 / 2048000000000000000000)
      (B₁ := -248728053792765324123 / 2560000000000000000)
      (B₂ := -47722176161388999 / 320000000000000)
      (B₃ := -40908757412799 / 400000000000)
      (B₄ := -29418431157 / 1000000000)
      (B₅ := -28226763 / 6250000)
      (B₆ := -27612 / 15625)
      (by norm_num) ⟨hc.1, hmid⟩ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    rw [psi1_def, psi2_def, psi3_def]
    ring
  · refine poly_neg_of_bernstein6
      (B₀ := -27612 / 15625)
      (B₁ := -75054 / 3125)
      (B₂ := -159708 / 625)
      (B₃ := -109632 / 125)
      (B₄ := -32892 / 25)
      (B₅ := -912)
      (B₆ := -240)
      (by norm_num) ⟨le_of_lt hmid, hc.2⟩ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    rw [psi1_def, psi2_def, psi3_def]
    ring

/-- Upper bound $\Psi(c, x) \le 320$ for $c \in (4511 / 4000, 2]$ and $x \in [0, 1]$. -/
theorem psi_le_320_region6 {c x : ℝ}
    (hc : c ∈ Set.Ioc (4511 / 4000 : ℝ) 2) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Psi c x ≤ 320 := by
  have hc_Icc : c ∈ Set.Icc (4511 / 4000 : ℝ) 2 := ⟨le_of_lt hc.1, hc.2⟩
  have hp1 : psi1 c ≤ 0 := psi1_nonpos c ⟨by linarith [hc.1], hc.2⟩
  have hp12 : psi1 c + psi2 c ≤ 0 := psi1_add_psi2_nonpos c ⟨by linarith [hc.1], hc.2⟩
  have hp123 : psi1 c + psi2 c + psi3 c < 0 := psi1_add_psi2_add_psi3_neg_region6 hc_Icc
  have hp1234 : psi1 c + psi2 c + psi3 c + psi4 c < 0 :=
    psi1_add_psi2_add_psi3_add_psi4_neg c hc_Icc
  have hp5 : psi5 c ≤ 0 := psi5_nonpos c ⟨by linarith [hc.1], hc.2⟩
  have hx0 : 0 ≤ x := hx.1
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hxx2 : 0 ≤ x - x ^ 2 := by
    linarith [show x - x ^ 2 = x * (1 - x) by ring, mul_nonneg hx0 h1x]
  have hx23 : 0 ≤ x ^ 2 - x ^ 3 := by
    linarith [show x ^ 2 - x ^ 3 = x ^ 2 * (1 - x) by ring, mul_nonneg (sq_nonneg x) h1x]
  have ht1 : psi1 c * (1 - x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp1 h1x
  have ht2 : (psi1 c + psi2 c) * (x - x ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp12 hxx2
  have ht3 : (psi1 c + psi2 c + psi3 c) * (x ^ 2 - x ^ 3) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt hp123) hx23
  have ht4 : (psi1 c + psi2 c + psi3 c + psi4 c) * x ^ 3 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt hp1234) (by positivity)
  have ht5 : psi5 c * x ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp5 (by positivity)
  have hid : Psi c x - 320 =
      psi1 c * (1 - x) + (psi1 c + psi2 c) * (x - x ^ 2) +
        (psi1 c + psi2 c + psi3 c) * (x ^ 2 - x ^ 3) +
        (psi1 c + psi2 c + psi3 c + psi4 c) * x ^ 3 + psi5 c * x ^ 4 := by
    rw [Psi_def]; ring
  linarith

/-! ### Global upper bound on the $y = 1$ face -/

/-- Global upper bound $\vartheta(c, x, 1) \le 320$ across the entire boundary face
$(c, x) \in [0, 2] \times [0, 1]$. -/
theorem vartheta_le_320_of_y_eq_one {c x : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 2) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    vartheta c x 1 ≤ 320 := by
  rw [vartheta_one_eq_Psi]
  rcases le_or_gt c (87137 / 250000) with hc1 | hc1
  · rcases le_or_gt x (1 / 4) with hx1 | hx1
    · exact psi_le_320_region1_Icc ⟨hc.1, hc1⟩ ⟨hx.1, hx1⟩
    · have hphi := phi_nonpos_region2_Icc ⟨hc.1, hc1⟩ ⟨le_of_lt hx1, hx.2⟩
      linarith [Psi_sub_320_eq_Phi c x]
  · rcases le_or_gt c (4511 / 4000) with hc2 | hc2
    · rcases le_or_gt x (3 / 5) with hx2 | hx2
      · exact psi_le_320_region3_Icc ⟨hc1, hc2⟩ ⟨hx.1, hx2⟩
      · rcases le_or_gt c 1 with hc3 | hc3
        · have hphi := phi_neg_region4 ⟨hc1, hc3⟩ ⟨le_of_lt hx2, hx.2⟩
          linarith [Psi_sub_320_eq_Phi c x]
        · exact psi_le_320_region5 ⟨hc3, hc2⟩ ⟨le_of_lt hx2, hx.2⟩
    · exact psi_le_320_region6 ⟨hc2, hc.2⟩ hx

end

end Papers.arxiv_2310_02666
