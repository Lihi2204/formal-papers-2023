module

public import Papers.arxiv_2312_01683.Defs

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisheng Song, Jinjie Liu, "Copositivity
   criteria of a class of fourth order 3-dimensional symmetric tensors", arXiv:2312.01683,
   https://arxiv.org/abs/2312.01683. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Section 3.2: Analytical Expressions of Copositivity for 4th-Order 3D Symmetric Tensors

Formalizes Section 3.2 of Song and Liu (`arXiv:2312.01683v1`, `main.tex:435-548`):
- Canonical ternary quartic forms `polyA`, `polyB`, `polyC`, and `polyD`, their sum-of-squares /
  orthant decompositions, nonnegativity, and zero-locus characterizations (`main.tex:445-447,
  515, 526, 625-661`).
- **Theorem 3.5 (`\label{thm:35}`)** and **Corollary 3.6 (`\label{cor:36}`)**: copositivity when
  `t₁₁₂₃, t₁₂₂₃, t₁₂₃₃ ≥ 1`.
- **Theorem 3.7 (`\label{thm:37}`)**: analytical necessary and sufficient copositivity criteria
  when one, two, or three of `{t₁₁₂₃, t₁₂₂₃, t₁₂₃₃}` equal `-1`, including the counterexample
  `cexThm37Case2` and sharp repaired equivalence for Case (2).
- **Theorem 3.8 (`\label{thm:38}`)**: combined copositivity classification across all four sign
  patterns of `{t₁₁₂₃, t₁₂₂₃, t₁₂₃₃}`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01683

open CubicTensor Matrix

/-! ### Foundational Ternary Quartic Polynomials -/

/-- The symmetric ternary quartic polynomial
`P_A(x₁, x₂, x₃) = (x₁ + x₂ + x₃)⁴ - 8(x₁³x₂ + x₁x₂³ + x₁³x₃ + x₁x₃³ + x₂³x₃ + x₂x₃³)`
appearing in Theorem 3.5, Corollary 3.6, and Theorem 3.13(a) (`main.tex:445-447, 625-628`). -/
def polyA (x1 x2 x3 : ℝ) : ℝ :=
  (x1 + x2 + x3) ^ 4 -
    8 * (x1 ^ 3 * x2 + x1 * x2 ^ 3 + x1 ^ 3 * x3 + x1 * x3 ^ 3 +
      x2 ^ 3 * x3 + x2 * x3 ^ 3)

theorem polyA_def (x1 x2 x3 : ℝ) :
    polyA x1 x2 x3 =
      (x1 + x2 + x3) ^ 4 -
        8 * (x1 ^ 3 * x2 + x1 * x2 ^ 3 + x1 ^ 3 * x3 + x1 * x3 ^ 3 +
          x2 ^ 3 * x3 + x2 * x3 ^ 3) := rfl

theorem polyA_expanded (x1 x2 x3 : ℝ) :
    polyA x1 x2 x3 =
      x1 ^ 4 + x2 ^ 4 + x3 ^ 4 +
      6 * x1 ^ 2 * x2 ^ 2 + 6 * x1 ^ 2 * x3 ^ 2 + 6 * x2 ^ 2 * x3 ^ 2 -
      4 * x1 ^ 3 * x2 - 4 * x1 ^ 3 * x3 - 4 * x1 * x2 ^ 3 -
      4 * x1 * x3 ^ 3 - 4 * x2 ^ 3 * x3 - 4 * x2 * x3 ^ 3 +
      12 * x1 ^ 2 * x2 * x3 + 12 * x1 * x2 ^ 2 * x3 + 12 * x1 * x2 * x3 ^ 2 := by
  unfold polyA; ring

theorem polyA_alt (x1 x2 x3 : ℝ) :
    polyA x1 x2 x3 =
      (x1 + x2 - x3) ^ 4 +
        8 * (3 * x1 ^ 2 * x2 * x3 + 3 * x1 * x2 ^ 2 * x3 - x1 ^ 3 * x2 - x1 * x2 ^ 3) := by
  unfold polyA; ring

theorem polyA_swap12 (x1 x2 x3 : ℝ) : polyA x2 x1 x3 = polyA x1 x2 x3 := by
  unfold polyA; ring

theorem polyA_swap13 (x1 x2 x3 : ℝ) : polyA x3 x2 x1 = polyA x1 x2 x3 := by
  unfold polyA; ring

theorem polyA_swap23 (x1 x2 x3 : ℝ) : polyA x1 x3 x2 = polyA x1 x2 x3 := by
  unfold polyA; ring

/-- Shifted sum-of-squares decomposition of `polyA x1 x2 x3` in terms of `u = x1 - x3`,
`v = x2 - x3`, and `x3`. -/
theorem polyA_sos_sub (x1 x2 x3 : ℝ) :
    polyA x1 x2 x3 =
      ((x1 - x2) ^ 2 - 2 * ((x1 - x3) + (x2 - x3)) * x3) ^ 2 +
      8 * (x1 - x3) * (x2 - x3) * ((x1 - x3) + (x2 - x3)) * x3 +
      (2 * ((x1 - x3) + (x2 - x3)) ^ 2 + 48 * (x1 - x3) * (x2 - x3)) * x3 ^ 2 +
      44 * ((x1 - x3) + (x2 - x3)) * x3 ^ 3 + 33 * x3 ^ 4 := by
  unfold polyA; ring

private lemma polyA_nonneg_of_le {x1 x2 x3 : ℝ} (hx3 : 0 ≤ x3) (h31 : x3 ≤ x1) (h32 : x3 ≤ x2) :
    0 ≤ polyA x1 x2 x3 := by
  have hu : 0 ≤ x1 - x3 := sub_nonneg.mpr h31
  have hv : 0 ≤ x2 - x3 := sub_nonneg.mpr h32
  rw [polyA_sos_sub]
  positivity

private lemma polyA_eq_zero_of_le {x1 x2 x3 : ℝ} (hx3 : 0 ≤ x3) (h31 : x3 ≤ x1) (h32 : x3 ≤ x2)
    (h0 : polyA x1 x2 x3 = 0) : x1 = x2 ∧ x3 = 0 := by
  have hu : 0 ≤ x1 - x3 := sub_nonneg.mpr h31
  have hv : 0 ≤ x2 - x3 := sub_nonneg.mpr h32
  have h1 : 0 ≤ ((x1 - x2) ^ 2 - 2 * ((x1 - x3) + (x2 - x3)) * x3) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 8 * (x1 - x3) * (x2 - x3) * ((x1 - x3) + (x2 - x3)) * x3 := by positivity
  have h3 : 0 ≤ (2 * ((x1 - x3) + (x2 - x3)) ^ 2 + 48 * (x1 - x3) * (x2 - x3)) * x3 ^ 2 := by
    positivity
  have h4 : 0 ≤ 44 * ((x1 - x3) + (x2 - x3)) * x3 ^ 3 := by positivity
  have h5 : 0 ≤ 33 * x3 ^ 4 := by positivity
  rw [polyA_sos_sub] at h0
  have hx3_pow : x3 ^ 4 = 0 := by linarith
  have hx3_zero : x3 = 0 := eq_zero_of_pow_eq_zero hx3_pow
  have hsq : ((x1 - x2) ^ 2 - 2 * ((x1 - x3) + (x2 - x3)) * x3) ^ 2 = 0 := by linarith
  rw [hx3_zero, mul_zero, sub_zero] at hsq
  have hsub : x1 - x2 = 0 := eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero hsq)
  exact ⟨sub_eq_zero.mp hsub, hx3_zero⟩

/-- `polyA x1 x2 x3 ≥ 0` on the nonnegative orthant `ℝ³₊` (`main.tex:454, 627`). -/
theorem polyA_nonneg {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) :
    0 ≤ polyA x1 x2 x3 := by
  rcases le_total x3 x1 with h31 | h13
  · rcases le_total x3 x2 with h32 | h23
    · exact polyA_nonneg_of_le hx3 h31 h32
    · rw [← polyA_swap23]
      exact polyA_nonneg_of_le hx2 (h23.trans h31) h23
  · rcases le_total x1 x2 with h12 | h21
    · rw [← polyA_swap13]
      exact polyA_nonneg_of_le hx1 h13 h12
    · rw [← polyA_swap23]
      exact polyA_nonneg_of_le hx2 h21 (h21.trans h13)

/-- Equality characterization for `polyA` on `ℝ³₊` (`main.tex:454, 628`). -/
theorem polyA_eq_zero_iff {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) :
    polyA x1 x2 x3 = 0 ↔
      (x1 = x2 ∧ x3 = 0) ∨ (x1 = 0 ∧ x2 = x3) ∨ (x1 = x3 ∧ x2 = 0) := by
  constructor
  · intro h0
    rcases le_total x3 x1 with h31 | h13
    · rcases le_total x3 x2 with h32 | h23
      · exact Or.inl (polyA_eq_zero_of_le hx3 h31 h32 h0)
      · rw [← polyA_swap23] at h0
        rcases polyA_eq_zero_of_le hx2 (h23.trans h31) h23 h0 with ⟨h13', h20⟩
        exact Or.inr (Or.inr ⟨h13', h20⟩)
    · rcases le_total x1 x2 with h12 | h21
      · rw [← polyA_swap13] at h0
        rcases polyA_eq_zero_of_le hx1 h13 h12 h0 with ⟨h32', h10⟩
        exact Or.inr (Or.inl ⟨h10, h32'.symm⟩)
      · rw [← polyA_swap23] at h0
        rcases polyA_eq_zero_of_le hx2 h21 (h21.trans h13) h0 with ⟨h13', h20⟩
        exact Or.inr (Or.inr ⟨h13', h20⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    · unfold polyA; ring

/-- The ternary quartic polynomial
`P_B(x₁, x₂, x₃) = (x₁ + x₂ - x₃)⁴ + 8 x₁ x₂² (3 x₃ - x₂)`
appearing in Theorem 3.7(1) and Theorem 3.13(b)–(d) (`main.tex:515, 629-640`). -/
def polyB (x1 x2 x3 : ℝ) : ℝ :=
  (x1 + x2 - x3) ^ 4 + 8 * x1 * x2 ^ 2 * (3 * x3 - x2)

theorem polyB_def (x1 x2 x3 : ℝ) :
    polyB x1 x2 x3 = (x1 + x2 - x3) ^ 4 + 8 * x1 * x2 ^ 2 * (3 * x3 - x2) := rfl

theorem polyB_expanded (x1 x2 x3 : ℝ) :
    polyB x1 x2 x3 =
      x1 ^ 4 + x2 ^ 4 + x3 ^ 4 +
      6 * x1 ^ 2 * x2 ^ 2 + 6 * x1 ^ 2 * x3 ^ 2 + 6 * x2 ^ 2 * x3 ^ 2 +
      4 * x1 ^ 3 * x2 - 4 * x1 ^ 3 * x3 - 4 * x1 * x2 ^ 3 -
      4 * x1 * x3 ^ 3 - 4 * x2 ^ 3 * x3 - 4 * x2 * x3 ^ 3 -
      12 * x1 ^ 2 * x2 * x3 + 12 * x1 * x2 ^ 2 * x3 + 12 * x1 * x2 * x3 ^ 2 := by
  unfold polyB; ring

theorem polyB_alt_ge (x1 x2 x3 : ℝ) :
    polyB x1 x2 x3 =
      (x1 - x2 + x3) ^ 4 + 8 * x1 ^ 3 * (x2 - x3) +
        16 * x1 * x3 ^ 3 + 24 * x1 * x3 ^ 2 * (x2 - x3) := by
  unfold polyB; ring

/-- `polyB x1 x2 x3 ≥ 0` for `x1 ≥ 0`, `x3 ≥ 0`, and all `x2 : ℝ` (`main.tex:515-522, 631`). -/
theorem polyB_nonneg {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx3 : 0 ≤ x3) :
    0 ≤ polyB x1 x2 x3 := by
  rcases le_total x2 x3 with h23 | h32
  · unfold polyB
    have h3 : 0 ≤ 3 * x3 - x2 := by linarith
    positivity
  · rw [polyB_alt_ge]
    have h2 : 0 ≤ x2 - x3 := sub_nonneg.mpr h32
    positivity

/-- Equality characterization for `polyB` on `ℝ³₊` (`main.tex:522, 632`). -/
theorem polyB_eq_zero_iff {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) :
    polyB x1 x2 x3 = 0 ↔ (x1 = 0 ∧ x2 = x3) ∨ (x2 = 0 ∧ x1 = x3) := by
  constructor
  · intro h0
    rcases le_total x2 x3 with h23 | h32
    · unfold polyB at h0
      have h3 : 0 ≤ 3 * x3 - x2 := by linarith
      have ha : 0 ≤ (x1 + x2 - x3) ^ 4 := by positivity
      have hb : 0 ≤ 8 * x1 * x2 ^ 2 * (3 * x3 - x2) := by positivity
      have hpow : (x1 + x2 - x3) ^ 4 = 0 := by linarith
      have hlin : x1 + x2 - x3 = 0 := eq_zero_of_pow_eq_zero hpow
      have hmul : 8 * x1 * x2 ^ 2 * (3 * x3 - x2) = 0 := by linarith
      have hx3_eq : x3 = x1 + x2 := by linarith
      rcases eq_or_lt_of_le hx1 with rfl | hx1_pos
      · exact Or.inl ⟨rfl, by linarith⟩
      · rcases eq_or_lt_of_le hx2 with rfl | hx2_pos
        · exact Or.inr ⟨rfl, by linarith⟩
        · have hpos : 0 < 8 * x1 * x2 ^ 2 * (3 * x3 - x2) := by
            rw [hx3_eq]
            have : 0 < 3 * (x1 + x2) - x2 := by linarith
            positivity
          linarith
    · rw [polyB_alt_ge] at h0
      have h2 : 0 ≤ x2 - x3 := sub_nonneg.mpr h32
      have ha : 0 ≤ (x1 - x2 + x3) ^ 4 := by positivity
      have hb : 0 ≤ 8 * x1 ^ 3 * (x2 - x3) := by positivity
      have hc : 0 ≤ 16 * x1 * x3 ^ 3 := by positivity
      have hd : 0 ≤ 24 * x1 * x3 ^ 2 * (x2 - x3) := by positivity
      have hpow : (x1 - x2 + x3) ^ 4 = 0 := by linarith
      have hlin : x1 - x2 + x3 = 0 := eq_zero_of_pow_eq_zero hpow
      have h1 : 8 * x1 ^ 3 * (x2 - x3) = 0 := by linarith
      have hsub : x2 - x3 = x1 := by linarith
      rw [hsub] at h1
      have hx1_pow : x1 ^ 4 = 0 := by linarith
      have hx1_zero : x1 = 0 := eq_zero_of_pow_eq_zero hx1_pow
      exact Or.inl ⟨hx1_zero, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    · unfold polyB; ring

/-- The ternary quartic polynomial
`P_C(x₁, x₂, x₃) = (x₁ + x₂ - x₃)⁴ + 8 x₂³ (x₃ - x₁)`
appearing in Theorem 3.7(2) and Theorem 3.14(e)–(g) (`main.tex:526, 653-661`). -/
def polyC (x1 x2 x3 : ℝ) : ℝ :=
  (x1 + x2 - x3) ^ 4 + 8 * x2 ^ 3 * (x3 - x1)

theorem polyC_def (x1 x2 x3 : ℝ) :
    polyC x1 x2 x3 = (x1 + x2 - x3) ^ 4 + 8 * x2 ^ 3 * (x3 - x1) := rfl

theorem polyC_expanded (x1 x2 x3 : ℝ) :
    polyC x1 x2 x3 =
      x1 ^ 4 + x2 ^ 4 + x3 ^ 4 +
      6 * x1 ^ 2 * x2 ^ 2 + 6 * x1 ^ 2 * x3 ^ 2 + 6 * x2 ^ 2 * x3 ^ 2 +
      4 * x1 ^ 3 * x2 - 4 * x1 ^ 3 * x3 - 4 * x1 * x2 ^ 3 -
      4 * x1 * x3 ^ 3 + 4 * x2 ^ 3 * x3 - 4 * x2 * x3 ^ 3 -
      12 * x1 ^ 2 * x2 * x3 - 12 * x1 * x2 ^ 2 * x3 + 12 * x1 * x2 * x3 ^ 2 := by
  unfold polyC; ring

/-- Exact sum-of-squares decomposition of `polyC` on all of `ℝ³`. -/
theorem polyC_sos (x1 x2 x3 : ℝ) :
    polyC x1 x2 x3 =
      ((x1 - x3) ^ 2 + 2 * (x1 - x3) * x2 - x2 ^ 2) ^ 2 + 4 * (x1 - x3) ^ 2 * x2 ^ 2 := by
  unfold polyC; ring

/-- `polyC x1 x2 x3 ≥ 0` for all `x1, x2, x3 ∈ ℝ` (`main.tex:536, 655`). -/
theorem polyC_nonneg (x1 x2 x3 : ℝ) : 0 ≤ polyC x1 x2 x3 := by
  rw [polyC_sos]; positivity

/-- Equality characterization for `polyC` (`main.tex:535, 655`). -/
theorem polyC_eq_zero_iff (x1 x2 x3 : ℝ) :
    polyC x1 x2 x3 = 0 ↔ x2 = 0 ∧ x1 = x3 := by
  constructor
  · intro h0
    rw [polyC_sos] at h0
    have ha : 0 ≤ ((x1 - x3) ^ 2 + 2 * (x1 - x3) * x2 - x2 ^ 2) ^ 2 := sq_nonneg _
    have hb : 0 ≤ 4 * (x1 - x3) ^ 2 * x2 ^ 2 := by positivity
    have hsq1 : ((x1 - x3) ^ 2 + 2 * (x1 - x3) * x2 - x2 ^ 2) ^ 2 = 0 := by linarith
    have hsq2 : (x1 - x3) ^ 2 * x2 ^ 2 = 0 := by linarith
    have h1 : (x1 - x3) ^ 2 + 2 * (x1 - x3) * x2 - x2 ^ 2 = 0 := eq_zero_of_pow_eq_zero hsq1
    rcases mul_eq_zero.mp hsq2 with h13 | hx2
    · have hsub : x1 - x3 = 0 := eq_zero_of_pow_eq_zero h13
      rw [hsub] at h1
      have hx2_sq : x2 ^ 2 = 0 := by linarith
      exact ⟨eq_zero_of_pow_eq_zero hx2_sq, sub_eq_zero.mp hsub⟩
    · have hx2_zero : x2 = 0 := eq_zero_of_pow_eq_zero hx2
      rw [hx2_zero] at h1
      have h13_sq : (x1 - x3) ^ 2 = 0 := by linarith
      exact ⟨hx2_zero, sub_eq_zero.mp (eq_zero_of_pow_eq_zero h13_sq)⟩
  · rintro ⟨rfl, rfl⟩
    unfold polyC; ring

/-- The symmetric ternary quartic polynomial
`P_D(x₁, x₂, x₃) = (x₁ + x₂ + x₃)⁴ - 24 x₁ x₂ x₃ (x₁ + x₂ + x₃)`
appearing in Theorem 3.7(3) and Theorem 3.12(i) (`main.tex:384, 538, 598-601`). -/
def polyD (x1 x2 x3 : ℝ) : ℝ :=
  (x1 + x2 + x3) ^ 4 - 24 * x1 * x2 * x3 * (x1 + x2 + x3)

theorem polyD_def (x1 x2 x3 : ℝ) :
    polyD x1 x2 x3 = (x1 + x2 + x3) ^ 4 - 24 * x1 * x2 * x3 * (x1 + x2 + x3) := rfl

theorem polyD_expanded (x1 x2 x3 : ℝ) :
    polyD x1 x2 x3 =
      x1 ^ 4 + x2 ^ 4 + x3 ^ 4 +
      6 * x1 ^ 2 * x2 ^ 2 + 6 * x1 ^ 2 * x3 ^ 2 + 6 * x2 ^ 2 * x3 ^ 2 +
      4 * x1 ^ 3 * x2 + 4 * x1 ^ 3 * x3 + 4 * x1 * x2 ^ 3 +
      4 * x1 * x3 ^ 3 + 4 * x2 ^ 3 * x3 + 4 * x2 * x3 ^ 3 -
      12 * x1 ^ 2 * x2 * x3 - 12 * x1 * x2 ^ 2 * x3 - 12 * x1 * x2 * x3 ^ 2 := by
  unfold polyD; ring

theorem polyD_sos (x1 x2 x3 : ℝ) :
    polyD x1 x2 x3 =
      (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ^ 2 +
      2 * ((x1 * x2 - x1 * x3) ^ 2 + (x1 * x2 - x2 * x3) ^ 2 +
        (x1 * x3 - x2 * x3) ^ 2) +
      4 * (x1 * x2 * ((x1 - x3) ^ 2 + (x2 - x3) ^ 2) +
        x1 * x3 * ((x1 - x2) ^ 2 + (x3 - x2) ^ 2) +
        x2 * x3 * ((x2 - x1) ^ 2 + (x3 - x1) ^ 2)) := by
  unfold polyD; ring

theorem polyD_nonneg {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) :
    0 ≤ polyD x1 x2 x3 := by
  rw [polyD_sos]; positivity

theorem polyD_pos {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hne : ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) :
    0 < polyD x1 x2 x3 := by
  rw [polyD_sos]
  have hsq_pos : 0 < x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : x1 ^ 2 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
    have h2 : x2 ^ 2 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
    have h3 : x3 ^ 2 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
    exact hne ⟨eq_zero_of_pow_eq_zero h1, eq_zero_of_pow_eq_zero h2, eq_zero_of_pow_eq_zero h3⟩
  have hmain : 0 < (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ^ 2 := sq_pos_of_pos hsq_pos
  have hrest1 : 0 ≤ 2 * ((x1 * x2 - x1 * x3) ^ 2 + (x1 * x2 - x2 * x3) ^ 2 +
      (x1 * x3 - x2 * x3) ^ 2) := by positivity
  have hrest2 : 0 ≤ 4 * (x1 * x2 * ((x1 - x3) ^ 2 + (x2 - x3) ^ 2) +
      x1 * x3 * ((x1 - x2) ^ 2 + (x3 - x2) ^ 2) +
      x2 * x3 * ((x2 - x1) ^ 2 + (x3 - x1) ^ 2)) := by positivity
  linarith

/-! ### Monotonicity Helper for 15 Canonical 4th-Order 3D Symmetric Entries -/

/-- Entrywise lower bound on `T.homogForm x` for `x ∈ ℝ³₊` from lower bounds on the 15 canonical
entries of a 4th-order 3-dimensional symmetric tensor `T`. -/
theorem homogForm_four_three_ge {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    {t1111 t2222 t3333 t1122 t1133 t2233
     t1112 t1113 t1222 t1333 t2223 t2333 t1123 t1223 t1233 : ℝ}
    (h1 : t1111 ≤ T ![0, 0, 0, 0]) (h2 : t2222 ≤ T ![1, 1, 1, 1]) (h3 : t3333 ≤ T ![2, 2, 2, 2])
    (h4 : t1122 ≤ T ![0, 0, 1, 1]) (h5 : t1133 ≤ T ![0, 0, 2, 2]) (h6 : t2233 ≤ T ![1, 1, 2, 2])
    (h7 : t1112 ≤ T ![0, 0, 0, 1]) (h8 : t1113 ≤ T ![0, 0, 0, 2]) (h9 : t1222 ≤ T ![0, 1, 1, 1])
    (h10 : t1333 ≤ T ![0, 2, 2, 2]) (h11 : t2223 ≤ T ![1, 1, 1, 2]) (h12 : t2333 ≤ T ![1, 2, 2, 2])
    (h13 : t1123 ≤ T ![0, 0, 1, 2]) (h14 : t1223 ≤ T ![0, 1, 1, 2]) (h15 : t1233 ≤ T ![0, 1, 2, 2])
    {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    t1111 * x 0 ^ 4 + t2222 * x 1 ^ 4 + t3333 * x 2 ^ 4 +
      6 * t1122 * x 0 ^ 2 * x 1 ^ 2 + 6 * t1133 * x 0 ^ 2 * x 2 ^ 2 +
      6 * t2233 * x 1 ^ 2 * x 2 ^ 2 +
      4 * t1112 * x 0 ^ 3 * x 1 + 4 * t1113 * x 0 ^ 3 * x 2 +
      4 * t1222 * x 0 * x 1 ^ 3 + 4 * t1333 * x 0 * x 2 ^ 3 +
      4 * t2223 * x 1 ^ 3 * x 2 + 4 * t2333 * x 1 * x 2 ^ 3 +
      12 * t1123 * x 0 ^ 2 * x 1 * x 2 + 12 * t1223 * x 0 * x 1 ^ 2 * x 2 +
      12 * t1233 * x 0 * x 1 * x 2 ^ 2 ≤ T.homogForm x := by
  rw [IsSymmetric.homogForm_four_three hT x, ← sub_nonneg]
  have hring :
      (T ![0, 0, 0, 0] * x 0 ^ 4 + T ![1, 1, 1, 1] * x 1 ^ 4 + T ![2, 2, 2, 2] * x 2 ^ 4 +
        6 * T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 +
        6 * T ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 +
        6 * T ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2 +
        4 * T ![0, 0, 0, 1] * x 0 ^ 3 * x 1 +
        4 * T ![0, 0, 0, 2] * x 0 ^ 3 * x 2 +
        4 * T ![0, 1, 1, 1] * x 0 * x 1 ^ 3 +
        4 * T ![0, 2, 2, 2] * x 0 * x 2 ^ 3 +
        4 * T ![1, 1, 1, 2] * x 1 ^ 3 * x 2 +
        4 * T ![1, 2, 2, 2] * x 1 * x 2 ^ 3 +
        12 * T ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 +
        12 * T ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
        12 * T ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2) -
      (t1111 * x 0 ^ 4 + t2222 * x 1 ^ 4 + t3333 * x 2 ^ 4 +
        6 * t1122 * x 0 ^ 2 * x 1 ^ 2 + 6 * t1133 * x 0 ^ 2 * x 2 ^ 2 +
        6 * t2233 * x 1 ^ 2 * x 2 ^ 2 +
        4 * t1112 * x 0 ^ 3 * x 1 + 4 * t1113 * x 0 ^ 3 * x 2 +
        4 * t1222 * x 0 * x 1 ^ 3 + 4 * t1333 * x 0 * x 2 ^ 3 +
        4 * t2223 * x 1 ^ 3 * x 2 + 4 * t2333 * x 1 * x 2 ^ 3 +
        12 * t1123 * x 0 ^ 2 * x 1 * x 2 + 12 * t1223 * x 0 * x 1 ^ 2 * x 2 +
        12 * t1233 * x 0 * x 1 * x 2 ^ 2) =
      (T ![0, 0, 0, 0] - t1111) * x 0 ^ 4 + (T ![1, 1, 1, 1] - t2222) * x 1 ^ 4 +
      (T ![2, 2, 2, 2] - t3333) * x 2 ^ 4 +
      6 * (T ![0, 0, 1, 1] - t1122) * x 0 ^ 2 * x 1 ^ 2 +
      6 * (T ![0, 0, 2, 2] - t1133) * x 0 ^ 2 * x 2 ^ 2 +
      6 * (T ![1, 1, 2, 2] - t2233) * x 1 ^ 2 * x 2 ^ 2 +
      4 * (T ![0, 0, 0, 1] - t1112) * x 0 ^ 3 * x 1 +
      4 * (T ![0, 0, 0, 2] - t1113) * x 0 ^ 3 * x 2 +
      4 * (T ![0, 1, 1, 1] - t1222) * x 0 * x 1 ^ 3 +
      4 * (T ![0, 2, 2, 2] - t1333) * x 0 * x 2 ^ 3 +
      4 * (T ![1, 1, 1, 2] - t2223) * x 1 ^ 3 * x 2 +
      4 * (T ![1, 2, 2, 2] - t2333) * x 1 * x 2 ^ 3 +
      12 * (T ![0, 0, 1, 2] - t1123) * x 0 ^ 2 * x 1 * x 2 +
      12 * (T ![0, 1, 1, 2] - t1223) * x 0 * x 1 ^ 2 * x 2 +
      12 * (T ![0, 1, 2, 2] - t1233) * x 0 * x 1 * x 2 ^ 2 := by ring
  rw [hring]
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
  have d1 := sub_nonneg.mpr h1; have d2 := sub_nonneg.mpr h2; have d3 := sub_nonneg.mpr h3
  have d4 := sub_nonneg.mpr h4; have d5 := sub_nonneg.mpr h5; have d6 := sub_nonneg.mpr h6
  have d7 := sub_nonneg.mpr h7; have d8 := sub_nonneg.mpr h8; have d9 := sub_nonneg.mpr h9
  have d10 := sub_nonneg.mpr h10; have d11 := sub_nonneg.mpr h11; have d12 := sub_nonneg.mpr h12
  have d13 := sub_nonneg.mpr h13; have d14 := sub_nonneg.mpr h14; have d15 := sub_nonneg.mpr h15
  positivity

/-! ### Section 3.2: Theorem 3.5 and Corollary 3.6 -/

/-- **Corollary 3.6 (`\label{cor:36}`, `main.tex:458-460`)**:
If `T` is a 4th-order 3-dimensional symmetric tensor satisfying `t_{iiii} ≥ 1`, `t_{iijj} ≥ 1`,
`t_{iiij} ≥ -1` for all `i ≠ j`, and `t₁₁₂₃ ≥ 1`, `t₁₂₂₃ ≥ 1`, `t₁₂₃₃ ≥ 1`, then `T` is copositive.
-/
theorem cor36_isCopositive {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hiiii : ∀ i : Fin 3, 1 ≤ T ![i, i, i, i])
    (hiijj : ∀ i j : Fin 3, i ≠ j → 1 ≤ T ![i, i, j, j])
    (hiiij : ∀ i j : Fin 3, i ≠ j → -1 ≤ T ![i, i, i, j])
    (h1123 : 1 ≤ T ![0, 0, 1, 2])
    (h1223 : 1 ≤ T ![0, 1, 1, 2])
    (h1233 : 1 ≤ T ![0, 1, 2, 2]) :
    T.IsCopositive := by
  intro x hx
  have h1110 : -1 ≤ T ![0, 1, 1, 1] := by
    have h := hiiij 1 0 (by decide)
    have hp : (![1, 1, 1, 0] : Fin 4 → Fin 3) = ![0, 1, 1, 1] ∘ Equiv.swap 0 3 := by
      funext k; fin_cases k <;> rfl
    rwa [hp, hT] at h
  have h2220 : -1 ≤ T ![0, 2, 2, 2] := by
    have h := hiiij 2 0 (by decide)
    have hp : (![2, 2, 2, 0] : Fin 4 → Fin 3) = ![0, 2, 2, 2] ∘ Equiv.swap 0 3 := by
      funext k; fin_cases k <;> rfl
    rwa [hp, hT] at h
  have h2221 : -1 ≤ T ![1, 2, 2, 2] := by
    have h := hiiij 2 1 (by decide)
    have hp : (![2, 2, 2, 1] : Fin 4 → Fin 3) = ![1, 2, 2, 2] ∘ Equiv.swap 0 3 := by
      funext k; fin_cases k <;> rfl
    rwa [hp, hT] at h
  refine (polyA_nonneg (hx 0) (hx 1) (hx 2)).trans ?_
  refine (le_of_eq (by rw [polyA_expanded]; ring)).trans
    (homogForm_four_three_ge hT (hiiii 0) (hiiii 1) (hiiii 2)
      (hiijj 0 1 (by decide)) (hiijj 0 2 (by decide)) (hiijj 1 2 (by decide))
      (hiiij 0 1 (by decide)) (hiiij 0 2 (by decide)) h1110 h2220
      (hiiij 1 2 (by decide)) h2221 h1123 h1223 h1233 hx)

/-- **Theorem 3.5 (`\label{thm:35}`, `main.tex:437-455`)**:
Let `T` be a 4th-order 3-dimensional symmetric tensor with `|t_{ijkl}| = t_{iiii} = t_{iijj} = 1`.
If `t₁₁₂₃ = t₁₂₂₃ = t₁₂₃₃ = 1`, then `T` is copositive. -/
theorem thm35_isCopositive {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (habs : ∀ idx : Fin 4 → Fin 3, |T idx| = 1)
    (hiiii : ∀ i : Fin 3, T ![i, i, i, i] = 1)
    (hiijj : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1)
    (h1123 : T ![0, 0, 1, 2] = 1)
    (h1223 : T ![0, 1, 1, 2] = 1)
    (h1233 : T ![0, 1, 2, 2] = 1) :
    T.IsCopositive :=
  cor36_isCopositive hT (fun i ↦ by rw [hiiii i]) (fun i j hij ↦ by rw [hiijj i j hij])
    (fun i j _ ↦ (abs_le.mp (le_of_eq (habs ![i, i, i, j]))).1)
    (by linarith) (by linarith) (by linarith)

/-! ### Section 3.2: Theorem 3.7 (Cases 1, 2, 3) and Theorem 3.8 -/

/-- **Theorem 3.7 Case (1) Sufficiency (`\label{thm:37}`, `main.tex:463, 513-522`)**:
When `t₁₁₂₃ ≥ -1` and `t₁₂₂₃, t₁₂₃₃ ≥ 1`, if `t₁₁₁₂ ≥ 1` or `t₁₁₁₃ ≥ 1`, then `T` is copositive. -/
theorem thm37_case1a_isCopositive {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hiiii : ∀ i : Fin 3, 1 ≤ T ![i, i, i, i])
    (hiijj : ∀ i j : Fin 3, i ≠ j → 1 ≤ T ![i, i, j, j])
    (h0111 : -1 ≤ T ![0, 1, 1, 1]) (h0222 : -1 ≤ T ![0, 2, 2, 2])
    (h1112 : -1 ≤ T ![1, 1, 1, 2]) (h1222 : -1 ≤ T ![1, 2, 2, 2])
    (h1123 : -1 ≤ T ![0, 0, 1, 2]) (h1223 : 1 ≤ T ![0, 1, 1, 2]) (h1233 : 1 ≤ T ![0, 1, 2, 2])
    (hcond : (1 ≤ T ![0, 0, 0, 1] ∧ -1 ≤ T ![0, 0, 0, 2]) ∨
      (-1 ≤ T ![0, 0, 0, 1] ∧ 1 ≤ T ![0, 0, 0, 2])) :
    T.IsCopositive := by
  intro x hx
  rcases hcond with ⟨h0001, h0002⟩ | ⟨h0001, h0002⟩
  · refine (polyB_nonneg (x2 := x 1) (hx 0) (hx 2)).trans ?_
    refine (le_of_eq (by rw [polyB_expanded]; ring)).trans
      (homogForm_four_three_ge hT (hiiii 0) (hiiii 1) (hiiii 2)
        (hiijj 0 1 (by decide)) (hiijj 0 2 (by decide)) (hiijj 1 2 (by decide))
        h0001 h0002 h0111 h0222 h1112 h1222 h1123 h1223 h1233 hx)
  · refine (polyB_nonneg (x2 := x 2) (hx 0) (hx 1)).trans ?_
    refine (le_of_eq (by rw [polyB_expanded]; ring)).trans
      (homogForm_four_three_ge hT (hiiii 0) (hiiii 1) (hiiii 2)
        (hiijj 0 1 (by decide)) (hiijj 0 2 (by decide)) (hiijj 1 2 (by decide))
        h0001 h0002 h0111 h0222 h1112 h1222 h1123 h1223 h1233 hx)

/-- **Theorem 3.7 Case (1) Equivalence (`\label{thm:37}`, `main.tex:463, 470-479, 513-522`)**:
For a symmetric `±1` tensor with `t_{iiii} = t_{iijj} = 1`, `t₁₁₂₃ = -1`, and `t₁₂₂₃ = t₁₂₃₃ = 1`,
`T` is copositive if and only if `t₁₁₁₂ = 1 ∨ t₁₁₁₃ = 1`. -/
theorem thm37_case1_iff {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (habs : ∀ idx : Fin 4 → Fin 3, |T idx| = 1)
    (hiiii : ∀ i : Fin 3, T ![i, i, i, i] = 1)
    (hiijj : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1)
    (h1123 : T ![0, 0, 1, 2] = -1)
    (h1223 : T ![0, 1, 1, 2] = 1)
    (h1233 : T ![0, 1, 2, 2] = 1) :
    T.IsCopositive ↔ T ![0, 0, 0, 1] = 1 ∨ T ![0, 0, 0, 2] = 1 := by
  have hbnd (idx : Fin 4 → Fin 3) : -1 ≤ T idx ∧ T idx ≤ 1 := abs_le.mp (le_of_eq (habs idx))
  have hpm (idx : Fin 4 → Fin 3) : T idx = 1 ∨ T idx = -1 := eq_or_eq_neg_of_abs_eq (habs idx)
  constructor
  · intro hcop
    by_contra hnot
    push Not at hnot
    have h1 : T ![0, 0, 0, 1] = -1 := (hpm ![0, 0, 0, 1]).resolve_left hnot.1
    have h2 : T ![0, 0, 0, 2] = -1 := (hpm ![0, 0, 0, 2]).resolve_left hnot.2
    have hx : ∀ i : Fin 3, 0 ≤ (![3, 1, 1] : Fin 3 → ℝ) i := by
      intro i; fin_cases i <;> norm_num
    have hval := hcop ![3, 1, 1] hx
    rw [IsSymmetric.homogForm_four_three hT ![3, 1, 1], hiiii 0, hiiii 1, hiiii 2,
      hiijj 0 1 (by decide), hiijj 0 2 (by decide), hiijj 1 2 (by decide),
      h1, h2, h1123, h1223, h1233] at hval
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hval
    linarith [(hbnd ![0, 1, 1, 1]).2, (hbnd ![0, 2, 2, 2]).2,
      (hbnd ![1, 1, 1, 2]).2, (hbnd ![1, 2, 2, 2]).2]
  · intro hcond
    refine thm37_case1a_isCopositive hT (fun i ↦ by rw [hiiii i])
      (fun i j hij ↦ by rw [hiijj i j hij])
      (hbnd _).1 (hbnd _).1 (hbnd _).1 (hbnd _).1
      (by linarith) (by linarith) (by linarith) ?_
    exact hcond.imp (fun h ↦ ⟨by linarith, (hbnd _).1⟩) (fun h ↦ ⟨(hbnd _).1, by linarith⟩)

/-- **Theorem 3.7 Case (2) Sufficiency (`\label{thm:37}`, `main.tex:464, 524-536`)**:
When `t₁₁₂₃ ≥ -1, t₁₂₂₃ ≥ -1, t₁₂₃₃ ≥ 1` and `(t₁₁₁₂ ≥ 1 ∨ t₁₁₁₃ ≥ 1) ∧ (t₁₂₂₂ ≥ 1 ∨ t₂₂₂₃ ≥ 1) ∧
(t₁₁₁₂ ≥ 1 ∨ t₁₂₂₂ ≥ 1)`, `T` is copositive. -/
theorem thm37_case2_isCopositive {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hiiii : ∀ i : Fin 3, 1 ≤ T ![i, i, i, i])
    (hiijj : ∀ i j : Fin 3, i ≠ j → 1 ≤ T ![i, i, j, j])
    (h0001 : -1 ≤ T ![0, 0, 0, 1]) (h0002 : -1 ≤ T ![0, 0, 0, 2])
    (h0111 : -1 ≤ T ![0, 1, 1, 1]) (h0222 : -1 ≤ T ![0, 2, 2, 2])
    (h1112 : -1 ≤ T ![1, 1, 1, 2]) (h1222 : -1 ≤ T ![1, 2, 2, 2])
    (h1123 : -1 ≤ T ![0, 0, 1, 2]) (h1223 : -1 ≤ T ![0, 1, 1, 2]) (h1233 : 1 ≤ T ![0, 1, 2, 2])
    (hrow1 : 1 ≤ T ![0, 0, 0, 1] ∨ 1 ≤ T ![0, 0, 0, 2])
    (hrow2 : 1 ≤ T ![0, 1, 1, 1] ∨ 1 ≤ T ![1, 1, 1, 2])
    (hpair : 1 ≤ T ![0, 0, 0, 1] ∨ 1 ≤ T ![0, 1, 1, 1]) :
    T.IsCopositive := by
  intro x hx
  have h12_or : (1 ≤ T ![0, 0, 0, 1] ∧ 1 ≤ T ![0, 1, 1, 1]) ∨
      (1 ≤ T ![0, 0, 0, 1] ∧ 1 ≤ T ![1, 1, 1, 2]) ∨
      (1 ≤ T ![0, 1, 1, 1] ∧ 1 ≤ T ![0, 0, 0, 2]) := by
    rcases hpair with h1a | h2a
    · rcases hrow2 with h2a | h2b
      · exact Or.inl ⟨h1a, h2a⟩
      · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
    · rcases hrow1 with h1a | h1b
      · exact Or.inl ⟨h1a, h2a⟩
      · exact Or.inr (Or.inr ⟨h2a, h1b⟩)
  rcases h12_or with ⟨h1a, h2a⟩ | ⟨h1a, h2b⟩ | ⟨h2a, h1b⟩
  · refine (by positivity : 0 ≤ (x 0 + x 1 - x 2) ^ 4).trans ?_
    refine (le_of_eq (by ring)).trans
      (homogForm_four_three_ge hT (hiiii 0) (hiiii 1) (hiiii 2)
        (hiijj 0 1 (by decide)) (hiijj 0 2 (by decide)) (hiijj 1 2 (by decide))
        h1a h0002 h2a h0222 h1112 h1222 h1123 h1223 h1233 hx)
  · refine (polyC_nonneg (x 0) (x 1) (x 2)).trans ?_
    refine (le_of_eq (by rw [polyC_expanded]; ring)).trans
      (homogForm_four_three_ge hT (hiiii 0) (hiiii 1) (hiiii 2)
        (hiijj 0 1 (by decide)) (hiijj 0 2 (by decide)) (hiijj 1 2 (by decide))
        h1a h0002 h0111 h0222 h2b h1222 h1123 h1223 h1233 hx)
  · refine (polyC_nonneg (x 1) (x 0) (x 2)).trans ?_
    refine (le_of_eq (by rw [polyC_expanded]; ring)).trans
      (homogForm_four_three_ge hT (hiiii 0) (hiiii 1) (hiiii 2)
        (hiijj 0 1 (by decide)) (hiijj 0 2 (by decide)) (hiijj 1 2 (by decide))
        h0001 h1b h2a h0222 h1112 h1222 h1123 h1223 h1233 hx)

/-- **Counterexample to Theorem 3.7 Case (2) Sufficiency without `t₁₁₁₂ = 1 ∨ t₁₂₂₂ = 1`
(`main.tex:464, 544`)**:
The symmetric `±1` tensor with `t₁₁₂₃ = t₁₂₂₃ = -1, t₁₂₃₃ = 1`, `t₁₁₁₃ = t₂₂₂₃ = 1`, and
`t₁₁₁₂ = t₁₂₂₂ = t₁₃₃₃ = t₂₃₃₃ = -1` satisfies Theorem 3.7(2)'s stated condition (`t₁₁₁₃ = 1` for
`t₁₁₂₃ = -1` and `t₂₂₂₃ = 1` for `t₁₂₂₃ = -1`), yet at `x = ![2, 2, 1]`, `T.homogForm x = -47 < 0`.
-/
def cexThm37Case2 : CubicTensor 4 3 ℝ :=
  mkSymm4D3 1 1 1 1 1 1 (-1) 1 (-1) (-1) 1 (-1) (-1) (-1) 1

theorem isSymmetric_cexThm37Case2 : cexThm37Case2.IsSymmetric :=
  isSymmetric_mkSymm4D3 1 1 1 1 1 1 (-1) 1 (-1) (-1) 1 (-1) (-1) (-1) 1

theorem homogForm_cexThm37Case2_eval :
    cexThm37Case2.homogForm ![2, 2, 1] = -47 := by
  rw [IsSymmetric.homogForm_four_three isSymmetric_cexThm37Case2 ![2, 2, 1]]
  have h1 : cexThm37Case2 ![0, 0, 0, 0] = 1 := rfl
  have h2 : cexThm37Case2 ![1, 1, 1, 1] = 1 := rfl
  have h3 : cexThm37Case2 ![2, 2, 2, 2] = 1 := rfl
  have h4 : cexThm37Case2 ![0, 0, 1, 1] = 1 := rfl
  have h5 : cexThm37Case2 ![0, 0, 2, 2] = 1 := rfl
  have h6 : cexThm37Case2 ![1, 1, 2, 2] = 1 := rfl
  have h7 : cexThm37Case2 ![0, 0, 0, 1] = -1 := rfl
  have h8 : cexThm37Case2 ![0, 0, 0, 2] = 1 := rfl
  have h9 : cexThm37Case2 ![0, 1, 1, 1] = -1 := rfl
  have h10 : cexThm37Case2 ![0, 2, 2, 2] = -1 := rfl
  have h11 : cexThm37Case2 ![1, 1, 1, 2] = 1 := rfl
  have h12 : cexThm37Case2 ![1, 2, 2, 2] = -1 := rfl
  have h13 : cexThm37Case2 ![0, 0, 1, 2] = -1 := rfl
  have h14 : cexThm37Case2 ![0, 1, 1, 2] = -1 := rfl
  have h15 : cexThm37Case2 ![0, 1, 2, 2] = 1 := rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  norm_num

theorem not_isCopositive_cexThm37Case2 : ¬cexThm37Case2.IsCopositive := by
  intro hcop
  have hnonneg : ∀ i : Fin 3, 0 ≤ (![2, 2, 1] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have h := hcop ![2, 2, 1] hnonneg
  rw [homogForm_cexThm37Case2_eval] at h
  linarith

/-- Bundled counterexample theorem to literal Theorem 3.7 Case (2) (`main.tex:464, 544`):
`cexThm37Case2` satisfies all standing hypotheses of Section 3.2 (`IsSymmetric`, `|T idx| = 1`,
`t_{iiii} = t_{iijj} = 1`, `t₁₁₂₃ = t₁₂₂₃ = -1`, `t₁₂₃₃ = 1`) and both stated clauses
`(t₁₁₁₂ = 1 ∨ t₁₁₁₃ = 1)` and `(t₁₂₂₂ = 1 ∨ t₂₂₂₃ = 1)`, yet `¬cexThm37Case2.IsCopositive`. -/
theorem thm37_case2_counterexample :
    ∃ T : CubicTensor 4 3 ℝ, T.IsSymmetric ∧
      (∀ idx : Fin 4 → Fin 3, |T idx| = 1) ∧
      (∀ i : Fin 3, T ![i, i, i, i] = 1) ∧
      (∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1) ∧
      T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1 ∧
      (T ![0, 0, 0, 1] = 1 ∨ T ![0, 0, 0, 2] = 1) ∧
      (T ![0, 1, 1, 1] = 1 ∨ T ![1, 1, 1, 2] = 1) ∧
      ¬T.IsCopositive := by
  refine ⟨cexThm37Case2, isSymmetric_cexThm37Case2, ?_, ?_, ?_, rfl, rfl, rfl,
    Or.inr rfl, Or.inr rfl, not_isCopositive_cexThm37Case2⟩
  · intro idx
    have heq : idx = ![idx 0, idx 1, idx 2, idx 3] := funext fun k ↦ by fin_cases k <;> rfl
    rw [heq]
    generalize idx 0 = a; generalize idx 1 = b; generalize idx 2 = c; generalize idx 3 = d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first
      | exact (by change |(1 : ℝ)| = 1; norm_num)
      | exact (by change |(-1 : ℝ)| = 1; norm_num)
  · intro i; fin_cases i <;> rfl
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | contradiction | rfl

/-- **Theorem 3.7 Case (2) Sharp Equivalence (`\label{thm:37}`, repaired `main.tex:464, 480-487,
524-536`)**:
For a symmetric `±1` tensor with `t_{iiii} = t_{iijj} = 1`, `t₁₁₂₃ = t₁₂₂₃ = -1`, and `t₁₂₃₃ = 1`,
`T` is copositive if and only if `(t₁₁₁₂ = 1 ∨ t₁₁₁₃ = 1) ∧ (t₁₂₂₂ = 1 ∨ t₂₂₂₃ = 1) ∧
(t₁₁₁₂ = 1 ∨ t₁₂₂₂ = 1)`. -/
theorem thm37_case2_iff_repaired {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (habs : ∀ idx : Fin 4 → Fin 3, |T idx| = 1)
    (hiiii : ∀ i : Fin 3, T ![i, i, i, i] = 1)
    (hiijj : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1)
    (h1123 : T ![0, 0, 1, 2] = -1)
    (h1223 : T ![0, 1, 1, 2] = -1)
    (h1233 : T ![0, 1, 2, 2] = 1) :
    T.IsCopositive ↔
      (T ![0, 0, 0, 1] = 1 ∨ T ![0, 0, 0, 2] = 1) ∧
      (T ![0, 1, 1, 1] = 1 ∨ T ![1, 1, 1, 2] = 1) ∧
      (T ![0, 0, 0, 1] = 1 ∨ T ![0, 1, 1, 1] = 1) := by
  have hbnd (idx : Fin 4 → Fin 3) : -1 ≤ T idx ∧ T idx ≤ 1 := abs_le.mp (le_of_eq (habs idx))
  have hpm (idx : Fin 4 → Fin 3) : T idx = 1 ∨ T idx = -1 := eq_or_eq_neg_of_abs_eq (habs idx)
  constructor
  · intro hcop
    refine ⟨?_, ?_, ?_⟩
    · by_contra hnot
      push Not at hnot
      have h1 : T ![0, 0, 0, 1] = -1 := (hpm ![0, 0, 0, 1]).resolve_left hnot.1
      have h2 : T ![0, 0, 0, 2] = -1 := (hpm ![0, 0, 0, 2]).resolve_left hnot.2
      have hx : ∀ i : Fin 3, 0 ≤ (![3, 1, 1] : Fin 3 → ℝ) i := by
        intro i; fin_cases i <;> norm_num
      have hval := hcop ![3, 1, 1] hx
      rw [IsSymmetric.homogForm_four_three hT ![3, 1, 1], hiiii 0, hiiii 1, hiiii 2,
        hiijj 0 1 (by decide), hiijj 0 2 (by decide), hiijj 1 2 (by decide),
        h1, h2, h1123, h1223, h1233] at hval
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hval
      linarith [(hbnd ![0, 1, 1, 1]).2, (hbnd ![0, 2, 2, 2]).2,
        (hbnd ![1, 1, 1, 2]).2, (hbnd ![1, 2, 2, 2]).2]
    · by_contra hnot
      push Not at hnot
      have h1 : T ![0, 1, 1, 1] = -1 := (hpm ![0, 1, 1, 1]).resolve_left hnot.1
      have h2 : T ![1, 1, 1, 2] = -1 := (hpm ![1, 1, 1, 2]).resolve_left hnot.2
      have hx : ∀ i : Fin 3, 0 ≤ (![1, 3, 1] : Fin 3 → ℝ) i := by
        intro i; fin_cases i <;> norm_num
      have hval := hcop ![1, 3, 1] hx
      rw [IsSymmetric.homogForm_four_three hT ![1, 3, 1], hiiii 0, hiiii 1, hiiii 2,
        hiijj 0 1 (by decide), hiijj 0 2 (by decide), hiijj 1 2 (by decide),
        h1, h2, h1123, h1223, h1233] at hval
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hval
      linarith [(hbnd ![0, 0, 0, 1]).2, (hbnd ![0, 0, 0, 2]).2,
        (hbnd ![0, 2, 2, 2]).2, (hbnd ![1, 2, 2, 2]).2]
    · by_contra hnot
      push Not at hnot
      have h1 : T ![0, 0, 0, 1] = -1 := (hpm ![0, 0, 0, 1]).resolve_left hnot.1
      have h2 : T ![0, 1, 1, 1] = -1 := (hpm ![0, 1, 1, 1]).resolve_left hnot.2
      have hx : ∀ i : Fin 3, 0 ≤ (![2, 2, 1] : Fin 3 → ℝ) i := by
        intro i; fin_cases i <;> norm_num
      have hval := hcop ![2, 2, 1] hx
      rw [IsSymmetric.homogForm_four_three hT ![2, 2, 1], hiiii 0, hiiii 1, hiiii 2,
        hiijj 0 1 (by decide), hiijj 0 2 (by decide), hiijj 1 2 (by decide),
        h1, h2, h1123, h1223, h1233] at hval
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hval
      linarith [(hbnd ![0, 0, 0, 2]).2, (hbnd ![0, 2, 2, 2]).2,
        (hbnd ![1, 1, 1, 2]).2, (hbnd ![1, 2, 2, 2]).2]
  · rintro ⟨hrow1, hrow2, hpair⟩
    refine thm37_case2_isCopositive hT (fun i ↦ by rw [hiiii i])
      (fun i j hij ↦ by rw [hiijj i j hij])
      (hbnd _).1 (hbnd _).1 (hbnd _).1 (hbnd _).1 (hbnd _).1 (hbnd _).1
      (by linarith) (by linarith) (by linarith) ?_ ?_ ?_
    · exact hrow1.imp (fun h ↦ by linarith) (fun h ↦ by linarith)
    · exact hrow2.imp (fun h ↦ by linarith) (fun h ↦ by linarith)
    · exact hpair.imp (fun h ↦ by linarith) (fun h ↦ by linarith)

/-- **Theorem 3.7 Case (3) Equivalence (`\label{thm:37}`, `main.tex:465, 489-495, 538`)**:
For a symmetric `±1` tensor with `t_{iiii} = t_{iijj} = 1` and `t₁₁₂₃ = t₁₂₂₃ = t₁₂₃₃ = -1`,
`T` is copositive if and only if all six `t_{iiij}` entries equal `1`. -/
theorem thm37_case3_iff {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (habs : ∀ idx : Fin 4 → Fin 3, |T idx| = 1)
    (hiiii : ∀ i : Fin 3, T ![i, i, i, i] = 1)
    (hiijj : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1)
    (h1123 : T ![0, 0, 1, 2] = -1)
    (h1223 : T ![0, 1, 1, 2] = -1)
    (h1233 : T ![0, 1, 2, 2] = -1) :
    T.IsCopositive ↔
      T ![0, 0, 0, 1] = 1 ∧ T ![0, 0, 0, 2] = 1 ∧ T ![0, 1, 1, 1] = 1 ∧
      T ![0, 2, 2, 2] = 1 ∧ T ![1, 1, 1, 2] = 1 ∧ T ![1, 2, 2, 2] = 1 := by
  have hbnd (idx : Fin 4 → Fin 3) : -1 ≤ T idx ∧ T idx ≤ 1 := abs_le.mp (le_of_eq (habs idx))
  have hpm (idx : Fin 4 → Fin 3) : T idx = 1 ∨ T idx = -1 := eq_or_eq_neg_of_abs_eq (habs idx)
  constructor
  · intro hcop
    have htest (x0 x1 x2 : ℝ) (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) :
        0 ≤ T.homogForm ![x0, x1, x2] := by
      refine hcop ![x0, x1, x2] fun i ↦ ?_
      fin_cases i <;> simp [hx0, hx1, hx2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hne
      have h1 : T ![0, 0, 0, 1] = -1 := (hpm _).resolve_left hne
      have hv := htest 4 3 2 (by norm_num) (by norm_num) (by norm_num)
      rw [IsSymmetric.homogForm_four_three hT ![4, 3, 2], hiiii 0, hiiii 1, hiiii 2,
        hiijj 0 1 (by decide), hiijj 0 2 (by decide), hiijj 1 2 (by decide),
        h1, h1123, h1223, h1233] at hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv
      linarith [(hbnd ![0, 0, 0, 2]).2, (hbnd ![0, 1, 1, 1]).2,
        (hbnd ![0, 2, 2, 2]).2, (hbnd ![1, 1, 1, 2]).2, (hbnd ![1, 2, 2, 2]).2]
    · by_contra hne
      have h1 : T ![0, 0, 0, 2] = -1 := (hpm _).resolve_left hne
      have hv := htest 4 2 3 (by norm_num) (by norm_num) (by norm_num)
      rw [IsSymmetric.homogForm_four_three hT ![4, 2, 3], hiiii 0, hiiii 1, hiiii 2,
        hiijj 0 1 (by decide), hiijj 0 2 (by decide), hiijj 1 2 (by decide),
        h1, h1123, h1223, h1233] at hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv
      linarith [(hbnd ![0, 0, 0, 1]).2, (hbnd ![0, 1, 1, 1]).2,
        (hbnd ![0, 2, 2, 2]).2, (hbnd ![1, 1, 1, 2]).2, (hbnd ![1, 2, 2, 2]).2]
    · by_contra hne
      have h1 : T ![0, 1, 1, 1] = -1 := (hpm _).resolve_left hne
      have hv := htest 3 4 2 (by norm_num) (by norm_num) (by norm_num)
      rw [IsSymmetric.homogForm_four_three hT ![3, 4, 2], hiiii 0, hiiii 1, hiiii 2,
        hiijj 0 1 (by decide), hiijj 0 2 (by decide), hiijj 1 2 (by decide),
        h1, h1123, h1223, h1233] at hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv
      linarith [(hbnd ![0, 0, 0, 1]).2, (hbnd ![0, 0, 0, 2]).2,
        (hbnd ![0, 2, 2, 2]).2, (hbnd ![1, 1, 1, 2]).2, (hbnd ![1, 2, 2, 2]).2]
    · by_contra hne
      have h1 : T ![0, 2, 2, 2] = -1 := (hpm _).resolve_left hne
      have hv := htest 3 2 4 (by norm_num) (by norm_num) (by norm_num)
      rw [IsSymmetric.homogForm_four_three hT ![3, 2, 4], hiiii 0, hiiii 1, hiiii 2,
        hiijj 0 1 (by decide), hiijj 0 2 (by decide), hiijj 1 2 (by decide),
        h1, h1123, h1223, h1233] at hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv
      linarith [(hbnd ![0, 0, 0, 1]).2, (hbnd ![0, 0, 0, 2]).2,
        (hbnd ![0, 1, 1, 1]).2, (hbnd ![1, 1, 1, 2]).2, (hbnd ![1, 2, 2, 2]).2]
    · by_contra hne
      have h1 : T ![1, 1, 1, 2] = -1 := (hpm _).resolve_left hne
      have hv := htest 2 4 3 (by norm_num) (by norm_num) (by norm_num)
      rw [IsSymmetric.homogForm_four_three hT ![2, 4, 3], hiiii 0, hiiii 1, hiiii 2,
        hiijj 0 1 (by decide), hiijj 0 2 (by decide), hiijj 1 2 (by decide),
        h1, h1123, h1223, h1233] at hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv
      linarith [(hbnd ![0, 0, 0, 1]).2, (hbnd ![0, 0, 0, 2]).2,
        (hbnd ![0, 1, 1, 1]).2, (hbnd ![0, 2, 2, 2]).2, (hbnd ![1, 2, 2, 2]).2]
    · by_contra hne
      have h1 : T ![1, 2, 2, 2] = -1 := (hpm _).resolve_left hne
      have hv := htest 2 3 4 (by norm_num) (by norm_num) (by norm_num)
      rw [IsSymmetric.homogForm_four_three hT ![2, 3, 4], hiiii 0, hiiii 1, hiiii 2,
        hiijj 0 1 (by decide), hiijj 0 2 (by decide), hiijj 1 2 (by decide),
        h1, h1123, h1223, h1233] at hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv
      linarith [(hbnd ![0, 0, 0, 1]).2, (hbnd ![0, 0, 0, 2]).2,
        (hbnd ![0, 1, 1, 1]).2, (hbnd ![0, 2, 2, 2]).2, (hbnd ![1, 1, 1, 2]).2]
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ x hx
    have heq : T.homogForm x = polyD (x 0) (x 1) (x 2) := by
      rw [IsSymmetric.homogForm_four_three hT x, polyD_expanded, hiiii 0, hiiii 1, hiiii 2,
        hiijj 0 1 (by decide), hiijj 0 2 (by decide), hiijj 1 2 (by decide),
        h1, h2, h3, h4, h5, h6, h1123, h1223, h1233]
      ring
    rw [heq]
    exact polyD_nonneg (hx 0) (hx 1) (hx 2)

/-! ### Index-Permutation Invariance and Full Permuted Criteria (Theorems 3.7 and 3.8) -/

private def permTensor4D3 (σ : Equiv.Perm (Fin 3)) (T : CubicTensor 4 3 ℝ) : CubicTensor 4 3 ℝ :=
  fun idx ↦ T (σ ∘ idx)

private lemma isSymmetric_permTensor4D3 (σ : Equiv.Perm (Fin 3)) {T : CubicTensor 4 3 ℝ}
    (hT : T.IsSymmetric) : (permTensor4D3 σ T).IsSymmetric := by
  intro π idx
  exact hT π (σ ∘ idx)

private lemma homogForm_permTensor4D3 (σ : Equiv.Perm (Fin 3)) (T : CubicTensor 4 3 ℝ)
    (x : Fin 3 → ℝ) :
    (permTensor4D3 σ T).homogForm x = T.homogForm (x ∘ σ.symm) := by
  simp only [CubicTensor.homogForm_def, permTensor4D3]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ σ) _ _ fun idx ↦ ?_
  have hfn : (Equiv.piCongrRight (fun _ : Fin 4 ↦ σ) idx) = σ ∘ idx := rfl
  rw [hfn]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp

private lemma isCopositive_permTensor4D3_iff (σ : Equiv.Perm (Fin 3)) (T : CubicTensor 4 3 ℝ) :
    (permTensor4D3 σ T).IsCopositive ↔ T.IsCopositive := by
  constructor
  · intro hcop x hx
    have h := hcop (x ∘ σ) fun i ↦ hx (σ i)
    rw [homogForm_permTensor4D3] at h
    simpa [Function.comp_def] using h
  · intro hcop x hx
    rw [homogForm_permTensor4D3]
    exact hcop (x ∘ σ.symm) fun i ↦ hx (σ.symm i)

private lemma permTensor4D3_apply_vec (σ : Equiv.Perm (Fin 3)) (T : CubicTensor 4 3 ℝ)
    (a b c d : Fin 3) :
    permTensor4D3 σ T ![a, b, c, d] = T ![σ a, σ b, σ c, σ d] := by
  have hfn : (σ ∘ ![a, b, c, d]) = ![σ a, σ b, σ c, σ d] := by
    funext k; fin_cases k <;> rfl
  simp only [permTensor4D3, hfn]

private lemma symm4_eq_of_perm {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    {u v : Fin 4 → Fin 3} (π : Equiv.Perm (Fin 4)) (h : u = v ∘ π) : T u = T v := by
  rw [h, hT π v]

private lemma permTensor4D3_entry {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (σ : Equiv.Perm (Fin 3)) (π : Equiv.Perm (Fin 4)) {a b c d a' b' c' d' : Fin 3}
    (h : ![σ a, σ b, σ c, σ d] = ![a', b', c', d'] ∘ π) :
    permTensor4D3 σ T ![a, b, c, d] = T ![a', b', c', d'] := by
  rw [permTensor4D3_apply_vec]
  exact symm4_eq_of_perm hT π h

private lemma permTensor4D3_habs (σ : Equiv.Perm (Fin 3)) {T : CubicTensor 4 3 ℝ}
    (habs : ∀ idx : Fin 4 → Fin 3, |T idx| = 1) :
    ∀ idx : Fin 4 → Fin 3, |permTensor4D3 σ T idx| = 1 :=
  fun idx ↦ habs (σ ∘ idx)

private lemma permTensor4D3_hiiii (σ : Equiv.Perm (Fin 3)) {T : CubicTensor 4 3 ℝ}
    (hiiii : ∀ i : Fin 3, T ![i, i, i, i] = 1) :
    ∀ i : Fin 3, permTensor4D3 σ T ![i, i, i, i] = 1 := by
  intro i; rw [permTensor4D3_apply_vec]; exact hiiii (σ i)

private lemma permTensor4D3_hiijj (σ : Equiv.Perm (Fin 3)) {T : CubicTensor 4 3 ℝ}
    (hiijj : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1) :
    ∀ i j : Fin 3, i ≠ j → permTensor4D3 σ T ![i, i, j, j] = 1 := by
  intro i j hij; rw [permTensor4D3_apply_vec]; exact hiijj (σ i) (σ j) (σ.injective.ne hij)

private lemma permTensor4D3_hiiii_ge (σ : Equiv.Perm (Fin 3)) {T : CubicTensor 4 3 ℝ}
    (hiiii : ∀ i : Fin 3, 1 ≤ T ![i, i, i, i]) :
    ∀ i : Fin 3, 1 ≤ permTensor4D3 σ T ![i, i, i, i] := by
  intro i; rw [permTensor4D3_apply_vec]; exact hiiii (σ i)

private lemma permTensor4D3_hiijj_ge (σ : Equiv.Perm (Fin 3)) {T : CubicTensor 4 3 ℝ}
    (hiijj : ∀ i j : Fin 3, i ≠ j → 1 ≤ T ![i, i, j, j]) :
    ∀ i j : Fin 3, i ≠ j → 1 ≤ permTensor4D3 σ T ![i, i, j, j] := by
  intro i j hij; rw [permTensor4D3_apply_vec]; exact hiijj (σ i) (σ j) (σ.injective.ne hij)

private lemma swap01_entries {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) :
    let T' := permTensor4D3 (Equiv.swap (0 : Fin 3) 1) T
    T' ![0, 0, 0, 1] = T ![0, 1, 1, 1] ∧ T' ![0, 0, 0, 2] = T ![1, 1, 1, 2] ∧
    T' ![0, 1, 1, 1] = T ![0, 0, 0, 1] ∧ T' ![0, 2, 2, 2] = T ![1, 2, 2, 2] ∧
    T' ![1, 1, 1, 2] = T ![0, 0, 0, 2] ∧ T' ![1, 2, 2, 2] = T ![0, 2, 2, 2] ∧
    T' ![0, 0, 1, 2] = T ![0, 1, 1, 2] ∧ T' ![0, 1, 1, 2] = T ![0, 0, 1, 2] ∧
    T' ![0, 1, 2, 2] = T ![0, 1, 2, 2] :=
  ⟨permTensor4D3_entry hT _ (Equiv.swap 0 3) (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ 1 (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ (Equiv.swap 0 3) (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ 1 (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ 1 (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ 1 (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ (Equiv.swap 0 2) (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ (Equiv.swap 0 2) (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ (Equiv.swap 0 1) (by funext k; fin_cases k <;> rfl)⟩

private lemma swap02_entries {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) :
    let T' := permTensor4D3 (Equiv.swap (0 : Fin 3) 2) T
    T' ![0, 0, 0, 1] = T ![1, 2, 2, 2] ∧ T' ![0, 0, 0, 2] = T ![0, 2, 2, 2] ∧
    T' ![0, 1, 1, 1] = T ![1, 1, 1, 2] ∧ T' ![0, 2, 2, 2] = T ![0, 0, 0, 2] ∧
    T' ![1, 1, 1, 2] = T ![0, 1, 1, 1] ∧ T' ![1, 2, 2, 2] = T ![0, 0, 0, 1] ∧
    T' ![0, 0, 1, 2] = T ![0, 1, 2, 2] ∧ T' ![0, 1, 1, 2] = T ![0, 1, 1, 2] ∧
    T' ![0, 1, 2, 2] = T ![0, 0, 1, 2] :=
  ⟨permTensor4D3_entry hT _ (Equiv.swap 0 3) (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ (Equiv.swap 0 3) (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ (Equiv.swap 0 3) (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ (Equiv.swap 0 3) (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ (Equiv.swap 0 3) (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ (Equiv.swap 0 3) (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ (Equiv.swap 0 3 * Equiv.swap 1 2) (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ (Equiv.swap 0 3) (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ (Equiv.swap 0 3 * Equiv.swap 1 2) (by funext k; fin_cases k <;> rfl)⟩

private lemma swap12_entries {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) :
    let T' := permTensor4D3 (Equiv.swap (1 : Fin 3) 2) T
    T' ![0, 0, 0, 1] = T ![0, 0, 0, 2] ∧ T' ![0, 0, 0, 2] = T ![0, 0, 0, 1] ∧
    T' ![0, 1, 1, 1] = T ![0, 2, 2, 2] ∧ T' ![0, 2, 2, 2] = T ![0, 1, 1, 1] ∧
    T' ![1, 1, 1, 2] = T ![1, 2, 2, 2] ∧ T' ![1, 2, 2, 2] = T ![1, 1, 1, 2] ∧
    T' ![0, 0, 1, 2] = T ![0, 0, 1, 2] ∧ T' ![0, 1, 1, 2] = T ![0, 1, 2, 2] ∧
    T' ![0, 1, 2, 2] = T ![0, 1, 1, 2] :=
  ⟨permTensor4D3_entry hT _ 1 (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ 1 (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ 1 (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ 1 (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ (Equiv.swap 0 3) (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ (Equiv.swap 0 3) (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ (Equiv.swap 2 3) (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ (Equiv.swap 1 3) (by funext k; fin_cases k <;> rfl),
   permTensor4D3_entry hT _ (Equiv.swap 1 3) (by funext k; fin_cases k <;> rfl)⟩

/-- **Theorem 3.7 Case (1b) Sufficiency** (`t₁₂₂₃ ≥ -1`, `t₁₁₂₃, t₁₂₃₃ ≥ 1`). -/
theorem thm37_case1b_isCopositive {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hiiii : ∀ i : Fin 3, 1 ≤ T ![i, i, i, i])
    (hiijj : ∀ i j : Fin 3, i ≠ j → 1 ≤ T ![i, i, j, j])
    (h0001 : -1 ≤ T ![0, 0, 0, 1]) (h0002 : -1 ≤ T ![0, 0, 0, 2])
    (h0222 : -1 ≤ T ![0, 2, 2, 2]) (h1222 : -1 ≤ T ![1, 2, 2, 2])
    (h1123 : 1 ≤ T ![0, 0, 1, 2]) (h1223 : -1 ≤ T ![0, 1, 1, 2]) (h1233 : 1 ≤ T ![0, 1, 2, 2])
    (hcond : (1 ≤ T ![0, 1, 1, 1] ∧ -1 ≤ T ![1, 1, 1, 2]) ∨
      (-1 ≤ T ![0, 1, 1, 1] ∧ 1 ≤ T ![1, 1, 1, 2])) :
    T.IsCopositive := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  rw [← isCopositive_permTensor4D3_iff σ T]
  obtain ⟨e0001, e0002, e0111, e0222, e1112, e1222, e1123, e1223, e1233⟩ := swap01_entries hT
  refine thm37_case1a_isCopositive (isSymmetric_permTensor4D3 σ hT)
    (permTensor4D3_hiiii_ge σ hiiii) (permTensor4D3_hiijj_ge σ hiijj)
    (by rw [e0111]; exact h0001) (by rw [e0222]; exact h1222)
    (by rw [e1112]; exact h0002) (by rw [e1222]; exact h0222)
    (by rw [e1123]; exact h1223) (by rw [e1223]; exact h1123) (by rw [e1233]; exact h1233) ?_
  rw [e0001, e0002]; exact hcond

/-- **Theorem 3.7 Case (1c) Sufficiency** (`t₁₂₃₃ ≥ -1`, `t₁₁₂₃, t₁₂₂₃ ≥ 1`). -/
theorem thm37_case1c_isCopositive {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hiiii : ∀ i : Fin 3, 1 ≤ T ![i, i, i, i])
    (hiijj : ∀ i j : Fin 3, i ≠ j → 1 ≤ T ![i, i, j, j])
    (h0001 : -1 ≤ T ![0, 0, 0, 1]) (h0002 : -1 ≤ T ![0, 0, 0, 2])
    (h0111 : -1 ≤ T ![0, 1, 1, 1]) (h1112 : -1 ≤ T ![1, 1, 1, 2])
    (h1123 : 1 ≤ T ![0, 0, 1, 2]) (h1223 : 1 ≤ T ![0, 1, 1, 2]) (h1233 : -1 ≤ T ![0, 1, 2, 2])
    (hcond : (1 ≤ T ![0, 2, 2, 2] ∧ -1 ≤ T ![1, 2, 2, 2]) ∨
      (-1 ≤ T ![0, 2, 2, 2] ∧ 1 ≤ T ![1, 2, 2, 2])) :
    T.IsCopositive := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  rw [← isCopositive_permTensor4D3_iff σ T]
  obtain ⟨e0001, e0002, e0111, e0222, e1112, e1222, e1123, e1223, e1233⟩ := swap02_entries hT
  refine thm37_case1a_isCopositive (isSymmetric_permTensor4D3 σ hT)
    (permTensor4D3_hiiii_ge σ hiiii) (permTensor4D3_hiijj_ge σ hiijj)
    (by rw [e0111]; exact h1112) (by rw [e0222]; exact h0002)
    (by rw [e1112]; exact h0111) (by rw [e1222]; exact h0001)
    (by rw [e1123]; exact h1233) (by rw [e1223]; exact h1223) (by rw [e1233]; exact h1123) ?_
  rw [e0001, e0002]
  exact hcond.symm.imp (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)

/-- **Theorem 3.7 Case (1b) Equivalence** (`t₁₁₂₃ = 1, t₁₂₂₃ = -1, t₁₂₃₃ = 1`). -/
theorem thm37_case1b_iff {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (habs : ∀ idx : Fin 4 → Fin 3, |T idx| = 1)
    (hiiii : ∀ i : Fin 3, T ![i, i, i, i] = 1)
    (hiijj : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1)
    (h1123 : T ![0, 0, 1, 2] = 1)
    (h1223 : T ![0, 1, 1, 2] = -1)
    (h1233 : T ![0, 1, 2, 2] = 1) :
    T.IsCopositive ↔ T ![0, 1, 1, 1] = 1 ∨ T ![1, 1, 1, 2] = 1 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  rw [← isCopositive_permTensor4D3_iff σ T]
  obtain ⟨e0001, e0002, _, _, _, _, e1123, e1223, e1233⟩ := swap01_entries hT
  rw [thm37_case1_iff (isSymmetric_permTensor4D3 σ hT) (permTensor4D3_habs σ habs)
    (permTensor4D3_hiiii σ hiiii) (permTensor4D3_hiijj σ hiijj)
    (by rw [e1123]; exact h1223) (by rw [e1223]; exact h1123) (by rw [e1233]; exact h1233),
    e0001, e0002]

/-- **Theorem 3.7 Case (1c) Equivalence** (`t₁₁₂₃ = 1, t₁₂₂₃ = 1, t₁₂₃₃ = -1`). -/
theorem thm37_case1c_iff {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (habs : ∀ idx : Fin 4 → Fin 3, |T idx| = 1)
    (hiiii : ∀ i : Fin 3, T ![i, i, i, i] = 1)
    (hiijj : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1)
    (h1123 : T ![0, 0, 1, 2] = 1)
    (h1223 : T ![0, 1, 1, 2] = 1)
    (h1233 : T ![0, 1, 2, 2] = -1) :
    T.IsCopositive ↔ T ![0, 2, 2, 2] = 1 ∨ T ![1, 2, 2, 2] = 1 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  rw [← isCopositive_permTensor4D3_iff σ T]
  obtain ⟨e0001, e0002, _, _, _, _, e1123, e1223, e1233⟩ := swap02_entries hT
  rw [thm37_case1_iff (isSymmetric_permTensor4D3 σ hT) (permTensor4D3_habs σ habs)
    (permTensor4D3_hiiii σ hiiii) (permTensor4D3_hiijj σ hiijj)
    (by rw [e1123]; exact h1233) (by rw [e1223]; exact h1223) (by rw [e1233]; exact h1123),
    e0001, e0002, or_comm]

/-- **Theorem 3.7 Case (2b) Sufficiency** (`t₁₁₂₃ ≥ -1, t₁₂₂₃ ≥ 1, t₁₂₃₃ ≥ -1`). -/
theorem thm37_case2b_isCopositive {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hiiii : ∀ i : Fin 3, 1 ≤ T ![i, i, i, i])
    (hiijj : ∀ i j : Fin 3, i ≠ j → 1 ≤ T ![i, i, j, j])
    (h0001 : -1 ≤ T ![0, 0, 0, 1]) (h0002 : -1 ≤ T ![0, 0, 0, 2])
    (h0111 : -1 ≤ T ![0, 1, 1, 1]) (h0222 : -1 ≤ T ![0, 2, 2, 2])
    (h1112 : -1 ≤ T ![1, 1, 1, 2]) (h1222 : -1 ≤ T ![1, 2, 2, 2])
    (h1123 : -1 ≤ T ![0, 0, 1, 2]) (h1223 : 1 ≤ T ![0, 1, 1, 2]) (h1233 : -1 ≤ T ![0, 1, 2, 2])
    (hrow1 : 1 ≤ T ![0, 0, 0, 1] ∨ 1 ≤ T ![0, 0, 0, 2])
    (hrow3 : 1 ≤ T ![0, 2, 2, 2] ∨ 1 ≤ T ![1, 2, 2, 2])
    (hpair : 1 ≤ T ![0, 0, 0, 2] ∨ 1 ≤ T ![0, 2, 2, 2]) :
    T.IsCopositive := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  rw [← isCopositive_permTensor4D3_iff σ T]
  obtain ⟨e0001, e0002, e0111, e0222, e1112, e1222, e1123, e1223, e1233⟩ := swap12_entries hT
  refine thm37_case2_isCopositive (isSymmetric_permTensor4D3 σ hT)
    (permTensor4D3_hiiii_ge σ hiiii) (permTensor4D3_hiijj_ge σ hiijj)
    (by rw [e0001]; exact h0002) (by rw [e0002]; exact h0001)
    (by rw [e0111]; exact h0222) (by rw [e0222]; exact h0111)
    (by rw [e1112]; exact h1222) (by rw [e1222]; exact h1112)
    (by rw [e1123]; exact h1123) (by rw [e1223]; exact h1233) (by rw [e1233]; exact h1223)
    (by rw [e0001, e0002]; exact hrow1.symm) (by rw [e0111, e1112]; exact hrow3)
    (by rw [e0001, e0111]; exact hpair)

/-- **Theorem 3.7 Case (2c) Sufficiency** (`t₁₁₂₃ ≥ 1, t₁₂₂₃ ≥ -1, t₁₂₃₃ ≥ -1`). -/
theorem thm37_case2c_isCopositive {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hiiii : ∀ i : Fin 3, 1 ≤ T ![i, i, i, i])
    (hiijj : ∀ i j : Fin 3, i ≠ j → 1 ≤ T ![i, i, j, j])
    (h0001 : -1 ≤ T ![0, 0, 0, 1]) (h0002 : -1 ≤ T ![0, 0, 0, 2])
    (h0111 : -1 ≤ T ![0, 1, 1, 1]) (h0222 : -1 ≤ T ![0, 2, 2, 2])
    (h1112 : -1 ≤ T ![1, 1, 1, 2]) (h1222 : -1 ≤ T ![1, 2, 2, 2])
    (h1123 : 1 ≤ T ![0, 0, 1, 2]) (h1223 : -1 ≤ T ![0, 1, 1, 2]) (h1233 : -1 ≤ T ![0, 1, 2, 2])
    (hrow2 : 1 ≤ T ![0, 1, 1, 1] ∨ 1 ≤ T ![1, 1, 1, 2])
    (hrow3 : 1 ≤ T ![0, 2, 2, 2] ∨ 1 ≤ T ![1, 2, 2, 2])
    (hpair : 1 ≤ T ![1, 1, 1, 2] ∨ 1 ≤ T ![1, 2, 2, 2]) :
    T.IsCopositive := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  rw [← isCopositive_permTensor4D3_iff σ T]
  obtain ⟨e0001, e0002, e0111, e0222, e1112, e1222, e1123, e1223, e1233⟩ := swap02_entries hT
  refine thm37_case2_isCopositive (isSymmetric_permTensor4D3 σ hT)
    (permTensor4D3_hiiii_ge σ hiiii) (permTensor4D3_hiijj_ge σ hiijj)
    (by rw [e0001]; exact h1222) (by rw [e0002]; exact h0222)
    (by rw [e0111]; exact h1112) (by rw [e0222]; exact h0002)
    (by rw [e1112]; exact h0111) (by rw [e1222]; exact h0001)
    (by rw [e1123]; exact h1233) (by rw [e1223]; exact h1223) (by rw [e1233]; exact h1123)
    (by rw [e0001, e0002]; exact hrow3.symm) (by rw [e0111, e1112]; exact hrow2.symm)
    (by rw [e0001, e0111]; exact hpair.symm)

/-- **Theorem 3.7 Case (2b) Sharp Equivalence** (`t₁₁₂₃ = -1, t₁₂₂₃ = 1, t₁₂₃₃ = -1`). -/
theorem thm37_case2b_iff_repaired {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (habs : ∀ idx : Fin 4 → Fin 3, |T idx| = 1)
    (hiiii : ∀ i : Fin 3, T ![i, i, i, i] = 1)
    (hiijj : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1)
    (h1123 : T ![0, 0, 1, 2] = -1)
    (h1223 : T ![0, 1, 1, 2] = 1)
    (h1233 : T ![0, 1, 2, 2] = -1) :
    T.IsCopositive ↔
      (T ![0, 0, 0, 1] = 1 ∨ T ![0, 0, 0, 2] = 1) ∧
      (T ![0, 2, 2, 2] = 1 ∨ T ![1, 2, 2, 2] = 1) ∧
      (T ![0, 0, 0, 2] = 1 ∨ T ![0, 2, 2, 2] = 1) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  rw [← isCopositive_permTensor4D3_iff σ T]
  obtain ⟨e0001, e0002, e0111, _, e1112, _, e1123, e1223, e1233⟩ := swap12_entries hT
  rw [thm37_case2_iff_repaired (isSymmetric_permTensor4D3 σ hT) (permTensor4D3_habs σ habs)
    (permTensor4D3_hiiii σ hiiii) (permTensor4D3_hiijj σ hiijj)
    (by rw [e1123]; exact h1123) (by rw [e1223]; exact h1233) (by rw [e1233]; exact h1223),
    e0001, e0002, e0111, e1112, or_comm (a := T ![0, 0, 0, 2] = 1)]

/-- **Theorem 3.7 Case (2c) Sharp Equivalence** (`t₁₁₂₃ = 1, t₁₂₂₃ = -1, t₁₂₃₃ = -1`). -/
theorem thm37_case2c_iff_repaired {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (habs : ∀ idx : Fin 4 → Fin 3, |T idx| = 1)
    (hiiii : ∀ i : Fin 3, T ![i, i, i, i] = 1)
    (hiijj : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1)
    (h1123 : T ![0, 0, 1, 2] = 1)
    (h1223 : T ![0, 1, 1, 2] = -1)
    (h1233 : T ![0, 1, 2, 2] = -1) :
    T.IsCopositive ↔
      (T ![0, 1, 1, 1] = 1 ∨ T ![1, 1, 1, 2] = 1) ∧
      (T ![0, 2, 2, 2] = 1 ∨ T ![1, 2, 2, 2] = 1) ∧
      (T ![1, 1, 1, 2] = 1 ∨ T ![1, 2, 2, 2] = 1) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  rw [← isCopositive_permTensor4D3_iff σ T]
  obtain ⟨e0001, e0002, e0111, _, e1112, _, e1123, e1223, e1233⟩ := swap02_entries hT
  rw [thm37_case2_iff_repaired (isSymmetric_permTensor4D3 σ hT) (permTensor4D3_habs σ habs)
    (permTensor4D3_hiiii σ hiiii) (permTensor4D3_hiijj σ hiijj)
    (by rw [e1123]; exact h1233) (by rw [e1223]; exact h1223) (by rw [e1233]; exact h1123),
    e0001, e0002, e0111, e1112]
  tauto

/-- **Theorem 3.8 Sharp Repaired Necessary and Sufficient Characterization (`\label{thm:38}`,
`main.tex:541-547`, `README.md#formalization-notes`)**:
For any 4th-order 3-dimensional symmetric `±1` tensor `T` with `t_{iiii} = t_{iijj} = 1`, `T` is
copositive if and only if one of the four repaired classification branches holds across all eight
sign patterns of `(t₁₁₂₃, t₁₂₂₃, t₁₂₃₃)`. -/
theorem thm38_iff_repaired {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (habs : ∀ idx : Fin 4 → Fin 3, |T idx| = 1)
    (hiiii : ∀ i : Fin 3, T ![i, i, i, i] = 1)
    (hiijj : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1) :
    T.IsCopositive ↔
      (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1 ∧
        (T ![0, 0, 0, 1] = 1 ∨ T ![0, 0, 0, 2] = 1)) ∨
      (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1 ∧
        (T ![0, 1, 1, 1] = 1 ∨ T ![1, 1, 1, 2] = 1)) ∨
      (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1 ∧
        (T ![0, 2, 2, 2] = 1 ∨ T ![1, 2, 2, 2] = 1)) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1 ∧
        (T ![0, 0, 0, 1] = 1 ∨ T ![0, 0, 0, 2] = 1) ∧
        (T ![0, 1, 1, 1] = 1 ∨ T ![1, 1, 1, 2] = 1) ∧
        (T ![0, 0, 0, 1] = 1 ∨ T ![0, 1, 1, 1] = 1)) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1 ∧
        (T ![0, 0, 0, 1] = 1 ∨ T ![0, 0, 0, 2] = 1) ∧
        (T ![0, 2, 2, 2] = 1 ∨ T ![1, 2, 2, 2] = 1) ∧
        (T ![0, 0, 0, 2] = 1 ∨ T ![0, 2, 2, 2] = 1)) ∨
      (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1 ∧
        (T ![0, 1, 1, 1] = 1 ∨ T ![1, 1, 1, 2] = 1) ∧
        (T ![0, 2, 2, 2] = 1 ∨ T ![1, 2, 2, 2] = 1) ∧
        (T ![1, 1, 1, 2] = 1 ∨ T ![1, 2, 2, 2] = 1)) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1 ∧
        T ![0, 0, 0, 1] = 1 ∧ T ![0, 0, 0, 2] = 1 ∧ T ![0, 1, 1, 1] = 1 ∧
        T ![0, 2, 2, 2] = 1 ∧ T ![1, 1, 1, 2] = 1 ∧ T ![1, 2, 2, 2] = 1) := by
  have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
  have hne2 : (1 : ℝ) ≠ -1 := by norm_num
  have hpm (idx : Fin 4 → Fin 3) : T idx = 1 ∨ T idx = -1 := eq_or_eq_neg_of_abs_eq (habs idx)
  rcases hpm ![0, 0, 1, 2] with h1 | h1 <;>
    rcases hpm ![0, 1, 1, 2] with h2 | h2 <;>
    rcases hpm ![0, 1, 2, 2] with h3 | h3
  · exact iff_of_true (thm35_isCopositive hT habs hiiii hiijj h1 h2 h3) (Or.inl ⟨h1, h2, h3⟩)
  · rw [thm37_case1c_iff hT habs hiiii hiijj h1 h2 h3]
    simp [h1, h2, h3, hne1, hne2]
  · rw [thm37_case1b_iff hT habs hiiii hiijj h1 h2 h3]
    simp [h1, h2, h3, hne1, hne2]
  · rw [thm37_case2c_iff_repaired hT habs hiiii hiijj h1 h2 h3]
    simp [h1, h2, h3, hne1, hne2]
  · rw [thm37_case1_iff hT habs hiiii hiijj h1 h2 h3]
    simp [h1, h2, h3, hne1, hne2]
  · rw [thm37_case2b_iff_repaired hT habs hiiii hiijj h1 h2 h3]
    simp [h1, h2, h3, hne1, hne2]
  · rw [thm37_case2_iff_repaired hT habs hiiii hiijj h1 h2 h3]
    simp [h1, h2, h3, hne1, hne2]
  · rw [thm37_case3_iff hT habs hiiii hiijj h1 h2 h3]
    simp [h1, h2, h3, hne1]

/-- **Theorem 3.8 (`\label{thm:38}`, `main.tex:541-547`, combined sufficiency across the four
canonical sign patterns of `{t₁₁₂₃, t₁₂₂₃, t₁₂₃₃}`)**:
Combines Theorem 3.5 and Theorem 3.7 (Cases 1, 2, 3) into a unified copositivity theorem for
4th-order 3-dimensional symmetric `±1` tensors with `t_{iiii} = t_{iijj} = 1`. -/
theorem thm38_isCopositive {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (habs : ∀ idx : Fin 4 → Fin 3, |T idx| = 1)
    (hiiii : ∀ i : Fin 3, T ![i, i, i, i] = 1)
    (hiijj : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 1)
    (hcases :
      (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1 ∧
        (T ![0, 0, 0, 1] = 1 ∨ T ![0, 0, 0, 2] = 1)) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1 ∧
        (T ![0, 0, 0, 1] = 1 ∨ T ![0, 0, 0, 2] = 1) ∧
        (T ![0, 1, 1, 1] = 1 ∨ T ![1, 1, 1, 2] = 1) ∧
        (T ![0, 0, 0, 1] = 1 ∨ T ![0, 1, 1, 1] = 1)) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1 ∧
        T ![0, 0, 0, 1] = 1 ∧ T ![0, 0, 0, 2] = 1 ∧ T ![0, 1, 1, 1] = 1 ∧
        T ![0, 2, 2, 2] = 1 ∧ T ![1, 1, 1, 2] = 1 ∧ T ![1, 2, 2, 2] = 1)) :
    T.IsCopositive := by
  rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · exact thm35_isCopositive hT habs hiiii hiijj h1 h2 h3
  · exact (thm37_case1_iff hT habs hiiii hiijj h1 h2 h3).mpr h4
  · exact (thm37_case2_iff_repaired hT habs hiiii hiijj h1 h2 h3).mpr ⟨h4, h5, h6⟩
  · exact (thm37_case3_iff hT habs hiiii hiijj h1 h2 h3).mpr ⟨h4, h5, h6, h7, h8, h9⟩

end Papers.arxiv_2312_01683
