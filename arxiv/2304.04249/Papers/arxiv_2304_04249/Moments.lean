module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin K Seshadri, "Convergent estimators
   of variance of a spatial mean in the presence of missing observations", arXiv:2304.04249 (v1),
   https://arxiv.org/abs/2304.04249v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04249.Defs
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Probability.Independence.Integration

/-!
# Moment Expansions and Second-Order Taylor Variance for Spatial Means

This module formalizes the exact second-order Taylor expectation and variance formulas, the
multinomial moment expansions for $S^l$, $R S^l$, and $R^2 S^l$, and the distinct-tuple index
sets for Ashwin K Seshadri, *"Convergent estimators of variance of a spatial mean in the presence
of missing observations"* (`arXiv:2304.04249v1`). The explicit Table 1 closed-form low-order
moments, Eq. (21), and discrepancy counterexamples live in
`Papers.arxiv_2304_04249.MomentsTable1` and `Papers.arxiv_2304_04249.MomentsErrata`.

## Main declarations

- **Second-order Taylor expectation and variance**:
  `integral_secondOrderTaylor_eq`, `variance_secondOrderTaylor_eq`, and
  `variance_secondOrderTaylor_sub_paperEq15Formula`.
- **Multinomial moment expansions**:
  `integrable_weightedNumerator`, `integral_prod_indicator_pow`,
  `integral_weightedDenominator_pow_eq_multinomial`,
  `integral_weightedDenominator_pow_eq_multinomial_alpha`,
  `integral_weightedNumerator_mul_pow_eq_multinomial`,
  `integral_weightedNumerator_mul_pow_eq_multinomial_alpha`,
  `integral_weightedNumerator_sq_mul_pow_eq_multinomial`, and
  `integral_weightedNumerator_sq_mul_pow_eq_multinomial_alpha`.
- **Distinct-tuple index sets**:
  `distinctTriples`, `card_distinctTriples`, `distinctQuadruples`, and
  `card_distinctQuadruples`.

## Source correspondence

- `manuscript_arXiv.tex` (`arXiv:2304.04249v1`):
  - Section 2.2, Eqs. (14) and (15) (lines 298–316):
    `integral_secondOrderTaylor_eq`, `variance_secondOrderTaylor_eq`,
    `variance_secondOrderTaylor_sub_paperEq15Formula`.
  - Section 2.3, Eqs. (18) and (20) (lines 331–363):
    `integral_weightedDenominator_pow_eq_multinomial`,
    `integral_weightedDenominator_pow_eq_multinomial_alpha`,
    `integral_weightedNumerator_mul_pow_eq_multinomial`,
    `integral_weightedNumerator_mul_pow_eq_multinomial_alpha`,
    `integral_weightedNumerator_sq_mul_pow_eq_multinomial`,
    `integral_weightedNumerator_sq_mul_pow_eq_multinomial_alpha`.

## Formalization Notes

- Section 2.2, Eq. (15) (lines 307–311): omits the term
  $-2 \frac{\mathbf{E}R}{(\mathbf{E}S)^5} \mathbf{E}[(R - \mathbf{E}R)(S - \mathbf{E}S)^3]$ from
  the variance of the second-order Taylor approximation.
- Section 2.3, Eq. (20) (line 354) and Section 3.1, Eq. (34) (line 704):
  factors $\mathbf{E}[s_1^{l_1} \cdots s_N^{l_N} s_i]$ outside as
  $(\mathbf{E}s_1^{l_1} \cdots \mathbf{E}s_N^{l_N})\mathbf{E}s_i$, whereas the prose immediately
  below (`lines 356–361`) uses the merged expectation $\alpha^m$.
-/

public section

namespace Papers.arxiv_2304_04249

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset unitInterval

/-! ### Section 2.2: Second-order Taylor expectation and variance -/

section SecondOrderTaylorMoments

private lemma memLp_pow_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → ℝ} (hS : MemLp S ∞ μ) (n : ℕ) :
    MemLp (fun ω ↦ S ω ^ n) ∞ μ := by
  induction n with
  | zero =>
    simpa only [pow_zero] using memLp_const (1 : ℝ)
  | succ n ih =>
    simpa only [pow_succ'] using hS.fun_mul ih (hpqr := ⟨by simp⟩)

private lemma integrable_pow_mul_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {R S : Ω → ℝ} (hR : MemLp R 2 μ) (hS : MemLp S ∞ μ)
    {a : ℕ} (ha : a ≤ 2) (b : ℕ) :
    Integrable (fun ω ↦ R ω ^ a * S ω ^ b) μ := by
  have hSb : MemLp (fun ω ↦ S ω ^ b) ∞ μ := memLp_pow_top hS b
  have hRa : Integrable (fun ω ↦ R ω ^ a) μ := by
    interval_cases a
    · simpa only [pow_zero] using integrable_const (1 : ℝ)
    · simpa only [pow_one] using hR.integrable (by simp)
    · exact hR.integrable_sq
  exact hRa.mul_of_top_left hSb

private lemma memLp_secondOrderTaylor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {R S : Ω → ℝ} (hR : MemLp R 2 μ) (hS : MemLp S ∞ μ)
    (mR mS : ℝ) :
    MemLp (fun ω ↦ secondOrderTaylor mR mS (R ω) (S ω)) 2 μ := by
  have hS2 : MemLp S 2 μ := hS.mono_exponent le_top
  have hmR : MemLp (fun _ : Ω ↦ mR) 2 μ := memLp_const mR
  have hmS : MemLp (fun _ : Ω ↦ mS) ∞ μ := memLp_const mS
  have hmS2 : MemLp (fun _ : Ω ↦ mS) 2 μ := memLp_const mS
  have hR_sub : MemLp (fun ω ↦ R ω - mR) 2 μ := hR.sub hmR
  have hS_sub : MemLp (fun ω ↦ S ω - mS) ∞ μ := hS.sub hmS
  have hS_sub_sq : MemLp (fun ω ↦ (S ω - mS) ^ 2) ∞ μ := memLp_pow_top hS_sub 2
  have hS_sub_sq2 : MemLp (fun ω ↦ (S ω - mS) ^ 2) 2 μ := hS_sub_sq.mono_exponent le_top
  have hRS_mul : MemLp (fun ω ↦ (R ω - mR) * (S ω - mS)) 2 μ :=
    hR_sub.fun_mul hS_sub (hpqr := ⟨by simp⟩)
  have heq : (fun ω ↦ secondOrderTaylor mR mS (R ω) (S ω)) =
      fun ω ↦ mR / mS + (1 / mS) * (R ω - mR) - (mR / mS ^ 2) * (S ω - mS) +
        (mR / mS ^ 3) * (S ω - mS) ^ 2 - (1 / mS ^ 2) * ((R ω - mR) * (S ω - mS)) := by
    ext ω
    simp only [secondOrderTaylor_apply]
    ring
  rw [heq]
  exact (((((memLp_const (mR / mS)).add (hR_sub.const_mul (1 / mS))).sub
    ((hS2.sub hmS2).const_mul (mR / mS ^ 2))).add
      (hS_sub_sq2.const_mul (mR / mS ^ 3))).sub
        (hRS_mul.const_mul (1 / mS ^ 2)))

/-- Exact expectation of the second-order Taylor approximation `secondOrderTaylor` around
$(m_R, m_S) = (\mathbf{E}[R], \mathbf{E}[S])$. -/
theorem integral_secondOrderTaylor_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {R S : Ω → ℝ} (hR : MemLp R 2 μ) (hS : MemLp S ∞ μ)
    {mR mS : ℝ} (hmR : mR = ∫ ω, R ω ∂μ) (hmS : mS = ∫ ω, S ω ∂μ) (hmS_ne : mS ≠ 0) :
    ∫ ω, secondOrderTaylor mR mS (R ω) (S ω) ∂μ =
      mR / mS + (mR / mS ^ 3) * (∫ ω, S ω ^ 2 ∂μ) - (1 / mS ^ 2) * ∫ ω, R ω * S ω ∂μ := by
  have h1 : Integrable (fun _ : Ω ↦ mR / mS) μ := integrable_const _
  have hR1 : Integrable R μ := hR.integrable (by simp)
  have hS1 : Integrable S μ := (hS.mono_exponent (by simp : (1 : ℝ≥0∞) ≤ ∞)).integrable le_rfl
  have hS2 : Integrable (fun ω ↦ S ω ^ 2) μ := by
    simpa using integrable_pow_mul_pow hR hS (a := 0) (by norm_num) 2
  have hRS : Integrable (fun ω ↦ R ω * S ω) μ := by
    simpa using integrable_pow_mul_pow hR hS (a := 1) (by norm_num) 1
  have hpoly : (fun ω ↦ secondOrderTaylor mR mS (R ω) (S ω)) =
      fun ω ↦ mR / mS + (2 / mS) * R ω - (2 * mR / mS ^ 2) * S ω +
        (mR / mS ^ 3) * S ω ^ 2 - (1 / mS ^ 2) * (R ω * S ω) := by
    ext ω
    simp only [secondOrderTaylor_apply]
    field_simp [hmS_ne]
    ring
  have ha1 : Integrable (fun ω ↦ mR / mS + (2 / mS) * R ω) μ := h1.add (hR1.const_mul _)
  have ha2 : Integrable (fun ω ↦ mR / mS + (2 / mS) * R ω - (2 * mR / mS ^ 2) * S ω) μ :=
    ha1.sub (hS1.const_mul _)
  have ha3 : Integrable (fun ω ↦ mR / mS + (2 / mS) * R ω - (2 * mR / mS ^ 2) * S ω +
      (mR / mS ^ 3) * S ω ^ 2) μ := ha2.add (hS2.const_mul _)
  rw [hpoly, integral_sub ha3 (hRS.const_mul _), integral_add ha2 (hS2.const_mul _),
    integral_sub ha1 (hS1.const_mul _), integral_add h1 (hR1.const_mul _)]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul, ← hmR, ← hmS]
  field_simp [hmS_ne]
  ring

/-- Exact variance of the second-order Taylor approximation `secondOrderTaylor` in terms of
joint raw moments of $(R, S)$ up to order $4$. -/
theorem variance_secondOrderTaylor_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {R S : Ω → ℝ} (hR : MemLp R 2 μ) (hS : MemLp S ∞ μ)
    {mR mS : ℝ} (hmR : mR = ∫ ω, R ω ∂μ) (hmS : mS = ∫ ω, S ω ∂μ) (hmS_ne : mS ≠ 0) :
    variance (fun ω ↦ secondOrderTaylor mR mS (R ω) (S ω)) μ =
      secondOrderVarMomentFormula mR mS
        (∫ ω, R ω ^ 2 ∂μ) (∫ ω, S ω ^ 2 ∂μ) (∫ ω, R ω * S ω ∂μ)
        (∫ ω, R ω ^ 2 * S ω ∂μ) (∫ ω, R ω * S ω ^ 2 ∂μ) (∫ ω, S ω ^ 3 ∂μ)
        (∫ ω, R ω ^ 2 * S ω ^ 2 ∂μ) (∫ ω, R ω * S ω ^ 3 ∂μ) (∫ ω, S ω ^ 4 ∂μ) := by
  have hT : MemLp (fun ω ↦ secondOrderTaylor mR mS (R ω) (S ω)) 2 μ :=
    memLp_secondOrderTaylor hR hS mR mS
  rw [variance_eq_sub hT]
  change (∫ ω, secondOrderTaylor mR mS (R ω) (S ω) ^ 2 ∂μ) -
      (∫ ω, secondOrderTaylor mR mS (R ω) (S ω) ∂μ) ^ 2 = _
  rw [integral_secondOrderTaylor_eq hR hS hmR hmS hmS_ne]
  have h00 : Integrable (fun _ : Ω ↦ (mR / mS) ^ 2) μ := integrable_const _
  have h10 : Integrable R μ := hR.integrable (by simp)
  have h01 : Integrable S μ := (hS.mono_exponent (by simp : (1 : ℝ≥0∞) ≤ ∞)).integrable le_rfl
  have h20 : Integrable (fun ω ↦ R ω ^ 2) μ := by
    simpa using integrable_pow_mul_pow hR hS (a := 2) le_rfl 0
  have h02 : Integrable (fun ω ↦ S ω ^ 2) μ := by
    simpa using integrable_pow_mul_pow hR hS (a := 0) (by norm_num) 2
  have h11 : Integrable (fun ω ↦ R ω * S ω) μ := by
    simpa using integrable_pow_mul_pow hR hS (a := 1) (by norm_num) 1
  have h21 : Integrable (fun ω ↦ R ω ^ 2 * S ω) μ := by
    simpa using integrable_pow_mul_pow hR hS (a := 2) le_rfl 1
  have h12 : Integrable (fun ω ↦ R ω * S ω ^ 2) μ := by
    simpa using integrable_pow_mul_pow hR hS (a := 1) (by norm_num) 2
  have h03 : Integrable (fun ω ↦ S ω ^ 3) μ := by
    simpa using integrable_pow_mul_pow hR hS (a := 0) (by norm_num) 3
  have h22 : Integrable (fun ω ↦ R ω ^ 2 * S ω ^ 2) μ :=
    integrable_pow_mul_pow hR hS (a := 2) le_rfl 2
  have h13 : Integrable (fun ω ↦ R ω * S ω ^ 3) μ := by
    simpa using integrable_pow_mul_pow hR hS (a := 1) (by norm_num) 3
  have h04 : Integrable (fun ω ↦ S ω ^ 4) μ := by
    simpa using integrable_pow_mul_pow hR hS (a := 0) (by norm_num) 4
  have hsq : (fun ω ↦ secondOrderTaylor mR mS (R ω) (S ω) ^ 2) =
      fun ω ↦ (mR / mS) ^ 2
        + (4 * mR / mS ^ 2) * R ω
        + (-4 * mR ^ 2 / mS ^ 3) * S ω
        + (4 / mS ^ 2) * R ω ^ 2
        + (6 * mR ^ 2 / mS ^ 4) * S ω ^ 2
        + (-10 * mR / mS ^ 3) * (R ω * S ω)
        + (-4 / mS ^ 3) * (R ω ^ 2 * S ω)
        + (8 * mR / mS ^ 4) * (R ω * S ω ^ 2)
        + (-4 * mR ^ 2 / mS ^ 5) * S ω ^ 3
        + (1 / mS ^ 4) * (R ω ^ 2 * S ω ^ 2)
        + (-2 * mR / mS ^ 5) * (R ω * S ω ^ 3)
        + (mR ^ 2 / mS ^ 6) * S ω ^ 4 := by
    ext ω
    simp only [secondOrderTaylor_apply]
    field_simp [hmS_ne]
    ring
  have hs1 : Integrable (fun ω ↦ (mR / mS) ^ 2 + (4 * mR / mS ^ 2) * R ω) μ :=
    h00.add (h10.const_mul _)
  have hs2 : Integrable (fun ω ↦ (mR / mS) ^ 2 + (4 * mR / mS ^ 2) * R ω +
      (-4 * mR ^ 2 / mS ^ 3) * S ω) μ := hs1.add (h01.const_mul _)
  have hs3 : Integrable (fun ω ↦ (mR / mS) ^ 2 + (4 * mR / mS ^ 2) * R ω +
      (-4 * mR ^ 2 / mS ^ 3) * S ω + (4 / mS ^ 2) * R ω ^ 2) μ := hs2.add (h20.const_mul _)
  have hs4 : Integrable (fun ω ↦ (mR / mS) ^ 2 + (4 * mR / mS ^ 2) * R ω +
      (-4 * mR ^ 2 / mS ^ 3) * S ω + (4 / mS ^ 2) * R ω ^ 2 +
      (6 * mR ^ 2 / mS ^ 4) * S ω ^ 2) μ := hs3.add (h02.const_mul _)
  have hs5 : Integrable (fun ω ↦ (mR / mS) ^ 2 + (4 * mR / mS ^ 2) * R ω +
      (-4 * mR ^ 2 / mS ^ 3) * S ω + (4 / mS ^ 2) * R ω ^ 2 +
      (6 * mR ^ 2 / mS ^ 4) * S ω ^ 2 + (-10 * mR / mS ^ 3) * (R ω * S ω)) μ :=
    hs4.add (h11.const_mul _)
  have hs6 : Integrable (fun ω ↦ (mR / mS) ^ 2 + (4 * mR / mS ^ 2) * R ω +
      (-4 * mR ^ 2 / mS ^ 3) * S ω + (4 / mS ^ 2) * R ω ^ 2 +
      (6 * mR ^ 2 / mS ^ 4) * S ω ^ 2 + (-10 * mR / mS ^ 3) * (R ω * S ω) +
      (-4 / mS ^ 3) * (R ω ^ 2 * S ω)) μ := hs5.add (h21.const_mul _)
  have hs7 : Integrable (fun ω ↦ (mR / mS) ^ 2 + (4 * mR / mS ^ 2) * R ω +
      (-4 * mR ^ 2 / mS ^ 3) * S ω + (4 / mS ^ 2) * R ω ^ 2 +
      (6 * mR ^ 2 / mS ^ 4) * S ω ^ 2 + (-10 * mR / mS ^ 3) * (R ω * S ω) +
      (-4 / mS ^ 3) * (R ω ^ 2 * S ω) + (8 * mR / mS ^ 4) * (R ω * S ω ^ 2)) μ :=
    hs6.add (h12.const_mul _)
  have hs8 : Integrable (fun ω ↦ (mR / mS) ^ 2 + (4 * mR / mS ^ 2) * R ω +
      (-4 * mR ^ 2 / mS ^ 3) * S ω + (4 / mS ^ 2) * R ω ^ 2 +
      (6 * mR ^ 2 / mS ^ 4) * S ω ^ 2 + (-10 * mR / mS ^ 3) * (R ω * S ω) +
      (-4 / mS ^ 3) * (R ω ^ 2 * S ω) + (8 * mR / mS ^ 4) * (R ω * S ω ^ 2) +
      (-4 * mR ^ 2 / mS ^ 5) * S ω ^ 3) μ := hs7.add (h03.const_mul _)
  have hs9 : Integrable (fun ω ↦ (mR / mS) ^ 2 + (4 * mR / mS ^ 2) * R ω +
      (-4 * mR ^ 2 / mS ^ 3) * S ω + (4 / mS ^ 2) * R ω ^ 2 +
      (6 * mR ^ 2 / mS ^ 4) * S ω ^ 2 + (-10 * mR / mS ^ 3) * (R ω * S ω) +
      (-4 / mS ^ 3) * (R ω ^ 2 * S ω) + (8 * mR / mS ^ 4) * (R ω * S ω ^ 2) +
      (-4 * mR ^ 2 / mS ^ 5) * S ω ^ 3 + (1 / mS ^ 4) * (R ω ^ 2 * S ω ^ 2)) μ :=
    hs8.add (h22.const_mul _)
  have hs10 : Integrable (fun ω ↦ (mR / mS) ^ 2 + (4 * mR / mS ^ 2) * R ω +
      (-4 * mR ^ 2 / mS ^ 3) * S ω + (4 / mS ^ 2) * R ω ^ 2 +
      (6 * mR ^ 2 / mS ^ 4) * S ω ^ 2 + (-10 * mR / mS ^ 3) * (R ω * S ω) +
      (-4 / mS ^ 3) * (R ω ^ 2 * S ω) + (8 * mR / mS ^ 4) * (R ω * S ω ^ 2) +
      (-4 * mR ^ 2 / mS ^ 5) * S ω ^ 3 + (1 / mS ^ 4) * (R ω ^ 2 * S ω ^ 2) +
      (-2 * mR / mS ^ 5) * (R ω * S ω ^ 3)) μ := hs9.add (h13.const_mul _)
  rw [hsq, integral_add hs10 (h04.const_mul _), integral_add hs9 (h13.const_mul _),
    integral_add hs8 (h22.const_mul _), integral_add hs7 (h03.const_mul _),
    integral_add hs6 (h12.const_mul _), integral_add hs5 (h21.const_mul _),
    integral_add hs4 (h11.const_mul _), integral_add hs3 (h02.const_mul _),
    integral_add hs2 (h20.const_mul _), integral_add hs1 (h01.const_mul _),
    integral_add h00 (h10.const_mul _)]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul, ← hmR, ← hmS,
    secondOrderVarMomentFormula_def]
  field_simp [hmS_ne]
  ring

/-- Exact measure-theoretic discrepancy between the true variance of `secondOrderTaylor` and
`paperEq15Formula`, showing the missing $-2 (m_R / m_S^5) \mathbf{E}[(R - m_R)(S - m_S)^3]$
term. -/
theorem variance_secondOrderTaylor_sub_paperEq15Formula {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R S : Ω → ℝ} (hR : MemLp R 2 μ) (hS : MemLp S ∞ μ)
    {mR mS : ℝ} (hmR : mR = ∫ ω, R ω ∂μ) (hmS : mS = ∫ ω, S ω ∂μ) (hmS_ne : mS ≠ 0) :
    variance (fun ω ↦ secondOrderTaylor mR mS (R ω) (S ω)) μ -
        paperEq15Formula mR mS (∫ ω, R ω ^ 2 ∂μ) (∫ ω, S ω ^ 2 ∂μ) (∫ ω, R ω * S ω ∂μ)
          (∫ ω, R ω ^ 2 * S ω ∂μ) (∫ ω, R ω * S ω ^ 2 ∂μ) (∫ ω, S ω ^ 3 ∂μ)
          (∫ ω, R ω ^ 2 * S ω ^ 2 ∂μ) (∫ ω, S ω ^ 4 ∂μ) =
      -2 * (mR / mS ^ 5) * ∫ ω, (R ω - mR) * (S ω - mS) ^ 3 ∂μ := by
  rw [variance_secondOrderTaylor_eq hR hS hmR hmS hmS_ne,
    secondOrderVarMomentFormula_sub_paperEq15Formula hmS_ne]
  have h13 : Integrable (fun ω ↦ R ω * S ω ^ 3) μ := by
    simpa using integrable_pow_mul_pow hR hS (a := 1) (by norm_num) 3
  have h12 : Integrable (fun ω ↦ R ω * S ω ^ 2) μ := by
    simpa using integrable_pow_mul_pow hR hS (a := 1) (by norm_num) 2
  have h11 : Integrable (fun ω ↦ R ω * S ω) μ := by
    simpa using integrable_pow_mul_pow hR hS (a := 1) (by norm_num) 1
  have h03 : Integrable (fun ω ↦ S ω ^ 3) μ := by
    simpa using integrable_pow_mul_pow hR hS (a := 0) (by norm_num) 3
  have h02 : Integrable (fun ω ↦ S ω ^ 2) μ := by
    simpa using integrable_pow_mul_pow hR hS (a := 0) (by norm_num) 2
  have h01 : Integrable S μ := (hS.mono_exponent (by simp : (1 : ℝ≥0∞) ≤ ∞)).integrable le_rfl
  have h10 : Integrable R μ := hR.integrable (by simp)
  have h00 : Integrable (fun _ : Ω ↦ mR * mS ^ 3) μ := integrable_const _
  have hexp : (fun ω ↦ (R ω - mR) * (S ω - mS) ^ 3) =
      fun ω ↦ R ω * S ω ^ 3
        + (-3 * mS) * (R ω * S ω ^ 2)
        + (3 * mS ^ 2) * (R ω * S ω)
        + (-mR) * S ω ^ 3
        + (3 * mR * mS) * S ω ^ 2
        + (-3 * mR * mS ^ 2) * S ω
        + (-mS ^ 3) * R ω
        + mR * mS ^ 3 := by
    ext ω
    ring
  have hs1 : Integrable (fun ω ↦ R ω * S ω ^ 3 + (-3 * mS) * (R ω * S ω ^ 2)) μ :=
    h13.add (h12.const_mul _)
  have hs2 : Integrable (fun ω ↦ R ω * S ω ^ 3 + (-3 * mS) * (R ω * S ω ^ 2) +
      (3 * mS ^ 2) * (R ω * S ω)) μ := hs1.add (h11.const_mul _)
  have hs3 : Integrable (fun ω ↦ R ω * S ω ^ 3 + (-3 * mS) * (R ω * S ω ^ 2) +
      (3 * mS ^ 2) * (R ω * S ω) + (-mR) * S ω ^ 3) μ := hs2.add (h03.const_mul _)
  have hs4 : Integrable (fun ω ↦ R ω * S ω ^ 3 + (-3 * mS) * (R ω * S ω ^ 2) +
      (3 * mS ^ 2) * (R ω * S ω) + (-mR) * S ω ^ 3 + (3 * mR * mS) * S ω ^ 2) μ :=
    hs3.add (h02.const_mul _)
  have hs5 : Integrable (fun ω ↦ R ω * S ω ^ 3 + (-3 * mS) * (R ω * S ω ^ 2) +
      (3 * mS ^ 2) * (R ω * S ω) + (-mR) * S ω ^ 3 + (3 * mR * mS) * S ω ^ 2 +
      (-3 * mR * mS ^ 2) * S ω) μ := hs4.add (h01.const_mul _)
  have hs6 : Integrable (fun ω ↦ R ω * S ω ^ 3 + (-3 * mS) * (R ω * S ω ^ 2) +
      (3 * mS ^ 2) * (R ω * S ω) + (-mR) * S ω ^ 3 + (3 * mR * mS) * S ω ^ 2 +
      (-3 * mR * mS ^ 2) * S ω + (-mS ^ 3) * R ω) μ := hs5.add (h10.const_mul _)
  rw [hexp, integral_add hs6 h00, integral_add hs5 (h10.const_mul _),
    integral_add hs4 (h01.const_mul _), integral_add hs3 (h02.const_mul _),
    integral_add hs2 (h03.const_mul _), integral_add hs1 (h11.const_mul _),
    integral_add h13 (h12.const_mul _)]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul, ← hmR, ← hmS]
  ring

end SecondOrderTaylorMoments

/-! ### Section 2.3: Multinomial moment expansions -/

section MultinomialMoments

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

/-- If every $s_i$ is an `IsBernoulliIndicator` and every $r_i$ is integrable, then
`weightedNumerator β s r` is integrable. -/
theorem integrable_weightedNumerator [IsFiniteMeasure μ] {β : ι → ℝ} {α : ℝ}
    {s r : ι → Ω → ℝ} (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hr : ∀ i, Integrable (r i) μ) :
    Integrable (weightedNumerator β s r) μ := by
  simp_rw [weightedNumerator_def]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hsr : Integrable (fun ω ↦ s i ω * r i ω) μ :=
    (hr i).mul_of_top_right ((hs i).memLp ∞)
  have hmul : (fun ω ↦ β i * s i ω * r i ω) = fun ω ↦ β i * (s i ω * r i ω) := by
    ext ω; ring
  rw [hmul]
  exact hsr.const_mul (β i)

private lemma memLp_prod_indicator_pow [IsFiniteMeasure μ] {α : ℝ} {s : ι → Ω → ℝ}
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (e : ι → ℕ) :
    MemLp (fun ω ↦ ∏ i, s i ω ^ e i) ∞ μ := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι), MemLp (fun ω ↦ s i ω ^ e i) ∞ μ :=
    fun i _ ↦ memLp_pow_top ((hs i).memLp ∞) (e i)
  simpa using MemLp.fun_prod (p := fun _ ↦ (∞ : ℝ≥0∞)) hterm

/-- Expectation of a finite product of Bernoulli indicator powers factors across coordinates under
mutual independence. -/
theorem integral_prod_indicator_pow {α : ℝ} {s : ι → Ω → ℝ}
    (h_indep : iIndepFun s μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (e : ι → ℕ) :
    ∫ ω, ∏ i, s i ω ^ e i ∂μ = ∏ i, ∫ ω, s i ω ^ e i ∂μ := by
  refine h_indep.integral_fun_prod_comp (fun i ↦ (hs i).aemeasurable) (fun i ↦ ?_)
  exact (continuous_pow (e i)).measurable.aestronglyMeasurable

private lemma prod_integral_indicator_pow_eq_alpha_card [IsProbabilityMeasure μ]
    {α : ℝ} {s : ι → Ω → ℝ} (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (e : ι → ℕ) :
    ∏ i, ∫ ω, s i ω ^ e i ∂μ =
      α ^ (@Finset.filter ι (fun i ↦ e i ≠ 0) (fun _ ↦ instDecidableNot) Finset.univ).card := by
  have hterm : ∀ i : ι, ∫ ω, s i ω ^ e i ∂μ = if e i = 0 then 1 else α :=
    fun i ↦ (hs i).integral_pow (e i)
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]

/-- Helper comparing support cardinalities with and without an extra index $i$: adding $i$ to
the nonzero support of $k$ adds $1$ if $k_i = 0$ and leaves the cardinality unchanged if
$k_i \neq 0$. -/
theorem card_filter_eq_or_ne_zero [DecidableEq ι] (k : ι → ℕ) (i : ι) :
    (Finset.univ.filter fun j ↦ j = i ∨ k j ≠ 0).card =
      if k i = 0 then (Finset.univ.filter fun j ↦ k j ≠ 0).card + 1
      else (Finset.univ.filter fun j ↦ k j ≠ 0).card := by
  have hfilter : (Finset.univ.filter fun j ↦ j = i ∨ k j ≠ 0) =
      insert i (Finset.univ.filter fun j ↦ k j ≠ 0) := by
    ext j
    simp [eq_comm]
  rw [hfilter]
  split_ifs with hki
  · exact Finset.card_insert_of_notMem (by simp [hki])
  · exact congrArg Finset.card (Finset.insert_eq_of_mem (by simp [hki]))

/-- Multinomial expansion of $\mathbf{E}[S^l]$ in terms of individual indicator moments. -/
theorem integral_weightedDenominator_pow_eq_multinomial [DecidableEq ι] [IsProbabilityMeasure μ]
    {β : ι → ℝ} {α : ℝ} {s : ι → Ω → ℝ} (h_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (l : ℕ) :
    ∫ ω, weightedDenominator β s ω ^ l ∂μ =
      ∑ k ∈ Finset.univ.piAntidiag l,
        (Nat.multinomial Finset.univ k : ℝ) * (∏ i, β i ^ k i) * ∏ i, ∫ ω, s i ω ^ k i ∂μ := by
  have hexp : (fun ω ↦ weightedDenominator β s ω ^ l) =
      fun ω ↦ ∑ k ∈ Finset.univ.piAntidiag l,
        ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, β i ^ k i) * ∏ i, s i ω ^ k i := by
    ext ω
    simp only [weightedDenominator_apply]
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [mul_pow, Finset.prod_mul_distrib, mul_assoc]
  rw [hexp, integral_finsetSum _ fun k _ ↦ ?_]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_prod_indicator_pow h_indep hs k]
  · exact ((memLp_prod_indicator_pow hs k).integrable le_top).const_mul _

/-- Multinomial expansion of $\mathbf{E}[S^l]$ in terms of powers of $\alpha$. -/
theorem integral_weightedDenominator_pow_eq_multinomial_alpha [DecidableEq ι]
    [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ} {s : ι → Ω → ℝ} (h_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (l : ℕ) :
    ∫ ω, weightedDenominator β s ω ^ l ∂μ =
      ∑ k ∈ Finset.univ.piAntidiag l,
        (Nat.multinomial Finset.univ k : ℝ) * (∏ i, β i ^ k i) *
          α ^ (Finset.univ.filter fun i ↦ k i ≠ 0).card := by
  rw [integral_weightedDenominator_pow_eq_multinomial h_indep hs l]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [prod_integral_indicator_pow_eq_alpha_card hs k]

private lemma indepFun_coord_mul_prod_pow [IsProbabilityMeasure μ] {α : ℝ} {s r : ι → Ω → ℝ}
    (h_indep_rs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr_meas : ∀ i, AEStronglyMeasurable (r i) μ)
    (e : ι → ℕ) (i : ι) :
    ∫ ω, r i ω * ∏ j, s j ω ^ e j ∂μ =
      (∫ ω, r i ω ∂μ) * ∫ ω, ∏ j, s j ω ^ e j ∂μ := by
  have hind : IndepFun (r i) (fun ω ↦ ∏ j, s j ω ^ e j) μ :=
    h_indep_rs.comp (measurable_pi_apply i)
      (Finset.measurable_prod Finset.univ fun j _ ↦ (measurable_pi_apply j).pow_const (e j))
  have hs_meas : AEStronglyMeasurable (fun ω ↦ ∏ j, s j ω ^ e j) μ :=
    (memLp_prod_indicator_pow hs e).aestronglyMeasurable
  exact hind.integral_fun_mul_eq_mul_integral (hr_meas i) hs_meas

private lemma indepFun_pair_mul_prod_pow [IsProbabilityMeasure μ] {α : ℝ} {s r : ι → Ω → ℝ}
    (h_indep_rs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr_meas : ∀ i, AEStronglyMeasurable (r i) μ)
    (e : ι → ℕ) (i j : ι) :
    ∫ ω, (r i ω * r j ω) * ∏ q, s q ω ^ e q ∂μ =
      (∫ ω, r i ω * r j ω ∂μ) * ∫ ω, ∏ q, s q ω ^ e q ∂μ := by
  have hind : IndepFun (fun ω ↦ r i ω * r j ω) (fun ω ↦ ∏ q, s q ω ^ e q) μ :=
    h_indep_rs.comp ((measurable_pi_apply i).mul (measurable_pi_apply j))
      (Finset.measurable_prod Finset.univ fun q _ ↦ (measurable_pi_apply q).pow_const (e q))
  have hrr_meas : AEStronglyMeasurable (fun ω ↦ r i ω * r j ω) μ :=
    (hr_meas i).mul (hr_meas j)
  have hs_meas : AEStronglyMeasurable (fun ω ↦ ∏ q, s q ω ^ e q) μ :=
    (memLp_prod_indicator_pow hs e).aestronglyMeasurable
  exact hind.integral_fun_mul_eq_mul_integral hrr_meas hs_meas

private lemma prod_pow_mul_single [DecidableEq ι] (x : ι → ℝ) (k : ι → ℕ) (i : ι) :
    x i * ∏ j, x j ^ k j = ∏ j, x j ^ (k j + if j = i then 1 else 0) := by
  have hsingle : x i = ∏ j : ι, x j ^ (if j = i then 1 else 0) := by
    simp
  nth_rw 1 [hsingle]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← pow_add, add_comm]

private lemma prod_pow_mul_sq [DecidableEq ι] (x : ι → ℝ) (k : ι → ℕ) (i : ι) :
    x i ^ 2 * ∏ q, x q ^ k q = ∏ q, x q ^ (k q + if q = i then 2 else 0) := by
  have hsq : x i ^ 2 = ∏ q : ι, x q ^ (if q = i then 2 else 0) := by
    simp
  nth_rw 1 [hsq]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [← pow_add, add_comm]

private lemma prod_pow_mul_pair [DecidableEq ι] (x : ι → ℝ) (k : ι → ℕ) (i j : ι) :
    (x i * x j) * ∏ q, x q ^ k q =
      ∏ q, x q ^ (k q + (if q = i then 1 else 0) + (if q = j then 1 else 0)) := by
  rw [mul_assoc, prod_pow_mul_single, prod_pow_mul_single]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  congr 1
  ring

/-- Multinomial expansion of $\mathbf{E}[R S^l]$ with merged indicator exponents
$k_j + \mathbf{1}_{j = i}$. -/
theorem integral_weightedNumerator_mul_pow_eq_multinomial [DecidableEq ι]
    [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ} {s r : ι → Ω → ℝ}
    (h_indep : iIndepFun s μ)
    (h_indep_rs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, Integrable (r i) μ) (l : ℕ) :
    ∫ ω, weightedNumerator β s r ω * weightedDenominator β s ω ^ l ∂μ =
      ∑ i, β i * (∫ ω, r i ω ∂μ) *
        ∑ k ∈ Finset.univ.piAntidiag l,
          (Nat.multinomial Finset.univ k : ℝ) * (∏ j, β j ^ k j) *
            ∏ j, ∫ ω, s j ω ^ (k j + if j = i then 1 else 0) ∂μ := by
  have hsplit : (fun ω ↦ weightedNumerator β s r ω * weightedDenominator β s ω ^ l) =
      fun ω ↦ ∑ i, ∑ k ∈ Finset.univ.piAntidiag l,
        (β i * (Nat.multinomial Finset.univ k : ℝ) * ∏ j, β j ^ k j) *
          (r i ω * ∏ j, s j ω ^ (k j + if j = i then 1 else 0)) := by
    ext ω
    simp only [weightedNumerator_apply, weightedDenominator_apply]
    rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [mul_pow, Finset.prod_mul_distrib]
    rw [← prod_pow_mul_single (fun j ↦ s j ω) k i]
    ring
  rw [hsplit, integral_finsetSum _ fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ ?_, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul,
        indepFun_coord_mul_prod_pow h_indep_rs hs (fun j ↦ (hr j).aestronglyMeasurable),
        integral_prod_indicator_pow h_indep hs]
      ring
    · exact ((hr i).mul_of_top_left (memLp_prod_indicator_pow hs _)).const_mul _
  · refine integrable_finsetSum _ fun k _ ↦ ?_
    exact ((hr i).mul_of_top_left (memLp_prod_indicator_pow hs _)).const_mul _

/-- Multinomial expansion of $\mathbf{E}[R S^l]$ in terms of powers of $\alpha$. -/
theorem integral_weightedNumerator_mul_pow_eq_multinomial_alpha [DecidableEq ι]
    [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ} {s r : ι → Ω → ℝ}
    (h_indep : iIndepFun s μ)
    (h_indep_rs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, Integrable (r i) μ) (l : ℕ) :
    ∫ ω, weightedNumerator β s r ω * weightedDenominator β s ω ^ l ∂μ =
      ∑ i, β i * (∫ ω, r i ω ∂μ) *
        ∑ k ∈ Finset.univ.piAntidiag l,
          (Nat.multinomial Finset.univ k : ℝ) * (∏ j, β j ^ k j) *
            α ^ (Finset.univ.filter fun j ↦ j = i ∨ k j ≠ 0).card := by
  rw [integral_weightedNumerator_mul_pow_eq_multinomial h_indep h_indep_rs hs hr l]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [prod_integral_indicator_pow_eq_alpha_card hs]
  congr 3
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  by_cases hj : j = i <;> simp [hj]

/-- Multinomial expansion of $\mathbf{E}[R^2 S^l]$ separated into diagonal ($i = j$) and
off-diagonal ($i \neq j$) field-moment contributions. -/
theorem integral_weightedNumerator_sq_mul_pow_eq_multinomial [DecidableEq ι]
    [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ} {s r : ι → Ω → ℝ}
    (h_indep : iIndepFun s μ)
    (h_indep_rs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, MemLp (r i) 2 μ) (l : ℕ) :
    ∫ ω, weightedNumerator β s r ω ^ 2 * weightedDenominator β s ω ^ l ∂μ =
      (∑ i, β i ^ 2 * (∫ ω, r i ω ^ 2 ∂μ) *
        ∑ k ∈ Finset.univ.piAntidiag l,
          (Nat.multinomial Finset.univ k : ℝ) * (∏ q, β q ^ k q) *
            ∏ q, ∫ ω, s q ω ^ (k q + if q = i then 2 else 0) ∂μ) +
      ∑ p ∈ Finset.univ.offDiag, β p.1 * β p.2 * (∫ ω, r p.1 ω * r p.2 ω ∂μ) *
        ∑ k ∈ Finset.univ.piAntidiag l,
          (Nat.multinomial Finset.univ k : ℝ) * (∏ q, β q ^ k q) *
            ∏ q, ∫ ω, s q ω ^ (k q + (if q = p.1 then 1 else 0) +
              (if q = p.2 then 1 else 0)) ∂μ := by
  have hsplit : (fun ω ↦ weightedNumerator β s r ω ^ 2 * weightedDenominator β s ω ^ l) =
      fun ω ↦
        (∑ i, ∑ k ∈ Finset.univ.piAntidiag l,
          (β i ^ 2 * (Nat.multinomial Finset.univ k : ℝ) * ∏ q, β q ^ k q) *
            (r i ω ^ 2 * ∏ q, s q ω ^ (k q + if q = i then 2 else 0))) +
        ∑ p ∈ Finset.univ.offDiag, ∑ k ∈ Finset.univ.piAntidiag l,
          (β p.1 * β p.2 * (Nat.multinomial Finset.univ k : ℝ) * ∏ q, β q ^ k q) *
            ((r p.1 ω * r p.2 ω) *
              ∏ q, s q ω ^ (k q + (if q = p.1 then 1 else 0) + (if q = p.2 then 1 else 0))) := by
    ext ω
    simp only [weightedNumerator_apply, weightedDenominator_apply, sq]
    rw [Finset.sum_mul]
    have hprod : (∑ i : ι, β i * s i ω * r i ω * ∑ j : ι, β j * s j ω * r j ω) =
        ∑ p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι),
          (β p.1 * s p.1 ω * r p.1 ω) * (β p.2 * s p.2 ω * r p.2 ω) := by
      simp_rw [Finset.sum_product, Finset.mul_sum]
    rw [hprod, ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag (s := Finset.univ)), add_mul]
    congr 1
    · rw [Finset.diag, Finset.sum_map, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [mul_pow, Finset.prod_mul_distrib]
      rw [← prod_pow_mul_sq (fun q ↦ s q ω) k i]
      change (β i * s i ω * r i ω) * (β i * s i ω * r i ω) *
          (↑(Nat.multinomial Finset.univ k) * ((∏ x, β x ^ k x) * ∏ x, s x ω ^ k x)) = _
      ring
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [mul_pow, Finset.prod_mul_distrib]
      rw [← prod_pow_mul_pair (fun q ↦ s q ω) k p.1 p.2]
      ring
  have hint_diag : ∀ i : ι, Integrable (fun ω ↦ ∑ k ∈ Finset.univ.piAntidiag l,
      (β i ^ 2 * (Nat.multinomial Finset.univ k : ℝ) * ∏ q, β q ^ k q) *
        (r i ω ^ 2 * ∏ q, s q ω ^ (k q + if q = i then 2 else 0))) μ := by
    intro i
    refine integrable_finsetSum _ fun k _ ↦ ?_
    exact ((hr i).integrable_sq.mul_of_top_left (memLp_prod_indicator_pow hs _)).const_mul _
  have hint_off : ∀ p : ι × ι, Integrable (fun ω ↦ ∑ k ∈ Finset.univ.piAntidiag l,
      (β p.1 * β p.2 * (Nat.multinomial Finset.univ k : ℝ) * ∏ q, β q ^ k q) *
        ((r p.1 ω * r p.2 ω) *
          ∏ q, s q ω ^ (k q + (if q = p.1 then 1 else 0) + (if q = p.2 then 1 else 0)))) μ := by
    intro p
    refine integrable_finsetSum _ fun k _ ↦ ?_
    exact (((hr p.1).integrable_mul (hr p.2)).mul_of_top_left
      (memLp_prod_indicator_pow hs _)).const_mul _
  rw [hsplit, integral_add (integrable_finsetSum _ fun i _ ↦ hint_diag i)
    (integrable_finsetSum _ fun p _ ↦ hint_off p)]
  congr 1
  · rw [integral_finsetSum _ fun i _ ↦ hint_diag i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_i : ∫ ω, (∑ k ∈ Finset.univ.piAntidiag l,
          (β i ^ 2 * (Nat.multinomial Finset.univ k : ℝ) * ∏ q, β q ^ k q) *
            (r i ω ^ 2 * ∏ q, s q ω ^ (k q + if q = i then 2 else 0))) ∂μ =
        ∑ k ∈ Finset.univ.piAntidiag l,
          (β i ^ 2 * (Nat.multinomial Finset.univ k : ℝ) * ∏ q, β q ^ k q) *
            ∫ ω, r i ω ^ 2 * ∏ q, s q ω ^ (k q + if q = i then 2 else 0) ∂μ := by
      have hint_k : ∀ k ∈ Finset.univ.piAntidiag l,
          Integrable (fun ω ↦ (β i ^ 2 * (Nat.multinomial Finset.univ k : ℝ) * ∏ q, β q ^ k q) *
            (r i ω ^ 2 * ∏ q, s q ω ^ (k q + if q = i then 2 else 0))) μ := fun k _ ↦
        ((hr i).integrable_sq.mul_of_top_left (memLp_prod_indicator_pow hs _)).const_mul _
      rw [integral_finsetSum _ hint_k]
      refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    rw [hsum_i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrr : ∫ ω, r i ω ^ 2 * ∏ q, s q ω ^ (k q + if q = i then 2 else 0) ∂μ =
        (∫ ω, r i ω ^ 2 ∂μ) * ∫ ω, ∏ q, s q ω ^ (k q + if q = i then 2 else 0) ∂μ := by
      simpa only [sq] using indepFun_pair_mul_prod_pow h_indep_rs hs
        (fun q ↦ (hr q).aestronglyMeasurable) (fun q ↦ k q + if q = i then 2 else 0) i i
    rw [hrr, integral_prod_indicator_pow h_indep hs]
    ring
  · rw [integral_finsetSum _ fun p _ ↦ hint_off p]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsum_p : ∫ ω, (∑ k ∈ Finset.univ.piAntidiag l,
          (β p.1 * β p.2 * (Nat.multinomial Finset.univ k : ℝ) * ∏ q, β q ^ k q) *
            ((r p.1 ω * r p.2 ω) * ∏ q,
              s q ω ^ (k q + (if q = p.1 then 1 else 0) + (if q = p.2 then 1 else 0)))) ∂μ =
        ∑ k ∈ Finset.univ.piAntidiag l,
          (β p.1 * β p.2 * (Nat.multinomial Finset.univ k : ℝ) * ∏ q, β q ^ k q) *
            ∫ ω, (r p.1 ω * r p.2 ω) *
              ∏ q, s q ω ^ (k q + (if q = p.1 then 1 else 0) + (if q = p.2 then 1 else 0)) ∂μ := by
      have hint_k : ∀ k ∈ Finset.univ.piAntidiag l,
          Integrable (fun ω ↦ (β p.1 * β p.2 * (Nat.multinomial Finset.univ k : ℝ) *
            ∏ q, β q ^ k q) * ((r p.1 ω * r p.2 ω) * ∏ q,
              s q ω ^ (k q + (if q = p.1 then 1 else 0) + (if q = p.2 then 1 else 0)))) μ :=
        fun k _ ↦ (((hr p.1).integrable_mul (hr p.2)).mul_of_top_left
          (memLp_prod_indicator_pow hs _)).const_mul _
      rw [integral_finsetSum _ hint_k]
      refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    rw [hsum_p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [indepFun_pair_mul_prod_pow h_indep_rs hs (fun q ↦ (hr q).aestronglyMeasurable),
      integral_prod_indicator_pow h_indep hs]
    ring

/-- Multinomial expansion of $\mathbf{E}[R^2 S^l]$ in terms of powers of $\alpha$. -/
theorem integral_weightedNumerator_sq_mul_pow_eq_multinomial_alpha [DecidableEq ι]
    [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ} {s r : ι → Ω → ℝ}
    (h_indep : iIndepFun s μ)
    (h_indep_rs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, MemLp (r i) 2 μ) (l : ℕ) :
    ∫ ω, weightedNumerator β s r ω ^ 2 * weightedDenominator β s ω ^ l ∂μ =
      (∑ i, β i ^ 2 * (∫ ω, r i ω ^ 2 ∂μ) *
        ∑ k ∈ Finset.univ.piAntidiag l,
          (Nat.multinomial Finset.univ k : ℝ) * (∏ q, β q ^ k q) *
            α ^ (Finset.univ.filter fun q ↦ q = i ∨ k q ≠ 0).card) +
      ∑ p ∈ Finset.univ.offDiag, β p.1 * β p.2 * (∫ ω, r p.1 ω * r p.2 ω ∂μ) *
        ∑ k ∈ Finset.univ.piAntidiag l,
          (Nat.multinomial Finset.univ k : ℝ) * (∏ q, β q ^ k q) *
            α ^ (Finset.univ.filter fun q ↦ q = p.1 ∨ q = p.2 ∨ k q ≠ 0).card := by
  rw [integral_weightedNumerator_sq_mul_pow_eq_multinomial h_indep h_indep_rs hs hr l]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [prod_integral_indicator_pow_eq_alpha_card hs]
    congr 3
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    by_cases hq : q = i <;> simp [hq]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [prod_integral_indicator_pow_eq_alpha_card hs]
    congr 3
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    by_cases h1 : q = p.1 <;> by_cases h2 : q = p.2 <;> simp [h1, h2]

end MultinomialMoments

/-! ### Distinct-tuple index sets, Table 1 moments, and Eq. (21) -/

section DistinctTuples

/-- Finset of ordered pairwise-distinct triples $(i, j, k)$ in $\iota^3$. -/
def distinctTriples (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι × ι × ι) :=
  (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter fun t ↦
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

/-- Definitional equation for `distinctTriples`. -/
theorem distinctTriples_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    distinctTriples ι = (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter fun t ↦
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by rfl

/-- Membership characterization for `distinctTriples`. -/
@[simp, grind =]
theorem mem_distinctTriples {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ι × ι × ι} :
    t ∈ distinctTriples ι ↔ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  simp [distinctTriples_def]

/-- Cardinality of `distinctTriples`: $N (N - 1) (N - 2)$ where $N = |\iota|$. -/
theorem card_distinctTriples (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (distinctTriples ι).card =
      Fintype.card ι * (Fintype.card ι - 1) * (Fintype.card ι - 2) := by
  have hbij : (distinctTriples ι).card =
      ((Finset.univ : Finset ι).sigma fun i ↦ (Finset.univ.erase i).offDiag).card := by
    refine Finset.card_nbij (fun t ↦ ⟨t.1, (t.2.1, t.2.2)⟩) ?_ ?_ ?_
    · rintro ⟨a, b, c⟩ ht
      simp only [Finset.mem_coe, mem_distinctTriples] at ht
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_offDiag,
        Finset.mem_erase, ne_eq, true_and]
      exact ⟨⟨Ne.symm ht.1, trivial⟩, ⟨Ne.symm ht.2.1, trivial⟩, ht.2.2⟩
    · rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h
      cases h
      rfl
    · rintro ⟨a, ⟨b, c⟩⟩ hs
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_offDiag,
        Finset.mem_erase, ne_eq, true_and] at hs
      exact ⟨(a, b, c), mem_distinctTriples.mpr ⟨Ne.symm hs.1.1, Ne.symm hs.2.1.1, hs.2.2⟩, rfl⟩
  rw [hbij, Finset.card_sigma]
  have hsum : ∀ i : ι, (Finset.univ.erase i).offDiag.card =
      (Fintype.card ι - 1) * (Fintype.card ι - 2) := fun i ↦ by
    rw [Finset.offDiag_card, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      ← Nat.mul_sub_one, Nat.sub_sub]
  simp_rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]

/-- Finset of ordered pairwise-distinct quadruples $(i, j, k, m)$ in $\iota^4$. -/
def distinctQuadruples (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι × ι × ι × ι) :=
  (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter fun q ↦
    q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2

/-- Definitional equation for `distinctQuadruples`. -/
theorem distinctQuadruples_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    distinctQuadruples ι =
      (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter fun q ↦
        q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
          q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by rfl

/-- Membership characterization for `distinctQuadruples`. -/
@[simp, grind =]
theorem mem_distinctQuadruples {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι × ι × ι × ι} :
    q ∈ distinctQuadruples ι ↔
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
  simp [distinctQuadruples_def]

/-- Cardinality of `distinctQuadruples`: $N (N - 1) (N - 2) (N - 3)$ where $N = |\iota|$. -/
theorem card_distinctQuadruples (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (distinctQuadruples ι).card =
      Fintype.card ι * (Fintype.card ι - 1) * (Fintype.card ι - 2) * (Fintype.card ι - 3) := by
  have hbij : (distinctQuadruples ι).card =
      ((distinctTriples ι).sigma fun t : ι × ι × ι ↦
        ((Finset.univ.erase t.1).erase t.2.1).erase t.2.2).card := by
    refine Finset.card_nbij (fun q ↦ ⟨(q.1, q.2.1, q.2.2.1), q.2.2.2⟩) ?_ ?_ ?_
    · rintro ⟨a, b, c, d⟩ hq
      simp only [Finset.mem_coe, mem_distinctQuadruples] at hq
      simp only [Finset.mem_coe, Finset.mem_sigma, mem_distinctTriples, Finset.mem_erase, ne_eq,
        Finset.mem_univ]
      exact ⟨⟨hq.1, hq.2.1, hq.2.2.2.1⟩,
        ⟨Ne.symm hq.2.2.2.2.2, Ne.symm hq.2.2.2.2.1, Ne.symm hq.2.2.1, trivial⟩⟩
    · rintro ⟨a1, b1, c1, d1⟩ _ ⟨a2, b2, c2, d2⟩ _ h
      cases h
      rfl
    · rintro ⟨⟨a, b, c⟩, d⟩ hs
      simp only [Finset.mem_coe, Finset.mem_sigma, mem_distinctTriples, Finset.mem_erase, ne_eq,
        Finset.mem_univ] at hs
      exact ⟨(a, b, c, d), mem_distinctQuadruples.mpr
        ⟨hs.1.1, hs.1.2.1, Ne.symm hs.2.2.2.1, hs.1.2.2, Ne.symm hs.2.2.1, Ne.symm hs.2.1⟩, rfl⟩
  rw [hbij, Finset.card_sigma]
  have hsum : ∀ t ∈ distinctTriples ι,
      (((Finset.univ.erase t.1).erase t.2.1).erase t.2.2).card = Fintype.card ι - 3 := by
    intro t ht
    rw [mem_distinctTriples] at ht
    have h2 : t.2.2 ∈ (Finset.univ.erase t.1).erase t.2.1 :=
      Finset.mem_erase.mpr
        ⟨Ne.symm ht.2.2, Finset.mem_erase.mpr ⟨Ne.symm ht.2.1, Finset.mem_univ _⟩⟩
    have h1 : t.2.1 ∈ Finset.univ.erase t.1 :=
      Finset.mem_erase.mpr ⟨Ne.symm ht.1, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul, card_distinctTriples]

end DistinctTuples

end Papers.arxiv_2304_04249
