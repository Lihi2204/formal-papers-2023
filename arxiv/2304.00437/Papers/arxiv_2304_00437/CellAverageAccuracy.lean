module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jingcheng Lu and Eitan Tadmor, "Revisting high-resolution schemes with van Albada slope limiter",
arXiv:2304.00437 (v2), https://arxiv.org/abs/2304.00437. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2304_00437.Accuracy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cell-Average Spatial Accuracy, Discrepancy Refutations, and Extremum Behaviour

Formalization of the cell-average second-order spatial accuracy analysis, universal refutation of
the literal equation (3.3), and cell-average smooth-extremum behavior of
the simplified van Albada limiter from Sections 1 and 3.1 of Lu and Tadmor (arXiv:2304.00437v2):

1. **Repaired cell-average Taylor asymptotics and reconstruction accuracy**: exact third-order
   asymptotic expansion `vaCellAvgDeriv_isBigO_cube` showing the corrected $\frac{5}{24} u'''(x)$
   and $-\frac{1}{2} (u''(x))^2 / u'(x)$ coefficients at order $\Delta x^2$, the $O(\Delta x^2)$
   second-order accuracy corollary `vaCellAvgDeriv_second_order` under $C^3$ regularity, the
   $O(\Delta x^2)$ cell-average MUSCL reconstruction error bound
   `musclLinearPoly_cellAvg_error_bound`, and the standing-hypothesis non-vacuity witness
   `exists_vaCellAvgDeriv_witness`.
2. **Explicit polynomial counterexamples and universal refutation of `\label{eq:VA-cell}`**:
   exact evaluations and asymptotic refutations (`vaCellAvgDeriv_cubic_eq`,
   `not_vaCellAvgDeriv_paper_formula_cubic`, `vaCellAvgDeriv_quartic_eq`,
   `not_vaCellAvgDeriv_paper_formula_quartic`, `vaCellAvgDeriv_quadratic_eq`,
   `not_vaCellAvgDeriv_paper_formula_quadratic`), plus the universal negation
   `not_forall_vaCellAvgDeriv_paper_formula` refuting the literal `\label{eq:VA-cell}` formula for
   general $C^4$ functions with $u'(x) \neq 0$.
3. **Cell-average behaviour at and near smooth extrema**: exact vanishing on $t \mapsto t^2$ at $0$
   (`vaCellAvgDeriv_sq_zero`), smooth nonzero behavior on shifted quadratics
   $t \mapsto (t - \alpha h)^2$ (`vaCellAvgDeriv_shifted_sq`, `vaCellAvgDeriv_shifted_sq_ne_zero`),
   the $O(\Delta x)$ critical-point bound `vaCellAvgDeriv_isBigO_at_extremum`, and the
   near-extremum $O(\Delta x)$ slope-accuracy bounds `vaCellAvgDeriv_near_extremum_bound` and
   `vaCellAvgDeriv_near_extremum_isBigO`.

## Main declarations

- `Papers.arxiv_2304_00437`:
  - `vaCellAvgDeriv_isBigO_cube`, `vaCellAvgDeriv_second_order`,
    `musclLinearPoly_cellAvg_error_bound`, `exists_vaCellAvgDeriv_witness`
  - `vaCellAvgDeriv_cubic_eq`, `not_vaCellAvgDeriv_paper_formula_cubic`,
    `vaCellAvgDeriv_quartic_eq`, `not_vaCellAvgDeriv_paper_formula_quartic`,
    `vaCellAvgDeriv_quadratic_eq`, `not_vaCellAvgDeriv_paper_formula_quadratic`,
    `not_forall_vaCellAvgDeriv_paper_formula`
  - `vaCellAvgDeriv_sq_zero`, `vaCellAvgDeriv_shifted_sq`, `vaCellAvgDeriv_shifted_sq_ne_zero`,
    `vaCellAvgDeriv_isBigO_at_extremum`, `vaCellAvgDeriv_near_extremum_bound`,
    `vaCellAvgDeriv_near_extremum_isBigO`

## Source correspondence

Corresponds to `Lu+Tadmor-VA_limiter-r.tex` (arXiv:2304.00437v2):
- Section 1 and Section 3.1:
  `vaCellAvgDeriv_isBigO_cube`, `vaCellAvgDeriv_second_order`,
  `musclLinearPoly_cellAvg_error_bound`, polynomial counterexamples
  (`not_vaCellAvgDeriv_paper_formula_cubic`, `not_vaCellAvgDeriv_paper_formula_quartic`,
  `not_vaCellAvgDeriv_paper_formula_quadratic`), and universal refutation
  `not_forall_vaCellAvgDeriv_paper_formula`.
- Section 1 and Section 3.1 (smooth extrema and near-extremum accuracy): `vaCellAvgDeriv_sq_zero`,
  `vaCellAvgDeriv_shifted_sq`, `vaCellAvgDeriv_shifted_sq_ne_zero`,
  `vaCellAvgDeriv_isBigO_at_extremum`, `vaCellAvgDeriv_near_extremum_bound`,
  `vaCellAvgDeriv_near_extremum_isBigO`.

## Source notes

In Section 3.1, the source preprint states the cell-average expansion as
$\frac{u'_j}{\Delta x} = \partial_x u_j + \bigl(\frac{1}{6}\partial_x^3 u_j +$
$\frac{1}{24}\partial_x^4 u_j - \frac{1}{2}\frac{\partial_x^2 u_j}{\partial_x u_j}\bigr)$
$\Delta x^2 + \mathcal{O}(\Delta x^3)$. This contains two typographical discrepancies (also
documented in `Papers/arxiv_2304_00437/README.md`, `## Formalization Notes`):
1. The $\frac{1}{24}\Delta x^2$ contribution from cell averaging multiplies $\partial_x^3 u_j$
   rather than $\partial_x^4 u_j$, giving combined coefficient $\frac{1}{6} + \frac{1}{24} =
   \frac{5}{24}$ on $\partial_x^3 u_j$ and zero $\partial_x^4 u_j$ contribution at order
   $\Delta x^2$ (refuted on $t \mapsto t + t^3$ and $t \mapsto t + t^4$).
2. The nonlinear curvature term has numerator $(\partial_x^2 u_j)^2$ rather than $\partial_x^2 u_j$
   (refuted on $t \mapsto t + t^2$).
-/

@[expose] public section

namespace Papers.arxiv_2304_00437

open NumericalAnalysis.FiniteVolume
open scoped Topology

/-! ### 1. Repaired Cell-Average Asymptotic Accuracy -/

section CellAverageAccuracy

private lemma intervalIntegral_pow (a b : ℝ) (k : ℕ) :
    ∫ x in a..b, x ^ k = (b ^ (k + 1) - a ^ (k + 1)) / (k + 1 : ℝ) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) / (k + 1 : ℝ)) (x ^ k) x := fun x _ ↦ by
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    simpa [hk] using ((hasDerivAt_id x).pow (k + 1)).div_const (k + 1 : ℝ)
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ k) MeasureTheory.volume a b :=
    (continuous_pow k).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma intervalIntegral_poly4 (c₀ c₁ c₂ c₃ c₄ a b : ℝ) :
    ∫ t in a..b, (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4) =
      c₀ * (b - a) + c₁ * ((b ^ 2 - a ^ 2) / 2) + c₂ * ((b ^ 3 - a ^ 3) / 3) +
        c₃ * ((b ^ 4 - a ^ 4) / 4) + c₄ * ((b ^ 5 - a ^ 5) / 5) := by
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ c₀) MeasureTheory.volume a b :=
    continuous_const.intervalIntegrable a b
  have h1 : IntervalIntegrable (fun t : ℝ ↦ c₁ * t) MeasureTheory.volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun t : ℝ ↦ c₂ * t ^ 2) MeasureTheory.volume a b :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable a b
  have h3 : IntervalIntegrable (fun t : ℝ ↦ c₃ * t ^ 3) MeasureTheory.volume a b :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable a b
  have h4 : IntervalIntegrable (fun t : ℝ ↦ c₄ * t ^ 4) MeasureTheory.volume a b :=
    (continuous_const.mul (continuous_pow 4)).intervalIntegrable a b
  rw [intervalIntegral.integral_add (((h0.add h1).add h2).add h3) h4,
    intervalIntegral.integral_add ((h0.add h1).add h2) h3,
    intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) c₀,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have i1 : ∫ t in a..b, t = (b ^ 2 - a ^ 2) / 2 := by simp
  have i2 : ∫ t in a..b, t ^ 2 = (b ^ 3 - a ^ 3) / 3 := by
    simp [show (2 : ℝ) + 1 = 3 by norm_num, intervalIntegral_pow a b 2]
  have i3 : ∫ t in a..b, t ^ 3 = (b ^ 4 - a ^ 4) / 4 := by
    simp [show (3 : ℝ) + 1 = 4 by norm_num, intervalIntegral_pow a b 3]
  have i4 : ∫ t in a..b, t ^ 4 = (b ^ 5 - a ^ 5) / 5 := by
    simp [show (4 : ℝ) + 1 = 5 by norm_num, intervalIntegral_pow a b 4]
  rw [i1, i2, i3, i4]

private lemma cellAvgCentered_shift (u : ℝ → ℝ) (x d h : ℝ) :
    cellAvgCentered u (x + d) h = h⁻¹ * ∫ t in (d - h / 2)..(d + h / 2), u (x + t) := by
  have h1 : x + d - h / 2 = x + (d - h / 2) := by ring
  have h2 : x + d + h / 2 = x + (d + h / 2) := by ring
  rw [cellAvgCentered_def, h1, h2, ← intervalIntegral.integral_comp_add_left]

private lemma cellAvgCentered_sub_remainder {u : ℝ → ℝ} {x₀ r C : ℝ} {n : ℕ}
    (hC : 0 ≤ C) (hcont : ContinuousOn u (Set.Icc (x₀ - r) (x₀ + r)))
    (P : ℝ → ℝ) (hPcont : Continuous P)
    (hbound : ∀ s : ℝ, |s| ≤ r → |u (x₀ + s) - P s| ≤ C * |s| ^ (n + 1))
    {a b h : ℝ} (ha : |a| ≤ 3 / 2) (hb : |b| ≤ 3 / 2) (hba : |b - a| = 1)
    (hh_le : |h| ≤ (2 / 3 : ℝ) * r) :
    |(∫ t in (a * h)..(b * h), u (x₀ + t)) - (∫ t in (a * h)..(b * h), P t)| ≤
      C * (3 / 2 : ℝ) ^ (n + 1) * |h| ^ (n + 2) := by
  have hsub_Icc : Set.uIcc (a * h) (b * h) ⊆ Set.Icc (-r) r := fun t ht ↦ by
    have hta : |a * h| ≤ r := by
      rw [abs_mul]
      calc |a| * |h| ≤ (3 / 2 : ℝ) * ((2 / 3 : ℝ) * r) := mul_le_mul ha hh_le (abs_nonneg _)
            (by norm_num)
        _ = r := by ring
    have htb : |b * h| ≤ r := by
      rw [abs_mul]
      calc |b| * |h| ≤ (3 / 2 : ℝ) * ((2 / 3 : ℝ) * r) := mul_le_mul hb hh_le (abs_nonneg _)
            (by norm_num)
        _ = r := by ring
    exact Set.uIcc_subset_Icc (abs_le.mp hta) (abs_le.mp htb) ht
  have hu_int : IntervalIntegrable (fun t ↦ u (x₀ + t)) MeasureTheory.volume (a * h) (b * h) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine hcont.comp (continuous_const_add x₀).continuousOn fun t ht ↦ ?_
    rcases hsub_Icc ht with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hP_int : IntervalIntegrable P MeasureTheory.volume (a * h) (b * h) :=
    hPcont.intervalIntegrable (a * h) (b * h)
  rw [← intervalIntegral.integral_sub hu_int hP_int]
  have hnorm_le : ∀ t ∈ Set.uIoc (a * h) (b * h),
      ‖u (x₀ + t) - P t‖ ≤ C * ((3 / 2 : ℝ) * |h|) ^ (n + 1) := fun t ht ↦ by
    have ht_uIcc : t ∈ Set.uIcc (a * h) (b * h) := Set.uIoc_subset_uIcc ht
    have ht_max : |t| ≤ max |a * h| |b * h| := by
      rcases Set.mem_uIcc.mp ht_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_le.mpr ⟨le_trans (neg_le_neg (le_max_left _ _))
          (le_trans (neg_abs_le _) h1), le_trans h2 (le_trans (le_abs_self _) (le_max_right _ _))⟩
      · exact abs_le.mpr ⟨le_trans (neg_le_neg (le_max_right _ _))
          (le_trans (neg_abs_le _) h1), le_trans h2 (le_trans (le_abs_self _) (le_max_left _ _))⟩
    have ht_scaled : |t| ≤ (3 / 2 : ℝ) * |h| := by
      refine ht_max.trans (max_le ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg h)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg h)
    have ht_r : |t| ≤ r := ht_scaled.trans (by linarith)
    rw [Real.norm_eq_abs]
    refine (hbound t ht_r).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht_scaled _) hC
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
  rw [Real.norm_eq_abs] at hint_le
  have hlen : |b * h - a * h| = |h| := by
    rw [← sub_mul, abs_mul, hba, one_mul]
  rw [hlen] at hint_le
  refine hint_le.trans_eq ?_
  rw [mul_pow]
  ring

private lemma cellAvg_poly_diff_right (c₀ c₁ c₂ c₃ h : ℝ) :
    let P : ℝ → ℝ := fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3
    h⁻¹ * ((∫ t in ((1 / 2 : ℝ) * h)..((3 / 2 : ℝ) * h), P t) -
      (∫ t in ((-1 / 2 : ℝ) * h)..((1 / 2 : ℝ) * h), P t)) =
      c₁ * h + c₂ * h ^ 2 + (5 / 4 : ℝ) * c₃ * h ^ 3 := by
  intro P
  have hint : ∀ a b : ℝ, ∫ t in a..b, P t =
      c₀ * (b - a) + c₁ * ((b ^ 2 - a ^ 2) / 2) + c₂ * ((b ^ 3 - a ^ 3) / 3) +
        c₃ * ((b ^ 4 - a ^ 4) / 4) := fun a b ↦ by
    have hpeq : (fun t : ℝ ↦ P t) =
        fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + 0 * t ^ 4 := by
      funext t; dsimp only [P]; ring
    rw [hpeq, intervalIntegral_poly4]; ring
  rw [hint, hint]
  by_cases hh : h = 0
  · subst hh; simp
  · field_simp [hh]; ring

private lemma cellAvg_poly_diff_left (c₀ c₁ c₂ c₃ h : ℝ) :
    let P : ℝ → ℝ := fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3
    h⁻¹ * ((∫ t in ((-1 / 2 : ℝ) * h)..((1 / 2 : ℝ) * h), P t) -
      (∫ t in ((-3 / 2 : ℝ) * h)..((-1 / 2 : ℝ) * h), P t)) =
      c₁ * h - c₂ * h ^ 2 + (5 / 4 : ℝ) * c₃ * h ^ 3 := by
  intro P
  have hint : ∀ a b : ℝ, ∫ t in a..b, P t =
      c₀ * (b - a) + c₁ * ((b ^ 2 - a ^ 2) / 2) + c₂ * ((b ^ 3 - a ^ 3) / 3) +
        c₃ * ((b ^ 4 - a ^ 4) / 4) := fun a b ↦ by
    have hpeq : (fun t : ℝ ↦ P t) =
        fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + 0 * t ^ 4 := by
      funext t; dsimp only [P]; ring
    rw [hpeq, intervalIntegral_poly4]; ring
  rw [hint, hint]
  by_cases hh : h = 0
  · subst hh; simp
  · field_simp [hh]; ring

private lemma cellAvg_interval_err {u P : ℝ → ℝ} {x₀ r C : ℝ} {n : ℕ}
    (hC : 0 ≤ C) (hcont : ContinuousOn u (Set.Icc (x₀ - r) (x₀ + r))) (hPcont : Continuous P)
    (hbound : ∀ s : ℝ, |s| ≤ r → |u (x₀ + s) - P s| ≤ C * |s| ^ (n + 1))
    {α β h : ℝ} (hα : |α| ≤ 3 / 2) (hβ : |β| ≤ 3 / 2) (hβα : |β - α| = 1)
    (hh : |h| ≤ (2 / 3 : ℝ) * r) :
    |(∫ t in (α * h)..(β * h), u (x₀ + t)) - (∫ t in (α * h)..(β * h), P t)| ≤
      C * (3 / 2 : ℝ) ^ (n + 1) * |h| ^ (n + 2) :=
  cellAvgCentered_sub_remainder hC hcont P hPcont hbound hα hβ hβα hh

private lemma cellAvg_diff_bound_of_taylor {u : ℝ → ℝ} {x₀ r C c₀ c₁ c₂ c₃ : ℝ} {n : ℕ}
    (hr : 0 < r) (hC : 0 ≤ C) (hcont : ContinuousOn u (Set.Icc (x₀ - r) (x₀ + r)))
    (hbound : ∀ s : ℝ, |s| ≤ r →
      |u (x₀ + s) - (c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3)| ≤ C * |s| ^ (n + 1)) :
    (fun h : ℝ ↦ (cellAvgCentered u x₀ h - cellAvgCentered u (x₀ - h) h) / h -
        (c₁ - c₂ * h + (5 / 4 : ℝ) * c₃ * h ^ 2)) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ n) ∧
    (fun h : ℝ ↦ (cellAvgCentered u (x₀ + h) h - cellAvgCentered u x₀ h) / h -
        (c₁ + c₂ * h + (5 / 4 : ℝ) * c₃ * h ^ 2)) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ n) := by
  let P : ℝ → ℝ := fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3
  have hPcont : Continuous P := by fun_prop
  let K : ℝ := 2 * C * (3 / 2 : ℝ) ^ (n + 1)
  have hr' : 0 < (2 / 3 : ℝ) * r := by positivity
  have hc_int : ∀ h : ℝ, cellAvgCentered u x₀ h =
      h⁻¹ * ∫ t in ((-1 / 2 : ℝ) * h)..((1 / 2 : ℝ) * h), u (x₀ + t) := fun h ↦ by
    have h0 : cellAvgCentered u x₀ h =
        h⁻¹ * ∫ t in (0 - h / 2)..(0 + h / 2), u (x₀ + t) := by
      simpa only [add_zero] using cellAvgCentered_shift u x₀ 0 h
    rw [h0, show (0 : ℝ) - h / 2 = (-1 / 2 : ℝ) * h by ring,
      show (0 : ℝ) + h / 2 = (1 / 2 : ℝ) * h by ring]
  have hcomb : ∀ h : ℝ, h ≠ 0 → |h| ≤ (2 / 3 : ℝ) * r →
      ∀ a₁ b₁ a₂ b₂ : ℝ, |a₁| ≤ 3 / 2 → |b₁| ≤ 3 / 2 → |b₁ - a₁| = 1 →
        |a₂| ≤ 3 / 2 → |b₂| ≤ 3 / 2 → |b₂ - a₂| = 1 →
        |(((∫ t in (a₁ * h)..(b₁ * h), u (x₀ + t)) - (∫ t in (a₁ * h)..(b₁ * h), P t)) -
         ((∫ t in (a₂ * h)..(b₂ * h), u (x₀ + t)) - (∫ t in (a₂ * h)..(b₂ * h), P t))) /
          h ^ 2| ≤ K * |h ^ n| := by
    intro h hh hh_le a₁ b₁ a₂ b₂ ha₁ hb₁ hba₁ ha₂ hb₂ hba₂
    have hb1 := cellAvg_interval_err hC hcont hPcont hbound ha₁ hb₁ hba₁ hh_le
    have hb2 := cellAvg_interval_err hC hcont hPcont hbound ha₂ hb₂ hba₂ hh_le
    rw [abs_div, div_le_iff₀ (abs_pos.mpr (pow_ne_zero 2 hh))]
    calc |(((∫ t in (a₁ * h)..(b₁ * h), u (x₀ + t)) - (∫ t in (a₁ * h)..(b₁ * h), P t)) -
            ((∫ t in (a₂ * h)..(b₂ * h), u (x₀ + t)) - (∫ t in (a₂ * h)..(b₂ * h), P t)))|
        ≤ |(∫ t in (a₁ * h)..(b₁ * h), u (x₀ + t)) - (∫ t in (a₁ * h)..(b₁ * h), P t)| +
          |(∫ t in (a₂ * h)..(b₂ * h), u (x₀ + t)) - (∫ t in (a₂ * h)..(b₂ * h), P t)| :=
          abs_sub _ _
      _ ≤ C * (3 / 2 : ℝ) ^ (n + 1) * |h| ^ (n + 2) +
            C * (3 / 2 : ℝ) ^ (n + 1) * |h| ^ (n + 2) := add_le_add hb1 hb2
      _ = K * |h ^ n| * |h ^ 2| := by
          rw [abs_pow, abs_pow]; dsimp only [K]; rw [pow_add]; ring
  constructor
  · refine isBigONhdsNEOfBound ⟨(2 / 3 : ℝ) * r, hr', K, fun h hh hh_le ↦ ?_⟩
    have hl : cellAvgCentered u (x₀ - h) h =
        h⁻¹ * ∫ t in ((-3 / 2 : ℝ) * h)..((-1 / 2 : ℝ) * h), u (x₀ + t) := by
      have h0 : cellAvgCentered u (x₀ - h) h =
          h⁻¹ * ∫ t in (-h - h / 2)..(-h + h / 2), u (x₀ + t) := by
        simpa only [sub_eq_add_neg] using cellAvgCentered_shift u x₀ (-h) h
      rw [h0, show -h - h / 2 = (-3 / 2 : ℝ) * h by ring,
        show -h + h / 2 = (-1 / 2 : ℝ) * h by ring]
    have hpoly := cellAvg_poly_diff_left c₀ c₁ c₂ c₃ h
    have hsplit : (cellAvgCentered u x₀ h - cellAvgCentered u (x₀ - h) h) / h -
        (c₁ - c₂ * h + (5 / 4 : ℝ) * c₃ * h ^ 2) =
        (((∫ t in ((-1 / 2 : ℝ) * h)..((1 / 2 : ℝ) * h), u (x₀ + t)) -
          (∫ t in ((-1 / 2 : ℝ) * h)..((1 / 2 : ℝ) * h), P t)) -
         ((∫ t in ((-3 / 2 : ℝ) * h)..((-1 / 2 : ℝ) * h), u (x₀ + t)) -
          (∫ t in ((-3 / 2 : ℝ) * h)..((-1 / 2 : ℝ) * h), P t))) / h ^ 2 := by
      rw [hc_int h, hl]
      have hpoly_mul : c₁ - c₂ * h + (5 / 4 : ℝ) * c₃ * h ^ 2 =
          (h⁻¹ * ((∫ t in ((-1 / 2 : ℝ) * h)..((1 / 2 : ℝ) * h), P t) -
            (∫ t in ((-3 / 2 : ℝ) * h)..((-1 / 2 : ℝ) * h), P t))) / h := by
        rw [hpoly]; field_simp [hh]
      rw [hpoly_mul]; field_simp [hh]; ring
    rw [hsplit]
    exact hcomb h hh hh_le (-1 / 2) (1 / 2) (-3 / 2) (-1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine isBigONhdsNEOfBound ⟨(2 / 3 : ℝ) * r, hr', K, fun h hh hh_le ↦ ?_⟩
    have hr_int : cellAvgCentered u (x₀ + h) h =
        h⁻¹ * ∫ t in ((1 / 2 : ℝ) * h)..((3 / 2 : ℝ) * h), u (x₀ + t) := by
      rw [cellAvgCentered_shift u x₀ h h, show h - h / 2 = (1 / 2 : ℝ) * h by ring,
        show h + h / 2 = (3 / 2 : ℝ) * h by ring]
    have hpoly := cellAvg_poly_diff_right c₀ c₁ c₂ c₃ h
    have hsplit : (cellAvgCentered u (x₀ + h) h - cellAvgCentered u x₀ h) / h -
        (c₁ + c₂ * h + (5 / 4 : ℝ) * c₃ * h ^ 2) =
        (((∫ t in ((1 / 2 : ℝ) * h)..((3 / 2 : ℝ) * h), u (x₀ + t)) -
          (∫ t in ((1 / 2 : ℝ) * h)..((3 / 2 : ℝ) * h), P t)) -
         ((∫ t in ((-1 / 2 : ℝ) * h)..((1 / 2 : ℝ) * h), u (x₀ + t)) -
          (∫ t in ((-1 / 2 : ℝ) * h)..((1 / 2 : ℝ) * h), P t))) / h ^ 2 := by
      rw [hr_int, hc_int h]
      have hpoly_mul : c₁ + c₂ * h + (5 / 4 : ℝ) * c₃ * h ^ 2 =
          (h⁻¹ * ((∫ t in ((1 / 2 : ℝ) * h)..((3 / 2 : ℝ) * h), P t) -
            (∫ t in ((-1 / 2 : ℝ) * h)..((1 / 2 : ℝ) * h), P t))) / h := by
        rw [hpoly]; field_simp [hh]
      rw [hpoly_mul]; field_simp [hh]; ring
    rw [hsplit]
    exact hcomb h hh hh_le (1 / 2) (3 / 2) (-1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Repaired third-order Taylor expansion for the cell-average van Albada numerical derivative: if
$u$ is $C^4$ at $x$ and $u'(x) \neq 0$, then
$\psi_{\mathrm{vA}}(\partial_x^- \bar{u}(x), \partial_x^+ \bar{u}(x)) =
u'(x) + \bigl(\frac{5}{24} u'''(x) - \frac{1}{2} \frac{(u''(x))^2}{u'(x)}\bigr)\,\Delta x^2 +
O(\Delta x^3)$ as $\Delta x \to 0$ ($\Delta x \neq 0$). -/
theorem vaCellAvgDeriv_isBigO_cube {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 4 u x)
    (hderiv : deriv u x ≠ 0) :
    (fun h : ℝ ↦ vaCellAvgDeriv u x h -
      (deriv u x + ((5 / 24 : ℝ) * iteratedDeriv 3 u x -
        (1 / 2 : ℝ) * (iteratedDeriv 2 u x) ^ 2 / deriv u x) * h ^ 2)) =O[𝓝[≠] (0 : ℝ)]
      fun h : ℝ ↦ h ^ 3 := by
  obtain ⟨r, hr, C, hC, hcont, hbound⟩ :=
    taylorBoundOfContDiffAt (n := 3) (by simpa using hu)
  have hbound' : ∀ s : ℝ, |s| ≤ r →
      |u (x + s) - (u x + deriv u x * s + (iteratedDeriv 2 u x / 2) * s ^ 2 +
        ((1 / 6 : ℝ) * iteratedDeriv 3 u x) * s ^ 3)| ≤ C * |s| ^ (3 + 1) := fun s hs ↦ by
    have hpoly : ∑ k ∈ Finset.range 4,
        ((Nat.factorial k : ℝ)⁻¹ * s ^ k) * iteratedDeriv k u x =
        u x + deriv u x * s + (iteratedDeriv 2 u x / 2) * s ^ 2 +
          ((1 / 6 : ℝ) * iteratedDeriv 3 u x) * s ^ 3 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.cast_one, Nat.cast_mul, inv_one, pow_zero, pow_one, mul_one,
        iteratedDeriv_zero, iteratedDeriv_one]
      norm_num
      ring
    simpa [hpoly] using hbound s hs
  obtain ⟨ha, hb⟩ := cellAvg_diff_bound_of_taylor hr hC hcont hbound'
  have hmain := vanAlbadaTaylorAsymptotic hderiv ha hb
  refine hmain.congr' (Filter.Eventually.of_forall fun h ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only
  rw [← vaCellAvgDeriv_def]
  have hc3 : (5 / 4 : ℝ) * ((1 / 6 : ℝ) * iteratedDeriv 3 u x) =
      (5 / 24 : ℝ) * iteratedDeriv 3 u x := by ring
  have hc2 : 2 * (iteratedDeriv 2 u x / 2) ^ 2 / deriv u x =
      (1 / 2 : ℝ) * (iteratedDeriv 2 u x) ^ 2 / deriv u x := by ring
  rw [hc3, hc2]

/-- Second-order spatial accuracy of the cell-average van Albada numerical derivative: if $u$ is
$C^3$ at $x$ and $u'(x) \neq 0$, then
$\psi_{\mathrm{vA}}(\partial_x^- \bar{u}(x), \partial_x^+ \bar{u}(x)) - u'(x) = O(\Delta x^2)$
as $\Delta x \to 0$ ($\Delta x \neq 0$). -/
theorem vaCellAvgDeriv_second_order {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 3 u x)
    (hderiv : deriv u x ≠ 0) :
    (fun h : ℝ ↦ vaCellAvgDeriv u x h - deriv u x) =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ 2 := by
  obtain ⟨r, hr, C, hC, hcont, hbound⟩ :=
    taylorBoundOfContDiffAt (n := 2) (by simpa using hu)
  have hbound' : ∀ s : ℝ, |s| ≤ r →
      |u (x + s) - (u x + deriv u x * s + (iteratedDeriv 2 u x / 2) * s ^ 2 +
        0 * s ^ 3)| ≤ C * |s| ^ (2 + 1) := fun s hs ↦ by
    have hpoly : ∑ k ∈ Finset.range 3,
        ((Nat.factorial k : ℝ)⁻¹ * s ^ k) * iteratedDeriv k u x =
        u x + deriv u x * s + (iteratedDeriv 2 u x / 2) * s ^ 2 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.cast_one, Nat.cast_mul, inv_one, pow_zero, pow_one, mul_one,
        iteratedDeriv_zero, iteratedDeriv_one]
      norm_num
      ring
    simpa [hpoly] using hbound s hs
  obtain ⟨ha, hb⟩ := cellAvg_diff_bound_of_taylor hr hC hcont hbound'
  simp only [mul_zero, zero_mul, add_zero] at ha hb
  simpa only [vaCellAvgDeriv_def] using vanAlbadaSecondOrderAsymptotic hderiv ha hb

/-- Non-degenerate standing-hypothesis witness for `vaCellAvgDeriv_isBigO_cube` and
`vaCellAvgDeriv_second_order` (showing joint satisfiability of the $C^4$ and $u'(x) \neq 0$
hypotheses on $u(t) = \exp(t)$ at $x = 0$). -/
theorem exists_vaCellAvgDeriv_witness :
    ∃ u : ℝ → ℝ, ∃ x : ℝ, ContDiff ℝ 4 u ∧ ContDiffAt ℝ 4 u x ∧ deriv u x ≠ 0 ∧
      ((fun h : ℝ ↦ vaCellAvgDeriv u x h -
        (deriv u x + ((5 / 24 : ℝ) * iteratedDeriv 3 u x -
          (1 / 2 : ℝ) * (iteratedDeriv 2 u x) ^ 2 / deriv u x) * h ^ 2)) =O[𝓝[≠] (0 : ℝ)]
        fun h : ℝ ↦ h ^ 3) ∧
      ((fun h : ℝ ↦ vaCellAvgDeriv u x h - deriv u x) =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ 2) := by
  refine ⟨Real.exp, 0, Real.contDiff_exp, Real.contDiff_exp.contDiffAt, ?_, ?_, ?_⟩
  · simp
  · exact vaCellAvgDeriv_isBigO_cube Real.contDiff_exp.contDiffAt (by simp)
  · exact vaCellAvgDeriv_second_order Real.contDiff_exp.contDiffAt (by simp)

/-- Second-order cell-average MUSCL reconstruction accuracy away from critical points: if $u$ is
$C^3$ at $x_0$ with $u'(x_0) \neq 0$, then for sufficiently small
mesh width $h \neq 0$ and all $x$ in the cell $|x - x_0| \le |h| / 2$, the linear reconstruction
$\bar{u}(x_0, h) + \mathrm{vaCellAvgDeriv}\,u\,x_0\,h\,(x - x_0)$ approximates $u(x)$ with error
$O(h^2)$. -/
theorem musclLinearPoly_cellAvg_error_bound {u : ℝ → ℝ} {x₀ : ℝ}
    (hu : ContDiffAt ℝ 3 u x₀) (hderiv : deriv u x₀ ≠ 0) :
    ∃ r > 0, ∃ C ≥ 0, ∀ h x : ℝ, h ≠ 0 → |h| ≤ r → |x - x₀| ≤ |h| / 2 →
      |(cellAvgCentered u x₀ h + vaCellAvgDeriv u x₀ h * (x - x₀)) - u x| ≤ C * h ^ 2 := by
  have hO := vaCellAvgDeriv_second_order hu hderiv
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C₁, hC₁_ev⟩ := hO
  rw [_root_.eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC₁_ev
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hC₁_ev
  have hu2 : ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) u x₀ := by
    simpa using hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  obtain ⟨r₂, hr₂_pos, C₂, hC₂_nn, hcont, hb₂⟩ := taylorBoundOfContDiffAt (n := 1) hu2
  let r : ℝ := min (δ₁ / 2) (2 * r₂)
  have hr_pos : 0 < r := lt_min (half_pos hδ₁_pos) (by positivity)
  let C₁' : ℝ := max C₁ 0
  have hC₁'_nn : 0 ≤ C₁' := le_max_right C₁ 0
  let C : ℝ := C₁' * r / 2 + C₂ / 2
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨r, hr_pos, C, hC_nn, fun h x hh hh_le hx_le ↦ ?_⟩
  have hpoly : ∀ s : ℝ, ∑ k ∈ Finset.range 2,
      ((Nat.factorial k : ℝ)⁻¹ * s ^ k) * iteratedDeriv k u x₀ =
      u x₀ + deriv u x₀ * s := fun s ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one,
      iteratedDeriv_zero, iteratedDeriv_one]
    ring
  have hh_lt_δ₁ : dist h 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero]
    have : r ≤ δ₁ / 2 := min_le_left _ _
    linarith
  have hslope : |vaCellAvgDeriv u x₀ h - deriv u x₀| ≤ C₁' * h ^ 2 := by
    have h1 := hδ₁ hh_lt_δ₁ hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (sq_nonneg h))
  have hh_r2 : |h| / 2 ≤ r₂ := by
    have hr_le : r ≤ 2 * r₂ := min_le_right _ _
    linarith
  have hs_le : |x - x₀| ≤ r₂ := hx_le.trans hh_r2
  have htay : |u x - (u x₀ + deriv u x₀ * (x - x₀))| ≤ C₂ * |x - x₀| ^ 2 := by
    have hb := hb₂ (x - x₀) hs_le
    simpa [hpoly, add_sub_cancel] using hb
  have havg : |cellAvgCentered u x₀ h - u x₀| ≤ (C₂ / 4) * h ^ 2 := by
    let P : ℝ → ℝ := fun t ↦ u x₀ + deriv u x₀ * t
    have hP_int : ∫ t in (-h / 2)..(h / 2), P t = u x₀ * h := by
      have hpeq : P = fun t ↦ u x₀ + deriv u x₀ * t + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 := by
        funext t; dsimp only [P]; ring
      rw [hpeq, intervalIntegral_poly4]; ring
    have hsub_Icc : Set.uIcc (-h / 2) (h / 2) ⊆ Set.Icc (-r₂) r₂ := fun t ht ↦ by
      have hlo : |-h / 2| ≤ r₂ := by rw [neg_div, abs_neg, abs_div, Nat.abs_ofNat]; exact hh_r2
      have hhi : |h / 2| ≤ r₂ := by rw [abs_div, Nat.abs_ofNat]; exact hh_r2
      exact Set.uIcc_subset_Icc (abs_le.mp hlo) (abs_le.mp hhi) ht
    have hu_int : IntervalIntegrable (fun t ↦ u (x₀ + t)) MeasureTheory.volume
        (-h / 2) (h / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hcont.comp (continuous_const_add x₀).continuousOn fun t ht ↦ ?_
      rcases hsub_Icc ht with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    have hP_integrable : IntervalIntegrable P MeasureTheory.volume (-h / 2) (h / 2) :=
      (by fun_prop : Continuous P).intervalIntegrable _ _
    have havg_eq : cellAvgCentered u x₀ h - u x₀ =
        h⁻¹ * ∫ t in (-h / 2)..(h / 2), (u (x₀ + t) - P t) := by
      have hshift : cellAvgCentered u x₀ h =
          h⁻¹ * ∫ t in (-h / 2)..(h / 2), u (x₀ + t) := by
        simpa [add_zero, zero_sub, zero_add, neg_div] using cellAvgCentered_shift u x₀ 0 h
      rw [hshift, intervalIntegral.integral_sub hu_int hP_integrable, hP_int, mul_sub,
        mul_left_comm, inv_mul_cancel₀ hh, mul_one]
    have hnorm_le : ∀ t ∈ Set.uIoc (-h / 2) (h / 2),
        ‖u (x₀ + t) - P t‖ ≤ C₂ * (|h| / 2) ^ 2 := fun t ht ↦ by
      have ht_uIcc := Set.uIoc_subset_uIcc ht
      have ht_le : |t| ≤ |h| / 2 := by
        have h1 : |-h / 2| = |h| / 2 := by rw [neg_div, abs_neg, abs_div, Nat.abs_ofNat]
        have h2 : |h / 2| = |h| / 2 := by rw [abs_div, Nat.abs_ofNat]
        rcases Set.mem_uIcc.mp ht_uIcc with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact abs_le.mpr ⟨by linarith [neg_abs_le (-h / 2)], by linarith [le_abs_self (h / 2)]⟩
        · exact abs_le.mpr ⟨by linarith [neg_abs_le (h / 2)], by linarith [le_abs_self (-h / 2)]⟩
      have ht_r2 : |t| ≤ r₂ := ht_le.trans hh_r2
      have hbt := hb₂ t ht_r2
      rw [hpoly t] at hbt
      rw [Real.norm_eq_abs]
      exact hbt.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht_le 2) hC₂_nn)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
    rw [Real.norm_eq_abs, show h / 2 - -h / 2 = h by ring] at hint_le
    rw [havg_eq, abs_mul, abs_inv]
    calc |h|⁻¹ * |∫ t in (-h / 2)..(h / 2), (u (x₀ + t) - P t)|
        ≤ |h|⁻¹ * (C₂ * (|h| / 2) ^ 2 * |h|) := by gcongr
      _ = (C₂ / 4) * (|h|⁻¹ * |h|) * |h| ^ 2 := by ring
      _ = (C₂ / 4) * h ^ 2 := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr hh), mul_one, sq_abs]
  have hsplit : (cellAvgCentered u x₀ h + vaCellAvgDeriv u x₀ h * (x - x₀)) - u x =
      (cellAvgCentered u x₀ h - u x₀) +
        ((vaCellAvgDeriv u x₀ h - deriv u x₀) * (x - x₀) -
          (u x - (u x₀ + deriv u x₀ * (x - x₀)))) := by ring
  rw [hsplit]
  calc |(cellAvgCentered u x₀ h - u x₀) +
          ((vaCellAvgDeriv u x₀ h - deriv u x₀) * (x - x₀) -
            (u x - (u x₀ + deriv u x₀ * (x - x₀))))|
      ≤ |cellAvgCentered u x₀ h - u x₀| +
          |(vaCellAvgDeriv u x₀ h - deriv u x₀) * (x - x₀) -
            (u x - (u x₀ + deriv u x₀ * (x - x₀)))| := abs_add_le _ _
    _ ≤ |cellAvgCentered u x₀ h - u x₀| +
          (|vaCellAvgDeriv u x₀ h - deriv u x₀| * |x - x₀| +
            |u x - (u x₀ + deriv u x₀ * (x - x₀))|) := by
          gcongr
          calc |(vaCellAvgDeriv u x₀ h - deriv u x₀) * (x - x₀) -
                  (u x - (u x₀ + deriv u x₀ * (x - x₀)))|
              ≤ |(vaCellAvgDeriv u x₀ h - deriv u x₀) * (x - x₀)| +
                  |u x - (u x₀ + deriv u x₀ * (x - x₀))| := abs_sub _ _
            _ = |vaCellAvgDeriv u x₀ h - deriv u x₀| * |x - x₀| +
                  |u x - (u x₀ + deriv u x₀ * (x - x₀))| := by rw [abs_mul]
    _ ≤ (C₂ / 4) * h ^ 2 + ((C₁' * h ^ 2) * (r / 2) + C₂ * (|h| / 2) ^ 2) := by
          have hx_r : |x - x₀| ≤ r / 2 := by linarith
          have h1 : |vaCellAvgDeriv u x₀ h - deriv u x₀| * |x - x₀| ≤ (C₁' * h ^ 2) * (r / 2) :=
            mul_le_mul hslope hx_r (abs_nonneg _) (by positivity)
          have h2 : C₂ * |x - x₀| ^ 2 ≤ C₂ * (|h| / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx_le 2) hC₂_nn
          linarith
    _ = C * h ^ 2 := by
          rw [div_pow, sq_abs]
          dsimp only [C]; ring

end CellAverageAccuracy

/-! ### 2. Explicit Counterexamples and Universal Refutation of `\label{eq:VA-cell}` -/

section Counterexamples

private lemma not_isBigO_cube_of_tendsto_div_sq {f : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (htend : Filter.Tendsto (fun h : ℝ ↦ f h / h ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 L)) :
    ¬ (f =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ 3) := by
  intro hO
  have hO_div : (fun h : ℝ ↦ f h / h ^ 2) =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h := by
    have hinv : (fun h : ℝ ↦ (h ^ 2)⁻¹) =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ (h ^ 2)⁻¹ :=
      Asymptotics.isBigO_refl _ _
    have hmul := hO.mul hinv
    refine hmul.congr' Filter.EventuallyEq.rfl ?_
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨{(0 : ℝ)}ᶜ, self_mem_nhdsWithin, fun h hh ↦ ?_⟩
    have hh' : h ≠ 0 := hh
    dsimp only
    field_simp [hh']
  have h0 : Filter.Tendsto (fun h : ℝ ↦ f h / h ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    hO_div.trans_tendsto (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
  exact hL (tendsto_nhds_unique htend h0)

private lemma cellAvgCentered_poly_zero (c₁ c₂ c₃ c₄ x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    cellAvgCentered (fun t : ℝ ↦ c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4) x h =
      c₁ * x + c₂ * (x ^ 2 + h ^ 2 / 12) +
        c₃ * (x ^ 3 + x * h ^ 2 / 4) +
        c₄ * (x ^ 4 + x ^ 2 * h ^ 2 / 2 + h ^ 4 / 80) := by
  rw [cellAvgCentered_def]
  have hpeq : (fun t : ℝ ↦ c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4) =
      fun t ↦ 0 + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 := by
    funext t; ring
  rw [hpeq, intervalIntegral_poly4]
  field_simp [hh]
  ring

/-- Exact closed-form evaluation of `vaCellAvgDeriv` for $u(t) = t + t^3$ at $x = 0$: for any
$h \neq 0$, `vaCellAvgDeriv (fun t ↦ t + t ^ 3) 0 h = 1 + (5 / 4) * h ^ 2`. -/
theorem vaCellAvgDeriv_cubic_eq {h : ℝ} (hh : h ≠ 0) :
    vaCellAvgDeriv (fun t : ℝ ↦ t + t ^ 3) 0 h = 1 + (5 / 4 : ℝ) * h ^ 2 := by
  have hfun : (fun t : ℝ ↦ t + t ^ 3) =
      fun t ↦ 1 * t + 0 * t ^ 2 + 1 * t ^ 3 + 0 * t ^ 4 := by
    funext t; ring
  rw [vaCellAvgDeriv_def, hfun, cellAvgCentered_poly_zero 1 0 1 0 0 hh,
    cellAvgCentered_poly_zero 1 0 1 0 (0 - h) hh,
    cellAvgCentered_poly_zero 1 0 1 0 (0 + h) hh]
  have hl : ((1 * 0 + 0 * (0 ^ 2 + h ^ 2 / 12) + 1 * (0 ^ 3 + 0 * h ^ 2 / 4) +
      0 * (0 ^ 4 + 0 ^ 2 * h ^ 2 / 2 + h ^ 4 / 80)) -
      (1 * (0 - h) + 0 * ((0 - h) ^ 2 + h ^ 2 / 12) + 1 * ((0 - h) ^ 3 + (0 - h) * h ^ 2 / 4) +
      0 * ((0 - h) ^ 4 + (0 - h) ^ 2 * h ^ 2 / 2 + h ^ 4 / 80))) / h = 1 + (5 / 4 : ℝ) * h ^ 2 := by
    field_simp [hh]; ring
  have hr : ((1 * (0 + h) + 0 * ((0 + h) ^ 2 + h ^ 2 / 12) +
      1 * ((0 + h) ^ 3 + (0 + h) * h ^ 2 / 4) +
      0 * ((0 + h) ^ 4 + (0 + h) ^ 2 * h ^ 2 / 2 + h ^ 4 / 80)) -
      (1 * 0 + 0 * (0 ^ 2 + h ^ 2 / 12) + 1 * (0 ^ 3 + 0 * h ^ 2 / 4) +
      0 * (0 ^ 4 + 0 ^ 2 * h ^ 2 / 2 + h ^ 4 / 80))) / h = 1 + (5 / 4 : ℝ) * h ^ 2 := by
    field_simp [hh]; ring
  rw [hl, hr, vanAlbada_self]

/-- Counterexample on $u(t) = t + t^3$ ($u'(0) = 1 \neq 0$, $u''(0) = 0$, $u'''(0) = 6$,
$u^{(4)}(0) = 0$) refuting the $\frac{1}{6} u''' + \frac{1}{24} u^{(4)}$ coefficients in the
paper's cell-average formula: the true $\Delta x^2$ coefficient is $\frac{5}{4}$ rather than $1$,
leaving a $\frac{1}{4}\Delta x^2 \neq O(\Delta x^3)$ discrepancy. -/
theorem not_vaCellAvgDeriv_paper_formula_cubic :
    deriv (fun t : ℝ ↦ t + t ^ 3) 0 = 1 ∧
      iteratedDeriv 2 (fun t : ℝ ↦ t + t ^ 3) 0 = 0 ∧
      iteratedDeriv 3 (fun t : ℝ ↦ t + t ^ 3) 0 = 6 ∧
      iteratedDeriv 4 (fun t : ℝ ↦ t + t ^ 3) 0 = 0 ∧
      ¬ ((fun h : ℝ ↦ vaCellAvgDeriv (fun t : ℝ ↦ t + t ^ 3) 0 h -
          (deriv (fun t : ℝ ↦ t + t ^ 3) 0 +
            ((1 / 6 : ℝ) * iteratedDeriv 3 (fun t : ℝ ↦ t + t ^ 3) 0 +
              (1 / 24 : ℝ) * iteratedDeriv 4 (fun t : ℝ ↦ t + t ^ 3) 0 -
              (1 / 2 : ℝ) * iteratedDeriv 2 (fun t : ℝ ↦ t + t ^ 3) 0 /
                deriv (fun t : ℝ ↦ t + t ^ 3) 0) * h ^ 2)) =O[𝓝[≠] (0 : ℝ)]
          fun h : ℝ ↦ h ^ 3) := by
  have hd : ∀ k : ℕ, iteratedDeriv k (fun t : ℝ ↦ t + t ^ 3) 0 =
      (if k = 1 then 1 else 0) + (if k = 3 then 6 else 0) := fun k ↦ by
    rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_fun_id_zero,
      iteratedDeriv_fun_pow_zero]
    norm_num
  have hd1 : deriv (fun t : ℝ ↦ t + t ^ 3) 0 = 1 := by simp
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t + t ^ 3) 0 = 0 := by simpa using hd 2
  have hd3 : iteratedDeriv 3 (fun t : ℝ ↦ t + t ^ 3) 0 = 6 := by simpa using hd 3
  have hd4 : iteratedDeriv 4 (fun t : ℝ ↦ t + t ^ 3) 0 = 0 := by simpa using hd 4
  refine ⟨hd1, hd2, hd3, hd4, ?_⟩
  rw [hd1, hd2, hd3, hd4]
  refine not_isBigO_cube_of_tendsto_div_sq (L := (1 / 4 : ℝ)) (by norm_num) ?_
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨{(0 : ℝ)}ᶜ, self_mem_nhdsWithin, fun h hh ↦ ?_⟩
  have hh' : h ≠ 0 := hh
  dsimp only
  rw [vaCellAvgDeriv_cubic_eq hh']
  field_simp [hh']
  ring

/-- Exact closed-form evaluation of `vaCellAvgDeriv` for $u(t) = t + t^4$ at $x = 0$: for any
$h \neq 0$,
`vaCellAvgDeriv (fun t ↦ t + t ^ 4) 0 h = (1 - (9 / 4) * h ^ 6) / (1 + (9 / 4) * h ^ 6)`. -/
theorem vaCellAvgDeriv_quartic_eq {h : ℝ} (hh : h ≠ 0) :
    vaCellAvgDeriv (fun t : ℝ ↦ t + t ^ 4) 0 h =
      (1 - (9 / 4 : ℝ) * h ^ 6) / (1 + (9 / 4 : ℝ) * h ^ 6) := by
  have hfun : (fun t : ℝ ↦ t + t ^ 4) =
      fun t ↦ 1 * t + 0 * t ^ 2 + 0 * t ^ 3 + 1 * t ^ 4 := by
    funext t; ring
  rw [vaCellAvgDeriv_def, hfun, cellAvgCentered_poly_zero 1 0 0 1 0 hh,
    cellAvgCentered_poly_zero 1 0 0 1 (0 - h) hh,
    cellAvgCentered_poly_zero 1 0 0 1 (0 + h) hh]
  have hl : ((1 * 0 + 0 * (0 ^ 2 + h ^ 2 / 12) + 0 * (0 ^ 3 + 0 * h ^ 2 / 4) +
      1 * (0 ^ 4 + 0 ^ 2 * h ^ 2 / 2 + h ^ 4 / 80)) -
      (1 * (0 - h) + 0 * ((0 - h) ^ 2 + h ^ 2 / 12) + 0 * ((0 - h) ^ 3 + (0 - h) * h ^ 2 / 4) +
      1 * ((0 - h) ^ 4 + (0 - h) ^ 2 * h ^ 2 / 2 + h ^ 4 / 80))) / h = 1 - (3 / 2 : ℝ) * h ^ 3 := by
    field_simp [hh]; ring
  have hr : ((1 * (0 + h) + 0 * ((0 + h) ^ 2 + h ^ 2 / 12) +
      0 * ((0 + h) ^ 3 + (0 + h) * h ^ 2 / 4) +
      1 * ((0 + h) ^ 4 + (0 + h) ^ 2 * h ^ 2 / 2 + h ^ 4 / 80)) -
      (1 * 0 + 0 * (0 ^ 2 + h ^ 2 / 12) + 0 * (0 ^ 3 + 0 * h ^ 2 / 4) +
      1 * (0 ^ 4 + 0 ^ 2 * h ^ 2 / 2 + h ^ 4 / 80))) / h = 1 + (3 / 2 : ℝ) * h ^ 3 := by
    field_simp [hh]; ring
  rw [hl, hr, vanAlbada_def]
  have hden : (1 - (3 / 2 : ℝ) * h ^ 3) ^ 2 + (1 + (3 / 2 : ℝ) * h ^ 3) ^ 2 ≠ 0 := by
    have heq : (1 - (3 / 2 : ℝ) * h ^ 3) ^ 2 + (1 + (3 / 2 : ℝ) * h ^ 3) ^ 2 =
        2 + (9 / 2 : ℝ) * h ^ 6 := by ring
    rw [heq]
    positivity
  have hden2 : 1 + (9 / 4 : ℝ) * h ^ 6 ≠ 0 := by positivity
  rw [div_eq_div_iff hden hden2]
  ring

/-- Counterexample on $u(t) = t + t^4$ ($u'(0) = 1 \neq 0$, $u''(0) = 0$, $u'''(0) = 0$,
$u^{(4)}(0) = 24$) refuting the spurious $\frac{1}{24} u^{(4)}$ term in the paper's cell-average
formula: the true $\Delta x^2$ coefficient is $0$ rather than $1$, leaving a
$-\Delta x^2 + O(\Delta x^6) \neq O(\Delta x^3)$ discrepancy. -/
theorem not_vaCellAvgDeriv_paper_formula_quartic :
    deriv (fun t : ℝ ↦ t + t ^ 4) 0 = 1 ∧
      iteratedDeriv 2 (fun t : ℝ ↦ t + t ^ 4) 0 = 0 ∧
      iteratedDeriv 3 (fun t : ℝ ↦ t + t ^ 4) 0 = 0 ∧
      iteratedDeriv 4 (fun t : ℝ ↦ t + t ^ 4) 0 = 24 ∧
      ¬ ((fun h : ℝ ↦ vaCellAvgDeriv (fun t : ℝ ↦ t + t ^ 4) 0 h -
          (deriv (fun t : ℝ ↦ t + t ^ 4) 0 +
            ((1 / 6 : ℝ) * iteratedDeriv 3 (fun t : ℝ ↦ t + t ^ 4) 0 +
              (1 / 24 : ℝ) * iteratedDeriv 4 (fun t : ℝ ↦ t + t ^ 4) 0 -
              (1 / 2 : ℝ) * iteratedDeriv 2 (fun t : ℝ ↦ t + t ^ 4) 0 /
                deriv (fun t : ℝ ↦ t + t ^ 4) 0) * h ^ 2)) =O[𝓝[≠] (0 : ℝ)]
          fun h : ℝ ↦ h ^ 3) := by
  have hd : ∀ k : ℕ, iteratedDeriv k (fun t : ℝ ↦ t + t ^ 4) 0 =
      (if k = 1 then 1 else 0) + (if k = 4 then 24 else 0) := fun k ↦ by
    rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_fun_id_zero,
      iteratedDeriv_fun_pow_zero]
    norm_num
  have hd1 : deriv (fun t : ℝ ↦ t + t ^ 4) 0 = 1 := by simp
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t + t ^ 4) 0 = 0 := by simpa using hd 2
  have hd3 : iteratedDeriv 3 (fun t : ℝ ↦ t + t ^ 4) 0 = 0 := by simpa using hd 3
  have hd4 : iteratedDeriv 4 (fun t : ℝ ↦ t + t ^ 4) 0 = 24 := by simpa using hd 4
  refine ⟨hd1, hd2, hd3, hd4, ?_⟩
  rw [hd1, hd2, hd3, hd4]
  refine not_isBigO_cube_of_tendsto_div_sq (L := (-1 : ℝ)) (by norm_num) ?_
  have ht_lim : Filter.Tendsto (fun h : ℝ ↦ -1 - (9 / 2 : ℝ) * h ^ 4 / (1 + (9 / 4 : ℝ) * h ^ 6))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-1)) := by
    have hcont : ContinuousAt (fun h : ℝ ↦ -1 - (9 / 2 : ℝ) * h ^ 4 / (1 + (9 / 4 : ℝ) * h ^ 6))
        0 := by fun_prop (disch := norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ht_lim.congr' ?_
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨{(0 : ℝ)}ᶜ, self_mem_nhdsWithin, fun h hh ↦ ?_⟩
  have hh' : h ≠ 0 := hh
  dsimp only
  rw [vaCellAvgDeriv_quartic_eq hh']
  have hden : 1 + (9 / 4 : ℝ) * h ^ 6 ≠ 0 := by positivity
  field_simp [hh', hden]
  ring

/-- Exact closed-form evaluation of `vaCellAvgDeriv` for $u(t) = t + t^2$ at $x = 0$: for any
$h \neq 0$, `vaCellAvgDeriv (fun t ↦ t + t ^ 2) 0 h = (1 - h ^ 2) / (1 + h ^ 2)`. -/
theorem vaCellAvgDeriv_quadratic_eq {h : ℝ} (hh : h ≠ 0) :
    vaCellAvgDeriv (fun t : ℝ ↦ t + t ^ 2) 0 h = (1 - h ^ 2) / (1 + h ^ 2) := by
  have hfun : (fun t : ℝ ↦ t + t ^ 2) =
      fun t ↦ 1 * t + 1 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 := by
    funext t; ring
  rw [vaCellAvgDeriv_def, hfun, cellAvgCentered_poly_zero 1 1 0 0 0 hh,
    cellAvgCentered_poly_zero 1 1 0 0 (0 - h) hh,
    cellAvgCentered_poly_zero 1 1 0 0 (0 + h) hh]
  have hl : ((1 * 0 + 1 * (0 ^ 2 + h ^ 2 / 12) + 0 * (0 ^ 3 + 0 * h ^ 2 / 4) +
      0 * (0 ^ 4 + 0 ^ 2 * h ^ 2 / 2 + h ^ 4 / 80)) -
      (1 * (0 - h) + 1 * ((0 - h) ^ 2 + h ^ 2 / 12) + 0 * ((0 - h) ^ 3 + (0 - h) * h ^ 2 / 4) +
      0 * ((0 - h) ^ 4 + (0 - h) ^ 2 * h ^ 2 / 2 + h ^ 4 / 80))) / h = 1 - h := by
    field_simp [hh]; ring
  have hr : ((1 * (0 + h) + 1 * ((0 + h) ^ 2 + h ^ 2 / 12) +
      0 * ((0 + h) ^ 3 + (0 + h) * h ^ 2 / 4) +
      0 * ((0 + h) ^ 4 + (0 + h) ^ 2 * h ^ 2 / 2 + h ^ 4 / 80)) -
      (1 * 0 + 1 * (0 ^ 2 + h ^ 2 / 12) + 0 * (0 ^ 3 + 0 * h ^ 2 / 4) +
      0 * (0 ^ 4 + 0 ^ 2 * h ^ 2 / 2 + h ^ 4 / 80))) / h = 1 + h := by
    field_simp [hh]; ring
  rw [hl, hr, vanAlbada_def]
  have hden : (1 - h) ^ 2 + (1 + h) ^ 2 ≠ 0 := by
    have heq : (1 - h) ^ 2 + (1 + h) ^ 2 = 2 + 2 * h ^ 2 := by ring
    rw [heq]
    positivity
  have hden2 : 1 + h ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hden hden2]
  ring

/-- Counterexample on $u(t) = t + t^2$ ($u'(0) = 1 \neq 0$, $u''(0) = 2$, $u'''(0) = 0$,
$u^{(4)}(0) = 0$) refuting the unsquared $-\frac{1}{2} \frac{u''}{u'}$ term in the paper's
cell-average formula: the true $\Delta x^2$ coefficient is $-2$ rather than $-1$, leaving a
$-\Delta x^2 + O(\Delta x^4) \neq O(\Delta x^3)$ discrepancy. -/
theorem not_vaCellAvgDeriv_paper_formula_quadratic :
    deriv (fun t : ℝ ↦ t + t ^ 2) 0 = 1 ∧
      iteratedDeriv 2 (fun t : ℝ ↦ t + t ^ 2) 0 = 2 ∧
      iteratedDeriv 3 (fun t : ℝ ↦ t + t ^ 2) 0 = 0 ∧
      iteratedDeriv 4 (fun t : ℝ ↦ t + t ^ 2) 0 = 0 ∧
      ¬ ((fun h : ℝ ↦ vaCellAvgDeriv (fun t : ℝ ↦ t + t ^ 2) 0 h -
          (deriv (fun t : ℝ ↦ t + t ^ 2) 0 +
            ((1 / 6 : ℝ) * iteratedDeriv 3 (fun t : ℝ ↦ t + t ^ 2) 0 +
              (1 / 24 : ℝ) * iteratedDeriv 4 (fun t : ℝ ↦ t + t ^ 2) 0 -
              (1 / 2 : ℝ) * iteratedDeriv 2 (fun t : ℝ ↦ t + t ^ 2) 0 /
                deriv (fun t : ℝ ↦ t + t ^ 2) 0) * h ^ 2)) =O[𝓝[≠] (0 : ℝ)]
          fun h : ℝ ↦ h ^ 3) := by
  have hd : ∀ k : ℕ, iteratedDeriv k (fun t : ℝ ↦ t + t ^ 2) 0 =
      (if k = 1 then 1 else 0) + (if k = 2 then 2 else 0) := fun k ↦ by
    rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_fun_id_zero,
      iteratedDeriv_fun_pow_zero]
    norm_num
  have hd1 : deriv (fun t : ℝ ↦ t + t ^ 2) 0 = 1 := by simp
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t + t ^ 2) 0 = 2 := by simpa using hd 2
  have hd3 : iteratedDeriv 3 (fun t : ℝ ↦ t + t ^ 2) 0 = 0 := by simpa using hd 3
  have hd4 : iteratedDeriv 4 (fun t : ℝ ↦ t + t ^ 2) 0 = 0 := by simpa using hd 4
  refine ⟨hd1, hd2, hd3, hd4, ?_⟩
  rw [hd1, hd2, hd3, hd4]
  refine not_isBigO_cube_of_tendsto_div_sq (L := (-1 : ℝ)) (by norm_num) ?_
  have ht_lim : Filter.Tendsto (fun h : ℝ ↦ (-1 + h ^ 2) / (1 + h ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-1)) := by
    have hcont : ContinuousAt (fun h : ℝ ↦ (-1 + h ^ 2) / (1 + h ^ 2)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ht_lim.congr' ?_
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨{(0 : ℝ)}ᶜ, self_mem_nhdsWithin, fun h hh ↦ ?_⟩
  have hh' : h ≠ 0 := hh
  dsimp only
  rw [vaCellAvgDeriv_quadratic_eq hh']
  have hden : 1 + h ^ 2 ≠ 0 := by positivity
  field_simp [hh', hden]
  ring

/-- Universal refutation of the literal cell-average Taylor expansion `\label{eq:VA-cell}` in
Section 3.1 of `arXiv:2304.00437v2`: it is false that for every $C^4$ function $u : \mathbb{R} \to
\mathbb{R}$ and every point $x \in \mathbb{R}$ with $u'(x) \neq 0$,
$\psi_{\mathrm{vA}}(\partial_x^- \bar{u}(x), \partial_x^+ \bar{u}(x)) =
u'(x) + \bigl(\frac{1}{6} u'''(x) + \frac{1}{24} u^{(4)}(x) -
\frac{1}{2} \frac{u''(x)}{u'(x)}\bigr)\,\Delta x^2 + O(\Delta x^3)$. -/
theorem not_forall_vaCellAvgDeriv_paper_formula :
    ¬ (∀ u : ℝ → ℝ, ∀ x : ℝ, ContDiff ℝ 4 u → deriv u x ≠ 0 →
      (fun h : ℝ ↦ vaCellAvgDeriv u x h -
        (deriv u x + ((1 / 6 : ℝ) * iteratedDeriv 3 u x +
          (1 / 24 : ℝ) * iteratedDeriv 4 u x -
          (1 / 2 : ℝ) * iteratedDeriv 2 u x / deriv u x) * h ^ 2)) =O[𝓝[≠] (0 : ℝ)]
        fun h : ℝ ↦ h ^ 3) := by
  intro hall
  have hcd : ContDiff ℝ 4 (fun t : ℝ ↦ t + t ^ 3) := contDiff_id.add (contDiff_id.pow 3)
  obtain ⟨hd1, _, _, _, hnot⟩ := not_vaCellAvgDeriv_paper_formula_cubic
  exact hnot (hall (fun t : ℝ ↦ t + t ^ 3) 0 hcd (by rw [hd1]; exact one_ne_zero))

end Counterexamples

/-! ### 3. Cell-Average Behaviour at Smooth Extrema -/

section CellAverageSmoothExtrema

/-- Exactness of the cell-average van Albada derivative at the centered extremum of
$t \mapsto t^2$: `vaCellAvgDeriv (fun t ↦ t ^ 2) 0 h = 0` for all $h \in \mathbb{R}$. -/
theorem vaCellAvgDeriv_sq_zero (h : ℝ) : vaCellAvgDeriv (fun t : ℝ ↦ t ^ 2) 0 h = 0 := by
  by_cases hh : h = 0
  · subst hh; simp [vaCellAvgDeriv_def]
  · have hfun : (fun t : ℝ ↦ t ^ 2) = fun t ↦ 0 * t + 1 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 := by
      funext t; ring
    rw [vaCellAvgDeriv_def, hfun, cellAvgCentered_poly_zero 0 1 0 0 0 hh,
      cellAvgCentered_poly_zero 0 1 0 0 (0 - h) hh,
      cellAvgCentered_poly_zero 0 1 0 0 (0 + h) hh]
    have hl : ((0 * 0 + 1 * (0 ^ 2 + h ^ 2 / 12) + 0 * (0 ^ 3 + 0 * h ^ 2 / 4) +
        0 * (0 ^ 4 + 0 ^ 2 * h ^ 2 / 2 + h ^ 4 / 80)) -
        (0 * (0 - h) + 1 * ((0 - h) ^ 2 + h ^ 2 / 12) + 0 * ((0 - h) ^ 3 + (0 - h) * h ^ 2 / 4) +
        0 * ((0 - h) ^ 4 + (0 - h) ^ 2 * h ^ 2 / 2 + h ^ 4 / 80))) / h = -h := by
      field_simp [hh]; ring
    have hr : ((0 * (0 + h) + 1 * ((0 + h) ^ 2 + h ^ 2 / 12) +
        0 * ((0 + h) ^ 3 + (0 + h) * h ^ 2 / 4) +
        0 * ((0 + h) ^ 4 + (0 + h) ^ 2 * h ^ 2 / 2 + h ^ 4 / 80)) -
        (0 * 0 + 1 * (0 ^ 2 + h ^ 2 / 12) + 0 * (0 ^ 3 + 0 * h ^ 2 / 4) +
        0 * (0 ^ 4 + 0 ^ 2 * h ^ 2 / 2 + h ^ 4 / 80))) / h = h := by
      field_simp [hh]; ring
    rw [hl, hr, vanAlbada_def]
    ring

/-- Closed-form cell-average van Albada derivative on the shifted quadratic
$u(t) = (t - \alpha h)^2$ at $t = 0$ for $h \neq 0$, coinciding identically with the point-value
formula. -/
theorem vaCellAvgDeriv_shifted_sq {h : ℝ} (hh : h ≠ 0) (α : ℝ) :
    vaCellAvgDeriv (fun t : ℝ ↦ (t - α * h) ^ 2) 0 h =
      (2 * α * (1 - 4 * α ^ 2) / (1 + 4 * α ^ 2)) * h := by
  have hfun : (fun t : ℝ ↦ (t - α * h) ^ 2) =
      fun t ↦ (α * h) ^ 2 + ((-2 * α * h) * t + 1 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4) := by
    funext t; ring
  have hshift : ∀ x : ℝ, cellAvgCentered (fun t : ℝ ↦ (t - α * h) ^ 2) x h =
      (α * h) ^ 2 + (-2 * α * h * x + (x ^ 2 + h ^ 2 / 12)) := fun x ↦ by
    have hsplit : cellAvgCentered (fun t : ℝ ↦ (t - α * h) ^ 2) x h =
        (α * h) ^ 2 + cellAvgCentered
          (fun t : ℝ ↦ (-2 * α * h) * t + 1 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4) x h := by
      rw [cellAvgCentered_def, cellAvgCentered_def]
      have hc_int : IntervalIntegrable (fun _ : ℝ ↦ (α * h) ^ 2) MeasureTheory.volume
          (x - h / 2) (x + h / 2) := continuous_const.intervalIntegrable _ _
      have hp_int : IntervalIntegrable
          (fun t : ℝ ↦ (-2 * α * h) * t + 1 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4)
          MeasureTheory.volume (x - h / 2) (x + h / 2) :=
        (by fun_prop : Continuous fun t : ℝ ↦
          (-2 * α * h) * t + 1 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4).intervalIntegrable _ _
      rw [hfun, intervalIntegral.integral_add hc_int hp_int, mul_add,
        intervalIntegral.integral_const, smul_eq_mul]
      have hlen : x + h / 2 - (x - h / 2) = h := by ring
      rw [hlen, ← mul_assoc, inv_mul_cancel₀ hh, one_mul]
    rw [hsplit, cellAvgCentered_poly_zero (-2 * α * h) 1 0 0 x hh]
    ring
  rw [vaCellAvgDeriv_def, hshift 0, hshift (0 - h), hshift (0 + h)]
  have hl : (((α * h) ^ 2 + (-2 * α * h * 0 + (0 ^ 2 + h ^ 2 / 12))) -
      ((α * h) ^ 2 + (-2 * α * h * (0 - h) + ((0 - h) ^ 2 + h ^ 2 / 12)))) / h =
      -(1 + 2 * α) * h := by
    field_simp [hh]; ring
  have hr : (((α * h) ^ 2 + (-2 * α * h * (0 + h) + ((0 + h) ^ 2 + h ^ 2 / 12))) -
      ((α * h) ^ 2 + (-2 * α * h * 0 + (0 ^ 2 + h ^ 2 / 12)))) / h =
      (1 - 2 * α) * h := by
    field_simp [hh]; ring
  rw [hl, hr, vanAlbada_def]
  have hden1 : (-(1 + 2 * α) * h) ^ 2 + ((1 - 2 * α) * h) ^ 2 ≠ 0 := by
    have heq : (-(1 + 2 * α) * h) ^ 2 + ((1 - 2 * α) * h) ^ 2 = 2 * (1 + 4 * α ^ 2) * h ^ 2 := by
      ring
    rw [heq]
    positivity
  have hden2 : 1 + 4 * α ^ 2 ≠ 0 := by positivity
  rw [← mul_div_right_comm, div_eq_div_iff hden1 hden2]
  ring

/-- Nonvanishing of `vaCellAvgDeriv` on the shifted quadratic $t \mapsto (t - \alpha h)^2$ for
$0 < \alpha < 1/2$ and $h \neq 0$, matching `vaPointDeriv_shifted_sq_ne_zero` in contrast to
`minmod_shifted_sq_eq_zero`. -/
theorem vaCellAvgDeriv_shifted_sq_ne_zero {α h : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hh : h ≠ 0) :
    vaCellAvgDeriv (fun t : ℝ ↦ (t - α * h) ^ 2) 0 h ≠ 0 := by
  rw [vaCellAvgDeriv_shifted_sq hh α]
  have h1 : 0 < 1 - 4 * α ^ 2 := by nlinarith
  have h2 : (1 + 4 * α ^ 2 : ℝ) ≠ 0 := by positivity
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (by positivity) h1.ne') h2) hh

/-- Critical-point $O(\Delta x)$ bound for `vaCellAvgDeriv`: if $u$ is $C^2$ at $x$ and
$u'(x) = 0$, then `vaCellAvgDeriv u x =O[𝓝[≠] 0] id`. -/
theorem vaCellAvgDeriv_isBigO_at_extremum {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 2 u x)
    (hderiv : deriv u x = 0) :
    vaCellAvgDeriv u x =O[𝓝[≠] (0 : ℝ)] id := by
  obtain ⟨r, hr, C, hC, hcont, hbound⟩ := taylorBoundOfContDiffAt (n := 1) (by simpa using hu)
  have hbound' : ∀ s : ℝ, |s| ≤ r →
      |u (x + s) - (u x + 0 * s + 0 * s ^ 2 + 0 * s ^ 3)| ≤ C * |s| ^ (1 + 1) := fun s hs ↦ by
    have hpoly : ∑ k ∈ Finset.range 2,
        ((Nat.factorial k : ℝ)⁻¹ * s ^ k) * iteratedDeriv k u x = u x := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one,
        iteratedDeriv_zero, iteratedDeriv_one, hderiv]
      ring
    simpa [hpoly] using hbound s hs
  obtain ⟨ha, hb⟩ := cellAvg_diff_bound_of_taylor hr hC hcont hbound'
  simp only [mul_zero, zero_mul, add_zero, sub_zero] at ha hb
  rw [Asymptotics.isBigO_iff] at hb ⊢
  obtain ⟨K, hK⟩ := hb
  refine ⟨((1 + Real.sqrt 2) / 2) * K, hK.mono fun h hh ↦ ?_⟩
  rw [vaCellAvgDeriv_def, Real.norm_eq_abs]
  calc |vanAlbada ((cellAvgCentered u x h - cellAvgCentered u (x - h) h) / h)
        ((cellAvgCentered u (x + h) h - cellAvgCentered u x h) / h)|
      ≤ ((1 + Real.sqrt 2) / 2) * |(cellAvgCentered u (x + h) h - cellAvgCentered u x h) / h| :=
        abs_vanAlbada_le_right _ _
    _ ≤ ((1 + Real.sqrt 2) / 2) * (K * ‖h ^ 1‖) := by
        gcongr
        simpa only [Real.norm_eq_abs, pow_one] using hh
    _ = ((1 + Real.sqrt 2) / 2) * K * ‖id h‖ := by simp [mul_assoc]

/-- Near-extremum $O(\Delta x)$ slope-accuracy bound for `vaCellAvgDeriv` (Section 3.1): if $u$
is $C^2$ at a critical point $x_0$ ($u'(x_0) = 0$), then uniformly
for $|\alpha| \le A$ and sufficiently small $h \neq 0$,
$|\mathrm{vaCellAvgDeriv}\,u\,(x_0 + \alpha h)\,h - u'(x_0 + \alpha h)| \le C |h|$. -/
theorem vaCellAvgDeriv_near_extremum_bound {u : ℝ → ℝ} {x₀ : ℝ}
    (hu : ContDiffAt ℝ 2 u x₀) (hderiv : deriv u x₀ = 0) {A : ℝ} (hA : 0 ≤ A) :
    ∃ r > 0, ∃ C ≥ 0, ∀ α h : ℝ, |α| ≤ A → h ≠ 0 → |h| ≤ r →
      |vaCellAvgDeriv u (x₀ + α * h) h - deriv u (x₀ + α * h)| ≤ C * |h| := by
  obtain ⟨r₁, hr₁_pos, C₁, hC₁_nn, hcont, hb₁⟩ :=
    taylorBoundOfContDiffAt (n := 1) (by simpa using hu)
  have hdu : ContDiffAt ℝ ((0 + 1 : ℕ) : WithTop ℕ∞) (deriv u) x₀ := by
    simpa using hu.derivWithin (m := 1) (by norm_num)
  obtain ⟨r₂, hr₂_pos, C₂, hC₂_nn, _, hb₂⟩ := taylorBoundOfContDiffAt (n := 0) hdu
  let M : ℝ := A + 3 / 2
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  let r : ℝ := min r₁ r₂ / M
  have hr_pos : 0 < r := div_pos (lt_min hr₁_pos hr₂_pos) hM_pos
  let C : ℝ := ((1 + Real.sqrt 2) / 2) * (2 * C₁ * M ^ 2) + C₂ * A
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨r, hr_pos, C, hC_nn, fun α h hα hh hh_le ↦ ?_⟩
  have hpoly1 : ∀ s : ℝ, ∑ k ∈ Finset.range 2,
      ((Nat.factorial k : ℝ)⁻¹ * s ^ k) * iteratedDeriv k u x₀ = u x₀ := fun s ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one,
      iteratedDeriv_zero, iteratedDeriv_one, hderiv]
    ring
  have hpoly0 : ∀ s : ℝ, ∑ k ∈ Finset.range 1,
      ((Nat.factorial k : ℝ)⁻¹ * s ^ k) * iteratedDeriv k (deriv u) x₀ = 0 := fun s ↦ by
    simp [hderiv]
  have hMh_r : M * |h| ≤ min r₁ r₂ := by
    have hmul := mul_le_mul_of_nonneg_left hh_le hM_pos.le
    simpa [r, mul_div_cancel₀ _ hM_pos.ne'] using hmul
  have havg_bound : ∀ β : ℝ, |β| ≤ A + 1 →
      |cellAvgCentered u (x₀ + β * h) h - u x₀| ≤ C₁ * M ^ 2 * |h| ^ 2 := fun β hβ ↦ by
    have hlo : |β * h - h / 2| ≤ M * |h| := by
      have heq : β * h - h / 2 = (β - 1 / 2) * h := by ring
      rw [heq, abs_mul]
      have hβ1 : |β - 1 / 2| ≤ M := by
        calc |β - 1 / 2| ≤ |β| + |1 / 2| := abs_sub β (1 / 2)
          _ ≤ (A + 1) + 1 / 2 := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
          _ = M := by dsimp only [M]; ring
      exact mul_le_mul_of_nonneg_right hβ1 (abs_nonneg h)
    have hhi : |β * h + h / 2| ≤ M * |h| := by
      have heq : β * h + h / 2 = (β + 1 / 2) * h := by ring
      rw [heq, abs_mul]
      have hβ1 : |β + 1 / 2| ≤ M := by
        calc |β + 1 / 2| ≤ |β| + |1 / 2| := abs_add_le β (1 / 2)
          _ ≤ (A + 1) + 1 / 2 := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
          _ = M := by dsimp only [M]; ring
      exact mul_le_mul_of_nonneg_right hβ1 (abs_nonneg h)
    have hsub_r1 : Set.uIcc (β * h - h / 2) (β * h + h / 2) ⊆ Set.Icc (-r₁) r₁ := fun t ht ↦ by
      have hlo_r1 : |β * h - h / 2| ≤ r₁ := hlo.trans (hMh_r.trans (min_le_left _ _))
      have hhi_r1 : |β * h + h / 2| ≤ r₁ := hhi.trans (hMh_r.trans (min_le_left _ _))
      exact Set.uIcc_subset_Icc (abs_le.mp hlo_r1) (abs_le.mp hhi_r1) ht
    have hu_int : IntervalIntegrable (fun t ↦ u (x₀ + t)) MeasureTheory.volume
        (β * h - h / 2) (β * h + h / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hcont.comp (continuous_const_add x₀).continuousOn fun t ht ↦ ?_
      rcases hsub_r1 ht with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    have hc_int : IntervalIntegrable (fun _ : ℝ ↦ u x₀) MeasureTheory.volume
        (β * h - h / 2) (β * h + h / 2) := continuous_const.intervalIntegrable _ _
    have havg_eq : cellAvgCentered u (x₀ + β * h) h - u x₀ =
        h⁻¹ * ∫ t in (β * h - h / 2)..(β * h + h / 2), (u (x₀ + t) - u x₀) := by
      rw [cellAvgCentered_shift u x₀ (β * h) h, intervalIntegral.integral_sub hu_int hc_int,
        intervalIntegral.integral_const, smul_eq_mul,
        show β * h + h / 2 - (β * h - h / 2) = h by ring, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ hh, one_mul]
    have hnorm_le : ∀ t ∈ Set.uIoc (β * h - h / 2) (β * h + h / 2),
        ‖u (x₀ + t) - u x₀‖ ≤ C₁ * (M * |h|) ^ 2 := fun t ht ↦ by
      have ht_uIcc := Set.uIoc_subset_uIcc ht
      have ht_le : |t| ≤ M * |h| := by
        rcases Set.mem_uIcc.mp ht_uIcc with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact abs_le.mpr ⟨by linarith [neg_abs_le (β * h - h / 2)],
            by linarith [le_abs_self (β * h + h / 2)]⟩
        · exact abs_le.mpr ⟨by linarith [neg_abs_le (β * h + h / 2)],
            by linarith [le_abs_self (β * h - h / 2)]⟩
      have ht_r1 : |t| ≤ r₁ := ht_le.trans (hMh_r.trans (min_le_left _ _))
      have hbt := hb₁ t ht_r1
      rw [hpoly1 t] at hbt
      rw [Real.norm_eq_abs]
      exact hbt.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht_le 2) hC₁_nn)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
    rw [Real.norm_eq_abs, show β * h + h / 2 - (β * h - h / 2) = h by ring] at hint_le
    rw [havg_eq, abs_mul, abs_inv]
    calc |h|⁻¹ * |∫ t in (β * h - h / 2)..(β * h + h / 2), (u (x₀ + t) - u x₀)|
        ≤ |h|⁻¹ * (C₁ * (M * |h|) ^ 2 * |h|) := by gcongr
      _ = C₁ * M ^ 2 * (|h|⁻¹ * |h|) * |h| ^ 2 := by ring
      _ = C₁ * M ^ 2 * |h| ^ 2 := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr hh), mul_one]
  have havg0 : |cellAvgCentered u (x₀ + α * h) h - u x₀| ≤ C₁ * M ^ 2 * |h| ^ 2 :=
    havg_bound α (by linarith)
  have havg1 : |cellAvgCentered u (x₀ + α * h + h) h - u x₀| ≤ C₁ * M ^ 2 * |h| ^ 2 := by
    rw [show x₀ + α * h + h = x₀ + (α + 1) * h by ring]
    exact havg_bound (α + 1) ((abs_add_le α 1).trans (by simp [hα]))
  have hright : |(cellAvgCentered u (x₀ + α * h + h) h - cellAvgCentered u (x₀ + α * h) h) / h| ≤
      2 * C₁ * M ^ 2 * |h| := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hh)]
    have hsplit : cellAvgCentered u (x₀ + α * h + h) h - cellAvgCentered u (x₀ + α * h) h =
        (cellAvgCentered u (x₀ + α * h + h) h - u x₀) -
          (cellAvgCentered u (x₀ + α * h) h - u x₀) := by ring
    rw [hsplit]
    calc |(cellAvgCentered u (x₀ + α * h + h) h - u x₀) -
            (cellAvgCentered u (x₀ + α * h) h - u x₀)|
        ≤ |cellAvgCentered u (x₀ + α * h + h) h - u x₀| +
            |cellAvgCentered u (x₀ + α * h) h - u x₀| := abs_sub _ _
      _ ≤ C₁ * M ^ 2 * |h| ^ 2 + C₁ * M ^ 2 * |h| ^ 2 := add_le_add havg1 havg0
      _ = 2 * C₁ * M ^ 2 * |h| * |h| := by ring
  have hva : |vaCellAvgDeriv u (x₀ + α * h) h| ≤
      ((1 + Real.sqrt 2) / 2) * (2 * C₁ * M ^ 2) * |h| := by
    rw [vaCellAvgDeriv_def]
    calc |vanAlbada
            ((cellAvgCentered u (x₀ + α * h) h - cellAvgCentered u (x₀ + α * h - h) h) / h)
            ((cellAvgCentered u (x₀ + α * h + h) h - cellAvgCentered u (x₀ + α * h) h) / h)|
        ≤ ((1 + Real.sqrt 2) / 2) *
            |(cellAvgCentered u (x₀ + α * h + h) h - cellAvgCentered u (x₀ + α * h) h) / h| :=
          abs_vanAlbada_le_right _ _
      _ ≤ ((1 + Real.sqrt 2) / 2) * (2 * C₁ * M ^ 2 * |h|) := by gcongr
      _ = ((1 + Real.sqrt 2) / 2) * (2 * C₁ * M ^ 2) * |h| := by ring
  have hs0_r2 : |α * h| ≤ r₂ := by
    rw [abs_mul]
    calc |α| * |h| ≤ A * |h| := mul_le_mul_of_nonneg_right hα (abs_nonneg h)
      _ ≤ M * |h| := by dsimp only [M]; nlinarith [abs_nonneg h]
      _ ≤ min r₁ r₂ := hMh_r
      _ ≤ r₂ := min_le_right _ _
  have hdu_le : |deriv u (x₀ + α * h)| ≤ C₂ * A * |h| := by
    have h2 := hb₂ (α * h) hs0_r2
    rw [hpoly0, sub_zero, pow_one, abs_mul] at h2
    calc |deriv u (x₀ + α * h)| ≤ C₂ * (|α| * |h|) := h2
      _ ≤ C₂ * (A * |h|) := by gcongr
      _ = C₂ * A * |h| := by ring
  calc |vaCellAvgDeriv u (x₀ + α * h) h - deriv u (x₀ + α * h)|
      ≤ |vaCellAvgDeriv u (x₀ + α * h) h| + |deriv u (x₀ + α * h)| := abs_sub _ _
    _ ≤ ((1 + Real.sqrt 2) / 2) * (2 * C₁ * M ^ 2) * |h| + C₂ * A * |h| :=
        add_le_add hva hdu_le
    _ = C * |h| := by dsimp only [C]; ring

/-- Fixed-offset near-extremum $O(\Delta x)$ asymptotic for `vaCellAvgDeriv` as $h \to 0$
($h \neq 0$). -/
theorem vaCellAvgDeriv_near_extremum_isBigO {u : ℝ → ℝ} {x₀ : ℝ}
    (hu : ContDiffAt ℝ 2 u x₀) (hderiv : deriv u x₀ = 0) (α : ℝ) :
    (fun h : ℝ ↦ vaCellAvgDeriv u (x₀ + α * h) h - deriv u (x₀ + α * h)) =O[𝓝[≠] (0 : ℝ)] id := by
  obtain ⟨r, hr, C, _, hC⟩ := vaCellAvgDeriv_near_extremum_bound hu hderiv (abs_nonneg α)
  exact isBigONhdsNEOfBound ⟨r, hr, C, fun h hh hh_le ↦ by simpa using hC α h le_rfl hh hh_le⟩

end CellAverageSmoothExtrema

end Papers.arxiv_2304_00437
