module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_02502/README.md.
-/

public import Papers.arxiv_2303_02502.DiscretizationQuadrature
public import Papers.arxiv_2303_02502.DiscretizationTail

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Unified `(r, h)` Discretization Error Scale and Master Operator Bounds

Defines the unified `(r, h)` error scale `discErrRate p s γ r h` across the three exponent
regimes (`3 < p`, `2 ≤ p ≤ 3`, and `1 < p < 2`) and establishes the master `(r, h)` discretization
error bridges combining near-origin quadrature (`DiscretizationQuadrature`), exterior tail
quadrature (`DiscretizationTail`), and asymptotic expansions (`AsymptoticExpansion`) across the
uniform (`2 ≤ p`), non-critical (`2 ≤ d`), and one-dimensional (`d = 1`) regimes under standard
Lean axioms.

## Main declarations

* `discErrRate`: unified discretization error scale across `3 < p`, `2 ≤ p ≤ 3`, and `1 < p < 2`.
* `abs_discreteFracPLapInt_sub_fracPLaplacianPV_le_of_asymp`,
  `abs_discreteFracPLapMid_sub_fracPLaplacianPV_le_of_asymp`: master `(r, h)` error bridges.
* `abs_discreteFracPLapInt_sub_fracPLaplacianPV_unif_le`,
  `abs_discreteFracPLapMid_sub_fracPLaplacianPV_unif_le`,
  `abs_discreteFracPLapInt_sub_fracPLaplacianPV_noncrit_le`,
  `abs_discreteFracPLapMid_sub_fracPLaplacianPV_noncrit_le`,
  `abs_discreteFracPLapInt_sub_fracPLaplacianPV_one_dim_le`,
  `abs_discreteFracPLapMid_sub_fracPLaplacianPV_one_dim_le`: regime-specific `(r, h)` bounds.

## Source correspondence

* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  Proof of Theorem `\ref{DiscretOrder}` (lines 1296–1308) and Subsection `\ref{subsec:orders}`
  (lines 1310–1350).

## Formalization notes

* `\label{estT1}` and `\label{estT2}` omit the global Lipschitz hypothesis needed for quantitative
  `O(h)` / `O(h^{p-1})` tail quadrature bounds when `p ≥ 2 / (1 - s)`
  (`not_estT1_without_global_lipschitz`), and `\label{lem:ballorig}` / `\label{estT1}` require
  non-vanishing gradient in the subquadratic range `1 < p < 2`
  (`not_symmBallIntegral_sub_tilingBallIntegral_without_noncrit`,
  `not_tailIntegral_sub_tilingTailIntegral_without_noncrit`). All quantitative `discErrRate`
  bounds include `LipschitzWith L_φ φ` (and `0 < gradInfNorm` when `1 < p < 2`).
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

/-! ### Section 1: Unified Error Scale `discErrRate` and Term-by-Term Dominance -/

section UnifiedErrorRate

/-- Unified `(r, h)` discretization error scale for `discreteFracPLap{Int,Mid}` matching
Cases (i)–(iii) of `\label{subsec:orders}`. -/
def discErrRate (p s γ r h : ℝ) : ℝ :=
  if 3 < p then
    r ^ (p * (1 - s) - 3) * h ^ 2 + r ^ min 0 (p * (1 - s) - 2) * h + r ^ (γ + p * (1 - s))
  else if 2 ≤ p then
    h ^ (p - 1) * r ^ (-s * p) + r ^ min 0 (p * (1 - s) - 2) * h + r ^ (γ + p * (1 - s))
  else
    h ^ (p - 1) * r ^ (-s * p) + r ^ (γ + p * (1 - s))

/-- Unfolding lemma for `discErrRate`. -/
theorem discErrRate_def (p s γ r h : ℝ) :
    discErrRate p s γ r h =
      if 3 < p then
        r ^ (p * (1 - s) - 3) * h ^ 2 + r ^ min 0 (p * (1 - s) - 2) * h + r ^ (γ + p * (1 - s))
      else if 2 ≤ p then
        h ^ (p - 1) * r ^ (-s * p) + r ^ min 0 (p * (1 - s) - 2) * h + r ^ (γ + p * (1 - s))
      else
        h ^ (p - 1) * r ^ (-s * p) + r ^ (γ + p * (1 - s)) := by
  unfold discErrRate; rfl

/-- Evaluation of `discErrRate` in Case (i) (`3 < p`). -/
theorem discErrRate_of_three_lt {p : ℝ} (hp : 3 < p) (s γ r h : ℝ) :
    discErrRate p s γ r h =
      r ^ (p * (1 - s) - 3) * h ^ 2 + r ^ min 0 (p * (1 - s) - 2) * h + r ^ (γ + p * (1 - s)) := by
  rw [discErrRate_def]; simp only [hp, ↓reduceIte]

/-- Evaluation of `discErrRate` in Case (ii) (`2 ≤ p ≤ 3`). -/
theorem discErrRate_of_two_le_three {p : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (s γ r h : ℝ) :
    discErrRate p s γ r h =
      h ^ (p - 1) * r ^ (-s * p) + r ^ min 0 (p * (1 - s) - 2) * h + r ^ (γ + p * (1 - s)) := by
  rw [discErrRate_def]; simp only [not_lt.mpr hp3, hp2, ↓reduceIte]

/-- Evaluation of `discErrRate` in Case (iii) (`p < 2`). -/
theorem discErrRate_of_lt_two {p : ℝ} (hp : p < 2) (s γ r h : ℝ) :
    discErrRate p s γ r h = h ^ (p - 1) * r ^ (-s * p) + r ^ (γ + p * (1 - s)) := by
  rw [discErrRate_def]; simp only [show ¬ (3 < p) by linarith, not_le.mpr hp, ↓reduceIte]

/-- Nonnegativity of `discErrRate p s γ r h` for `0 ≤ r` and `0 ≤ h`. -/
theorem discErrRate_nonneg {p s γ r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) :
    0 ≤ discErrRate p s γ r h := by
  rw [discErrRate_def]; split_ifs <;> positivity

private lemma rpow_p_sub_one_sub_sp_mul_h_le_discErrRate {p s γ r h : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hh0 : 0 < h) (hh_le : h ≤ r) :
    r ^ (p - 1 - s * p) * h ≤ discErrRate p s γ r h := by
  by_cases hp2 : 2 ≤ p
  · have hexp : min 0 (p * (1 - s) - 2) ≤ p - 1 - s * p :=
      (min_le_right 0 (p * (1 - s) - 2)).trans (by linarith)
    have hterm : r ^ (p - 1 - s * p) * h ≤ r ^ min 0 (p * (1 - s) - 2) * h :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le hexp) hh0.le
    by_cases hp3 : 3 < p
    · rw [discErrRate_of_three_lt hp3]
      exact hterm.trans (by
        linarith [mul_nonneg (Real.rpow_nonneg hr0.le (p * (1 - s) - 3)) (sq_nonneg h),
          Real.rpow_nonneg hr0.le (γ + p * (1 - s))])
    · rw [discErrRate_of_two_le_three hp2 (not_lt.mp hp3)]
      exact hterm.trans (by
        linarith [mul_nonneg (Real.rpow_nonneg hh0.le (p - 1)) (Real.rpow_nonneg hr0.le (-s * p)),
          Real.rpow_nonneg hr0.le (γ + p * (1 - s))])
  · have hp_lt2 : p < 2 := not_le.mp hp2
    have hh_r : h ≤ h ^ (p - 1) * r ^ (2 - p) := by
      have hpow : h ^ (2 - p) ≤ r ^ (2 - p) := Real.rpow_le_rpow hh0.le hh_le (by linarith)
      have hsplit : h = h ^ (p - 1) * h ^ (2 - p) := by
        rw [← Real.rpow_add hh0, show (p - 1) + (2 - p) = 1 by ring, Real.rpow_one]
      calc h = h ^ (p - 1) * h ^ (2 - p) := hsplit
        _ ≤ h ^ (p - 1) * r ^ (2 - p) := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hh0.le _)
    have hr_exp : r ^ (p - 1 - s * p) * r ^ (2 - p) ≤ r ^ (-s * p) := by
      rw [← Real.rpow_add hr0, show (p - 1 - s * p) + (2 - p) = 1 - s * p by ring]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by linarith)
    have hterm : r ^ (p - 1 - s * p) * h ≤ h ^ (p - 1) * r ^ (-s * p) :=
      calc r ^ (p - 1 - s * p) * h
          ≤ r ^ (p - 1 - s * p) * (h ^ (p - 1) * r ^ (2 - p)) :=
            mul_le_mul_of_nonneg_left hh_r (Real.rpow_nonneg hr0.le _)
        _ = h ^ (p - 1) * (r ^ (p - 1 - s * p) * r ^ (2 - p)) := by ring
        _ ≤ h ^ (p - 1) * r ^ (-s * p) :=
            mul_le_mul_of_nonneg_left hr_exp (Real.rpow_nonneg hh0.le _)
    rw [discErrRate_of_lt_two hp_lt2]
    exact hterm.trans (le_add_of_nonneg_right (Real.rpow_nonneg hr0.le _))

private lemma ball_quad_term_le_discErrRate {d : ℕ} {p s γ r h : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hh0 : 0 < h) (hh_le : h ≤ r) :
    r ^ (-((d : ℝ) + s * p)) *
        (if 3 < p then r ^ (p - 3) * h ^ 2 * r ^ (d : ℝ)
         else if 2 ≤ p then (r ^ (p - 2) * h ^ 2 + h ^ (p - 1)) * r ^ (d : ℝ)
         else h ^ (p - 1) * r ^ (d : ℝ)) ≤
      2 * discErrRate p s γ r h := by
  have hcancel : ∀ α : ℝ, r ^ (-((d : ℝ) + s * p)) * (r ^ α * r ^ (d : ℝ)) =
      r ^ (α - s * p) := fun α ↦ by
    rw [show r ^ (-((d : ℝ) + s * p)) * (r ^ α * r ^ (d : ℝ)) =
        (r ^ (-((d : ℝ) + s * p)) * r ^ (d : ℝ)) * r ^ α by ring,
      ← Real.rpow_add hr0, ← Real.rpow_add hr0]
    congr 1; ring
  by_cases hp3 : 3 < p
  · simp only [hp3, ↓reduceIte]
    have heq : r ^ (-((d : ℝ) + s * p)) * (r ^ (p - 3) * h ^ 2 * r ^ (d : ℝ)) =
        r ^ (p * (1 - s) - 3) * h ^ 2 := by
      calc r ^ (-((d : ℝ) + s * p)) * (r ^ (p - 3) * h ^ 2 * r ^ (d : ℝ))
          = (r ^ (-((d : ℝ) + s * p)) * (r ^ (p - 3) * r ^ (d : ℝ))) * h ^ 2 := by ring
        _ = r ^ ((p - 3) - s * p) * h ^ 2 := by rw [hcancel]
        _ = r ^ (p * (1 - s) - 3) * h ^ 2 := by ring_nf
    rw [heq, discErrRate_of_three_lt hp3]
    have hterm_nn : 0 ≤ r ^ (p * (1 - s) - 3) * h ^ 2 :=
      mul_nonneg (Real.rpow_nonneg hr0.le _) (sq_nonneg h)
    linarith [mul_nonneg (Real.rpow_nonneg hr0.le (min 0 (p * (1 - s) - 2))) hh0.le,
      Real.rpow_nonneg hr0.le (γ + p * (1 - s))]
  · by_cases hp2 : 2 ≤ p
    · simp only [hp3, hp2, ↓reduceIte]
      have heq1 : r ^ (-((d : ℝ) + s * p)) * ((r ^ (p - 2) * h ^ 2 + h ^ (p - 1)) * r ^ (d : ℝ)) =
          r ^ (p - 2 - s * p) * h ^ 2 + h ^ (p - 1) * r ^ (-s * p) := by
        calc r ^ (-((d : ℝ) + s * p)) * ((r ^ (p - 2) * h ^ 2 + h ^ (p - 1)) * r ^ (d : ℝ))
            = (r ^ (-((d : ℝ) + s * p)) * (r ^ (p - 2) * r ^ (d : ℝ))) * h ^ 2 +
                h ^ (p - 1) * (r ^ (-((d : ℝ) + s * p)) * (r ^ (0 : ℝ) * r ^ (d : ℝ))) := by
              rw [Real.rpow_zero]; ring
          _ = r ^ (p - 2 - s * p) * h ^ 2 + h ^ (p - 1) * r ^ (-s * p) := by
              rw [hcancel, hcancel]; ring_nf
      have hsq : h ^ 2 ≤ h ^ (p - 1) * r ^ (3 - p) := by
        have hpow : h ^ (3 - p) ≤ r ^ (3 - p) :=
          Real.rpow_le_rpow hh0.le hh_le (sub_nonneg.mpr (not_lt.mp hp3))
        have hsplit : h ^ 2 = h ^ (p - 1) * h ^ (3 - p) := by
          rw [← Real.rpow_add hh0, show (p - 1) + (3 - p) = 2 by ring, Real.rpow_two]
        calc h ^ 2 = h ^ (p - 1) * h ^ (3 - p) := hsplit
          _ ≤ h ^ (p - 1) * r ^ (3 - p) :=
              mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hh0.le _)
      have hfirst : r ^ (p - 2 - s * p) * h ^ 2 ≤ h ^ (p - 1) * r ^ (-s * p) := by
        calc r ^ (p - 2 - s * p) * h ^ 2
            ≤ r ^ (p - 2 - s * p) * (h ^ (p - 1) * r ^ (3 - p)) :=
              mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hr0.le _)
          _ = h ^ (p - 1) * (r ^ (p - 2 - s * p) * r ^ (3 - p)) := by ring
          _ = h ^ (p - 1) * r ^ (1 - s * p) := by
              rw [← Real.rpow_add hr0]; ring_nf
          _ ≤ h ^ (p - 1) * r ^ (-s * p) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by linarith))
                (Real.rpow_nonneg hh0.le _)
      rw [heq1, discErrRate_of_two_le_three hp2 (not_lt.mp hp3)]
      linarith [mul_nonneg (Real.rpow_nonneg hr0.le (min 0 (p * (1 - s) - 2))) hh0.le,
        Real.rpow_nonneg hr0.le (γ + p * (1 - s))]
    · simp only [hp3, hp2, ↓reduceIte]
      have heq : r ^ (-((d : ℝ) + s * p)) * (h ^ (p - 1) * r ^ (d : ℝ)) =
          h ^ (p - 1) * r ^ (-s * p) := by
        calc r ^ (-((d : ℝ) + s * p)) * (h ^ (p - 1) * r ^ (d : ℝ))
            = h ^ (p - 1) * (r ^ (-((d : ℝ) + s * p)) * (r ^ (0 : ℝ) * r ^ (d : ℝ))) := by
              rw [Real.rpow_zero]; ring
          _ = h ^ (p - 1) * r ^ (-s * p) := by rw [hcancel]; ring_nf
      rw [heq, discErrRate_of_lt_two (not_le.mp hp2)]
      linarith [mul_nonneg (Real.rpow_nonneg hh0.le (p - 1)) (Real.rpow_nonneg hr0.le (-s * p)),
        Real.rpow_nonneg hr0.le (γ + p * (1 - s))]

private lemma tail_int_term_le_discErrRate {p s γ r h : ℝ} (hr0 : 0 < r) (hh0 : 0 < h) :
    (if 2 ≤ p then (if 0 ≤ p - 2 - s * p then h else h * r ^ (p - 2 - s * p))
     else h ^ (p - 1) * r ^ (-s * p)) ≤ discErrRate p s γ r h := by
  have hmin_eq : (if 0 ≤ p - 2 - s * p then h else h * r ^ (p - 2 - s * p)) =
      r ^ min 0 (p * (1 - s) - 2) * h := by
    have heq : p - 2 - s * p = p * (1 - s) - 2 := by ring
    split_ifs with h0
    · rw [min_eq_left (heq ▸ h0), Real.rpow_zero, one_mul]
    · rw [min_eq_right (heq ▸ (not_le.mp h0).le), heq, mul_comm]
  by_cases hp3 : 3 < p
  · have hp2 : 2 ≤ p := by linarith
    simp only [hp2, ↓reduceIte, hmin_eq]
    rw [discErrRate_of_three_lt hp3]
    linarith [mul_nonneg (Real.rpow_nonneg hr0.le (p * (1 - s) - 3)) (sq_nonneg h),
      Real.rpow_nonneg hr0.le (γ + p * (1 - s))]
  · by_cases hp2 : 2 ≤ p
    · simp only [hp2, ↓reduceIte, hmin_eq]
      rw [discErrRate_of_two_le_three hp2 (not_lt.mp hp3)]
      linarith [mul_nonneg (Real.rpow_nonneg hh0.le (p - 1)) (Real.rpow_nonneg hr0.le (-s * p)),
        Real.rpow_nonneg hr0.le (γ + p * (1 - s))]
    · simp only [hp2, ↓reduceIte]
      rw [discErrRate_of_lt_two (not_le.mp hp2)]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hr0.le _)

private lemma tail_mid_term_le_discErrRate {p s γ r h : ℝ}
    (hr0 : 0 < r) (hh0 : 0 < h) (hh_le : h ≤ r) :
    (if 2 ≤ p then (if 0 ≤ p - 2 - s * p then h else h * r ^ (p - 2 - s * p))
     else h ^ (p - 1) * r ^ (-s * p) + h * r ^ (p - 2 - s * p)) ≤
      2 * discErrRate p s γ r h := by
  by_cases hp2 : 2 ≤ p
  · simp only [hp2, ↓reduceIte]
    have h1 := tail_int_term_le_discErrRate (p := p) (s := s) (γ := γ) hr0 hh0
    simp only [hp2, ↓reduceIte] at h1
    exact h1.trans (by linarith [discErrRate_nonneg (p := p) (s := s) (γ := γ) hr0.le hh0.le])
  · have hp_lt2 : p < 2 := not_le.mp hp2
    simp only [hp2, ↓reduceIte]
    have hh_r : h ≤ h ^ (p - 1) * r ^ (2 - p) := by
      have hpow : h ^ (2 - p) ≤ r ^ (2 - p) := Real.rpow_le_rpow hh0.le hh_le (by linarith)
      have hsplit : h = h ^ (p - 1) * h ^ (2 - p) := by
        rw [← Real.rpow_add hh0, show (p - 1) + (2 - p) = 1 by ring, Real.rpow_one]
      calc h = h ^ (p - 1) * h ^ (2 - p) := hsplit
        _ ≤ h ^ (p - 1) * r ^ (2 - p) := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hh0.le _)
    have hrem : h * r ^ (p - 2 - s * p) ≤ h ^ (p - 1) * r ^ (-s * p) := by
      calc h * r ^ (p - 2 - s * p)
          ≤ (h ^ (p - 1) * r ^ (2 - p)) * r ^ (p - 2 - s * p) :=
            mul_le_mul_of_nonneg_right hh_r (Real.rpow_nonneg hr0.le _)
        _ = h ^ (p - 1) * (r ^ (2 - p) * r ^ (p - 2 - s * p)) := by ring
        _ = h ^ (p - 1) * r ^ (-s * p) := by
            rw [← Real.rpow_add hr0, show (2 - p) + (p - 2 - s * p) = -s * p by ring]
    rw [discErrRate_of_lt_two hp_lt2]
    linarith [Real.rpow_nonneg hr0.le (γ + p * (1 - s))]

end UnifiedErrorRate

/-! ### Section 2: Master `(r, h)` Discretization Error Bounds -/

section MasterErrorBounds

variable {d : ℕ}

/-- Master `(r, h)` error bridge for `discreteFracPLapInt` given an exterior asymptotic expansion
bound of order `O(r ^ (γ + p * (1 - s)))` on `ball x₀ (R / 2)` for `0 < r < R_a`. -/
theorem abs_discreteFracPLapInt_sub_fracPLaplacianPV_le_of_asymp (hd : 1 ≤ d) {s p γ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 1 < p) {x₀ : EuclideanSpace ℝ (Fin d)} {R R_a : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ)
    (hreg : 2 ≤ p ∨ 0 < gradInfNorm (Metric.ball x₀ R) φ)
    (hasymp : ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R_a → ∀ {x : EuclideanSpace ℝ (Fin d)},
      x ∈ Metric.ball x₀ (R / 2) →
        |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x| ≤ C * r ^ (γ + p * (1 - s))) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < min R_a (R / (2 * (1 + Real.sqrt d / 8))) →
      0 < h → h ≤ r / 4 → ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        |discreteFracPLapInt s p h r φ x - fracPLaplacianPV s p φ x| ≤
          C * discErrRate p s γ r h := by
  have hφ2 : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ := hφ.of_le (by norm_num)
  have hφ_meas : AEStronglyMeasurable φ volume := hlip.continuous.aestronglyMeasurable
  obtain ⟨C₁, hC₁_pos, hB1⟩ := abs_symmBallIntegral_sub_tilingBallIntegral_le hd hp hR0 hφ2 hreg
  obtain ⟨C₂, hC₂_pos, hB2⟩ := abs_tilingBallIntegral_sub_discreteBallSum_le hd hp hR0 hR1 hφ2
  obtain ⟨C₃, hC₃_pos, hT1⟩ :=
    abs_tailIntegral_sub_tilingTailIntegral_le hd hs₀ hp hR0 hφ2 hφ_meas hbdd hreg
  obtain ⟨C₄, hC₄_pos, hT2⟩ :=
    abs_tilingTailIntegral_sub_discreteTailSumInt_le hd hs₀ hp hR0 hR1 hφ2 hφ_meas hbdd hlip
  obtain ⟨C₅, hC₅_pos, hA⟩ := hasymp
  let κ_op : ℝ := (p + (d : ℝ)) / (p * (1 - s))
  have hκ_pos : 0 < κ_op := div_pos (by positivity) (mul_pos (by linarith) (sub_pos.mpr hs₁))
  let C_tot : ℝ := κ_op * C₁ + 2 * (κ_op * C₂) + C₃ + C₄ + C₅
  refine ⟨C_tot, by positivity, fun {r h} hr0 hr_min hh0 hh_le {x} hx ↦ ?_⟩
  have hrRa : r < R_a := hr_min.trans_le (min_le_left _ _)
  have hrR : r < R / (2 * (1 + Real.sqrt d / 8)) := hr_min.trans_le (min_le_right _ _)
  have hr_half : r < R / 2 := hrR.trans_le
    (div_le_div_of_nonneg_left hR0.le two_pos (by linarith [Real.sqrt_nonneg d]))
  have hr1 : r < 1 := hr_half.trans (by linarith)
  have hh_r : h ≤ r := hh_le.trans (by linarith)
  have hint := integrableOn_ball_pLaplaceVec_sub_of_isBoundedContDiffOn hp (hφ2.of_le (by norm_num))
    hx hr_half
  have hsplit := abs_discreteFracPLapInt_sub_fracPLaplacianPV_le hs₁ (by linarith) hh0 hr0 hint
  have hpref : (p + (d : ℝ)) / (p * (1 - s) * r ^ ((d : ℝ) + s * p)) =
      κ_op * r ^ (-((d : ℝ) + s * p)) := by
    rw [Real.rpow_neg hr0.le]; dsimp [κ_op]; rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  have hrate_pow : r ^ (p - 1 - s * p) * h ≤ discErrRate p s γ r h :=
    rpow_p_sub_one_sub_sp_mul_h_le_discErrRate hr0 hr1 hh0 hh_r
  have hterm1 : κ_op * r ^ (-((d : ℝ) + s * p)) *
      |symmBallIntegral p φ r x - tilingBallIntegral p φ h r x| ≤
      (κ_op * C₁) * discErrRate p s γ r h := by
    have hb := hB1 hr0 hrR hh0 hh_le hx
    calc κ_op * r ^ (-((d : ℝ) + s * p)) *
          |symmBallIntegral p φ r x - tilingBallIntegral p φ h r x|
        ≤ κ_op * r ^ (-((d : ℝ) + s * p)) * (C₁ * r ^ (p + (d : ℝ) - 1) * h) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (κ_op * C₁) * ((r ^ (-((d : ℝ) + s * p)) * r ^ (p + (d : ℝ) - 1)) * h) := by ring
      _ = (κ_op * C₁) * (r ^ (p - 1 - s * p) * h) := by
          rw [← Real.rpow_add hr0, show -((d : ℝ) + s * p) + (p + (d : ℝ) - 1) =
            p - 1 - s * p by ring]
      _ ≤ (κ_op * C₁) * discErrRate p s γ r h :=
          mul_le_mul_of_nonneg_left hrate_pow (by positivity)
  have hterm2 : κ_op * r ^ (-((d : ℝ) + s * p)) *
      |tilingBallIntegral p φ h r x - discreteBallSum p φ h r x| ≤
      2 * (κ_op * C₂) * discErrRate p s γ r h := by
    have hb := hB2 hr0 hrR hh0 hh_le hx
    have hq := ball_quad_term_le_discErrRate (d := d) (p := p) (s := s) (γ := γ) hr0 hr1 hh0 hh_r
    calc κ_op * r ^ (-((d : ℝ) + s * p)) *
          |tilingBallIntegral p φ h r x - discreteBallSum p φ h r x|
        ≤ κ_op * r ^ (-((d : ℝ) + s * p)) * (C₂ * _) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (κ_op * C₂) * (r ^ (-((d : ℝ) + s * p)) * _) := by ring
      _ ≤ (κ_op * C₂) * (2 * discErrRate p s γ r h) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 2 * (κ_op * C₂) * discErrRate p s γ r h := by ring
  have hterm3 : |tailIntegral s p φ r x - tilingTailIntegral s p φ h r x| ≤
      C₃ * discErrRate p s γ r h := by
    have hb := hT1 hr0 hrR hh0 hh_le hx
    calc |tailIntegral s p φ r x - tilingTailIntegral s p φ h r x|
        ≤ C₃ * r ^ (p - 1 - s * p) * h := hb
      _ = C₃ * (r ^ (p - 1 - s * p) * h) := by ring
      _ ≤ C₃ * discErrRate p s γ r h := mul_le_mul_of_nonneg_left hrate_pow hC₃_pos.le
  have hterm4 : |tilingTailIntegral s p φ h r x - discreteTailSumInt s p φ h r x| ≤
      C₄ * discErrRate p s γ r h :=
    (hT2 hr0 hrR hh0 hh_le hx).trans
      (mul_le_mul_of_nonneg_left (tail_int_term_le_discErrRate hr0 hh0) hC₄_pos.le)
  have hterm5 : |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x| ≤
      C₅ * discErrRate p s γ r h := by
    have hr_asymp : r ^ (γ + p * (1 - s)) ≤ discErrRate p s γ r h := by
      rw [discErrRate_def]; split_ifs
      · linarith [mul_nonneg (Real.rpow_nonneg hr0.le (p * (1 - s) - 3)) (sq_nonneg h),
          mul_nonneg (Real.rpow_nonneg hr0.le (min 0 (p * (1 - s) - 2))) hh0.le]
      · linarith [mul_nonneg (Real.rpow_nonneg hh0.le (p - 1)) (Real.rpow_nonneg hr0.le (-s * p)),
          mul_nonneg (Real.rpow_nonneg hr0.le (min 0 (p * (1 - s) - 2))) hh0.le]
      · exact le_add_of_nonneg_left
          (mul_nonneg (Real.rpow_nonneg hh0.le (p - 1)) (Real.rpow_nonneg hr0.le (-s * p)))
    exact (hA hr0 hrRa hx).trans (mul_le_mul_of_nonneg_left hr_asymp hC₅_pos.le)
  rw [hpref, mul_add] at hsplit
  exact hsplit.trans (by
    dsimp [C_tot]
    linarith [hterm1, hterm2, hterm3, hterm4, hterm5])

/-- Master `(r, h)` error bridge for `discreteFracPLapMid` given an exterior asymptotic expansion
bound of order `O(r ^ (γ + p * (1 - s)))` on `ball x₀ (R / 2)` for `0 < r < R_a`. -/
theorem abs_discreteFracPLapMid_sub_fracPLaplacianPV_le_of_asymp (hd : 1 ≤ d) {s p γ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 1 < p) {x₀ : EuclideanSpace ℝ (Fin d)} {R R_a : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ)
    (hreg : 2 ≤ p ∨ 0 < gradInfNorm (Metric.ball x₀ R) φ)
    (hasymp : ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R_a → ∀ {x : EuclideanSpace ℝ (Fin d)},
      x ∈ Metric.ball x₀ (R / 2) →
        |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x| ≤ C * r ^ (γ + p * (1 - s))) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < min R_a (R / (2 * (1 + Real.sqrt d / 8))) →
      0 < h → h ≤ r / (4 * Real.sqrt d) → ∀ {x : EuclideanSpace ℝ (Fin d)},
        x ∈ Metric.ball x₀ (R / 2) →
          |discreteFracPLapMid s p h r φ x - fracPLaplacianPV s p φ x| ≤
            C * discErrRate p s γ r h := by
  have hφ2 : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ := hφ.of_le (by norm_num)
  have hφ_meas : AEStronglyMeasurable φ volume := hlip.continuous.aestronglyMeasurable
  obtain ⟨C₁, hC₁_pos, hB1⟩ := abs_symmBallIntegral_sub_tilingBallIntegral_le hd hp hR0 hφ2 hreg
  obtain ⟨C₂, hC₂_pos, hB2⟩ := abs_tilingBallIntegral_sub_discreteBallSum_le hd hp hR0 hR1 hφ2
  obtain ⟨C₃, hC₃_pos, hT1⟩ :=
    abs_tailIntegral_sub_tilingTailIntegral_le hd hs₀ hp hR0 hφ2 hφ_meas hbdd hreg
  obtain ⟨C₄, hC₄_pos, hT2⟩ :=
    abs_tilingTailIntegral_sub_discreteTailSumMid_le hd hs₀ hp hR0 hR1 hφ2 hφ_meas hbdd hlip
  obtain ⟨C₅, hC₅_pos, hA⟩ := hasymp
  let κ_op : ℝ := (p + (d : ℝ)) / (p * (1 - s))
  have hκ_pos : 0 < κ_op := div_pos (by positivity) (mul_pos (by linarith) (sub_pos.mpr hs₁))
  let C_tot : ℝ := κ_op * C₁ + 2 * (κ_op * C₂) + C₃ + 2 * C₄ + C₅
  have hsqrt_ge1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  refine ⟨C_tot, by positivity, fun {r h} hr0 hr_min hh0 hh_le {x} hx ↦ ?_⟩
  have hh_q : h ≤ r / 4 := hh_le.trans (div_le_div_of_nonneg_left hr0.le (by norm_num)
    (by linarith))
  have hrRa : r < R_a := hr_min.trans_le (min_le_left _ _)
  have hrR : r < R / (2 * (1 + Real.sqrt d / 8)) := hr_min.trans_le (min_le_right _ _)
  have hr_half : r < R / 2 := hrR.trans_le
    (div_le_div_of_nonneg_left hR0.le two_pos (by linarith [Real.sqrt_nonneg d]))
  have hr1 : r < 1 := hr_half.trans (by linarith)
  have hh_r : h ≤ r := hh_q.trans (by linarith)
  have hint := integrableOn_ball_pLaplaceVec_sub_of_isBoundedContDiffOn hp (hφ2.of_le (by norm_num))
    hx hr_half
  have hsplit := abs_discreteFracPLapMid_sub_fracPLaplacianPV_le hs₁ (by linarith) hh0 hr0 hint
  have hpref : (p + (d : ℝ)) / (p * (1 - s) * r ^ ((d : ℝ) + s * p)) =
      κ_op * r ^ (-((d : ℝ) + s * p)) := by
    rw [Real.rpow_neg hr0.le]; dsimp [κ_op]; rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  have hrate_pow : r ^ (p - 1 - s * p) * h ≤ discErrRate p s γ r h :=
    rpow_p_sub_one_sub_sp_mul_h_le_discErrRate hr0 hr1 hh0 hh_r
  have hterm1 : κ_op * r ^ (-((d : ℝ) + s * p)) *
      |symmBallIntegral p φ r x - tilingBallIntegral p φ h r x| ≤
      (κ_op * C₁) * discErrRate p s γ r h := by
    have hb := hB1 hr0 hrR hh0 hh_q hx
    calc κ_op * r ^ (-((d : ℝ) + s * p)) *
          |symmBallIntegral p φ r x - tilingBallIntegral p φ h r x|
        ≤ κ_op * r ^ (-((d : ℝ) + s * p)) * (C₁ * r ^ (p + (d : ℝ) - 1) * h) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (κ_op * C₁) * ((r ^ (-((d : ℝ) + s * p)) * r ^ (p + (d : ℝ) - 1)) * h) := by ring
      _ = (κ_op * C₁) * (r ^ (p - 1 - s * p) * h) := by
          rw [← Real.rpow_add hr0, show -((d : ℝ) + s * p) + (p + (d : ℝ) - 1) =
            p - 1 - s * p by ring]
      _ ≤ (κ_op * C₁) * discErrRate p s γ r h :=
          mul_le_mul_of_nonneg_left hrate_pow (by positivity)
  have hterm2 : κ_op * r ^ (-((d : ℝ) + s * p)) *
      |tilingBallIntegral p φ h r x - discreteBallSum p φ h r x| ≤
      2 * (κ_op * C₂) * discErrRate p s γ r h := by
    have hb := hB2 hr0 hrR hh0 hh_q hx
    have hq := ball_quad_term_le_discErrRate (d := d) (p := p) (s := s) (γ := γ) hr0 hr1 hh0 hh_r
    calc κ_op * r ^ (-((d : ℝ) + s * p)) *
          |tilingBallIntegral p φ h r x - discreteBallSum p φ h r x|
        ≤ κ_op * r ^ (-((d : ℝ) + s * p)) * (C₂ * _) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (κ_op * C₂) * (r ^ (-((d : ℝ) + s * p)) * _) := by ring
      _ ≤ (κ_op * C₂) * (2 * discErrRate p s γ r h) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 2 * (κ_op * C₂) * discErrRate p s γ r h := by ring
  have hterm3 : |tailIntegral s p φ r x - tilingTailIntegral s p φ h r x| ≤
      C₃ * discErrRate p s γ r h := by
    have hb := hT1 hr0 hrR hh0 hh_q hx
    calc |tailIntegral s p φ r x - tilingTailIntegral s p φ h r x|
        ≤ C₃ * r ^ (p - 1 - s * p) * h := hb
      _ = C₃ * (r ^ (p - 1 - s * p) * h) := by ring
      _ ≤ C₃ * discErrRate p s γ r h := mul_le_mul_of_nonneg_left hrate_pow hC₃_pos.le
  have hterm4 : |tilingTailIntegral s p φ h r x - discreteTailSumMid s p φ h r x| ≤
      2 * C₄ * discErrRate p s γ r h :=
    ((hT2 hr0 hrR hh0 hh_le hx).trans
      (mul_le_mul_of_nonneg_left
        (tail_mid_term_le_discErrRate hr0 hh0 hh_r) hC₄_pos.le)).trans_eq
      (by ring)
  have hterm5 : |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x| ≤
      C₅ * discErrRate p s γ r h := by
    have hr_asymp : r ^ (γ + p * (1 - s)) ≤ discErrRate p s γ r h := by
      rw [discErrRate_def]; split_ifs
      · linarith [mul_nonneg (Real.rpow_nonneg hr0.le (p * (1 - s) - 3)) (sq_nonneg h),
          mul_nonneg (Real.rpow_nonneg hr0.le (min 0 (p * (1 - s) - 2))) hh0.le]
      · linarith [mul_nonneg (Real.rpow_nonneg hh0.le (p - 1)) (Real.rpow_nonneg hr0.le (-s * p)),
          mul_nonneg (Real.rpow_nonneg hr0.le (min 0 (p * (1 - s) - 2))) hh0.le]
      · exact le_add_of_nonneg_left
          (mul_nonneg (Real.rpow_nonneg hh0.le (p - 1)) (Real.rpow_nonneg hr0.le (-s * p)))
    exact (hA hr0 hrRa hx).trans (mul_le_mul_of_nonneg_left hr_asymp hC₅_pos.le)
  rw [hpref, mul_add] at hsplit
  exact hsplit.trans (by
    dsimp [C_tot]
    linarith [hterm1, hterm2, hterm3, hterm4, hterm5])

/-- Quantitative `(r, h)` bound for `discreteFracPLapInt` in the uniform regime (`2 ≤ p`,
`γ = unifConvOrder p`) under global Lipschitz regularity. -/
theorem abs_discreteFracPLapInt_sub_fracPLaplacianPV_unif_le (hd : 1 ≤ d) {s p : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 ≤ p) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < R / (2 * (1 + Real.sqrt d / 8)) →
      0 < h → h ≤ r / 4 → ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        |discreteFracPLapInt s p h r φ x - fracPLaplacianPV s p φ x| ≤
          C * discErrRate p s (unifConvOrder p) r h := by
  have hd_eucl : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  have hmin : min (R / 2) (R / (2 * (1 + Real.sqrt d / 8))) =
      R / (2 * (1 + Real.sqrt d / 8)) :=
    min_eq_right (div_le_div_of_nonneg_left hR0.le two_pos (by linarith [Real.sqrt_nonneg d]))
  simpa only [hmin] using abs_discreteFracPLapInt_sub_fracPLaplacianPV_le_of_asymp hd hs₀ hs₁
    (by linarith) hR0 hR1 hφ hbdd hlip (Or.inl hp)
    (exists_negFracPLaplacianPV_sub_asympExpFracPLap_unif hd_eucl hs₀ hs₁ hp hR1 hφ
      hlip.continuous.aestronglyMeasurable hbdd)

/-- Quantitative `(r, h)` bound for `discreteFracPLapMid` in the uniform regime (`2 ≤ p`,
`γ = unifConvOrder p`) under global Lipschitz regularity. -/
theorem abs_discreteFracPLapMid_sub_fracPLaplacianPV_unif_le (hd : 1 ≤ d) {s p : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 ≤ p) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < R / (2 * (1 + Real.sqrt d / 8)) →
      0 < h → h ≤ r / (4 * Real.sqrt d) → ∀ {x : EuclideanSpace ℝ (Fin d)},
        x ∈ Metric.ball x₀ (R / 2) →
          |discreteFracPLapMid s p h r φ x - fracPLaplacianPV s p φ x| ≤
            C * discErrRate p s (unifConvOrder p) r h := by
  have hd_eucl : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  have hmin : min (R / 2) (R / (2 * (1 + Real.sqrt d / 8))) =
      R / (2 * (1 + Real.sqrt d / 8)) :=
    min_eq_right (div_le_div_of_nonneg_left hR0.le two_pos (by linarith [Real.sqrt_nonneg d]))
  simpa only [hmin] using abs_discreteFracPLapMid_sub_fracPLaplacianPV_le_of_asymp hd hs₀ hs₁
    (by linarith) hR0 hR1 hφ hbdd hlip (Or.inl hp)
    (exists_negFracPLaplacianPV_sub_asympExpFracPLap_unif hd_eucl hs₀ hs₁ hp hR1 hφ
      hlip.continuous.aestronglyMeasurable hbdd)

/-- Quantitative `(r, h)` bound for `discreteFracPLapInt` in the non-critical regime
(`IsNoncritConvOrder p γ`, `0 < gradInfNorm (ball x₀ R) φ`) under global Lipschitz regularity. -/
theorem abs_discreteFracPLapInt_sub_fracPLaplacianPV_noncrit_le (hd : 1 ≤ d) {s p γ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hγ : IsNoncritConvOrder p γ)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r →
      r < min (noncritRadius x₀ R φ) (R / (2 * (1 + Real.sqrt d / 8))) →
      0 < h → h ≤ r / 4 → ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        |discreteFracPLapInt s p h r φ x - fracPLaplacianPV s p φ x| ≤
          C * discErrRate p s γ r h := by
  have hd_eucl : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  exact abs_discreteFracPLapInt_sub_fracPLaplacianPV_le_of_asymp hd hs₀ hs₁ hγ.one_lt_and_pos.1
    hR0 hR1 hφ hbdd hlip (Or.inr hgrad)
    (exists_negFracPLaplacianPV_sub_asympExpFracPLap_noncrit hd_eucl hs₀ hs₁ hγ hR1 hφ
      hlip.continuous.aestronglyMeasurable hbdd hgrad)

/-- Quantitative `(r, h)` bound for `discreteFracPLapMid` in the non-critical regime
(`IsNoncritConvOrder p γ`, `0 < gradInfNorm (ball x₀ R) φ`) under global Lipschitz regularity. -/
theorem abs_discreteFracPLapMid_sub_fracPLaplacianPV_noncrit_le (hd : 1 ≤ d) {s p γ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hγ : IsNoncritConvOrder p γ)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r →
      r < min (noncritRadius x₀ R φ) (R / (2 * (1 + Real.sqrt d / 8))) →
      0 < h → h ≤ r / (4 * Real.sqrt d) → ∀ {x : EuclideanSpace ℝ (Fin d)},
        x ∈ Metric.ball x₀ (R / 2) →
          |discreteFracPLapMid s p h r φ x - fracPLaplacianPV s p φ x| ≤
            C * discErrRate p s γ r h := by
  have hd_eucl : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  exact abs_discreteFracPLapMid_sub_fracPLaplacianPV_le_of_asymp hd hs₀ hs₁ hγ.one_lt_and_pos.1
    hR0 hR1 hφ hbdd hlip (Or.inr hgrad)
    (exists_negFracPLaplacianPV_sub_asympExpFracPLap_noncrit hd_eucl hs₀ hs₁ hγ hR1 hφ
      hlip.continuous.aestronglyMeasurable hbdd hgrad)

/-- Quantitative `(r, h)` bound for `discreteFracPLapInt` in dimension `d = 1` (`γ = 2`,
`0 < gradInfNorm (ball x₀ R) φ`) under global Lipschitz regularity. -/
theorem abs_discreteFracPLapInt_sub_fracPLaplacianPV_one_dim_le {s p : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 1 < p) {x₀ : EuclideanSpace ℝ (Fin 1)} {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) {φ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r →
      r < min (noncritRadius1D x₀ R φ) (R / (2 * (1 + Real.sqrt (1 : ℕ) / 8))) →
      0 < h → h ≤ r / 4 → ∀ {x : EuclideanSpace ℝ (Fin 1)}, x ∈ Metric.ball x₀ (R / 2) →
        |discreteFracPLapInt s p h r φ x - fracPLaplacianPV s p φ x| ≤
          C * discErrRate p s 2 r h := by
  have hd1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  exact abs_discreteFracPLapInt_sub_fracPLaplacianPV_le_of_asymp le_rfl hs₀ hs₁ hp hR0 hR1 hφ hbdd
    hlip (Or.inr hgrad)
    (exists_negFracPLaplacianPV_sub_asympExpFracPLap_le_of_finrank_eq_one hd1 hs₀ hs₁ hp hR1 hφ
      hlip.continuous.aestronglyMeasurable hbdd hgrad)

/-- Quantitative `(r, h)` bound for `discreteFracPLapMid` in dimension `d = 1` (`γ = 2`,
`0 < gradInfNorm (ball x₀ R) φ`) under global Lipschitz regularity. -/
theorem abs_discreteFracPLapMid_sub_fracPLaplacianPV_one_dim_le {s p : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 1 < p) {x₀ : EuclideanSpace ℝ (Fin 1)} {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) {φ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r →
      r < min (noncritRadius1D x₀ R φ) (R / (2 * (1 + Real.sqrt (1 : ℕ) / 8))) →
      0 < h → h ≤ r / (4 * Real.sqrt (1 : ℕ)) → ∀ {x : EuclideanSpace ℝ (Fin 1)},
        x ∈ Metric.ball x₀ (R / 2) →
          |discreteFracPLapMid s p h r φ x - fracPLaplacianPV s p φ x| ≤
            C * discErrRate p s 2 r h := by
  have hd1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  exact abs_discreteFracPLapMid_sub_fracPLaplacianPV_le_of_asymp le_rfl hs₀ hs₁ hp hR0 hR1 hφ hbdd
    hlip (Or.inr hgrad)
    (exists_negFracPLaplacianPV_sub_asympExpFracPLap_le_of_finrank_eq_one hd1 hs₀ hs₁ hp hR1 hφ
      hlip.continuous.aestronglyMeasurable hbdd hgrad)

end MasterErrorBounds

end Papers.arxiv_2303_02502

end
