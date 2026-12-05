module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Partha Pratim Roy, "The
   third Hankel determinant for inverse coefficients of starlike functions of order 1/2",
   arXiv:2307.02746 (v1), https://arxiv.org/abs/2307.02746. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.HankelDeterminant

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import PaperLib.Analysis.UnivalentFunctions.LiberaZlotkiewicz
import PaperLib.Analysis.UnivalentFunctions.MarxStrohhacker

/-!
# Coefficient Relations and Carathéodory Parameterization on $\mathcal{S}^*(1/2)$

This module formalizes the foundational coefficient lemmas and identities from Section 1 and the
beginning of Section 2 of Molla Basir Ahamed and Partha Pratim Roy, *The third Hankel determinant
for inverse coefficients of starlike functions of order 1/2* (`arXiv:2307.02746v1`), strictly
inside `namespace Papers.arxiv_2307_02746` on canonical `PaperLib` carriers:

- **Lemma 1.1**: fourth-order Carathéodory–Libera–Złotkiewicz coefficient
  parameterization (`lem_liberaZlotkiewicz_four`) for `p ∈ Complex.IsNormalizedCaratheodory` with
  positive real `c₁ > 0` (and its `0 ≤ c` extension).
- **Differential equation**: for `f ∈ Complex.IsStarlikeOfOrder (1 / 2)`,
  `starlikeHalfCaratheodory f := fun z ↦ 2 * logDerivNormalized f z - 1` belongs to
  `Complex.IsNormalizedCaratheodory` and satisfies `z * deriv f z = ((p z + 1) / 2) * f z` on
  `Metric.ball (0 : ℂ) 1`.
- **Coefficient equations (`\label{e-2.2}`, `\label{e-2.10}`–`\label{Eq-2.8}`)**:
  exact expressions for `a₂..a₅` and `A₂..A₅` in terms of `c₁..c₄` of `starlikeHalfCaratheodory f`.
- **Third Hankel determinant polynomials**: exact polynomial expansions of
  `9216 * taylorHankelDet (localInvZero f) 3 1` and `9216 * taylorHankelDet f 3 1` in `c₁..c₄`.
- **Rotational reduction**: for every `f ∈ Complex.IsStarlikeOfOrder (1 / 2)`, there exists a
  unit rotation `fu z = u⁻¹ * f (u * z)` preserving `IsStarlikeOfOrder (1 / 2)` and both third
  Hankel determinant moduli while normalizing `c₁` of `starlikeHalfCaratheodory fu` to a
  nonnegative real `c ∈ [0, 2]`.

## Main declarations

- `Papers.arxiv_2307_02746.lem_liberaZlotkiewicz_four`
- `Papers.arxiv_2307_02746.starlikeHalfCaratheodory`
- `Papers.arxiv_2307_02746.taylorCoeffZero_two_of_isStarlikeOfOrder_half`,
  `Papers.arxiv_2307_02746.taylorCoeffZero_three_of_isStarlikeOfOrder_half`,
  `Papers.arxiv_2307_02746.taylorCoeffZero_four_of_isStarlikeOfOrder_half`,
  `Papers.arxiv_2307_02746.taylorCoeffZero_five_of_isStarlikeOfOrder_half`
- `Papers.arxiv_2307_02746.invTaylorCoeff_two_of_isStarlikeOfOrder_half`,
  `Papers.arxiv_2307_02746.invTaylorCoeff_three_of_isStarlikeOfOrder_half`,
  `Papers.arxiv_2307_02746.invTaylorCoeff_four_of_isStarlikeOfOrder_half`,
  `Papers.arxiv_2307_02746.invTaylorCoeff_five_of_isStarlikeOfOrder_half`
- `Papers.arxiv_2307_02746.taylorHankelDet_localInvZero_three_one_eq_caratheodory_poly`,
  `Papers.arxiv_2307_02746.taylorHankelDet_three_one_eq_caratheodory_poly`
- `Papers.arxiv_2307_02746.exists_conj_unit_isStarlikeOfOrder_half_coeff_one_nonneg`

## Source correspondence

In `main.tex` (`arXiv:2307.02746v1`):

- `\label{lem-1.1}`: `Papers.arxiv_2307_02746.lem_liberaZlotkiewicz_four`.
- `\label{partha}`, `\label{e-2.2}`: `Papers.arxiv_2307_02746.starlikeHalfCaratheodory`,
  `Papers.arxiv_2307_02746.id_mul_deriv_eq_of_isStarlikeOfOrder_half`,
  `Papers.arxiv_2307_02746.taylorCoeffZero_two_of_isStarlikeOfOrder_half`,
  `Papers.arxiv_2307_02746.taylorCoeffZero_three_of_isStarlikeOfOrder_half`,
  `Papers.arxiv_2307_02746.taylorCoeffZero_four_of_isStarlikeOfOrder_half`,
  `Papers.arxiv_2307_02746.taylorCoeffZero_five_of_isStarlikeOfOrder_half`.
- `\label{e-2.6}`, `\label{e-2.10}`–`\label{Eq-2.8}`:
  `Papers.arxiv_2307_02746.invTaylorCoeff_two_of_isStarlikeOfOrder_half`,
  `Papers.arxiv_2307_02746.invTaylorCoeff_three_of_isStarlikeOfOrder_half`,
  `Papers.arxiv_2307_02746.invTaylorCoeff_four_of_isStarlikeOfOrder_half`,
  `Papers.arxiv_2307_02746.invTaylorCoeff_five_of_isStarlikeOfOrder_half`.
- `\label{e-2.14}`:
  `Papers.arxiv_2307_02746.taylorHankelDet_localInvZero_three_one_eq_caratheodory_poly`,
  `Papers.arxiv_2307_02746.taylorHankelDet_three_one_eq_caratheodory_poly`,
  `Papers.arxiv_2307_02746.exists_conj_unit_isStarlikeOfOrder_half_coeff_one_nonneg`.

## Formalization notes

See `Papers/arxiv_2307_02746/README.md` (`## Formalization Notes`) for the exponent repair in
`\label{e-1.5}` of `main.tex`.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2307_02746

/-! ### Lemma 1.1: Fourth-order Carathéodory coefficient representation -/

section CaratheodoryLemma

/-- **Lemma 1.1:** For `p ∈ Complex.IsNormalizedCaratheodory` whose first
Taylor coefficient `c₁ = taylorCoeffZero p 1` is a positive real `(c : ℂ)` with `0 < c`, there
exist `δ, η, ρ ∈ Metric.closedBall (0 : ℂ) 1` expressing `2 * c₂`, `4 * c₃`, and `8 * c₄`
explicitly in terms of `c`, `δ`, `η`, `ρ`. -/
theorem lem_liberaZlotkiewicz_four {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) {c : ℝ}
    (hc : 0 < c) (hc₁ : taylorCoeffZero p 1 = (c : ℂ)) :
    ∃ δ ∈ Metric.closedBall (0 : ℂ) 1, ∃ η ∈ Metric.closedBall (0 : ℂ) 1,
      ∃ ρ ∈ Metric.closedBall (0 : ℂ) 1,
        2 * taylorCoeffZero p 2 = (c : ℂ) ^ 2 + δ * ((4 - c ^ 2 : ℝ) : ℂ) ∧
        4 * taylorCoeffZero p 3 =
          (c : ℂ) ^ 3 + 2 * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ -
            ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ ^ 2 +
            2 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) * η ∧
        8 * taylorCoeffZero p 4 =
          (c : ℂ) ^ 4 +
            ((4 - c ^ 2 : ℝ) : ℂ) * δ *
              ((c : ℂ) ^ 2 * (δ ^ 2 - 3 * δ + 3) + 4 * δ) -
            4 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) *
              ((c : ℂ) * (δ - 1) * η + starRingEnd ℂ δ * η ^ 2 -
                ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ) :=
  (hp.exists_coeff_one_to_four_real_nonneg_repr hc.le hc₁).2

end CaratheodoryLemma

/-! ### Associated Carathéodory function and starlike differential equation -/

section AssociatedCaratheodory

/-- The normalized Carathéodory function `p(z) = 2 * logDerivNormalized f z - 1` associated to
`f ∈ Complex.IsStarlikeOfOrder (1 / 2)`. -/
noncomputable def starlikeHalfCaratheodory (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  2 * logDerivNormalized f z - 1

/-- Definitional formula for `starlikeHalfCaratheodory`. -/
theorem starlikeHalfCaratheodory_def (f : ℂ → ℂ) :
    starlikeHalfCaratheodory f = fun z ↦ 2 * logDerivNormalized f z - 1 := by
  ext z
  rw [starlikeHalfCaratheodory]

/-- Pointwise evaluation formula for `starlikeHalfCaratheodory`. -/
@[simp, grind =]
theorem starlikeHalfCaratheodory_apply (f : ℂ → ℂ) (z : ℂ) :
    starlikeHalfCaratheodory f z = 2 * logDerivNormalized f z - 1 := by
  rw [starlikeHalfCaratheodory]

/-- At `0`, `starlikeHalfCaratheodory f 0 = 1`. -/
theorem starlikeHalfCaratheodory_zero (f : ℂ → ℂ) :
    starlikeHalfCaratheodory f 0 = 1 := by
  simp only [starlikeHalfCaratheodory_apply, logDerivNormalized_zero]
  norm_num

/-- For every `f ∈ Complex.IsStarlikeOfOrder (1 / 2)`, `starlikeHalfCaratheodory f` belongs to
`Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_starlikeHalfCaratheodory {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) :
    IsNormalizedCaratheodory (starlikeHalfCaratheodory f) := by
  have hcar := hf.isNormalizedCaratheodory
  have hfun : (fun z ↦ (logDerivNormalized f z - ((1 / 2 : ℝ) : ℂ)) /
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ)) = starlikeHalfCaratheodory f := by
    ext z
    simp only [starlikeHalfCaratheodory_apply]
    push_cast
    ring
  rwa [hfun] at hcar

/-- Differential equation `\label{partha}`: every `f ∈ Complex.IsStarlikeOfOrder (1 / 2)` satisfies
`z * deriv f z = (1 / 2) * (starlikeHalfCaratheodory f z + 1) * f z` on `Metric.ball (0 : ℂ) 1`. -/
theorem id_mul_deriv_eq_of_isStarlikeOfOrder_half {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv f z = (1 / 2 : ℂ) * (starlikeHalfCaratheodory f z + 1) * f z := by
  have hfA := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  have hhalf : (1 / 2 : ℂ) * (starlikeHalfCaratheodory f z + 1) = logDerivNormalized f z := by
    simp only [starlikeHalfCaratheodory_apply]
    ring
  rw [hhalf]
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hfA.map_zero]
  · have hfz : f z ≠ 0 := by
      rw [hfA.eq_mul_dslope z]
      exact mul_ne_zero hz0 (hf.2.1 z hz)
    have hdiff : DifferentiableAt ℂ f z :=
      hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    rw [logDerivNormalized_eq_mul_deriv_div hdiff hfA.map_zero hz0 hfz, div_mul_cancel₀ _ hfz]

end AssociatedCaratheodory

/-! ### Taylor and inverse Taylor coefficients up to order 5 -/

section CoefficientIdentities

private lemma analyticAt_starlikeHalfCaratheodory {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) : AnalyticAt ℂ (starlikeHalfCaratheodory f) 0 :=
  (isCaratheodoryOnDisc_iff.mp
    (isNormalizedCaratheodory_iff.mp
      (isNormalizedCaratheodory_starlikeHalfCaratheodory hf)).1).1.analyticAt
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))

private lemma taylorCoeffZero_half_add_one_zero {f : ℂ → ℂ} :
    taylorCoeffZero (fun z ↦ (1 / 2 : ℂ) * (starlikeHalfCaratheodory f z + 1)) 0 = 1 := by
  rw [taylorCoeffZero_zero, starlikeHalfCaratheodory_zero]
  norm_num

private lemma taylorCoeffZero_half_add_one_succ {f : ℂ → ℂ} (n : ℕ) :
    taylorCoeffZero (fun z ↦ (1 / 2 : ℂ) * (starlikeHalfCaratheodory f z + 1)) (n + 1) =
      (1 / 2 : ℂ) * taylorCoeffZero (starlikeHalfCaratheodory f) (n + 1) := by
  simp only [taylorCoeffZero_def, iteratedDeriv_const_mul_field, add_comm _ (1 : ℂ),
    iteratedDeriv_const_add (Nat.succ_pos n)]
  ring

private lemma starlikeHalf_coeff_recurrence {f : ℂ → ℂ} (hf : IsStarlikeOfOrder (1 / 2) f)
    (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) =
      ∑ k ∈ Finset.range (n + 2),
        taylorCoeffZero (fun z ↦ (1 / 2 : ℂ) * (starlikeHalfCaratheodory f z + 1)) k *
          taylorCoeffZero f (n + 1 - k) := by
  have hfA := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  have hf_an : AnalyticAt ℂ f 0 :=
    hfA.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hp_an : AnalyticAt ℂ (starlikeHalfCaratheodory f) 0 :=
    analyticAt_starlikeHalfCaratheodory hf
  have hq_an : AnalyticAt ℂ (fun z ↦ (1 / 2 : ℂ) * (starlikeHalfCaratheodory f z + 1)) 0 :=
    analyticAt_const.mul (hp_an.add analyticAt_const)
  have hev : (fun z ↦ z * deriv f z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ ((1 / 2 : ℂ) * (starlikeHalfCaratheodory f z + 1)) * f z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact id_mul_deriv_eq_of_isStarlikeOfOrder_half hf hz
  have hL : taylorCoeffZero (fun z ↦ z * deriv f z) (n + 1) =
      ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) := by
    rw [taylorCoeffZero_id_mul hf_an.deriv n, taylorCoeffZero_def, taylorCoeffZero_def,
      ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hfac, hn1]
  have heq_tc : taylorCoeffZero (fun z ↦ z * deriv f z) (n + 1) =
      taylorCoeffZero (fun z ↦ ((1 / 2 : ℂ) * (starlikeHalfCaratheodory f z + 1)) * f z)
        (n + 1) := by
    simp only [taylorCoeffZero_def, hev.iteratedDeriv_eq (n + 1)]
  rw [← hL, heq_tc]
  exact taylorCoeffZero_mul_of_analyticAt hq_an hf_an (n + 1)

private lemma starlikeHalf_coeffs_two_to_five {f : ℂ → ℂ} (hf : IsStarlikeOfOrder (1 / 2) f) :
    let c₁ := taylorCoeffZero (starlikeHalfCaratheodory f) 1
    let c₂ := taylorCoeffZero (starlikeHalfCaratheodory f) 2
    let c₃ := taylorCoeffZero (starlikeHalfCaratheodory f) 3
    let c₄ := taylorCoeffZero (starlikeHalfCaratheodory f) 4
    taylorCoeffZero f 2 = c₁ / 2 ∧
      taylorCoeffZero f 3 = (2 * c₂ + c₁ ^ 2) / 8 ∧
      taylorCoeffZero f 4 = (8 * c₃ + 6 * c₁ * c₂ + c₁ ^ 3) / 48 ∧
      taylorCoeffZero f 5 =
        (48 * c₄ + 32 * c₁ * c₃ + 12 * c₂ ^ 2 + 12 * c₁ ^ 2 * c₂ + c₁ ^ 4) / 384 := by
  have hfA := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  have ha0 : taylorCoeffZero f 0 = 0 := hfA.taylorCoeffZero_eq_zero
  have ha1 : taylorCoeffZero f 1 = 1 := hfA.taylorCoeffZero_eq_one
  have h0 := taylorCoeffZero_half_add_one_zero (f := f)
  have hs := fun k ↦ taylorCoeffZero_half_add_one_succ (f := f) k
  have hrec1 := starlikeHalf_coeff_recurrence hf 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hrec1
  simp only [Nat.sub_self, show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_zero, h0, hs 0, hs 1,
    ha0, ha1] at hrec1
  have ha2 : taylorCoeffZero f 2 = taylorCoeffZero (starlikeHalfCaratheodory f) 1 / 2 := by
    push_cast at hrec1
    linear_combination hrec1
  have hrec2 := starlikeHalf_coeff_recurrence hf 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hrec2
  simp only [Nat.sub_self, show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl,
    Nat.sub_zero, h0, hs 0, hs 1, hs 2, ha0, ha1, ha2] at hrec2
  have ha3 : taylorCoeffZero f 3 =
      (2 * taylorCoeffZero (starlikeHalfCaratheodory f) 2 +
        taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 2) / 8 := by
    push_cast at hrec2
    linear_combination hrec2 / 2
  have hrec3 := starlikeHalf_coeff_recurrence hf 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hrec3
  simp only [Nat.sub_self, show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl,
    show (4 - 3 : ℕ) = 1 by rfl, Nat.sub_zero, h0, hs 0, hs 1, hs 2, hs 3,
    ha0, ha1, ha2, ha3] at hrec3
  have ha4 : taylorCoeffZero f 4 =
      (8 * taylorCoeffZero (starlikeHalfCaratheodory f) 3 +
        6 * taylorCoeffZero (starlikeHalfCaratheodory f) 1 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 2 +
        taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 3) / 48 := by
    push_cast at hrec3
    linear_combination hrec3 / 3
  have hrec4 := starlikeHalf_coeff_recurrence hf 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hrec4
  simp only [Nat.sub_self, show (5 - 1 : ℕ) = 4 by rfl, show (5 - 2 : ℕ) = 3 by rfl,
    show (5 - 3 : ℕ) = 2 by rfl, show (5 - 4 : ℕ) = 1 by rfl, Nat.sub_zero,
    h0, hs 0, hs 1, hs 2, hs 3, hs 4, ha0, ha1, ha2, ha3, ha4] at hrec4
  have ha5 : taylorCoeffZero f 5 =
      (48 * taylorCoeffZero (starlikeHalfCaratheodory f) 4 +
        32 * taylorCoeffZero (starlikeHalfCaratheodory f) 1 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 3 +
        12 * taylorCoeffZero (starlikeHalfCaratheodory f) 2 ^ 2 +
        12 * taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 2 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 2 +
        taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 4) / 384 := by
    push_cast at hrec4
    linear_combination hrec4 / 4
  exact ⟨ha2, ha3, ha4, ha5⟩

/-- Second Taylor coefficient `a₂ = c₁ / 2` for `f ∈ Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem taylorCoeffZero_two_of_isStarlikeOfOrder_half {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) :
    taylorCoeffZero f 2 = taylorCoeffZero (starlikeHalfCaratheodory f) 1 / 2 :=
  (starlikeHalf_coeffs_two_to_five hf).1

/-- Third Taylor coefficient `a₃ = (2 c₂ + c₁²) / 8` for
`f ∈ Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem taylorCoeffZero_three_of_isStarlikeOfOrder_half {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) :
    taylorCoeffZero f 3 =
      (2 * taylorCoeffZero (starlikeHalfCaratheodory f) 2 +
        taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 2) / 8 :=
  (starlikeHalf_coeffs_two_to_five hf).2.1

/-- Fourth Taylor coefficient `a₄ = (8 c₃ + 6 c₁ c₂ + c₁³) / 48` for
`f ∈ Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem taylorCoeffZero_four_of_isStarlikeOfOrder_half {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) :
    taylorCoeffZero f 4 =
      (8 * taylorCoeffZero (starlikeHalfCaratheodory f) 3 +
        6 * taylorCoeffZero (starlikeHalfCaratheodory f) 1 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 2 +
        taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 3) / 48 :=
  (starlikeHalf_coeffs_two_to_five hf).2.2.1

/-- Fifth Taylor coefficient `a₅ = (48 c₄ + 32 c₁ c₃ + 12 c₂² + 12 c₁² c₂ + c₁⁴) / 384` for
`f ∈ Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem taylorCoeffZero_five_of_isStarlikeOfOrder_half {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) :
    taylorCoeffZero f 5 =
      (48 * taylorCoeffZero (starlikeHalfCaratheodory f) 4 +
        32 * taylorCoeffZero (starlikeHalfCaratheodory f) 1 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 3 +
        12 * taylorCoeffZero (starlikeHalfCaratheodory f) 2 ^ 2 +
        12 * taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 2 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 2 +
        taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 4) / 384 :=
  (starlikeHalf_coeffs_two_to_five hf).2.2.2

/-- Second inverse Taylor coefficient `A₂ = -c₁ / 2` for
`f ∈ Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem invTaylorCoeff_two_of_isStarlikeOfOrder_half {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) :
    invTaylorCoeff f 2 = -taylorCoeffZero (starlikeHalfCaratheodory f) 1 / 2 := by
  have hfA := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  rw [hfA.invTaylorCoeff_two, taylorCoeffZero_two_of_isStarlikeOfOrder_half hf]
  ring

/-- Third inverse Taylor coefficient `A₃ = (3 / 8) c₁² - (1 / 4) c₂` for
`f ∈ Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem invTaylorCoeff_three_of_isStarlikeOfOrder_half {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) :
    invTaylorCoeff f 3 =
      (3 / 8 : ℂ) * taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 2 -
        (1 / 4 : ℂ) * taylorCoeffZero (starlikeHalfCaratheodory f) 2 := by
  have hfA := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  rw [hfA.invTaylorCoeff_three, taylorCoeffZero_two_of_isStarlikeOfOrder_half hf,
    taylorCoeffZero_three_of_isStarlikeOfOrder_half hf]
  ring

/-- Fourth inverse Taylor coefficient `A₄ = -(1/3) c₁³ + (1/2) c₁ c₂ - (1/6) c₃` for
`f ∈ Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem invTaylorCoeff_four_of_isStarlikeOfOrder_half {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) :
    invTaylorCoeff f 4 =
      -(1 / 3 : ℂ) * taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 3 +
        (1 / 2 : ℂ) * taylorCoeffZero (starlikeHalfCaratheodory f) 1 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 2 -
        (1 / 6 : ℂ) * taylorCoeffZero (starlikeHalfCaratheodory f) 3 := by
  have hfA := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  rw [hfA.invTaylorCoeff_four, taylorCoeffZero_two_of_isStarlikeOfOrder_half hf,
    taylorCoeffZero_three_of_isStarlikeOfOrder_half hf,
    taylorCoeffZero_four_of_isStarlikeOfOrder_half hf]
  ring

/-- Fifth inverse Taylor coefficient
`A₅ = (125/384) c₁⁴ - (25/32) c₁² c₂ + (5/32) c₂² + (5/12) c₁ c₃ - (1/8) c₄` for
`f ∈ Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem invTaylorCoeff_five_of_isStarlikeOfOrder_half {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) :
    invTaylorCoeff f 5 =
      (125 / 384 : ℂ) * taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 4 -
        (25 / 32 : ℂ) * taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 2 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 2 +
        (5 / 32 : ℂ) * taylorCoeffZero (starlikeHalfCaratheodory f) 2 ^ 2 +
        (5 / 12 : ℂ) * taylorCoeffZero (starlikeHalfCaratheodory f) 1 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 3 -
        (1 / 8 : ℂ) * taylorCoeffZero (starlikeHalfCaratheodory f) 4 := by
  have hfA := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  rw [hfA.invTaylorCoeff_five, taylorCoeffZero_two_of_isStarlikeOfOrder_half hf,
    taylorCoeffZero_three_of_isStarlikeOfOrder_half hf,
    taylorCoeffZero_four_of_isStarlikeOfOrder_half hf,
    taylorCoeffZero_five_of_isStarlikeOfOrder_half hf]
  ring

/-- Polynomial identity `\label{e-2.14}` for the third inverse Hankel determinant of
`f ∈ Complex.IsStarlikeOfOrder (1 / 2)`:
`9216 * H₃(1)(f⁻¹) = 17 c₁⁶ - 102 c₁⁴ c₂ + 32 c₁³ c₃ + 180 c₁² c₂² - 144 c₁² c₄ +
  192 c₁ c₂ c₃ - 216 c₂³ + 288 c₂ c₄ - 256 c₃²`. -/
theorem taylorHankelDet_localInvZero_three_one_eq_caratheodory_poly {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) :
    9216 * taylorHankelDet (localInvZero f) 3 1 =
      17 * taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 6 -
        102 * taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 4 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 2 +
        32 * taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 3 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 3 +
        180 * taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 2 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 2 ^ 2 -
        144 * taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 2 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 4 +
        192 * taylorCoeffZero (starlikeHalfCaratheodory f) 1 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 2 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 3 -
        216 * taylorCoeffZero (starlikeHalfCaratheodory f) 2 ^ 3 +
        288 * taylorCoeffZero (starlikeHalfCaratheodory f) 2 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 4 -
        256 * taylorCoeffZero (starlikeHalfCaratheodory f) 3 ^ 2 := by
  have hfA := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  rw [hfA.taylorHankelDet_localInvZero_three_one,
    invTaylorCoeff_two_of_isStarlikeOfOrder_half hf,
    invTaylorCoeff_three_of_isStarlikeOfOrder_half hf,
    invTaylorCoeff_four_of_isStarlikeOfOrder_half hf,
    invTaylorCoeff_five_of_isStarlikeOfOrder_half hf]
  ring

/-- Polynomial identity for the direct third Hankel determinant of
`f ∈ Complex.IsStarlikeOfOrder (1 / 2)`:
`9216 * H₃(1)(f) = -c₁⁶ + 6 c₁⁴ c₂ + 32 c₁³ c₃ - 36 c₁² c₂² - 144 c₁² c₄ +
  192 c₁ c₂ c₃ - 72 c₂³ + 288 c₂ c₄ - 256 c₃²`. -/
theorem taylorHankelDet_three_one_eq_caratheodory_poly {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) :
    9216 * taylorHankelDet f 3 1 =
      -(taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 6) +
        6 * taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 4 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 2 +
        32 * taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 3 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 3 -
        36 * taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 2 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 2 ^ 2 -
        144 * taylorCoeffZero (starlikeHalfCaratheodory f) 1 ^ 2 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 4 +
        192 * taylorCoeffZero (starlikeHalfCaratheodory f) 1 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 2 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 3 -
        72 * taylorCoeffZero (starlikeHalfCaratheodory f) 2 ^ 3 +
        288 * taylorCoeffZero (starlikeHalfCaratheodory f) 2 *
          taylorCoeffZero (starlikeHalfCaratheodory f) 4 -
        256 * taylorCoeffZero (starlikeHalfCaratheodory f) 3 ^ 2 := by
  have hfA := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  rw [taylorHankelDet_three_one_of_normalized hfA.deriv_zero,
    taylorCoeffZero_two_of_isStarlikeOfOrder_half hf,
    taylorCoeffZero_three_of_isStarlikeOfOrder_half hf,
    taylorCoeffZero_four_of_isStarlikeOfOrder_half hf,
    taylorCoeffZero_five_of_isStarlikeOfOrder_half hf]
  ring

end CoefficientIdentities

/-! ### Rotational reduction to nonnegative real `c₁ ∈ [0, 2]` -/

section RotationalReduction

/-- For every `f ∈ Complex.IsStarlikeOfOrder (1 / 2)`, there exists a unimodular scalar `u`
(`‖u‖ = 1`) such that the rotated function `fu z = u⁻¹ * f (u * z)` belongs to
`Complex.IsStarlikeOfOrder (1 / 2)`, preserves both `‖taylorHankelDet (localInvZero ·) 3 1‖` and
`‖taylorHankelDet · 3 1‖`, and satisfies `taylorCoeffZero (starlikeHalfCaratheodory fu) 1 = (c : ℂ)`
for some `c ∈ Set.Icc (0 : ℝ) 2`. -/
theorem exists_conj_unit_isStarlikeOfOrder_half_coeff_one_nonneg {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) :
    ∃ (u : ℂ) (c : ℝ),
      ‖u‖ = 1 ∧ c ∈ Set.Icc (0 : ℝ) 2 ∧
        IsStarlikeOfOrder (1 / 2) (fun z ↦ u⁻¹ * f (u * z)) ∧
        ‖taylorHankelDet (localInvZero fun z ↦ u⁻¹ * f (u * z)) 3 1‖ =
          ‖taylorHankelDet (localInvZero f) 3 1‖ ∧
        ‖taylorHankelDet (fun z ↦ u⁻¹ * f (u * z)) 3 1‖ =
          ‖taylorHankelDet f 3 1‖ ∧
        taylorCoeffZero (starlikeHalfCaratheodory fun z ↦ u⁻¹ * f (u * z)) 1 = (c : ℂ) := by
  have hp : IsNormalizedCaratheodory (starlikeHalfCaratheodory f) :=
    isNormalizedCaratheodory_starlikeHalfCaratheodory hf
  obtain ⟨u, hu, _, hc1_eq⟩ := hp.exists_unit_comp_mul_taylorCoeffZero_one_eq_norm
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  let fu : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hfA := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  have hfu : IsStarlikeOfOrder (1 / 2) fu := hf.conj_unit hu
  have hfuA := isNormalizedHolomorphicOn_ball_iff.mp hfu.1
  have hc_nonneg : 0 ≤ ‖taylorCoeffZero (starlikeHalfCaratheodory f) 1‖ := norm_nonneg _
  have hc_le : ‖taylorCoeffZero (starlikeHalfCaratheodory f) 1‖ ≤ 2 := by
    rw [taylorCoeffZero_def]
    exact hp.norm_iteratedDeriv_zero_div_factorial_le le_rfl
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hlog_eq : Set.EqOn (starlikeHalfCaratheodory fu)
      (fun z ↦ starlikeHalfCaratheodory f (u * z)) (Metric.ball 0 1) := by
    intro z hz
    simp only [starlikeHalfCaratheodory_apply]
    have hdslope_fu : Set.EqOn (dslope fu 0) (fun w ↦ dslope f 0 (u * w)) (Metric.ball 0 1) := by
      intro w _
      by_cases hw0 : w = 0
      · subst hw0
        dsimp only
        rw [mul_zero, dslope_same, dslope_same, hfuA.deriv_zero, hfA.deriv_zero]
      · have huw0 : u * w ≠ 0 := mul_ne_zero hu0 hw0
        dsimp only
        rw [hfuA.dslope_eq_div hw0, hfA.dslope_eq_div huw0]
        dsimp only [fu]
        field_simp [hu0, hw0]
    have hderiv_fu : deriv (dslope fu 0) z = u * deriv (dslope f 0) (u * z) := by
      have hev : dslope fu 0 =ᶠ[𝓝 z] fun w ↦ dslope f 0 (u * w) :=
        hdslope_fu.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
      have hfd : DifferentiableAt ℂ (dslope f 0) (u * z) :=
        hfA.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds (hmaps hz))
      have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
        simpa using (hasDerivAt_id' z).const_mul u
      have hcomp : HasDerivAt (fun w : ℂ ↦ dslope f 0 (u * w)) (deriv (dslope f 0) (u * z) * u) z :=
        hfd.hasDerivAt.comp z hlin
      rw [hev.deriv_eq, hcomp.deriv, mul_comm]
    rw [logDerivNormalized_def, logDerivNormalized_def, hdslope_fu hz, hderiv_fu,
      ← mul_assoc, mul_comm z u]
  have hev_p : starlikeHalfCaratheodory fu =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ starlikeHalfCaratheodory f (u * z) :=
    hlog_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have htc_eq : taylorCoeffZero (starlikeHalfCaratheodory fu) 1 =
      (‖taylorCoeffZero (starlikeHalfCaratheodory f) 1‖ : ℂ) := by
    rw [taylorCoeffZero_def, hev_p.iteratedDeriv_eq 1, ← taylorCoeffZero_def]
    exact hc1_eq
  exact ⟨u, ‖taylorCoeffZero (starlikeHalfCaratheodory f) 1‖, hu, ⟨hc_nonneg, hc_le⟩, hfu,
    hfA.norm_taylorHankelDet_localInvZero_conj_unit hu,
    hfA.norm_taylorHankelDet_conj_unit hu, htc_eq⟩

end RotationalReduction

end Papers.arxiv_2307_02746
