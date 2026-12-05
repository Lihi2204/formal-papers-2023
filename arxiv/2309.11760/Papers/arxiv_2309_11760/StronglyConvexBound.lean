module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Amal Shaji, "Second
   Hankel determinant for logarithmic inverse coefficients of strongly convex and strongly
   starlike functions", arXiv:2309.11760, https://arxiv.org/abs/2309.11760. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Amal Shaji,
"Second Hankel Determinant for Logarithmic Inverse Coefficients of Strongly Convex and Strongly
Starlike Functions", arXiv:2309.11760 (v1), https://arxiv.org/abs/2309.11760. Original paper
copyright (c) 2023 Vasudevarao Allu, Amal Shaji, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2309_11760/README.md.
-/
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
public import PaperLib.Analysis.UnivalentFunctions.StronglyStarlike

import PaperLib.Analysis.UnivalentFunctions.LiberaZlotkiewicz
import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax

/-!
# Second Logarithmic Inverse Hankel Determinant Bound for Strongly Convex Functions

This module establishes the sharp upper bound and extremal attainment for the modulus of the second
Hankel determinant $H_{2,1}(F_{f^{-1}} / 2) = \Gamma_1 \Gamma_3 - \Gamma_2^2$ of inverse
logarithmic coefficients over the class $\mathcal{K}_\alpha$ (`Complex.IsStronglyConvexOfOrder α`)
of strongly convex functions of order $\alpha \in (0, 1]$ on `Metric.ball (0 : ℂ) 1`, together with
the specialization at $\alpha = 1$ to the normalized convex class $\mathcal{K}$
(`Complex.IsConvexAnalytic`) for both $H_{2,1}(F_{f^{-1}} / 2)$ and $H_{2,1}(F_f / 2)$.

## Main declarations

- `Papers.arxiv_2309_11760.stronglyConvexInvLogHankelBound`: the piecewise sharp upper bound on
  `‖invLogHankelDet f 2 1‖` over $\mathcal{K}_\alpha$ (`α² / 36` for `α ≤ 1 / 3` and
  `α² (17 + 18 α + 13 α²) / (144 (4 + 6 α + α²))` for `1 / 3 < α`), with definitional, branch,
  and `α = 1` evaluation (`= 1 / 33`) lemmas.
- `Papers.arxiv_2309_11760.norm_invLogHankelDet_two_one_le_of_isStronglyConvexOfOrder`,
  `Papers.arxiv_2309_11760.exists_isStronglyConvexOfOrder_norm_invLogHankelDet_two_one_eq`,
  `Papers.arxiv_2309_11760.isGreatest_norm_invLogHankelDet_two_one_stronglyConvex`: sharp upper
  bound, extremal realization, and `IsGreatest` characterization of `‖invLogHankelDet f 2 1‖` on
  `Complex.IsStronglyConvexOfOrder α` for `0 < α ≤ 1`.
- `Papers.arxiv_2309_11760.norm_invLogHankelDet_lt_of_stronglyConvex_cayleyKernel`,
  `Papers.arxiv_2309_11760.exists_stronglyConvex_cayleyKernel_lt`: evaluation of
  `‖invLogHankelDet f 2 1‖` equal to `α² (2 + α²) / 144 < stronglyConvexInvLogHankelBound α` for
  strongly convex functions associated with the Cayley kernel $p(z) = (1 + z) / (1 - z)$ when
  `0 < α ≤ 1 / 3`.
- `Papers.arxiv_2309_11760.norm_invLogHankelDet_two_one_le_of_isConvexAnalytic`,
  `Papers.arxiv_2309_11760.exists_isConvexAnalytic_norm_invLogHankelDet_two_one_eq`,
  `Papers.arxiv_2309_11760.norm_logHankelDet_two_one_le_of_isConvexAnalytic`,
  `Papers.arxiv_2309_11760.exists_isConvexAnalytic_norm_logHankelDet_two_one_eq`: sharp upper
  bound `1 / 33` and attainment on `Complex.IsConvexAnalytic` for both `Complex.invLogHankelDet`
  and `Complex.logHankelDet`.

## Source correspondence

In `arXiv:2309.11760v1`, Section 3:

- Theorem 3.1:
  `Papers.arxiv_2309_11760.stronglyConvexInvLogHankelBound`,
  `Papers.arxiv_2309_11760.stronglyConvexInvLogHankelBound_def`,
  `Papers.arxiv_2309_11760.stronglyConvexInvLogHankelBound_of_le`,
  `Papers.arxiv_2309_11760.stronglyConvexInvLogHankelBound_of_gt`,
  `Papers.arxiv_2309_11760.stronglyConvexInvLogHankelBound_one`,
  `Papers.arxiv_2309_11760.norm_invLogHankelDet_two_one_le_of_isStronglyConvexOfOrder`,
  `Papers.arxiv_2309_11760.exists_isStronglyConvexOfOrder_norm_invLogHankelDet_two_one_eq`,
  `Papers.arxiv_2309_11760.isGreatest_norm_invLogHankelDet_two_one_stronglyConvex`,
  `Papers.arxiv_2309_11760.norm_invLogHankelDet_lt_of_stronglyConvex_cayleyKernel`,
  `Papers.arxiv_2309_11760.exists_stronglyConvex_cayleyKernel_lt`.
- Corollary 3.2:
  `Papers.arxiv_2309_11760.norm_invLogHankelDet_two_one_le_of_isConvexAnalytic`,
  `Papers.arxiv_2309_11760.exists_isConvexAnalytic_norm_invLogHankelDet_two_one_eq`,
  `Papers.arxiv_2309_11760.norm_logHankelDet_two_one_le_of_isConvexAnalytic`,
  `Papers.arxiv_2309_11760.exists_isConvexAnalytic_norm_logHankelDet_two_one_eq`.

## Formalization Notes

In `arXiv:2309.11760v1`, the proof of Theorem 3.1 proposes $p(z) = (1 + z) /
(1 - z)$ as the Carathéodory function achieving equality on $\alpha \in (0, 1 / 3]$. Because $p$
has first Taylor coefficient $c_1 = 2$ (corresponding to Case 2 rather than Case 1, $c_1 = 0$),
the resulting strongly convex function satisfies
$|H_{2,1}(F_{f^{-1}} / 2)| = \alpha^2 (2 + \alpha^2) / 144 < \alpha^2 / 36$
(`Papers.arxiv_2309_11760.norm_invLogHankelDet_lt_of_stronglyConvex_cayleyKernel`,
`Papers.arxiv_2309_11760.exists_stronglyConvex_cayleyKernel_lt`). The stated bound $\alpha^2 /
36$ on $(0, 1 / 3]$ is sharp and is attained using $p(z) = (1 + z^2) / (1 - z^2)$
(`Complex.caratheodoryRealQuad 0` in
`Papers.arxiv_2309_11760.exists_isStronglyConvexOfOrder_norm_invLogHankelDet_two_one_eq`). Note
also that Corollary 3.2 (introduced as the $\alpha = 1$ specialization citing Allu and Shaji,
`arXiv:2306.15467`) prints $|H_{2,1}(F_f / 2)| \le 1 / 33$; both
$|H_{2,1}(F_{f^{-1}} / 2)| \le 1 / 33$ and $|H_{2,1}(F_f / 2)| \le 1 / 33$ hold sharply on
$\mathcal{K}$ and are proved in Section 5 below.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2309_11760

/-! ### 1. Piecewise sharp bound function on $\mathcal{K}_\alpha$ -/

section BoundDef

/-- Piecewise sharp upper bound for `‖invLogHankelDet f 2 1‖` over the class $\mathcal{K}_\alpha$
of strongly convex functions of order `α ∈ (0, 1]`: equal to `α ^ 2 / 36` when `α ≤ 1 / 3` and to
`α ^ 2 * (17 + 18 * α + 13 * α ^ 2) / (144 * (4 + 6 * α + α ^ 2))` when `1 / 3 < α`. -/
noncomputable def stronglyConvexInvLogHankelBound (α : ℝ) : ℝ :=
  if α ≤ 1 / 3 then α ^ 2 / 36
  else α ^ 2 * (17 + 18 * α + 13 * α ^ 2) / (144 * (4 + 6 * α + α ^ 2))

/-- Definitional formula for `Papers.arxiv_2309_11760.stronglyConvexInvLogHankelBound`. -/
theorem stronglyConvexInvLogHankelBound_def (α : ℝ) :
    stronglyConvexInvLogHankelBound α =
      if α ≤ 1 / 3 then α ^ 2 / 36
      else α ^ 2 * (17 + 18 * α + 13 * α ^ 2) / (144 * (4 + 6 * α + α ^ 2)) := by
  rfl

/-- Evaluation of `Papers.arxiv_2309_11760.stronglyConvexInvLogHankelBound` in the lower-order
regime `α ≤ 1 / 3`. -/
theorem stronglyConvexInvLogHankelBound_of_le {α : ℝ} (hα : α ≤ 1 / 3) :
    stronglyConvexInvLogHankelBound α = α ^ 2 / 36 := by
  simp only [stronglyConvexInvLogHankelBound_def, hα, ↓reduceIte]

/-- Evaluation of `Papers.arxiv_2309_11760.stronglyConvexInvLogHankelBound` in the higher-order
regime `1 / 3 < α`. -/
theorem stronglyConvexInvLogHankelBound_of_gt {α : ℝ} (hα : 1 / 3 < α) :
    stronglyConvexInvLogHankelBound α =
      α ^ 2 * (17 + 18 * α + 13 * α ^ 2) / (144 * (4 + 6 * α + α ^ 2)) := by
  have hnot : ¬ α ≤ 1 / 3 := not_le_of_gt hα
  simp only [stronglyConvexInvLogHankelBound_def, hnot, ↓reduceIte]

/-- At order `α = 1`, `Papers.arxiv_2309_11760.stronglyConvexInvLogHankelBound 1` equals
`1 / 33`. -/
@[simp]
theorem stronglyConvexInvLogHankelBound_one : stronglyConvexInvLogHankelBound 1 = 1 / 33 := by
  rw [stronglyConvexInvLogHankelBound_def]
  norm_num

end BoundDef

/-! ### 2. Parameterized Hankel polynomial and Choi–Kim–Sugawa analysis -/

section AnalyticEngine

private def scPolyP (α t : ℝ) : ℝ :=
  64 - (8 - 24 * α) * t - (4 + 6 * α + α ^ 2) * t ^ 2

private noncomputable def scPhi (α t : ℝ) : ℝ :=
  (α ^ 2 / 2304) * scPolyP α t

private lemma scPhi_le_bound {α t : ℝ} (hα₀ : 0 < α) (ht : 0 ≤ t) :
    scPhi α t ≤ stronglyConvexInvLogHankelBound α := by
  rcases le_or_gt α (1 / 3) with hle | hgt
  · rw [stronglyConvexInvLogHankelBound_of_le hle]
    dsimp only [scPhi, scPolyP]
    have h1 : 0 ≤ (8 - 24 * α) * t := mul_nonneg (by linarith) ht
    have h2 : 0 ≤ (4 + 6 * α + α ^ 2) * t ^ 2 := by positivity
    have h3 : 64 - (8 - 24 * α) * t - (4 + 6 * α + α ^ 2) * t ^ 2 ≤ 64 := by linarith
    have h4 : 0 ≤ α ^ 2 / 2304 := by positivity
    nlinarith
  · rw [stronglyConvexInvLogHankelBound_of_gt hgt]
    dsimp only [scPhi, scPolyP]
    have hD : 0 < 4 + 6 * α + α ^ 2 := by positivity
    have hdiff : α ^ 2 * (17 + 18 * α + 13 * α ^ 2) / (144 * (4 + 6 * α + α ^ 2)) -
        (α ^ 2 / 2304) * (64 - (8 - 24 * α) * t - (4 + 6 * α + α ^ 2) * t ^ 2) =
        α ^ 2 * ((4 + 6 * α + α ^ 2) * t - 4 * (3 * α - 1)) ^ 2 /
          (2304 * (4 + 6 * α + α ^ 2)) := by
      field_simp
      ring
    have hnonneg : 0 ≤ α ^ 2 * ((4 + 6 * α + α ^ 2) * t - 4 * (3 * α - 1)) ^ 2 /
        (2304 * (4 + 6 * α + α ^ 2)) := by positivity
    linarith

private lemma div_thirty_six_le_bound {α : ℝ} (hα₀ : 0 < α) :
    α ^ 2 / 36 ≤ stronglyConvexInvLogHankelBound α := by
  have h0 : scPhi α 0 = α ^ 2 / 36 := by
    dsimp only [scPhi, scPolyP]
    ring
  rw [← h0]
  exact scPhi_le_bound hα₀ le_rfl

private def scPhi₂ (α t : ℝ) : ℝ :=
  (8 + 12 * α + 4 * α ^ 2 + 3 * α ^ 3) * t ^ 2 + 8 * (8 + 3 * α + 4 * α ^ 2) * t - 192 * α

private def scG₁ (α t : ℝ) : ℝ :=
  64 - 8 * t + α ^ 2 * t ^ 2

private noncomputable def scG₂ (α t : ℝ) : ℝ :=
  (32 + 52 * α ^ 2 + (4 - 7 * α ^ 2) * t) / (8 + t)

private lemma scBoundary_poly_id (α t : ℝ) :
    (scG₁ α t) ^ 2 * (32 + 52 * α ^ 2 + (4 - 7 * α ^ 2) * t) -
      2 * (2 + α ^ 2) * (8 + t) * (scPolyP α t) ^ 2 =
      (4 - t) * (scPhi₂ α t) ^ 2 := by
  dsimp only [scG₁, scPolyP, scPhi₂]
  ring

private lemma scInterior_branch_le_bound {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht₀ : 0 < t) (ht₄ : t < 4) (hφ₂ : 0 < scPhi₂ α t) :
    (α ^ 2 / 2304) * (scG₁ α t * Real.sqrt (scG₂ α t / (2 * (2 + α ^ 2)))) ≤
      stronglyConvexInvLogHankelBound α := by
  have hcont : Continuous (scPhi₂ α) := by
    change Continuous fun x ↦
      (8 + 12 * α + 4 * α ^ 2 + 3 * α ^ 3) * x ^ 2 + 8 * (8 + 3 * α + 4 * α ^ 2) * x - 192 * α
    fun_prop
  have hφ0 : scPhi₂ α 0 < 0 := by
    dsimp only [scPhi₂]
    linarith
  obtain ⟨u₂, ⟨hu₀, hut⟩, hu_eq⟩ := intermediate_value_Icc ht₀.le hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (scPhi₂ α 0) (scPhi₂ α t) from ⟨hφ0.le, hφ₂.le⟩)
  have hφ_at_2 : 0 < scPhi₂ α 2 := by
    have h2 : scPhi₂ α 2 = (160 - 96 * α) + 80 * α ^ 2 + 12 * α ^ 3 := by
      dsimp only [scPhi₂]
      ring
    rw [h2]
    have hpos3 : 0 < α ^ 3 := pow_pos hα₀ 3
    nlinarith
  have hu_lt_two : u₂ < 2 := by
    by_contra hge
    push Not at hge
    have hdiff : scPhi₂ α u₂ - scPhi₂ α 2 =
        (u₂ - 2) * ((8 + 12 * α + 4 * α ^ 2 + 3 * α ^ 3) * (u₂ + 2) +
          8 * (8 + 3 * α + 4 * α ^ 2)) := by
      dsimp only [scPhi₂]
      ring
    have hfac : 0 < (8 + 12 * α + 4 * α ^ 2 + 3 * α ^ 3) * (u₂ + 2) +
        8 * (8 + 3 * α + 4 * α ^ 2) := by positivity
    have hnonneg : 0 ≤ scPhi₂ α u₂ - scPhi₂ α 2 :=
      hdiff ▸ mul_nonneg (by linarith) hfac.le
    linarith
  have hP_pos : 0 < scPolyP α u₂ := by
    dsimp only [scPolyP]
    have hu_sq : u₂ ^ 2 < 4 := by nlinarith
    have hcoef_le : 4 + 6 * α + α ^ 2 ≤ 11 := by nlinarith
    have hterm2 : (4 + 6 * α + α ^ 2) * u₂ ^ 2 ≤ 44 := by nlinarith
    have hterm1 : (8 - 24 * α) * u₂ ≤ 16 := by nlinarith
    linarith
  have hg₁_pos : 0 < scG₁ α t := by
    dsimp only [scG₁]
    nlinarith
  have hg₁_mono : scG₁ α t ≤ scG₁ α u₂ := by
    have hdiff : scG₁ α u₂ - scG₁ α t = (t - u₂) * (8 - α ^ 2 * (t + u₂)) := by
      dsimp only [scG₁]
      ring
    have hα_sq : α ^ 2 ≤ 1 := by nlinarith
    have hsum_lt : t + u₂ < 8 := by linarith
    have hfac : 0 ≤ 8 - α ^ 2 * (t + u₂) := by nlinarith
    linarith [mul_nonneg (sub_nonneg.mpr hut) hfac]
  have hg₂_pos : 0 < scG₂ α t := by
    dsimp only [scG₂]
    refine div_pos ?_ (by linarith)
    have h52 : 0 ≤ 52 - 7 * t := by linarith
    nlinarith
  have hg₂_mono : scG₂ α t ≤ scG₂ α u₂ := by
    have hdecomp : ∀ x : ℝ, 0 ≤ x →
        scG₂ α x = (4 - 7 * α ^ 2) + 108 * α ^ 2 / (8 + x) := fun x hx ↦ by
      dsimp only [scG₂]
      have h8x : 8 + x ≠ 0 := by linarith
      field_simp
      ring
    rw [hdecomp t ht₀.le, hdecomp u₂ hu₀]
    have hdiv : 108 * α ^ 2 / (8 + t) ≤ 108 * α ^ 2 / (8 + u₂) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    linarith
  have hu_id : (scG₁ α u₂) ^ 2 * (scG₂ α u₂ / (2 * (2 + α ^ 2))) = (scPolyP α u₂) ^ 2 := by
    have hid := scBoundary_poly_id α u₂
    rw [hu_eq, zero_pow two_ne_zero, mul_zero] at hid
    dsimp only [scG₂]
    have h8u : 8 + u₂ ≠ 0 := by linarith
    have h2α : 2 + α ^ 2 ≠ 0 := by positivity
    field_simp
    linarith
  have hrad_nonneg : 0 ≤ scG₂ α t / (2 * (2 + α ^ 2)) := by positivity
  have hsq_le : (scG₁ α t * Real.sqrt (scG₂ α t / (2 * (2 + α ^ 2)))) ^ 2 ≤
      (scPolyP α u₂) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_nonneg, ← hu_id]
    have hg₁_sq : (scG₁ α t) ^ 2 ≤ (scG₁ α u₂) ^ 2 :=
      pow_le_pow_left₀ hg₁_pos.le hg₁_mono 2
    have hg₂_div : scG₂ α t / (2 * (2 + α ^ 2)) ≤ scG₂ α u₂ / (2 * (2 + α ^ 2)) :=
      div_le_div_of_nonneg_right hg₂_mono (by positivity)
    exact mul_le_mul hg₁_sq hg₂_div hrad_nonneg (sq_nonneg _)
  have hval_le : scG₁ α t * Real.sqrt (scG₂ α t / (2 * (2 + α ^ 2))) ≤ scPolyP α u₂ := by
    nlinarith [mul_nonneg hg₁_pos.le (Real.sqrt_nonneg (scG₂ α t / (2 * (2 + α ^ 2))))]
  have hmul_le : (α ^ 2 / 2304) * (scG₁ α t * Real.sqrt (scG₂ α t / (2 * (2 + α ^ 2)))) ≤
      scPhi α u₂ := by
    dsimp only [scPhi]
    exact mul_le_mul_of_nonneg_left hval_le (by positivity)
  exact hmul_le.trans (scPhi_le_bound hα₀ hu₀)

private lemma scOpenInterval_choiKimSugawa_le {α c : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hc₀ : 0 < c) (hc₂ : c < 2) :
    let A := c ^ 3 * (2 + α ^ 2) / (12 * (4 - c ^ 2))
    let B := -(c * α / 2)
    let C := -((8 + c ^ 2) / (6 * c))
    (α ^ 2 / 192) * c * (4 - c ^ 2) * choiKimSugawaY A B C ≤
      stronglyConvexInvLogHankelBound α := by
  intro A B C
  have h4c : 0 < 4 - c ^ 2 := by nlinarith
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hB_neg : B < 0 := by dsimp only [B]; nlinarith
  have hC_neg : C < 0 := by
    dsimp only [C]
    exact neg_lt_zero.mpr (by positivity)
  have hAC_neg : A * C < 0 := mul_neg_of_pos_of_neg hA_pos hC_neg
  have habsA : |A| = c ^ 3 * (2 + α ^ 2) / (12 * (4 - c ^ 2)) := abs_of_pos hA_pos
  have habsB : |B| = c * α / 2 := by
    dsimp only [B]
    rw [abs_neg, abs_of_pos (by positivity)]
  have habsC : |C| = (8 + c ^ 2) / (6 * c) := by
    dsimp only [C]
    rw [abs_neg, abs_of_pos (by positivity)]
  have hC_gt_one : 1 < |C| := by
    rw [habsC, one_lt_div (by positivity)]
    have hfac : 0 < (2 - c) * (4 - c) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hnot_first : ¬ (-4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)) := by
    rintro ⟨_, hBlt⟩
    linarith [abs_nonneg B]
  have hmin_le : min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1)) ≤ B ^ 2 := by
    refine (min_le_right _ _).trans ?_
    have hCsq : 1 < C ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have hzpow : C ^ (-2 : ℤ) < 1 := by
      change (C ^ (2 : ℕ))⁻¹ < 1
      exact inv_lt_one_of_one_lt₀ hCsq
    have hneg_term : -4 * A * C * (C ^ (-2 : ℤ) - 1) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    exact hneg_term.le.trans (sq_nonneg B)
  rw [choiKimSugawaY_of_mul_neg_of_otherwise hAC_neg hnot_first hmin_le]
  have hnot_R1 : |A * B| < |C| * (|B| + 4 * |A|) := by
    rw [abs_mul, habsA, habsB, habsC]
    have h4c_ne : 4 - c ^ 2 ≠ 0 := h4c.ne'
    let t : ℝ := c ^ 2
    have ht₀ : 0 < t := sq_pos_of_pos hc₀
    have ht₄ : t < 4 := by linarith
    have hdiff : ((8 + c ^ 2) / (6 * c)) * (c * α / 2 + 4 * (c ^ 3 * (2 + α ^ 2) /
        (12 * (4 - c ^ 2)))) - (c ^ 3 * (2 + α ^ 2) / (12 * (4 - c ^ 2))) * (c * α / 2) =
        (48 * α * (4 - t) + t * (64 - 24 * α + 32 * α ^ 2 - 12 * α ^ 3) +
          (8 + 4 * α ^ 2) * t ^ 2 + (12 * α + 3 * α ^ 3) * t * (4 - t)) /
          (72 * (4 - c ^ 2)) := by
      dsimp only [t]
      field_simp
      ring
    have hnum_pos : 0 < 48 * α * (4 - t) + t * (64 - 24 * α + 32 * α ^ 2 - 12 * α ^ 3) +
        (8 + 4 * α ^ 2) * t ^ 2 + (12 * α + 3 * α ^ 3) * t * (4 - t) := by
      have h1 : 0 < 48 * α * (4 - t) := by nlinarith
      have h2 : 0 < 64 - 24 * α + 32 * α ^ 2 - 12 * α ^ 3 := by
        have h32 : 0 ≤ α ^ 2 * (32 - 12 * α) := mul_nonneg (sq_nonneg α) (by linarith)
        linarith
      have h3 : 0 < (8 + 4 * α ^ 2) * t ^ 2 := by positivity
      have h4 : 0 < (12 * α + 3 * α ^ 3) * t * (4 - t) := by positivity
      nlinarith
    linarith [div_pos hnum_pos (show 0 < 72 * (4 - c ^ 2) by positivity)]
  rcases le_or_gt |A * B| (|C| * (|B| - 4 * |A|)) with hR2 | hR3
  · rw [choiKimSugawaR_of_le_second hAC_neg hR2]
    have heq_phi : (α ^ 2 / 192) * c * (4 - c ^ 2) * (-|A| + |B| + |C|) = scPhi α (c ^ 2) := by
      rw [habsA, habsB, habsC]
      dsimp only [scPhi, scPolyP]
      field_simp
      ring
    rw [heq_phi]
    exact scPhi_le_bound hα₀ (sq_nonneg c)
  · rw [choiKimSugawaR_of_otherwise hnot_R1 hR3]
    have hφ₂_eq : |A * B| - |C| * (|B| - 4 * |A|) = scPhi₂ α (c ^ 2) / (72 * (4 - c ^ 2)) := by
      rw [abs_mul, habsA, habsB, habsC]
      dsimp only [scPhi₂]
      field_simp
      ring
    have hφ₂_pos : 0 < scPhi₂ α (c ^ 2) := by
      have hdiv_pos : 0 < scPhi₂ α (c ^ 2) / (72 * (4 - c ^ 2)) := by linarith
      exact (div_pos_iff_of_pos_right (by positivity)).mp hdiv_pos
    have hcoef_eq : (α ^ 2 / 192) * c * (4 - c ^ 2) *
        ((|A| + |C|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) =
        (α ^ 2 / 2304) * (scG₁ α (c ^ 2) * Real.sqrt (scG₂ α (c ^ 2) / (2 * (2 + α ^ 2)))) := by
      have hAC_part : (α ^ 2 / 192) * c * (4 - c ^ 2) * (|A| + |C|) =
          (α ^ 2 / 2304) * scG₁ α (c ^ 2) := by
        rw [habsA, habsC]
        dsimp only [scG₁]
        field_simp
        ring
      have hrad_eq : 1 - B ^ 2 / (4 * A * C) = scG₂ α (c ^ 2) / (2 * (2 + α ^ 2)) := by
        dsimp only [A, B, C, scG₂]
        have h8c : 8 + c ^ 2 ≠ 0 := by positivity
        have h2α : 2 + α ^ 2 ≠ 0 := by positivity
        field_simp
        ring
      rw [← mul_assoc ((α ^ 2 / 192) * c * (4 - c ^ 2)), hAC_part, hrad_eq, mul_assoc]
    rw [hcoef_eq]
    exact scInterior_branch_le_bound hα₀ hα₁ (sq_pos_of_pos hc₀) (by nlinarith) hφ₂_pos

private lemma norm_stronglyConvexHankelExpr_le {α c : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hc₀ : 0 ≤ c) (hc₂ : c ≤ 2) {z w : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    (α ^ 2 / 2304) *
      ‖((2 + α ^ 2 : ℝ) : ℂ) * (c : ℂ) ^ 4 -
        6 * (α : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) ^ 2 * z -
        2 * ((4 - c ^ 2 : ℝ) : ℂ) * ((8 + c ^ 2 : ℝ) : ℂ) * z ^ 2 +
        12 * (c : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w‖ ≤
      stronglyConvexInvLogHankelBound α := by
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
  rcases eq_or_lt_of_le hc₀ with rfl | hc_pos
  · have hzero : ((2 + α ^ 2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) ^ 4 -
        6 * (α : ℂ) * ((4 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) ^ 2 * z -
        2 * ((4 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((8 + (0 : ℝ) ^ 2 : ℝ) : ℂ) * z ^ 2 +
        12 * ((0 : ℝ) : ℂ) * ((4 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w =
        (-64 : ℂ) * z ^ 2 := by
      push_cast
      ring
    rw [hzero, norm_mul, norm_pow, show ‖(-64 : ℂ)‖ = 64 by norm_num]
    have hsq_le : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    have h1 : (α ^ 2 / 2304) * (64 * ‖z‖ ^ 2) ≤ α ^ 2 / 36 := by
      have hpos : 0 ≤ α ^ 2 / 2304 := by positivity
      nlinarith
    exact h1.trans (div_thirty_six_le_bound hα₀)
  · rcases eq_or_lt_of_le hc₂ with rfl | hc_lt
    · have htwo : ((2 + α ^ 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) ^ 4 -
          6 * (α : ℂ) * ((4 - (2 : ℝ) ^ 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) ^ 2 * z -
          2 * ((4 - (2 : ℝ) ^ 2 : ℝ) : ℂ) * ((8 + (2 : ℝ) ^ 2 : ℝ) : ℂ) * z ^ 2 +
          12 * ((2 : ℝ) : ℂ) * ((4 - (2 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w =
          ((16 * (2 + α ^ 2) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [htwo, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : (α ^ 2 / 2304) * (16 * (2 + α ^ 2)) ≤ α ^ 2 / 36 := by
        have hα2 : α ^ 2 ≤ 1 := by nlinarith
        nlinarith
      exact h1.trans (div_thirty_six_le_bound hα₀)
    · let A : ℝ := c ^ 3 * (2 + α ^ 2) / (12 * (4 - c ^ 2))
      let B : ℝ := -(c * α / 2)
      let C : ℝ := -((8 + c ^ 2) / (6 * c))
      let M : ℝ := 12 * c * (4 - c ^ 2)
      have h4c : 0 < 4 - c ^ 2 := by nlinarith
      have hM_pos : 0 < M := by dsimp only [M]; positivity
      have h4c_ne : (4 : ℂ) - (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h4c.ne'
      have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc_pos.ne'
      have hfac : ((2 + α ^ 2 : ℝ) : ℂ) * (c : ℂ) ^ 4 -
          6 * (α : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) ^ 2 * z -
          2 * ((4 - c ^ 2 : ℝ) : ℂ) * ((8 + c ^ 2 : ℝ) : ℂ) * z ^ 2 +
          12 * (c : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w =
          (M : ℂ) * (((A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2) +
            ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w) := by
        dsimp only [A, B, C, M]
        push_cast
        field_simp
        ring
      have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have htri : ‖((A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2) + ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w‖ ≤
          choiKimSugawaY A B C := by
        calc ‖((A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2) + ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w‖
            ≤ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ +
                ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w‖ := norm_add_le _ _
          _ = ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + (1 - ‖z‖ ^ 2) * ‖w‖ := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1z]
          _ ≤ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 := by
                nlinarith
          _ ≤ choiKimSugawaY A B C :=
                norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY A B C hz
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
      have hmul : (α ^ 2 / 2304) * (M *
          ‖((A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2) + ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w‖) ≤
          (α ^ 2 / 192) * c * (4 - c ^ 2) * choiKimSugawaY A B C := by
        have hM_eq : (α ^ 2 / 2304) * M = (α ^ 2 / 192) * c * (4 - c ^ 2) := by
          dsimp only [M]
          ring
        rw [← mul_assoc, hM_eq]
        exact mul_le_mul_of_nonneg_left htri (by positivity)
      exact hmul.trans (scOpenInterval_choiKimSugawa_le hα₀ hα₁ hc_pos hc_lt)

private lemma invLogHankelDet_two_one_of_stronglyConvex_cpow {α : ℝ} {f p : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hp : IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = p z ^ (α : ℂ)) :
    invLogHankelDet f 2 1 =
      ((α : ℂ) ^ 2 / 2304) *
        (24 * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
          16 * (taylorCoeffZero p 2) ^ 2 -
          4 * (2 + 3 * (α : ℂ)) * (taylorCoeffZero p 1) ^ 2 * taylorCoeffZero p 2 +
          (4 + 6 * (α : ℂ) + (α : ℂ) ^ 2) * (taylorCoeffZero p 1) ^ 4) := by
  obtain ⟨ha₂, ha₃, ha₄⟩ := taylorCoeffZero_two_three_four_of_stronglyConvex_cpow hf hf' hp heq
  rw [hf.invLogHankelDet_two_one_eq_taylorCoeffZero, ha₂, ha₃, ha₄]
  ring

end AnalyticEngine

/-! ### 3. Sharp upper bound and attainment on $\mathcal{K}_\alpha$ -/

section MainStronglyConvexBound

/-- **Sharp upper bound on `‖invLogHankelDet f 2 1‖` over $\mathcal{K}_\alpha$.** For every
`0 < α ≤ 1` and every `f ∈ Complex.IsStronglyConvexOfOrder α`, the modulus of the second Hankel
determinant of the inverse logarithmic coefficients of `f` is bounded above by
`Papers.arxiv_2309_11760.stronglyConvexInvLogHankelBound α`. -/
theorem norm_invLogHankelDet_two_one_le_of_isStronglyConvexOfOrder {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) {f : ℂ → ℂ} (hf : IsStronglyConvexOfOrder α f) :
    ‖invLogHankelDet f 2 1‖ ≤ stronglyConvexInvLogHankelBound α := by
  obtain ⟨hf_norm, hf', p₀, hp₀, heq₀⟩ :=
    (isStronglyConvexOfOrder_iff_exists_caratheodory_cpow hα₀ hα₁).mp hf
  obtain ⟨u, hu, hp, hp1⟩ := hp₀.exists_unit_comp_mul_taylorCoeffZero_one_eq_norm
  set p : ℂ → ℂ := fun z ↦ p₀ (u * z)
  set c : ℝ := ‖taylorCoeffZero p₀ 1‖
  have hc₀ : 0 ≤ c := norm_nonneg _
  obtain ⟨hc₂, z, hz, w, hw, hp2, hp3⟩ := hp.exists_liberaZlotkiewicz_of_real_nonneg hc₀ hp1
  have hc1_scale : taylorCoeffZero p 1 = u ^ 1 * taylorCoeffZero p₀ 1 :=
    hp₀.taylorCoeffZero_comp_mul hu.le 1
  have hc2_scale : taylorCoeffZero p 2 = u ^ 2 * taylorCoeffZero p₀ 2 :=
    hp₀.taylorCoeffZero_comp_mul hu.le 2
  have hc3_scale : taylorCoeffZero p 3 = u ^ 3 * taylorCoeffZero p₀ 3 :=
    hp₀.taylorCoeffZero_comp_mul hu.le 3
  have hu4_eq : u ^ 4 * invLogHankelDet f 2 1 =
      ((α : ℂ) ^ 2 / 2304) *
        (((2 + α ^ 2 : ℝ) : ℂ) * (c : ℂ) ^ 4 -
          6 * (α : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) ^ 2 * z -
          2 * ((4 - c ^ 2 : ℝ) : ℂ) * ((8 + c ^ 2 : ℝ) : ℂ) * z ^ 2 +
          12 * (c : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w) := by
    rw [invLogHankelDet_two_one_of_stronglyConvex_cpow hf_norm hf' hp₀ heq₀]
    have hpoly : u ^ 4 * (24 * taylorCoeffZero p₀ 1 * taylorCoeffZero p₀ 3 -
          16 * (taylorCoeffZero p₀ 2) ^ 2 -
          4 * (2 + 3 * (α : ℂ)) * (taylorCoeffZero p₀ 1) ^ 2 * taylorCoeffZero p₀ 2 +
          (4 + 6 * (α : ℂ) + (α : ℂ) ^ 2) * (taylorCoeffZero p₀ 1) ^ 4) =
        24 * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
          16 * (taylorCoeffZero p 2) ^ 2 -
          4 * (2 + 3 * (α : ℂ)) * (taylorCoeffZero p 1) ^ 2 * taylorCoeffZero p 2 +
          (4 + 6 * (α : ℂ) + (α : ℂ) ^ 2) * (taylorCoeffZero p 1) ^ 4 := by
      rw [hc1_scale, hc2_scale, hc3_scale]
      ring
    rw [mul_left_comm (u ^ 4), hpoly, hp1]
    push_cast at hp2 hp3 ⊢
    linear_combination ((α : ℂ) ^ 2 / 2304) *
      (6 * (c : ℂ) * hp3 - (4 * (2 * taylorCoeffZero p 2 + (c : ℂ) ^ 2 +
        (4 - (c : ℂ) ^ 2) * z) + 2 * (2 + 3 * (α : ℂ)) * (c : ℂ) ^ 2) * hp2)
  have hnorm_u4 : ‖invLogHankelDet f 2 1‖ = ‖u ^ 4 * invLogHankelDet f 2 1‖ := by
    rw [norm_mul, norm_pow, hu, one_pow, one_mul]
  have hnorm_alpha : ‖((α : ℂ) ^ 2 / 2304)‖ = α ^ 2 / 2304 := by
    have hcast : ((α : ℂ) ^ 2 / 2304) = ((α ^ 2 / 2304 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm_u4, hu4_eq, norm_mul, hnorm_alpha]
  exact norm_stronglyConvexHankelExpr_le hα₀ hα₁ hc₀ hc₂ hz hw

private lemma exists_stronglyConvex_caratheodoryRealQuad {α τ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hτ : τ ∈ Set.Icc (-2 : ℝ) 2) (hφ_nonneg : 0 ≤ scPhi α (τ ^ 2)) :
    ∃ f : ℂ → ℂ, IsStronglyConvexOfOrder α f ∧
      ‖invLogHankelDet f 2 1‖ = scPhi α (τ ^ 2) := by
  have hp := isNormalizedCaratheodory_caratheodoryRealQuad hτ
  obtain ⟨f, hf, heq⟩ := exists_isStronglyConvexOfOrder_eq_cpow hα₀ hα₁ hp
  obtain ⟨hf_norm, hf', _⟩ :=
    (isStronglyConvexOfOrder_iff_exists_caratheodory_cpow hα₀ hα₁).mp hf
  refine ⟨f, hf, ?_⟩
  have hdet : invLogHankelDet f 2 1 = -((scPhi α (τ ^ 2) : ℝ) : ℂ) := by
    rw [invLogHankelDet_two_one_of_stronglyConvex_cpow hf_norm hf' hp heq,
      taylorCoeffZero_caratheodoryRealQuad_one, taylorCoeffZero_caratheodoryRealQuad_two,
      taylorCoeffZero_caratheodoryRealQuad_three]
    dsimp only [scPhi, scPolyP]
    push_cast
    ring
  rw [hdet, norm_neg, Complex.norm_real, Real.norm_of_nonneg hφ_nonneg]

/-- **Sharpness of `Papers.arxiv_2309_11760.stronglyConvexInvLogHankelBound` on
$\mathcal{K}_\alpha$.** For every `0 < α ≤ 1`, there exists
`f ∈ Complex.IsStronglyConvexOfOrder α` attaining
`‖invLogHankelDet f 2 1‖ = stronglyConvexInvLogHankelBound α`. -/
theorem exists_isStronglyConvexOfOrder_norm_invLogHankelDet_two_one_eq {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) :
    ∃ f : ℂ → ℂ, IsStronglyConvexOfOrder α f ∧
      ‖invLogHankelDet f 2 1‖ = stronglyConvexInvLogHankelBound α := by
  rcases le_or_gt α (1 / 3) with hle | hgt
  · have hφ0 : scPhi α (0 ^ 2) = stronglyConvexInvLogHankelBound α := by
      rw [stronglyConvexInvLogHankelBound_of_le hle]
      dsimp only [scPhi, scPolyP]
      ring
    rw [← hφ0]
    exact exists_stronglyConvex_caratheodoryRealQuad hα₀ hα₁ ⟨by norm_num, by norm_num⟩
      (by rw [hφ0, stronglyConvexInvLogHankelBound_of_le hle]; positivity)
  · let t₀ : ℝ := 4 * (3 * α - 1) / (4 + 6 * α + α ^ 2)
    let τ : ℝ := Real.sqrt t₀
    have hD_pos : 0 < 4 + 6 * α + α ^ 2 := by positivity
    have ht₀_nonneg : 0 ≤ t₀ := div_nonneg (by linarith) hD_pos.le
    have hτ_sq : τ ^ 2 = t₀ := Real.sq_sqrt ht₀_nonneg
    have ht₀_le_four : t₀ ≤ 4 := by
      dsimp only [t₀]
      rw [div_le_iff₀ hD_pos]
      nlinarith
    have hτ_le_two : τ ≤ 2 := by
      nlinarith [Real.sqrt_nonneg t₀]
    have hτ_mem : τ ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith [Real.sqrt_nonneg t₀], hτ_le_two⟩
    have hφ_eq : scPhi α (τ ^ 2) = stronglyConvexInvLogHankelBound α := by
      rw [hτ_sq, stronglyConvexInvLogHankelBound_of_gt hgt]
      dsimp only [scPhi, scPolyP, t₀]
      field_simp
      ring
    rw [← hφ_eq]
    exact exists_stronglyConvex_caratheodoryRealQuad hα₀ hα₁ hτ_mem
      (by rw [hφ_eq, stronglyConvexInvLogHankelBound_of_gt hgt]; positivity)

/-- **Greatest-value characterization on $\mathcal{K}_\alpha$.** For every `0 < α ≤ 1`,
`Papers.arxiv_2309_11760.stronglyConvexInvLogHankelBound α` is the greatest value of
`‖invLogHankelDet f 2 1‖` as `f` ranges over `Complex.IsStronglyConvexOfOrder α`. -/
theorem isGreatest_norm_invLogHankelDet_two_one_stronglyConvex {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) :
    IsGreatest
      ((fun f : ℂ → ℂ ↦ ‖invLogHankelDet f 2 1‖) '' {f | IsStronglyConvexOfOrder α f})
      (stronglyConvexInvLogHankelBound α) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf, heq⟩ := exists_isStronglyConvexOfOrder_norm_invLogHankelDet_two_one_eq hα₀ hα₁
    exact ⟨f, hf, heq⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact norm_invLogHankelDet_two_one_le_of_isStronglyConvexOfOrder hα₀ hα₁ hf

end MainStronglyConvexBound

/-! ### 4. Sub-optimality of the Cayley kernel on `(0, 1 / 3]` -/

section CayleyKernelSuboptimality

/-- For `0 < α ≤ 1 / 3`, any `f ∈ Complex.IsStronglyConvexOfOrder α` satisfying
`1 + z * f''(z) / f'(z) = cayleyCaratheodoryKernel z ^ α` on `Metric.ball (0 : ℂ) 1` has
`‖invLogHankelDet f 2 1‖ = α ^ 2 * (2 + α ^ 2) / 144`, strictly smaller than
`Papers.arxiv_2309_11760.stronglyConvexInvLogHankelBound α = α ^ 2 / 36`. -/
theorem norm_invLogHankelDet_lt_of_stronglyConvex_cayleyKernel {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1 / 3) {f : ℂ → ℂ} (hf : IsStronglyConvexOfOrder α f)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = cayleyCaratheodoryKernel z ^ (α : ℂ)) :
    ‖invLogHankelDet f 2 1‖ = α ^ 2 * (2 + α ^ 2) / 144 ∧
      ‖invLogHankelDet f 2 1‖ < stronglyConvexInvLogHankelBound α := by
  obtain ⟨hf_norm, hf', _⟩ :=
    (isStronglyConvexOfOrder_iff_exists_caratheodory_cpow hα₀ (by linarith)).mp hf
  have hker_eq : cayleyCaratheodoryKernel = caratheodoryExtremalOne 1 := by
    ext z
    simp only [cayleyCaratheodoryKernel_apply, caratheodoryExtremalOne_apply, one_mul]
  have hc1 : taylorCoeffZero cayleyCaratheodoryKernel 1 = 2 := by
    rw [hker_eq, taylorCoeffZero_caratheodoryExtremalOne_one]
    ring
  have hc2 : taylorCoeffZero cayleyCaratheodoryKernel 2 = 2 := by
    rw [hker_eq, taylorCoeffZero_caratheodoryExtremalOne_two]
    ring
  have hc3 : taylorCoeffZero cayleyCaratheodoryKernel 3 = 2 := by
    rw [hker_eq, taylorCoeffZero_caratheodoryExtremalOne_three]
    ring
  have hdet : invLogHankelDet f 2 1 = ((α ^ 2 * (2 + α ^ 2) / 144 : ℝ) : ℂ) := by
    rw [invLogHankelDet_two_one_of_stronglyConvex_cpow hf_norm hf'
      isNormalizedCaratheodory_cayleyCaratheodoryKernel heq, hc1, hc2, hc3]
    push_cast
    ring
  have hnorm : ‖invLogHankelDet f 2 1‖ = α ^ 2 * (2 + α ^ 2) / 144 := by
    rw [hdet, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨hnorm, ?_⟩
  rw [hnorm, stronglyConvexInvLogHankelBound_of_le hα₁]
  have hα_sq_pos : 0 < α ^ 2 := sq_pos_of_pos hα₀
  have hα_sq_le : α ^ 2 ≤ 1 / 9 := by nlinarith
  nlinarith

/-- Non-vacuity witness for
`Papers.arxiv_2309_11760.norm_invLogHankelDet_lt_of_stronglyConvex_cayleyKernel`: for every
`0 < α ≤ 1 / 3`, there exists `f ∈ Complex.IsStronglyConvexOfOrder α` realizing
`1 + z * f''(z) / f'(z) = cayleyCaratheodoryKernel z ^ α` on `Metric.ball (0 : ℂ) 1` and satisfying
`‖invLogHankelDet f 2 1‖ < stronglyConvexInvLogHankelBound α`. -/
theorem exists_stronglyConvex_cayleyKernel_lt {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 3) :
    ∃ f : ℂ → ℂ, IsStronglyConvexOfOrder α f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 + z * deriv (deriv f) z / deriv f z = cayleyCaratheodoryKernel z ^ (α : ℂ)) ∧
      ‖invLogHankelDet f 2 1‖ < stronglyConvexInvLogHankelBound α := by
  obtain ⟨f, hf, heq⟩ := exists_isStronglyConvexOfOrder_eq_cpow hα₀ (by linarith)
    isNormalizedCaratheodory_cayleyCaratheodoryKernel
  exact ⟨f, hf, heq, (norm_invLogHankelDet_lt_of_stronglyConvex_cayleyKernel hα₀ hα₁ hf heq).2⟩

end CayleyKernelSuboptimality

/-! ### 5. Specialization to the normalized convex class $\mathcal{K}$ (`α = 1`) -/

section ConvexAnalyticCorollary

/-- **Sharp upper bound `1 / 33` on `‖invLogHankelDet f 2 1‖` over $\mathcal{K}$.** Every
normalized convex function `f ∈ Complex.IsConvexAnalytic` satisfies
`‖invLogHankelDet f 2 1‖ ≤ 1 / 33`. -/
theorem norm_invLogHankelDet_two_one_le_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : IsConvexAnalytic f) : ‖invLogHankelDet f 2 1‖ ≤ 1 / 33 := by
  have h := norm_invLogHankelDet_two_one_le_of_isStronglyConvexOfOrder one_pos le_rfl
    (isStronglyConvexOfOrder_one_iff_isConvexAnalytic.mpr hf)
  rwa [stronglyConvexInvLogHankelBound_one] at h

/-- **Attainment of `‖invLogHankelDet f 2 1‖ = 1 / 33` on $\mathcal{K}$.** There exists a
normalized convex function `f ∈ Complex.IsConvexAnalytic` with
`‖invLogHankelDet f 2 1‖ = 1 / 33`. -/
theorem exists_isConvexAnalytic_norm_invLogHankelDet_two_one_eq :
    ∃ f : ℂ → ℂ, IsConvexAnalytic f ∧ ‖invLogHankelDet f 2 1‖ = 1 / 33 := by
  obtain ⟨f, hf, heq⟩ := exists_isStronglyConvexOfOrder_norm_invLogHankelDet_two_one_eq
    one_pos le_rfl
  rw [stronglyConvexInvLogHankelBound_one] at heq
  exact ⟨f, isStronglyConvexOfOrder_one_iff_isConvexAnalytic.mp hf, heq⟩

private lemma logHankelDet_two_one_of_stronglyConvex_one_cpow {f p : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hp : IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = p z ^ ((1 : ℝ) : ℂ)) :
    logHankelDet f 2 1 =
      (1 / 2304 : ℂ) *
        (24 * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
          16 * (taylorCoeffZero p 2) ^ 2 +
          4 * (taylorCoeffZero p 1) ^ 2 * taylorCoeffZero p 2 -
          (taylorCoeffZero p 1) ^ 4) := by
  obtain ⟨ha₂, ha₃, ha₄⟩ := taylorCoeffZero_two_three_four_of_stronglyConvex_cpow hf hf' hp heq
  rw [hf.logHankelDet_two_one_eq_taylorCoeffZero, ha₂, ha₃, ha₄]
  push_cast
  ring

/-- **Sharp upper bound `1 / 33` on `‖logHankelDet f 2 1‖` over $\mathcal{K}$.** Every normalized
convex function `f ∈ Complex.IsConvexAnalytic` satisfies `‖logHankelDet f 2 1‖ ≤ 1 / 33`. -/
theorem norm_logHankelDet_two_one_le_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : IsConvexAnalytic f) : ‖logHankelDet f 2 1‖ ≤ 1 / 33 := by
  obtain ⟨hf_norm, hf', p₀, hp₀, heq₀⟩ :=
    (isStronglyConvexOfOrder_iff_exists_caratheodory_cpow one_pos le_rfl).mp
      (isStronglyConvexOfOrder_one_iff_isConvexAnalytic.mpr hf)
  obtain ⟨u, hu, hp, hp1⟩ := hp₀.exists_unit_comp_mul_taylorCoeffZero_one_eq_norm
  set p : ℂ → ℂ := fun z ↦ p₀ (u * z)
  set c : ℝ := ‖taylorCoeffZero p₀ 1‖
  have hc₀ : 0 ≤ c := norm_nonneg _
  obtain ⟨hc₂, z, hz, w, hw, hp2, hp3⟩ := hp.exists_liberaZlotkiewicz_of_real_nonneg hc₀ hp1
  have hc1_scale : taylorCoeffZero p 1 = u ^ 1 * taylorCoeffZero p₀ 1 :=
    hp₀.taylorCoeffZero_comp_mul hu.le 1
  have hc2_scale : taylorCoeffZero p 2 = u ^ 2 * taylorCoeffZero p₀ 2 :=
    hp₀.taylorCoeffZero_comp_mul hu.le 2
  have hc3_scale : taylorCoeffZero p 3 = u ^ 3 * taylorCoeffZero p₀ 3 :=
    hp₀.taylorCoeffZero_comp_mul hu.le 3
  have hz_neg : -z ∈ Metric.closedBall (0 : ℂ) 1 := by
    rwa [mem_closedBall_zero_iff, norm_neg, ← mem_closedBall_zero_iff]
  have hu4_eq : u ^ 4 * logHankelDet f 2 1 =
      (1 / 2304 : ℂ) *
        (((2 + (1 : ℝ) ^ 2 : ℝ) : ℂ) * (c : ℂ) ^ 4 -
          6 * ((1 : ℝ) : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) ^ 2 * (-z) -
          2 * ((4 - c ^ 2 : ℝ) : ℂ) * ((8 + c ^ 2 : ℝ) : ℂ) * (-z) ^ 2 +
          12 * (c : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖-z‖ ^ 2 : ℝ) : ℂ) * w) := by
    rw [logHankelDet_two_one_of_stronglyConvex_one_cpow hf_norm hf' hp₀ heq₀, norm_neg]
    have hpoly : u ^ 4 * (24 * taylorCoeffZero p₀ 1 * taylorCoeffZero p₀ 3 -
          16 * (taylorCoeffZero p₀ 2) ^ 2 +
          4 * (taylorCoeffZero p₀ 1) ^ 2 * taylorCoeffZero p₀ 2 -
          (taylorCoeffZero p₀ 1) ^ 4) =
        24 * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
          16 * (taylorCoeffZero p 2) ^ 2 +
          4 * (taylorCoeffZero p 1) ^ 2 * taylorCoeffZero p 2 -
          (taylorCoeffZero p 1) ^ 4 := by
      rw [hc1_scale, hc2_scale, hc3_scale]
      ring
    rw [mul_left_comm (u ^ 4), hpoly, hp1]
    push_cast at hp2 hp3 ⊢
    linear_combination (1 / 2304 : ℂ) *
      (6 * (c : ℂ) * hp3 - (4 * (2 * taylorCoeffZero p 2 + (c : ℂ) ^ 2 +
        (4 - (c : ℂ) ^ 2) * z) - 2 * (c : ℂ) ^ 2) * hp2)
  have hnorm_u4 : ‖logHankelDet f 2 1‖ = ‖u ^ 4 * logHankelDet f 2 1‖ := by
    rw [norm_mul, norm_pow, hu, one_pow, one_mul]
  have h1_eq : ‖(1 / 2304 : ℂ)‖ = (1 : ℝ) ^ 2 / 2304 := by norm_num
  rw [hnorm_u4, hu4_eq, norm_mul, h1_eq]
  have hbound := norm_stronglyConvexHankelExpr_le one_pos le_rfl hc₀ hc₂ hz_neg hw
  rwa [stronglyConvexInvLogHankelBound_one] at hbound

/-- **Attainment of `‖logHankelDet f 2 1‖ = 1 / 33` on $\mathcal{K}$.** There exists a normalized
convex function `f ∈ Complex.IsConvexAnalytic` with `‖logHankelDet f 2 1‖ = 1 / 33`. -/
theorem exists_isConvexAnalytic_norm_logHankelDet_two_one_eq :
    ∃ f : ℂ → ℂ, IsConvexAnalytic f ∧ ‖logHankelDet f 2 1‖ = 1 / 33 := by
  let s : ℝ := Real.sqrt (2 / 11)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 2 / 11 := Real.sq_sqrt (by norm_num)
  have ht₁ : ‖(s : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs_nonneg]
    nlinarith
  have hp := isNormalizedCaratheodory_caratheodoryExtremalTwo ht₁ (t₂ := -1) (by simp)
  obtain ⟨f, hf_sc, heq⟩ := exists_isStronglyConvexOfOrder_eq_cpow one_pos le_rfl hp
  obtain ⟨hf_norm, hf', _⟩ :=
    (isStronglyConvexOfOrder_iff_exists_caratheodory_cpow one_pos le_rfl).mp hf_sc
  refine ⟨f, isStronglyConvexOfOrder_one_iff_isConvexAnalytic.mp hf_sc, ?_⟩
  have hnorm_sq : ‖(s : ℂ)‖ ^ 2 = 2 / 11 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs_nonneg, hs_sq]
  have hc_sq : (s : ℂ) ^ 2 = (2 / 11 : ℂ) := by
    rw [← ofReal_pow, hs_sq]
    push_cast
    rfl
  have hc1 : taylorCoeffZero (caratheodoryExtremalTwo (s : ℂ) (-1)) 1 = 2 * (s : ℂ) :=
    taylorCoeffZero_caratheodoryExtremalTwo_one (s : ℂ) (-1)
  have hc2 : taylorCoeffZero (caratheodoryExtremalTwo (s : ℂ) (-1)) 2 = (-14 / 11 : ℂ) := by
    rw [taylorCoeffZero_caratheodoryExtremalTwo_two, hnorm_sq, hc_sq]
    push_cast
    ring
  have hc3 : taylorCoeffZero (caratheodoryExtremalTwo (s : ℂ) (-1)) 3 =
      (-50 / 11 : ℂ) * (s : ℂ) := by
    rw [taylorCoeffZero_caratheodoryExtremalTwo_three, hnorm_sq, conj_ofReal]
    push_cast
    linear_combination 2 * (s : ℂ) * hc_sq
  have hdet : logHankelDet f 2 1 = (-1 / 33 : ℂ) := by
    rw [logHankelDet_two_one_of_stronglyConvex_one_cpow hf_norm hf' hp heq, hc1, hc2, hc3]
    have hsq_form : (1 / 2304 : ℂ) *
        (24 * (2 * (s : ℂ)) * ((-50 / 11 : ℂ) * (s : ℂ)) - 16 * (-14 / 11 : ℂ) ^ 2 +
          4 * (2 * (s : ℂ)) ^ 2 * (-14 / 11 : ℂ) - (2 * (s : ℂ)) ^ 4) =
        (1 / 2304 : ℂ) * ((-2624 / 11 : ℂ) * (s : ℂ) ^ 2 - 3136 / 121 -
          16 * ((s : ℂ) ^ 2) ^ 2) := by
      ring
    rw [hsq_form, hc_sq]
    norm_num
  rw [hdet]
  norm_num

end ConvexAnalyticCorollary

end Papers.arxiv_2309_11760
