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
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Second Inverse Logarithmic Hankel Determinant for Strongly Starlike Functions

Establishes the sharp piecewise upper bound and extremal attainment for the second Hankel
determinant $H_{2,1}(F_{f^{-1}} / 2)$ (`Complex.invLogHankelDet f 2 1`) of the inverse logarithmic
coefficients over the class $\mathcal{S}^*_\alpha$ of strongly starlike functions of order
$\alpha \in (0, 1]$ (`Complex.IsStronglyStarlikeOfOrder α`), together with its specialization at
$\alpha = 1$ to the starlike class $\mathcal{S}^*$ (`Complex.IsStarlikeOfOrder 0`) and attainment
by the Koebe function `Complex.ruscheweyhKernel 2`.

## Main declarations

- `Papers.arxiv_2309_11760.stronglyStarlikeThresholdPoly`,
  `Papers.arxiv_2309_11760.existsUnique_stronglyStarlikeThreshold`,
  `Papers.arxiv_2309_11760.stronglyStarlikeThreshold`,
  `Papers.arxiv_2309_11760.stronglyStarlikeThreshold_spec`,
  `Papers.arxiv_2309_11760.stronglyStarlikeThreshold_unique`,
  `Papers.arxiv_2309_11760.stronglyStarlikeThreshold_bounds`,
  `Papers.arxiv_2309_11760.stronglyStarlikeThresholdPoly_nonneg_of_le`,
  `Papers.arxiv_2309_11760.stronglyStarlikeThresholdPoly_neg_of_gt`: the quartic threshold
  polynomial $44 + 60\alpha + 155\alpha^2 - 1050\alpha^3 - 1225\alpha^4$, existence and uniqueness
  of its root $\alpha' \in (0, 1)$, enclosure $\alpha' \in (0.390594, 0.390596)$, and sign lemmas
  on $(0, 1]$.
- `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound`,
  `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound_of_lt_fifth`,
  `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound_of_ge_fifth_of_le`,
  `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound_of_gt`,
  `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound_one`: the three-branch sharp upper
  bound on $|H_{2,1}(F_{f^{-1}} / 2)|$ over $\mathcal{S}^*_\alpha$ and its evaluation $13 / 12$ at
  $\alpha = 1$.
- `Papers.arxiv_2309_11760.norm_invLogHankelDet_two_one_le_of_isStronglyStarlikeOfOrder`,
  `Papers.arxiv_2309_11760.exists_isStronglyStarlikeOfOrder_norm_invLogHankelDet_two_one_eq`,
  `Papers.arxiv_2309_11760.isGreatest_norm_invLogHankelDet_two_one_stronglyStarlike`: sharp upper
  bound, extremal realization, and `IsGreatest` characterization of `‖invLogHankelDet f 2 1‖` on
  `Complex.IsStronglyStarlikeOfOrder α` for $0 < \alpha \le 1$.
- `Papers.arxiv_2309_11760.norm_invLogHankelDet_two_one_le_of_isStarlike`,
  `Papers.arxiv_2309_11760.norm_invLogHankelDet_two_one_koebe`,
  `Papers.arxiv_2309_11760.exists_isStarlike_norm_invLogHankelDet_two_one_eq`: sharp $13 / 12$
  bound on the starlike class `Complex.IsStarlikeOfOrder 0` and attainment by the Koebe function
  `Complex.ruscheweyhKernel 2`.

## Source correspondence

In Vasudevarao Allu and Amal Shaji, *Second Hankel Determinant for Logarithmic Inverse Coefficients
of Strongly Convex and Strongly Starlike Functions*, `arXiv:2309.11760v1`, Section 3:
- Theorem 3.3: `Papers.arxiv_2309_11760.stronglyStarlikeThresholdPoly`,
  `Papers.arxiv_2309_11760.stronglyStarlikeThresholdPoly_def`,
  `Papers.arxiv_2309_11760.existsUnique_stronglyStarlikeThreshold`,
  `Papers.arxiv_2309_11760.stronglyStarlikeThreshold`,
  `Papers.arxiv_2309_11760.stronglyStarlikeThreshold_spec`,
  `Papers.arxiv_2309_11760.stronglyStarlikeThreshold_unique`,
  `Papers.arxiv_2309_11760.stronglyStarlikeThreshold_bounds`,
  `Papers.arxiv_2309_11760.stronglyStarlikeThresholdPoly_nonneg_of_le`,
  `Papers.arxiv_2309_11760.stronglyStarlikeThresholdPoly_neg_of_gt`,
  `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound`,
  `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound_def`,
  `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound_of_lt_fifth`,
  `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound_of_ge_fifth_of_le`,
  `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound_of_gt`,
  `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound_one`,
  `Papers.arxiv_2309_11760.norm_invLogHankelDet_two_one_le_of_isStronglyStarlikeOfOrder`,
  `Papers.arxiv_2309_11760.exists_isStronglyStarlikeOfOrder_norm_invLogHankelDet_two_one_eq`,
  `Papers.arxiv_2309_11760.isGreatest_norm_invLogHankelDet_two_one_stronglyStarlike`.
- Corollary 3.4: `Papers.arxiv_2309_11760.norm_invLogHankelDet_two_one_le_of_isStarlike`,
  `Papers.arxiv_2309_11760.norm_invLogHankelDet_two_one_koebe`,
  `Papers.arxiv_2309_11760.exists_isStarlike_norm_invLogHankelDet_two_one_eq`.

## Formalization Notes

None.
-/

public section

open Complex Metric Set

namespace Papers.arxiv_2309_11760

/-! ### 1. Quartic threshold polynomial and unique transition root in `(0, 1)` -/

section ThresholdPolynomial

/-- The quartic polynomial $44 + 60\alpha + 155\alpha^2 - 1050\alpha^3 - 1225\alpha^4$ whose unique
root in $(0, 1)$ separates the middle and upper extremal regimes for $|H_{2,1}(F_{f^{-1}} / 2)|$ on
$\mathcal{S}^*_\alpha$. -/
def stronglyStarlikeThresholdPoly (α : ℝ) : ℝ :=
  44 + 60 * α + 155 * α ^ 2 - 1050 * α ^ 3 - 1225 * α ^ 4

/-- Definitional formula for `Papers.arxiv_2309_11760.stronglyStarlikeThresholdPoly`. -/
theorem stronglyStarlikeThresholdPoly_def (α : ℝ) :
    stronglyStarlikeThresholdPoly α =
      44 + 60 * α + 155 * α ^ 2 - 1050 * α ^ 3 - 1225 * α ^ 4 := by
  rw [stronglyStarlikeThresholdPoly]

private lemma stronglyStarlikeThresholdPoly_pos_of_le_three_tenths {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 3 / 10) :
    0 < stronglyStarlikeThresholdPoly α := by
  rw [stronglyStarlikeThresholdPoly_def]
  have hα2 : α ^ 2 ≤ 9 / 100 := by nlinarith
  have hα3 : α ^ 3 ≤ 27 / 1000 := by nlinarith
  have hα4 : α ^ 4 ≤ 81 / 10000 := by nlinarith
  nlinarith

private lemma strictAntiOn_stronglyStarlikeThresholdPoly :
    StrictAntiOn stronglyStarlikeThresholdPoly (Set.Icc (3 / 10 : ℝ) 1) := by
  intro x ⟨hx₀, hx₁⟩ y ⟨hy₀, hy₁⟩ hxy
  rw [stronglyStarlikeThresholdPoly_def, stronglyStarlikeThresholdPoly_def]
  have hdiff : (44 + 60 * x + 155 * x ^ 2 - 1050 * x ^ 3 - 1225 * x ^ 4) -
      (44 + 60 * y + 155 * y ^ 2 - 1050 * y ^ 3 - 1225 * y ^ 4) =
      (y - x) * (-60 - 155 * (x + y) + 1050 * (x ^ 2 + x * y + y ^ 2) +
        1225 * (x + y) * (x ^ 2 + y ^ 2)) := by ring
  have hsq : 27 / 100 ≤ x ^ 2 + x * y + y ^ 2 := by nlinarith
  have hsum_sq : 18 / 100 ≤ x ^ 2 + y ^ 2 := by nlinarith
  have hcub : 108 / 1000 ≤ (x + y) * (x ^ 2 + y ^ 2) := by nlinarith
  have hfac : 0 < -60 - 155 * (x + y) + 1050 * (x ^ 2 + x * y + y ^ 2) +
      1225 * (x + y) * (x ^ 2 + y ^ 2) := by linarith
  linarith [mul_pos (sub_pos.mpr hxy) hfac]

private lemma exists_stronglyStarlikeThreshold_in_enclosure :
    ∃ α' : ℝ, (390594 : ℝ) / 1000000 < α' ∧ α' < 390596 / 1000000 ∧
      stronglyStarlikeThresholdPoly α' = 0 := by
  have hcont : Continuous stronglyStarlikeThresholdPoly := by
    rw [funext stronglyStarlikeThresholdPoly_def]
    fun_prop
  have hlo : 0 < stronglyStarlikeThresholdPoly (390594 / 1000000) := by
    rw [stronglyStarlikeThresholdPoly_def]; norm_num
  have hhi : stronglyStarlikeThresholdPoly (390596 / 1000000) < 0 := by
    rw [stronglyStarlikeThresholdPoly_def]; norm_num
  obtain ⟨α', ⟨h1, h2⟩, hroot⟩ := intermediate_value_Icc'
    (by norm_num : (390594 : ℝ) / 1000000 ≤ 390596 / 1000000) hcont.continuousOn
    ⟨hhi.le, hlo.le⟩
  refine ⟨α', lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_, hroot⟩
  · intro heq; rw [← heq] at hroot; linarith
  · intro heq; rw [heq] at hroot; linarith

/-- There exists a unique real root $\alpha' \in (0, 1)$ of
`Papers.arxiv_2309_11760.stronglyStarlikeThresholdPoly`. -/
theorem existsUnique_stronglyStarlikeThreshold :
    ∃! α' : ℝ, α' ∈ Set.Ioo (0 : ℝ) 1 ∧ stronglyStarlikeThresholdPoly α' = 0 := by
  obtain ⟨α', hlo, hhi, hroot⟩ := exists_stronglyStarlikeThreshold_in_enclosure
  refine ⟨α', ⟨⟨by linarith, by linarith⟩, hroot⟩, fun β ⟨⟨hβ₀, hβ₁⟩, hβroot⟩ ↦ ?_⟩
  have hβ_ge : 3 / 10 ≤ β := by
    by_contra hlt
    linarith [stronglyStarlikeThresholdPoly_pos_of_le_three_tenths hβ₀ (not_le.mp hlt).le]
  exact strictAntiOn_stronglyStarlikeThresholdPoly.injOn
    ⟨hβ_ge, hβ₁.le⟩ ⟨by linarith, by linarith⟩ (hβroot.trans hroot.symm)

/-- The unique root $\alpha' \approx 0.390595 \in (0, 1)$ of
`Papers.arxiv_2309_11760.stronglyStarlikeThresholdPoly`. -/
noncomputable def stronglyStarlikeThreshold : ℝ :=
  Classical.choose existsUnique_stronglyStarlikeThreshold.exists

/-- Defining specification of `Papers.arxiv_2309_11760.stronglyStarlikeThreshold`: membership in
$(0, 1)$ and vanishing of `Papers.arxiv_2309_11760.stronglyStarlikeThresholdPoly`. -/
theorem stronglyStarlikeThreshold_spec :
    stronglyStarlikeThreshold ∈ Set.Ioo (0 : ℝ) 1 ∧
      stronglyStarlikeThresholdPoly stronglyStarlikeThreshold = 0 :=
  Classical.choose_spec existsUnique_stronglyStarlikeThreshold.exists

/-- Any root of `Papers.arxiv_2309_11760.stronglyStarlikeThresholdPoly` in $(0, 1)$ equals
`Papers.arxiv_2309_11760.stronglyStarlikeThreshold`. -/
theorem stronglyStarlikeThreshold_unique {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : stronglyStarlikeThresholdPoly α = 0) :
    α = stronglyStarlikeThreshold :=
  existsUnique_stronglyStarlikeThreshold.unique ⟨hα, hroot⟩ stronglyStarlikeThreshold_spec

/-- Numerical enclosure $0.390594 < \alpha' < 0.390596$ for
`Papers.arxiv_2309_11760.stronglyStarlikeThreshold`. -/
theorem stronglyStarlikeThreshold_bounds :
    (390594 : ℝ) / 1000000 < stronglyStarlikeThreshold ∧
      stronglyStarlikeThreshold < 390596 / 1000000 := by
  obtain ⟨α', hlo, hhi, hroot⟩ := exists_stronglyStarlikeThreshold_in_enclosure
  have heq : α' = stronglyStarlikeThreshold :=
    stronglyStarlikeThreshold_unique ⟨by linarith, by linarith⟩ hroot
  exact ⟨heq ▸ hlo, heq ▸ hhi⟩

/-- On $(0, \alpha']$, `Papers.arxiv_2309_11760.stronglyStarlikeThresholdPoly` is nonnegative. -/
theorem stronglyStarlikeThresholdPoly_nonneg_of_le {α : ℝ} (hα₀ : 0 < α)
    (hα : α ≤ stronglyStarlikeThreshold) :
    0 ≤ stronglyStarlikeThresholdPoly α := by
  by_cases h3 : α ≤ 3 / 10
  · exact (stronglyStarlikeThresholdPoly_pos_of_le_three_tenths hα₀ h3).le
  · push Not at h3
    have hspec := stronglyStarlikeThreshold_spec
    have hbounds := stronglyStarlikeThreshold_bounds
    have hanti := strictAntiOn_stronglyStarlikeThresholdPoly.antitoneOn
      ⟨h3.le, hα.trans hspec.1.2.le⟩ ⟨by linarith, hspec.1.2.le⟩ hα
    linarith [hspec.2]

/-- On $(\alpha', 1]$, `Papers.arxiv_2309_11760.stronglyStarlikeThresholdPoly` is strictly
negative. -/
theorem stronglyStarlikeThresholdPoly_neg_of_gt {α : ℝ}
    (hα : stronglyStarlikeThreshold < α) (hα₁ : α ≤ 1) :
    stronglyStarlikeThresholdPoly α < 0 := by
  have hspec := stronglyStarlikeThreshold_spec
  have hbounds := stronglyStarlikeThreshold_bounds
  have hlt := strictAntiOn_stronglyStarlikeThresholdPoly
    ⟨by linarith, hspec.1.2.le⟩ ⟨by linarith, hα₁⟩ hα
  linarith [hspec.2]

end ThresholdPolynomial

/-! ### 2. Piecewise upper-bound function -/

section BoundFunction

/-- Sharp piecewise upper bound on `‖invLogHankelDet f 2 1‖` for
`f ∈ Complex.IsStronglyStarlikeOfOrder α` ($0 < \alpha \le 1$). -/
noncomputable def stronglyStarlikeInvLogHankelBound (α : ℝ) : ℝ :=
  if α < 1 / 5 then α ^ 2 / 4
  else if α ≤ stronglyStarlikeThreshold then
    α ^ 2 * (2 + 5 * α + 15 * α ^ 2) / (7 + 30 * α + 35 * α ^ 2)
  else α ^ 2 / 36 * (4 + 35 * α ^ 2)

/-- Definitional formula for `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound`. -/
theorem stronglyStarlikeInvLogHankelBound_def (α : ℝ) :
    stronglyStarlikeInvLogHankelBound α =
      if α < 1 / 5 then α ^ 2 / 4
      else if α ≤ stronglyStarlikeThreshold then
        α ^ 2 * (2 + 5 * α + 15 * α ^ 2) / (7 + 30 * α + 35 * α ^ 2)
      else α ^ 2 / 36 * (4 + 35 * α ^ 2) := by
  rw [stronglyStarlikeInvLogHankelBound]

/-- Evaluation of `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound` in the lower regime
$\alpha < 1 / 5$. -/
theorem stronglyStarlikeInvLogHankelBound_of_lt_fifth {α : ℝ} (hα : α < 1 / 5) :
    stronglyStarlikeInvLogHankelBound α = α ^ 2 / 4 := by
  simp only [stronglyStarlikeInvLogHankelBound_def, hα, ↓reduceIte]

/-- Evaluation of `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound` in the middle
regime $1 / 5 \le \alpha \le \alpha'$. -/
theorem stronglyStarlikeInvLogHankelBound_of_ge_fifth_of_le {α : ℝ} (hα₀ : 1 / 5 ≤ α)
    (hα₁ : α ≤ stronglyStarlikeThreshold) :
    stronglyStarlikeInvLogHankelBound α =
      α ^ 2 * (2 + 5 * α + 15 * α ^ 2) / (7 + 30 * α + 35 * α ^ 2) := by
  have hn : ¬ α < 1 / 5 := not_lt_of_ge hα₀
  simp only [stronglyStarlikeInvLogHankelBound_def, hn, hα₁, ↓reduceIte]

/-- Evaluation of `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound` in the upper regime
$\alpha' < \alpha$. -/
theorem stronglyStarlikeInvLogHankelBound_of_gt {α : ℝ} (hα : stronglyStarlikeThreshold < α) :
    stronglyStarlikeInvLogHankelBound α = α ^ 2 / 36 * (4 + 35 * α ^ 2) := by
  have hbounds := stronglyStarlikeThreshold_bounds
  have hn5 : ¬ α < 1 / 5 := by linarith
  have hnle : ¬ α ≤ stronglyStarlikeThreshold := not_le_of_gt hα
  simp only [stronglyStarlikeInvLogHankelBound_def, hn5, hnle, ↓reduceIte]

/-- At $\alpha = 1$, `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound 1` equals
$13 / 12$. -/
@[simp]
theorem stronglyStarlikeInvLogHankelBound_one :
    stronglyStarlikeInvLogHankelBound 1 = 13 / 12 := by
  rw [stronglyStarlikeInvLogHankelBound_of_gt stronglyStarlikeThreshold_spec.1.2]
  norm_num

end BoundFunction

/-! ### 3. Sharp upper bound and extremal attainment on $\mathcal{S}^*_\alpha$ -/

section StronglyStarlikeMainTheorem

private noncomputable def caratheodoryHankelPoly (α c₁ c₂ c₃ : ℂ) : ℂ :=
  (α ^ 2 / 576) * ((7 + 30 * α + 35 * α ^ 2) * c₁ ^ 4 -
    12 * (1 + 5 * α) * c₁ ^ 2 * c₂ - 36 * c₂ ^ 2 + 48 * c₁ * c₃)

private noncomputable def lzHankelExpr (α c : ℝ) (z w : ℂ) : ℂ :=
  ((4 + 35 * α ^ 2 : ℝ) : ℂ) * (c : ℂ) ^ 4 -
    30 * (α : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) ^ 2 * z -
    3 * ((4 - c ^ 2 : ℝ) : ℂ) * ((12 + c ^ 2 : ℝ) : ℂ) * z ^ 2 +
    24 * (c : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w

private lemma invLogHankelDet_eq_caratheodoryHankelPoly {α : ℝ} {f p : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hp : IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = p z ^ (α : ℂ)) :
    invLogHankelDet f 2 1 =
      caratheodoryHankelPoly (α : ℂ) (taylorCoeffZero p 1)
        (taylorCoeffZero p 2) (taylorCoeffZero p 3) := by
  obtain ⟨ha₂, ha₃, ha₄⟩ := taylorCoeffZero_two_three_four_of_stronglyStarlike_cpow hf hd hp heq
  rw [hf.invLogHankelDet_two_one_eq_taylorCoeffZero, ha₂, ha₃, ha₄]
  dsimp only [caratheodoryHankelPoly]
  ring

private lemma exists_lz_repr_norm_invLogHankelDet {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {f : ℂ → ℂ} (hf : IsStronglyStarlikeOfOrder α f) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 2 ∧
      ∃ z ∈ Metric.closedBall (0 : ℂ) 1, ∃ w ∈ Metric.closedBall (0 : ℂ) 1,
        ‖invLogHankelDet f 2 1‖ = (α ^ 2 / 576) * ‖lzHankelExpr α c z w‖ := by
  obtain ⟨hf_norm, hd, p₀, hp₀, heq⟩ :=
    (isStronglyStarlikeOfOrder_iff_exists_caratheodory_cpow hα₀ hα₁).mp hf
  obtain ⟨u, hu, hp, hp₁⟩ := hp₀.exists_unit_comp_mul_taylorCoeffZero_one_eq_norm
  set c : ℝ := ‖taylorCoeffZero p₀ 1‖
  have hc₀ : 0 ≤ c := norm_nonneg _
  obtain ⟨hc₂, z, hz, w, hw, hp₂, hp₃⟩ := hp.exists_liberaZlotkiewicz_of_real_nonneg hc₀ hp₁
  have hscale : caratheodoryHankelPoly (α : ℂ)
      (taylorCoeffZero (fun z ↦ p₀ (u * z)) 1)
      (taylorCoeffZero (fun z ↦ p₀ (u * z)) 2)
      (taylorCoeffZero (fun z ↦ p₀ (u * z)) 3) =
      u ^ 4 * caratheodoryHankelPoly (α : ℂ)
        (taylorCoeffZero p₀ 1) (taylorCoeffZero p₀ 2) (taylorCoeffZero p₀ 3) := by
    rw [hp₀.taylorCoeffZero_comp_mul hu.le 1, hp₀.taylorCoeffZero_comp_mul hu.le 2,
      hp₀.taylorCoeffZero_comp_mul hu.le 3]
    dsimp only [caratheodoryHankelPoly]
    ring
  have hnorm_rot : ‖invLogHankelDet f 2 1‖ =
      ‖caratheodoryHankelPoly (α : ℂ)
        (taylorCoeffZero (fun z ↦ p₀ (u * z)) 1)
        (taylorCoeffZero (fun z ↦ p₀ (u * z)) 2)
        (taylorCoeffZero (fun z ↦ p₀ (u * z)) 3)‖ := by
    rw [invLogHankelDet_eq_caratheodoryHankelPoly hf_norm hd hp₀ heq, hscale,
      norm_mul, norm_pow, hu, one_pow, one_mul]
  have hval : caratheodoryHankelPoly (α : ℂ)
      (taylorCoeffZero (fun z ↦ p₀ (u * z)) 1)
      (taylorCoeffZero (fun z ↦ p₀ (u * z)) 2)
      (taylorCoeffZero (fun z ↦ p₀ (u * z)) 3) =
      ((α ^ 2 / 576 : ℝ) : ℂ) * lzHankelExpr α c z w := by
    dsimp only [caratheodoryHankelPoly, lzHankelExpr]
    rw [hp₁]
    push_cast at hp₂ hp₃ ⊢
    linear_combination
      ((α : ℂ) ^ 2 / 576) *
        ((-(6 * (1 + 5 * (α : ℂ)) * (c : ℂ) ^ 2 +
            9 * (2 * taylorCoeffZero (fun z ↦ p₀ (u * z)) 2 + (c : ℂ) ^ 2 +
              (4 - (c : ℂ) ^ 2) * z))) * hp₂ +
          12 * (c : ℂ) * hp₃)
  refine ⟨c, hc₀, hc₂, z, hz, w, hw, ?_⟩
  rw [hnorm_rot, hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private noncomputable def midBound (α : ℝ) : ℝ :=
  if α < 1 / 5 then α ^ 2 / 4
  else α ^ 2 * (2 + 5 * α + 15 * α ^ 2) / (7 + 30 * α + 35 * α ^ 2)

private lemma quarter_mul_sq_le_midBound {α : ℝ} (hα₀ : 0 < α) :
    α ^ 2 / 4 ≤ midBound α := by
  dsimp only [midBound]
  split_ifs with h5
  · exact le_rfl
  · have hden : 0 < 7 + 30 * α + 35 * α ^ 2 := by positivity
    have hdiff : α ^ 2 * (2 + 5 * α + 15 * α ^ 2) / (7 + 30 * α + 35 * α ^ 2) - α ^ 2 / 4 =
        α ^ 2 * (1 - 5 * α) ^ 2 / (4 * (7 + 30 * α + 35 * α ^ 2)) := by
      field_simp; ring
    have hnonneg : 0 ≤ α ^ 2 * (1 - 5 * α) ^ 2 / (4 * (7 + 30 * α + 35 * α ^ 2)) := by
      positivity
    linarith

private lemma max_midBound_eq_stronglyStarlikeInvLogHankelBound {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    max (midBound α) (α ^ 2 / 36 * (4 + 35 * α ^ 2)) =
      stronglyStarlikeInvLogHankelBound α := by
  rw [stronglyStarlikeInvLogHankelBound_def]
  dsimp only [midBound]
  split_ifs with h5 hle
  · refine max_eq_left ?_
    have hα2 : α ^ 2 < 1 / 25 := by nlinarith
    have hfac : 4 + 35 * α ^ 2 ≤ 9 := by linarith
    nlinarith [sq_nonneg α]
  · have hden : 0 < 7 + 30 * α + 35 * α ^ 2 := by positivity
    have hid : α ^ 2 * (2 + 5 * α + 15 * α ^ 2) / (7 + 30 * α + 35 * α ^ 2) -
        α ^ 2 / 36 * (4 + 35 * α ^ 2) =
        α ^ 2 * stronglyStarlikeThresholdPoly α / (36 * (7 + 30 * α + 35 * α ^ 2)) := by
      rw [stronglyStarlikeThresholdPoly_def]; field_simp; ring
    have hp := stronglyStarlikeThresholdPoly_nonneg_of_le hα₀ hle
    have hge : 0 ≤ α ^ 2 * stronglyStarlikeThresholdPoly α /
        (36 * (7 + 30 * α + 35 * α ^ 2)) := by positivity
    exact max_eq_left (by linarith)
  · push Not at hle
    have hden : 0 < 7 + 30 * α + 35 * α ^ 2 := by positivity
    have hid : α ^ 2 / 36 * (4 + 35 * α ^ 2) -
        α ^ 2 * (2 + 5 * α + 15 * α ^ 2) / (7 + 30 * α + 35 * α ^ 2) =
        α ^ 2 * (-stronglyStarlikeThresholdPoly α) / (36 * (7 + 30 * α + 35 * α ^ 2)) := by
      rw [stronglyStarlikeThresholdPoly_def]; field_simp; ring
    have hp : 0 < -stronglyStarlikeThresholdPoly α :=
      neg_pos.mpr (stronglyStarlikeThresholdPoly_neg_of_gt hle hα₁)
    have hge : 0 ≤ α ^ 2 * (-stronglyStarlikeThresholdPoly α) /
        (36 * (7 + 30 * α + 35 * α ^ 2)) := by positivity
    exact max_eq_right (by linarith)

private def phiTwo (α s : ℝ) : ℝ :=
  144 - 24 * (1 - 5 * α) * s - (7 + 30 * α + 35 * α ^ 2) * s ^ 2

private lemma phiTwo_complete_sq {α : ℝ} (hα₀ : 0 < α) (s : ℝ) :
    α ^ 2 * (2 + 5 * α + 15 * α ^ 2) / (7 + 30 * α + 35 * α ^ 2) -
      α ^ 2 / 576 * phiTwo α s =
    α ^ 2 * (7 + 30 * α + 35 * α ^ 2) / 576 *
      (s - 12 * (5 * α - 1) / (7 + 30 * α + 35 * α ^ 2)) ^ 2 := by
  have hden : 0 < 7 + 30 * α + 35 * α ^ 2 := by positivity
  dsimp only [phiTwo]; field_simp; ring

private lemma mul_phiTwo_le_midBound {α s : ℝ} (hα₀ : 0 < α) (hs : 0 ≤ s) :
    α ^ 2 / 576 * phiTwo α s ≤ midBound α := by
  dsimp only [midBound]
  split_ifs with h5
  · have hlin : 0 ≤ 24 * (1 - 5 * α) * s := mul_nonneg (by linarith) hs
    have hquad : 0 ≤ (7 + 30 * α + 35 * α ^ 2) * s ^ 2 := by positivity
    have hphi : phiTwo α s ≤ 144 := by dsimp only [phiTwo]; linarith
    nlinarith [sq_nonneg α]
  · have hid := phiTwo_complete_sq hα₀ s
    have hsq : 0 ≤ α ^ 2 * (7 + 30 * α + 35 * α ^ 2) / 576 *
        (s - 12 * (5 * α - 1) / (7 + 30 * α + 35 * α ^ 2)) ^ 2 := by positivity
    linarith

/-! #### Convexity of the interior unit-circle auxiliary function `F(x) = h₁(x) * √(h₂(x))` -/

private def branchThreeH1 (α x : ℝ) : ℝ :=
  144 - 24 * x + (1 + 35 * α ^ 2) * x ^ 2

private noncomputable def branchThreeH2 (α x : ℝ) : ℝ :=
  (12 + 180 * α ^ 2 + (1 - 10 * α ^ 2) * x) / (12 + x)

private noncomputable def branchThreeF (α x : ℝ) : ℝ :=
  branchThreeH1 α x * Real.sqrt (branchThreeH2 α x)

private lemma branchThreeH2_pos {α x : ℝ} (hx₀ : -6 < x) (hx₁ : x < 10) :
    0 < branchThreeH2 α x := by
  have hden : 0 < 12 + x := by linarith
  have hnum : 0 < 12 + 180 * α ^ 2 + (1 - 10 * α ^ 2) * x := by
    have h180 : 0 ≤ α ^ 2 * (180 - 10 * x) := mul_nonneg (sq_nonneg α) (by linarith)
    linarith
  exact div_pos hnum hden

private lemma hasDerivAt_branchThreeH1 (α x : ℝ) :
    HasDerivAt (branchThreeH1 α) (-24 + 2 * (1 + 35 * α ^ 2) * x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 144 - 24 * t) (-24) x :=
    (((hasDerivAt_id' x).const_mul (24 : ℝ)).const_sub 144).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 + 35 * α ^ 2) * t ^ 2)
      (2 * (1 + 35 * α ^ 2) * x) x :=
    ((hasDerivAt_pow 2 x).const_mul (1 + 35 * α ^ 2)).congr_deriv (by ring)
  exact (h1.fun_add h2).congr_deriv (by ring)

private lemma hasDerivAt_branchThreeH2 (α : ℝ) {x : ℝ} (hx : -6 < x) :
    HasDerivAt (branchThreeH2 α) (-300 * α ^ 2 / (12 + x) ^ 2) x := by
  have hden : 12 + x ≠ 0 := by linarith
  have hN : HasDerivAt (fun t : ℝ ↦ 12 + 180 * α ^ 2 + (1 - 10 * α ^ 2) * t)
      (1 - 10 * α ^ 2) x :=
    (((hasDerivAt_id' x).const_mul (1 - 10 * α ^ 2)).const_add (12 + 180 * α ^ 2)).congr_deriv
      (mul_one _)
  have hD : HasDerivAt (fun t : ℝ ↦ 12 + t) 1 x :=
    (hasDerivAt_id' x).const_add 12
  exact (hN.fun_div hD hden).congr_deriv (by field_simp; ring)

private lemma mul_sqrt_deriv_eq {a b c s h : ℝ} (hs : s ≠ 0) (hsq : s ^ 2 = h) :
    a * s + b * (c / (2 * s)) = (a * h + (1 / 2 : ℝ) * (b * c)) / s := by
  subst hsq; field_simp [hs]

private lemma div_sqrt_deriv_eq {a b c s h : ℝ} (hs : s ≠ 0) (hsq : s ^ 2 = h) :
    (a * s - b * (c / (2 * s))) / s ^ 2 = (a * h - (1 / 2 : ℝ) * b * c) / (h * s) := by
  subst hsq; field_simp [hs]

private lemma convexOn_branchThreeF {α : ℝ} (hα₀ : 0 < α) :
    ConvexOn ℝ (Set.Icc 0 4) (branchThreeF α) := by
  let h1 := branchThreeH1 α
  let h2 := branchThreeH2 α
  let dh1 : ℝ → ℝ := fun x ↦ -24 + 2 * (1 + 35 * α ^ 2) * x
  let dh2 : ℝ → ℝ := fun x ↦ -300 * α ^ 2 / (12 + x) ^ 2
  let ddh2 : ℝ → ℝ := fun x ↦ 600 * α ^ 2 / (12 + x) ^ 3
  let K : ℝ → ℝ := fun x ↦ dh1 x * h2 x + (1 / 2 : ℝ) * (h1 x * dh2 x)
  let dK : ℝ → ℝ := fun x ↦
    2 * (1 + 35 * α ^ 2) * h2 x + (3 / 2 : ℝ) * dh1 x * dh2 x + (1 / 2 : ℝ) * h1 x * ddh2 x
  let dF : ℝ → ℝ := fun x ↦ K x / Real.sqrt (h2 x)
  let ddF : ℝ → ℝ := fun x ↦
    (dK x * h2 x - (1 / 2 : ℝ) * K x * dh2 x) / (h2 x * Real.sqrt (h2 x))
  have hcont_h1 : ContinuousOn h1 (Set.Icc 0 4) := by
    change ContinuousOn (fun x : ℝ ↦ 144 - 24 * x + (1 + 35 * α ^ 2) * x ^ 2) (Set.Icc 0 4)
    fun_prop
  have hcont_h2 : ContinuousOn h2 (Set.Icc 0 4) := by
    change ContinuousOn
      (fun x : ℝ ↦ (12 + 180 * α ^ 2 + (1 - 10 * α ^ 2) * x) / (12 + x)) (Set.Icc 0 4)
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ by linarith [hx.1]
  have hcont_F : ContinuousOn (branchThreeF α) (Set.Icc 0 4) :=
    hcont_h1.mul (Real.continuous_sqrt.comp_continuousOn hcont_h2)
  have hd_F : ∀ x ∈ interior (Set.Icc (0 : ℝ) 4),
      HasDerivWithinAt (branchThreeF α) (dF x) (interior (Set.Icc 0 4)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hh2_pos : 0 < h2 x := branchThreeH2_pos (by linarith [hx.1]) (by linarith [hx.2])
    have hsne : Real.sqrt (h2 x) ≠ 0 := (Real.sqrt_pos.mpr hh2_pos).ne'
    have hd1 := hasDerivAt_branchThreeH1 α x
    have hd2 := hasDerivAt_branchThreeH2 α (x := x) (by linarith [hx.1])
    exact ((hd1.fun_mul (hd2.sqrt hh2_pos.ne')).congr_deriv
      (mul_sqrt_deriv_eq hsne (Real.sq_sqrt hh2_pos.le))).hasDerivWithinAt
  have hd_dF : ∀ x ∈ interior (Set.Icc (0 : ℝ) 4),
      HasDerivWithinAt dF (ddF x) (interior (Set.Icc 0 4)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hden_ne : 12 + x ≠ 0 := by linarith [hx.1]
    have hh2_pos : 0 < h2 x := branchThreeH2_pos (by linarith [hx.1]) (by linarith [hx.2])
    have hsne : Real.sqrt (h2 x) ≠ 0 := (Real.sqrt_pos.mpr hh2_pos).ne'
    have hd_dh1 : HasDerivAt dh1 (2 * (1 + 35 * α ^ 2)) x :=
      (((hasDerivAt_id' x).const_mul (2 * (1 + 35 * α ^ 2))).const_add (-24)).congr_deriv
        (mul_one _)
    have hd_dh2 : HasDerivAt dh2 (ddh2 x) x := by
      have hpow : HasDerivAt (fun t : ℝ ↦ (12 + t) ^ 2) (2 * (12 + x)) x :=
        (((hasDerivAt_id' x).const_add 12).fun_pow 2).congr_deriv (by ring)
      exact ((hasDerivAt_const x (-300 * α ^ 2)).fun_div hpow (pow_ne_zero 2 hden_ne)).congr_deriv
        (by dsimp only [ddh2]; field_simp; ring)
    have hd1 := hasDerivAt_branchThreeH1 α x
    have hd2 := hasDerivAt_branchThreeH2 α (x := x) (by linarith [hx.1])
    have hdK : HasDerivAt K (dK x) x :=
      ((hd_dh1.fun_mul hd2).fun_add ((hd1.fun_mul hd_dh2).const_mul (1 / 2 : ℝ))).congr_deriv
        (by dsimp only [dK, h1, h2]; ring)
    exact ((hdK.fun_div (hd2.sqrt hh2_pos.ne') hsne).congr_deriv
      (div_sqrt_deriv_eq hsne (Real.sq_sqrt hh2_pos.le))).hasDerivWithinAt
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 4) hcont_F hd_F hd_dF ?_
  intro x hx
  rw [interior_Icc] at hx
  rcases hx with ⟨hx₀, hx₄⟩
  have hh2_pos : 0 < h2 x := branchThreeH2_pos (by linarith) (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (h2 x) := Real.sqrt_pos.mpr hh2_pos
  let m0 : ℝ := 20736 + 6912 * x + 864 * x ^ 2 + 48 * x ^ 3 + x ^ 4
  let m1 : ℝ := 2125440 + 384480 * x + 29160 * x ^ 2 + 1170 * x ^ 3 + 15 * x ^ 4
  let m2 : ℝ := 36482400 + 1954800 * x - 79650 * x ^ 2 - 17550 * x ^ 3 - 600 * x ^ 4
  let m3 : ℝ := 163296000 - 13608000 * x - 1464750 * x ^ 2 + 10500 * x ^ 3 + 3500 * x ^ 4
  have hnum_eq : dK x * h2 x - (1 / 2 : ℝ) * K x * dh2 x =
      2 * (m0 + m1 * α ^ 2 + m2 * α ^ 4 + m3 * α ^ 6) / (12 + x) ^ 4 := by
    dsimp only [dK, K, dh1, dh2, ddh2, h1, h2, branchThreeH1, branchThreeH2, m0, m1, m2, m3]
    have hden_ne : 12 + x ≠ 0 := by linarith
    field_simp
    ring
  have hx2 : x ^ 2 < 16 := by nlinarith
  have hx3 : x ^ 3 < 64 := by nlinarith
  have hx4 : x ^ 4 < 256 := by nlinarith
  have hm0 : 0 < m0 := by positivity
  have hm1 : 0 < m1 := by positivity
  have hm2 : 0 < m2 := by dsimp only [m2]; linarith
  have hm3 : 0 < m3 := by
    dsimp only [m3]
    linarith [show 0 < x ^ 3 by positivity, show 0 < x ^ 4 by positivity]
  have hG_pos : 0 < 2 * (m0 + m1 * α ^ 2 + m2 * α ^ 4 + m3 * α ^ 6) / (12 + x) ^ 4 := by
    positivity
  dsimp only [ddF]
  rw [hnum_eq]
  exact div_nonneg hG_pos.le (mul_pos hh2_pos hsqrt_pos).le

private lemma convexOn_le_max_Icc {F : ℝ → ℝ} {a b x : ℝ}
    (hconv : ConvexOn ℝ (Set.Icc 0 4) F) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 4)
    (hx : x ∈ Set.Icc a b) :
    F x ≤ max (F a) (F b) := by
  rcases hx with ⟨hax, hxb⟩
  let θ : ℝ := (b - x) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hxb) hba.le
  have h1θ : 0 ≤ 1 - θ := by
    have hsub : 1 - θ = (x - a) / (b - a) := by dsimp only [θ]; field_simp; ring
    rw [hsub]
    exact div_nonneg (sub_nonneg.mpr hax) hba.le
  have hcomb : θ * a + (1 - θ) * b = x := by dsimp only [θ]; field_simp; ring
  have hle := hconv.2 ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hθ₀ h1θ (by ring)
  simp only [smul_eq_mul] at hle
  rw [hcomb] at hle
  have hm1 : θ * F a ≤ θ * max (F a) (F b) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hθ₀
  have hm2 : (1 - θ) * F b ≤ (1 - θ) * max (F a) (F b) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) h1θ
  linarith

/-! #### Transition polynomial `δ(t)` and Branch-3 bound -/

private def deltaPoly (α t : ℝ) : ℝ :=
  720 * α - 24 * (4 + 5 * α + 35 * α ^ 2) * t -
    (8 + 35 * α + 70 * α ^ 2 + 175 * α ^ 3) * t ^ 2

private lemma exists_deltaPoly_root {α : ℝ} (hα₀ : 0 < α) :
    ∃ t₂ : ℝ, 0 < t₂ ∧ t₂ < 4 ∧ deltaPoly α t₂ = 0 ∧
      ∀ t : ℝ, 0 ≤ t → deltaPoly α t < 0 → t₂ < t := by
  have hcont : Continuous (deltaPoly α) := by unfold deltaPoly; fun_prop
  have hd0 : 0 < deltaPoly α 0 := by dsimp only [deltaPoly]; nlinarith
  have hd4 : deltaPoly α 4 < 0 := by
    dsimp only [deltaPoly]
    linarith [sq_pos_of_pos hα₀, pow_pos hα₀ 3]
  obtain ⟨t₂, ⟨ht₀, ht₄⟩, hroot⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 4) hcont.continuousOn ⟨hd4.le, hd0.le⟩
  have ht₀' : 0 < t₂ := lt_of_le_of_ne ht₀ fun heq ↦ by rw [← heq] at hroot; linarith
  have ht₄' : t₂ < 4 := lt_of_le_of_ne ht₄ fun heq ↦ by rw [heq] at hroot; linarith
  refine ⟨t₂, ht₀', ht₄', hroot, fun t ht_nonneg hneg ↦ ?_⟩
  by_contra hle
  push Not at hle
  have hanti : deltaPoly α t₂ ≤ deltaPoly α t := by
    dsimp only [deltaPoly]
    have hlin : 24 * (4 + 5 * α + 35 * α ^ 2) * t ≤ 24 * (4 + 5 * α + 35 * α ^ 2) * t₂ :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have hsq : t ^ 2 ≤ t₂ ^ 2 := sq_le_sq' (by linarith) hle
    have hquad : (8 + 35 * α + 70 * α ^ 2 + 175 * α ^ 3) * t ^ 2 ≤
        (8 + 35 * α + 70 * α ^ 2 + 175 * α ^ 3) * t₂ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  linarith

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

private lemma cks_params_branch_identities {α c : ℝ} (hα₀ : 0 < α) (hc₀ : 0 < c) (hc₂ : c < 2) :
    let A := c ^ 3 * (4 + 35 * α ^ 2) / (24 * (4 - c ^ 2))
    let B := -(5 * α * c / 4)
    let C := -((12 + c ^ 2) / (8 * c))
    (α ^ 2 / 24) * c * (4 - c ^ 2) * (-|A| + |B| + |C|) =
        (α ^ 2 / 576) * phiTwo α (c ^ 2) ∧
      (α ^ 2 / 24) * c * (4 - c ^ 2) * ((|A| + |C|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) =
        α ^ 2 / (288 * Real.sqrt (4 + 35 * α ^ 2)) * branchThreeF α (c ^ 2) ∧
      (|C| * (|B| - 4 * |A|) - |A * B|) * (96 * (4 - c ^ 2)) = deltaPoly α (c ^ 2) := by
  intro A B C
  have h4c : 0 < 4 - c ^ 2 := by nlinarith
  have hA : 0 < A := by positivity
  have hB : B < 0 := by dsimp only [B]; linarith [show 0 < 5 * α * c / 4 by positivity]
  have hC : C < 0 := by dsimp only [C]; linarith [show 0 < (12 + c ^ 2) / (8 * c) by positivity]
  have habsA : |A| = A := abs_of_pos hA
  have habsB : |B| = -B := abs_of_neg hB
  have habsC : |C| = -C := abs_of_neg hC
  have habsAB : |A * B| = A * (-B) := by rw [abs_mul, habsA, habsB]
  refine ⟨?_, ?_, ?_⟩
  · rw [habsA, habsB, habsC]
    dsimp only [A, B, C, phiTwo]; field_simp; ring
  · rw [habsA, habsC]
    have hfac1 : 24 * c * (4 - c ^ 2) * (A + -C) = branchThreeH1 α (c ^ 2) := by
      dsimp only [A, C, branchThreeH1]; field_simp; ring
    have hrad : 1 - B ^ 2 / (4 * A * C) =
        (4 / (4 + 35 * α ^ 2)) * branchThreeH2 α (c ^ 2) := by
      dsimp only [A, B, C, branchThreeH2]
      have hden1 : 12 + c ^ 2 ≠ 0 := by positivity
      have hden2 : 4 + 35 * α ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    have hsqrt : Real.sqrt (1 - B ^ 2 / (4 * A * C)) =
        (2 / Real.sqrt (4 + 35 * α ^ 2)) * Real.sqrt (branchThreeH2 α (c ^ 2)) := by
      rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num), sqrt_four_eq_two]
    have hlhs : (α ^ 2 / 24) * c * (4 - c ^ 2) *
        ((A + -C) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) =
        (α ^ 2 / 576) * (24 * c * (4 - c ^ 2) * (A + -C)) *
          Real.sqrt (1 - B ^ 2 / (4 * A * C)) := by ring
    rw [hlhs, hfac1, hsqrt]
    dsimp only [branchThreeF]
    ring
  · rw [habsA, habsB, habsC, habsAB]
    dsimp only [A, B, C, deltaPoly]; field_simp; ring

private lemma branch_transition_sqrt_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : c * (b - 4 * a) - a * b = 0) :
    (a + c) * Real.sqrt (1 + b ^ 2 / (4 * a * c)) = -a + b + c := by
  have hrel : b * (c - a) = 4 * a * c := by linarith
  have hca : 0 < c - a := by
    have hprod : 0 < b * (c - a) := by nlinarith
    nlinarith
  have hrhs : 0 ≤ -a + b + c := by linarith
  have hrad : 0 ≤ 1 + b ^ 2 / (4 * a * c) := by positivity
  have hlhs : 0 ≤ (a + c) * Real.sqrt (1 + b ^ 2 / (4 * a * c)) := by positivity
  have hsq : ((a + c) * Real.sqrt (1 + b ^ 2 / (4 * a * c))) ^ 2 = (-a + b + c) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad]
    have hdiff : 4 * a * c * ((a + c) ^ 2 * (1 + b ^ 2 / (4 * a * c)) - (-a + b + c) ^ 2) =
        (b * (c - a) - 4 * a * c) ^ 2 := by
      field_simp [ha.ne', hc.ne']
      ring
    have hzero : b * (c - a) - 4 * a * c = 0 := by linarith
    rw [hzero, zero_pow (by decide : 2 ≠ 0)] at hdiff
    have h0 := (mul_eq_zero.mp hdiff).resolve_left (by positivity)
    linarith
  nlinarith

private lemma branchThree_at_t2_eq_phiTwo {α t₂ : ℝ} (hα₀ : 0 < α)
    (ht₀ : 0 < t₂) (ht₄ : t₂ < 4) (hroot : deltaPoly α t₂ = 0) :
    α ^ 2 / (288 * Real.sqrt (4 + 35 * α ^ 2)) * branchThreeF α t₂ =
      (α ^ 2 / 576) * phiTwo α t₂ := by
  let c : ℝ := Real.sqrt t₂
  have hc₀ : 0 < c := Real.sqrt_pos.mpr ht₀
  have hcsq : c ^ 2 = t₂ := Real.sq_sqrt ht₀.le
  have hc₂ : c < 2 := by nlinarith
  have h4c : 0 < 4 - c ^ 2 := by linarith
  obtain ⟨hid_b2, hid_b3, hid_delta⟩ := cks_params_branch_identities hα₀ hc₀ hc₂
  let A := c ^ 3 * (4 + 35 * α ^ 2) / (24 * (4 - c ^ 2))
  let B := -(5 * α * c / 4)
  let C := -((12 + c ^ 2) / (8 * c))
  have hA : 0 < A := by positivity
  have hB : B < 0 := by dsimp only [B]; linarith [show 0 < 5 * α * c / 4 by positivity]
  have hC : C < 0 := by dsimp only [C]; linarith [show 0 < (12 + c ^ 2) / (8 * c) by positivity]
  have hdelta0 : (|C| * (|B| - 4 * |A|) - |A * B|) * (96 * (4 - c ^ 2)) = 0 := by
    rw [hid_delta, hcsq, hroot]
  have htrans : |C| * (|B| - 4 * |A|) - |A| * |B| = 0 := by
    rw [← abs_mul]
    exact (mul_eq_zero.mp hdelta0).resolve_right (by positivity)
  have hrad_eq : 1 - B ^ 2 / (4 * A * C) = 1 + |B| ^ 2 / (4 * |A| * |C|) := by
    rw [sq_abs, abs_of_pos hA, abs_of_neg hC]
    field_simp [hA.ne', hC.ne]
    ring
  have hval_eq : (|A| + |C|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) = -|A| + |B| + |C| := by
    rw [hrad_eq]
    exact branch_transition_sqrt_eq (abs_pos.mpr hA.ne') (abs_pos.mpr hB.ne) (abs_pos.mpr hC.ne)
      htrans
  have hc_eq :
      (α ^ 2 / 24) * c * (4 - c ^ 2) * ((|A| + |C|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) =
      (α ^ 2 / 24) * c * (4 - c ^ 2) * (-|A| + |B| + |C|) :=
    congrArg ((α ^ 2 / 24) * c * (4 - c ^ 2) * ·) hval_eq
  have hfinal : α ^ 2 / (288 * Real.sqrt (4 + 35 * α ^ 2)) * branchThreeF α (c ^ 2) =
      (α ^ 2 / 576) * phiTwo α (c ^ 2) :=
    hid_b3.symm.trans (hc_eq.trans hid_b2)
  rwa [hcsq] at hfinal

private lemma branchThree_at_four {α : ℝ} :
    α ^ 2 / (288 * Real.sqrt (4 + 35 * α ^ 2)) * branchThreeF α 4 =
      α ^ 2 / 36 * (4 + 35 * α ^ 2) := by
  have hpos : 0 < 4 + 35 * α ^ 2 := by positivity
  have hsqrt_ne : Real.sqrt (4 + 35 * α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hh1 : branchThreeH1 α 4 = 16 * (4 + 35 * α ^ 2) := by dsimp only [branchThreeH1]; ring
  have hh2 : branchThreeH2 α 4 = (4 + 35 * α ^ 2) / 4 := by dsimp only [branchThreeH2]; ring
  have hsqrt : Real.sqrt (branchThreeH2 α 4) = Real.sqrt (4 + 35 * α ^ 2) / 2 := by
    rw [hh2, Real.sqrt_div hpos.le, sqrt_four_eq_two]
  dsimp only [branchThreeF]
  rw [hh1, hsqrt]; field_simp [hsqrt_ne]; ring

private lemma interior_c_bound {α c : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hc₀ : 0 < c) (hc₂ : c < 2)
    {z w : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    (α ^ 2 / 576) * ‖lzHankelExpr α c z w‖ ≤
      max (midBound α) (α ^ 2 / 36 * (4 + 35 * α ^ 2)) := by
  have h4c : 0 < 4 - c ^ 2 := by nlinarith
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
  have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  let A : ℝ := c ^ 3 * (4 + 35 * α ^ 2) / (24 * (4 - c ^ 2))
  let B : ℝ := -(5 * α * c / 4)
  let C : ℝ := -((12 + c ^ 2) / (8 * c))
  have hquad_fac :
      ((4 + 35 * α ^ 2 : ℝ) : ℂ) * (c : ℂ) ^ 4 -
        30 * (α : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) ^ 2 * z -
        3 * ((4 - c ^ 2 : ℝ) : ℂ) * ((12 + c ^ 2 : ℝ) : ℂ) * z ^ 2 =
      ((24 * c * (4 - c ^ 2) : ℝ) : ℂ) * ((A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2) := by
    have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc₀.ne'
    have h4c_ne : 4 - (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h4c.ne'
    dsimp only [A, B, C]
    push_cast
    field_simp [hc_ne, h4c_ne]
    ring
  have htri : ‖lzHankelExpr α c z w‖ ≤ 24 * c * (4 - c ^ 2) * choiKimSugawaY A B C := by
    dsimp only [lzHankelExpr]
    calc ‖((4 + 35 * α ^ 2 : ℝ) : ℂ) * (c : ℂ) ^ 4 -
            30 * (α : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) ^ 2 * z -
            3 * ((4 - c ^ 2 : ℝ) : ℂ) * ((12 + c ^ 2 : ℝ) : ℂ) * z ^ 2 +
            24 * (c : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w‖
        ≤ ‖((24 * c * (4 - c ^ 2) : ℝ) : ℂ) * ((A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2)‖ +
            ‖24 * (c : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w‖ := by
          rw [← hquad_fac]
          exact norm_add_le _ _
      _ = 24 * c * (4 - c ^ 2) * ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ +
            24 * c * (4 - c ^ 2) * (1 - ‖z‖ ^ 2) * ‖w‖ := by
          have hw_term : 24 * (c : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w =
              ((24 * c * (4 - c ^ 2) * (1 - ‖z‖ ^ 2) : ℝ) : ℂ) * w := by push_cast; ring
          rw [hw_term, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      _ ≤ 24 * c * (4 - c ^ 2) *
            (‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) := by
          have hw_le : 24 * c * (4 - c ^ 2) * (1 - ‖z‖ ^ 2) * ‖w‖ ≤
              24 * c * (4 - c ^ 2) * (1 - ‖z‖ ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hw1 (by positivity)
          linarith
      _ ≤ 24 * c * (4 - c ^ 2) * choiKimSugawaY A B C :=
          mul_le_mul_of_nonneg_left (norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY A B C hz)
            (by positivity)
  have hscale_le : (α ^ 2 / 576) * ‖lzHankelExpr α c z w‖ ≤
      (α ^ 2 / 24) * c * (4 - c ^ 2) * choiKimSugawaY A B C := by
    have hm := mul_le_mul_of_nonneg_left htri (show 0 ≤ α ^ 2 / 576 by positivity)
    linarith
  have hA_pos : 0 < A := by positivity
  have hB_neg : B < 0 := by dsimp only [B]; linarith [show 0 < 5 * α * c / 4 by positivity]
  have hC_neg : C < 0 := by dsimp only [C]; linarith [show 0 < (12 + c ^ 2) / (8 * c) by positivity]
  have hAC : A * C < 0 := mul_neg_of_pos_of_neg hA_pos hC_neg
  have hC_gt_one : 1 < |C| := by
    rw [abs_of_neg hC_neg]
    dsimp only [C]
    rw [neg_neg, one_lt_div (by positivity)]
    have hfac : 12 + c ^ 2 - 8 * c = (2 - c) * (6 - c) := by ring
    nlinarith
  have hY_not1 : ¬ (-4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)) := by
    intro ⟨_, hBlt⟩
    linarith [abs_nonneg B]
  have hY_min : min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1)) ≤ B ^ 2 := by
    have hCsq : 1 < C ^ 2 := by rw [← sq_abs]; nlinarith
    have hzpow : C ^ (-2 : ℤ) < 1 := by
      change (C ^ (2 : ℕ))⁻¹ < 1
      exact inv_lt_one_of_one_lt₀ hCsq
    have hneg_term : -4 * A * C * (C ^ (-2 : ℤ) - 1) < 0 :=
      mul_neg_of_pos_of_neg (by nlinarith) (by linarith)
    exact (min_le_right _ _).trans (hneg_term.le.trans (sq_nonneg B))
  have hY_eq : choiKimSugawaY A B C = choiKimSugawaR A B C :=
    choiKimSugawaY_of_mul_neg_of_otherwise hAC hY_not1 hY_min
  have hR1_lt : |A * B| < |C| * (|B| + 4 * |A|) := by
    rw [abs_mul, abs_of_pos hA_pos, abs_of_neg hB_neg, abs_of_neg hC_neg]
    have hphi1_id :
        ((-C) * ((-B) + 4 * A) - A * (-B)) * (96 * (4 - c ^ 2)) =
        α * (720 - 35 * (c ^ 2) ^ 2) + 8 * (c ^ 2) ^ 2 +
          175 * α ^ 2 * (1 - α) * (c ^ 2) ^ 2 + 105 * α ^ 2 * c ^ 2 * (4 - c ^ 2) +
          12 * c ^ 2 * ((2 - 3 * α) ^ 2 + 4 + 2 * α + 26 * α ^ 2) := by
      dsimp only [A, B, C]; field_simp; ring
    have hc4 : (c ^ 2) ^ 2 < 16 := by nlinarith
    have h1 : 0 < α * (720 - 35 * (c ^ 2) ^ 2) := mul_pos hα₀ (by linarith)
    have h2 : 0 ≤ 175 * α ^ 2 * (1 - α) * (c ^ 2) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    have h3 : 0 < 8 * (c ^ 2) ^ 2 + 105 * α ^ 2 * c ^ 2 * (4 - c ^ 2) +
        12 * c ^ 2 * ((2 - 3 * α) ^ 2 + 4 + 2 * α + 26 * α ^ 2) := by positivity
    have hprod_pos : 0 < ((-C) * ((-B) + 4 * A) - A * (-B)) * (96 * (4 - c ^ 2)) := by linarith
    have hdiff_pos : 0 < (-C) * ((-B) + 4 * A) - A * (-B) :=
      pos_of_mul_pos_left hprod_pos (by positivity)
    linarith
  obtain ⟨hid_b2, hid_b3, hid_delta⟩ := cks_params_branch_identities hα₀ hc₀ hc₂
  rcases le_or_gt |A * B| (|C| * (|B| - 4 * |A|)) with hR2_le | hR2_gt
  · rw [hY_eq, choiKimSugawaR_of_le_second hAC hR2_le, hid_b2] at hscale_le
    exact hscale_le.trans ((mul_phiTwo_le_midBound hα₀ (sq_nonneg c)).trans (le_max_left _ _))
  · rw [hY_eq, choiKimSugawaR_of_otherwise hR1_lt hR2_gt, hid_b3] at hscale_le
    obtain ⟨t₂, ht₀, ht₄, hroot, hgt_root⟩ := exists_deltaPoly_root hα₀
    have hdelta_neg : deltaPoly α (c ^ 2) < 0 := by
      rw [← hid_delta]
      exact mul_neg_of_neg_of_pos (by linarith) (by positivity)
    have ht₂_lt : t₂ < c ^ 2 := hgt_root (c ^ 2) (sq_nonneg c) hdelta_neg
    have hF_le : branchThreeF α (c ^ 2) ≤ max (branchThreeF α t₂) (branchThreeF α 4) :=
      convexOn_le_max_Icc (convexOn_branchThreeF hα₀) ht₀.le ht₄ le_rfl
        ⟨ht₂_lt.le, by nlinarith⟩
    have hpref_pos : 0 ≤ α ^ 2 / (288 * Real.sqrt (4 + 35 * α ^ 2)) := by positivity
    have hmul_max :
        α ^ 2 / (288 * Real.sqrt (4 + 35 * α ^ 2)) * branchThreeF α (c ^ 2) ≤
        max (α ^ 2 / (288 * Real.sqrt (4 + 35 * α ^ 2)) * branchThreeF α t₂)
          (α ^ 2 / (288 * Real.sqrt (4 + 35 * α ^ 2)) * branchThreeF α 4) :=
      (mul_le_mul_of_nonneg_left hF_le hpref_pos).trans_eq (mul_max_of_nonneg _ _ hpref_pos)
    rw [branchThree_at_t2_eq_phiTwo hα₀ ht₀ ht₄ hroot, branchThree_at_four] at hmul_max
    exact hscale_le.trans (hmul_max.trans
      (max_le_max (mul_phiTwo_le_midBound hα₀ ht₀.le) le_rfl))

/-- **Sharp upper bound on the second inverse logarithmic Hankel determinant for
$\mathcal{S}^*_\alpha$.** For every $0 < \alpha \le 1$ and every
`f ∈ Complex.IsStronglyStarlikeOfOrder α`,
`‖invLogHankelDet f 2 1‖ ≤ stronglyStarlikeInvLogHankelBound α`. -/
theorem norm_invLogHankelDet_two_one_le_of_isStronglyStarlikeOfOrder
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : ℂ → ℂ} (hf : IsStronglyStarlikeOfOrder α f) :
    ‖invLogHankelDet f 2 1‖ ≤ stronglyStarlikeInvLogHankelBound α := by
  rw [← max_midBound_eq_stronglyStarlikeInvLogHankelBound hα₀ hα₁]
  obtain ⟨c, hc₀, hc₂, z, hz, w, hw, hrepr⟩ := exists_lz_repr_norm_invLogHankelDet hα₀ hα₁ hf
  rw [hrepr]
  rcases hc₀.eq_or_lt with rfl | hc_pos
  · have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hz_eq : lzHankelExpr α 0 z w = (-144 : ℂ) * z ^ 2 := by
      dsimp only [lzHankelExpr]; push_cast; ring
    have hsimp : (α ^ 2 / 576) * ‖lzHankelExpr α 0 z w‖ = (α ^ 2 / 4) * ‖z‖ ^ 2 := by
      rw [hz_eq, norm_mul, norm_pow, show ‖(-144 : ℂ)‖ = 144 by norm_num]; ring
    rw [hsimp]
    have hle1 : (α ^ 2 / 4) * ‖z‖ ^ 2 ≤ α ^ 2 / 4 := by
      have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      nlinarith [sq_nonneg α]
    exact (hle1.trans (quarter_mul_sq_le_midBound hα₀)).trans (le_max_left _ _)
  · rcases hc₂.eq_or_lt with rfl | hc_lt
    · have h2_eq : lzHankelExpr α 2 z w = ((16 * (4 + 35 * α ^ 2) : ℝ) : ℂ) := by
        dsimp only [lzHankelExpr]; push_cast; ring
      have hsimp : (α ^ 2 / 576) * ‖lzHankelExpr α 2 z w‖ = α ^ 2 / 36 * (4 + 35 * α ^ 2) := by
        rw [h2_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
      rw [hsimp]
      exact le_max_right _ _
    · exact interior_c_bound hα₀ hα₁ hc_pos hc_lt hz hw

private lemma exists_stronglyStarlike_realQuad_norm_eq {α τ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hτ : τ ∈ Set.Icc (-2 : ℝ) 2) :
    ∃ f : ℂ → ℂ, IsStronglyStarlikeOfOrder α f ∧
      ‖invLogHankelDet f 2 1‖ = |α ^ 2 / 576 * phiTwo α (τ ^ 2)| := by
  have hp := isNormalizedCaratheodory_caratheodoryRealQuad hτ
  obtain ⟨f, hf, heq⟩ := exists_isStronglyStarlikeOfOrder_eq_cpow hα₀ hα₁ hp
  refine ⟨f, hf, ?_⟩
  rw [invLogHankelDet_eq_caratheodoryHankelPoly hf.isNormalizedAnalytic
    (fun _ hz ↦ hf.dslope_ne_zero hz) hp heq,
    taylorCoeffZero_caratheodoryRealQuad_one,
    taylorCoeffZero_caratheodoryRealQuad_two,
    taylorCoeffZero_caratheodoryRealQuad_three]
  have hval : caratheodoryHankelPoly (α : ℂ) (-(τ : ℂ)) 2 (-(τ : ℂ)) =
      ((-(α ^ 2 / 576 * phiTwo α (τ ^ 2)) : ℝ) : ℂ) := by
    dsimp only [caratheodoryHankelPoly, phiTwo]; push_cast; ring
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_neg]

/-- **Sharpness of `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound` on
$\mathcal{S}^*_\alpha$.** For every $0 < \alpha \le 1$, there exists a strongly starlike function
`f ∈ Complex.IsStronglyStarlikeOfOrder α` attaining
`‖invLogHankelDet f 2 1‖ = stronglyStarlikeInvLogHankelBound α`. -/
theorem exists_isStronglyStarlikeOfOrder_norm_invLogHankelDet_two_one_eq
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ f : ℂ → ℂ, IsStronglyStarlikeOfOrder α f ∧
      ‖invLogHankelDet f 2 1‖ = stronglyStarlikeInvLogHankelBound α := by
  by_cases h5 : α < 1 / 5
  · rw [stronglyStarlikeInvLogHankelBound_of_lt_fifth h5]
    obtain ⟨f, hf, hnorm⟩ :=
      exists_stronglyStarlike_realQuad_norm_eq hα₀ hα₁ (τ := 0) ⟨by norm_num, by norm_num⟩
    refine ⟨f, hf, hnorm.trans ?_⟩
    have hval : α ^ 2 / 576 * phiTwo α (0 ^ 2) = α ^ 2 / 4 := by dsimp only [phiTwo]; ring
    rw [hval, abs_of_pos (by positivity)]
  · push Not at h5
    by_cases hle : α ≤ stronglyStarlikeThreshold
    · rw [stronglyStarlikeInvLogHankelBound_of_ge_fifth_of_le h5 hle]
      let s₀ : ℝ := 12 * (5 * α - 1) / (7 + 30 * α + 35 * α ^ 2)
      have hden : 0 < 7 + 30 * α + 35 * α ^ 2 := by positivity
      have hs₀_nonneg : 0 ≤ s₀ := div_nonneg (by linarith) hden.le
      have hs₀_le_four : s₀ ≤ 4 := by
        dsimp only [s₀]; rw [div_le_iff₀ hden]; nlinarith
      let τ : ℝ := Real.sqrt s₀
      have hsq : τ ^ 2 = s₀ := Real.sq_sqrt hs₀_nonneg
      have hτ_mem : τ ∈ Set.Icc (-2 : ℝ) 2 :=
        ⟨by linarith [Real.sqrt_nonneg s₀], by nlinarith⟩
      obtain ⟨f, hf, hnorm⟩ := exists_stronglyStarlike_realQuad_norm_eq hα₀ hα₁ hτ_mem
      refine ⟨f, hf, hnorm.trans ?_⟩
      have hid := phiTwo_complete_sq hα₀ s₀
      have hzero : s₀ - 12 * (5 * α - 1) / (7 + 30 * α + 35 * α ^ 2) = 0 := sub_self s₀
      rw [hzero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hid
      have hval : α ^ 2 / 576 * phiTwo α (τ ^ 2) =
          α ^ 2 * (2 + 5 * α + 15 * α ^ 2) / (7 + 30 * α + 35 * α ^ 2) := by
        rw [hsq]
        linarith
      rw [hval, abs_of_pos (by positivity)]
    · push Not at hle
      rw [stronglyStarlikeInvLogHankelBound_of_gt hle]
      have hp : IsNormalizedCaratheodory (caratheodoryExtremalOne 1) :=
        isNormalizedCaratheodory_caratheodoryExtremalOne (by simp)
      obtain ⟨f, hf, heq⟩ := exists_isStronglyStarlikeOfOrder_eq_cpow hα₀ hα₁ hp
      refine ⟨f, hf, ?_⟩
      rw [invLogHankelDet_eq_caratheodoryHankelPoly hf.isNormalizedAnalytic
        (fun _ hz ↦ hf.dslope_ne_zero hz) hp heq,
        taylorCoeffZero_caratheodoryExtremalOne_one,
        taylorCoeffZero_caratheodoryExtremalOne_two,
        taylorCoeffZero_caratheodoryExtremalOne_three]
      have hval : caratheodoryHankelPoly (α : ℂ) (2 * 1) (2 * 1 ^ 2) (2 * 1 ^ 3) =
          ((α ^ 2 / 36 * (4 + 35 * α ^ 2) : ℝ) : ℂ) := by
        dsimp only [caratheodoryHankelPoly]; push_cast; ring
      rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Extremal maximum of `‖invLogHankelDet · 2 1‖` over $\mathcal{S}^*_\alpha$.** For every
$0 < \alpha \le 1$, `Papers.arxiv_2309_11760.stronglyStarlikeInvLogHankelBound α` is the greatest
value of `‖invLogHankelDet f 2 1‖` as `f` ranges over `Complex.IsStronglyStarlikeOfOrder α`. -/
theorem isGreatest_norm_invLogHankelDet_two_one_stronglyStarlike
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    IsGreatest ((fun f : ℂ → ℂ ↦ ‖invLogHankelDet f 2 1‖) ''
      {f | IsStronglyStarlikeOfOrder α f})
      (stronglyStarlikeInvLogHankelBound α) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf, hnorm⟩ :=
      exists_isStronglyStarlikeOfOrder_norm_invLogHankelDet_two_one_eq hα₀ hα₁
    exact ⟨f, hf, hnorm⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact norm_invLogHankelDet_two_one_le_of_isStronglyStarlikeOfOrder hα₀ hα₁ hf

end StronglyStarlikeMainTheorem

/-! ### 4. Specialization at $\alpha = 1$: the starlike class $\mathcal{S}^*$ and Koebe extremal -/

section StarlikeCorollary

/-- **Sharp $13 / 12$ bound on $|H_{2,1}(F_{f^{-1}} / 2)|$ for starlike functions.** Every function
`f ∈ Complex.IsStarlikeOfOrder 0` satisfies `‖invLogHankelDet f 2 1‖ ≤ 13 / 12`. -/
theorem norm_invLogHankelDet_two_one_le_of_isStarlike {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder 0 f) :
    ‖invLogHankelDet f 2 1‖ ≤ 13 / 12 := by
  have hss : IsStronglyStarlikeOfOrder 1 f :=
    isStronglyStarlikeOfOrder_one_iff_isStarlikeOfOrder_zero.mpr hf
  have hle := norm_invLogHankelDet_two_one_le_of_isStronglyStarlikeOfOrder zero_lt_one le_rfl hss
  rwa [stronglyStarlikeInvLogHankelBound_one] at hle

/-- The Koebe function `Complex.ruscheweyhKernel 2` ($z \mapsto z / (1 - z)^2$) has second inverse
logarithmic Hankel determinant of modulus $13 / 12$. -/
theorem norm_invLogHankelDet_two_one_koebe :
    ‖invLogHankelDet (ruscheweyhKernel 2) 2 1‖ = 13 / 12 := by
  have hf : IsNormalizedAnalytic (ruscheweyhKernel 2) :=
    isNormalizedHolomorphicOn_ball_iff.mp (isNormalizedHolomorphicOn_ball_ruscheweyhKernel 2)
  have hpoc : ∀ n : ℕ, n ∈ ({2, 3} : Set ℕ) →
      taylorCoeffZero (ruscheweyhKernel 2) (n + 1) = (n : ℂ) + 1 := by
    rintro n (rfl | rfl) <;>
      · rw [taylorCoeffZero_ruscheweyhKernel_succ]
        simp only [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one, Nat.factorial]
        norm_num
  have hc2 : taylorCoeffZero (ruscheweyhKernel 2) 2 = 2 := by
    simp [Nat.factorial, ascPochhammer_one]
  rw [hf.invLogHankelDet_two_one_eq_taylorCoeffZero, hc2, hpoc 2 (by simp), hpoc 3 (by simp)]
  norm_num

/-- **Attainment of the $13 / 12$ bound on $\mathcal{S}^*$.** There exists a normalized starlike
function `f ∈ Complex.IsStarlikeOfOrder 0` with `‖invLogHankelDet f 2 1‖ = 13 / 12`. -/
theorem exists_isStarlike_norm_invLogHankelDet_two_one_eq :
    ∃ f : ℂ → ℂ, IsStarlikeOfOrder 0 f ∧ ‖invLogHankelDet f 2 1‖ = 13 / 12 := by
  refine ⟨ruscheweyhKernel 2, ?_, norm_invLogHankelDet_two_one_koebe⟩
  simpa using isStarlikeOfOrder_ruscheweyhKernel (α := 0) zero_lt_one

end StarlikeCorollary

end Papers.arxiv_2309_11760
