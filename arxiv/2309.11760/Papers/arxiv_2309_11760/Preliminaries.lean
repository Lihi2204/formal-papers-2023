module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Amal Shaji,
"Second Hankel Determinant for Logarithmic Inverse Coefficients of Strongly Convex and Strongly
Starlike Functions", arXiv:2309.11760 (v1), https://arxiv.org/abs/2309.11760. Original paper
copyright (c) 2023 Vasudevarao Allu, Amal Shaji, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel

import PaperLib.Analysis.UnivalentFunctions.LiberaZlotkiewicz
import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax
import PaperLib.Analysis.UnivalentFunctions.StronglyStarlike

/-!
# Preliminaries for Inverse Logarithmic Hankel Determinants (`arXiv:2309.11760v1`, Sections 1–2)

Formalizes the introductory identities, preliminary Carathéodory lemmas, and statement-discrepancy
counterexamples for Sections 1 and 2 of Vasudevarao Allu and Amal Shaji, *Second Hankel Determinant
for Logarithmic Inverse Coefficients of Strongly Convex and Strongly Starlike Functions*
(`arXiv:2309.11760v1`).

## Main declarations

- `Papers.arxiv_2309_11760.isSchlicht_koebe`,
  `Papers.arxiv_2309_11760.taylorCoeffZero_koebe_two`,
  `Papers.arxiv_2309_11760.invLogHankelDet_koebe_ne_printed_localInv_formula`,
  `Papers.arxiv_2309_11760.exists_isSchlicht_invLogHankelDet_ne_printed_localInv_formula`:
  univalence and second Taylor coefficient of the Koebe function `ruscheweyhKernel 2`, witnessing
  that the middle line of Equation (1.8) differs from $H_{2,1}(F_{f^{-1}} / 2)$ by $-2 / 3$.
- `Papers.arxiv_2309_11760.norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory`,
  `Papers.arxiv_2309_11760.norm_taylorCoeffZero_cayleyCaratheodoryKernel_eq_two`,
  `Papers.arxiv_2309_11760.isGreatest_norm_taylorCoeffZero_caratheodory`: Carathéodory's sharp
  coefficient bound $|c_n| \le 2$ for $n \ge 1$ on $\mathcal{P}$ and attainment by
  $p(z) = (1 + z) / (1 - z)$.
- `Papers.arxiv_2309_11760.not_forall_liberaZlotkiewicz_openBall`,
  `Papers.arxiv_2309_11760.not_forall_liberaZlotkiewicz_linear_term`: counterexamples in
  $\mathcal{P}$ with $c_1 \ge 0$ to the open-disc quantifier and to the linear-in-$z$ / unbound-$x$
  third-order term in the compiled statement of Lemma 2.2.
- `Papers.arxiv_2309_11760.choiKimSugawa_printed_first_branch_counterexample`,
  `Papers.arxiv_2309_11760.not_forall_choiKimSugawa_printed_first_branch`: evaluation at
  $(A, B, C) = (-2, 3, 1/4)$ witnessing that the maximum $Y(A, B, C)$ over $\overline{\mathbb{D}}$
  equals $19 / 4$ rather than the printed first-branch value $|A| + |B| + |C| = 21 / 4$ of
  $R(A, B, C)$ in Lemma 2.3.

## Source correspondence

In `arXiv:2309.11760v1`, Sections 1 and 2:

- Section 1 displays Equations (1.3), (1.5), (1.7), (1.8), (1.9), (1.10), and (1.11): the exact
  coefficient and rotational identities are provided by
  `Complex.IsNormalizedAnalytic.logCoeff_one_eq_taylorCoeffZero`,
  `Complex.IsNormalizedAnalytic.logCoeff_two_eq_taylorCoeffZero`,
  `Complex.IsNormalizedAnalytic.logCoeff_three`,
  `Complex.IsNormalizedAnalytic.taylorCoeffZero_localInv_two`,
  `Complex.IsNormalizedAnalytic.taylorCoeffZero_localInv_three`,
  `Complex.IsNormalizedAnalytic.taylorCoeffZero_localInv_four`,
  `Complex.IsNormalizedAnalytic.invLogCoeff_one_eq_taylorCoeffZero`,
  `Complex.IsNormalizedAnalytic.invLogCoeff_two_eq_taylorCoeffZero`,
  `Complex.IsNormalizedAnalytic.invLogCoeff_three`,
  `Complex.invLogHankelDet_two_one`,
  `Complex.IsNormalizedAnalytic.invLogHankelDet_two_one_eq_localInv`,
  `Complex.IsNormalizedAnalytic.invLogHankelDet_two_one_eq_taylorCoeffZero`,
  `Complex.IsNormalizedAnalytic.invLogHankelDet_rotateNormalized_two_one`,
  `Complex.IsStronglyConvexOfOrder`, and `Complex.IsStronglyStarlikeOfOrder`, while the discrepancy
  in the middle line of Equation (1.8) is witnessed by
  `Papers.arxiv_2309_11760.isSchlicht_koebe`,
  `Papers.arxiv_2309_11760.taylorCoeffZero_koebe_two`,
  `Papers.arxiv_2309_11760.invLogHankelDet_koebe_ne_printed_localInv_formula`, and
  `Papers.arxiv_2309_11760.exists_isSchlicht_invLogHankelDet_ne_printed_localInv_formula`.
- Section 2, Lemma 2.1:
  `Papers.arxiv_2309_11760.norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory`,
  `Papers.arxiv_2309_11760.norm_taylorCoeffZero_cayleyCaratheodoryKernel_eq_two`, and
  `Papers.arxiv_2309_11760.isGreatest_norm_taylorCoeffZero_caratheodory`.
- Section 2, Lemma 2.2: the repaired closed-disc parameterization is
  `Complex.IsNormalizedCaratheodory.exists_liberaZlotkiewicz_of_real_nonneg`, and the compiled
  statement discrepancies are witnessed by
  `Papers.arxiv_2309_11760.not_forall_liberaZlotkiewicz_openBall` and
  `Papers.arxiv_2309_11760.not_forall_liberaZlotkiewicz_linear_term`.
- Section 2, Lemma 2.3: the repaired closed-disc quadratic maximum is
  `Complex.isGreatest_norm_quad_closedBall` / `Complex.sSup_norm_quad_closedBall`, and the compiled
  first-branch discrepancy in $R(A, B, C)$ is witnessed by
  `Papers.arxiv_2309_11760.choiKimSugawa_printed_first_branch_counterexample` and
  `Papers.arxiv_2309_11760.not_forall_choiKimSugawa_printed_first_branch`.

## Formalization notes

In `arXiv:2309.11760v1`, Sections 1 and 2 contain the following statement discrepancies:

1. **Section 1, Equation (1.8) (middle line):** The intermediate expression in terms of the
   local-inverse Taylor coefficients prints $\frac{1}{4}(A_2 A_4 - A_3^2 + \frac{1}{4} A_2^4)$
   instead of $\frac{1}{4}(A_2 A_4 - A_3^2 + \frac{1}{12} A_2^4)$
   (`Complex.IsNormalizedAnalytic.invLogHankelDet_two_one_eq_localInv`). For the Koebe function
   $k(z) = z / (1 - z)^2 \in \mathcal{S}$, the two expressions differ by $-2 / 3 \ne 0$
   (`Papers.arxiv_2309_11760.invLogHankelDet_koebe_ne_printed_localInv_formula`). Both the first
   line $\Gamma_1 \Gamma_3 - \Gamma_2^2$ and the third line
   $\frac{1}{48}(13 a_2^4 - 12 a_2^2 a_3 - 12 a_3^2 + 12 a_2 a_4)$ of Equation (1.8) are exact.
2. **Section 2, Lemma 2.2:** The statement quantifies over the open unit disc $z, w \in \mathbb{D}$
   rather than the closed unit disc $z, w \in \overline{\mathbb{D}}$, writes $-c_1 (4 - c_1^2) z$
   instead of $-c_1 (4 - c_1^2) z^2$ in the formula for $4 c_3$, and writes $(1 - |x|^2)$ with an
   unbound variable $x$ instead of $(1 - |z|^2)$. Both discrepancies are refuted on members of
   $\mathcal{P}$ with $c_1 \ge 0$ by
   `Papers.arxiv_2309_11760.not_forall_liberaZlotkiewicz_openBall` and
   `Papers.arxiv_2309_11760.not_forall_liberaZlotkiewicz_linear_term`; the repaired closed-disc
   parameterization is `Complex.IsNormalizedCaratheodory.exists_liberaZlotkiewicz_of_real_nonneg`.
3. **Section 2, Lemma 2.3 (case (ii)):** In the first branch $|C|(|B| + 4|A|) \le |AB|$ of
   $R(A, B, C)$, the formula prints $|A| + |B| + |C|$ rather than $|A| + |B| - |C|$. At
   $(A, B, C) = (-2, 3, 1 / 4)$, the maximum over $\overline{\mathbb{D}}$ equals $19 / 4$, whereas
   $|A| + |B| + |C| = 21 / 4$
   (`Papers.arxiv_2309_11760.choiKimSugawa_printed_first_branch_counterexample`); the repaired
   formula is `Complex.sSup_norm_quad_closedBall`.
-/

public section

open Complex Metric Set

namespace Papers.arxiv_2309_11760

/-! ### 1. Koebe schlicht witness and the inverse-coefficient Hankel formula discrepancy -/

section KoebeAndHankel

/-- The Koebe function `ruscheweyhKernel 2` ($k(z) = z (1 - z)^{-2}$) belongs to the normalized
schlicht class `Complex.IsSchlicht`. -/
theorem isSchlicht_koebe : IsSchlicht (ruscheweyhKernel 2) := by
  have hstar : IsStarlikeOfOrder 0 (ruscheweyhKernel 2) := by
    simpa using isStarlikeOfOrder_ruscheweyhKernel (α := 0) zero_lt_one
  exact (isStronglyStarlikeOfOrder_one_iff_isStarlikeOfOrder_zero.mpr hstar).isSchlicht le_rfl

/-- The second origin Taylor coefficient of the Koebe function `ruscheweyhKernel 2` equals `2`. -/
theorem taylorCoeffZero_koebe_two : taylorCoeffZero (ruscheweyhKernel 2) 2 = 2 := by
  have h := taylorCoeffZero_ruscheweyhKernel_succ 2 1
  simp only [Nat.reduceAdd, ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one,
    Nat.cast_one, div_one, ofReal_ofNat] at h
  exact h

/-- For the Koebe function `ruscheweyhKernel 2` and any local holomorphic inverse `g` at `0`,
the second inverse logarithmic Hankel determinant `invLogHankelDet (ruscheweyhKernel 2) 2 1`
is distinct from `(1 / 4) * (A₂ * A₄ - A₃ ^ 2 + (1 / 4) * A₂ ^ 4)`. -/
theorem invLogHankelDet_koebe_ne_printed_localInv_formula {g : ℂ → ℂ}
    (hg : IsLocalInverseAtZero (ruscheweyhKernel 2) g) :
    invLogHankelDet (ruscheweyhKernel 2) 2 1 ≠
      (1 / 4 : ℂ) * (taylorCoeffZero g 2 * taylorCoeffZero g 4 - (taylorCoeffZero g 3) ^ 2 +
        (1 / 4 : ℂ) * (taylorCoeffZero g 2) ^ 4) := by
  have hf : IsNormalizedAnalytic (ruscheweyhKernel 2) := isSchlicht_koebe.isNormalizedAnalytic
  have hg2 : taylorCoeffZero g 2 = -2 := by
    rw [hf.taylorCoeffZero_localInv_two hg, taylorCoeffZero_koebe_two]
  intro heq
  rw [hf.invLogHankelDet_two_one_eq_localInv hg, hg2] at heq
  have hcontra : (-(2 / 3) : ℂ) = 0 := by linear_combination heq
  norm_num at hcontra

/-- There exists a function `f ∈ Complex.IsSchlicht` (specifically the Koebe function) such that
for every local holomorphic inverse `g` of `f` at `0`, `invLogHankelDet f 2 1` differs from
`(1 / 4) * (A₂ * A₄ - A₃ ^ 2 + (1 / 4) * A₂ ^ 4)`. -/
theorem exists_isSchlicht_invLogHankelDet_ne_printed_localInv_formula :
    ∃ f : ℂ → ℂ, IsSchlicht f ∧
      ∀ g : ℂ → ℂ, IsLocalInverseAtZero f g →
        invLogHankelDet f 2 1 ≠
          (1 / 4 : ℂ) * (taylorCoeffZero g 2 * taylorCoeffZero g 4 -
            (taylorCoeffZero g 3) ^ 2 + (1 / 4 : ℂ) * (taylorCoeffZero g 2) ^ 4) :=
  ⟨ruscheweyhKernel 2, isSchlicht_koebe, fun _ hg ↦
    invLogHankelDet_koebe_ne_printed_localInv_formula hg⟩

end KoebeAndHankel

/-! ### 2. Carathéodory's sharp coefficient inequality in `taylorCoeffZero` form -/

section CaratheodoryBound

/-- **Carathéodory's coefficient inequality.** Every normalized Carathéodory function `p`
satisfies `‖taylorCoeffZero p n‖ ≤ 2` for every `n ≥ 1`. -/
theorem norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero p n‖ ≤ 2 := by
  rw [taylorCoeffZero_def]
  exact hp.norm_iteratedDeriv_zero_div_factorial_le hn

/-- For every `n ≥ 1`, the `n`-th origin Taylor coefficient of `Complex.cayleyCaratheodoryKernel`
($p_0(z) = (1 + z) / (1 - z)$) has norm `2`. -/
theorem norm_taylorCoeffZero_cayleyCaratheodoryKernel_eq_two {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero cayleyCaratheodoryKernel n‖ = 2 := by
  rw [taylorCoeffZero_def]
  exact norm_iteratedDeriv_cayleyCaratheodoryKernel_zero_div_factorial hn

/-- **Sharpness of Carathéodory's coefficient inequality.** For every `n ≥ 1`, `2` is the greatest
value of `p ↦ ‖taylorCoeffZero p n‖` over the normalized Carathéodory class
`{p | IsNormalizedCaratheodory p}`, attained by `Complex.cayleyCaratheodoryKernel`. -/
theorem isGreatest_norm_taylorCoeffZero_caratheodory {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest ((fun p : ℂ → ℂ ↦ ‖taylorCoeffZero p n‖) '' {p | IsNormalizedCaratheodory p}) 2 := by
  refine ⟨⟨cayleyCaratheodoryKernel, isNormalizedCaratheodory_cayleyCaratheodoryKernel,
    norm_taylorCoeffZero_cayleyCaratheodoryKernel_eq_two hn⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory hp hn

end CaratheodoryBound

/-! ### 3. Counterexamples to the open-disc and linear-term Libera–Złotkiewicz formulas -/

section LiberaZlotkiewiczCounterexamples

/-- There exists a normalized Carathéodory function `p` (namely
`caratheodoryRealQuad 0`, i.e. $p(z) = (1 + z^2) / (1 - z^2)$) with nonnegative real first
coefficient `c₁ = 0` for which `2 * c₂ = c₁ ^ 2 + (4 - c₁ ^ 2) * z` admits no solution `z` in the
open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem not_forall_liberaZlotkiewicz_openBall :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      ∃ c : ℝ, 0 ≤ c ∧ taylorCoeffZero p 1 = (c : ℂ) ∧
        ¬ ∃ z ∈ Metric.ball (0 : ℂ) 1,
          2 * taylorCoeffZero p 2 = (c : ℂ) ^ 2 + ((4 - c ^ 2 : ℝ) : ℂ) * z := by
  refine ⟨caratheodoryRealQuad 0,
    isNormalizedCaratheodory_caratheodoryRealQuad ⟨by norm_num, by norm_num⟩,
    0, le_rfl, ?_, ?_⟩
  · rw [taylorCoeffZero_caratheodoryRealQuad_one]
    simp
  · rintro ⟨z, hz, heq⟩
    rw [taylorCoeffZero_caratheodoryRealQuad_two] at heq
    push_cast at heq
    have hz1 : z = 1 := by linear_combination -heq / 4
    have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [hz1, norm_one] at hlt
    exact lt_irrefl 1 hlt

/-- There exists a normalized Carathéodory function `p` with nonnegative real first coefficient
`c₁ = 9 / 5` whose second coefficient is parameterized by an interior parameter
`z = -99 / 100 ∈ Metric.ball (0 : ℂ) 1`, yet for every `z, x, w ∈ Metric.closedBall (0 : ℂ) 1`
satisfying `2 * c₂ = c₁ ^ 2 + (4 - c₁ ^ 2) * z`, the linear-in-`z` third-order identity
`4 * c₃ = c₁ ^ 3 + 2 * (4 - c₁ ^ 2) * c₁ * z - c₁ * (4 - c₁ ^ 2) * z +`
`2 * (4 - c₁ ^ 2) * (1 - ‖x‖ ^ 2) * w` fails. -/
theorem not_forall_liberaZlotkiewicz_linear_term :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      ∃ c : ℝ, 0 ≤ c ∧ taylorCoeffZero p 1 = (c : ℂ) ∧
        (∃ z ∈ Metric.ball (0 : ℂ) 1,
          2 * taylorCoeffZero p 2 = (c : ℂ) ^ 2 + ((4 - c ^ 2 : ℝ) : ℂ) * z) ∧
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
          2 * taylorCoeffZero p 2 = (c : ℂ) ^ 2 + ((4 - c ^ 2 : ℝ) : ℂ) * z →
          ∀ x ∈ Metric.closedBall (0 : ℂ) 1, ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
            4 * taylorCoeffZero p 3 ≠
              (c : ℂ) ^ 3 + 2 * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * z -
                (c : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * z +
                2 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * w := by
  let t₁ : ℂ := 9 / 10
  let t₂ : ℂ := -99 / 100
  let p : ℂ → ℂ := caratheodoryExtremalTwo t₁ t₂
  have ht₁_norm : ‖t₁‖ = 9 / 10 := by
    dsimp [t₁]
    norm_num
  have ht₂_norm : ‖t₂‖ = 99 / 100 := by
    dsimp [t₂]
    norm_num
  have hp : IsNormalizedCaratheodory p :=
    isNormalizedCaratheodory_caratheodoryExtremalTwo
      (by rw [ht₁_norm]; norm_num) (by rw [ht₂_norm]; norm_num)
  have hp1 : taylorCoeffZero p 1 = ((9 / 5 : ℝ) : ℂ) := by
    rw [taylorCoeffZero_caratheodoryExtremalTwo_one]
    dsimp [t₁]
    push_cast
    ring
  have hp2 : 2 * taylorCoeffZero p 2 =
      ((9 / 5 : ℝ) : ℂ) ^ 2 + ((4 - (9 / 5 : ℝ) ^ 2 : ℝ) : ℂ) * t₂ := by
    rw [taylorCoeffZero_caratheodoryExtremalTwo_two, ht₁_norm]
    dsimp [t₁, t₂]
    push_cast
    ring
  have hp3 : 4 * taylorCoeffZero p 3 =
      ((9 / 5 : ℝ) : ℂ) ^ 3 + 2 * ((4 - (9 / 5 : ℝ) ^ 2 : ℝ) : ℂ) * ((9 / 5 : ℝ) : ℂ) * t₂ -
        ((9 / 5 : ℝ) : ℂ) * ((4 - (9 / 5 : ℝ) ^ 2 : ℝ) : ℂ) * t₂ ^ 2 := by
    have hconj : starRingEnd ℂ t₁ = 9 / 10 := by
      dsimp [t₁]
      rw [map_div₀, map_ofNat, map_ofNat]
    rw [taylorCoeffZero_caratheodoryExtremalTwo_three, ht₁_norm, hconj]
    dsimp [t₁, t₂]
    push_cast
    ring
  refine ⟨p, hp, 9 / 5, by norm_num, hp1,
    ⟨t₂, mem_ball_zero_iff.mpr (by rw [ht₂_norm]; norm_num), hp2⟩, ?_⟩
  intro z _ hz_eq x hx w hw h3_eq
  have hz_val : z = t₂ := by
    have hcomb : ((4 - (9 / 5 : ℝ) ^ 2 : ℝ) : ℂ) * (z - t₂) = 0 := by
      linear_combination hp2 - hz_eq
    have hc4 : ((4 - (9 / 5 : ℝ) ^ 2 : ℝ) : ℂ) = 19 / 25 := by norm_num
    rw [hc4] at hcomb
    linear_combination (25 / 19 : ℂ) * hcomb
  rw [hp3, hz_val] at h3_eq
  have hdiff : ((9 / 5 : ℝ) : ℂ) * ((4 - (9 / 5 : ℝ) ^ 2 : ℝ) : ℂ) * (t₂ - t₂ ^ 2) =
      2 * ((4 - (9 / 5 : ℝ) ^ 2 : ℝ) : ℂ) * (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * w) := by
    linear_combination h3_eq
  have hc_eval : ((9 / 5 : ℝ) : ℂ) * ((4 - (9 / 5 : ℝ) ^ 2 : ℝ) : ℂ) * (t₂ - t₂ ^ 2) =
      2 * ((4 - (9 / 5 : ℝ) ^ 2 : ℝ) : ℂ) * (-177309 / 100000 : ℂ) := by
    dsimp [t₂]
    push_cast
    ring
  have hc4 : ((4 - (9 / 5 : ℝ) ^ 2 : ℝ) : ℂ) = 19 / 25 := by norm_num
  rw [hc_eval, hc4] at hdiff
  have hprod : ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * w = (-177309 / 100000 : ℂ) := by
    linear_combination -(25 / 38 : ℂ) * hdiff
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
  have h1x_nonneg : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h1x_le : 1 - ‖x‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖x‖]
  have hnorm_le : ‖((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * w‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1x_nonneg]
    nlinarith [norm_nonneg w]
  have hnorm_eq : ‖((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * w‖ = 177309 / 100000 := by
    rw [hprod]
    norm_num
  linarith

end LiberaZlotkiewiczCounterexamples

/-! ### 4. Counterexample to the printed first branch of `R(A, B, C)` in Choi–Kim–Sugawa -/

section ChoiKimSugawaCounterexample

/-- At `(A, B, C) = (-2, 3, 1 / 4)`, `A * C < 0`, both interior branch conditions fail so that
`(A, B, C)` enters the boundary regime `R(A, B, C)` in its first branch
`|C| * (|B| + 4 * |A|) ≤ |A * B|`, and the supremum of `|A + B z + C z²| + 1 - |z|²` over the
closed unit disc equals `19 / 4` (`|A| + |B| - |C|`) rather than `|A| + |B| + |C| = 21 / 4`. -/
theorem choiKimSugawa_printed_first_branch_counterexample :
    (-2 : ℝ) * (1 / 4) < 0 ∧
      ¬ (-4 * (-2 : ℝ) * (1 / 4) * ((1 / 4 : ℝ) ^ (-2 : ℤ) - 1) ≤ (3 : ℝ) ^ 2 ∧
        |(3 : ℝ)| < 2 * (1 - |(1 / 4 : ℝ)|)) ∧
      ¬ ((3 : ℝ) ^ 2 <
        min (4 * (1 + |(1 / 4 : ℝ)|) ^ 2)
          (-4 * (-2 : ℝ) * (1 / 4) * ((1 / 4 : ℝ) ^ (-2 : ℤ) - 1))) ∧
      |(1 / 4 : ℝ)| * (|(3 : ℝ)| + 4 * |(-2 : ℝ)|) ≤ |(-2 : ℝ) * 3| ∧
      sSup
        ((fun z : ℂ ↦
          ‖((-2 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * z + ((1 / 4 : ℝ) : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
          Metric.closedBall (0 : ℂ) 1) = 19 / 4 ∧
      sSup
        ((fun z : ℂ ↦
          ‖((-2 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * z + ((1 / 4 : ℝ) : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
          Metric.closedBall (0 : ℂ) 1) ≠
        |(-2 : ℝ)| + |(3 : ℝ)| + |(1 / 4 : ℝ)| := by
  have hsup :
      sSup
        ((fun z : ℂ ↦
          ‖((-2 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * z + ((1 / 4 : ℝ) : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
          Metric.closedBall (0 : ℂ) 1) = 19 / 4 := by
    rw [sSup_norm_quad_closedBall, choiKimSugawaY_benchmark_neg]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hsup, ?_⟩
  rw [hsup]
  norm_num

/-- Existential formulation of
`Papers.arxiv_2309_11760.choiKimSugawa_printed_first_branch_counterexample`: there exist real
parameters `A, B, C` in the first branch of `R(A, B, C)` (`A * C < 0`, both interior conditions
false, and `|C| * (|B| + 4 * |A|) ≤ |A * B|`) for which the closed-disc quadratic maximum differs
from `|A| + |B| + |C|`. -/
theorem not_forall_choiKimSugawa_printed_first_branch :
    ∃ A B C : ℝ,
      A * C < 0 ∧
      ¬ (-4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)) ∧
      ¬ (B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1))) ∧
      |C| * (|B| + 4 * |A|) ≤ |A * B| ∧
      sSup
        ((fun z : ℂ ↦ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
          Metric.closedBall (0 : ℂ) 1) ≠
        |A| + |B| + |C| := by
  obtain ⟨h1, h2, h3, h4, _, h6⟩ := choiKimSugawa_printed_first_branch_counterexample
  exact ⟨-2, 3, 1 / 4, h1, h2, h3, h4, h6⟩

end ChoiKimSugawaCounterexample

end Papers.arxiv_2309_11760
end
