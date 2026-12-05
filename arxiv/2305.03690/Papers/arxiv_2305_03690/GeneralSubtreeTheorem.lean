module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Counting subtrees of the
   branching process tree by the number of leaves", arXiv:2305.03690v1,
   https://arxiv.org/abs/2305.03690. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03690.SecondMoment
public import Papers.arxiv_2305_03690.SubtreeSecondMoment

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2305_03690.SubtreeGenerating

/-!
# General Critical Offspring Distribution Limit Theorem (Theorem 2)

Formalizes the Section 4 conditional second-moment and variance estimates `\eqref{12}` and
`\eqref{13}` for the total vertex count $V$, the Cauchy–Schwarz concentration bound for
$\mathbb{P}(\mathcal{L} = t \mid L = \ell)$, the repaired explicit approximation `\eqref{14}`, and
both parts of **Theorem 2** for general critical finite-variance Galton–Watson
trees in Boris Pittel, "Counting subtrees of the branching process tree by the number of leaves"
(`arXiv:2305.03690v1`).

## Main declarations

- `Papers.arxiv_2305_03690.exists_bound_condExp_vertexCount_sq_sub` (`\eqref{12}`)
- `Papers.arxiv_2305_03690.exists_bound_condVar_vertexCount` (`\eqref{13}`)
- `Papers.arxiv_2305_03690.exists_bound_condSubtreeLeafProb_sub_ratio`
- `Papers.arxiv_2305_03690.exists_bound_condSubtreeLeafProb_sub_explicit` (`\eqref{14}`, sharp)
- `Papers.arxiv_2305_03690.theorem2_part1`,
  `Papers.arxiv_2305_03690.theorem2_part1_aperiodic`,
  `Papers.arxiv_2305_03690.theorem2_part1_tight`,
  `Papers.arxiv_2305_03690.theorem2_part1_tight_aperiodic` (Theorem 2(i), sharp)
- `Papers.arxiv_2305_03690.condSubtreeLeafTailProb`,
  `Papers.arxiv_2305_03690.theorem2_part2`,
  `Papers.arxiv_2305_03690.theorem2_part2_aperiodic` (Theorem 2(ii), sharp)

## Source correspondence

- `main.tex`: Theorem 2 (`\label{thm2}`, lines 135–145) and
  Section 4 (`\eqref{12}`–`\eqref{14}`, lines 309–365).

## Formalization notes

- Because $f(t, t) = \mathbb{P}(L = t) / (1 - p_1)$ rather than $\mathbb{P}(L = t)$ in Section 2,
  the prefactor $(1 - p_1)$ cancels in Lemma 1 and `\eqref{14}`. Consequently, for every critical
  finite-variance offspring law with $p_0 > 0$, $\lim_{\ell \to \infty} \mathbb{P}(\mathcal{L} = t
  \mid L = \ell) = \mathbb{P}(L = t)$ (Theorem 2(i)) and
  $\mathbb{P}(\mathcal{L} > \lfloor \ell^{1/2} / \log^2 \ell \rfloor \mid L = \ell) =
  O(\ell^{-1/4} \log \ell)$ (Theorem 2(ii)), with no limiting deficit $p_1$ when $p_1 > 0$.
-/

public section

namespace Papers.arxiv_2305_03690

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Conditional Second Moment and Variance of $V$ (`\eqref{12}`, `\eqref{13}`) -/

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma rpow_one_fourth_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_one_fourth_pow_six {x : ℝ} (hx : 0 < x) :
    (x ^ (1 / 4 : ℝ)) ^ 6 = x ^ (3 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num

private lemma integrableOn_vertexCount_and_sq_of_pos (μ : Measure ℕ)
    {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ)
    (hpos : 0 < ∫ T in {T : OrderedTree | T.leafCount = ℓ},
      ((T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1)) ∂terminalTreeLaw μ) :
    IntegrableOn (fun T : OrderedTree ↦ (T.vertexCount : ℝ))
      {T : OrderedTree | T.leafCount = ℓ} (terminalTreeLaw μ) ∧
    IntegrableOn (fun T : OrderedTree ↦ (T.vertexCount : ℝ) ^ 2)
      {T : OrderedTree | T.leafCount = ℓ} (terminalTreeLaw μ) := by
  have hint_fac : IntegrableOn (fun T : OrderedTree ↦
      (T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1))
      {T : OrderedTree | T.leafCount = ℓ} (terminalTreeLaw μ) :=
    Integrable.of_integral_ne_zero hpos.ne'
  have hint_v : IntegrableOn (fun T : OrderedTree ↦ (T.vertexCount : ℝ))
      {T : OrderedTree | T.leafCount = ℓ} (terminalTreeLaw μ) := by
    refine hint_fac.mono' .of_discrete (ae_restrict_of_forall_mem .of_discrete fun T hT ↦ ?_)
    have hV2 : (2 : ℝ) ≤ (T.vertexCount : ℝ) := by
      have hL : T.leafCount = ℓ := hT
      have := T.leafCount_le_vertexCount; exact_mod_cast (by omega : 2 ≤ T.vertexCount)
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith
  have hint_sq : IntegrableOn (fun T : OrderedTree ↦ (T.vertexCount : ℝ) ^ 2)
      {T : OrderedTree | T.leafCount = ℓ} (terminalTreeLaw μ) := by
    have heq : (fun T : OrderedTree ↦ (T.vertexCount : ℝ) ^ 2) =
        fun T ↦ (T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1) + (T.vertexCount : ℝ) := by
      ext T; ring
    rw [heq]; exact hint_fac.add hint_v
  exact ⟨hint_v, hint_sq⟩

private lemma exists_large_q_vertexCount_integrable (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
      2 ≤ ℓ ∧ 0 < leafProb μ ℓ ∧
      IntegrableOn (fun T : OrderedTree ↦ (T.vertexCount : ℝ))
        {T : OrderedTree | T.leafCount = ℓ} (terminalTreeLaw μ) ∧
      IntegrableOn (fun T : OrderedTree ↦ (T.vertexCount : ℝ) ^ 2)
        {T : OrderedTree | T.leafCount = ℓ} (terminalTreeLaw μ) := by
  have hprob := isProbabilityMeasure_auxWalkMeasure μ hp0
  have hd_pos : 0 < walkPeriod (auxWalkMeasure μ) :=
    walkPeriod_pos (integral_auxWalkMeasure_eq_one μ hp0)
  obtain ⟨c₀, hc₀, C₀, hC₀, q₁, hup, hlo⟩ := exists_leafProb_bounds μ hp0 h2
  obtain ⟨C₁, hC₁, hsh1⟩ := exists_bound_convolutionPower_shift μ hp0 h2 1
  obtain ⟨C₂, hC₂, hsh2⟩ := exists_bound_convolutionPower_shift μ hp0 h2 2
  let p₀ := offspringProb μ 0
  let M₀ : ℝ := (2 * C₂ + 4 * p₀ * (C₀ + C₁)) / c₀
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt (M₀ ^ 2 + 2)
  refine ⟨max (max q₁ Q₀) 1, fun q hq ↦ ?_⟩
  dsimp only; let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
  have hq1 : q₁ ≤ q := ((le_max_left q₁ Q₀).trans (le_max_left _ 1)).trans hq
  have hqQ : Q₀ ≤ q := ((le_max_right q₁ Q₀).trans (le_max_left _ 1)).trans hq
  have hq_ge1 : 1 ≤ q := (le_max_right _ 1).trans hq
  have hℓ2 : 2 ≤ ℓ := by dsimp [ℓ]; nlinarith
  have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hℓ_rpos
  have hleaf_lo : c₀ / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) ≤ leafProb μ ℓ := by
    simpa only [ℓ, rpow_three_halves_eq_mul_sqrt hℓ_rpos] using hlo q hq1
  have hleaf_up : leafProb μ ℓ ≤ C₀ / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) := by
    simpa only [rpow_three_halves_eq_mul_sqrt hℓ_rpos] using hup ℓ (by omega)
  have hleaf_pos : 0 < leafProb μ ℓ := lt_of_lt_of_le (by positivity) hleaf_lo
  let w₀ := ((auxWalkMeasure μ).convolutionPower ℓ).real {ℓ - 1}
  let w₁ := ((auxWalkMeasure μ).convolutionPower (ℓ + 1)).real {ℓ - 1}
  let w₂ := ((auxWalkMeasure μ).convolutionPower (ℓ + 2)).real {ℓ - 1}
  have hw₀_eq : w₀ = (ℓ : ℝ) * leafProb μ ℓ := by
    rw [leafProb_eq_div_convolutionPower μ hp0 (by omega : 1 ≤ ℓ)]
    dsimp [w₀]; field_simp [hℓ_rpos.ne']
  have hw₀_up : w₀ ≤ C₀ := by
    rw [hw₀_eq]
    have hge1 : (1 : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ ℓ))
    exact (mul_le_mul_of_nonneg_left hleaf_up hℓ_rpos.le).trans ((by
      field_simp [hℓ_rpos.ne', hsqrt_pos.ne'] :
      (ℓ : ℝ) * (C₀ / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ))) = C₀ / Real.sqrt (ℓ : ℝ)).le.trans
      ((div_le_div_of_nonneg_left hC₀.le zero_lt_one hge1).trans_eq (div_one C₀)))
  have hw₀_lo : c₀ / Real.sqrt (ℓ : ℝ) ≤ w₀ := by
    rw [hw₀_eq]
    exact (by field_simp [hℓ_rpos.ne', hsqrt_pos.ne'] :
      c₀ / Real.sqrt (ℓ : ℝ) = (ℓ : ℝ) * (c₀ / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)))).trans_le
      (mul_le_mul_of_nonneg_left hleaf_lo hℓ_rpos.le)
  have hℓ_gt : M₀ ^ 2 < (ℓ : ℝ) := by
    have hq_cast : (Q₀ : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hqQ
    have hd_ge1 : (1 : ℝ) ≤ (walkPeriod (auxWalkMeasure μ) : ℝ) := Nat.one_le_cast.mpr hd_pos
    have hℓ_ge : (q : ℝ) + 1 ≤ (ℓ : ℝ) := by dsimp [ℓ]; push_cast; nlinarith
    linarith [hQ₀]
  have hM₀_lt_sqrt : M₀ < Real.sqrt (ℓ : ℝ) := by
    have hM₀_nn : 0 ≤ M₀ := by dsimp [M₀]; positivity
    rw [← Real.sqrt_sq hM₀_nn]
    exact Real.sqrt_lt_sqrt (sq_nonneg M₀) hℓ_gt
  have hw₂_lo : w₀ - C₂ / (ℓ : ℝ) ≤ w₂ := by linarith [(abs_le.mp (hsh2 q)).1]
  have hw₁_up : w₁ ≤ C₀ + C₁ := by
    have h1 : w₁ ≤ w₀ + C₁ / (ℓ : ℝ) := by linarith [(abs_le.mp (hsh1 q)).2]
    have h2' : C₁ / (ℓ : ℝ) ≤ C₁ :=
      div_le_self hC₁.le (by exact_mod_cast (by omega : 1 ≤ ℓ))
    linarith
  have hfac_pos : 0 < ∫ T in {T : OrderedTree | T.leafCount = ℓ},
      ((T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1)) ∂terminalTreeLaw μ := by
    rw [exp_vertexCount_mul_sub_one_inter_leafCount_eq μ hp0 (by omega : 1 ≤ ℓ)]
    change 0 < ((ℓ + 1 : ℕ) : ℝ) / p₀ ^ 2 * w₂ - (2 / p₀) * w₁
    have h1 : (ℓ : ℝ) / p₀ ^ 2 * (w₀ - C₂ / (ℓ : ℝ)) ≤ ((ℓ + 1 : ℕ) : ℝ) / p₀ ^ 2 * w₂ := by
      have hℓ_le : (ℓ : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ ℓ
      calc (ℓ : ℝ) / p₀ ^ 2 * (w₀ - C₂ / (ℓ : ℝ)) ≤ (ℓ : ℝ) / p₀ ^ 2 * w₂ :=
            mul_le_mul_of_nonneg_left hw₂_lo (by positivity)
        _ ≤ ((ℓ + 1 : ℕ) : ℝ) / p₀ ^ 2 * w₂ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hℓ_le (sq_nonneg p₀))
              measureReal_nonneg
    have hmain_lo : (ℓ : ℝ) / p₀ ^ 2 * (c₀ / Real.sqrt (ℓ : ℝ)) ≤ (ℓ : ℝ) / p₀ ^ 2 * w₀ :=
      mul_le_mul_of_nonneg_left hw₀_lo (by positivity)
    have hhalf_eq : ((ℓ : ℝ) / p₀ ^ 2 * (c₀ / Real.sqrt (ℓ : ℝ))) / 2 =
        (c₀ * Real.sqrt (ℓ : ℝ)) / (2 * p₀ ^ 2) := by
      have hsq : Real.sqrt (ℓ : ℝ) ^ 2 = (ℓ : ℝ) := Real.sq_sqrt hℓ_rpos.le
      calc ((ℓ : ℝ) / p₀ ^ 2 * (c₀ / Real.sqrt (ℓ : ℝ))) / 2
          = (Real.sqrt (ℓ : ℝ) ^ 2 / p₀ ^ 2 * (c₀ / Real.sqrt (ℓ : ℝ))) / 2 := by rw [hsq]
        _ = (c₀ * Real.sqrt (ℓ : ℝ)) / (2 * p₀ ^ 2) := by
            field_simp [hp0.ne', hsqrt_pos.ne']
    have ht1 : C₂ / p₀ ^ 2 < ((ℓ : ℝ) / p₀ ^ 2 * (c₀ / Real.sqrt (ℓ : ℝ))) / 2 := by
      have h2C₂_lt : 2 * C₂ / c₀ < Real.sqrt (ℓ : ℝ) := by
        have hle : 2 * C₂ / c₀ ≤ M₀ := by
          dsimp [M₀]
          exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ 4 * p₀ * (C₀ + C₁) by positivity])
            hc₀.le
        exact hle.trans_lt hM₀_lt_sqrt
      have h2C₂ : 2 * C₂ < c₀ * Real.sqrt (ℓ : ℝ) := by
        linarith [(div_lt_iff₀ hc₀).mp h2C₂_lt]
      rw [hhalf_eq, div_lt_div_iff₀ (sq_pos_of_pos hp0) (by positivity)]
      calc C₂ * (2 * p₀ ^ 2) = (2 * C₂) * p₀ ^ 2 := by ring
        _ < (c₀ * Real.sqrt (ℓ : ℝ)) * p₀ ^ 2 := mul_lt_mul_of_pos_right h2C₂ (sq_pos_of_pos hp0)
    have ht2 : (2 / p₀) * w₁ < ((ℓ : ℝ) / p₀ ^ 2 * (c₀ / Real.sqrt (ℓ : ℝ))) / 2 := by
      have h4C_lt : 4 * p₀ * (C₀ + C₁) / c₀ < Real.sqrt (ℓ : ℝ) := by
        have hle : 4 * p₀ * (C₀ + C₁) / c₀ ≤ M₀ := by
          dsimp [M₀]
          exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ 2 * C₂ by positivity]) hc₀.le
        exact hle.trans_lt hM₀_lt_sqrt
      have h4C : 4 * p₀ * (C₀ + C₁) < c₀ * Real.sqrt (ℓ : ℝ) := by
        linarith [(div_lt_iff₀ hc₀).mp h4C_lt]
      rw [hhalf_eq]
      calc (2 / p₀) * w₁ ≤ (2 / p₀) * (C₀ + C₁) :=
            mul_le_mul_of_nonneg_left hw₁_up (by positivity)
        _ = (4 * p₀ * (C₀ + C₁)) / (2 * p₀ ^ 2) := by field_simp [hp0.ne']; ring
        _ < (c₀ * Real.sqrt (ℓ : ℝ)) / (2 * p₀ ^ 2) :=
            div_lt_div_of_pos_right h4C (by positivity)
    have hsplit : (ℓ : ℝ) / p₀ ^ 2 * (w₀ - C₂ / (ℓ : ℝ)) =
        (ℓ : ℝ) / p₀ ^ 2 * w₀ - C₂ / p₀ ^ 2 := by field_simp [hp0.ne', hℓ_rpos.ne']
    linarith
  obtain ⟨hint_v, hint_sq⟩ := integrableOn_vertexCount_and_sq_of_pos μ hℓ2 hfac_pos
  exact ⟨hℓ2, hleaf_pos, hint_v, hint_sq⟩

/-- Equation `\eqref{12}`: along $\ell = d q + 1$ for sufficiently large $q$,
$|\mathbb{E}[V^2 \mid L = \ell] - (\ell / p_0)^2| \le C \ell^{3/2}$. -/
theorem exists_bound_condExp_vertexCount_sq_sub (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∃ C > 0, ∃ q₀ : ℕ, ∀ q ≥ q₀, let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
      |condExpGivenLeaves μ (fun T ↦ (T.vertexCount : ℝ) ^ 2) ℓ -
        ((ℓ : ℝ) / offspringProb μ 0) ^ 2| ≤ C * (ℓ : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, q₁, hup, hlo⟩ := exists_leafProb_bounds μ hp0 h2
  obtain ⟨C₁, hC₁, hsh1⟩ := exists_bound_convolutionPower_shift μ hp0 h2 1
  obtain ⟨C₂, hC₂, hsh2⟩ := exists_bound_convolutionPower_shift μ hp0 h2 2
  obtain ⟨q₂, hint_all⟩ := exists_large_q_vertexCount_integrable μ hp0 h2
  let p₀ := offspringProb μ 0
  let K : ℝ := 2 * C₂ / p₀ ^ 2 + C₀ / p₀ ^ 2 + C₁ / p₀ + C₀ / p₀
  refine ⟨K / c₀, div_pos (by positivity) hc₀, max q₁ q₂, fun q hq ↦ ?_⟩
  dsimp only; let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
  have hq1 : q₁ ≤ q := (le_max_left q₁ q₂).trans hq
  have hq2 : q₂ ≤ q := (le_max_right q₁ q₂).trans hq
  obtain ⟨hℓ2, hleaf_pos, hint_v, hint_sq⟩ := hint_all q hq2
  have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hℓ_rpos
  have hleaf_lo : c₀ / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) ≤ leafProb μ ℓ := by
    simpa only [ℓ, rpow_three_halves_eq_mul_sqrt hℓ_rpos] using hlo q hq1
  have hleaf_up : leafProb μ ℓ ≤ C₀ / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) := by
    simpa only [rpow_three_halves_eq_mul_sqrt hℓ_rpos] using hup ℓ (by omega)
  let w₀ := ((auxWalkMeasure μ).convolutionPower ℓ).real {ℓ - 1}
  let w₁ := ((auxWalkMeasure μ).convolutionPower (ℓ + 1)).real {ℓ - 1}
  let w₂ := ((auxWalkMeasure μ).convolutionPower (ℓ + 2)).real {ℓ - 1}
  have hw₀_eq : w₀ = (ℓ : ℝ) * leafProb μ ℓ := by
    rw [leafProb_eq_div_convolutionPower μ hp0 (by omega : 1 ≤ ℓ)]
    dsimp [w₀]; field_simp [hℓ_rpos.ne']
  have hw₀_up : w₀ ≤ C₀ := by
    rw [hw₀_eq]
    have hge1 : (1 : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ ℓ))
    exact (mul_le_mul_of_nonneg_left hleaf_up hℓ_rpos.le).trans ((by
      field_simp [hℓ_rpos.ne', hsqrt_pos.ne'] :
      (ℓ : ℝ) * (C₀ / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ))) = C₀ / Real.sqrt (ℓ : ℝ)).le.trans
      ((div_le_div_of_nonneg_left hC₀.le zero_lt_one hge1).trans_eq (div_one C₀)))
  have hw₀_nn : 0 ≤ w₀ := measureReal_nonneg
  have hint_fac : IntegrableOn (fun T : OrderedTree ↦
      (T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1))
      {T : OrderedTree | T.leafCount = ℓ} (terminalTreeLaw μ) := by
    have heq : (fun T : OrderedTree ↦ (T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1)) =
        fun T ↦ (T.vertexCount : ℝ) ^ 2 - (T.vertexCount : ℝ) := by ext T; ring
    rw [heq]; exact hint_sq.sub hint_v
  have hsq_int : ∫ T in {T : OrderedTree | T.leafCount = ℓ},
      (T.vertexCount : ℝ) ^ 2 ∂terminalTreeLaw μ =
      ((ℓ + 1 : ℕ) : ℝ) / p₀ ^ 2 * w₂ - (1 / p₀) * w₁ := by
    have heq : (fun T : OrderedTree ↦ (T.vertexCount : ℝ) ^ 2) =
        fun T ↦ (T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1) + (T.vertexCount : ℝ) := by
      ext T; ring
    rw [heq, integral_add hint_fac hint_v,
      exp_vertexCount_mul_sub_one_inter_leafCount_eq μ hp0 (by omega : 1 ≤ ℓ),
      exp_vertexCount_inter_leafCount_eq μ hp0 (by omega : 1 ≤ ℓ)]
    change ((ℓ + 1 : ℕ) : ℝ) / p₀ ^ 2 * w₂ - (2 / p₀) * w₁ + w₁ / p₀ = _
    ring
  have hnum_bound : |∫ T in {T : OrderedTree | T.leafCount = ℓ},
      (T.vertexCount : ℝ) ^ 2 ∂terminalTreeLaw μ -
      ((ℓ : ℝ) / p₀) ^ 2 * leafProb μ ℓ| ≤ K := by
    have hrew : (∫ T in {T : OrderedTree | T.leafCount = ℓ},
          (T.vertexCount : ℝ) ^ 2 ∂terminalTreeLaw μ) - ((ℓ : ℝ) / p₀) ^ 2 * leafProb μ ℓ =
        (((ℓ + 1 : ℕ) : ℝ) / p₀ ^ 2) * (w₂ - w₀) + (1 / p₀ ^ 2) * w₀ -
          (1 / p₀) * (w₁ - w₀) - (1 / p₀) * w₀ := by
      rw [hsq_int, show ((ℓ : ℝ) / p₀) ^ 2 * leafProb μ ℓ = ((ℓ : ℝ) / p₀ ^ 2) * w₀ by
        rw [hw₀_eq]; ring]
      push_cast; ring
    rw [hrew]
    have ht1 : |(((ℓ + 1 : ℕ) : ℝ) / p₀ ^ 2) * (w₂ - w₀)| ≤ 2 * C₂ / p₀ ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have hℓ1_le : ((ℓ + 1 : ℕ) : ℝ) ≤ 2 * (ℓ : ℝ) := by
        exact_mod_cast (by omega : ℓ + 1 ≤ 2 * ℓ)
      calc (((ℓ + 1 : ℕ) : ℝ) / p₀ ^ 2) * |w₂ - w₀|
          ≤ ((2 * (ℓ : ℝ)) / p₀ ^ 2) * (C₂ / (ℓ : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right hℓ1_le (sq_nonneg p₀)) (hsh2 q)
              (abs_nonneg _) (by positivity)
        _ = 2 * C₂ / p₀ ^ 2 := by field_simp [hp0.ne', hℓ_rpos.ne']
    have ht2 : |(1 / p₀ ^ 2) * w₀| ≤ C₀ / p₀ ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg hw₀_nn]
      exact (mul_le_mul_of_nonneg_left hw₀_up (by positivity)).trans_eq (by ring)
    have ht3 : |(1 / p₀) * (w₁ - w₀)| ≤ C₁ / p₀ := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have hC₁_le : C₁ / (ℓ : ℝ) ≤ C₁ :=
        div_le_self hC₁.le (by exact_mod_cast (by omega : 1 ≤ ℓ))
      exact (mul_le_mul_of_nonneg_left ((hsh1 q).trans hC₁_le) (by positivity)).trans_eq (by ring)
    have ht4 : |(1 / p₀) * w₀| ≤ C₀ / p₀ := by
      rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg hw₀_nn]
      exact (mul_le_mul_of_nonneg_left hw₀_up (by positivity)).trans_eq (by ring)
    have htr1 := abs_sub
      ((((ℓ + 1 : ℕ) : ℝ) / p₀ ^ 2) * (w₂ - w₀) + (1 / p₀ ^ 2) * w₀ - (1 / p₀) * (w₁ - w₀))
      ((1 / p₀) * w₀)
    have htr2 := abs_sub
      ((((ℓ + 1 : ℕ) : ℝ) / p₀ ^ 2) * (w₂ - w₀) + (1 / p₀ ^ 2) * w₀) ((1 / p₀) * (w₁ - w₀))
    have htr3 := abs_add_le
      ((((ℓ + 1 : ℕ) : ℝ) / p₀ ^ 2) * (w₂ - w₀)) ((1 / p₀ ^ 2) * w₀)
    dsimp [K]; linarith
  rw [condExpGivenLeaves_def, rpow_three_halves_eq_mul_sqrt hℓ_rpos,
    show (leafProb μ ℓ)⁻¹ * ∫ T in {T : OrderedTree | T.leafCount = ℓ},
          (T.vertexCount : ℝ) ^ 2 ∂terminalTreeLaw μ - ((ℓ : ℝ) / p₀) ^ 2 =
        (∫ T in {T : OrderedTree | T.leafCount = ℓ},
          (T.vertexCount : ℝ) ^ 2 ∂terminalTreeLaw μ -
          ((ℓ : ℝ) / p₀) ^ 2 * leafProb μ ℓ) / leafProb μ ℓ by
      rw [sub_div, mul_div_cancel_right₀ _ hleaf_pos.ne', ← div_eq_inv_mul],
    abs_div, abs_of_pos hleaf_pos]
  calc |∫ T in {T : OrderedTree | T.leafCount = ℓ},
          (T.vertexCount : ℝ) ^ 2 ∂terminalTreeLaw μ -
          ((ℓ : ℝ) / p₀) ^ 2 * leafProb μ ℓ| / leafProb μ ℓ
      ≤ K / (c₀ / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ))) :=
        div_le_div₀ (by positivity) hnum_bound (by positivity) hleaf_lo
    _ = K / c₀ * ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) := by
        field_simp [hℓ_rpos.ne', hc₀.ne', hsqrt_pos.ne']

/-- Equation `\eqref{13}`: conditional variance bound
$\mathbb{E}[(V - \mathbb{E}[V \mid L = \ell])^2 \mid L = \ell] \le C \ell^{3/2}$ along
$\ell = d q + 1$ for sufficiently large $q$. -/
theorem exists_bound_condVar_vertexCount (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∃ C > 0, ∃ q₀ : ℕ, ∀ q ≥ q₀, let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
      let m := condExpGivenLeaves μ (fun T ↦ (T.vertexCount : ℝ)) ℓ
      condExpGivenLeaves μ (fun T ↦ ((T.vertexCount : ℝ) - m) ^ 2) ℓ ≤
        C * (ℓ : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, q₁, hbd1⟩ := exists_bound_condExp_vertexCount_sub μ hp0 h2
  obtain ⟨C₂, hC₂, q₂, hbd2⟩ := exists_bound_condExp_vertexCount_sq_sub μ hp0 h2
  obtain ⟨q₃, hint_all⟩ := exists_large_q_vertexCount_integrable μ hp0 h2
  let p₀ := offspringProb μ 0
  let C : ℝ := C₂ + C₁ * (2 / p₀ + C₁)
  refine ⟨C, by positivity, max (max q₁ q₂) q₃, fun q hq ↦ ?_⟩
  dsimp only; let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
  let m := condExpGivenLeaves μ (fun T ↦ (T.vertexCount : ℝ)) ℓ
  have hq1 : q₁ ≤ q := ((le_max_left q₁ q₂).trans (le_max_left _ q₃)).trans hq
  have hq2 : q₂ ≤ q := ((le_max_right q₁ q₂).trans (le_max_left _ q₃)).trans hq
  have hq3 : q₃ ≤ q := (le_max_right _ q₃).trans hq
  obtain ⟨hℓ2, hleaf_pos, hint_v, hint_sq⟩ := hint_all q hq3
  have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hsqrt_le : Real.sqrt (ℓ : ℝ) ≤ (ℓ : ℝ) := by
    have hsq := Real.mul_self_sqrt hℓ_rpos.le
    have h1 : (1 : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ ℓ))
    nlinarith
  have hvar_id : condExpGivenLeaves μ (fun T ↦ ((T.vertexCount : ℝ) - m) ^ 2) ℓ =
      condExpGivenLeaves μ (fun T ↦ (T.vertexCount : ℝ) ^ 2) ℓ - m ^ 2 := by
    let S := {T : OrderedTree | T.leafCount = ℓ}
    have hfin : (terminalTreeLaw μ) S ≠ ⊤ := measure_ne_top _ _
    have heq : (fun T : OrderedTree ↦ ((T.vertexCount : ℝ) - m) ^ 2) =
        fun T ↦ ((T.vertexCount : ℝ) ^ 2 - (2 * m) * (T.vertexCount : ℝ)) + m ^ 2 := by
      ext T; ring
    have hint1 : IntegrableOn (fun T : OrderedTree ↦
        (T.vertexCount : ℝ) ^ 2 - (2 * m) * (T.vertexCount : ℝ)) S (terminalTreeLaw μ) :=
      hint_sq.sub (hint_v.const_mul (2 * m))
    have hint2 : IntegrableOn (fun _ : OrderedTree ↦ m ^ 2) S (terminalTreeLaw μ) :=
      integrableOn_const hfin
    have hadd_int : (∫ T in S, ((T.vertexCount : ℝ) ^ 2 - (2 * m) * (T.vertexCount : ℝ)) + m ^ 2
        ∂terminalTreeLaw μ) =
        (∫ T in S, (T.vertexCount : ℝ) ^ 2 - (2 * m) * (T.vertexCount : ℝ) ∂terminalTreeLaw μ) +
        ∫ _T in S, m ^ 2 ∂terminalTreeLaw μ :=
      integral_add hint1 hint2
    have hsub_int : (∫ T in S, (T.vertexCount : ℝ) ^ 2 - (2 * m) * (T.vertexCount : ℝ)
        ∂terminalTreeLaw μ) =
        (∫ T in S, (T.vertexCount : ℝ) ^ 2 ∂terminalTreeLaw μ) -
        ∫ T in S, (2 * m) * (T.vertexCount : ℝ) ∂terminalTreeLaw μ :=
      integral_sub hint_sq (hint_v.const_mul (2 * m))
    rw [condExpGivenLeaves_def, heq]
    change (leafProb μ ℓ)⁻¹ * ∫ T in S,
        ((T.vertexCount : ℝ) ^ 2 - (2 * m) * (T.vertexCount : ℝ)) + m ^ 2 ∂terminalTreeLaw μ = _
    rw [hadd_int, hsub_int, integral_const_mul, setIntegral_const, smul_eq_mul]
    have hm_int : ∫ T in S, (T.vertexCount : ℝ) ∂terminalTreeLaw μ = leafProb μ ℓ * m := by
      dsimp [m, S]; rw [condExpGivenLeaves_def, mul_inv_cancel_left₀ hleaf_pos.ne']
    rw [hm_int, condExpGivenLeaves_def]
    dsimp only [S]
    rw [← leafProb_def]
    have hleaf_ne : leafProb μ ℓ ≠ 0 := hleaf_pos.ne'
    field_simp [hleaf_ne]; ring
  have hm_diff : |m - (ℓ : ℝ) / p₀| ≤ C₁ * Real.sqrt (ℓ : ℝ) := hbd1 q hq1
  have hm_sum : |m + (ℓ : ℝ) / p₀| ≤ 2 * ((ℓ : ℝ) / p₀) + C₁ * Real.sqrt (ℓ : ℝ) := by
    have hrew : m + (ℓ : ℝ) / p₀ = (m - (ℓ : ℝ) / p₀) + 2 * ((ℓ : ℝ) / p₀) := by ring
    rw [hrew]
    calc |(m - (ℓ : ℝ) / p₀) + 2 * ((ℓ : ℝ) / p₀)|
        ≤ |m - (ℓ : ℝ) / p₀| + |2 * ((ℓ : ℝ) / p₀)| := abs_add_le _ _
      _ = |m - (ℓ : ℝ) / p₀| + 2 * ((ℓ : ℝ) / p₀) := by
          rw [abs_of_pos (mul_pos zero_lt_two (div_pos hℓ_rpos hp0))]
      _ ≤ C₁ * Real.sqrt (ℓ : ℝ) + 2 * ((ℓ : ℝ) / p₀) := by linarith
      _ = 2 * ((ℓ : ℝ) / p₀) + C₁ * Real.sqrt (ℓ : ℝ) := by ring
  have hm_sq : |m ^ 2 - ((ℓ : ℝ) / p₀) ^ 2| ≤
      (C₁ * (2 / p₀ + C₁)) * (ℓ : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show m ^ 2 - ((ℓ : ℝ) / p₀) ^ 2 = (m - (ℓ : ℝ) / p₀) * (m + (ℓ : ℝ) / p₀) by ring,
      abs_mul, rpow_three_halves_eq_mul_sqrt hℓ_rpos]
    have hsum_le : 2 * ((ℓ : ℝ) / p₀) + C₁ * Real.sqrt (ℓ : ℝ) ≤ (2 / p₀ + C₁) * (ℓ : ℝ) := by
      have h1 : C₁ * Real.sqrt (ℓ : ℝ) ≤ C₁ * (ℓ : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt_le hC₁.le
      linarith [show 2 * ((ℓ : ℝ) / p₀) = (2 / p₀) * (ℓ : ℝ) by ring]
    calc |m - (ℓ : ℝ) / p₀| * |m + (ℓ : ℝ) / p₀|
        ≤ (C₁ * Real.sqrt (ℓ : ℝ)) * (2 * ((ℓ : ℝ) / p₀) + C₁ * Real.sqrt (ℓ : ℝ)) :=
          mul_le_mul hm_diff hm_sum (abs_nonneg _) (by positivity)
      _ ≤ (C₁ * Real.sqrt (ℓ : ℝ)) * ((2 / p₀ + C₁) * (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (C₁ * (2 / p₀ + C₁)) * ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) := by ring
  rw [hvar_id]
  have h1 := (abs_le.mp (hbd2 q hq2)).2
  have h2' := (abs_le.mp hm_sq).1
  dsimp [C]; linarith

/-! ### 2. Cauchy–Schwarz Concentration and Explicit Approximation `\eqref{14}` -/

/-- Concentration bound (`main.tex` line 335): uniformly for $1 \le t \le \ell$ along
$\ell = d q + 1$,
$\bigl|\mathbb{P}(\mathcal{L} = t \mid L = \ell) -
\mathbb{E}[X(t) \mid L = \ell] / \mathbb{E}[V \mid L = \ell]\bigr| \le C / (\ell^{1/4} t)$. -/
theorem exists_bound_condSubtreeLeafProb_sub_ratio (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∃ C > 0, ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ t : ℕ,
      1 ≤ t → t ≤ walkPeriod (auxWalkMeasure μ) * q + 1 →
      let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
      |condSubtreeLeafProb μ t ℓ -
        condExpGivenLeaves μ (fun T ↦ (T.subtreeLeafCount t : ℝ)) ℓ /
          condExpGivenLeaves μ (fun T ↦ (T.vertexCount : ℝ)) ℓ| ≤
        C / ((ℓ : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ)) := by
  obtain ⟨C_sub, hC_sub, q₁, hsub⟩ :=
    exists_bound_condExp_subtreeLeafCount_div_vertexCount_sq μ hp0 h2
  obtain ⟨C_var, hC_var, q₂, hvar⟩ := exists_bound_condVar_vertexCount μ hp0 h2
  obtain ⟨q₃, hint_all⟩ := exists_large_q_vertexCount_integrable μ hp0 h2
  refine ⟨(C_sub + C_var) / 2, by positivity, max (max q₁ q₂) q₃, fun q hq t ht htl ↦ ?_⟩
  dsimp only; let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
  let m := condExpGivenLeaves μ (fun T ↦ (T.vertexCount : ℝ)) ℓ
  let S := {T : OrderedTree | T.leafCount = ℓ}
  have hq1 : q₁ ≤ q := ((le_max_left q₁ q₂).trans (le_max_left _ q₃)).trans hq
  have hq2 : q₂ ≤ q := ((le_max_right q₁ q₂).trans (le_max_left _ q₃)).trans hq
  have hq3 : q₃ ≤ q := (le_max_right _ q₃).trans hq
  obtain ⟨hℓ2, hleaf_pos, hint_v, hint_sq⟩ := hint_all q hq3
  have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have ht_rpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hfin : (terminalTreeLaw μ) S ≠ ⊤ := measure_ne_top _ _
  have hm_ge_ℓ : (ℓ : ℝ) ≤ m := by
    dsimp [m]; rw [condExpGivenLeaves_def]
    have hle : (ℓ : ℝ) * leafProb μ ℓ ≤ ∫ T in S, (T.vertexCount : ℝ) ∂terminalTreeLaw μ := by
      have h1 : ∫ T in S, (ℓ : ℝ) ∂terminalTreeLaw μ ≤
          ∫ T in S, (T.vertexCount : ℝ) ∂terminalTreeLaw μ :=
        setIntegral_mono_on (integrableOn_const hfin) hint_v .of_discrete
          fun T (hT : T.leafCount = ℓ) ↦ by
            have := T.leafCount_le_vertexCount; exact_mod_cast (by omega : ℓ ≤ T.vertexCount)
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
    calc (ℓ : ℝ) = (leafProb μ ℓ)⁻¹ * ((ℓ : ℝ) * leafProb μ ℓ) := by
          rw [mul_comm (ℓ : ℝ), inv_mul_cancel_left₀ hleaf_pos.ne']
      _ ≤ (leafProb μ ℓ)⁻¹ * ∫ T in S, (T.vertexCount : ℝ) ∂terminalTreeLaw μ :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hleaf_pos.le)
  have hm_pos : 0 < m := lt_of_lt_of_le hℓ_rpos hm_ge_ℓ
  let A : OrderedTree → ℝ := fun T ↦ (T.subtreeLeafCount t : ℝ) / (T.vertexCount : ℝ)
  let B : OrderedTree → ℝ := fun T ↦ |(T.vertexCount : ℝ) - m|
  have hint_A2 : IntegrableOn (fun T ↦ A T ^ 2) S (terminalTreeLaw μ) := by
    refine (integrableOn_const (C := (1 : ℝ)) hfin).mono' .of_discrete
      (Eventually.of_forall fun T ↦ ?_)
    have hle1 : (T.subtreeLeafCount t : ℝ) / (T.vertexCount : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)
    have hnn : 0 ≤ (T.subtreeLeafCount t : ℝ) / (T.vertexCount : ℝ) := by positivity
    dsimp only [A]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hnn hle1
  have hint_B2 : IntegrableOn (fun T ↦ B T ^ 2) S (terminalTreeLaw μ) := by
    have heq : (fun T ↦ B T ^ 2) =
        fun T ↦ (T.vertexCount : ℝ) ^ 2 - (2 * m) * (T.vertexCount : ℝ) + m ^ 2 := by
      ext T; dsimp [B]; rw [sq_abs]; ring
    rw [heq]; exact (hint_sq.sub (hint_v.const_mul (2 * m))).add (integrableOn_const hfin)
  have hint_X : IntegrableOn (fun T ↦ (T.subtreeLeafCount t : ℝ)) S (terminalTreeLaw μ) :=
    hint_v.mono' .of_discrete (Eventually.of_forall fun T ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Finset.card_filter_le _ _)
  have hint_AB : IntegrableOn (fun T ↦ A T * B T) S (terminalTreeLaw μ) := by
    refine (hint_A2.add hint_B2).mono' .of_discrete (Eventually.of_forall fun T ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by dsimp [A]; positivity) (abs_nonneg _))]
    change A T * B T ≤ A T ^ 2 + B T ^ 2
    nlinarith [sq_nonneg (A T - B T)]
  let r : ℝ := (ℓ : ℝ) ^ (1 / 4 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hℓ_rpos _
  have hr4 : r ^ 4 = (ℓ : ℝ) := rpow_one_fourth_pow_four hℓ_rpos.le
  have hr6 : r ^ 6 = (ℓ : ℝ) ^ (3 / 2 : ℝ) := rpow_one_fourth_pow_six hℓ_rpos
  have hpt_amgm : ∀ T : OrderedTree,
      2 * ((t : ℝ) * r ^ 3) * (A T * B T) ≤
        ((t : ℝ) * r ^ 3) ^ 2 * A T ^ 2 + B T ^ 2 := fun T ↦ by
    nlinarith [sq_nonneg ((t : ℝ) * r ^ 3 * A T - B T)]
  have hint_amgm : 2 * ((t : ℝ) * r ^ 3) * (∫ T in S, A T * B T ∂terminalTreeLaw μ) ≤
      ((t : ℝ) * r ^ 3) ^ 2 * (∫ T in S, A T ^ 2 ∂terminalTreeLaw μ) +
        ∫ T in S, B T ^ 2 ∂terminalTreeLaw μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_A2.const_mul _) hint_B2]
    exact setIntegral_mono_on (hint_AB.const_mul _) ((hint_A2.const_mul _).add hint_B2)
      .of_discrete fun T _ ↦ hpt_amgm T
  have hdiff_eq : condSubtreeLeafProb μ t ℓ -
      condExpGivenLeaves μ (fun T ↦ (T.subtreeLeafCount t : ℝ)) ℓ / m =
      (leafProb μ ℓ)⁻¹ * ∫ T in S,
        A T * ((m - (T.vertexCount : ℝ)) / m) ∂terminalTreeLaw μ := by
    rw [condSubtreeLeafProb_def, condExpGivenLeaves_def, condExpGivenLeaves_def,
      mul_div_assoc ((leafProb μ ℓ)⁻¹), ← integral_div, ← mul_sub,
      ← integral_sub (integrable_randomSubtreeLeafProb μ t).integrableOn (hint_X.div_const m)]
    congr 1; refine setIntegral_congr_fun .of_discrete fun T (hT : T.leafCount = ℓ) ↦ ?_
    have hV_ne : (T.vertexCount : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := T.vertexCount_pos; omega)
    rw [randomSubtreeLeafProb_def]; dsimp only [A]; field_simp [hV_ne, hm_pos.ne']
  have habs_diff : |condSubtreeLeafProb μ t ℓ -
      condExpGivenLeaves μ (fun T ↦ (T.subtreeLeafCount t : ℝ)) ℓ / m| ≤
      ((leafProb μ ℓ)⁻¹ * ∫ T in S, A T * B T ∂terminalTreeLaw μ) / m := by
    rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hleaf_pos)]
    have h1 : |∫ T in S, A T * ((m - (T.vertexCount : ℝ)) / m) ∂terminalTreeLaw μ| ≤
        (∫ T in S, A T * B T ∂terminalTreeLaw μ) / m := by
      have hint_prod : IntegrableOn (fun T ↦ A T * ((m - (T.vertexCount : ℝ)) / m)) S
          (terminalTreeLaw μ) := by
        refine (hint_AB.div_const m).mono' .of_discrete (Eventually.of_forall fun T ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by dsimp [A]; positivity),
          abs_div, abs_of_pos hm_pos, abs_sub_comm]
        exact le_of_eq (by dsimp only [B]; rw [mul_div_assoc])
      rw [← integral_div]
      refine (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on hint_prod.norm (hint_AB.div_const m) .of_discrete fun T _ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by dsimp [A]; positivity),
        abs_div, abs_of_pos hm_pos, abs_sub_comm]
      exact le_of_eq (by dsimp only [B]; rw [mul_div_assoc])
    calc (leafProb μ ℓ)⁻¹ * |∫ T in S, A T * ((m - (T.vertexCount : ℝ)) / m) ∂terminalTreeLaw μ|
        ≤ (leafProb μ ℓ)⁻¹ * ((∫ T in S, A T * B T ∂terminalTreeLaw μ) / m) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hleaf_pos.le)
      _ = ((leafProb μ ℓ)⁻¹ * ∫ T in S, A T * B T ∂terminalTreeLaw μ) / m := by ring
  have hcond_AB : 2 * ((t : ℝ) * r ^ 3) *
      ((leafProb μ ℓ)⁻¹ * ∫ T in S, A T * B T ∂terminalTreeLaw μ) ≤
      (C_sub + C_var) * r ^ 6 := by
    have hA2_bd : (leafProb μ ℓ)⁻¹ * ∫ T in S, A T ^ 2 ∂terminalTreeLaw μ ≤ C_sub / (t : ℝ) ^ 2 :=
      hsub q hq1 t ht htl
    have hB2_bd : (leafProb μ ℓ)⁻¹ * ∫ T in S, B T ^ 2 ∂terminalTreeLaw μ ≤ C_var * r ^ 6 := by
      have hv := hvar q hq2
      dsimp only at hv
      rw [condExpGivenLeaves_def] at hv
      simpa only [hr6, B, m, S, sq_abs] using hv
    calc 2 * ((t : ℝ) * r ^ 3) * ((leafProb μ ℓ)⁻¹ * ∫ T in S, A T * B T ∂terminalTreeLaw μ)
        = (leafProb μ ℓ)⁻¹ * (2 * ((t : ℝ) * r ^ 3) * ∫ T in S, A T * B T ∂terminalTreeLaw μ) := by
          ring
      _ ≤ (leafProb μ ℓ)⁻¹ * (((t : ℝ) * r ^ 3) ^ 2 * ∫ T in S, A T ^ 2 ∂terminalTreeLaw μ +
            ∫ T in S, B T ^ 2 ∂terminalTreeLaw μ) :=
          mul_le_mul_of_nonneg_left hint_amgm (inv_nonneg.mpr hleaf_pos.le)
      _ = ((t : ℝ) * r ^ 3) ^ 2 * ((leafProb μ ℓ)⁻¹ * ∫ T in S, A T ^ 2 ∂terminalTreeLaw μ) +
            ((leafProb μ ℓ)⁻¹ * ∫ T in S, B T ^ 2 ∂terminalTreeLaw μ) := by ring
      _ ≤ ((t : ℝ) * r ^ 3) ^ 2 * (C_sub / (t : ℝ) ^ 2) + C_var * r ^ 6 :=
          add_le_add (mul_le_mul_of_nonneg_left hA2_bd (sq_nonneg _)) hB2_bd
      _ = (C_sub + C_var) * r ^ 6 := by field_simp [ht_rpos.ne']
  have hAB_le : (leafProb μ ℓ)⁻¹ * ∫ T in S, A T * B T ∂terminalTreeLaw μ ≤
      ((C_sub + C_var) / 2) * (r ^ 3 / (t : ℝ)) := by
    calc (leafProb μ ℓ)⁻¹ * ∫ T in S, A T * B T ∂terminalTreeLaw μ
        = (2 * ((t : ℝ) * r ^ 3) *
            ((leafProb μ ℓ)⁻¹ * ∫ T in S, A T * B T ∂terminalTreeLaw μ)) /
            (2 * ((t : ℝ) * r ^ 3)) := by field_simp [ht_rpos.ne', hr_pos.ne']
      _ ≤ ((C_sub + C_var) * r ^ 6) / (2 * ((t : ℝ) * r ^ 3)) :=
          div_le_div_of_nonneg_right hcond_AB (by positivity)
      _ = ((C_sub + C_var) / 2) * (r ^ 3 / (t : ℝ)) := by
          rw [show r ^ 6 = r ^ 3 * r ^ 3 by ring]; field_simp [hr_pos.ne', ht_rpos.ne']
  calc |condSubtreeLeafProb μ t ℓ -
          condExpGivenLeaves μ (fun T ↦ (T.subtreeLeafCount t : ℝ)) ℓ / m|
      ≤ ((leafProb μ ℓ)⁻¹ * ∫ T in S, A T * B T ∂terminalTreeLaw μ) / m := habs_diff
    _ ≤ (((C_sub + C_var) / 2) * (r ^ 3 / (t : ℝ))) / r ^ 4 :=
        div_le_div₀ (by positivity) hAB_le (by positivity) (hr4.symm ▸ hm_ge_ℓ)
    _ = ((C_sub + C_var) / 2) / (r * (t : ℝ)) := by
        field_simp [hr_pos.ne', ht_rpos.ne']

/-- Repaired explicit approximation `\eqref{14}`: uniformly for $1 \le t \le \ell$ along
$\ell = d q + 1$,
$\Bigl|\mathbb{P}(\mathcal{L} = t \mid L = \ell) -
\frac{(\ell - t + 1)\mathbb{P}(L = \ell - t + 1)\mathbb{P}(L = t)}{\ell \mathbb{P}(L = \ell)}
\Bigr| \le \frac{C}{\ell^{1/4} t}$. -/
theorem exists_bound_condSubtreeLeafProb_sub_explicit (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∃ C > 0, ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ t : ℕ,
      1 ≤ t → t ≤ walkPeriod (auxWalkMeasure μ) * q + 1 →
      let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
      |condSubtreeLeafProb μ t ℓ -
        (((ℓ - t + 1 : ℕ) : ℝ) * leafProb μ (ℓ - t + 1) * leafProb μ t) /
          ((ℓ : ℝ) * leafProb μ ℓ)| ≤
        C / ((ℓ : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ)) := by
  obtain ⟨C₁, hC₁, q₁, hrat⟩ := exists_bound_condSubtreeLeafProb_sub_ratio μ hp0 h2
  obtain ⟨C₂, hC₂, q₂, hV⟩ := exists_bound_condExp_vertexCount_sub μ hp0 h2
  obtain ⟨c₀, hc₀, C₀, hC₀, q₃, hup, hlo⟩ := exists_leafProb_bounds μ hp0 h2
  obtain ⟨q₄, hint_all⟩ := exists_large_q_vertexCount_integrable μ hp0 h2
  let p₀ := offspringProb μ 0
  let C_rem : ℝ := C₂ * (2 * C₀ ^ 2 / c₀)
  refine ⟨C₁ + C_rem, by positivity, max (max q₁ q₂) (max q₃ q₄), fun q hq t ht htl ↦ ?_⟩
  dsimp only; let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
  let m := condExpGivenLeaves μ (fun T ↦ (T.vertexCount : ℝ)) ℓ
  let S := {T : OrderedTree | T.leafCount = ℓ}
  have hq1 : q₁ ≤ q := ((le_max_left q₁ q₂).trans (le_max_left _ _)).trans hq
  have hq2 : q₂ ≤ q := ((le_max_right q₁ q₂).trans (le_max_left _ _)).trans hq
  have hq3 : q₃ ≤ q := ((le_max_left q₃ q₄).trans (le_max_right _ _)).trans hq
  have hq4 : q₄ ≤ q := ((le_max_right q₃ q₄).trans (le_max_right _ _)).trans hq
  obtain ⟨hℓ2, hleaf_pos, hint_v, _⟩ := hint_all q hq4
  have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have ht_rpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hsqrt_ℓ_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hℓ_rpos
  have hfin : (terminalTreeLaw μ) S ≠ ⊤ := measure_ne_top _ _
  have hm_ge_ℓ : (ℓ : ℝ) ≤ m := by
    dsimp [m]; rw [condExpGivenLeaves_def]
    have hle : (ℓ : ℝ) * leafProb μ ℓ ≤ ∫ T in S, (T.vertexCount : ℝ) ∂terminalTreeLaw μ := by
      have h1 : ∫ T in S, (ℓ : ℝ) ∂terminalTreeLaw μ ≤
          ∫ T in S, (T.vertexCount : ℝ) ∂terminalTreeLaw μ :=
        setIntegral_mono_on (integrableOn_const hfin) hint_v .of_discrete
          fun T (hT : T.leafCount = ℓ) ↦ by
            have := T.leafCount_le_vertexCount; exact_mod_cast (by omega : ℓ ≤ T.vertexCount)
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
    calc (ℓ : ℝ) = (leafProb μ ℓ)⁻¹ * ((ℓ : ℝ) * leafProb μ ℓ) := by
          rw [mul_comm (ℓ : ℝ), inv_mul_cancel_left₀ hleaf_pos.ne']
      _ ≤ (leafProb μ ℓ)⁻¹ * ∫ T in S, (T.vertexCount : ℝ) ∂terminalTreeLaw μ :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hleaf_pos.le)
  have hm_pos : 0 < m := lt_of_lt_of_le hℓ_rpos hm_ge_ℓ
  let R : ℝ := (((ℓ - t + 1 : ℕ) : ℝ) * leafProb μ (ℓ - t + 1) * leafProb μ t) /
    ((ℓ : ℝ) * leafProb μ ℓ)
  have hR_nn : 0 ≤ R := div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (leafProb_nonneg μ _)) (leafProb_nonneg μ _)) (by positivity)
  have hlem1 : condExpGivenLeaves μ (fun T ↦ (T.subtreeLeafCount t : ℝ)) ℓ / m =
      ((ℓ : ℝ) / p₀) / m * R := by
    rw [lemma1_condExp_subtreeLeafCount μ hp0 htl hleaf_pos]
    dsimp [R, p₀, ℓ]; field_simp [hp0.ne', hℓ_rpos.ne', hleaf_pos.ne', hm_pos.ne']
  have hleaf_lo : c₀ / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) ≤ leafProb μ ℓ := by
    simpa only [ℓ, rpow_three_halves_eq_mul_sqrt hℓ_rpos] using hlo q hq3
  have hdenom_lo : c₀ / Real.sqrt (ℓ : ℝ) ≤ (ℓ : ℝ) * leafProb μ ℓ :=
    (by field_simp [hℓ_rpos.ne', hsqrt_ℓ_pos.ne'] :
      c₀ / Real.sqrt (ℓ : ℝ) = (ℓ : ℝ) * (c₀ / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)))).trans_le
      (mul_le_mul_of_nonneg_left hleaf_lo hℓ_rpos.le)
  have hlt_bound : leafProb μ t ≤ C₀ / (t : ℝ) := by
    have h1 := hup t ht; rw [rpow_three_halves_eq_mul_sqrt ht_rpos] at h1
    have hge1 : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast ht)
    exact h1.trans ((div_le_div_of_nonneg_left hC₀.le ht_rpos (by nlinarith)).trans_eq (by ring))
  let k := ℓ - t + 1
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_prod_bound : (k : ℝ) * leafProb μ k ≤ C₀ / Real.sqrt (k : ℝ) := by
    have h1 := hup k (by dsimp [k]; omega); rw [rpow_three_halves_eq_mul_sqrt hk_rpos] at h1
    exact (mul_le_mul_of_nonneg_left h1 hk_rpos.le).trans_eq
      (by field_simp [hk_rpos.ne', (Real.sqrt_pos.mpr hk_rpos).ne'])
  have hR_bound : R ≤ (2 * C₀ ^ 2 / c₀) / (t : ℝ) := by
    by_cases hhalf : 2 * t ≤ ℓ + 1
    · have hk_ge : (ℓ : ℝ) / 2 ≤ (k : ℝ) := by
        have : (ℓ : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by dsimp [k]; omega : ℓ ≤ 2 * k)
        linarith
      have hsqrt_k : Real.sqrt (ℓ : ℝ) / Real.sqrt 2 ≤ Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_div hℓ_rpos.le]; exact Real.sqrt_le_sqrt hk_ge
      have hnum_le : (k : ℝ) * leafProb μ k * leafProb μ t ≤
          (C₀ ^ 2 * Real.sqrt 2) / (Real.sqrt (ℓ : ℝ) * (t : ℝ)) := by
        calc (k : ℝ) * leafProb μ k * leafProb μ t
            ≤ (C₀ / Real.sqrt (k : ℝ)) * (C₀ / (t : ℝ)) :=
              mul_le_mul hk_prod_bound hlt_bound (leafProb_nonneg μ t) (by positivity)
          _ ≤ (C₀ / (Real.sqrt (ℓ : ℝ) / Real.sqrt 2)) * (C₀ / (t : ℝ)) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC₀.le (by positivity) hsqrt_k)
                (by positivity)
          _ = (C₀ ^ 2 * Real.sqrt 2) / (Real.sqrt (ℓ : ℝ) * (t : ℝ)) := by
              rw [div_div_eq_mul_div]; ring
      have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (zero_le_two : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      calc R = ((k : ℝ) * leafProb μ k * leafProb μ t) / ((ℓ : ℝ) * leafProb μ ℓ) := rfl
        _ ≤ ((C₀ ^ 2 * Real.sqrt 2) / (Real.sqrt (ℓ : ℝ) * (t : ℝ))) /
              (c₀ / Real.sqrt (ℓ : ℝ)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hdenom_lo
        _ = (C₀ ^ 2 * Real.sqrt 2 / c₀) / (t : ℝ) := by
            field_simp [hsqrt_ℓ_pos.ne', ht_rpos.ne', hc₀.ne']
        _ ≤ (2 * C₀ ^ 2 / c₀) / (t : ℝ) := by
            exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hsqrt2_le (sq_nonneg C₀)).trans_eq (by ring))
              hc₀.le) ht_rpos.le
    · have hk_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by dsimp [k]; omega : 1 ≤ k))
      have hk_le_C₀ : (k : ℝ) * leafProb μ k ≤ C₀ := hk_prod_bound.trans
        ((div_le_div_of_nonneg_left hC₀.le zero_lt_one hk_ge1).trans_eq (div_one C₀))
      have hlt_full : leafProb μ t ≤ C₀ / ((t : ℝ) * Real.sqrt (t : ℝ)) := by
        simpa only [rpow_three_halves_eq_mul_sqrt ht_rpos] using hup t ht
      have hsqrt_t_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_rpos
      have hℓ_le_2t : (ℓ : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast (by omega : ℓ ≤ 2 * t)
      have hsqrt_div_t : Real.sqrt (ℓ : ℝ) / Real.sqrt (t : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_div hℓ_rpos.le]
        exact Real.sqrt_le_sqrt ((div_le_iff₀ ht_rpos).mpr hℓ_le_2t)
      have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (zero_le_two : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      calc R = ((k : ℝ) * leafProb μ k * leafProb μ t) / ((ℓ : ℝ) * leafProb μ ℓ) := rfl
        _ ≤ (C₀ * (C₀ / ((t : ℝ) * Real.sqrt (t : ℝ)))) / (c₀ / Real.sqrt (ℓ : ℝ)) :=
            div_le_div₀ (by positivity) (mul_le_mul hk_le_C₀ hlt_full (leafProb_nonneg μ t)
              hC₀.le) (by positivity) hdenom_lo
        _ = (C₀ ^ 2 / c₀) * (Real.sqrt (ℓ : ℝ) / Real.sqrt (t : ℝ)) / (t : ℝ) := by
            field_simp [hsqrt_ℓ_pos.ne', ht_rpos.ne', hsqrt_t_pos.ne', hc₀.ne']
        _ ≤ (C₀ ^ 2 / c₀) * Real.sqrt 2 / (t : ℝ) := by gcongr
        _ ≤ (2 * C₀ ^ 2 / c₀) / (t : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ ht_rpos.le
            calc (C₀ ^ 2 / c₀) * Real.sqrt 2 ≤ (C₀ ^ 2 / c₀) * 2 :=
                  mul_le_mul_of_nonneg_left hsqrt2_le (by positivity)
              _ = 2 * C₀ ^ 2 / c₀ := by ring
  have h14_le_12 : (ℓ : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
    let r := (ℓ : ℝ) ^ (1 / 4 : ℝ)
    have hr_nn : 0 ≤ r := Real.rpow_nonneg hℓ_rpos.le _
    have hr4 : r ^ 4 = (ℓ : ℝ) := rpow_one_fourth_pow_four hℓ_rpos.le
    have hsq : Real.sqrt (ℓ : ℝ) = r ^ 2 := by
      rw [← hr4, show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg r)]
    have hr_ge1 : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ ℓ)) (by norm_num)
    rw [hsq]; nlinarith
  have hratio_diff : |((ℓ : ℝ) / p₀) / m * R - R| ≤
      C_rem / ((ℓ : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ)) := by
    rw [show ((ℓ : ℝ) / p₀) / m * R - R = (((ℓ : ℝ) / p₀ - m) / m) * R by field_simp [hm_pos.ne'],
      abs_mul, abs_div, abs_of_pos hm_pos, abs_of_nonneg hR_nn, abs_sub_comm]
    calc (|m - (ℓ : ℝ) / p₀| / m) * R
        ≤ ((C₂ * Real.sqrt (ℓ : ℝ)) / (ℓ : ℝ)) * ((2 * C₀ ^ 2 / c₀) / (t : ℝ)) :=
          mul_le_mul (div_le_div₀ (by positivity) (hV q hq2) hℓ_rpos hm_ge_ℓ) hR_bound
            hR_nn (by positivity)
      _ = C_rem / (Real.sqrt (ℓ : ℝ) * (t : ℝ)) := by
          have hsq := Real.mul_self_sqrt hℓ_rpos.le
          dsimp [C_rem]; field_simp [hℓ_rpos.ne', hsqrt_ℓ_pos.ne', ht_rpos.ne']; nlinarith
      _ ≤ C_rem / ((ℓ : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ)) := by gcongr
  calc |condSubtreeLeafProb μ t ℓ - R|
      ≤ |condSubtreeLeafProb μ t ℓ -
            condExpGivenLeaves μ (fun T ↦ (T.subtreeLeafCount t : ℝ)) ℓ / m| +
          |((ℓ : ℝ) / p₀) / m * R - R| := by
        rw [← hlem1]; exact abs_sub_le _ _ _
    _ ≤ C₁ / ((ℓ : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ)) +
          C_rem / ((ℓ : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ)) := add_le_add (hrat q hq1 t ht htl) hratio_diff
    _ = (C₁ + C_rem) / ((ℓ : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ)) := by ring

/-! ### 3. Theorem 2(i) and Theorem 2(ii) -/

/-- **Theorem 2(i) (repaired, lattice-period form)**: for each fixed $t \ge 1$,
$\lim_{q \to \infty} \mathbb{P}(\mathcal{L} = t \mid L = d q + 1) = \mathbb{P}(L = t)$. -/
theorem theorem2_part1 (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    {t : ℕ} (ht : 1 ≤ t) :
    Tendsto (fun q : ℕ ↦ condSubtreeLeafProb μ t (walkPeriod (auxWalkMeasure μ) * q + 1))
      atTop (𝓝 (leafProb μ t)) := by
  have hprob := isProbabilityMeasure_auxWalkMeasure μ hp0
  let d := walkPeriod (auxWalkMeasure μ)
  have hd_pos : 0 < d := walkPeriod_pos (integral_auxWalkMeasure_eq_one μ hp0)
  obtain ⟨C, hC, q₀, hexp⟩ := exists_bound_condSubtreeLeafProb_sub_explicit μ hp0 h2
  let ℓ : ℕ → ℕ := fun q ↦ d * q + 1
  have hℓ_top : Tendsto ℓ atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun q hq ↦ by dsimp [ℓ]; nlinarith⟩
  have herr_lim : Tendsto (fun q : ℕ ↦ C / ((ℓ q : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun q : ℕ ↦ (ℓ q : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_natCast_atTop_atTop.comp hℓ_top)
    exact tendsto_const_nhds.div_atTop (hpow.atTop_mul_const (by positivity))
  by_cases hlt0 : leafProb μ t = 0
  · rw [hlt0]
    refine squeeze_zero_norm' ?_ herr_lim
    filter_upwards [eventually_ge_atTop (max q₀ t)] with q hq
    have hq0 : q₀ ≤ q := (le_max_left q₀ t).trans hq
    have hqt : t ≤ q := (le_max_right q₀ t).trans hq
    have htl : t ≤ ℓ q := by dsimp [ℓ]; nlinarith
    have h1 := hexp q hq0 t ht htl
    dsimp only at h1
    rw [hlt0, mul_zero, zero_div, sub_zero] at h1
    simpa only [Real.norm_eq_abs, sub_zero, ℓ] using h1
  · have hlt_pos : 0 < leafProb μ t := lt_of_le_of_ne (leafProb_nonneg μ t) (Ne.symm hlt0)
    have hd_dvd_t : d ∣ (t - 1) := by
      by_contra hndvd
      have hz := convolutionPower_real_eq_zero_of_not_dvd (auxWalkMeasure μ) (n := t) (m := t - 1)
        hndvd
      rw [leafProb_eq_div_convolutionPower μ hp0 ht, hz, zero_div] at hlt0
      exact hlt0 rfl
    obtain ⟨qt, hqt_eq⟩ := hd_dvd_t
    let γ := Real.sqrt (offspringProb μ 0 / (2 * Real.pi * offspringVariance μ))
    have hσ_pos : 0 < offspringVariance μ := offspringVariance_pos μ h2 hp0
    have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)
    have hdγ_ne : (d : ℝ) * γ ≠ 0 := by positivity
    have h105 := eq_1_05_tendsto μ hp0 h2
    have h105_shift : Tendsto (fun q : ℕ ↦
        ((ℓ q - t + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * leafProb μ (ℓ q - t + 1))
        atTop (𝓝 ((d : ℝ) * γ)) := by
      have hcomp := h105.comp (tendsto_sub_atTop_nat qt)
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop (qt + t + 1)] with q hq
      have hℓ_sub : ℓ q - t + 1 = d * (q - qt) + 1 := by
        dsimp [ℓ]
        have hqt_q : qt ≤ q := by omega
        have ht_le : t ≤ d * q + 1 := by nlinarith
        have hmul : d * q - d * qt = d * (q - qt) := (Nat.mul_sub_left_distrib d q qt).symm
        omega
      simp only [Function.comp_apply, hℓ_sub, d]
    have hsqrt_rat : Tendsto (fun q : ℕ ↦
        Real.sqrt (ℓ q : ℝ) / Real.sqrt ((ℓ q - t + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hrat : Tendsto (fun q : ℕ ↦ (ℓ q : ℝ) / ((ℓ q - t + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        have hev : (fun q : ℕ ↦ (ℓ q : ℝ) / ((ℓ q - t + 1 : ℕ) : ℝ)) =ᶠ[atTop]
            fun q : ℕ ↦ 1 + ((t - 1 : ℕ) : ℝ) / ((ℓ q - t + 1 : ℕ) : ℝ) := by
          filter_upwards [eventually_ge_atTop (t + 1)] with q hq
          have hℓ_ge_t : t ≤ ℓ q := by dsimp [ℓ]; nlinarith
          have hk_pos : (0 : ℝ) < ((ℓ q - t + 1 : ℕ) : ℝ) := by positivity
          have hcast : (ℓ q : ℝ) = ((ℓ q - t + 1 : ℕ) : ℝ) + ((t - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : ℓ q = (ℓ q - t + 1) + (t - 1))
          rw [hcast]; field_simp [hk_pos.ne']
        refine Tendsto.congr' hev.symm ?_
        have hden_top : Tendsto (fun q : ℕ ↦ ((ℓ q - t + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + t, fun q hq ↦ by
            dsimp [ℓ]; have h1 : b + t ≤ d * q + 1 := by nlinarith [hd_pos]
            omega⟩)
        simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden_top)
      have hcomp := (Real.continuous_sqrt.tendsto 1).comp hrat
      rw [Real.sqrt_one] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop (t + 1)] with q hq
      simp only [Function.comp_apply, Real.sqrt_div (Nat.cast_nonneg _)]
    have hR_lim : Tendsto (fun q : ℕ ↦
        (((ℓ q - t + 1 : ℕ) : ℝ) * leafProb μ (ℓ q - t + 1) * leafProb μ t) /
          ((ℓ q : ℝ) * leafProb μ (ℓ q))) atTop (𝓝 (leafProb μ t)) := by
      have hquot := ((h105_shift.div h105 hdγ_ne).mul hsqrt_rat).mul_const (leafProb μ t)
      rw [div_self hdγ_ne, one_mul, one_mul] at hquot
      refine hquot.congr' ?_
      filter_upwards [eventually_ge_atTop (max t 1)] with q hq
      have hq1 : 1 ≤ q := (le_max_right t 1).trans hq
      have hqt : t ≤ q := (le_max_left t 1).trans hq
      have hℓ_rpos : (0 : ℝ) < (ℓ q : ℝ) := by dsimp [ℓ]; positivity
      have hk_rpos : (0 : ℝ) < ((ℓ q - t + 1 : ℕ) : ℝ) := by positivity
      dsimp only [Pi.mul_apply, Pi.div_apply]
      change (((ℓ q - t + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * leafProb μ (ℓ q - t + 1)) /
          ((ℓ q : ℝ) ^ (3 / 2 : ℝ) * leafProb μ (ℓ q)) *
          (Real.sqrt (ℓ q : ℝ) / Real.sqrt ((ℓ q - t + 1 : ℕ) : ℝ)) * leafProb μ t = _
      rw [rpow_three_halves_eq_mul_sqrt hk_rpos, rpow_three_halves_eq_mul_sqrt hℓ_rpos]
      have hs1 : Real.sqrt (ℓ q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hℓ_rpos).ne'
      have hs2 : Real.sqrt ((ℓ q - t + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_rpos).ne'
      field_simp [hℓ_rpos.ne', hk_rpos.ne', hs1, hs2]
    have hdiff_lim : Tendsto (fun q : ℕ ↦ condSubtreeLeafProb μ t (ℓ q) -
        (((ℓ q - t + 1 : ℕ) : ℝ) * leafProb μ (ℓ q - t + 1) * leafProb μ t) /
          ((ℓ q : ℝ) * leafProb μ (ℓ q))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ herr_lim
      filter_upwards [eventually_ge_atTop (max q₀ t)] with q hq
      have hq0 : q₀ ≤ q := (le_max_left q₀ t).trans hq
      have hqt : t ≤ q := (le_max_right q₀ t).trans hq
      have htl : t ≤ ℓ q := by dsimp [ℓ]; nlinarith
      simpa only [Real.norm_eq_abs, ℓ] using hexp q hq0 t ht htl
    have hres := hdiff_lim.add hR_lim
    rw [zero_add] at hres
    simpa only [sub_add_cancel, ℓ, d] using hres

/-- **Theorem 2(i) (repaired, aperiodic form)**: when `IsAperiodicBranching μ`,
$\lim_{\ell \to \infty} \mathbb{P}(\mathcal{L} = t \mid L = \ell) = \mathbb{P}(L = t)$ for every
fixed $t \ge 1$. -/
theorem theorem2_part1_aperiodic (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    (haper : IsAperiodicBranching μ) {t : ℕ} (ht : 1 ≤ t) :
    Tendsto (fun ℓ : ℕ ↦ condSubtreeLeafProb μ t ℓ) atTop (𝓝 (leafProb μ t)) := by
  have ht1 := theorem2_part1 μ hp0 h2 ht
  simp only [walkPeriod_auxWalkMeasure_eq_one μ hp0 haper, one_mul] at ht1
  exact (tendsto_add_atTop_iff_nat 1).mp ht1

/-- **Theorem 2(i) (tightness, general critical lattice-period form)**: for any critical
finite-variance offspring distribution `μ` with $0 < p_0$, the conditional subtree leaf
distributions $\{\mathbb{P}(\mathcal{L} = \cdot \mid L = \ell)\}$ over $\ell \ge 1$ with
$\mathbb{P}(L = \ell) > 0$ are tight (even when $p_1 > 0$). -/
theorem theorem2_part1_tight (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∀ ε > 0, ∃ K : ℕ, ∀ ℓ : ℕ, 1 ≤ ℓ → 0 < leafProb μ ℓ →
      1 - ε ≤ ∑ t ∈ Finset.Icc 1 K, condSubtreeLeafProb μ t ℓ := by
  intro ε hε
  have hprob := isProbabilityMeasure_auxWalkMeasure μ hp0
  let d := walkPeriod (auxWalkMeasure μ)
  have hd_pos : 0 < d := walkPeriod_pos (integral_auxWalkMeasure_eq_one μ hp0)
  have hsum1 := (hasSum_leafProb_eq_one μ).tendsto_sum_nat
  have hIcc_tendsto :
      Tendsto (fun K : ℕ ↦ ∑ t ∈ Finset.Icc 1 K, leafProb μ t) atTop (𝓝 1) := by
    refine (hsum1.comp (tendsto_add_atTop_nat 1)).congr fun K ↦ ?_
    dsimp only [Function.comp_apply]
    have hrange : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), leafProb_zero, zero_add]
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (hIcc_tendsto.eventually (lt_mem_nhds (by linarith : 1 - ε / 2 < 1)))
  have hfin_lim : ∀ s : Finset ℕ, (∀ t ∈ s, 1 ≤ t) →
      Tendsto (fun q : ℕ ↦ ∑ t ∈ s, condSubtreeLeafProb μ t (d * q + 1))
        atTop (𝓝 (∑ t ∈ s, leafProb μ t)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs; simp_rw [Finset.sum_insert ha]
      exact (theorem2_part1 μ hp0 h2 (hs a (Finset.mem_insert_self a s))).add
        (ih fun t ht ↦ hs t (Finset.mem_insert_of_mem ht))
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.mp
    ((hfin_lim (Finset.Icc 1 K₀) fun t ht ↦ (Finset.mem_Icc.mp ht).1).eventually
      (lt_mem_nhds (hK₀ K₀ le_rfl)))
  refine ⟨max K₀ (d * q₀ + 1), fun ℓ hℓ1 hℓ_pos ↦ ?_⟩
  have hmono_of : ∀ {M : ℕ}, M ≤ max K₀ (d * q₀ + 1) →
      ∑ t ∈ Finset.Icc 1 M, condSubtreeLeafProb μ t ℓ ≤
        ∑ t ∈ Finset.Icc 1 (max K₀ (d * q₀ + 1)), condSubtreeLeafProb μ t ℓ :=
    fun hM ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hM)
      (fun t _ _ ↦ condSubtreeLeafProb_nonneg μ t ℓ)
  have hd_dvd : d ∣ (ℓ - 1) := by
    by_contra hndvd
    have hz := convolutionPower_real_eq_zero_of_not_dvd (auxWalkMeasure μ) (n := ℓ) (m := ℓ - 1)
      hndvd
    rw [leafProb_eq_div_convolutionPower μ hp0 hℓ1, hz, zero_div] at hℓ_pos
    exact lt_irrefl 0 hℓ_pos
  obtain ⟨q, hq_eq⟩ := hd_dvd
  have hℓ_eq : ℓ = d * q + 1 := by omega
  by_cases hbig : q₀ ≤ q
  · have hq_bd := hq₀ q hbig
    rw [← hℓ_eq] at hq_bd
    linarith [hmono_of (le_max_left K₀ (d * q₀ + 1))]
  · have hℓ_le : ℓ ≤ d * q₀ + 1 := by rw [hℓ_eq]; nlinarith
    have h1 := sum_condSubtreeLeafProb_eq_one μ hℓ_pos
    linarith [hmono_of (le_trans hℓ_le (le_max_right K₀ (d * q₀ + 1)))]

/-- **Theorem 2(i) (tightness, aperiodic form)**: when `IsAperiodicBranching μ`, there exists
$\ell_0 \ge 1$ such that the conditional subtree leaf distributions
$\{\mathbb{P}(\mathcal{L} = \cdot \mid L = \ell)\}_{\ell \ge \ell_0}$ are tight. -/
theorem theorem2_part1_tight_aperiodic (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    (haper : IsAperiodicBranching μ) :
    ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∀ ε > 0, ∃ K : ℕ, ∀ ℓ ≥ ℓ₀,
      1 - ε ≤ ∑ t ∈ Finset.Icc 1 K, condSubtreeLeafProb μ t ℓ := by
  obtain ⟨c₀, hc₀, _, _, q₀, _, hlo⟩ := exists_leafProb_bounds μ hp0 h2
  have hd1 := walkPeriod_auxWalkMeasure_eq_one μ hp0 haper
  refine ⟨q₀ + 1, by omega, fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := theorem2_part1_tight μ hp0 h2 ε hε
  refine ⟨K, fun ℓ hℓ ↦ hK ℓ (by omega) ?_⟩
  have hq : q₀ ≤ ℓ - 1 := by omega
  have hℓ_eq : walkPeriod (auxWalkMeasure μ) * (ℓ - 1) + 1 = ℓ := by rw [hd1]; omega
  have hℓ_lo := hlo (ℓ - 1) hq
  dsimp only at hℓ_lo
  rw [hℓ_eq] at hℓ_lo
  have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < ℓ)) _
  exact lt_of_lt_of_le (div_pos hc₀ hℓ_rpos) hℓ_lo

/-- Tail probability $\mathbb{P}(\mathcal{L} > \tau \mid L = \ell) =
\sum_{t = \tau + 1}^{\ell} \mathbb{P}(\mathcal{L} = t \mid L = \ell)$. -/
@[expose] noncomputable def condSubtreeLeafTailProb (μ : Measure ℕ) (τ ℓ : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ioc τ ℓ, condSubtreeLeafProb μ t ℓ

/-- Definitional unfolding of `condSubtreeLeafTailProb`. -/
theorem condSubtreeLeafTailProb_def (μ : Measure ℕ) (τ ℓ : ℕ) :
    condSubtreeLeafTailProb μ τ ℓ = ∑ t ∈ Finset.Ioc τ ℓ, condSubtreeLeafProb μ t ℓ := rfl

/-- When $0 < \mathbb{P}(L = \ell)$ and $\tau \le \ell$,
$\mathbb{P}(\mathcal{L} > \tau \mid L = \ell) = 1 - \sum_{t = 1}^{\tau} \mathbb{P}(\mathcal{L} = t
\mid L = \ell)$. -/
theorem condSubtreeLeafTailProb_eq_one_sub (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {τ ℓ : ℕ} (hℓ : 0 < leafProb μ ℓ) (hτ : τ ≤ ℓ) :
    condSubtreeLeafTailProb μ τ ℓ =
      1 - ∑ t ∈ Finset.Icc 1 τ, condSubtreeLeafProb μ t ℓ := by
  have hsplit : Finset.Icc 1 ℓ = Finset.Icc 1 τ ∪ Finset.Ioc τ ℓ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 τ) (Finset.Ioc τ ℓ) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hsum1 := sum_condSubtreeLeafProb_eq_one μ hℓ
  rw [hsplit, Finset.sum_union hdisj, ← condSubtreeLeafTailProb_def] at hsum1
  linarith

private lemma sum_Icc_inv_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ t ∈ Finset.Icc 1 N, (1 / (t : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : 1 ≤ 1 + k := by omega
    have hIcc : Finset.Icc 1 (1 + (k + 1)) = insert (1 + (k + 1)) (Finset.Icc 1 (1 + k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 + (k + 1)) ∉ Finset.Icc 1 (1 + k) := by simp
    rw [hIcc, Finset.sum_insert hnot]
    let a : ℝ := ((1 + k : ℕ) : ℝ)
    let b : ℝ := ((1 + (k + 1) : ℕ) : ℝ)
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have hab : b = a + 1 := by dsimp [a, b]; push_cast; ring
    have hlog_step : 1 / b ≤ Real.log b - Real.log a := by
      have h1 : a / b ≤ Real.exp (-1 / b) := by
        have h2 := Real.add_one_le_exp (-1 / b)
        have h3 : a / b = -1 / b + 1 := by rw [hab]; field_simp [hb_pos.ne']; ring
        linarith
      have hlog := Real.log_le_log (div_pos ha_pos hb_pos) h1
      rw [Real.log_div ha_pos.ne' hb_pos.ne', Real.log_exp] at hlog
      linarith [show -1 / b = -(1 / b) by ring]
    have ih' := ih hle
    change 1 / b + ∑ t ∈ Finset.Icc 1 (1 + k), 1 / (t : ℝ) ≤ 1 + Real.log b
    linarith

private lemma log_le_eight_mul_rpow_one_eighth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
  have hr_pos : 0 < x ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hx _
  have hlog_pow : Real.log x = 8 * Real.log (x ^ (1 / 8 : ℝ)) := by
    rw [Real.log_rpow hx]; ring
  have hle1 : Real.log (x ^ (1 / 8 : ℝ)) ≤ x ^ (1 / 8 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hr_pos]
  linarith

/-- **Theorem 2(ii) (repaired)**: for $\tau = \lfloor \ell^{1/2} / \log^2 \ell \rfloor$ along
$\ell = d q + 1$, $\mathbb{P}(\mathcal{L} > \tau \mid L = \ell) \le C \ell^{-1/4} \log \ell$
for sufficiently large $q$. -/
theorem theorem2_part2 (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∃ C > 0, ∃ q₀ : ℕ, ∀ q ≥ q₀,
      let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
      let τ := Nat.floor (Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2)
      condSubtreeLeafTailProb μ τ ℓ ≤
        C * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) := by
  have hprob := isProbabilityMeasure_auxWalkMeasure μ hp0
  have hd_pos : 0 < walkPeriod (auxWalkMeasure μ) :=
    walkPeriod_pos (integral_auxWalkMeasure_eq_one μ hp0)
  obtain ⟨C₁, hC₁, q₁, hexp⟩ := exists_bound_condSubtreeLeafProb_sub_explicit μ hp0 h2
  obtain ⟨C₂, hC₂, q₂, hrat⟩ := exists_uniform_ratio_bound_convolutionPower
    (auxWalkMeasure_real_zero_pos μ hp0) (integral_auxWalkMeasure_eq_one μ hp0)
    (integrable_sq_auxWalkMeasure μ hp0 h2)
  obtain ⟨C₃, hC₃, htail⟩ := exists_leafProb_tail_bound μ hp0 h2
  obtain ⟨q₃, hint_all⟩ := exists_large_q_vertexCount_integrable μ hp0 h2
  let C : ℝ := 2 * C₁ + 2 * C₂ + 2 * C₃
  refine ⟨C, by positivity, max (max (max q₁ q₂) q₃) (128 ^ 8), fun q hq ↦ ?_⟩
  dsimp only; let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
  let τ := Nat.floor (Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2)
  have hq1 : q₁ ≤ q := (((le_max_left q₁ q₂).trans (le_max_left _ q₃)).trans
    (le_max_left _ _)).trans hq
  have hq2 : q₂ ≤ q := (((le_max_right q₁ q₂).trans (le_max_left _ q₃)).trans
    (le_max_left _ _)).trans hq
  have hq3 : q₃ ≤ q := ((le_max_right _ q₃).trans (le_max_left _ _)).trans hq
  have hq_big : 128 ^ 8 ≤ q := (le_max_right _ _).trans hq
  obtain ⟨_, hleaf_pos, _, _⟩ := hint_all q hq3
  have hℓ_big : 128 ^ 8 ≤ ℓ := by dsimp [ℓ]; nlinarith
  have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hℓ_rpos
  have hr14_pos : 0 < (ℓ : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hℓ_rpos _
  have hr18_pos : 0 < (ℓ : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hℓ_rpos _
  have hr18_ge : (128 : ℝ) ≤ (ℓ : ℝ) ^ (1 / 8 : ℝ) := by
    have h128 : (128 : ℝ) = ((128 : ℝ) ^ 8) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h128]; exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hℓ_big) (by norm_num)
  have hlog_ge2 : 2 ≤ Real.log (ℓ : ℝ) := by
    have hexp2 : Real.exp 2 ≤ (ℓ : ℝ) := by
      have h1 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num)
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ ≤ 3 * 3 := mul_le_mul h1 h1 (Real.exp_pos _).le (by norm_num)
        _ ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 9 ≤ ℓ)
    rwa [Real.le_log_iff_exp_le hℓ_rpos]
  have hlog_pos : 0 < Real.log (ℓ : ℝ) := by linarith
  have hy_ge2 : 2 ≤ Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2 := by
    have hlog_bd : Real.log (ℓ : ℝ) ≤ 8 * (ℓ : ℝ) ^ (1 / 8 : ℝ) :=
      log_le_eight_mul_rpow_one_eighth hℓ_rpos
    have hlog_sq : Real.log (ℓ : ℝ) ^ 2 ≤ 64 * (ℓ : ℝ) ^ (1 / 4 : ℝ) := by
      have hsq1 : Real.log (ℓ : ℝ) ^ 2 ≤ (8 * (ℓ : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlog_pos.le hlog_bd 2
      have hpow : ((ℓ : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (ℓ : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ_rpos.le]; norm_num
      linarith [show (8 * (ℓ : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = 64 * ((ℓ : ℝ) ^ (1 / 8 : ℝ)) ^ 2 by ring]
    have hsqrt_eq : Real.sqrt (ℓ : ℝ) = (ℓ : ℝ) ^ (1 / 4 : ℝ) * (ℓ : ℝ) ^ (1 / 8 : ℝ) *
        (ℓ : ℝ) ^ (1 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hℓ_rpos, ← Real.rpow_add hℓ_rpos]; norm_num
    rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
    have h128_mul : (128 : ℝ) ≤ (ℓ : ℝ) ^ (1 / 8 : ℝ) * (ℓ : ℝ) ^ (1 / 8 : ℝ) := by
      calc (128 : ℝ) = 128 * 1 := by ring
        _ ≤ (ℓ : ℝ) ^ (1 / 8 : ℝ) * (ℓ : ℝ) ^ (1 / 8 : ℝ) :=
            mul_le_mul hr18_ge (by linarith) zero_le_one hr18_pos.le
    calc 2 * Real.log (ℓ : ℝ) ^ 2 ≤ 2 * (64 * (ℓ : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ = (ℓ : ℝ) ^ (1 / 4 : ℝ) * 128 := by ring
      _ ≤ (ℓ : ℝ) ^ (1 / 4 : ℝ) * ((ℓ : ℝ) ^ (1 / 8 : ℝ) * (ℓ : ℝ) ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left h128_mul hr14_pos.le
      _ = Real.sqrt (ℓ : ℝ) := by rw [hsqrt_eq]; ring
  have hτ_ge2 : 2 ≤ τ := Nat.le_floor hy_ge2
  have hτ_pos : 0 < (τ : ℝ) := by positivity
  have hτ_le_sqrt : (τ : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
    have h1 : (τ : ℝ) ≤ Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2 := Nat.floor_le (by positivity)
    have hlog_sq_ge1 : 1 ≤ Real.log (ℓ : ℝ) ^ 2 := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ Real.log (ℓ : ℝ) * Real.log (ℓ : ℝ) :=
            mul_le_mul (by linarith) (by linarith) zero_le_one hlog_pos.le
        _ = Real.log (ℓ : ℝ) ^ 2 := by ring
    exact h1.trans (div_le_self hsqrt_pos.le hlog_sq_ge1)
  have hτ_le_half : τ ≤ ℓ / 2 := by
    have hsqrt_le_half : Real.sqrt (ℓ : ℝ) ≤ (ℓ : ℝ) / 2 := by
      have hsq := Real.mul_self_sqrt hℓ_rpos.le
      have hs4 : (4 : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
        have h16 : (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h16]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 16 ≤ ℓ))
      have h4le : 4 * Real.sqrt (ℓ : ℝ) ≤ Real.sqrt (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) :=
        mul_le_mul_of_nonneg_right hs4 hsqrt_pos.le
      linarith
    have h2τ : 2 * (τ : ℝ) ≤ (ℓ : ℝ) := by linarith
    have h2τ_nat : 2 * τ ≤ ℓ := by exact_mod_cast h2τ
    omega
  have hτ_le_ℓ : τ ≤ ℓ := le_trans hτ_le_half (Nat.div_le_self ℓ 2)
  rw [condSubtreeLeafTailProb_eq_one_sub μ hleaf_pos hτ_le_ℓ]
  let R : ℕ → ℝ := fun t ↦ (((ℓ - t + 1 : ℕ) : ℝ) * leafProb μ (ℓ - t + 1) * leafProb μ t) /
    ((ℓ : ℝ) * leafProb μ ℓ)
  have hS1 : |∑ t ∈ Finset.Icc 1 τ, (condSubtreeLeafProb μ t ℓ - R t)| ≤
      2 * C₁ * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) := by
    calc |∑ t ∈ Finset.Icc 1 τ, (condSubtreeLeafProb μ t ℓ - R t)|
        ≤ ∑ t ∈ Finset.Icc 1 τ, |condSubtreeLeafProb μ t ℓ - R t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.Icc 1 τ, C₁ / ((ℓ : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ)) :=
          Finset.sum_le_sum fun t ht ↦ by
            rw [Finset.mem_Icc] at ht
            exact hexp q hq1 t ht.1 (ht.2.trans hτ_le_ℓ)
      _ = (C₁ / (ℓ : ℝ) ^ (1 / 4 : ℝ)) * ∑ t ∈ Finset.Icc 1 τ, (1 / (t : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ ≤ (C₁ / (ℓ : ℝ) ^ (1 / 4 : ℝ)) * (1 + Real.log (τ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log (by omega)) (by positivity)
      _ ≤ (C₁ / (ℓ : ℝ) ^ (1 / 4 : ℝ)) * (2 * Real.log (ℓ : ℝ)) := by
          have hlog_τ : Real.log (τ : ℝ) ≤ Real.log (ℓ : ℝ) :=
            Real.log_le_log hτ_pos (by exact_mod_cast hτ_le_ℓ)
          gcongr; linarith
      _ = 2 * C₁ * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) := by ring
  have hS2 : |∑ t ∈ Finset.Icc 1 τ, (R t - leafProb μ t)| ≤
      2 * C₂ * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) := by
    calc |∑ t ∈ Finset.Icc 1 τ, (R t - leafProb μ t)|
        ≤ ∑ t ∈ Finset.Icc 1 τ, |R t - leafProb μ t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.Icc 1 τ, (2 * C₂ / Real.sqrt (ℓ : ℝ)) * leafProb μ t := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [Finset.mem_Icc] at ht
          by_cases hlt0 : leafProb μ t = 0
          · simp [R, hlt0]
          · have hd_dvd_t : walkPeriod (auxWalkMeasure μ) ∣ (t - 1) := by
              by_contra hndvd
              have hz := convolutionPower_real_eq_zero_of_not_dvd (auxWalkMeasure μ)
                (n := t) (m := t - 1) hndvd
              rw [leafProb_eq_div_convolutionPower μ hp0 ht.1, hz, zero_div] at hlt0
              exact hlt0 rfl
            have hconv := hrat q hq2 t ht.1 (ht.2.trans hτ_le_half) hd_dvd_t
            dsimp only at hconv
            have hR_rew : R t - leafProb μ t =
                (((auxWalkMeasure μ).convolutionPower (ℓ - t + 1)).real {ℓ - t} /
                  ((auxWalkMeasure μ).convolutionPower ℓ).real {ℓ - 1} - 1) *
                  leafProb μ t := by
              dsimp [R]
              have hk_ge1 : 1 ≤ ℓ - t + 1 := by omega
              rw [leafProb_eq_div_convolutionPower μ hp0 hk_ge1,
                leafProb_eq_div_convolutionPower μ hp0 (by omega : 1 ≤ ℓ),
                show ℓ - t + 1 - 1 = ℓ - t by omega]
              have hk_ne : ((ℓ - t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              have hconv_ℓ_ne : ((auxWalkMeasure μ).convolutionPower ℓ).real {ℓ - 1} ≠ 0 := by
                intro hz; rw [leafProb_eq_div_convolutionPower μ hp0 (by omega : 1 ≤ ℓ), hz,
                  zero_div] at hleaf_pos; exact lt_irrefl 0 hleaf_pos
              field_simp [hk_ne, hℓ_rpos.ne', hconv_ℓ_ne]
            have hR_rew' : (((auxWalkMeasure μ).convolutionPower (ℓ - t + 1)).real {ℓ - t} /
                  ((auxWalkMeasure μ).convolutionPower ℓ).real {ℓ - 1} - 1) =
                (((auxWalkMeasure μ).convolutionPower (ℓ - t + 1)).real {ℓ - t + 1 - 1} /
                  ((auxWalkMeasure μ).convolutionPower ℓ).real {ℓ - 1} - 1) := by
              rw [show ℓ - t + 1 - 1 = ℓ - t by omega]
            rw [hR_rew, hR_rew', abs_mul, abs_of_nonneg (leafProb_nonneg μ t)]
            have ht_le_sqrt : (t : ℝ) / (ℓ : ℝ) ≤ 1 / Real.sqrt (ℓ : ℝ) := by
              have ht_le : (t : ℝ) ≤ Real.sqrt (ℓ : ℝ) :=
                (Nat.cast_le.mpr ht.2).trans hτ_le_sqrt
              have hsq := Real.mul_self_sqrt hℓ_rpos.le
              calc (t : ℝ) / (ℓ : ℝ) ≤ Real.sqrt (ℓ : ℝ) / (ℓ : ℝ) :=
                    div_le_div_of_nonneg_right ht_le hℓ_rpos.le
                _ = 1 / Real.sqrt (ℓ : ℝ) := by
                    field_simp [hℓ_rpos.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hℓ_rpos.le]
            refine mul_le_mul_of_nonneg_right (hconv.trans ?_) (leafProb_nonneg μ t)
            calc C₂ * ((t : ℝ) / (ℓ : ℝ) + 1 / Real.sqrt (ℓ : ℝ))
                ≤ C₂ * (1 / Real.sqrt (ℓ : ℝ) + 1 / Real.sqrt (ℓ : ℝ)) := by gcongr
              _ = 2 * C₂ / Real.sqrt (ℓ : ℝ) := by ring
      _ = (2 * C₂ / Real.sqrt (ℓ : ℝ)) * ∑ t ∈ Finset.Icc 1 τ, leafProb μ t := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * C₂ / Real.sqrt (ℓ : ℝ)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : ∑ t ∈ Finset.Icc 1 τ, leafProb μ t ≤
              ∑ t ∈ Finset.range (τ + 1), leafProb μ t :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
              rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega)
              (fun _ _ _ ↦ leafProb_nonneg μ _)
          exact hsub.trans (((hasSum_leafProb_eq_one μ).summable.sum_le_tsum
            (Finset.range (τ + 1)) (fun _ _ ↦ leafProb_nonneg μ _)).trans_eq
            (hasSum_leafProb_eq_one μ).tsum_eq)
      _ ≤ 2 * C₂ * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [mul_one]
          let r := (ℓ : ℝ) ^ (1 / 4 : ℝ)
          have hr_ge1 : 1 ≤ r :=
            Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ ℓ)) (by norm_num)
          have hr4 : r ^ 4 = (ℓ : ℝ) := rpow_one_fourth_pow_four hℓ_rpos.le
          have hsq : Real.sqrt (ℓ : ℝ) = r ^ 2 := by
            rw [← hr4, show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg r)]
          have h1 : 1 / Real.sqrt (ℓ : ℝ) ≤ Real.log (ℓ : ℝ) / r := by
            have hle2 : 1 ≤ Real.log (ℓ : ℝ) * r := by
              have h_one : (1 : ℝ) ≤ Real.log (ℓ : ℝ) := by linarith
              calc (1 : ℝ) = 1 * 1 := by ring
                _ ≤ Real.log (ℓ : ℝ) * r := mul_le_mul h_one hr_ge1 zero_le_one (by positivity)
            rw [hsq, div_le_div_iff₀ (sq_pos_of_pos hr14_pos) hr14_pos]
            calc 1 * r = 1 * r := rfl
              _ ≤ (Real.log (ℓ : ℝ) * r) * r :=
                  mul_le_mul_of_nonneg_right hle2 (by positivity)
              _ = Real.log (ℓ : ℝ) * r ^ 2 := by ring
          calc 2 * C₂ / Real.sqrt (ℓ : ℝ) = (2 * C₂) * (1 / Real.sqrt (ℓ : ℝ)) := by ring
            _ ≤ (2 * C₂) * (Real.log (ℓ : ℝ) / r) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 2 * C₂ * (Real.log (ℓ : ℝ) / r) := by ring
  have hS3 : |1 - ∑ t ∈ Finset.Icc 1 τ, leafProb μ t| ≤
      2 * C₃ * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) := by
    have hsum1 : ∑' t : ℕ, leafProb μ t = 1 := (hasSum_leafProb_eq_one μ).tsum_eq
    have hsplit_tsum : (∑' t : ℕ, leafProb μ t) =
        (∑ t ∈ Finset.range (τ + 1), leafProb μ t) +
          ∑' t : ℕ, if τ < t then leafProb μ t else 0 := by
      have hsumm := (hasSum_leafProb_eq_one μ).summable
      have hpart := hsumm.sum_add_tsum_nat_add (τ + 1)
      have htail_summ : Summable fun t : ℕ ↦ if τ < t then leafProb μ t else 0 :=
        hsumm.of_nonneg_of_le (fun t ↦ by split_ifs <;> [exact leafProb_nonneg μ t; exact le_rfl])
          (fun t ↦ by split_ifs <;> [exact le_rfl; exact leafProb_nonneg μ t])
      have htail_eq : (∑' k : ℕ, leafProb μ (k + (τ + 1))) =
          ∑' t : ℕ, if τ < t then leafProb μ t else 0 := by
        have h0 : ∑ i ∈ Finset.range (τ + 1), (if τ < i then leafProb μ i else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by have := Finset.mem_range.mp hi; omega)
        have h1 := (htail_summ.sum_add_tsum_nat_add (τ + 1)).symm
        rw [h0, zero_add] at h1
        rw [h1]
        exact tsum_congr fun k ↦ (ite_eq_left (by omega : τ < k + (τ + 1))).symm
      rw [← hpart, htail_eq]
    have hrange_eq : ∑ t ∈ Finset.range (τ + 1), leafProb μ t =
        ∑ t ∈ Finset.Icc 1 τ, leafProb μ t := by
      rw [Finset.sum_range_succ', leafProb_zero, add_zero]
      have hIcc : Finset.Icc 1 τ = (Finset.range τ).image (fun k ↦ k + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun hx ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ by omega⟩
      rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
    have hdiff_tail : 1 - ∑ t ∈ Finset.Icc 1 τ, leafProb μ t =
        ∑' t : ℕ, if τ < t then leafProb μ t else 0 := by linarith [hsum1, hsplit_tsum, hrange_eq]
    have htail_nn : 0 ≤ ∑' t : ℕ, if τ < t then leafProb μ t else 0 :=
      tsum_nonneg fun t ↦ by split_ifs <;> [exact leafProb_nonneg μ t; exact le_rfl]
    rw [hdiff_tail, abs_of_nonneg htail_nn]
    have hτ_low : (Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2) / 2 ≤ (τ : ℝ) := by
      have hgt : Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2 - 1 < (τ : ℝ) :=
        Nat.sub_one_lt_floor _
      linarith
    have hsqrt_τ : Real.sqrt (ℓ : ℝ) ^ (1 / 2 : ℝ) / (Real.sqrt 2 * Real.log (ℓ : ℝ)) ≤
        Real.sqrt (τ : ℝ) := by
      have h1 : Real.sqrt ((Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2) / 2) ≤ Real.sqrt (τ : ℝ) :=
        Real.sqrt_le_sqrt hτ_low
      have h2' : Real.sqrt ((Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2) / 2) =
          Real.sqrt (ℓ : ℝ) ^ (1 / 2 : ℝ) / (Real.sqrt 2 * Real.log (ℓ : ℝ)) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_div hsqrt_pos.le, Real.sqrt_sq hlog_pos.le,
          Real.sqrt_eq_rpow]
        ring
      rwa [h2'] at h1
    have hsqrt_pow_eq : Real.sqrt (ℓ : ℝ) ^ (1 / 2 : ℝ) = (ℓ : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hℓ_rpos.le]; norm_num
    rw [hsqrt_pow_eq] at hsqrt_τ
    have hsqrt_τ_pos : 0 < Real.sqrt (τ : ℝ) := Real.sqrt_pos.mpr hτ_pos
    calc (∑' t : ℕ, if τ < t then leafProb μ t else 0)
        ≤ C₃ / Real.sqrt (τ : ℝ) := htail τ (by omega)
      _ ≤ C₃ / ((ℓ : ℝ) ^ (1 / 4 : ℝ) / (Real.sqrt 2 * Real.log (ℓ : ℝ))) :=
          div_le_div_of_nonneg_left hC₃.le (by positivity) hsqrt_τ
      _ = (C₃ * Real.sqrt 2) * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [div_div_eq_mul_div]; ring
      _ ≤ (2 * C₃) * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) := by
          have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
            rw [← Real.sqrt_sq (zero_le_two : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt2_le hC₃.le)
            (div_nonneg hlog_pos.le hr14_pos.le)).trans_eq (by ring)
  have htot_eq : 1 - ∑ t ∈ Finset.Icc 1 τ, condSubtreeLeafProb μ t ℓ =
      (1 - ∑ t ∈ Finset.Icc 1 τ, leafProb μ t) -
        (∑ t ∈ Finset.Icc 1 τ, (condSubtreeLeafProb μ t ℓ - R t)) -
        (∑ t ∈ Finset.Icc 1 τ, (R t - leafProb μ t)) := by
    simp_rw [Finset.sum_sub_distrib]; ring
  have htail_nn : 0 ≤ 1 - ∑ t ∈ Finset.Icc 1 τ, condSubtreeLeafProb μ t ℓ := by
    rw [← condSubtreeLeafTailProb_eq_one_sub μ hleaf_pos hτ_le_ℓ, condSubtreeLeafTailProb_def]
    exact Finset.sum_nonneg fun t _ ↦ condSubtreeLeafProb_nonneg μ t ℓ
  rw [← abs_of_nonneg htail_nn, htot_eq]
  have htri1 : |(1 - ∑ t ∈ Finset.Icc 1 τ, leafProb μ t) -
        (∑ t ∈ Finset.Icc 1 τ, (condSubtreeLeafProb μ t ℓ - R t)) -
        (∑ t ∈ Finset.Icc 1 τ, (R t - leafProb μ t))| ≤
      |1 - ∑ t ∈ Finset.Icc 1 τ, leafProb μ t| +
        |∑ t ∈ Finset.Icc 1 τ, (condSubtreeLeafProb μ t ℓ - R t)| +
        |∑ t ∈ Finset.Icc 1 τ, (R t - leafProb μ t)| := by
    calc |(1 - ∑ t ∈ Finset.Icc 1 τ, leafProb μ t) -
            (∑ t ∈ Finset.Icc 1 τ, (condSubtreeLeafProb μ t ℓ - R t)) -
            (∑ t ∈ Finset.Icc 1 τ, (R t - leafProb μ t))|
        ≤ |(1 - ∑ t ∈ Finset.Icc 1 τ, leafProb μ t) -
            (∑ t ∈ Finset.Icc 1 τ, (condSubtreeLeafProb μ t ℓ - R t))| +
          |∑ t ∈ Finset.Icc 1 τ, (R t - leafProb μ t)| := abs_sub _ _
      _ ≤ |1 - ∑ t ∈ Finset.Icc 1 τ, leafProb μ t| +
          |∑ t ∈ Finset.Icc 1 τ, (condSubtreeLeafProb μ t ℓ - R t)| +
          |∑ t ∈ Finset.Icc 1 τ, (R t - leafProb μ t)| := by
          linarith [abs_sub (1 - ∑ t ∈ Finset.Icc 1 τ, leafProb μ t)
            (∑ t ∈ Finset.Icc 1 τ, (condSubtreeLeafProb μ t ℓ - R t))]
  calc |(1 - ∑ t ∈ Finset.Icc 1 τ, leafProb μ t) -
          (∑ t ∈ Finset.Icc 1 τ, (condSubtreeLeafProb μ t ℓ - R t)) -
          (∑ t ∈ Finset.Icc 1 τ, (R t - leafProb μ t))|
      ≤ 2 * C₃ * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) +
          2 * C₁ * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) +
          2 * C₂ * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) := by linarith
    _ = C * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) := by dsimp [C]; ring

/-- **Theorem 2(ii) (repaired, aperiodic form)**: when `IsAperiodicBranching μ`,
$\mathbb{P}(\mathcal{L} > \lfloor \ell^{1/2} / \log^2 \ell \rfloor \mid L = \ell) \le
C \ell^{-1/4} \log \ell$ for all sufficiently large $\ell$. -/
theorem theorem2_part2_aperiodic (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    (haper : IsAperiodicBranching μ) :
    ∃ C > 0, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀,
      let τ := Nat.floor (Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2)
      condSubtreeLeafTailProb μ τ ℓ ≤
        C * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) := by
  obtain ⟨C, hC, q₀, hbd⟩ := theorem2_part2 μ hp0 h2
  have hd1 := walkPeriod_auxWalkMeasure_eq_one μ hp0 haper
  refine ⟨C, hC, q₀ + 1, fun ℓ hℓ ↦ ?_⟩
  have h1 := hbd (ℓ - 1) (by omega)
  have hℓ_eq : walkPeriod (auxWalkMeasure μ) * (ℓ - 1) + 1 = ℓ := by rw [hd1]; omega
  simpa only [hℓ_eq] using h1

end Papers.arxiv_2305_03690
