module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Ochal, Wiktor Prządka, Mircea Sofonea,
   and Domingo A. Tarzia, "Modelling, Analysis and Numerical Simulation of a Spring-Rods System
   with Unilateral Constraints", arXiv:2309.04365 (v1), https://arxiv.org/abs/2309.04365.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.Variational.Quasivariational.Basic
public import Papers.arxiv_2309_04365.ModelAndSpaces

/-!
# Unique Weak Solvability of the Spring-Rods Contact Problem

This file formalizes Section 4 of Anna Ochal, Wiktor Prządka, Mircea Sofonea, and
Domingo A. Tarzia, *Modelling, Analysis and Numerical Simulation of a Spring-Rods System with
Unilateral Constraints* (`arXiv:2309.04365v1`), together with the linear elasticity and
piecewise-linear spring realizations and the sharp strong-monotonicity repair under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2309_04365.linearElasticityLaw`,
  `Papers.arxiv_2309_04365.isElasticityLawOn_linearElasticityLaw`:
  homogeneous linear Hookean elasticity law `ℱ(x, r) = E r` (`E > 0`) as an instance of
  `IsElasticityLawOn`.
* `Papers.arxiv_2309_04365.piecewiseLinearSpring`,
  `Papers.arxiv_2309_04365.isSpringLaw_piecewiseLinearSpring`:
  asymmetric piecewise-linear spring reaction law `\eqref{pp}` with compression stiffness `k₁ > 0`
  and extension stiffness `k₂ > 0`, realizing `IsSpringLaw` with `L_p = max {k₁, k₂}`.
* `Papers.arxiv_2309_04365.stronglyMonotone_elasticityOp`,
  `Papers.arxiv_2309_04365.lipschitz_elasticityOp`,
  `Papers.arxiv_2309_04365.not_stronglyMonotone_elasticityOp_add`:
  strong monotonicity with sharp coercivity constant `min {m₁, m₂}`, `(M₁ + M₂)`-Lipschitz
  continuity of `A` (`\eqref{Am}`), and counterexample to the paper's `m₁ + m₂` constant.
* `Papers.arxiv_2309_04365.convexOn_springFunctional`,
  `Papers.arxiv_2309_04365.continuous_springFunctional`,
  `Papers.arxiv_2309_04365.lowerSemicontinuous_springFunctional`,
  `Papers.arxiv_2309_04365.springFunctional_four_point_le`:
  convexity, continuity, lower semicontinuity, and the `2 L_p L` four-point cross-difference
  estimate (`\eqref{jab}`) for the spring coupling functional `j` (`\eqref{jm}`).
* `Papers.arxiv_2309_04365.isSpringRodsVariationalSol_iff_isQuasivariationalSol`,
  `Papers.arxiv_2309_04365.existsUnique_isSpringRodsVariationalSol`,
  `Papers.arxiv_2309_04365.IsWeakContactSol`,
  `Papers.arxiv_2309_04365.existsUnique_weakContactSol`:
  equivalence of Problem `𝒫_V` with `Quasivariational.IsQuasivariationalSol`, unique solvability
  Theorem 4 under the sharp smallness condition `2 L_p L < min {m₁, m₂}`, and
  existence and almost-everywhere uniqueness of weak displacement-stress solutions `(u, σ)` to
  Problem `𝒫`.

## Source correspondence

* Section 4, piecewise-linear spring example `\label{pp}`:
  `Papers.arxiv_2309_04365.piecewiseLinearSpring`,
  `Papers.arxiv_2309_04365.isSpringLaw_piecewiseLinearSpring`.
* Section 4, Theorem 4, operator bounds on `A`, four-point inequality `\label{jab}`,
  and weak solution of Problem `𝒫`:
  `Papers.arxiv_2309_04365.stronglyMonotone_elasticityOp`,
  `Papers.arxiv_2309_04365.lipschitz_elasticityOp`,
  `Papers.arxiv_2309_04365.convexOn_springFunctional`,
  `Papers.arxiv_2309_04365.continuous_springFunctional`,
  `Papers.arxiv_2309_04365.lowerSemicontinuous_springFunctional`,
  `Papers.arxiv_2309_04365.springFunctional_four_point_le`,
  `Papers.arxiv_2309_04365.isSpringRodsVariationalSol_iff_isQuasivariationalSol`,
  `Papers.arxiv_2309_04365.existsUnique_isSpringRodsVariationalSol`,
  `Papers.arxiv_2309_04365.IsWeakContactSol`,
  `Papers.arxiv_2309_04365.existsUnique_weakContactSol`.
* Section 6, linear elasticity realization:
  `Papers.arxiv_2309_04365.linearElasticityLaw`,
  `Papers.arxiv_2309_04365.isElasticityLawOn_linearElasticityLaw`.

## Formalization Notes

* In Section 4, equations `(\ref{sm})` and `(Au - Av, u - v)_V \ge (m_1 + m_2)\|u - v\|_V^2`
  (proof of Theorem `\ref{t1}`) state the product coercivity constant as `m_1 + m_2` rather than
  `\min\{m_1, m_2\}`. Since `\|u - v\|_V^2 = \|u_1 - v_1\|_{V_1}^2 + \|u_2 - v_2\|_{V_2}^2` and
  `m_1, m_2 > 0`, `m_1 \|u_1 - v_1\|_{V_1}^2 + m_2 \|u_2 - v_2\|_{V_2}^2` is bounded below by
  `\min\{m_1, m_2\} \|u - v\|_V^2` (and strictly below `(m_1 + m_2)\|u - v\|_V^2` whenever
  `u \ne v`, formalized in `not_stronglyMonotone_elasticityOp_add`). Accordingly,
  `stronglyMonotone_elasticityOp` and `existsUnique_isSpringRodsVariationalSol` use the sharp
  coercivity constant `min m₁ m₂` and smallness condition
  `2 * L_p * maxRodLength a b l < min m₁ m₂`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_04365

open MeasureTheory Set Filter TopologicalSpace PaperLib.Variational
open scoped ENNReal InnerProductSpace

/-! ### Linear elasticity and piecewise-linear spring realizations -/

/-- Homogeneous linear elasticity law `ℱ(x, r) = E r`. -/
@[expose] def linearElasticityLaw (E : ℝ) (_x r : ℝ) : ℝ := E * r

theorem linearElasticityLaw_def (E x r : ℝ) :
    linearElasticityLaw E x r = E * r := rfl

@[simp, grind =]
theorem linearElasticityLaw_apply (E x r : ℝ) :
    linearElasticityLaw E x r = E * r := rfl

/-- Every positive Young modulus `E > 0` defines a Carathéodory elasticity law on `(a, c)` with
strong monotonicity and Lipschitz constants `m = M = E`. -/
theorem isElasticityLawOn_linearElasticityLaw {a c E : ℝ} (hE : 0 < E) :
    IsElasticityLawOn a c E E (linearElasticityLaw E) := by
  refine ⟨hE, hE, fun _ ↦ aestronglyMeasurable_const,
    Eventually.of_forall fun _ r s ↦ ?_,
    Eventually.of_forall fun _ r s ↦ ?_,
    Eventually.of_forall fun _ ↦ by simp⟩
  · simp only [linearElasticityLaw_apply]
    exact le_of_eq (by ring)
  · simp only [linearElasticityLaw_apply]
    rw [← mul_sub, abs_mul, abs_of_pos hE]

/-- Piecewise-linear asymmetric spring reaction law `\eqref{pp}` with compression stiffness
`k₁ > 0` for `r < 2l` and extension stiffness `k₂ > 0` for `r ≥ 2l`. -/
@[expose] def piecewiseLinearSpring (l k₁ k₂ r : ℝ) : ℝ :=
  if r < 2 * l then -k₁ * (r - 2 * l) else -k₂ * (r - 2 * l)

theorem piecewiseLinearSpring_def (l k₁ k₂ r : ℝ) :
    piecewiseLinearSpring l k₁ k₂ r =
      if r < 2 * l then -k₁ * (r - 2 * l) else -k₂ * (r - 2 * l) := rfl

@[simp, grind =]
theorem piecewiseLinearSpring_apply (l k₁ k₂ r : ℝ) :
    piecewiseLinearSpring l k₁ k₂ r =
      if r < 2 * l then -k₁ * (r - 2 * l) else -k₂ * (r - 2 * l) := rfl

/-- Evaluation of `piecewiseLinearSpring` in the compression regime `r < 2l`. -/
theorem piecewiseLinearSpring_apply_of_lt {l k₁ k₂ r : ℝ} (hr : r < 2 * l) :
    piecewiseLinearSpring l k₁ k₂ r = -k₁ * (r - 2 * l) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hr h

/-- Evaluation of `piecewiseLinearSpring` in the extension/equilibrium regime `2l ≤ r`. -/
theorem piecewiseLinearSpring_apply_of_le {l k₁ k₂ r : ℝ} (hr : 2 * l ≤ r) :
    piecewiseLinearSpring l k₁ k₂ r = -k₂ * (r - 2 * l) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hr)

/-- When `0 < k₁` and `0 < k₂`, `piecewiseLinearSpring l k₁ k₂` satisfies `IsSpringLaw`
(`\eqref{pc}`) with Lipschitz constant `L_p = max k₁ k₂`. -/
theorem isSpringLaw_piecewiseLinearSpring {l k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    IsSpringLaw l (max k₁ k₂) (piecewiseLinearSpring l k₁ k₂) := by
  have hmax : 0 < max k₁ k₂ := lt_max_of_lt_left hk₁
  have hk₁_le : k₁ ≤ max k₁ k₂ := le_max_left k₁ k₂
  have hk₂_le : k₂ ≤ max k₁ k₂ := le_max_right k₁ k₂
  have hcross : ∀ r₁ r₂ : ℝ, r₁ < 2 * l → 2 * l ≤ r₂ →
      |piecewiseLinearSpring l k₁ k₂ r₁ - piecewiseLinearSpring l k₁ k₂ r₂| ≤
        max k₁ k₂ * |r₁ - r₂| := by
    intro r₁ r₂ hr₁ hr₂
    rw [piecewiseLinearSpring_apply_of_lt hr₁, piecewiseLinearSpring_apply_of_le hr₂]
    have hnonneg : 0 ≤ -k₁ * (r₁ - 2 * l) - -k₂ * (r₂ - 2 * l) := by nlinarith
    rw [abs_of_nonneg hnonneg, abs_of_neg (by linarith)]
    nlinarith
  refine ⟨hmax, fun r₁ r₂ ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rcases lt_or_ge r₁ (2 * l) with hr₁ | hr₁ <;> rcases lt_or_ge r₂ (2 * l) with hr₂ | hr₂
    · rw [piecewiseLinearSpring_apply_of_lt hr₁, piecewiseLinearSpring_apply_of_lt hr₂]
      have heq : -k₁ * (r₁ - 2 * l) - -k₁ * (r₂ - 2 * l) = -k₁ * (r₁ - r₂) := by ring
      rw [heq, abs_mul, abs_neg, abs_of_pos hk₁]
      exact mul_le_mul_of_nonneg_right hk₁_le (abs_nonneg _)
    · exact hcross r₁ r₂ hr₁ hr₂
    · rw [abs_sub_comm, abs_sub_comm r₁ r₂]
      exact hcross r₂ r₁ hr₂ hr₁
    · rw [piecewiseLinearSpring_apply_of_le hr₁, piecewiseLinearSpring_apply_of_le hr₂]
      have heq : -k₂ * (r₁ - 2 * l) - -k₂ * (r₂ - 2 * l) = -k₂ * (r₁ - r₂) := by ring
      rw [heq, abs_mul, abs_neg, abs_of_pos hk₂]
      exact mul_le_mul_of_nonneg_right hk₂_le (abs_nonneg _)
  · rw [piecewiseLinearSpring_apply_of_lt hr]
    nlinarith
  · rw [piecewiseLinearSpring_apply_of_le hr.le]
    nlinarith

/-! ### Strong monotonicity and Lipschitz continuity of `elasticityOp` -/

private theorem memLp_integrable_mul {α β : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo α β)))
    (hg : MemLp g 2 (volume.restrict (Ioo α β))) :
    Integrable (fun x ↦ f x * g x) (volume.restrict (Ioo α β)) :=
  hf.integrable_mul hg

private theorem inner_elasticityOp_sub_eq {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂)
    (u v w : SpringRodsSpace a b l ha hb) :
    ⟪elasticityOp ha hb hF₁ hF₂ u - elasticityOp ha hb hF₁ hF₂ v, w⟫_ℝ =
      (∫ x in Ioo a (-l),
        (F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x) -
          F₁ x (TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x)) *
            TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x) +
      (∫ x in Ioo l b,
        (F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x) -
          F₂ x (TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x)) *
            TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x) := by
  rw [inner_sub_left, inner_elasticityOp_eq ha hb hF₁ hF₂ u w,
    inner_elasticityOp_eq ha hb hF₁ hF₂ v w]
  have hu₁ : MemLp (fun x ↦ F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x)) 2
      (volume.restrict (Ioo a (-l))) :=
    hF₁.memLp_comp (Lp.memLp _)
  have hv₁ : MemLp (fun x ↦ F₁ x (TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x)) 2
      (volume.restrict (Ioo a (-l))) :=
    hF₁.memLp_comp (Lp.memLp _)
  have hw₁ : MemLp (TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p) 2
      (volume.restrict (Ioo a (-l))) :=
    Lp.memLp _
  have hu₂ : MemLp (fun x ↦ F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x)) 2
      (volume.restrict (Ioo l b)) :=
    hF₂.memLp_comp (Lp.memLp _)
  have hv₂ : MemLp (fun x ↦ F₂ x (TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x)) 2
      (volume.restrict (Ioo l b)) :=
    hF₂.memLp_comp (Lp.memLp _)
  have hw₂ : MemLp (TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p) 2
      (volume.restrict (Ioo l b)) :=
    Lp.memLp _
  have hsub₁ :
      (∫ x in Ioo a (-l),
          F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x) *
            TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x) -
        (∫ x in Ioo a (-l),
          F₁ x (TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x) *
            TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x) =
      ∫ x in Ioo a (-l),
        (F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x) -
          F₁ x (TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x)) *
            TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x := by
    rw [← MeasureTheory.integral_sub (memLp_integrable_mul hu₁ hw₁)
      (memLp_integrable_mul hv₁ hw₁)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hsub₂ :
      (∫ x in Ioo l b,
          F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x) *
            TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x) -
        (∫ x in Ioo l b,
          F₂ x (TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x) *
            TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x) =
      ∫ x in Ioo l b,
        (F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x) -
          F₂ x (TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x)) *
            TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x := by
    rw [← MeasureTheory.integral_sub (memLp_integrable_mul hu₂ hw₂)
      (memLp_integrable_mul hv₂ hw₂)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  linarith

/-- Strong monotonicity of the elasticity operator `A` (`\eqref{Am}`) with sharp coercivity
constant `min m₁ m₂ > 0`. -/
theorem stronglyMonotone_elasticityOp {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂)
    (u v : SpringRodsSpace a b l ha hb) :
    min m₁ m₂ * ‖u - v‖ ^ 2 ≤
      ⟪elasticityOp ha hb hF₁ hF₂ u - elasticityOp ha hb hF₁ hF₂ v, u - v⟫_ℝ := by
  rw [inner_elasticityOp_sub_eq ha hb hF₁ hF₂ u v (u - v)]
  have hd₁ : TauCeti.W1p.gradient (WithLp.ofLp (u - v)).1.toW1p =ᵐ[volume.restrict (Ioo a (-l))]
      fun x ↦ TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x -
        TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x := by
    have hsub : TauCeti.W1p.gradient (WithLp.ofLp (u - v)).1.toW1p =
        TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p -
          TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p := by
      change TauCeti.W1p.gradient ((WithLp.ofLp u).1 - (WithLp.ofLp v).1).toW1p = _
      rw [LeftPinnedH1.toW1p_sub, TauCeti.W1p.gradient_sub]
    rw [hsub]
    exact Lp.coeFn_sub _ _
  have hd₂ : TauCeti.W1p.gradient (WithLp.ofLp (u - v)).2.toW1p =ᵐ[volume.restrict (Ioo l b)]
      fun x ↦ TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x -
        TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x := by
    have hsub : TauCeti.W1p.gradient (WithLp.ofLp (u - v)).2.toW1p =
        TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p -
          TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p := by
      change TauCeti.W1p.gradient ((WithLp.ofLp u).2 - (WithLp.ofLp v).2).toW1p = _
      rw [RightPinnedH1.toW1p_sub, TauCeti.W1p.gradient_sub]
    rw [hsub]
    exact Lp.coeFn_sub _ _
  have hlow₁ : m₁ * ‖(WithLp.ofLp (u - v)).1‖ ^ 2 ≤
      ∫ x in Ioo a (-l),
        (F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x) -
          F₁ x (TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x)) *
            TauCeti.W1p.gradient (WithLp.ofLp (u - v)).1.toW1p x := by
    rw [LeftPinnedH1.norm_sq_eq_setIntegral ha, ← MeasureTheory.integral_const_mul]
    have hintL : Integrable
        (fun x ↦ m₁ * (TauCeti.W1p.gradient (WithLp.ofLp (u - v)).1.toW1p x) ^ 2)
        (volume.restrict (Ioo a (-l))) := by
      simpa only [sq] using (memLp_integrable_mul (Lp.memLp _) (Lp.memLp _)).const_mul m₁
    have hintR : Integrable
        (fun x ↦ (F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x) -
            F₁ x (TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x)) *
          TauCeti.W1p.gradient (WithLp.ofLp (u - v)).1.toW1p x)
        (volume.restrict (Ioo a (-l))) :=
      memLp_integrable_mul
        ((hF₁.memLp_comp (Lp.memLp _)).sub (hF₁.memLp_comp (Lp.memLp _))) (Lp.memLp _)
    refine integral_mono_ae hintL hintR ?_
    filter_upwards [hF₁.2.2.2.1, hd₁] with x hxMono hxd
    rw [hxd]
    exact hxMono _ _
  have hlow₂ : m₂ * ‖(WithLp.ofLp (u - v)).2‖ ^ 2 ≤
      ∫ x in Ioo l b,
        (F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x) -
          F₂ x (TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x)) *
            TauCeti.W1p.gradient (WithLp.ofLp (u - v)).2.toW1p x := by
    rw [RightPinnedH1.norm_sq_eq_setIntegral hb, ← MeasureTheory.integral_const_mul]
    have hintL : Integrable
        (fun x ↦ m₂ * (TauCeti.W1p.gradient (WithLp.ofLp (u - v)).2.toW1p x) ^ 2)
        (volume.restrict (Ioo l b)) := by
      simpa only [sq] using (memLp_integrable_mul (Lp.memLp _) (Lp.memLp _)).const_mul m₂
    have hintR : Integrable
        (fun x ↦ (F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x) -
            F₂ x (TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x)) *
          TauCeti.W1p.gradient (WithLp.ofLp (u - v)).2.toW1p x)
        (volume.restrict (Ioo l b)) :=
      memLp_integrable_mul
        ((hF₂.memLp_comp (Lp.memLp _)).sub (hF₂.memLp_comp (Lp.memLp _))) (Lp.memLp _)
    refine integral_mono_ae hintL hintR ?_
    filter_upwards [hF₂.2.2.2.1, hd₂] with x hxMono hxd
    rw [hxd]
    exact hxMono _ _
  rw [norm_springRodsSpace_sq_eq ha hb (u - v)]
  have hm₁ : min m₁ m₂ ≤ m₁ := min_le_left m₁ m₂
  have hm₂ : min m₁ m₂ ≤ m₂ := min_le_right m₁ m₂
  nlinarith [sq_nonneg ‖(WithLp.ofLp (u - v)).1‖, sq_nonneg ‖(WithLp.ofLp (u - v)).2‖]

private theorem norm_fst_le_springRodsSpace {a b l : ℝ} (ha : a < -l) (hb : l < b)
    (u : SpringRodsSpace a b l ha hb) :
    ‖(WithLp.ofLp u).1‖ ≤ ‖u‖ := by
  have hsq : ‖(WithLp.ofLp u).1‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_springRodsSpace_sq_eq ha hb u]
    linarith [sq_nonneg ‖(WithLp.ofLp u).2‖]
  nlinarith [norm_nonneg (WithLp.ofLp u).1, norm_nonneg u]

private theorem norm_snd_le_springRodsSpace {a b l : ℝ} (ha : a < -l) (hb : l < b)
    (u : SpringRodsSpace a b l ha hb) :
    ‖(WithLp.ofLp u).2‖ ≤ ‖u‖ := by
  have hsq : ‖(WithLp.ofLp u).2‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_springRodsSpace_sq_eq ha hb u]
    linarith [sq_nonneg ‖(WithLp.ofLp u).1‖]
  nlinarith [norm_nonneg (WithLp.ofLp u).2, norm_nonneg u]

private theorem setIntegral_abs_mul_abs_le_norm_mul_norm {α β : ℝ}
    (g₁ g₂ : Lp ℝ 2 (volume.restrict (Ioo α β))) :
    ∫ x in Ioo α β, |g₁ x| * |g₂ x| ≤ ‖g₁‖ * ‖g₂‖ := by
  have h1 : MemLp (fun x ↦ |g₁ x|) 2 (volume.restrict (Ioo α β)) := (Lp.memLp g₁).norm
  have h2 : MemLp (fun x ↦ |g₂ x|) 2 (volume.restrict (Ioo α β)) := (Lp.memLp g₂).norm
  have hinner : ⟪h1.toLp (fun x ↦ |g₁ x|), h2.toLp (fun x ↦ |g₂ x|)⟫_ℝ =
      ∫ x in Ioo α β, |g₁ x| * |g₂ x| := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, real_inner_comm, RCLike.inner_apply, conj_trivial]
  have hn1 : ‖h1.toLp (fun x ↦ |g₁ x|)‖ = ‖g₁‖ := by
    have hfn : (fun x ↦ |g₁ x|) = fun x ↦ ‖g₁ x‖ := funext fun x ↦ (Real.norm_eq_abs _).symm
    rw [Lp.norm_toLp, hfn, eLpNorm_norm g₁ (Lp.aestronglyMeasurable g₁), ← Lp.norm_def]
  have hn2 : ‖h2.toLp (fun x ↦ |g₂ x|)‖ = ‖g₂‖ := by
    have hfn : (fun x ↦ |g₂ x|) = fun x ↦ ‖g₂ x‖ := funext fun x ↦ (Real.norm_eq_abs _).symm
    rw [Lp.norm_toLp, hfn, eLpNorm_norm g₂ (Lp.aestronglyMeasurable g₂), ← Lp.norm_def]
  rw [← hinner, ← hn1, ← hn2]
  exact real_inner_le_norm _ _

/-- Lipschitz continuity of the elasticity operator `A` (`\eqref{Am}`) with constant `M₁ + M₂`. -/
theorem lipschitz_elasticityOp {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂)
    (u v : SpringRodsSpace a b l ha hb) :
    ‖elasticityOp ha hb hF₁ hF₂ u - elasticityOp ha hb hF₁ hF₂ v‖ ≤
      (M₁ + M₂) * ‖u - v‖ := by
  have hM₁ : 0 < M₁ := hF₁.2.1
  have hM₂ : 0 < M₂ := hF₂.2.1
  have hbound : ∀ w : SpringRodsSpace a b l ha hb,
      ⟪elasticityOp ha hb hF₁ hF₂ u - elasticityOp ha hb hF₁ hF₂ v, w⟫_ℝ ≤
        (M₁ + M₂) * ‖u - v‖ * ‖w‖ := by
    intro w
    rw [inner_elasticityOp_sub_eq ha hb hF₁ hF₂ u v w]
    have hd₁ : TauCeti.W1p.gradient (WithLp.ofLp (u - v)).1.toW1p =ᵐ[volume.restrict (Ioo a (-l))]
        fun x ↦ TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x -
          TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x := by
      have hsub : TauCeti.W1p.gradient (WithLp.ofLp (u - v)).1.toW1p =
          TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p -
            TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p := by
        change TauCeti.W1p.gradient ((WithLp.ofLp u).1 - (WithLp.ofLp v).1).toW1p = _
        rw [LeftPinnedH1.toW1p_sub, TauCeti.W1p.gradient_sub]
      rw [hsub]
      exact Lp.coeFn_sub _ _
    have hd₂ : TauCeti.W1p.gradient (WithLp.ofLp (u - v)).2.toW1p =ᵐ[volume.restrict (Ioo l b)]
        fun x ↦ TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x -
          TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x := by
      have hsub : TauCeti.W1p.gradient (WithLp.ofLp (u - v)).2.toW1p =
          TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p -
            TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p := by
        change TauCeti.W1p.gradient ((WithLp.ofLp u).2 - (WithLp.ofLp v).2).toW1p = _
        rw [RightPinnedH1.toW1p_sub, TauCeti.W1p.gradient_sub]
      rw [hsub]
      exact Lp.coeFn_sub _ _
    have h₁ :
        ∫ x in Ioo a (-l),
          (F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x) -
            F₁ x (TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x)) *
              TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x ≤
        M₁ * ‖u - v‖ * ‖w‖ := by
      have hintL : Integrable
          (fun x ↦ (F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x) -
              F₁ x (TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x)) *
            TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x)
          (volume.restrict (Ioo a (-l))) :=
        memLp_integrable_mul ((hF₁.memLp_comp (Lp.memLp _)).sub (hF₁.memLp_comp (Lp.memLp _)))
          (Lp.memLp _)
      have hintR : Integrable
          (fun x ↦ M₁ * (|TauCeti.W1p.gradient (WithLp.ofLp (u - v)).1.toW1p x| *
            |TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x|))
          (volume.restrict (Ioo a (-l))) := by
        have hnm : Integrable
            (fun x ↦ M₁ * (‖TauCeti.W1p.gradient (WithLp.ofLp (u - v)).1.toW1p x‖ *
              ‖TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x‖))
            (volume.restrict (Ioo a (-l))) :=
          (memLp_integrable_mul
            (Lp.memLp (TauCeti.W1p.gradient (WithLp.ofLp (u - v)).1.toW1p)).norm
            (Lp.memLp (TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p)).norm).const_mul M₁
        simpa only [Real.norm_eq_abs] using hnm
      have hmono :
          ∫ x in Ioo a (-l),
            (F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x) -
              F₁ x (TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x)) *
                TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x ≤
          ∫ x in Ioo a (-l),
            M₁ * (|TauCeti.W1p.gradient (WithLp.ofLp (u - v)).1.toW1p x| *
              |TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x|) := by
        refine integral_mono_ae hintL hintR ?_
        filter_upwards [hF₁.2.2.2.2.1, hd₁] with x hxLip hxd
        have habs :
            (F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x) -
              F₁ x (TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x)) *
                TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x ≤
            |F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x) -
              F₁ x (TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x)| *
                |TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x| := by
          rw [← abs_mul]
          exact le_abs_self _
        calc (F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x) -
                F₁ x (TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x)) *
              TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x
            ≤ |F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x) -
                F₁ x (TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x)| *
              |TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x| := habs
          _ ≤ (M₁ * |TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x -
                TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x|) *
              |TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x| :=
              mul_le_mul_of_nonneg_right (hxLip _ _) (abs_nonneg _)
          _ = M₁ * (|TauCeti.W1p.gradient (WithLp.ofLp (u - v)).1.toW1p x| *
                |TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x|) := by
              rw [hxd]; ring
      rw [MeasureTheory.integral_const_mul] at hmono
      have hcs := setIntegral_abs_mul_abs_le_norm_mul_norm
        (TauCeti.W1p.gradient (WithLp.ofLp (u - v)).1.toW1p)
        (TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p)
      rw [← LeftPinnedH1.norm_eq_norm_gradient, ← LeftPinnedH1.norm_eq_norm_gradient] at hcs
      have hprod : ‖(WithLp.ofLp (u - v)).1‖ * ‖(WithLp.ofLp w).1‖ ≤ ‖u - v‖ * ‖w‖ :=
        mul_le_mul (norm_fst_le_springRodsSpace ha hb (u - v))
          (norm_fst_le_springRodsSpace ha hb w) (norm_nonneg _) (norm_nonneg _)
      calc ∫ x in Ioo a (-l),
              (F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x) -
                F₁ x (TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x)) *
              TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x
          ≤ M₁ * ∫ x in Ioo a (-l),
              |TauCeti.W1p.gradient (WithLp.ofLp (u - v)).1.toW1p x| *
                |TauCeti.W1p.gradient (WithLp.ofLp w).1.toW1p x| := hmono
        _ ≤ M₁ * (‖(WithLp.ofLp (u - v)).1‖ * ‖(WithLp.ofLp w).1‖) :=
            mul_le_mul_of_nonneg_left hcs hM₁.le
        _ ≤ M₁ * (‖u - v‖ * ‖w‖) := mul_le_mul_of_nonneg_left hprod hM₁.le
        _ = M₁ * ‖u - v‖ * ‖w‖ := by ring
    have h₂ :
        ∫ x in Ioo l b,
          (F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x) -
            F₂ x (TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x)) *
              TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x ≤
        M₂ * ‖u - v‖ * ‖w‖ := by
      have hintL : Integrable
          (fun x ↦ (F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x) -
              F₂ x (TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x)) *
            TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x)
          (volume.restrict (Ioo l b)) :=
        memLp_integrable_mul ((hF₂.memLp_comp (Lp.memLp _)).sub (hF₂.memLp_comp (Lp.memLp _)))
          (Lp.memLp _)
      have hintR : Integrable
          (fun x ↦ M₂ * (|TauCeti.W1p.gradient (WithLp.ofLp (u - v)).2.toW1p x| *
            |TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x|))
          (volume.restrict (Ioo l b)) := by
        have hnm : Integrable
            (fun x ↦ M₂ * (‖TauCeti.W1p.gradient (WithLp.ofLp (u - v)).2.toW1p x‖ *
              ‖TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x‖))
            (volume.restrict (Ioo l b)) :=
          (memLp_integrable_mul
            (Lp.memLp (TauCeti.W1p.gradient (WithLp.ofLp (u - v)).2.toW1p)).norm
            (Lp.memLp (TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p)).norm).const_mul M₂
        simpa only [Real.norm_eq_abs] using hnm
      have hmono :
          ∫ x in Ioo l b,
            (F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x) -
              F₂ x (TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x)) *
                TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x ≤
          ∫ x in Ioo l b,
            M₂ * (|TauCeti.W1p.gradient (WithLp.ofLp (u - v)).2.toW1p x| *
              |TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x|) := by
        refine integral_mono_ae hintL hintR ?_
        filter_upwards [hF₂.2.2.2.2.1, hd₂] with x hxLip hxd
        have habs :
            (F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x) -
              F₂ x (TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x)) *
                TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x ≤
            |F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x) -
              F₂ x (TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x)| *
                |TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x| := by
          rw [← abs_mul]
          exact le_abs_self _
        calc (F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x) -
                F₂ x (TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x)) *
              TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x
            ≤ |F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x) -
                F₂ x (TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x)| *
              |TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x| := habs
          _ ≤ (M₂ * |TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x -
                TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x|) *
              |TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x| :=
              mul_le_mul_of_nonneg_right (hxLip _ _) (abs_nonneg _)
          _ = M₂ * (|TauCeti.W1p.gradient (WithLp.ofLp (u - v)).2.toW1p x| *
                |TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x|) := by
              rw [hxd]; ring
      rw [MeasureTheory.integral_const_mul] at hmono
      have hcs := setIntegral_abs_mul_abs_le_norm_mul_norm
        (TauCeti.W1p.gradient (WithLp.ofLp (u - v)).2.toW1p)
        (TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p)
      rw [← RightPinnedH1.norm_eq_norm_gradient, ← RightPinnedH1.norm_eq_norm_gradient] at hcs
      have hprod : ‖(WithLp.ofLp (u - v)).2‖ * ‖(WithLp.ofLp w).2‖ ≤ ‖u - v‖ * ‖w‖ :=
        mul_le_mul (norm_snd_le_springRodsSpace ha hb (u - v))
          (norm_snd_le_springRodsSpace ha hb w) (norm_nonneg _) (norm_nonneg _)
      calc ∫ x in Ioo l b,
              (F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x) -
                F₂ x (TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x)) *
              TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x
          ≤ M₂ * ∫ x in Ioo l b,
              |TauCeti.W1p.gradient (WithLp.ofLp (u - v)).2.toW1p x| *
                |TauCeti.W1p.gradient (WithLp.ofLp w).2.toW1p x| := hmono
        _ ≤ M₂ * (‖(WithLp.ofLp (u - v)).2‖ * ‖(WithLp.ofLp w).2‖) :=
            mul_le_mul_of_nonneg_left hcs hM₂.le
        _ ≤ M₂ * (‖u - v‖ * ‖w‖) := mul_le_mul_of_nonneg_left hprod hM₂.le
        _ = M₂ * ‖u - v‖ * ‖w‖ := by ring
    linarith
  set d := elasticityOp ha hb hF₁ hF₂ u - elasticityOp ha hb hF₁ hF₂ v
  have hsq : ‖d‖ ^ 2 ≤ ((M₁ + M₂) * ‖u - v‖) * ‖d‖ := by
    rw [← real_inner_self_eq_norm_sq]
    exact hbound d
  exact Quasivariational.le_of_sq_le_mul_of_nonneg (norm_nonneg d)
    (mul_nonneg (by positivity) (norm_nonneg (u - v))) hsq

/-! ### Convexity, continuity, and four-point bound for `springFunctional` -/

/-- For every fixed displacement state `η : V`, `v ↦ j(η, v)` is affine and hence convex on `V`. -/
theorem convexOn_springFunctional {a b l : ℝ} (ha : a < -l) (hb : l < b) (p : ℝ → ℝ)
    (η : SpringRodsSpace a b l ha hb) :
    ConvexOn ℝ Set.univ (springFunctional ha hb p η) := by
  refine ⟨convex_univ, fun u _ v _ r s _ _ hrs ↦ ?_⟩
  have haff : springLength ha hb (r • u + s • v) =
      r * springLength ha hb u + s * springLength ha hb v := by
    simp only [springLength_def, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, rightEndEval_add, rightEndEval_smul, leftEndEval_add,
      leftEndEval_smul]
    calc 2 * l - (r * rightEndEval ha (WithLp.ofLp u).1 + s * rightEndEval ha (WithLp.ofLp v).1) +
          (r * leftEndEval hb (WithLp.ofLp u).2 + s * leftEndEval hb (WithLp.ofLp v).2)
        = (r + s) * (2 * l) -
            (r * rightEndEval ha (WithLp.ofLp u).1 + s * rightEndEval ha (WithLp.ofLp v).1) +
            (r * leftEndEval hb (WithLp.ofLp u).2 + s * leftEndEval hb (WithLp.ofLp v).2) := by
          rw [hrs, one_mul]
      _ = r * (2 * l - rightEndEval ha (WithLp.ofLp u).1 + leftEndEval hb (WithLp.ofLp u).2) +
          s * (2 * l - rightEndEval ha (WithLp.ofLp v).1 + leftEndEval hb (WithLp.ofLp v).2) := by
          ring
  simp only [springFunctional_apply, haff, smul_eq_mul]
  exact le_of_eq (by ring)

/-- For every fixed `η : V`, `v ↦ j(η, v)` is continuous on `V`. -/
theorem continuous_springFunctional {a b l : ℝ} (ha : a < -l) (hb : l < b) (p : ℝ → ℝ)
    (η : SpringRodsSpace a b l ha hb) :
    Continuous (springFunctional ha hb p η) :=
  continuous_const.mul (continuous_springLength ha hb)

/-- For every fixed `η : V`, `v ↦ j(η, v)` is lower semicontinuous on `V`. -/
theorem lowerSemicontinuous_springFunctional {a b l : ℝ} (ha : a < -l) (hb : l < b) (p : ℝ → ℝ)
    (η : SpringRodsSpace a b l ha hb) :
    LowerSemicontinuous (springFunctional ha hb p η) :=
  (continuous_springFunctional ha hb p η).lowerSemicontinuous

/-- Four-point cross-difference Lipschitz estimate `\eqref{jab}` for `j`:
`j(η₁, v₂) - j(η₁, v₁) + j(η₂, v₁) - j(η₂, v₂) ≤ 2 L_p L ‖η₁ - η₂‖_V ‖v₁ - v₂‖_V`. -/
theorem springFunctional_four_point_le {a b l L_p : ℝ} (ha : a < -l) (hb : l < b)
    {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p)
    (η₁ η₂ v₁ v₂ : SpringRodsSpace a b l ha hb) :
    springFunctional ha hb p η₁ v₂ - springFunctional ha hb p η₁ v₁ +
        springFunctional ha hb p η₂ v₁ - springFunctional ha hb p η₂ v₂ ≤
      2 * L_p * maxRodLength a b l * ‖η₁ - η₂‖ * ‖v₁ - v₂‖ := by
  have hfact :
      springFunctional ha hb p η₁ v₂ - springFunctional ha hb p η₁ v₁ +
        springFunctional ha hb p η₂ v₁ - springFunctional ha hb p η₂ v₂ =
      (p (springLength ha hb η₁) - p (springLength ha hb η₂)) *
        (springLength ha hb v₁ - springLength ha hb v₂) := by
    simp only [springFunctional_apply]
    ring
  rw [hfact]
  have hL : 0 ≤ 2 * maxRodLength a b l := by linarith [maxRodLength_pos (b := b) ha]
  calc (p (springLength ha hb η₁) - p (springLength ha hb η₂)) *
          (springLength ha hb v₁ - springLength ha hb v₂)
      ≤ |(p (springLength ha hb η₁) - p (springLength ha hb η₂)) *
          (springLength ha hb v₁ - springLength ha hb v₂)| := le_abs_self _
    _ = |p (springLength ha hb η₁) - p (springLength ha hb η₂)| *
          |springLength ha hb v₁ - springLength ha hb v₂| := abs_mul _ _
    _ ≤ (L_p * |springLength ha hb η₁ - springLength ha hb η₂|) *
          |springLength ha hb v₁ - springLength ha hb v₂| :=
        mul_le_mul_of_nonneg_right (hp.2.1 _ _) (abs_nonneg _)
    _ ≤ (L_p * (Real.sqrt (2 * maxRodLength a b l) * ‖η₁ - η₂‖)) *
          (Real.sqrt (2 * maxRodLength a b l) * ‖v₁ - v₂‖) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (abs_springLength_sub_le ha hb η₁ η₂) hp.1.le)
          (abs_springLength_sub_le ha hb v₁ v₂)
          (abs_nonneg _)
          (mul_nonneg hp.1.le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
    _ = L_p * (Real.sqrt (2 * maxRodLength a b l) * Real.sqrt (2 * maxRodLength a b l)) *
          ‖η₁ - η₂‖ * ‖v₁ - v₂‖ := by ring
    _ = 2 * L_p * maxRodLength a b l * ‖η₁ - η₂‖ * ‖v₁ - v₂‖ := by
        rw [Real.mul_self_sqrt hL]
        ring

/-! ### Theorem 4 and weak solvability of Problem `𝒫` -/

/-- Variational Problem `𝒫_V` (`IsSpringRodsVariationalSol`) coincides definitionally with the
abstract elliptic quasivariational inequality `Quasivariational.IsQuasivariationalSol`. -/
theorem isSpringRodsVariationalSol_iff_isQuasivariationalSol
    {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) (p : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) :
    IsSpringRodsVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u ↔
      Quasivariational.IsQuasivariationalSol (admissibleSet ha hb)
        (elasticityOp ha hb hF₁ hF₂) (springFunctional ha hb p)
        (bodyForceElem ha hb hf₁ hf₂) u :=
  Iff.rfl

/-- **Theorem 4**: under the Carathéodory elasticity hypotheses `\eqref{F1}`,
`\eqref{F2}`, the spring law `\eqref{pc}`, square-integrable body forces `\eqref{fc}`, and the
sharp smallness condition `2 L_p L < min {m₁, m₂}`, Problem `𝒫_V` admits a unique solution
`u ∈ K`. -/
theorem existsUnique_isSpringRodsVariationalSol
    {a b l m₁ M₁ m₂ M₂ L_p : ℝ} (ha : a < -l) (hb : l < b) (hl : 0 < l)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p)
    (hsm : 2 * L_p * maxRodLength a b l < min m₁ m₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b))) :
    ∃! u : SpringRodsSpace a b l ha hb,
      IsSpringRodsVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u := by
  simpa only [isSpringRodsVariationalSol_iff_isQuasivariationalSol] using
    Quasivariational.existsUnique_isQuasivariationalSol
      (admissibleSet ha hb)
      (admissibleSet_nonempty ha hb hl.le)
      (isClosed_admissibleSet ha hb)
      (convex_admissibleSet ha hb)
      (lt_min hF₁.1 hF₂.1)
      (stronglyMonotone_elasticityOp ha hb hF₁ hF₂)
      (add_pos hF₁.2.1 hF₂.2.1)
      (lipschitz_elasticityOp ha hb hF₁ hF₂)
      (convexOn_springFunctional ha hb p)
      (lowerSemicontinuous_springFunctional ha hb p)
      (mul_nonneg (mul_nonneg zero_le_two hp.1.le) (maxRodLength_pos (b := b) ha).le)
      (springFunctional_four_point_le ha hb hp)
      hsm
      (bodyForceElem ha hb hf₁ hf₂)

/-- Weak solution `(u, (σ₁, σ₂))` of contact Problem `𝒫` (Section 4, page 10): `u ∈ V` solves
the variational inequality `IsSpringRodsVariationalSol` and the stress fields `σ₁, σ₂` satisfy
the constitutive laws `\eqref{2.1}`–`\eqref{2.1n}` almost everywhere on `(a, -l)` and `(l, b)`. -/
@[expose] def IsWeakContactSol {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) (p : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) (σ₁ σ₂ : ℝ → ℝ) : Prop :=
  IsSpringRodsVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u ∧
    (σ₁ =ᵐ[volume.restrict (Ioo a (-l))]
      fun x ↦ F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x)) ∧
    (σ₂ =ᵐ[volume.restrict (Ioo l b)]
      fun x ↦ F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x))

theorem isWeakContactSol_def {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) (p : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) (σ₁ σ₂ : ℝ → ℝ) :
    IsWeakContactSol ha hb hF₁ hF₂ p hf₁ hf₂ u σ₁ σ₂ =
      (IsSpringRodsVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u ∧
        (σ₁ =ᵐ[volume.restrict (Ioo a (-l))]
          fun x ↦ F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x)) ∧
        (σ₂ =ᵐ[volume.restrict (Ioo l b)]
          fun x ↦ F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x))) := rfl

@[simp, grind =]
theorem isWeakContactSol_iff {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) (p : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) (σ₁ σ₂ : ℝ → ℝ) :
    IsWeakContactSol ha hb hF₁ hF₂ p hf₁ hf₂ u σ₁ σ₂ ↔
      IsSpringRodsVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u ∧
        (σ₁ =ᵐ[volume.restrict (Ioo a (-l))]
          fun x ↦ F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x)) ∧
        (σ₂ =ᵐ[volume.restrict (Ioo l b)]
          fun x ↦ F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x)) := Iff.rfl

/-- Existence and almost-everywhere uniqueness of weak displacement-stress solutions `(u, (σ₁, σ₂))`
to Problem `𝒫` under the hypotheses of Theorem 4 with `2 L_p L < min {m₁, m₂}`. -/
theorem existsUnique_weakContactSol
    {a b l m₁ M₁ m₂ M₂ L_p : ℝ} (ha : a < -l) (hb : l < b) (hl : 0 < l)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p)
    (hsm : 2 * L_p * maxRodLength a b l < min m₁ m₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b))) :
    ∃ (u : SpringRodsSpace a b l ha hb) (σ₁ σ₂ : ℝ → ℝ),
      MemLp σ₁ 2 (volume.restrict (Ioo a (-l))) ∧
      MemLp σ₂ 2 (volume.restrict (Ioo l b)) ∧
      IsWeakContactSol ha hb hF₁ hF₂ p hf₁ hf₂ u σ₁ σ₂ ∧
      ∀ (u' : SpringRodsSpace a b l ha hb) (σ₁' σ₂' : ℝ → ℝ),
        IsWeakContactSol ha hb hF₁ hF₂ p hf₁ hf₂ u' σ₁' σ₂' →
          u' = u ∧
          σ₁' =ᵐ[volume.restrict (Ioo a (-l))] σ₁ ∧
          σ₂' =ᵐ[volume.restrict (Ioo l b)] σ₂ := by
  obtain ⟨u, hu, hu_uniq⟩ :=
    existsUnique_isSpringRodsVariationalSol ha hb hl hF₁ hF₂ hp hsm hf₁ hf₂
  refine ⟨u,
    fun x ↦ F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x),
    fun x ↦ F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x),
    hF₁.memLp_comp (Lp.memLp _),
    hF₂.memLp_comp (Lp.memLp _),
    ⟨hu, EventuallyEq.rfl, EventuallyEq.rfl⟩, ?_⟩
  intro u' σ₁' σ₂' ⟨hu', hσ₁', hσ₂'⟩
  have heq : u' = u := hu_uniq u' hu'
  subst heq
  exact ⟨rfl, hσ₁', hσ₂'⟩

/-- Counterexample showing that the product coercivity constant `m₁ + m₂` written in Section 4
(`\label{s3}`, proof of Theorem `\ref{t1}`) fails: for `a = -2`, `l = 1`, `b = 2` and
`F₁(x, r) = F₂(x, r) = r` (`m₁ = m₂ = 1`), `u = (x ↦ x + 2, 0)` and `v = 0` satisfy
`⟪A u - A v, u - v⟫_ℝ = ‖u - v‖ ^ 2 < (m₁ + m₂) * ‖u - v‖ ^ 2`. -/
theorem not_stronglyMonotone_elasticityOp_add :
    ∃ (a b l m₁ M₁ m₂ M₂ : ℝ) (ha : a < -l) (hb : l < b)
      (F₁ F₂ : ℝ → ℝ → ℝ) (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
      (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂)
      (u v : SpringRodsSpace a b l ha hb),
      ¬ ((m₁ + m₂) * ‖u - v‖ ^ 2 ≤
        ⟪elasticityOp ha hb hF₁ hF₂ u - elasticityOp ha hb hF₁ hF₂ v, u - v⟫_ℝ) := by
  have ha : (-2 : ℝ) < -(1 : ℝ) := by norm_num
  have hb : (1 : ℝ) < (2 : ℝ) := by norm_num
  have hF₁ := isElasticityLawOn_linearElasticityLaw (a := -2) (c := -(1 : ℝ)) zero_lt_one
  have hF₂ := isElasticityLawOn_linearElasticityLaw (a := (1 : ℝ)) (c := 2) zero_lt_one
  let u₁ : LeftPinnedH1 (-2) (-(1 : ℝ)) ha :=
    LeftPinnedH1.ofContDiffOn ha (contDiffOn_id.add (contDiffOn_const (c := 2))) (by norm_num)
  let u : SpringRodsSpace (-2) 2 1 ha hb := mkPair u₁ 0
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    have hev := congrArg (rightEndEval ha) h0
    have h1 : rightEndEval ha u₁ = 1 := by
      simp only [u₁, LeftPinnedH1.rightEndEval_ofContDiffOn]; norm_num
    rw [h1, rightEndEval_zero] at hev; norm_num at hev
  have hnorm_u : ‖u - 0‖ ^ 2 = ‖u₁‖ ^ 2 := by
    rw [sub_zero, norm_springRodsSpace_sq_eq ha hb u]
    change ‖u₁‖ ^ 2 + ‖(0 : RightPinnedH1 1 2 hb)‖ ^ 2 = ‖u₁‖ ^ 2; simp
  have hA0 : elasticityOp ha hb hF₁ hF₂ 0 = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_elasticityOp_eq ha hb hF₁ hF₂ 0 (elasticityOp ha hb hF₁ hF₂ 0)]
    have h01 : (WithLp.ofLp (0 : SpringRodsSpace (-2) 2 1 ha hb)).1 = 0 := rfl
    have h02 : (WithLp.ofLp (0 : SpringRodsSpace (-2) 2 1 ha hb)).2 = 0 := rfl
    rw [h01, h02, LeftPinnedH1.toW1p_zero, RightPinnedH1.toW1p_zero]
    have hz1 :
        TauCeti.W1p.gradient (0 : TauCeti.W1p volume ⟨Ioo (-2 : ℝ) (-1), isOpen_Ioo⟩ 2) =ᵐ[
          volume.restrict (Ioo (-2 : ℝ) (-1))] 0 := by
      rw [← TauCeti.W1p.gradientL_apply, map_zero]
      exact Lp.coeFn_zero (E := ℝ) (p := 2) (volume.restrict (Ioo (-2 : ℝ) (-1)))
    have hz2 :
        TauCeti.W1p.gradient (0 : TauCeti.W1p volume ⟨Ioo (1 : ℝ) 2, isOpen_Ioo⟩ 2) =ᵐ[
          volume.restrict (Ioo (1 : ℝ) 2)] 0 := by
      rw [← TauCeti.W1p.gradientL_apply, map_zero]
      exact Lp.coeFn_zero (E := ℝ) (p := 2) (volume.restrict (Ioo (1 : ℝ) 2))
    have hi1 : ∫ x in Ioo (-2 : ℝ) (-1),
        linearElasticityLaw 1 x
          (TauCeti.W1p.gradient (0 : TauCeti.W1p volume ⟨Ioo (-2 : ℝ) (-1), isOpen_Ioo⟩ 2) x) *
          TauCeti.W1p.gradient
            (WithLp.ofLp (elasticityOp ha hb hF₁ hF₂ 0)).1.toW1p x = 0 := by
      rw [← MeasureTheory.integral_zero ℝ ℝ]
      refine integral_congr_ae ?_
      filter_upwards [hz1] with x hx
      rw [hx]; simp
    have hi2 : ∫ x in Ioo (1 : ℝ) 2,
        linearElasticityLaw 1 x
          (TauCeti.W1p.gradient (0 : TauCeti.W1p volume ⟨Ioo (1 : ℝ) 2, isOpen_Ioo⟩ 2) x) *
          TauCeti.W1p.gradient
            (WithLp.ofLp (elasticityOp ha hb hF₁ hF₂ 0)).2.toW1p x = 0 := by
      rw [← MeasureTheory.integral_zero ℝ ℝ]
      refine integral_congr_ae ?_
      filter_upwards [hz2] with x hx
      rw [hx]; simp
    linarith
  have hinner_u :
      ⟪elasticityOp ha hb hF₁ hF₂ u - elasticityOp ha hb hF₁ hF₂ 0, u - 0⟫_ℝ = ‖u₁‖ ^ 2 := by
    rw [sub_zero, hA0, sub_zero, inner_elasticityOp_eq ha hb hF₁ hF₂ u u,
      LeftPinnedH1.norm_sq_eq_setIntegral ha]
    have hu1 : (WithLp.ofLp u).1 = u₁ := rfl
    have hu2 : (WithLp.ofLp u).2 = 0 := rfl
    rw [hu1, hu2, RightPinnedH1.toW1p_zero]
    have hz2 :
        TauCeti.W1p.gradient (0 : TauCeti.W1p volume ⟨Ioo (1 : ℝ) 2, isOpen_Ioo⟩ 2) =ᵐ[
          volume.restrict (Ioo (1 : ℝ) 2)] 0 := by
      rw [← TauCeti.W1p.gradientL_apply, map_zero]
      exact Lp.coeFn_zero (E := ℝ) (p := 2) (volume.restrict (Ioo (1 : ℝ) 2))
    have hi2 : ∫ x in Ioo (1 : ℝ) 2,
        linearElasticityLaw 1 x
          (TauCeti.W1p.gradient (0 : TauCeti.W1p volume ⟨Ioo (1 : ℝ) 2, isOpen_Ioo⟩ 2) x) *
          (TauCeti.W1p.gradient (0 : TauCeti.W1p volume ⟨Ioo (1 : ℝ) 2, isOpen_Ioo⟩ 2) x) = 0 := by
      rw [← MeasureTheory.integral_zero ℝ ℝ]
      refine integral_congr_ae ?_
      filter_upwards [hz2] with x hx
      rw [hx]; simp
    rw [hi2, add_zero]
    refine integral_congr_ae ?_
    filter_upwards with x
    simp [linearElasticityLaw_apply, sq]
  refine ⟨-2, 2, 1, 1, 1, 1, 1, ha, hb, linearElasticityLaw 1, linearElasticityLaw 1,
    hF₁, hF₂, u, 0, ?_⟩
  rw [hnorm_u, hinner_u]
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hu₁_ne)]

end Papers.arxiv_2309_04365

end
