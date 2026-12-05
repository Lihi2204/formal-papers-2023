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
public import Papers.arxiv_2309_04365.WellPosedness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Primitive Spring Potential, Energy Minimization Equivalence, and Analytical Benchmarks

This file formalizes Section 6 of Anna Ochal, Wiktor Prządka, Mircea Sofonea, and
Domingo A. Tarzia, *Modelling, Analysis and Numerical Simulation of a Spring-Rods System with
Unilateral Constraints* (`arXiv:2309.04365v1`), establishing the symmetry and linearity of the
Hookean elasticity operator, the convex primitive potential of the piecewise-linear spring, the
equivalence between the quasivariational inequality `𝒫_V`, the second-kind variational inequality,
and total potential energy minimization `𝒫̂_V`, and closed-form analytical solutions for the
symmetric benchmark configurations under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_04365.linearElasticityOp`,
  `Papers.arxiv_2309_04365.inner_linearElasticityOp_symm`,
  `Papers.arxiv_2309_04365.linearElasticityOp_add`,
  `Papers.arxiv_2309_04365.linearElasticityOp_smul`:
  the Hookean elasticity operator and its symmetry and linearity on `V`.
* `Papers.arxiv_2309_04365.piecewiseQuadraticPotential`,
  `Papers.arxiv_2309_04365.piecewiseQuadraticPotential_eq_neg_integral`,
  `Papers.arxiv_2309_04365.convexOn_piecewiseQuadraticPotential`,
  `Papers.arxiv_2309_04365.piecewiseQuadraticPotential_subgradient`:
  the primitive piecewise-quadratic spring potential `\hat{p}` (`\eqref{cone}`), its exact
  interval-integral formula, continuity, convexity, and subgradient inequality (`\eqref{pp1}`).
* `Papers.arxiv_2309_04365.springPotential`,
  `Papers.arxiv_2309_04365.isSecondKindVISol_of_isSpringRodsVariationalSol`,
  `Papers.arxiv_2309_04365.isSpringRodsVariationalSol_iff_isSecondKindVISol`,
  `Papers.arxiv_2309_04365.springRodsEnergy`,
  `Papers.arxiv_2309_04365.IsSpringRodsEnergyMinimizer`,
  `Papers.arxiv_2309_04365.isSecondKindVISol_linear_iff_isSpringRodsEnergyMinimizer`,
  `Papers.arxiv_2309_04365.isSpringRodsVariationalSol_linear_iff_isSpringRodsEnergyMinimizer`,
  `Papers.arxiv_2309_04365.existsUnique_isSpringRodsEnergyMinimizer`:
  the potential functional `φ(v) = \hat{p}(θ(v))`, equivalence of `𝒫_V` (`\eqref{vari}`) with the
  second-kind VI (`\eqref{vi}`) and energy minimization Problem `𝒫̂_V` (`\eqref{min}`), and unique
  energy minimizer existence.
* `Papers.arxiv_2309_04365.benchmarkGeometry_admissible`,
  `Papers.arxiv_2309_04365.benchLeftDisp`, `Papers.arxiv_2309_04365.benchRightDisp`,
  `Papers.arxiv_2309_04365.isStrongContactSol_symmetricBenchmark`,
  `Papers.arxiv_2309_04365.experiment1_analytical_sol`,
  `Papers.arxiv_2309_04365.experiment2_analytical_sol`,
  `Papers.arxiv_2309_04365.experiment4_analytical_sol`,
  `Papers.arxiv_2309_04365.experiment5_contact_analytical_sol`,
  `Papers.arxiv_2309_04365.experiment5_separated_analytical_sol`:
  the Section 6 benchmark geometry (`a = -1, b = 1, l = 1/2, E₁ = E₂ = 1`) and closed-form
  quadratic-displacement / linear-stress equilibria for Experiments 1, 2, 4, and 5.

## Source correspondence

* Section 6, Hookean elasticity, primitive spring potential
  `\hat{p}` (`\eqref{cone}`), subgradient inequality (`\eqref{pp1}`), second-kind VI
  (`\eqref{vi}`), and energy minimization Problem `\hat{\mathcal{P}}_V` (`\eqref{min}`):
  `Papers.arxiv_2309_04365.linearElasticityOp`,
  `Papers.arxiv_2309_04365.piecewiseQuadraticPotential`,
  `Papers.arxiv_2309_04365.piecewiseQuadraticPotential_eq_neg_integral`,
  `Papers.arxiv_2309_04365.piecewiseQuadraticPotential_subgradient`,
  `Papers.arxiv_2309_04365.isSpringRodsVariationalSol_iff_isSecondKindVISol`,
  `Papers.arxiv_2309_04365.springRodsEnergy`,
  `Papers.arxiv_2309_04365.IsSpringRodsEnergyMinimizer`,
  `Papers.arxiv_2309_04365.isSpringRodsVariationalSol_linear_iff_isSpringRodsEnergyMinimizer`.
* Section 6, benchmark data (`a = -1, b = 1, l = 1/2, E₁ = E₂ = 1`) and
  Experiments 1, 2, 4, 5:
  `Papers.arxiv_2309_04365.benchmarkGeometry_admissible`,
  `Papers.arxiv_2309_04365.experiment1_analytical_sol`,
  `Papers.arxiv_2309_04365.experiment2_analytical_sol`,
  `Papers.arxiv_2309_04365.experiment4_analytical_sol`,
  `Papers.arxiv_2309_04365.experiment5_contact_analytical_sol`,
  `Papers.arxiv_2309_04365.experiment5_separated_analytical_sol`.

## Formalization Notes

* In Section 6 (`\label{s5}`, line 1095), for `a = -1`, `b = 1`, `l = 1/2`, and `E₁ = E₂ = 1`,
  the paper states that the smallness hypothesis `\eqref{sm}` holds for `k_i ∈ (0, 2)` (`i = 1, 2`),
  reflecting the `m₁ + m₂` product-coercivity slip in Section 4 (`\eqref{sm}`). Since
  `maxRodLength (-1) 1 (1/2) = 1/2` and `min E₁ E₂ = 1`, the sharp smallness condition
  `2 * max k₁ k₂ * maxRodLength (-1) 1 (1/2) < min E₁ E₂` holds if and only if `max k₁ k₂ < 1`
  (`benchmarkGeometry_admissible`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_04365

open MeasureTheory Set Filter TopologicalSpace intervalIntegral PaperLib.Variational
open scoped ENNReal InnerProductSpace

/-! ### 1. Symmetry and linearity of the Hookean elasticity operator -/

/-- Hookean linear elasticity operator `A : V → V` associated with positive Young moduli
`E₁ > 0` and `E₂ > 0`. -/
@[expose] def linearElasticityOp {a b l E₁ E₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) :
    SpringRodsSpace a b l ha hb → SpringRodsSpace a b l ha hb :=
  elasticityOp ha hb (isElasticityLawOn_linearElasticityLaw hE₁)
    (isElasticityLawOn_linearElasticityLaw hE₂)

theorem linearElasticityOp_def {a b l E₁ E₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) :
    linearElasticityOp ha hb hE₁ hE₂ =
      elasticityOp ha hb (isElasticityLawOn_linearElasticityLaw hE₁)
        (isElasticityLawOn_linearElasticityLaw hE₂) := rfl

@[simp, grind =]
theorem linearElasticityOp_apply {a b l E₁ E₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (u : SpringRodsSpace a b l ha hb) :
    linearElasticityOp ha hb hE₁ hE₂ u =
      elasticityOp ha hb (isElasticityLawOn_linearElasticityLaw hE₁)
        (isElasticityLawOn_linearElasticityLaw hE₂) u := rfl

/-- Inner-product representation `(A u, v)_V = E₁ (u₁, v₁)_{V₁} + E₂ (u₂, v₂)_{V₂}` for the
linear Hookean elasticity operator. -/
theorem inner_linearElasticityOp_eq {a b l E₁ E₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (u v : SpringRodsSpace a b l ha hb) :
    ⟪linearElasticityOp ha hb hE₁ hE₂ u, v⟫_ℝ =
      E₁ * ⟪(WithLp.ofLp u).1, (WithLp.ofLp v).1⟫_ℝ +
        E₂ * ⟪(WithLp.ofLp u).2, (WithLp.ofLp v).2⟫_ℝ := by
  rw [linearElasticityOp_apply, inner_elasticityOp_eq,
    LeftPinnedH1.inner_eq_setIntegral ha, RightPinnedH1.inner_eq_setIntegral hb,
    ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [linearElasticityLaw_apply]
    ring
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [linearElasticityLaw_apply]
    ring

/-- Symmetry `(A u, v)_V = (A v, u)_V` of the Hookean elasticity operator (Section 6, line 1066). -/
theorem inner_linearElasticityOp_symm {a b l E₁ E₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (u v : SpringRodsSpace a b l ha hb) :
    ⟪linearElasticityOp ha hb hE₁ hE₂ u, v⟫_ℝ =
      ⟪linearElasticityOp ha hb hE₁ hE₂ v, u⟫_ℝ := by
  rw [inner_linearElasticityOp_eq, inner_linearElasticityOp_eq,
    real_inner_comm (WithLp.ofLp u).1, real_inner_comm (WithLp.ofLp u).2]

/-- Positive semi-definiteness `(A u, u)_V ≥ 0` of the Hookean elasticity operator. -/
theorem inner_linearElasticityOp_self_nonneg {a b l E₁ E₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (u : SpringRodsSpace a b l ha hb) :
    0 ≤ ⟪linearElasticityOp ha hb hE₁ hE₂ u, u⟫_ℝ := by
  rw [inner_linearElasticityOp_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  positivity

/-- The Hookean elasticity operator maps `0` to `0`. -/
theorem linearElasticityOp_zero {a b l E₁ E₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) :
    linearElasticityOp ha hb hE₁ hE₂ 0 = 0 := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_linearElasticityOp_eq]
  simp

/-- Additivity `A (u + w) = A u + A w` of the Hookean elasticity operator (Section 6, line 1066). -/
theorem linearElasticityOp_add {a b l E₁ E₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (u w : SpringRodsSpace a b l ha hb) :
    linearElasticityOp ha hb hE₁ hE₂ (u + w) =
      linearElasticityOp ha hb hE₁ hE₂ u + linearElasticityOp ha hb hE₁ hE₂ w := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_add_left, inner_linearElasticityOp_eq, inner_linearElasticityOp_eq,
    inner_linearElasticityOp_eq]
  simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

/-- Subtractivity `A (u - w) = A u - A w` of the Hookean elasticity operator. -/
theorem linearElasticityOp_sub {a b l E₁ E₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (u w : SpringRodsSpace a b l ha hb) :
    linearElasticityOp ha hb hE₁ hE₂ (u - w) =
      linearElasticityOp ha hb hE₁ hE₂ u - linearElasticityOp ha hb hE₁ hE₂ w := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_sub_left, inner_linearElasticityOp_eq, inner_linearElasticityOp_eq,
    inner_linearElasticityOp_eq]
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
  ring

/-- Homogeneity `A (r • u) = r • A u` of the Hookean elasticity operator (Section 6, line 1066). -/
theorem linearElasticityOp_smul {a b l E₁ E₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (r : ℝ) (u : SpringRodsSpace a b l ha hb) :
    linearElasticityOp ha hb hE₁ hE₂ (r • u) =
      r • linearElasticityOp ha hb hE₁ hE₂ u := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_smul_left, RCLike.conj_to_real, inner_linearElasticityOp_eq,
    inner_linearElasticityOp_eq]
  simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, inner_smul_left, RCLike.conj_to_real]
  ring

/-! ### 2. Primitive piecewise-quadratic spring potential `\hat{p}` (`\eqref{cone}`) -/

/-- Primitive piecewise-quadratic potential `\hat{p}(r)` of the asymmetric piecewise-linear
spring (`\eqref{cone}`). -/
@[expose] def piecewiseQuadraticPotential (l k₁ k₂ r : ℝ) : ℝ :=
  if r < 2 * l then (k₁ / 2) * (r - 2 * l) ^ 2 else (k₂ / 2) * (r - 2 * l) ^ 2

theorem piecewiseQuadraticPotential_def (l k₁ k₂ r : ℝ) :
    piecewiseQuadraticPotential l k₁ k₂ r =
      if r < 2 * l then (k₁ / 2) * (r - 2 * l) ^ 2 else (k₂ / 2) * (r - 2 * l) ^ 2 := rfl

@[simp, grind =]
theorem piecewiseQuadraticPotential_apply (l k₁ k₂ r : ℝ) :
    piecewiseQuadraticPotential l k₁ k₂ r =
      if r < 2 * l then (k₁ / 2) * (r - 2 * l) ^ 2 else (k₂ / 2) * (r - 2 * l) ^ 2 := rfl

/-- Evaluation of `piecewiseQuadraticPotential` in the compression regime `r < 2l`. -/
theorem piecewiseQuadraticPotential_apply_of_lt {l k₁ k₂ r : ℝ} (hr : r < 2 * l) :
    piecewiseQuadraticPotential l k₁ k₂ r = (k₁ / 2) * (r - 2 * l) ^ 2 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hr h

/-- Evaluation of `piecewiseQuadraticPotential` in the extension/equilibrium regime `2l ≤ r`. -/
theorem piecewiseQuadraticPotential_apply_of_le {l k₁ k₂ r : ℝ} (hr : 2 * l ≤ r) :
    piecewiseQuadraticPotential l k₁ k₂ r = (k₂ / 2) * (r - 2 * l) ^ 2 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hr)

/-- At the natural spring length `r = 2l`, `\hat{p}(2l) = 0`. -/
@[grind =]
theorem piecewiseQuadraticPotential_two_mul (l k₁ k₂ : ℝ) :
    piecewiseQuadraticPotential l k₁ k₂ (2 * l) = 0 := by
  simp [piecewiseQuadraticPotential_apply]

/-- When `k₁ ≥ 0` and `k₂ ≥ 0`, `\hat{p}(r) ≥ 0` for all `r : ℝ`. -/
theorem piecewiseQuadraticPotential_nonneg {l k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (r : ℝ) :
    0 ≤ piecewiseQuadraticPotential l k₁ k₂ r := by
  rw [piecewiseQuadraticPotential_apply]
  split_ifs <;> positivity

private lemma intervalIntegral_neg_linear_spring (l k α β : ℝ) :
    (∫ s in α..β, -k * (s - 2 * l)) =
      (-(k / 2) * (β - 2 * l) ^ 2) - (-(k / 2) * (α - 2 * l) ^ 2) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ -(k / 2) * (s - 2 * l) ^ 2) (fun s _ ↦ ?_)
    ((by fun_prop : Continuous fun s : ℝ ↦ -k * (s - 2 * l)).intervalIntegrable α β)
  have hd : HasDerivAt (fun s : ℝ ↦ -(k / 2) * ((s - 2 * l) * (s - 2 * l)))
      (-(k / 2) * (1 * (s - 2 * l) + (s - 2 * l) * 1)) s :=
    (((hasDerivAt_id s).sub_const (2 * l)).mul ((hasDerivAt_id s).sub_const (2 * l))).const_mul
      (-(k / 2))
  have heq : (fun s : ℝ ↦ -(k / 2) * (s - 2 * l) ^ 2) =
      (fun s : ℝ ↦ -(k / 2) * ((s - 2 * l) * (s - 2 * l))) := funext fun _ ↦ by ring
  rw [heq]
  exact hd.congr_deriv (by ring)

/-- Exact antiderivative formula `\hat{p}(r) = -\int_{2l}^r p(s)\,ds` (`\eqref{cone}`). -/
theorem piecewiseQuadraticPotential_eq_neg_integral (l k₁ k₂ r : ℝ) :
    piecewiseQuadraticPotential l k₁ k₂ r =
      -∫ s in (2 * l)..r, piecewiseLinearSpring l k₁ k₂ s := by
  rcases lt_or_ge r (2 * l) with hr | hr
  · rw [piecewiseQuadraticPotential_apply_of_lt hr]
    have hcongr : (∫ s in (2 * l)..r, piecewiseLinearSpring l k₁ k₂ s) =
        ∫ s in (2 * l)..r, -k₁ * (s - 2 * l) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_ge hr.le] at hs
      rcases hs.2.lt_or_eq with hlt | rfl
      · exact piecewiseLinearSpring_apply_of_lt hlt
      · simp [piecewiseLinearSpring_apply]
    rw [hcongr, intervalIntegral_neg_linear_spring]
    ring
  · rw [piecewiseQuadraticPotential_apply_of_le hr]
    have hcongr : (∫ s in (2 * l)..r, piecewiseLinearSpring l k₁ k₂ s) =
        ∫ s in (2 * l)..r, -k₂ * (s - 2 * l) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hr] at hs
      exact piecewiseLinearSpring_apply_of_le hs.1
    rw [hcongr, intervalIntegral_neg_linear_spring]
    ring

/-- Continuity of `\hat{p}` on `ℝ`. -/
theorem continuous_piecewiseQuadraticPotential (l k₁ k₂ : ℝ) :
    Continuous (piecewiseQuadraticPotential l k₁ k₂) := by
  have h1 : Continuous fun r : ℝ ↦ (k₁ / 2) * (r - 2 * l) ^ 2 := by fun_prop
  have h2 : Continuous fun r : ℝ ↦ (k₂ / 2) * (r - 2 * l) ^ 2 := by fun_prop
  refine h1.if (fun r hr ↦ ?_) h2
  change r ∈ frontier (Iio (2 * l)) at hr
  rw [frontier_Iio, Set.mem_singleton_iff] at hr
  subst hr
  ring

private lemma quad_convex_combination {k a b u v : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (k / 2) * (a * u + b * v) ^ 2 ≤ a * ((k / 2) * u ^ 2) + b * ((k / 2) * v ^ 2) := by
  have hdiff : a * ((k / 2) * u ^ 2) + b * ((k / 2) * v ^ 2) - (k / 2) * (a * u + b * v) ^ 2 =
      (k / 2) * a * b * (u - v) ^ 2 := by
    calc a * ((k / 2) * u ^ 2) + b * ((k / 2) * v ^ 2) - (k / 2) * (a * u + b * v) ^ 2
        = (k / 2) * ((a - a ^ 2) * u ^ 2 - 2 * a * b * u * v + (b - b ^ 2) * v ^ 2) := by ring
      _ = (k / 2) * ((a * (a + b) - a ^ 2) * u ^ 2 - 2 * a * b * u * v +
            (b * (a + b) - b ^ 2) * v ^ 2) := by rw [hab, mul_one, mul_one]
      _ = (k / 2) * a * b * (u - v) ^ 2 := by ring
  have hnonneg : 0 ≤ (k / 2) * a * b * (u - v) ^ 2 := by positivity
  linarith

private lemma mixed_sign_quad_le {k₁ k₂ a b u v : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hu : u < 0) (hv : 0 ≤ v) :
    (if a * u + b * v < 0 then (k₁ / 2) * (a * u + b * v) ^ 2
      else (k₂ / 2) * (a * u + b * v) ^ 2) ≤
      a * ((k₁ / 2) * u ^ 2) + b * ((k₂ / 2) * v ^ 2) := by
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  split_ifs with hw
  · have hlow : a * u ≤ a * u + b * v := le_add_of_nonneg_right (mul_nonneg hb hv)
    have hsq1 : (a * u + b * v) ^ 2 ≤ (a * u) ^ 2 := by nlinarith
    have hsq2 : (a * u) ^ 2 ≤ a * u ^ 2 := by
      have : (a * u) ^ 2 = (a ^ 2) * u ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg u)
    have hterm : (k₁ / 2) * (a * u + b * v) ^ 2 ≤ a * ((k₁ / 2) * u ^ 2) := by
      have : a * ((k₁ / 2) * u ^ 2) = (k₁ / 2) * (a * u ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (hsq1.trans hsq2) (by positivity)
    linarith [show 0 ≤ b * ((k₂ / 2) * v ^ 2) by positivity]
  · push Not at hw
    have hhigh : a * u + b * v ≤ b * v := by nlinarith
    have hsq1 : (a * u + b * v) ^ 2 ≤ (b * v) ^ 2 := by nlinarith
    have hsq2 : (b * v) ^ 2 ≤ b * v ^ 2 := by
      have : (b * v) ^ 2 = (b ^ 2) * v ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg v)
    have hterm : (k₂ / 2) * (a * u + b * v) ^ 2 ≤ b * ((k₂ / 2) * v ^ 2) := by
      have : b * ((k₂ / 2) * v ^ 2) = (k₂ / 2) * (b * v ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (hsq1.trans hsq2) (by positivity)
    linarith [show 0 ≤ a * ((k₁ / 2) * u ^ 2) by positivity]

/-- Convexity of `\hat{p}` on `ℝ` for nonnegative stiffnesses `k₁, k₂ ≥ 0`
(Section 6, line 1047). -/
theorem convexOn_piecewiseQuadraticPotential (l : ℝ) {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) :
    ConvexOn ℝ Set.univ (piecewiseQuadraticPotential l k₁ k₂) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [piecewiseQuadraticPotential_apply, smul_eq_mul]
  set u := x - 2 * l
  set v := y - 2 * l
  have hcomb : a * x + b * y - 2 * l = a * u + b * v := by
    calc a * x + b * y - 2 * l = a * x + b * y - (a + b) * (2 * l) := by rw [hab, one_mul]
      _ = a * u + b * v := by dsimp [u, v]; ring
  have hlt_iff : ∀ z : ℝ, (z < 2 * l) = (z - 2 * l < 0) := fun z ↦ propext sub_lt_zero.symm
  simp only [hlt_iff]
  rw [hcomb]
  change (if a * u + b * v < 0 then (k₁ / 2) * (a * u + b * v) ^ 2
      else (k₂ / 2) * (a * u + b * v) ^ 2) ≤
    a * (if u < 0 then (k₁ / 2) * u ^ 2 else (k₂ / 2) * u ^ 2) +
      b * (if v < 0 then (k₁ / 2) * v ^ 2 else (k₂ / 2) * v ^ 2)
  rcases lt_or_ge u 0 with hu | hu <;> rcases lt_or_ge v 0 with hv | hv
  · have hw : a * u + b * v < 0 := by
      rcases eq_or_lt_of_le ha with rfl | hap
      · rw [zero_add] at hab; subst hab; nlinarith
      · nlinarith
    simp only [hw, hu, hv, ite_true]
    exact quad_convex_combination hk₁ ha hb hab
  · simp only [hu, not_lt.mpr hv, ite_true, ite_false]
    exact mixed_sign_quad_le hk₁ hk₂ ha hb hab hu hv
  · simp only [not_lt.mpr hu, hv, ite_true, ite_false]
    rw [add_comm (a * u) (b * v), add_comm (a * _) (b * _)]
    exact mixed_sign_quad_le hk₁ hk₂ hb ha (by linarith) hv hu
  · have hw : ¬ (a * u + b * v < 0) := not_lt.mpr (by positivity)
    simp only [hw, not_lt.mpr hu, not_lt.mpr hv, ite_false]
    exact quad_convex_combination hk₂ ha hb hab

/-- Subgradient inequality `\hat{p}(s) - \hat{p}(r) \ge -p(r)(s - r)` for `k₁, k₂ ≥ 0`
(`\eqref{pp1}`). -/
theorem piecewiseQuadraticPotential_subgradient (l : ℝ) {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (r s : ℝ) :
    -piecewiseLinearSpring l k₁ k₂ r * (s - r) ≤
      piecewiseQuadraticPotential l k₁ k₂ s - piecewiseQuadraticPotential l k₁ k₂ r := by
  set u := r - 2 * l
  set v := s - 2 * l
  have hsr : s - r = v - u := by dsimp [u, v]; ring
  rcases lt_or_ge r (2 * l) with hr | hr <;> rcases lt_or_ge s (2 * l) with hs | hs
  · rw [piecewiseLinearSpring_apply_of_lt hr, piecewiseQuadraticPotential_apply_of_lt hr,
      piecewiseQuadraticPotential_apply_of_lt hs]
    change -(-k₁ * u) * (s - r) ≤ (k₁ / 2) * v ^ 2 - (k₁ / 2) * u ^ 2
    rw [hsr]
    nlinarith [sq_nonneg (v - u)]
  · rw [piecewiseLinearSpring_apply_of_lt hr, piecewiseQuadraticPotential_apply_of_lt hr,
      piecewiseQuadraticPotential_apply_of_le hs]
    change -(-k₁ * u) * (s - r) ≤ (k₂ / 2) * v ^ 2 - (k₁ / 2) * u ^ 2
    have hu : u < 0 := sub_lt_zero.mpr hr
    have hv : 0 ≤ v := sub_nonneg.mpr hs
    rw [hsr]
    nlinarith [sq_nonneg u, sq_nonneg v, mul_nonpos_of_nonpos_of_nonneg hu.le hv]
  · rw [piecewiseLinearSpring_apply_of_le hr, piecewiseQuadraticPotential_apply_of_le hr,
      piecewiseQuadraticPotential_apply_of_lt hs]
    change -(-k₂ * u) * (s - r) ≤ (k₁ / 2) * v ^ 2 - (k₂ / 2) * u ^ 2
    have hu : 0 ≤ u := sub_nonneg.mpr hr
    have hv : v < 0 := sub_lt_zero.mpr hs
    rw [hsr]
    nlinarith [sq_nonneg u, sq_nonneg v, mul_nonpos_of_nonneg_of_nonpos hu hv.le]
  · rw [piecewiseLinearSpring_apply_of_le hr, piecewiseQuadraticPotential_apply_of_le hr,
      piecewiseQuadraticPotential_apply_of_le hs]
    change -(-k₂ * u) * (s - r) ≤ (k₂ / 2) * v ^ 2 - (k₂ / 2) * u ^ 2
    rw [hsr]
    nlinarith [sq_nonneg (v - u)]

/-! ### 3. Potential `φ(v) = \hat{p}(θ(v))`, VI `(\ref{vi})`, and minimization `(\ref{min})` -/

/-- Spring potential energy functional `φ(v) = \hat{p}(θ(v))` on `V` (Section 6, line 1053). -/
@[expose] def springPotential {a b l : ℝ} (ha : a < -l) (hb : l < b) (k₁ k₂ : ℝ)
    (v : SpringRodsSpace a b l ha hb) : ℝ :=
  piecewiseQuadraticPotential l k₁ k₂ (springLength ha hb v)

theorem springPotential_def {a b l : ℝ} (ha : a < -l) (hb : l < b) (k₁ k₂ : ℝ)
    (v : SpringRodsSpace a b l ha hb) :
    springPotential ha hb k₁ k₂ v =
      piecewiseQuadraticPotential l k₁ k₂ (springLength ha hb v) := rfl

@[simp, grind =]
theorem springPotential_apply {a b l : ℝ} (ha : a < -l) (hb : l < b) (k₁ k₂ : ℝ)
    (v : SpringRodsSpace a b l ha hb) :
    springPotential ha hb k₁ k₂ v =
      piecewiseQuadraticPotential l k₁ k₂ (springLength ha hb v) := rfl

/-- Continuity of `φ : V → ℝ`. -/
theorem continuous_springPotential {a b l : ℝ} (ha : a < -l) (hb : l < b) (k₁ k₂ : ℝ) :
    Continuous (springPotential ha hb k₁ k₂) :=
  (continuous_piecewiseQuadraticPotential l k₁ k₂).comp (continuous_springLength ha hb)

/-- Lower semicontinuity of `φ : V → ℝ`. -/
theorem lowerSemicontinuous_springPotential {a b l : ℝ} (ha : a < -l) (hb : l < b) (k₁ k₂ : ℝ) :
    LowerSemicontinuous (springPotential ha hb k₁ k₂) :=
  (continuous_springPotential ha hb k₁ k₂).lowerSemicontinuous

private lemma springLength_combo {a b l : ℝ} (ha : a < -l) (hb : l < b)
    (u v : SpringRodsSpace a b l ha hb) {r s : ℝ} (hrs : r + s = 1) :
    springLength ha hb (r • u + s • v) =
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

/-- Convexity of `φ : V → ℝ` for `k₁, k₂ ≥ 0`. -/
theorem convexOn_springPotential {a b l : ℝ} (ha : a < -l) (hb : l < b) {k₁ k₂ : ℝ}
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) :
    ConvexOn ℝ Set.univ (springPotential ha hb k₁ k₂) := by
  refine ⟨convex_univ, fun u _ v _ r s hr hs hrs ↦ ?_⟩
  simp only [springPotential_apply, springLength_combo ha hb u v hrs, smul_eq_mul]
  exact (convexOn_piecewiseQuadraticPotential l hk₁ hk₂).2
    (Set.mem_univ _) (Set.mem_univ _) hr hs hrs

/-- Potential majorization `j(u, v) - j(u, u) ≤ φ(v) - φ(u)` (Section 6, line 1056). -/
theorem springFunctional_sub_self_le_springPotential_sub {a b l : ℝ} (ha : a < -l) (hb : l < b)
    {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (u v : SpringRodsSpace a b l ha hb) :
    springFunctional ha hb (piecewiseLinearSpring l k₁ k₂) u v -
        springFunctional ha hb (piecewiseLinearSpring l k₁ k₂) u u ≤
      springPotential ha hb k₁ k₂ v - springPotential ha hb k₁ k₂ u := by
  rw [springFunctional_sub_self, springPotential_apply, springPotential_apply]
  have hsub := piecewiseQuadraticPotential_subgradient l hk₁ hk₂
    (springLength ha hb u) (springLength ha hb v)
  linarith

/-- Every solution of QVI Problem `𝒫_V` (`\eqref{vari}`) solves the second-kind variational
inequality `(\ref{vi})` (Section 6, lines 1058–1060). -/
theorem isSecondKindVISol_of_isSpringRodsVariationalSol
    {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    {u : SpringRodsSpace a b l ha hb}
    (hu : IsSpringRodsVariationalSol ha hb hF₁ hF₂ (piecewiseLinearSpring l k₁ k₂) hf₁ hf₂ u) :
    Quasivariational.IsSecondKindVISol (admissibleSet ha hb) (elasticityOp ha hb hF₁ hF₂)
      (springPotential ha hb k₁ k₂) (bodyForceElem ha hb hf₁ hf₂) u := by
  refine ⟨hu.1, fun v hv ↦ ?_⟩
  have h1 := hu.2 v hv
  have h2 := springFunctional_sub_self_le_springPotential_sub ha hb hk₁ hk₂ u v
  linarith

/-- Equivalence of QVI Problem `𝒫_V` (`\eqref{vari}`) and the second-kind variational inequality
`(\ref{vi})` under `0 < l`, `0 < k₁`, `0 < k₂`, and the sharp smallness condition
`2 max {k₁, k₂} L < min {m₁, m₂}` (Section 6, line 1063). -/
theorem isSpringRodsVariationalSol_iff_isSecondKindVISol
    {a b l m₁ M₁ m₂ M₂ k₁ k₂ : ℝ} (ha : a < -l) (hb : l < b) (hl : 0 < l)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hsm : 2 * max k₁ k₂ * maxRodLength a b l < min m₁ m₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) :
    IsSpringRodsVariationalSol ha hb hF₁ hF₂ (piecewiseLinearSpring l k₁ k₂) hf₁ hf₂ u ↔
      Quasivariational.IsSecondKindVISol (admissibleSet ha hb) (elasticityOp ha hb hF₁ hF₂)
        (springPotential ha hb k₁ k₂) (bodyForceElem ha hb hf₁ hf₂) u := by
  refine ⟨isSecondKindVISol_of_isSpringRodsVariationalSol ha hb hF₁ hF₂ hk₁.le hk₂.le hf₁ hf₂,
    fun hu_vi ↦ ?_⟩
  obtain ⟨u_qvi, hu_qvi, -⟩ := existsUnique_isSpringRodsVariationalSol ha hb hl hF₁ hF₂
    (isSpringLaw_piecewiseLinearSpring hk₁ hk₂) hsm hf₁ hf₂
  have hvi_qvi := isSecondKindVISol_of_isSpringRodsVariationalSol
    ha hb hF₁ hF₂ hk₁.le hk₂.le hf₁ hf₂ hu_qvi
  obtain ⟨_, _, huniq_vi⟩ := Quasivariational.existsUnique_isSecondKindVISol
    (admissibleSet ha hb) (admissibleSet_nonempty ha hb hl.le) (isClosed_admissibleSet ha hb)
    (convex_admissibleSet ha hb) (lt_min hF₁.1 hF₂.1) (stronglyMonotone_elasticityOp ha hb hF₁ hF₂)
    (add_pos hF₁.2.1 hF₂.2.1) (lipschitz_elasticityOp ha hb hF₁ hF₂)
    (convexOn_springPotential ha hb hk₁.le hk₂.le)
    (lowerSemicontinuous_springPotential ha hb k₁ k₂) (bodyForceElem ha hb hf₁ hf₂)
  have heq : u = u_qvi := (huniq_vi u hu_vi).trans (huniq_vi u_qvi hvi_qvi).symm
  rwa [heq]

/-- Total potential energy functional `F(v) = (1/2) (A v, v)_V + φ(v) - (f, v)_V` for Hookean
rods and piecewise-linear spring (`\eqref{minimization-problem}`). -/
@[expose] def springRodsEnergy {a b l E₁ E₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (k₁ k₂ : ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (v : SpringRodsSpace a b l ha hb) : ℝ :=
  (1 / 2 : ℝ) * ⟪linearElasticityOp ha hb hE₁ hE₂ v, v⟫_ℝ +
    springPotential ha hb k₁ k₂ v - ⟪bodyForceElem ha hb hf₁ hf₂, v⟫_ℝ

theorem springRodsEnergy_def {a b l E₁ E₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (k₁ k₂ : ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (v : SpringRodsSpace a b l ha hb) :
    springRodsEnergy ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ v =
      (1 / 2 : ℝ) * ⟪linearElasticityOp ha hb hE₁ hE₂ v, v⟫_ℝ +
        springPotential ha hb k₁ k₂ v - ⟪bodyForceElem ha hb hf₁ hf₂, v⟫_ℝ := rfl

@[simp, grind =]
theorem springRodsEnergy_apply {a b l E₁ E₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (k₁ k₂ : ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (v : SpringRodsSpace a b l ha hb) :
    springRodsEnergy ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ v =
      (1 / 2 : ℝ) * ⟪linearElasticityOp ha hb hE₁ hE₂ v, v⟫_ℝ +
        springPotential ha hb k₁ k₂ v - ⟪bodyForceElem ha hb hf₁ hf₂, v⟫_ℝ := rfl

/-- Energy minimization Problem `\hat{\mathcal{P}}_V` (`\eqref{min}`): find `u ∈ K` minimizing
`springRodsEnergy` over `K`. -/
@[expose] def IsSpringRodsEnergyMinimizer {a b l E₁ E₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (k₁ k₂ : ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) : Prop :=
  u ∈ admissibleSet ha hb ∧
    ∀ v ∈ admissibleSet ha hb,
      springRodsEnergy ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ u ≤
        springRodsEnergy ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ v

theorem isSpringRodsEnergyMinimizer_def {a b l E₁ E₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (k₁ k₂ : ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) :
    IsSpringRodsEnergyMinimizer ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ u =
      (u ∈ admissibleSet ha hb ∧
        ∀ v ∈ admissibleSet ha hb,
          springRodsEnergy ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ u ≤
            springRodsEnergy ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ v) := rfl

@[simp, grind =]
theorem isSpringRodsEnergyMinimizer_iff {a b l E₁ E₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (k₁ k₂ : ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) :
    IsSpringRodsEnergyMinimizer ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ u ↔
      u ∈ admissibleSet ha hb ∧
        ∀ v ∈ admissibleSet ha hb,
          springRodsEnergy ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ u ≤
            springRodsEnergy ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ v := Iff.rfl

private lemma springRodsEnergy_sub_eq {a b l E₁ E₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (k₁ k₂ : ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u v : SpringRodsSpace a b l ha hb) :
    springRodsEnergy ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ v -
        springRodsEnergy ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ u =
      (⟪linearElasticityOp ha hb hE₁ hE₂ u, v - u⟫_ℝ +
        springPotential ha hb k₁ k₂ v - springPotential ha hb k₁ k₂ u -
        ⟪bodyForceElem ha hb hf₁ hf₂, v - u⟫_ℝ) +
      (1 / 2 : ℝ) * ⟪linearElasticityOp ha hb hE₁ hE₂ (v - u), v - u⟫_ℝ := by
  have hv_eq : v = u + (v - u) := (add_sub_cancel u v).symm
  have hquad : ⟪linearElasticityOp ha hb hE₁ hE₂ v, v⟫_ℝ =
      ⟪linearElasticityOp ha hb hE₁ hE₂ u, u⟫_ℝ +
        2 * ⟪linearElasticityOp ha hb hE₁ hE₂ u, v - u⟫_ℝ +
        ⟪linearElasticityOp ha hb hE₁ hE₂ (v - u), v - u⟫_ℝ := by
    conv_lhs => rw [hv_eq]
    rw [linearElasticityOp_add, inner_add_left, inner_add_right, inner_add_right,
      inner_linearElasticityOp_symm ha hb hE₁ hE₂ (v - u) u]
    ring
  have hf_sub : ⟪bodyForceElem ha hb hf₁ hf₂, v⟫_ℝ - ⟪bodyForceElem ha hb hf₁ hf₂, u⟫_ℝ =
      ⟪bodyForceElem ha hb hf₁ hf₂, v - u⟫_ℝ :=
    (inner_sub_right _ v u).symm
  simp only [springRodsEnergy_apply]
  linarith

/-- Equivalence between the second-kind variational inequality `(\ref{vi})` and the energy
minimization problem `\hat{\mathcal{P}}_V` (`\eqref{min}`) for Hookean rods (Section 6,
line 1072). -/
theorem isSecondKindVISol_linear_iff_isSpringRodsEnergyMinimizer
    {a b l E₁ E₂ k₁ k₂ : ℝ} (ha : a < -l) (hb : l < b)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) :
    Quasivariational.IsSecondKindVISol (admissibleSet ha hb)
        (linearElasticityOp ha hb hE₁ hE₂) (springPotential ha hb k₁ k₂)
        (bodyForceElem ha hb hf₁ hf₂) u ↔
      IsSpringRodsEnergyMinimizer ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ u := by
  rw [Quasivariational.isSecondKindVISol_iff, isSpringRodsEnergyMinimizer_iff]
  refine and_congr_right fun huK ↦ ⟨fun hvi v hv ↦ ?_, fun hmin v hv ↦ ?_⟩
  · have hexp := springRodsEnergy_sub_eq ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ u v
    have h1 := hvi v hv
    have h2 := inner_linearElasticityOp_self_nonneg ha hb hE₁ hE₂ (v - u)
    linarith
  · have hstep (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
        ⟪bodyForceElem ha hb hf₁ hf₂, v - u⟫_ℝ ≤
          ⟪linearElasticityOp ha hb hE₁ hE₂ u, v - u⟫_ℝ +
            springPotential ha hb k₁ k₂ v - springPotential ha hb k₁ k₂ u +
            (1 / 2 : ℝ) * t * ⟪linearElasticityOp ha hb hE₁ hE₂ (v - u), v - u⟫_ℝ := by
      set vt := (1 - t) • u + t • v
      have hvtK : vt ∈ admissibleSet ha hb :=
        convex_admissibleSet ha hb huK hv (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
      have hvtu : vt - u = t • (v - u) := by
        dsimp [vt]
        module
      have hφ_vt : springPotential ha hb k₁ k₂ vt ≤
          springPotential ha hb k₁ k₂ u +
            t * (springPotential ha hb k₁ k₂ v - springPotential ha hb k₁ k₂ u) := by
        have h := (convexOn_springPotential ha hb hk₁ hk₂).2
          (Set.mem_univ u) (Set.mem_univ v) (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
        simp only [smul_eq_mul] at h
        linarith
      have hexp := springRodsEnergy_sub_eq ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ u vt
      rw [hvtu, inner_smul_right, inner_smul_right, linearElasticityOp_smul,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hexp
      have hle : 0 ≤ springRodsEnergy ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ vt -
          springRodsEnergy ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ u := sub_nonneg.mpr (hmin vt hvtK)
      have hmul : 0 ≤ t * (⟪linearElasticityOp ha hb hE₁ hE₂ u, v - u⟫_ℝ +
          springPotential ha hb k₁ k₂ v - springPotential ha hb k₁ k₂ u -
          ⟪bodyForceElem ha hb hf₁ hf₂, v - u⟫_ℝ +
          (1 / 2 : ℝ) * t * ⟪linearElasticityOp ha hb hE₁ hE₂ (v - u), v - u⟫_ℝ) := by
        linarith
      have hdiv := nonneg_of_mul_nonneg_right hmul ht0
      linarith
    by_contra hlt
    let δ := ⟪bodyForceElem ha hb hf₁ hf₂, v - u⟫_ℝ -
      (⟪linearElasticityOp ha hb hE₁ hE₂ u, v - u⟫_ℝ +
        springPotential ha hb k₁ k₂ v - springPotential ha hb k₁ k₂ u)
    let c := (1 / 2 : ℝ) * ⟪linearElasticityOp ha hb hE₁ hE₂ (v - u), v - u⟫_ℝ
    have hδ : 0 < δ := sub_pos.mpr (lt_of_not_ge hlt)
    have hc : 0 ≤ c := mul_nonneg (by positivity)
      (inner_linearElasticityOp_self_nonneg ha hb hE₁ hE₂ (v - u))
    rcases eq_or_lt_of_le hc with hc0 | hcp
    · have h1 : δ ≤ 1 * c := by
        have hstep1 := hstep 1 zero_lt_one le_rfl
        change ⟪bodyForceElem ha hb hf₁ hf₂, v - u⟫_ℝ -
          (⟪linearElasticityOp ha hb hE₁ hE₂ u, v - u⟫_ℝ +
            springPotential ha hb k₁ k₂ v - springPotential ha hb k₁ k₂ u) ≤
          1 * ((1 / 2 : ℝ) * ⟪linearElasticityOp ha hb hE₁ hE₂ (v - u), v - u⟫_ℝ)
        linarith
      linarith
    · set t := min 1 (δ / (2 * c))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
      have ht1 : t ≤ 1 := min_le_left _ _
      have htc : t * c ≤ δ / 2 := by
        have hle2 : t ≤ δ / (2 * c) := min_le_right _ _
        calc t * c ≤ (δ / (2 * c)) * c := mul_le_mul_of_nonneg_right hle2 hc
          _ = δ / 2 := by field_simp [hcp.ne']
      have h1 : δ ≤ t * c := by
        have hstept := hstep t ht0 ht1
        change ⟪bodyForceElem ha hb hf₁ hf₂, v - u⟫_ℝ -
          (⟪linearElasticityOp ha hb hE₁ hE₂ u, v - u⟫_ℝ +
            springPotential ha hb k₁ k₂ v - springPotential ha hb k₁ k₂ u) ≤
          t * ((1 / 2 : ℝ) * ⟪linearElasticityOp ha hb hE₁ hE₂ (v - u), v - u⟫_ℝ)
        linarith
      linarith

/-- Equivalence between QVI Problem `𝒫_V` (`\eqref{vari}`) and energy minimization Problem
`\hat{\mathcal{P}}_V` (`\eqref{min}`) for Hookean rods (Section 6, line 1072). -/
theorem isSpringRodsVariationalSol_linear_iff_isSpringRodsEnergyMinimizer
    {a b l E₁ E₂ k₁ k₂ : ℝ} (ha : a < -l) (hb : l < b) (hl : 0 < l)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hsm : 2 * max k₁ k₂ * maxRodLength a b l < min E₁ E₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) :
    IsSpringRodsVariationalSol ha hb (isElasticityLawOn_linearElasticityLaw hE₁)
        (isElasticityLawOn_linearElasticityLaw hE₂) (piecewiseLinearSpring l k₁ k₂)
        hf₁ hf₂ u ↔
      IsSpringRodsEnergyMinimizer ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ u := by
  rw [isSpringRodsVariationalSol_iff_isSecondKindVISol ha hb hl
      (isElasticityLawOn_linearElasticityLaw hE₁) (isElasticityLawOn_linearElasticityLaw hE₂)
      hk₁ hk₂ hsm hf₁ hf₂ u,
    ← linearElasticityOp_def ha hb hE₁ hE₂,
    isSecondKindVISol_linear_iff_isSpringRodsEnergyMinimizer ha hb hE₁ hE₂ hk₁.le hk₂.le hf₁ hf₂ u]

/-- Existence and uniqueness of the energy minimizer solving Problem `\hat{\mathcal{P}}_V`
(`\eqref{min}`) under the sharp smallness condition `2 max {k₁, k₂} L < min {E₁, E₂}`. -/
theorem existsUnique_isSpringRodsEnergyMinimizer
    {a b l E₁ E₂ k₁ k₂ : ℝ} (ha : a < -l) (hb : l < b) (hl : 0 < l)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hsm : 2 * max k₁ k₂ * maxRodLength a b l < min E₁ E₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b))) :
    ∃! u : SpringRodsSpace a b l ha hb,
      IsSpringRodsEnergyMinimizer ha hb hE₁ hE₂ k₁ k₂ hf₁ hf₂ u := by
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_isSpringRodsVariationalSol ha hb hl
    (isElasticityLawOn_linearElasticityLaw hE₁) (isElasticityLawOn_linearElasticityLaw hE₂)
    (isSpringLaw_piecewiseLinearSpring hk₁ hk₂) hsm hf₁ hf₂
  exact ⟨u,
    (isSpringRodsVariationalSol_linear_iff_isSpringRodsEnergyMinimizer
      ha hb hl hE₁ hE₂ hk₁ hk₂ hsm hf₁ hf₂ u).mp hu,
    fun v hv ↦ hu_uniq v
      ((isSpringRodsVariationalSol_linear_iff_isSpringRodsEnergyMinimizer
        ha hb hl hE₁ hE₂ hk₁ hk₂ hsm hf₁ hf₂ v).mpr hv)⟩

/-! ### 4. Section 6 benchmark geometry and closed-form analytical equilibrium solutions -/

/-- Verification of the Section 6 benchmark geometry (`a = -1, b = 1, l = 1/2, E₁ = E₂ = 1`):
`a < -l`, `l < b`, `maxRodLength (-1) 1 (1/2) = 1/2`, and the sharp smallness condition
`2 * max k₁ k₂ * maxRodLength (-1) 1 (1/2) < min 1 1` holds iff `max k₁ k₂ < 1`. -/
theorem benchmarkGeometry_admissible (k₁ k₂ : ℝ) :
    (-1 : ℝ) < -(1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) < (1 : ℝ) ∧
    maxRodLength (-1) 1 (1 / 2) = 1 / 2 ∧
    (2 * max k₁ k₂ * maxRodLength (-1) 1 (1 / 2) < min (1 : ℝ) 1 ↔ max k₁ k₂ < 1) := by
  have hL : maxRodLength (-1) 1 (1 / 2) = 1 / 2 := by
    rw [maxRodLength_def, firstRodLength_def, secondRodLength_def]
    norm_num
  refine ⟨by norm_num, by norm_num, hL, ?_⟩
  rw [hL, min_self]
  constructor <;> intro h <;> linarith

/-- Exact quadratic displacement on the left benchmark rod `[-1, -1/2]` for constant body force
`f₁` and interface stress `s`. -/
@[expose] def benchLeftDisp (f₁ s x : ℝ) : ℝ :=
  s * (x + 1) - (f₁ / 2) * (x + 1) * x

theorem benchLeftDisp_def (f₁ s x : ℝ) :
    benchLeftDisp f₁ s x = s * (x + 1) - (f₁ / 2) * (x + 1) * x := rfl

@[simp, grind =]
theorem benchLeftDisp_apply (f₁ s x : ℝ) :
    benchLeftDisp f₁ s x = s * (x + 1) - (f₁ / 2) * (x + 1) * x := rfl

/-- Exact linear stress on the left benchmark rod `[-1, -1/2]`. -/
@[expose] def benchLeftStress (f₁ s x : ℝ) : ℝ :=
  s + f₁ * (-(1 / 2 : ℝ) - x)

theorem benchLeftStress_def (f₁ s x : ℝ) :
    benchLeftStress f₁ s x = s + f₁ * (-(1 / 2 : ℝ) - x) := rfl

@[simp, grind =]
theorem benchLeftStress_apply (f₁ s x : ℝ) :
    benchLeftStress f₁ s x = s + f₁ * (-(1 / 2 : ℝ) - x) := rfl

/-- Exact quadratic displacement on the right benchmark rod `[1/2, 1]` for constant body force
`f₂` and interface stress `s`. -/
@[expose] def benchRightDisp (f₂ s x : ℝ) : ℝ :=
  -s * (1 - x) + (f₂ / 2) * (1 - x) * x

theorem benchRightDisp_def (f₂ s x : ℝ) :
    benchRightDisp f₂ s x = -s * (1 - x) + (f₂ / 2) * (1 - x) * x := rfl

@[simp, grind =]
theorem benchRightDisp_apply (f₂ s x : ℝ) :
    benchRightDisp f₂ s x = -s * (1 - x) + (f₂ / 2) * (1 - x) * x := rfl

/-- Exact linear stress on the right benchmark rod `[1/2, 1]`. -/
@[expose] def benchRightStress (f₂ s x : ℝ) : ℝ :=
  s - f₂ * (x - 1 / 2 : ℝ)

theorem benchRightStress_def (f₂ s x : ℝ) :
    benchRightStress f₂ s x = s - f₂ * (x - 1 / 2 : ℝ) := rfl

@[simp, grind =]
theorem benchRightStress_apply (f₂ s x : ℝ) :
    benchRightStress f₂ s x = s - f₂ * (x - 1 / 2 : ℝ) := rfl

private lemma hasDerivAt_benchLeftDisp (f₁ s x : ℝ) :
    HasDerivAt (benchLeftDisp f₁ s) (benchLeftStress f₁ s x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ s * (t + 1)) (s * 1) x :=
    ((hasDerivAt_id x).add_const 1).const_mul s
  have h2 : HasDerivAt (fun t : ℝ ↦ (f₁ / 2) * (t + 1) * t)
      (((f₁ / 2) * 1) * x + (f₁ / 2) * (x + 1) * 1) x :=
    ((((hasDerivAt_id x).add_const 1).const_mul (f₁ / 2)).mul (hasDerivAt_id x))
  exact (h1.sub h2).congr_deriv (by simp only [benchLeftStress_apply]; ring)

private lemma hasDerivAt_benchLeftStress (f₁ s x : ℝ) :
    HasDerivAt (benchLeftStress f₁ s) (-f₁) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ s + f₁ * (-(1 / 2 : ℝ) - t)) (f₁ * (0 - 1)) x :=
    ((hasDerivAt_const x (-(1 / 2 : ℝ))).sub (hasDerivAt_id x)).const_mul f₁ |>.const_add s
  exact h1.congr_deriv (by ring)

private lemma hasDerivAt_benchRightDisp (f₂ s x : ℝ) :
    HasDerivAt (benchRightDisp f₂ s) (benchRightStress f₂ s x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -s * (1 - t)) (-s * (0 - 1)) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul (-s)
  have h2 : HasDerivAt (fun t : ℝ ↦ (f₂ / 2) * (1 - t) * t)
      (((f₂ / 2) * (0 - 1)) * x + (f₂ / 2) * (1 - x) * 1) x :=
    ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul (f₂ / 2)).mul
      (hasDerivAt_id x))
  exact (h1.add h2).congr_deriv (by simp only [benchRightStress_apply]; ring)

private lemma hasDerivAt_benchRightStress (f₂ s x : ℝ) :
    HasDerivAt (benchRightStress f₂ s) (-f₂) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ s - f₂ * (t - 1 / 2 : ℝ)) (-(f₂ * 1)) x :=
    (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul f₂).const_sub s
  exact h1.congr_deriv (by ring)

/-- Smoothness (`C¹`) of `benchLeftDisp f₁ s` on `[-1, -1/2]`. -/
theorem contDiffOn_benchLeftDisp (f₁ s : ℝ) :
    ContDiffOn ℝ 1 (benchLeftDisp f₁ s) (Icc (-1) (-(1 / 2 : ℝ))) :=
  (by unfold benchLeftDisp; fun_prop : ContDiff ℝ 1 (benchLeftDisp f₁ s)).contDiffOn

/-- Smoothness (`C¹`) of `benchLeftStress f₁ s` on `[-1, -1/2]`. -/
theorem contDiffOn_benchLeftStress (f₁ s : ℝ) :
    ContDiffOn ℝ 1 (benchLeftStress f₁ s) (Icc (-1) (-(1 / 2 : ℝ))) :=
  (by unfold benchLeftStress; fun_prop : ContDiff ℝ 1 (benchLeftStress f₁ s)).contDiffOn

/-- Smoothness (`C¹`) of `benchRightDisp f₂ s` on `[1/2, 1]`. -/
theorem contDiffOn_benchRightDisp (f₂ s : ℝ) :
    ContDiffOn ℝ 1 (benchRightDisp f₂ s) (Icc (1 / 2 : ℝ) 1) :=
  (by unfold benchRightDisp; fun_prop : ContDiff ℝ 1 (benchRightDisp f₂ s)).contDiffOn

/-- Smoothness (`C¹`) of `benchRightStress f₂ s` on `[1/2, 1]`. -/
theorem contDiffOn_benchRightStress (f₂ s : ℝ) :
    ContDiffOn ℝ 1 (benchRightStress f₂ s) (Icc (1 / 2 : ℝ) 1) :=
  (by unfold benchRightStress; fun_prop : ContDiff ℝ 1 (benchRightStress f₂ s)).contDiffOn

/-- Square-integrability of a constant body force on a bounded open interval `(α, β)`. -/
theorem memLp_const_restrict_Ioo (α β c : ℝ) :
    MemLp (fun _ : ℝ ↦ c) 2 (volume.restrict (Ioo α β)) :=
  (continuousOn_const (s := Icc α β) (c := c)).memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

/-- Reduction of the strong contact problem `IsStrongContactSol` on the symmetric benchmark
geometry (`a = -1, b = 1, l = 1/2, E₁ = E₂ = 1`) with constant body forces `f₁, f₂` to the
algebraic interface conditions on `s` and `θ = 1 - s + (f₂ - f₁) / 8`. -/
theorem isStrongContactSol_symmetricBenchmark (p : ℝ → ℝ) (f₁ f₂ s : ℝ)
    (hθ : 0 ≤ 1 - s + (f₂ - f₁) / 8)
    (hopen : 0 < 1 - s + (f₂ - f₁) / 8 → s = -p (1 - s + (f₂ - f₁) / 8))
    (hcontact : 1 - s + (f₂ - f₁) / 8 = 0 → s ≤ -p 0) :
    IsStrongContactSol (-1) 1 (1 / 2) (linearElasticityLaw 1) (linearElasticityLaw 1) p
      (fun _ ↦ f₁) (fun _ ↦ f₂)
      (benchLeftDisp f₁ s) (benchRightDisp f₂ s)
      (benchLeftStress f₁ s) (benchRightStress f₂ s) := by
  have heq_end : 2 * (1 / 2 : ℝ) + benchRightDisp f₂ s (1 / 2) - benchLeftDisp f₁ s (-(1 / 2)) =
      1 - s + (f₂ - f₁) / 8 := by
    simp only [benchLeftDisp_apply, benchRightDisp_apply]
    ring
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_, ?_, ?_, ?_, fun hlt ↦ ?_,
    fun heq ↦ ?_⟩
  · rw [linearElasticityLaw_apply, (hasDerivAt_benchLeftDisp f₁ s x).deriv, one_mul]
  · rw [linearElasticityLaw_apply, (hasDerivAt_benchRightDisp f₂ s x).deriv, one_mul]
  · rw [(hasDerivAt_benchLeftStress f₁ s x).deriv, neg_add_cancel]
  · rw [(hasDerivAt_benchRightStress f₂ s x).deriv, neg_add_cancel]
  · simp [benchLeftDisp_apply]
  · simp [benchRightDisp_apply]
  · linarith
  · have hpos : 0 < 1 - s + (f₂ - f₁) / 8 := by linarith
    rw [heq_end]
    simp only [benchLeftStress_apply, benchRightStress_apply]
    have hσ₁ : s + f₁ * (-(1 / 2 : ℝ) - -(1 / 2 : ℝ)) = s := by ring
    have hσ₂ : s - f₂ * (1 / 2 - 1 / 2 : ℝ) = s := by ring
    rw [hσ₁, hσ₂]
    exact ⟨hopen hpos, hopen hpos⟩
  · have hzero : 1 - s + (f₂ - f₁) / 8 = 0 := by linarith
    simp only [benchLeftStress_apply, benchRightStress_apply]
    have hσ₁ : s + f₁ * (-(1 / 2 : ℝ) - -(1 / 2 : ℝ)) = s := by ring
    have hσ₂ : s - f₂ * (1 / 2 - 1 / 2 : ℝ) = s := by ring
    rw [hσ₁, hσ₂]
    exact ⟨rfl, hcontact hzero⟩

/-- Lift of the benchmark displacement pair `(benchLeftDisp f₁ s, benchRightDisp f₂ s)` into the
Sobolev space `SpringRodsSpace (-1) 1 (1/2)`. -/
@[expose] def benchDispPair {ha : (-1 : ℝ) < -(1 / 2 : ℝ)} {hb : (1 / 2 : ℝ) < (1 : ℝ)}
    (f₁ f₂ s : ℝ) : SpringRodsSpace (-1) 1 (1 / 2) ha hb :=
  mkPair
    (LeftPinnedH1.ofContDiffOn ha (contDiffOn_benchLeftDisp f₁ s) (by simp [benchLeftDisp_apply]))
    (RightPinnedH1.ofContDiffOn hb (contDiffOn_benchRightDisp f₂ s)
      (by simp [benchRightDisp_apply]))

theorem benchDispPair_def {ha : (-1 : ℝ) < -(1 / 2 : ℝ)} {hb : (1 / 2 : ℝ) < (1 : ℝ)}
    (f₁ f₂ s : ℝ) :
    benchDispPair (ha := ha) (hb := hb) f₁ f₂ s =
      mkPair
        (LeftPinnedH1.ofContDiffOn ha (contDiffOn_benchLeftDisp f₁ s)
          (by simp [benchLeftDisp_apply]))
        (RightPinnedH1.ofContDiffOn hb (contDiffOn_benchRightDisp f₂ s)
          (by simp [benchRightDisp_apply])) := rfl

@[simp, grind =]
theorem springLength_benchDispPair {ha : (-1 : ℝ) < -(1 / 2 : ℝ)} {hb : (1 / 2 : ℝ) < (1 : ℝ)}
    (f₁ f₂ s : ℝ) :
    springLength ha hb (benchDispPair (ha := ha) (hb := hb) f₁ f₂ s) =
      1 - s + (f₂ - f₁) / 8 := by
  simp only [benchDispPair_def, springLength_mkPair, LeftPinnedH1.rightEndEval_ofContDiffOn,
    RightPinnedH1.leftEndEval_ofContDiffOn, benchLeftDisp_apply, benchRightDisp_apply]
  ring

private lemma variational_and_minimizer_of_bench {k₁ k₂ f₁ f₂ s : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hmax : max k₁ k₂ < 1)
    (hstrong : IsStrongContactSol (-1) 1 (1 / 2)
      (linearElasticityLaw 1) (linearElasticityLaw 1)
      (piecewiseLinearSpring (1 / 2) k₁ k₂) (fun _ ↦ f₁) (fun _ ↦ f₂)
      (benchLeftDisp f₁ s) (benchRightDisp f₂ s)
      (benchLeftStress f₁ s) (benchRightStress f₂ s)) :
    let ha : (-1 : ℝ) < -(1 / 2 : ℝ) := by norm_num
    let hb : (1 / 2 : ℝ) < (1 : ℝ) := by norm_num
    let hf₁ : MemLp (fun _ : ℝ ↦ f₁) 2 (volume.restrict (Ioo (-1) (-(1 / 2 : ℝ)))) :=
      memLp_const_restrict_Ioo _ _ _
    let hf₂ : MemLp (fun _ : ℝ ↦ f₂) 2 (volume.restrict (Ioo (1 / 2 : ℝ) 1)) :=
      memLp_const_restrict_Ioo _ _ _
    IsSpringRodsVariationalSol ha hb
        (isElasticityLawOn_linearElasticityLaw zero_lt_one)
        (isElasticityLawOn_linearElasticityLaw zero_lt_one)
        (piecewiseLinearSpring (1 / 2) k₁ k₂) hf₁ hf₂
        (benchDispPair (ha := ha) (hb := hb) f₁ f₂ s) ∧
      IsSpringRodsEnergyMinimizer ha hb zero_lt_one zero_lt_one k₁ k₂ hf₁ hf₂
        (benchDispPair (ha := ha) (hb := hb) f₁ f₂ s) := by
  intro ha hb hf₁ hf₂
  have hvar : IsSpringRodsVariationalSol ha hb
      (isElasticityLawOn_linearElasticityLaw zero_lt_one)
      (isElasticityLawOn_linearElasticityLaw zero_lt_one)
      (piecewiseLinearSpring (1 / 2) k₁ k₂) hf₁ hf₂
      (benchDispPair (ha := ha) (hb := hb) f₁ f₂ s) :=
    isSpringRodsVariationalSol_of_isStrongContactSol ha hb
      (isElasticityLawOn_linearElasticityLaw zero_lt_one)
      (isElasticityLawOn_linearElasticityLaw zero_lt_one)
      (piecewiseLinearSpring (1 / 2) k₁ k₂) hf₁ hf₂
      (contDiffOn_benchLeftDisp f₁ s) (contDiffOn_benchRightDisp f₂ s)
      (contDiffOn_benchLeftStress f₁ s) (contDiffOn_benchRightStress f₂ s) hstrong
  have hsm : 2 * max k₁ k₂ * maxRodLength (-1) 1 (1 / 2) < min (1 : ℝ) 1 :=
    (benchmarkGeometry_admissible k₁ k₂).2.2.2.mpr hmax
  exact ⟨hvar, (isSpringRodsVariationalSol_linear_iff_isSpringRodsEnergyMinimizer
    ha hb (by norm_num) zero_lt_one zero_lt_one hk₁ hk₂ hsm hf₁ hf₂ _).mp hvar⟩

/-- **Experiment 1 (`\label{e1}`, compression)**: for `f₁ = 1`, `f₂ = -1`, and `0 < k₁, k₂ < 1`,
the equilibrium stress is `s = -k₁ / (4 (1 + k₁)) < 0`, the compressed spring length is
`θ = 1 - 1 / (4 (1 + k₁)) ∈ (3/4, 1)`, and the rod-end displacements are
`u₁(-1/2) = 1 / (8 (1 + k₁))` and `u₂(1/2) = -1 / (8 (1 + k₁))`. -/
theorem experiment1_analytical_sol {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hmax : max k₁ k₂ < 1) :
    let s := -k₁ / (4 * (1 + k₁))
    let ha : (-1 : ℝ) < -(1 / 2 : ℝ) := by norm_num
    let hb : (1 / 2 : ℝ) < (1 : ℝ) := by norm_num
    let u := benchDispPair (ha := ha) (hb := hb) 1 (-1) s
    IsStrongContactSol (-1) 1 (1 / 2) (linearElasticityLaw 1) (linearElasticityLaw 1)
        (piecewiseLinearSpring (1 / 2) k₁ k₂) (fun _ ↦ 1) (fun _ ↦ -1)
        (benchLeftDisp 1 s) (benchRightDisp (-1) s)
        (benchLeftStress 1 s) (benchRightStress (-1) s) ∧
      IsSpringRodsVariationalSol ha hb
        (isElasticityLawOn_linearElasticityLaw zero_lt_one)
        (isElasticityLawOn_linearElasticityLaw zero_lt_one)
        (piecewiseLinearSpring (1 / 2) k₁ k₂)
        (memLp_const_restrict_Ioo _ _ 1) (memLp_const_restrict_Ioo _ _ (-1)) u ∧
      IsSpringRodsEnergyMinimizer ha hb zero_lt_one zero_lt_one k₁ k₂
        (memLp_const_restrict_Ioo _ _ 1) (memLp_const_restrict_Ioo _ _ (-1)) u ∧
      springLength ha hb u = 1 - 1 / (4 * (1 + k₁)) ∧
      3 / 4 < springLength ha hb u ∧
      springLength ha hb u < 1 ∧
      benchLeftDisp 1 s (-(1 / 2)) = 1 / (8 * (1 + k₁)) ∧
      benchRightDisp (-1) s (1 / 2) = -(1 / (8 * (1 + k₁))) := by
  intro s ha hb u
  have hk1_pos : (0 : ℝ) < 1 + k₁ := by linarith
  have hθ_eq : 1 - s + ((-1 : ℝ) - 1) / 8 = 1 - 1 / (4 * (1 + k₁)) := by
    dsimp [s]
    field_simp [hk1_pos.ne']
    ring
  have hθ_gt : 3 / 4 < 1 - s + ((-1 : ℝ) - 1) / 8 := by
    rw [hθ_eq]
    have hlt : 1 / (4 * (1 + k₁)) < 1 / 4 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith
  have hθ_lt : 1 - s + ((-1 : ℝ) - 1) / 8 < 1 := by
    rw [hθ_eq]
    have hpos : (0 : ℝ) < 1 / (4 * (1 + k₁)) := by positivity
    linarith
  have hstrong : IsStrongContactSol (-1) 1 (1 / 2)
      (linearElasticityLaw 1) (linearElasticityLaw 1)
      (piecewiseLinearSpring (1 / 2) k₁ k₂) (fun _ ↦ 1) (fun _ ↦ -1)
      (benchLeftDisp 1 s) (benchRightDisp (-1) s)
      (benchLeftStress 1 s) (benchRightStress (-1) s) := by
    refine isStrongContactSol_symmetricBenchmark _ 1 (-1) s (by linarith) (fun _ ↦ ?_)
      (fun h0 ↦ by linarith)
    have hlt2 : 1 - s + ((-1 : ℝ) - 1) / 8 < 2 * (1 / 2 : ℝ) := by linarith
    rw [piecewiseLinearSpring_apply_of_lt hlt2, hθ_eq]
    dsimp [s]
    field_simp [hk1_pos.ne']
    ring
  obtain ⟨hvar, hmin⟩ := variational_and_minimizer_of_bench hk₁ hk₂ hmax hstrong
  have hlen : springLength ha hb u = 1 - 1 / (4 * (1 + k₁)) := by
    dsimp [u]
    rw [springLength_benchDispPair, hθ_eq]
  have hu1 : benchLeftDisp 1 s (-(1 / 2)) = 1 / (8 * (1 + k₁)) := by
    simp only [benchLeftDisp_apply, s]
    field_simp [hk1_pos.ne']
    ring
  have hu2 : benchRightDisp (-1) s (1 / 2) = -(1 / (8 * (1 + k₁))) := by
    simp only [benchRightDisp_apply, s]
    field_simp [hk1_pos.ne']
    ring
  refine ⟨hstrong, hvar, hmin, hlen, ?_, ?_, hu1, hu2⟩ <;> linarith

/-- **Experiment 2 (`\label{e2}`, extension)**: for `f₁ = -1`, `f₂ = 1`, and `0 < k₁, k₂ < 1`,
the equilibrium stress is `s = k₂ / (4 (1 + k₂)) > 0`, the extended spring length is
`θ = 1 + 1 / (4 (1 + k₂)) > 1`, and the rod-end displacements are
`u₁(-1/2) = -1 / (8 (1 + k₂))` and `u₂(1/2) = 1 / (8 (1 + k₂))`. -/
theorem experiment2_analytical_sol {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hmax : max k₁ k₂ < 1) :
    let s := k₂ / (4 * (1 + k₂))
    let ha : (-1 : ℝ) < -(1 / 2 : ℝ) := by norm_num
    let hb : (1 / 2 : ℝ) < (1 : ℝ) := by norm_num
    let u := benchDispPair (ha := ha) (hb := hb) (-1) 1 s
    IsStrongContactSol (-1) 1 (1 / 2) (linearElasticityLaw 1) (linearElasticityLaw 1)
        (piecewiseLinearSpring (1 / 2) k₁ k₂) (fun _ ↦ -1) (fun _ ↦ 1)
        (benchLeftDisp (-1) s) (benchRightDisp 1 s)
        (benchLeftStress (-1) s) (benchRightStress 1 s) ∧
      IsSpringRodsVariationalSol ha hb
        (isElasticityLawOn_linearElasticityLaw zero_lt_one)
        (isElasticityLawOn_linearElasticityLaw zero_lt_one)
        (piecewiseLinearSpring (1 / 2) k₁ k₂)
        (memLp_const_restrict_Ioo _ _ (-1)) (memLp_const_restrict_Ioo _ _ 1) u ∧
      IsSpringRodsEnergyMinimizer ha hb zero_lt_one zero_lt_one k₁ k₂
        (memLp_const_restrict_Ioo _ _ (-1)) (memLp_const_restrict_Ioo _ _ 1) u ∧
      springLength ha hb u = 1 + 1 / (4 * (1 + k₂)) ∧
      1 < springLength ha hb u ∧
      benchLeftDisp (-1) s (-(1 / 2)) = -(1 / (8 * (1 + k₂))) ∧
      benchRightDisp 1 s (1 / 2) = 1 / (8 * (1 + k₂)) := by
  intro s ha hb u
  have hk2_pos : (0 : ℝ) < 1 + k₂ := by linarith
  have hθ_eq : 1 - s + ((1 : ℝ) - (-1)) / 8 = 1 + 1 / (4 * (1 + k₂)) := by
    dsimp [s]
    field_simp [hk2_pos.ne']
    ring
  have hθ_gt : 1 < 1 - s + ((1 : ℝ) - (-1)) / 8 := by
    rw [hθ_eq]
    have hpos : (0 : ℝ) < 1 / (4 * (1 + k₂)) := by positivity
    linarith
  have hstrong : IsStrongContactSol (-1) 1 (1 / 2)
      (linearElasticityLaw 1) (linearElasticityLaw 1)
      (piecewiseLinearSpring (1 / 2) k₁ k₂) (fun _ ↦ -1) (fun _ ↦ 1)
      (benchLeftDisp (-1) s) (benchRightDisp 1 s)
      (benchLeftStress (-1) s) (benchRightStress 1 s) := by
    refine isStrongContactSol_symmetricBenchmark _ (-1) 1 s (by linarith) (fun _ ↦ ?_)
      (fun h0 ↦ by linarith)
    have hle2 : 2 * (1 / 2 : ℝ) ≤ 1 - s + ((1 : ℝ) - (-1)) / 8 := by linarith
    rw [piecewiseLinearSpring_apply_of_le hle2, hθ_eq]
    dsimp [s]
    field_simp [hk2_pos.ne']
    ring
  obtain ⟨hvar, hmin⟩ := variational_and_minimizer_of_bench hk₁ hk₂ hmax hstrong
  have hlen : springLength ha hb u = 1 + 1 / (4 * (1 + k₂)) := by
    dsimp [u]
    rw [springLength_benchDispPair, hθ_eq]
  have hu1 : benchLeftDisp (-1) s (-(1 / 2)) = -(1 / (8 * (1 + k₂))) := by
    simp only [benchLeftDisp_apply, s]
    field_simp [hk2_pos.ne']
    ring
  have hu2 : benchRightDisp 1 s (1 / 2) = 1 / (8 * (1 + k₂)) := by
    simp only [benchRightDisp_apply, s]
    field_simp [hk2_pos.ne']
    ring
  refine ⟨hstrong, hvar, hmin, hlen, ?_, hu1, hu2⟩
  linarith

/-- **Experiment 4 (`\label{e5}`, equal forces / zero spring deformation)**: for `f₁ = f₂ = 1`
and `0 < k₁, k₂ < 1`, the interface stress vanishes (`s = 0`), the spring retains its natural
length `θ = 1 = 2l`, and both rod ends translate equally by `u₁(-1/2) = u₂(1/2) = 1/8`. -/
theorem experiment4_analytical_sol {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hmax : max k₁ k₂ < 1) :
    let ha : (-1 : ℝ) < -(1 / 2 : ℝ) := by norm_num
    let hb : (1 / 2 : ℝ) < (1 : ℝ) := by norm_num
    let u := benchDispPair (ha := ha) (hb := hb) 1 1 0
    IsStrongContactSol (-1) 1 (1 / 2) (linearElasticityLaw 1) (linearElasticityLaw 1)
        (piecewiseLinearSpring (1 / 2) k₁ k₂) (fun _ ↦ 1) (fun _ ↦ 1)
        (benchLeftDisp 1 0) (benchRightDisp 1 0)
        (benchLeftStress 1 0) (benchRightStress 1 0) ∧
      IsSpringRodsVariationalSol ha hb
        (isElasticityLawOn_linearElasticityLaw zero_lt_one)
        (isElasticityLawOn_linearElasticityLaw zero_lt_one)
        (piecewiseLinearSpring (1 / 2) k₁ k₂)
        (memLp_const_restrict_Ioo _ _ 1) (memLp_const_restrict_Ioo _ _ 1) u ∧
      IsSpringRodsEnergyMinimizer ha hb zero_lt_one zero_lt_one k₁ k₂
        (memLp_const_restrict_Ioo _ _ 1) (memLp_const_restrict_Ioo _ _ 1) u ∧
      springLength ha hb u = 1 ∧
      benchLeftDisp 1 0 (-(1 / 2)) = 1 / 8 ∧
      benchRightDisp 1 0 (1 / 2) = 1 / 8 := by
  intro ha hb u
  have hstrong : IsStrongContactSol (-1) 1 (1 / 2)
      (linearElasticityLaw 1) (linearElasticityLaw 1)
      (piecewiseLinearSpring (1 / 2) k₁ k₂) (fun _ ↦ 1) (fun _ ↦ 1)
      (benchLeftDisp 1 0) (benchRightDisp 1 0)
      (benchLeftStress 1 0) (benchRightStress 1 0) := by
    refine isStrongContactSol_symmetricBenchmark _ 1 1 0 (by norm_num) (fun _ ↦ ?_)
      (fun h0 ↦ by norm_num at h0)
    simp [piecewiseLinearSpring_apply]
  obtain ⟨hvar, hmin⟩ := variational_and_minimizer_of_bench hk₁ hk₂ hmax hstrong
  have hlen : springLength ha hb u = 1 := by
    dsimp [u]
    rw [springLength_benchDispPair]
    norm_num
  have hu1 : benchLeftDisp 1 0 (-(1 / 2)) = 1 / 8 := by
    simp [benchLeftDisp_apply]
    norm_num
  have hu2 : benchRightDisp 1 0 (1 / 2) = 1 / 8 := by
    simp [benchRightDisp_apply]
    norm_num
  exact ⟨hstrong, hvar, hmin, hlen, hu1, hu2⟩

/-- **Experiment 5 (`\label{e5.5}`, full-compression contact regime `0 < k₁ ≤ 1/2`)**: for
`f₁ = 6`, `f₂ = -6`, `0 < k₁ ≤ 1/2`, and `0 < k₂ < 1`, the spring is completely compressed to
`θ = 0`, the rod ends stay in contact at `u₁(-1/2) = 1/2` and `u₂(1/2) = -1/2` independently of
`k₁`, and the contact stress `s = -1/2` satisfies `s ≤ -p(0) = -k₁`. -/
theorem experiment5_contact_analytical_sol {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁_le : k₁ ≤ 1 / 2)
    (hk₂ : 0 < k₂) (hmax : max k₁ k₂ < 1) :
    let ha : (-1 : ℝ) < -(1 / 2 : ℝ) := by norm_num
    let hb : (1 / 2 : ℝ) < (1 : ℝ) := by norm_num
    let u := benchDispPair (ha := ha) (hb := hb) 6 (-6) (-(1 / 2))
    IsStrongContactSol (-1) 1 (1 / 2) (linearElasticityLaw 1) (linearElasticityLaw 1)
        (piecewiseLinearSpring (1 / 2) k₁ k₂) (fun _ ↦ 6) (fun _ ↦ -6)
        (benchLeftDisp 6 (-(1 / 2))) (benchRightDisp (-6) (-(1 / 2)))
        (benchLeftStress 6 (-(1 / 2))) (benchRightStress (-6) (-(1 / 2))) ∧
      IsSpringRodsVariationalSol ha hb
        (isElasticityLawOn_linearElasticityLaw zero_lt_one)
        (isElasticityLawOn_linearElasticityLaw zero_lt_one)
        (piecewiseLinearSpring (1 / 2) k₁ k₂)
        (memLp_const_restrict_Ioo _ _ 6) (memLp_const_restrict_Ioo _ _ (-6)) u ∧
      IsSpringRodsEnergyMinimizer ha hb zero_lt_one zero_lt_one k₁ k₂
        (memLp_const_restrict_Ioo _ _ 6) (memLp_const_restrict_Ioo _ _ (-6)) u ∧
      springLength ha hb u = 0 ∧
      benchLeftDisp 6 (-(1 / 2)) (-(1 / 2)) = 1 / 2 ∧
      benchRightDisp (-6) (-(1 / 2)) (1 / 2) = -(1 / 2) := by
  intro ha hb u
  have hstrong : IsStrongContactSol (-1) 1 (1 / 2)
      (linearElasticityLaw 1) (linearElasticityLaw 1)
      (piecewiseLinearSpring (1 / 2) k₁ k₂) (fun _ ↦ 6) (fun _ ↦ -6)
      (benchLeftDisp 6 (-(1 / 2))) (benchRightDisp (-6) (-(1 / 2)))
      (benchLeftStress 6 (-(1 / 2))) (benchRightStress (-6) (-(1 / 2))) := by
    refine isStrongContactSol_symmetricBenchmark _ 6 (-6) (-(1 / 2)) (by norm_num)
      (fun hpos ↦ by norm_num at hpos) (fun _ ↦ ?_)
    rw [piecewiseLinearSpring_apply_of_lt (by norm_num : (0 : ℝ) < 2 * (1 / 2))]
    linarith
  obtain ⟨hvar, hmin⟩ := variational_and_minimizer_of_bench hk₁ hk₂ hmax hstrong
  have hlen : springLength ha hb u = 0 := by
    dsimp [u]
    rw [springLength_benchDispPair]
    norm_num
  have hu1 : benchLeftDisp 6 (-(1 / 2)) (-(1 / 2)) = 1 / 2 := by
    simp [benchLeftDisp_apply]
    norm_num
  have hu2 : benchRightDisp (-6) (-(1 / 2)) (1 / 2) = -(1 / 2) := by
    simp [benchRightDisp_apply]
    norm_num
  exact ⟨hstrong, hvar, hmin, hlen, hu1, hu2⟩

/-- **Experiment 5 (`\label{e5.5}`, separated compression regime `1/2 < k₁ < 1`)**: for
`f₁ = 6`, `f₂ = -6`, `1/2 < k₁ < 1`, and `0 < k₂ < 1`, the spring separates the rod ends to
`θ = (2 k₁ - 1) / (2 (1 + k₁)) > 0` with interface stress `s = -3 k₁ / (2 (1 + k₁))` and rod-end
displacements `u₁(-1/2) = 3 / (4 (1 + k₁))` and `u₂(1/2) = -3 / (4 (1 + k₁))`. -/
theorem experiment5_separated_analytical_sol {k₁ k₂ : ℝ} (hk₁ : 1 / 2 < k₁) (hk₂ : 0 < k₂)
    (hmax : max k₁ k₂ < 1) :
    let s := -3 * k₁ / (2 * (1 + k₁))
    let ha : (-1 : ℝ) < -(1 / 2 : ℝ) := by norm_num
    let hb : (1 / 2 : ℝ) < (1 : ℝ) := by norm_num
    let u := benchDispPair (ha := ha) (hb := hb) 6 (-6) s
    IsStrongContactSol (-1) 1 (1 / 2) (linearElasticityLaw 1) (linearElasticityLaw 1)
        (piecewiseLinearSpring (1 / 2) k₁ k₂) (fun _ ↦ 6) (fun _ ↦ -6)
        (benchLeftDisp 6 s) (benchRightDisp (-6) s)
        (benchLeftStress 6 s) (benchRightStress (-6) s) ∧
      IsSpringRodsVariationalSol ha hb
        (isElasticityLawOn_linearElasticityLaw zero_lt_one)
        (isElasticityLawOn_linearElasticityLaw zero_lt_one)
        (piecewiseLinearSpring (1 / 2) k₁ k₂)
        (memLp_const_restrict_Ioo _ _ 6) (memLp_const_restrict_Ioo _ _ (-6)) u ∧
      IsSpringRodsEnergyMinimizer ha hb zero_lt_one zero_lt_one k₁ k₂
        (memLp_const_restrict_Ioo _ _ 6) (memLp_const_restrict_Ioo _ _ (-6)) u ∧
      springLength ha hb u = (2 * k₁ - 1) / (2 * (1 + k₁)) ∧
      0 < springLength ha hb u ∧
      benchLeftDisp 6 s (-(1 / 2)) = 3 / (4 * (1 + k₁)) ∧
      benchRightDisp (-6) s (1 / 2) = -(3 / (4 * (1 + k₁))) := by
  intro s ha hb u
  have hk1_pos : (0 : ℝ) < 1 + k₁ := by linarith
  have hθ_eq : 1 - s + ((-6 : ℝ) - 6) / 8 = (2 * k₁ - 1) / (2 * (1 + k₁)) := by
    dsimp [s]
    field_simp [hk1_pos.ne']
    ring
  have hθ_pos : 0 < 1 - s + ((-6 : ℝ) - 6) / 8 := by
    rw [hθ_eq]
    exact div_pos (by linarith) (by positivity)
  have hθ_lt : 1 - s + ((-6 : ℝ) - 6) / 8 < 1 := by
    rw [hθ_eq, div_lt_one (by positivity)]
    linarith
  have hstrong : IsStrongContactSol (-1) 1 (1 / 2)
      (linearElasticityLaw 1) (linearElasticityLaw 1)
      (piecewiseLinearSpring (1 / 2) k₁ k₂) (fun _ ↦ 6) (fun _ ↦ -6)
      (benchLeftDisp 6 s) (benchRightDisp (-6) s)
      (benchLeftStress 6 s) (benchRightStress (-6) s) := by
    refine isStrongContactSol_symmetricBenchmark _ 6 (-6) s hθ_pos.le (fun _ ↦ ?_)
      (fun h0 ↦ by linarith)
    have hlt2 : 1 - s + ((-6 : ℝ) - 6) / 8 < 2 * (1 / 2 : ℝ) := by linarith
    rw [piecewiseLinearSpring_apply_of_lt hlt2, hθ_eq]
    dsimp [s]
    field_simp [hk1_pos.ne']
    ring
  obtain ⟨hvar, hmin⟩ := variational_and_minimizer_of_bench (by linarith) hk₂ hmax hstrong
  have hlen : springLength ha hb u = (2 * k₁ - 1) / (2 * (1 + k₁)) := by
    dsimp [u]
    rw [springLength_benchDispPair, hθ_eq]
  have hu1 : benchLeftDisp 6 s (-(1 / 2)) = 3 / (4 * (1 + k₁)) := by
    simp only [benchLeftDisp_apply, s]
    field_simp [hk1_pos.ne']
    ring
  have hu2 : benchRightDisp (-6) s (1 / 2) = -(3 / (4 * (1 + k₁))) := by
    simp only [benchRightDisp_apply, s]
    field_simp [hk1_pos.ne']
    ring
  refine ⟨hstrong, hvar, hmin, hlen, ?_, hu1, hu2⟩
  linarith

end Papers.arxiv_2309_04365

end
