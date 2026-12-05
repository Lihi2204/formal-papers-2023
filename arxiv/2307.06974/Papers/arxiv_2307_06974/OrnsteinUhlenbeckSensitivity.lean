module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Ramirez, Juan M. Restrepo, Valerio
   Lucarini, David Weston, "Probabilistic Measures for Biological Adaptation and Resilience",
   arXiv:2307.06974 (v1), https://arxiv.org/abs/2307.06974, DOI:
   https://doi.org/10.1103/PhysRevE.109.024413. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06974.OrnsteinUhlenbeck
public import Papers.arxiv_2307_06974.Sensitivity

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Ornstein–Uhlenbeck Verification of Proposition 3.1 (`arXiv:2307.06974v1`)

Provides concrete, non-vacuous joint instantiations of both parts of Proposition 3.1
(`\label{prop:gradS}`, stressor sensitivity and adaptation sensitivity) on the unit-noise 1D
Ornstein–Uhlenbeck diffusion (`ouDrift1D`, `ouStationaryDensity1D`) at $(\epsilon_0, \alpha_0) =
(0, 0)$ with nontrivial observables $S(x) = x^{(0)}$ and $S(x) = (x^{(0)})^2 - \frac{1}{2}$.

All results in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_06974.ou_grad_eps_stationaryMean_witness`: joint non-vacuous instantiation
  of `grad_eps_stationaryMean_eq_poisson_expectation` (value $1 \ne 0$).
* `Papers.arxiv_2307_06974.ou_grad_alpha_stationaryMean_witness`: joint non-vacuous instantiation
  of `grad_alpha_stationaryMean_eq_poisson_expectation` (value $-\frac{1}{2} \ne 0$).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2307_06974

section OrnsteinUhlenbeckSensitivityWitnesses

private lemma eucPartial_zero_comp {d : ℕ} {g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {g' : ℝ} (i : Fin d) (hg : HasDerivAt g g' (x i)) :
    eucPartial i (fun y : EuclideanSpace ℝ (Fin d) ↦ g (y i)) x = g' := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i 1)
  have hL_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) = L := by
    ext y; simp [L, EuclideanSpace.inner_single_left]
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) L x := by
    simpa only [← hL_eq] using L.hasFDerivAt
  have hcomp := (hg.hasFDerivAt.comp x hL).fderiv
  change fderiv ℝ (g ∘ fun y ↦ y i) x (EuclideanSpace.single i 1) = g'
  rw [hcomp]; simp [L]

private lemma hasDerivAt_gauss0 (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / Real.sqrt Real.pi) * Real.exp (-t ^ 2))
      (-2 * u * ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))) u := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2))
      (Real.exp (-u ^ 2) * -((2 : ℕ) * u ^ (2 - 1))) u :=
    (hasDerivAt_pow 2 u).neg.exp
  exact (hexp.const_mul (1 / Real.sqrt Real.pi)).congr_deriv (by norm_num; ring)

private lemma ouStationaryDensity1D_zero_eq (x : StateSpace 1) :
    ouStationaryDensity1D 0 0 x = (1 / Real.sqrt Real.pi) * Real.exp (-(x 0) ^ 2) := by
  simp [ouStationaryDensity1D_apply]

private lemma ouStationaryDensity1D_zero_le (x : StateSpace 1) :
    |ouStationaryDensity1D 0 0 x| ≤
      (1 / Real.sqrt Real.pi) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) := by
  rw [ouStationaryDensity1D_zero_eq x, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x 0)]))
    (by positivity)

private lemma ouStationaryDensity1D_zero_x_deriv (x : StateSpace 1) :
    eucPartial 0 (ouStationaryDensity1D 0 0) x =
      -2 * (x 0) * ouStationaryDensity1D 0 0 x := by
  have hfun : ouStationaryDensity1D 0 0 =
      fun y ↦ (1 / Real.sqrt Real.pi) * Real.exp (-(y 0) ^ 2) :=
    funext ouStationaryDensity1D_zero_eq
  conv_lhs => rw [hfun]
  rw [eucPartial_zero_comp 0 (g := fun t : ℝ ↦ (1 / Real.sqrt Real.pi) * Real.exp (-t ^ 2))
    (hasDerivAt_gauss0 (x 0)), ouStationaryDensity1D_zero_eq x]

private lemma abs_pow_le_one_add_pow6 (u : ℝ) {j : ℕ} (hj : j ≤ 6) :
    |u| ^ j ≤ 1 + |u| ^ 6 := by
  by_cases hu : |u| ≤ 1
  · exact le_add_of_le_of_nonneg (pow_le_one₀ (abs_nonneg _) hu) (pow_nonneg (abs_nonneg _) 6)
  · exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ (le_of_not_ge hu) hj)

private lemma integrable_poly6_ouStationaryDensity1D {f : StateSpace 1 → ℝ}
    (a0 a1 a2 a3 a4 a5 a6 : ℝ)
    (hf : ∀ x, f x = (a0 + a1 * x 0 + a2 * (x 0) ^ 2 + a3 * (x 0) ^ 3 + a4 * (x 0) ^ 4 +
      a5 * (x 0) ^ 5 + a6 * (x 0) ^ 6) * ouStationaryDensity1D 0 0 x) :
    Integrable f volume := by
  have hcont : Continuous f := by
    have heq : f = fun x ↦ (a0 + a1 * x 0 + a2 * (x 0) ^ 2 + a3 * (x 0) ^ 3 +
        a4 * (x 0) ^ 4 + a5 * (x 0) ^ 5 + a6 * (x 0) ^ 6) *
        ouStationaryDensity1D 0 0 x := funext hf
    rw [heq]; exact (by fun_prop : Continuous _).mul (continuous_ouStationaryDensity1D 0 0)
  let C : ℝ := (|a0| + |a1| + |a2| + |a3| + |a4| + |a5| + |a6|) / Real.sqrt Real.pi
  refine integrable_of_bound_poly_gauss1D hcont C 6 fun x ↦ ?_
  rw [hf x, abs_mul]
  have hpoly : |a0 + a1 * x 0 + a2 * (x 0) ^ 2 + a3 * (x 0) ^ 3 + a4 * (x 0) ^ 4 +
        a5 * (x 0) ^ 5 + a6 * (x 0) ^ 6| ≤
      (|a0| + |a1| + |a2| + |a3| + |a4| + |a5| + |a6|) * (1 + |x 0| ^ 6) := by
    have hb := fun {j : ℕ} (hj : j ≤ 6) ↦ abs_pow_le_one_add_pow6 (x 0) hj
    have h0 : (1 : ℝ) ≤ 1 + |x 0| ^ 6 := le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) 6)
    have h1 : |x 0| ≤ 1 + |x 0| ^ 6 := by simpa using hb (j := 1) (by norm_num)
    have h2 : |x 0| ^ 2 ≤ 1 + |x 0| ^ 6 := hb (j := 2) (by norm_num)
    have h3 : |x 0| ^ 3 ≤ 1 + |x 0| ^ 6 := hb (j := 3) (by norm_num)
    have h4 : |x 0| ^ 4 ≤ 1 + |x 0| ^ 6 := hb (j := 4) (by norm_num)
    have h5 : |x 0| ^ 5 ≤ 1 + |x 0| ^ 6 := hb (j := 5) (by norm_num)
    have h6 : |x 0| ^ 6 ≤ 1 + |x 0| ^ 6 := hb (j := 6) (by norm_num)
    calc |a0 + a1 * x 0 + a2 * (x 0) ^ 2 + a3 * (x 0) ^ 3 + a4 * (x 0) ^ 4 +
            a5 * (x 0) ^ 5 + a6 * (x 0) ^ 6|
        ≤ |a0| * 1 + |a1| * |x 0| + |a2| * |x 0| ^ 2 + |a3| * |x 0| ^ 3 + |a4| * |x 0| ^ 4 +
            |a5| * |x 0| ^ 5 + |a6| * |x 0| ^ 6 := by
          rw [mul_one]
          simp only [← abs_pow, ← abs_mul]
          exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
              ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl))
            le_rfl)) le_rfl)
      _ ≤ |a0| * (1 + |x 0| ^ 6) + |a1| * (1 + |x 0| ^ 6) + |a2| * (1 + |x 0| ^ 6) +
            |a3| * (1 + |x 0| ^ 6) + |a4| * (1 + |x 0| ^ 6) + |a5| * (1 + |x 0| ^ 6) +
            |a6| * (1 + |x 0| ^ 6) := by gcongr
      _ = (|a0| + |a1| + |a2| + |a3| + |a4| + |a5| + |a6|) * (1 + |x 0| ^ 6) := by ring
  calc |a0 + a1 * x 0 + a2 * (x 0) ^ 2 + a3 * (x 0) ^ 3 + a4 * (x 0) ^ 4 +
          a5 * (x 0) ^ 5 + a6 * (x 0) ^ 6| * |ouStationaryDensity1D 0 0 x|
      ≤ ((|a0| + |a1| + |a2| + |a3| + |a4| + |a5| + |a6|) * (1 + |x 0| ^ 6)) *
          ((1 / Real.sqrt Real.pi) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) :=
        mul_le_mul hpoly (ouStationaryDensity1D_zero_le x) (abs_nonneg _) (by positivity)
    _ = C * (1 + |x 0| ^ 6) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) := by dsimp [C]; ring

private lemma integrable_ouStationaryDensity1D_witness_eps :
    ∀ x : StateSpace 1, ∀ ε ∈ Metric.ball (0 : StressorSpace 1) 1,
      (1 / Real.sqrt Real.pi) * Real.exp (-(x 0 - ε 0) ^ 2) ≤
        (Real.exp 1 / Real.sqrt Real.pi) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) := by
  intro x ε hε
  have hε0 : |ε 0| < 1 := by
    have h1 : |ε 0| ≤ ‖ε‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ε (0 : Fin 1)
    rw [Metric.mem_ball, dist_zero_right] at hε
    exact h1.trans_lt hε
  have hsq : -(x 0 - ε 0) ^ 2 ≤ 1 + -(1 / 2 : ℝ) * (x 0) ^ 2 := by
    have hεsq : (ε 0) ^ 2 < 1 := by nlinarith [abs_lt.mp hε0]
    nlinarith [sq_nonneg (x 0 - 2 * ε 0)]
  have hexp : Real.exp (-(x 0 - ε 0) ^ 2) ≤
      Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hsq
  calc (1 / Real.sqrt Real.pi) * Real.exp (-(x 0 - ε 0) ^ 2)
      ≤ (1 / Real.sqrt Real.pi) * (Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) := by
        gcongr
    _ = (Real.exp 1 / Real.sqrt Real.pi) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) := by ring

private lemma ouStationaryDensity1D_cd_eps :
    ContDiff ℝ 3 (fun q : StressorSpace 1 × StateSpace 1 ↦ ouStationaryDensity1D q.1 0 q.2) := by
  let p₁ : StressorSpace 1 × StateSpace 1 →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp (ContinuousLinearMap.fst ℝ _ _)
  let p₂ : StressorSpace 1 × StateSpace 1 →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp (ContinuousLinearMap.snd ℝ _ _)
  have hp₁ : ∀ q : StressorSpace 1 × StateSpace 1, q.1 0 = p₁ q := fun q ↦ by
    simp [p₁, EuclideanSpace.inner_single_left]
  have hp₂ : ∀ q : StressorSpace 1 × StateSpace 1, q.2 0 = p₂ q := fun q ↦ by
    simp [p₂, EuclideanSpace.inner_single_left]
  have heq : (fun q : StressorSpace 1 × StateSpace 1 ↦ ouStationaryDensity1D q.1 0 q.2) =
      fun q ↦ (1 / Real.sqrt Real.pi) * Real.exp (0 / 2 - 1 * (p₂ q - p₁ q) ^ 2) := by
    ext q; simp [ouStationaryDensity1D_apply, hp₁ q, hp₂ q]
  rw [heq]
  exact contDiff_const.mul (ContDiff.exp (contDiff_const.sub (contDiff_const.mul
    ((p₂.contDiff.sub p₁.contDiff).pow 2))))

private lemma ouStationaryDensity1D_cd_alpha :
    ContDiff ℝ 3
      (fun q : AdaptationSpace 1 × StateSpace 1 ↦ ouStationaryDensity1D 0 q.1 q.2) := by
  let p₁ : AdaptationSpace 1 × StateSpace 1 →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp (ContinuousLinearMap.fst ℝ _ _)
  let p₂ : AdaptationSpace 1 × StateSpace 1 →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp (ContinuousLinearMap.snd ℝ _ _)
  have hp₁ : ∀ q : AdaptationSpace 1 × StateSpace 1, q.1 0 = p₁ q := fun q ↦ by
    simp [p₁, EuclideanSpace.inner_single_left]
  have hp₂ : ∀ q : AdaptationSpace 1 × StateSpace 1, q.2 0 = p₂ q := fun q ↦ by
    simp [p₂, EuclideanSpace.inner_single_left]
  have heq : (fun q : AdaptationSpace 1 × StateSpace 1 ↦ ouStationaryDensity1D 0 q.1 q.2) =
      fun q ↦ (1 / Real.sqrt Real.pi) *
        Real.exp (p₁ q / 2 - Real.exp (p₁ q) * (p₂ q - 0) ^ 2) := by
    ext q; simp [ouStationaryDensity1D_apply, hp₁ q, hp₂ q]
  rw [heq]
  exact contDiff_const.mul (ContDiff.exp ((p₁.contDiff.div_const 2).sub
    ((ContDiff.exp p₁.contDiff).mul ((p₂.contDiff.sub contDiff_const).pow 2))))

/-- Non-vacuous joint instantiation of Proposition 3.1 (`\label{prop:gradS}`, stressor
sensitivity) on the unit-noise 1D Ornstein–Uhlenbeck diffusion at $(\epsilon_0, \alpha_0) = (0, 0)$
with observable $S(x) = x^{(0)}$ and Poisson solution $\psi(x) = x^{(0)}$ (both sides equal
$1 \ne 0$). -/
theorem ou_grad_eps_stationaryMean_witness :
    let S : StateSpace 1 → ℝ := fun x ↦ x 0
    let ψ : StateSpace 1 → ℝ := fun x ↦ x 0
    eucPartial 0 (fun ε ↦ stationaryMean (ouStationaryDensity1D ε 0) S) 0 =
        ∫ x, ⟪stressorPartialDrift ouDrift1D 0 0 0 x, eucGrad ψ x⟫ *
          ouStationaryDensity1D 0 0 x ∧
      eucPartial 0 (fun ε ↦ stationaryMean (ouStationaryDensity1D ε 0) S) 0 = 1 ∧
      (1 : ℝ) ≠ 0 := by
  intro S ψ
  let coord0 : StateSpace 1 →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hcoord0 : S = coord0 := by ext x; simp [S, coord0, EuclideanSpace.inner_single_left]
  have hS_meas : Measurable S := by rw [hcoord0]; exact coord0.continuous.measurable
  have hψ_cd : ContDiff ℝ 2 ψ := by change ContDiff ℝ 2 S; rw [hcoord0]; exact coord0.contDiff
  have hψ_grad : ∀ x, eucPartial 0 ψ x = 1 := fun x ↦
    eucPartial_zero_comp 0 (g := fun u : ℝ ↦ u) (hasDerivAt_id' (x 0))
  have hψ_hess : ∀ x, eucHessian 0 0 ψ x = 0 := fun x ↦ by
    have h1 : eucPartial 0 ψ = fun _ ↦ (1 : ℝ) := funext hψ_grad
    rw [eucHessian_apply, h1]; simp [eucPartial_apply]
  have hpoisson : ∀ x, -kolmogorovGenerator ouDrift1D 1 0 0 ψ x = S x := fun x ↦ by
    rw [kolmogorovGenerator_apply, real_inner_comm, inner_eucGrad_eq_sum, Fin.sum_univ_one,
      eucLaplacian_apply, Fin.sum_univ_one, hψ_grad x, hψ_hess x]
    simp [ouDrift1D_apply, S]
  have hF_cd : ∀ j : Fin 1,
      ContDiff ℝ 2 (fun q : StressorSpace 1 × StateSpace 1 ↦ ouDrift1D q.1 0 q.2 j) := fun j ↦ by
    let p₁ : StressorSpace 1 × StateSpace 1 →L[ℝ] ℝ :=
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp (ContinuousLinearMap.fst ℝ _ _)
    let p₂ : StressorSpace 1 × StateSpace 1 →L[ℝ] ℝ :=
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp (ContinuousLinearMap.snd ℝ _ _)
    have hp₁ : ∀ q : StressorSpace 1 × StateSpace 1, q.1 0 = p₁ q := fun q ↦ by
      simp [p₁, EuclideanSpace.inner_single_left]
    have hp₂ : ∀ q : StressorSpace 1 × StateSpace 1, q.2 0 = p₂ q := fun q ↦ by
      simp [p₂, EuclideanSpace.inner_single_left]
    have heq : (fun q : StressorSpace 1 × StateSpace 1 ↦ ouDrift1D q.1 0 q.2 j) =
        fun q ↦ -(p₂ q - p₁ q) := by
      ext q; simp [ouDrift1D_apply, hp₁ q, hp₂ q]
    rw [heq]; exact (p₂.contDiff.sub p₁.contDiff).neg
  have hstat : ∀ᶠ ε in 𝓝 (0 : StressorSpace 1),
      ∀ x, fokkerPlanckOperator ouDrift1D 1 ε 0 (ouStationaryDensity1D ε 0) x = 0 :=
    Filter.Eventually.of_forall fun ε x ↦ fokkerPlanckOperator_ouStationaryDensity1D_eq_zero ε 0 x
  have hδp_eq : ∀ x : StateSpace 1,
      eucPartial 0 (fun ε ↦ ouStationaryDensity1D ε 0 x) 0 =
        2 * (x 0) * ouStationaryDensity1D 0 0 x := fun x ↦ by
    let g : ℝ → ℝ := fun e ↦ (1 / Real.sqrt Real.pi) * Real.exp (-(x 0 - e) ^ 2)
    have hfun : (fun ε : StressorSpace 1 ↦ ouStationaryDensity1D ε 0 x) = fun ε ↦ g (ε 0) := by
      ext ε; simp [ouStationaryDensity1D_apply, g]
    have hg : HasDerivAt g (2 * (x 0 - 0) * g 0) 0 := by
      have harg : HasDerivAt (fun e : ℝ ↦ -(x 0 - e) ^ 2) (2 * (x 0 - 0)) 0 :=
        ((hasDerivAt_neg ((x 0 - 0) ^ 2)).comp 0
          ((hasDerivAt_pow 2 (x 0 - 0)).comp 0 ((hasDerivAt_id' (0 : ℝ)).const_sub (x 0)))
          ).congr_deriv (by norm_num)
      exact ((Real.hasDerivAt_exp (-(x 0 - 0) ^ 2)).comp 0 harg |>.const_mul
        (1 / Real.sqrt Real.pi)).congr_deriv (by dsimp [g]; ring)
    rw [hfun, eucPartial_zero_comp 0 hg, ouStationaryDensity1D_zero_eq x]; dsimp [g]; ring
  have hδp'_eq : ∀ x : StateSpace 1,
      eucPartial 0 (fun y ↦ eucPartial 0 (fun ε ↦ ouStationaryDensity1D ε 0 y) 0) x =
        (2 - 4 * (x 0) ^ 2) * ouStationaryDensity1D 0 0 x := fun x ↦ by
    have hfun : (fun y : StateSpace 1 ↦ eucPartial 0 (fun ε ↦ ouStationaryDensity1D ε 0 y) 0) =
        fun y ↦ (2 * (y 0)) * ((1 / Real.sqrt Real.pi) * Real.exp (-(y 0) ^ 2)) := by
      ext y; rw [hδp_eq y, ouStationaryDensity1D_zero_eq y]
    let g : ℝ → ℝ := fun u ↦ (2 * u) * ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))
    have hg : HasDerivAt g ((2 - 4 * (x 0) ^ 2) * ((1 / Real.sqrt Real.pi) *
        Real.exp (-(x 0) ^ 2))) (x 0) := by
      have ha : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 (x 0) :=
        ((hasDerivAt_id' (x 0)).const_mul 2).congr_deriv (by ring)
      exact (ha.mul (hasDerivAt_gauss0 (x 0))).congr_deriv (by ring)
    rw [hfun, eucPartial_zero_comp 0 (g := g) hg, ouStationaryDensity1D_zero_eq x]
  have hδp''_eq : ∀ x : StateSpace 1,
      eucHessian 0 0 (fun y ↦ eucPartial 0 (fun ε ↦ ouStationaryDensity1D ε 0 y) 0) x =
        (8 * (x 0) ^ 3 - 12 * (x 0)) * ouStationaryDensity1D 0 0 x := fun x ↦ by
    have hfun : eucPartial 0 (fun y' ↦ eucPartial 0 (fun ε ↦ ouStationaryDensity1D ε 0 y') 0) =
        fun y ↦ (2 - 4 * (y 0) ^ 2) * ((1 / Real.sqrt Real.pi) * Real.exp (-(y 0) ^ 2)) := by
      ext y; rw [hδp'_eq y, ouStationaryDensity1D_zero_eq y]
    let g : ℝ → ℝ := fun u ↦ (2 - 4 * u ^ 2) * ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))
    have hg : HasDerivAt g ((8 * (x 0) ^ 3 - 12 * (x 0)) * ((1 / Real.sqrt Real.pi) *
        Real.exp (-(x 0) ^ 2))) (x 0) := by
      have ha : HasDerivAt (fun u : ℝ ↦ 2 - 4 * u ^ 2) (-8 * x 0) (x 0) :=
        (((hasDerivAt_pow 2 (x 0)).const_mul 4).const_sub 2).congr_deriv (by norm_num; ring)
      exact (ha.mul (hasDerivAt_gauss0 (x 0))).congr_deriv (by ring)
    rw [eucHessian_apply, hfun, eucPartial_zero_comp 0 (g := g) hg,
      ouStationaryDensity1D_zero_eq x]
  have hδF_eq : ∀ x : StateSpace 1, stressorPartialDrift ouDrift1D 0 0 0 x 0 = 1 := fun x ↦ by
    have hfun : (fun ε : StressorSpace 1 ↦ ouDrift1D ε 0 x 0) = fun ε ↦ -(x 0) + ε 0 := by
      ext ε; simp [ouDrift1D_apply]; ring
    have hg : HasDerivAt (fun e : ℝ ↦ -(x 0) + e) 1 (0 : ℝ) :=
      (hasDerivAt_id' 0).const_add (-(x 0))
    rw [stressorPartialDrift_apply, hfun,
      eucPartial_zero_comp 0 (g := fun e : ℝ ↦ -(x 0) + e) hg]
  have hSp_int : Integrable (fun x ↦ S x * ouStationaryDensity1D 0 0 x) volume :=
    integrable_poly6_ouStationaryDensity1D 0 1 0 0 0 0 0 (fun x ↦ by dsimp [S]; ring)
  let U : Set (StressorSpace 1) := Metric.ball 0 1
  have hU : U ∈ 𝓝 (0 : StressorSpace 1) := Metric.ball_mem_nhds 0 one_pos
  let C_b : ℝ := 4 * (Real.exp 1 / Real.sqrt Real.pi)
  let bound : StateSpace 1 → ℝ :=
    fun x ↦ C_b * (1 + |x 0| ^ 4) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)
  have hbound_int : Integrable bound volume :=
    integrable_of_bound_poly_gauss1D (by fun_prop) C_b 4 fun x ↦ by
      rw [abs_of_nonneg (by positivity)]
  have hbound : ∀ᵐ x ∂volume, ∀ ε ∈ U,
      |S x| * ‖fderiv ℝ (fun ε' ↦ ouStationaryDensity1D ε' 0 x) ε‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x ε hε ↦ ?_
    have hε0 : |ε 0| < 1 := by
      have h1 : |ε 0| ≤ ‖ε‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ε (0 : Fin 1)
      rw [Metric.mem_ball, dist_zero_right] at hε
      exact h1.trans_lt hε
    have hfd_le : ‖fderiv ℝ (fun ε' ↦ ouStationaryDensity1D ε' 0 x) ε‖ ≤
        |2 * (x 0 - ε 0)| * ((1 / Real.sqrt Real.pi) * Real.exp (-(x 0 - ε 0) ^ 2)) := by
      let L : StressorSpace 1 →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      let g : ℝ → ℝ := fun e ↦ (1 / Real.sqrt Real.pi) * Real.exp (-(x 0 - e) ^ 2)
      have hfun : (fun ε' : StressorSpace 1 ↦ ouStationaryDensity1D ε' 0 x) = fun ε' ↦ g (ε' 0) :=
        funext fun ε' ↦ by simp [ouStationaryDensity1D_apply, g]
      have hL_eq : (fun ε' : StressorSpace 1 ↦ ε' 0) = L := by
        ext ε'; simp [L, EuclideanSpace.inner_single_left]
      have hL : HasFDerivAt (fun ε' : StressorSpace 1 ↦ ε' 0) L ε := by
        simpa only [← hL_eq] using L.hasFDerivAt
      have hg : HasDerivAt g (2 * (x 0 - ε 0) * g (ε 0)) (ε 0) := by
        have harg : HasDerivAt (fun e : ℝ ↦ -(x 0 - e) ^ 2) (2 * (x 0 - ε 0)) (ε 0) :=
          ((hasDerivAt_neg ((x 0 - ε 0) ^ 2)).comp (ε 0)
            ((hasDerivAt_pow 2 (x 0 - ε 0)).comp (ε 0)
              ((hasDerivAt_id' (ε 0)).const_sub (x 0)))).congr_deriv (by norm_num)
        exact ((Real.hasDerivAt_exp (-(x 0 - ε 0) ^ 2)).comp (ε 0) harg |>.const_mul
          (1 / Real.sqrt Real.pi)).congr_deriv (by dsimp [g]; ring)
      have hfd : fderiv ℝ (fun ε' ↦ ouStationaryDensity1D ε' 0 x) ε =
          (2 * (x 0 - ε 0) * g (ε 0)) • L := by
        rw [hfun]
        have hc := (hg.hasFDerivAt.comp ε hL).fderiv
        change fderiv ℝ (fun ε' ↦ g (ε' 0)) ε = _ at hc
        rw [hc]; ext v; simp [mul_comm]
      have hLnorm : ‖L‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        rw [one_mul, Real.norm_eq_abs]
        simpa [L, EuclideanSpace.inner_single_left, Real.norm_eq_abs] using
          PiLp.norm_apply_le v (0 : Fin 1)
      rw [hfd, norm_smul, Real.norm_eq_abs, abs_mul]
      have hgp : g (ε 0) = (1 / Real.sqrt Real.pi) * Real.exp (-(x 0 - ε 0) ^ 2) := rfl
      rw [hgp, abs_of_pos (mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))
        (Real.exp_pos _))]
      exact mul_le_of_le_one_right (by positivity) hLnorm
    have hxe : |x 0 - ε 0| ≤ |x 0| + 1 := (abs_sub (x 0) (ε 0)).trans (by linarith)
    have h_abs : |x 0| * |x 0 - ε 0| ≤ 2 * (1 + |x 0| ^ 4) := by
      have h1 : |x 0| * |x 0 - ε 0| ≤ |x 0| ^ 2 + |x 0| := by
        calc |x 0| * |x 0 - ε 0| ≤ |x 0| * (|x 0| + 1) :=
              mul_le_mul_of_nonneg_left hxe (abs_nonneg _)
          _ = |x 0| ^ 2 + |x 0| := by ring
      have hsq : |x 0| ^ 2 ≤ 1 + |x 0| ^ 4 := by
        nlinarith [sq_nonneg (|x 0| ^ 2 - 1), show (|x 0| ^ 2) ^ 2 = |x 0| ^ 4 by ring]
      have hlin : |x 0| ≤ 1 + |x 0| ^ 4 := by
        nlinarith [sq_nonneg (|x 0| - 1), abs_nonneg (x 0)]
      linarith
    have h_exp := integrable_ouStationaryDensity1D_witness_eps x ε hε
    dsimp [S]
    calc |x 0| * ‖fderiv ℝ (fun ε' ↦ ouStationaryDensity1D ε' 0 x) ε‖
        ≤ |x 0| * (|2 * (x 0 - ε 0)| *
            ((1 / Real.sqrt Real.pi) * Real.exp (-(x 0 - ε 0) ^ 2))) :=
          mul_le_mul_of_nonneg_left hfd_le (abs_nonneg _)
      _ = 2 * (|x 0| * |x 0 - ε 0|) *
            ((1 / Real.sqrt Real.pi) * Real.exp (-(x 0 - ε 0) ^ 2)) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      _ ≤ 2 * (2 * (1 + |x 0| ^ 4)) *
            ((Real.exp 1 / Real.sqrt Real.pi) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h_abs (by norm_num)) h_exp
            (by positivity) (by positivity)
      _ = bound x := by dsimp [bound, C_b]; ring
  have hmain := grad_eps_stationaryMean_eq_poisson_expectation (F := ouDrift1D)
    (pbar := ouStationaryDensity1D) (S := S) (ψ := ψ) 1 0 0 0 hS_meas hψ_cd hpoisson
    ouStationaryDensity1D_cd_eps hF_cd hstat hSp_int hU hbound_int hbound
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 0 0 (-2) 0 0 0
        (fun x ↦ by rw [hδp_eq x]; simp [ouDrift1D_apply, ψ]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 0 (-2) 0 0 0 0
        (fun x ↦ by rw [hψ_grad x, hδp_eq x]; simp [ouDrift1D_apply]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 0 (-4) 0 4 0 0
        (fun x ↦ by
          have hfun : (fun y ↦ eucPartial 0 (fun ε ↦ ouStationaryDensity1D ε 0 y) 0 *
                ouDrift1D 0 0 y 0) =
              fun y ↦ (-2 * (y 0) ^ 2) * ((1 / Real.sqrt Real.pi) * Real.exp (-(y 0) ^ 2)) := by
            ext y; rw [hδp_eq y, ouStationaryDensity1D_zero_eq y]; simp [ouDrift1D_apply]; ring
          let g : ℝ → ℝ := fun u ↦ (-2 * u ^ 2) * ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))
          have hg : HasDerivAt g ((4 * (x 0) ^ 3 - 4 * x 0) * ((1 / Real.sqrt Real.pi) *
              Real.exp (-(x 0) ^ 2))) (x 0) := by
            have ha : HasDerivAt (fun u : ℝ ↦ -2 * u ^ 2) (-4 * x 0) (x 0) :=
              ((hasDerivAt_pow 2 (x 0)).const_mul (-2)).congr_deriv (by norm_num; ring)
            exact (ha.mul (hasDerivAt_gauss0 (x 0))).congr_deriv (by ring)
          rw [hfun, eucPartial_zero_comp 0 (g := g) hg, ouStationaryDensity1D_zero_eq x]
          dsimp [ψ]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 2 0 (-4) 0 0 0
        (fun x ↦ by rw [hδp'_eq x]; dsimp [ψ]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 2 0 0 0 0 0
        (fun x ↦ by rw [hδp_eq x, hψ_grad x]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 2 0 (-4) 0 0 0 0
        (fun x ↦ by rw [hψ_grad x, hδp'_eq x]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 0 (-12) 0 8 0 0
        (fun x ↦ by rw [hδp''_eq x]; dsimp [ψ]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 0 0 0 0 0 0
        (fun x ↦ by rw [hψ_hess x]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 1 0 0 0 0 0
        (fun x ↦ by rw [hδF_eq x]; dsimp [ψ]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 1 0 0 0 0 0 0
        (fun x ↦ by rw [hψ_grad x, hδF_eq x]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 0 (-2) 0 0 0 0
        (fun x ↦ by
          have hfun : (fun y ↦ ouStationaryDensity1D 0 0 y *
                stressorPartialDrift ouDrift1D 0 0 0 y 0) =
              ouStationaryDensity1D 0 0 := funext fun y ↦ by rw [hδF_eq y, mul_one]
          rw [hfun, ouStationaryDensity1D_zero_x_deriv x]; dsimp [ψ]; ring))
  have hrhs : ∫ x, ⟪stressorPartialDrift ouDrift1D 0 0 0 x, eucGrad ψ x⟫ *
      ouStationaryDensity1D 0 0 x = 1 := by
    have heq : (fun x : StateSpace 1 ↦ ⟪stressorPartialDrift ouDrift1D 0 0 0 x, eucGrad ψ x⟫ *
        ouStationaryDensity1D 0 0 x) = ouStationaryDensity1D 0 0 := by
      ext x
      rw [real_inner_comm, inner_eucGrad_eq_sum, Fin.sum_univ_one, hδF_eq x, hψ_grad x,
        mul_one, one_mul]
    rw [heq, integral_ouStationaryDensity1D_eq_one 0 0]
  exact ⟨hmain, hmain.trans hrhs, one_ne_zero⟩

/-- Non-vacuous joint instantiation of Proposition 3.1 (`\label{prop:gradS}`, adaptation
sensitivity) on the unit-noise 1D Ornstein–Uhlenbeck diffusion at $(\epsilon_0, \alpha_0) = (0, 0)$
with centered quadratic observable $S(x) = (x^{(0)})^2 - \frac{1}{2}$ and Poisson solution
$\psi(x) = \frac{1}{2}(x^{(0)})^2$ (both sides equal $-\frac{1}{2} \ne 0$). -/
theorem ou_grad_alpha_stationaryMean_witness :
    let S : StateSpace 1 → ℝ := fun x ↦ (x 0) ^ 2 - 1 / 2
    let ψ : StateSpace 1 → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    eucPartial 0 (fun α ↦ stationaryMean (ouStationaryDensity1D 0 α) S) 0 =
        ∫ x, ⟪adaptationPartialDrift ouDrift1D 0 0 0 x, eucGrad ψ x⟫ *
          ouStationaryDensity1D 0 0 x ∧
      eucPartial 0 (fun α ↦ stationaryMean (ouStationaryDensity1D 0 α) S) 0 = -1 / 2 ∧
      (-1 / 2 : ℝ) ≠ 0 := by
  intro S ψ
  let coord0 : StateSpace 1 →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hcoord0 : ∀ x : StateSpace 1, x 0 = coord0 x := fun x ↦ by
    simp [coord0, EuclideanSpace.inner_single_left]
  have hS_meas : Measurable S := by
    have heq : S = fun x ↦ (coord0 x) ^ 2 - 1 / 2 := funext fun x ↦ by simp [S, hcoord0 x]
    rw [heq]; exact ((coord0.continuous.pow 2).sub continuous_const).measurable
  have hψ_cd : ContDiff ℝ 2 ψ := by
    have heq : ψ = fun x ↦ (1 / 2 : ℝ) * (coord0 x) ^ 2 := funext fun x ↦ by simp [ψ, hcoord0 x]
    rw [heq]; exact contDiff_const.mul (coord0.contDiff.pow 2)
  have hψ_grad : ∀ x, eucPartial 0 ψ x = x 0 := fun x ↦ by
    have hg : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) (x 0) (x 0) :=
      ((hasDerivAt_pow 2 (x 0)).const_mul (1 / 2 : ℝ)).congr_deriv (by norm_num; ring)
    exact eucPartial_zero_comp 0 (g := fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) hg
  have hψ_hess : ∀ x, eucHessian 0 0 ψ x = 1 := fun x ↦ by
    have h1 : eucPartial 0 ψ = fun y ↦ y 0 := funext hψ_grad
    rw [eucHessian_apply, h1]
    exact eucPartial_zero_comp 0 (g := fun u : ℝ ↦ u) (hasDerivAt_id' (x 0))
  have hpoisson : ∀ x, -kolmogorovGenerator ouDrift1D 1 0 0 ψ x = S x := fun x ↦ by
    rw [kolmogorovGenerator_apply, real_inner_comm, inner_eucGrad_eq_sum, Fin.sum_univ_one,
      eucLaplacian_apply, Fin.sum_univ_one, hψ_grad x, hψ_hess x]
    simp [ouDrift1D_apply, S]; ring
  have hF_cd : ∀ j : Fin 1,
      ContDiff ℝ 2 (fun q : AdaptationSpace 1 × StateSpace 1 ↦ ouDrift1D 0 q.1 q.2 j) :=
    fun j ↦ by
      let p₁ : AdaptationSpace 1 × StateSpace 1 →L[ℝ] ℝ :=
        (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp (ContinuousLinearMap.fst ℝ _ _)
      let p₂ : AdaptationSpace 1 × StateSpace 1 →L[ℝ] ℝ :=
        (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp (ContinuousLinearMap.snd ℝ _ _)
      have hp₁ : ∀ q : AdaptationSpace 1 × StateSpace 1, q.1 0 = p₁ q := fun q ↦ by
        simp [p₁, EuclideanSpace.inner_single_left]
      have hp₂ : ∀ q : AdaptationSpace 1 × StateSpace 1, q.2 0 = p₂ q := fun q ↦ by
        simp [p₂, EuclideanSpace.inner_single_left]
      have heq : (fun q : AdaptationSpace 1 × StateSpace 1 ↦ ouDrift1D 0 q.1 q.2 j) =
          fun q ↦ -Real.exp (p₁ q) * p₂ q := by
        ext q; simp [ouDrift1D_apply, hp₁ q, hp₂ q]
      rw [heq]; exact (ContDiff.exp p₁.contDiff).neg.mul p₂.contDiff
  have hstat : ∀ᶠ α in 𝓝 (0 : AdaptationSpace 1),
      ∀ x, fokkerPlanckOperator ouDrift1D 1 0 α (ouStationaryDensity1D 0 α) x = 0 :=
    Filter.Eventually.of_forall fun α x ↦ fokkerPlanckOperator_ouStationaryDensity1D_eq_zero 0 α x
  have hδp_eq : ∀ x : StateSpace 1,
      eucPartial 0 (fun α ↦ ouStationaryDensity1D 0 α x) 0 =
        (1 / 2 - (x 0) ^ 2) * ouStationaryDensity1D 0 0 x := fun x ↦ by
    let g : ℝ → ℝ := fun a ↦
      (1 / Real.sqrt Real.pi) * Real.exp (a / 2 - Real.exp a * (x 0) ^ 2)
    have hfun : (fun α : AdaptationSpace 1 ↦ ouStationaryDensity1D 0 α x) = fun α ↦ g (α 0) := by
      ext α; simp [ouStationaryDensity1D_apply, g]
    have hg : HasDerivAt g ((1 / 2 - (x 0) ^ 2) * g 0) 0 := by
      have harg : HasDerivAt (fun a : ℝ ↦ a / 2 - Real.exp a * (x 0) ^ 2)
          (1 / 2 - (x 0) ^ 2) 0 := by
        have h1 : HasDerivAt (fun a : ℝ ↦ a / 2) (1 / 2 : ℝ) 0 :=
          ((hasDerivAt_id' 0).div_const 2).congr_deriv (by ring)
        have h2 : HasDerivAt (fun a : ℝ ↦ Real.exp a * (x 0) ^ 2) ((x 0) ^ 2) 0 := by
          simpa using (Real.hasDerivAt_exp 0).mul_const ((x 0) ^ 2)
        exact h1.sub h2
      exact ((Real.hasDerivAt_exp _).comp 0 harg |>.const_mul (1 / Real.sqrt Real.pi)).congr_deriv
        (by dsimp [g]; simp; ring)
    rw [hfun, eucPartial_zero_comp 0 hg, ouStationaryDensity1D_zero_eq x]; dsimp [g]; simp
  have hδp'_eq : ∀ x : StateSpace 1,
      eucPartial 0 (fun y ↦ eucPartial 0 (fun α ↦ ouStationaryDensity1D 0 α y) 0) x =
        (2 * (x 0) ^ 3 - 3 * (x 0)) * ouStationaryDensity1D 0 0 x := fun x ↦ by
    have hfun : (fun y : StateSpace 1 ↦ eucPartial 0 (fun α ↦ ouStationaryDensity1D 0 α y) 0) =
        fun y ↦ (1 / 2 - (y 0) ^ 2) * ((1 / Real.sqrt Real.pi) * Real.exp (-(y 0) ^ 2)) := by
      ext y; rw [hδp_eq y, ouStationaryDensity1D_zero_eq y]
    let g : ℝ → ℝ := fun u ↦ (1 / 2 - u ^ 2) * ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))
    have hg : HasDerivAt g ((2 * (x 0) ^ 3 - 3 * (x 0)) * ((1 / Real.sqrt Real.pi) *
        Real.exp (-(x 0) ^ 2))) (x 0) := by
      have ha : HasDerivAt (fun u : ℝ ↦ 1 / 2 - u ^ 2) (-2 * x 0) (x 0) :=
        ((hasDerivAt_pow 2 (x 0)).const_sub (1 / 2 : ℝ)).congr_deriv (by norm_num)
      exact (ha.mul (hasDerivAt_gauss0 (x 0))).congr_deriv (by ring)
    rw [hfun, eucPartial_zero_comp 0 (g := g) hg, ouStationaryDensity1D_zero_eq x]
  have hδp''_eq : ∀ x : StateSpace 1,
      eucHessian 0 0 (fun y ↦ eucPartial 0 (fun α ↦ ouStationaryDensity1D 0 α y) 0) x =
        (-4 * (x 0) ^ 4 + 12 * (x 0) ^ 2 - 3) * ouStationaryDensity1D 0 0 x := fun x ↦ by
    have hfun : eucPartial 0 (fun y' ↦ eucPartial 0 (fun α ↦ ouStationaryDensity1D 0 α y') 0) =
        fun y ↦ (2 * (y 0) ^ 3 - 3 * (y 0)) *
          ((1 / Real.sqrt Real.pi) * Real.exp (-(y 0) ^ 2)) := by
      ext y; rw [hδp'_eq y, ouStationaryDensity1D_zero_eq y]
    let g : ℝ → ℝ := fun u ↦ (2 * u ^ 3 - 3 * u) *
      ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))
    have hg : HasDerivAt g ((-4 * (x 0) ^ 4 + 12 * (x 0) ^ 2 - 3) *
        ((1 / Real.sqrt Real.pi) * Real.exp (-(x 0) ^ 2))) (x 0) := by
      have ha : HasDerivAt (fun u : ℝ ↦ 2 * u ^ 3 - 3 * u) (6 * (x 0) ^ 2 - 3) (x 0) := by
        have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u ^ 3) (6 * (x 0) ^ 2) (x 0) :=
          ((hasDerivAt_pow 3 (x 0)).const_mul 2).congr_deriv (by norm_num; ring)
        have h2 : HasDerivAt (fun u : ℝ ↦ 3 * u) 3 (x 0) :=
          ((hasDerivAt_id' (x 0)).const_mul 3).congr_deriv (by ring)
        exact h1.sub h2
      exact (ha.mul (hasDerivAt_gauss0 (x 0))).congr_deriv (by ring)
    rw [eucHessian_apply, hfun, eucPartial_zero_comp 0 (g := g) hg,
      ouStationaryDensity1D_zero_eq x]
  have hδF_eq : ∀ x : StateSpace 1,
      adaptationPartialDrift ouDrift1D 0 0 0 x 0 = -(x 0) := fun x ↦ by
    have hfun : (fun α : AdaptationSpace 1 ↦ ouDrift1D 0 α x 0) =
        fun α ↦ -Real.exp (α 0) * x 0 := by ext α; simp [ouDrift1D_apply]
    have hg : HasDerivAt (fun a : ℝ ↦ -Real.exp a * x 0) (-(x 0)) 0 := by
      simpa using (Real.hasDerivAt_exp 0).neg.mul_const (x 0)
    rw [adaptationPartialDrift_apply, hfun,
      eucPartial_zero_comp 0 (g := fun a : ℝ ↦ -Real.exp a * x 0) hg]
  have hSp_int : Integrable (fun x ↦ S x * ouStationaryDensity1D 0 0 x) volume :=
    integrable_poly6_ouStationaryDensity1D (-1 / 2) 0 1 0 0 0 0 (fun x ↦ by dsimp [S]; ring)
  let U : Set (AdaptationSpace 1) := Metric.ball 0 (1 / 2)
  have hU : U ∈ 𝓝 (0 : AdaptationSpace 1) := Metric.ball_mem_nhds 0 (by norm_num)
  let C_b : ℝ := 5 * (Real.exp (1 / 4) / Real.sqrt Real.pi)
  let bound : StateSpace 1 → ℝ :=
    fun x ↦ C_b * (1 + |x 0| ^ 6) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)
  have hbound_int : Integrable bound volume :=
    integrable_of_bound_poly_gauss1D (by fun_prop) C_b 6 fun x ↦ by
      rw [abs_of_nonneg (by positivity)]
  have hexp_half_lo : (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
    have h := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
    linarith
  have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 2 := by
    have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hbound : ∀ᵐ x ∂volume, ∀ α ∈ U,
      |S x| * ‖fderiv ℝ (fun α' ↦ ouStationaryDensity1D 0 α' x) α‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x α hα ↦ ?_
    have hα0 : |α 0| < 1 / 2 := by
      have h1 : |α 0| ≤ ‖α‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le α (0 : Fin 1)
      rw [Metric.mem_ball, dist_zero_right] at hα
      exact h1.trans_lt hα
    have hα_bounds : 1 / 2 < Real.exp (α 0) ∧ Real.exp (α 0) < 2 := by
      obtain ⟨ha1, ha2⟩ := abs_lt.mp hα0
      have hlo' : Real.exp (-1 / 2 : ℝ) < Real.exp (α 0) := Real.exp_lt_exp.mpr (by linarith)
      have hhi' : Real.exp (α 0) < Real.exp (1 / 2 : ℝ) := Real.exp_lt_exp.mpr ha2
      exact ⟨hexp_half_lo.trans hlo', hhi'.trans hexp_half_lt⟩
    have hfd_le : ‖fderiv ℝ (fun α' ↦ ouStationaryDensity1D 0 α' x) α‖ ≤
        |1 / 2 - Real.exp (α 0) * (x 0) ^ 2| * ouStationaryDensity1D 0 α x := by
      let L : AdaptationSpace 1 →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      let g : ℝ → ℝ := fun a ↦
        (1 / Real.sqrt Real.pi) * Real.exp (a / 2 - Real.exp a * (x 0) ^ 2)
      have hfun : (fun α' : AdaptationSpace 1 ↦ ouStationaryDensity1D 0 α' x) =
          fun α' ↦ g (α' 0) :=
        funext fun α' ↦ by simp [ouStationaryDensity1D_apply, g]
      have hL_eq : (fun α' : AdaptationSpace 1 ↦ α' 0) = L := by
        ext α'; simp [L, EuclideanSpace.inner_single_left]
      have hL : HasFDerivAt (fun α' : AdaptationSpace 1 ↦ α' 0) L α := by
        simpa only [← hL_eq] using L.hasFDerivAt
      have hg : HasDerivAt g ((1 / 2 - Real.exp (α 0) * (x 0) ^ 2) * g (α 0)) (α 0) := by
        have harg : HasDerivAt (fun a : ℝ ↦ a / 2 - Real.exp a * (x 0) ^ 2)
            (1 / 2 - Real.exp (α 0) * (x 0) ^ 2) (α 0) :=
          (((hasDerivAt_id' (α 0)).div_const 2).congr_deriv (by ring)).sub
            ((Real.hasDerivAt_exp (α 0)).mul_const ((x 0) ^ 2))
        exact ((Real.hasDerivAt_exp _).comp (α 0) harg |>.const_mul
          (1 / Real.sqrt Real.pi)).congr_deriv (by dsimp [g]; ring)
      have hfd : fderiv ℝ (fun α' ↦ ouStationaryDensity1D 0 α' x) α =
          ((1 / 2 - Real.exp (α 0) * (x 0) ^ 2) * g (α 0)) • L := by
        rw [hfun]
        have hc := (hg.hasFDerivAt.comp α hL).fderiv
        change fderiv ℝ (fun α' ↦ g (α' 0)) α = _ at hc
        rw [hc]; ext v; simp [mul_comm]
      have hLnorm : ‖L‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        rw [one_mul, Real.norm_eq_abs]
        simpa [L, EuclideanSpace.inner_single_left, Real.norm_eq_abs] using
          PiLp.norm_apply_le v (0 : Fin 1)
      have hg_eq : g (α 0) = ouStationaryDensity1D 0 α x := by
        simp [g, ouStationaryDensity1D_apply]
      rw [hfd, norm_smul, Real.norm_eq_abs, abs_mul, hg_eq,
        abs_of_pos (ouStationaryDensity1D_pos 0 α x)]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _)
        (ouStationaryDensity1D_pos 0 α x).le) hLnorm
    have hp_α_le : ouStationaryDensity1D 0 α x ≤
        (Real.exp (1 / 4) / Real.sqrt Real.pi) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) := by
      rw [ouStationaryDensity1D_apply, sub_eq_add_neg, Real.exp_add]
      have h1 : Real.exp (α 0 / 2) ≤ Real.exp (1 / 4 : ℝ) :=
        Real.exp_le_exp.mpr (by linarith [(abs_lt.mp hα0).2])
      have h2 : Real.exp (-(Real.exp (α 0) * (x 0 - 0) ^ 2)) ≤
          Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [hα_bounds.1, sq_nonneg (x 0)]
      calc (1 / Real.sqrt Real.pi) * (Real.exp (α 0 / 2) *
              Real.exp (-(Real.exp (α 0) * (x 0 - 0) ^ 2)))
          ≤ (1 / Real.sqrt Real.pi) *
              (Real.exp (1 / 4) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) := by
            gcongr
        _ = (Real.exp (1 / 4) / Real.sqrt Real.pi) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) := by
            ring
    have hS_le : |S x| ≤ 1 / 2 + (x 0) ^ 2 := by
      dsimp [S]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_pos (by norm_num)]; linarith)
    have hlin_le : |1 / 2 - Real.exp (α 0) * (x 0) ^ 2| ≤ 1 / 2 + 2 * (x 0) ^ 2 := by
      calc |1 / 2 - Real.exp (α 0) * (x 0) ^ 2|
          ≤ |1 / 2| + |Real.exp (α 0) * (x 0) ^ 2| := abs_sub _ _
        _ = 1 / 2 + Real.exp (α 0) * (x 0) ^ 2 := by
            rw [abs_of_pos (by norm_num),
              abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        _ ≤ 1 / 2 + 2 * (x 0) ^ 2 := by gcongr; exact hα_bounds.2.le
    have hprod_le : (1 / 2 + (x 0) ^ 2) * (1 / 2 + 2 * (x 0) ^ 2) ≤ 5 * (1 + |x 0| ^ 6) := by
      have h2 : |x 0| ^ 2 ≤ 1 + |x 0| ^ 6 := abs_pow_le_one_add_pow6 (x 0) (by norm_num)
      have h4 : |x 0| ^ 4 ≤ 1 + |x 0| ^ 6 := abs_pow_le_one_add_pow6 (x 0) (by norm_num)
      rw [← sq_abs (x 0)]
      have h_sq4 : (|x 0| ^ 2) ^ 2 = |x 0| ^ 4 := by ring
      nlinarith [sq_nonneg (|x 0| ^ 2)]
    calc |S x| * ‖fderiv ℝ (fun α' ↦ ouStationaryDensity1D 0 α' x) α‖
        ≤ |S x| * (|1 / 2 - Real.exp (α 0) * (x 0) ^ 2| * ouStationaryDensity1D 0 α x) :=
          mul_le_mul_of_nonneg_left hfd_le (abs_nonneg _)
      _ = (|S x| * |1 / 2 - Real.exp (α 0) * (x 0) ^ 2|) * ouStationaryDensity1D 0 α x := by ring
      _ ≤ (5 * (1 + |x 0| ^ 6)) *
            ((Real.exp (1 / 4) / Real.sqrt Real.pi) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) := by
          refine mul_le_mul ((mul_le_mul hS_le hlin_le (abs_nonneg _)
            (by positivity)).trans hprod_le) hp_α_le (ouStationaryDensity1D_pos 0 α x).le
            (by positivity)
      _ = bound x := by dsimp [bound, C_b]; ring
  have hmain := grad_alpha_stationaryMean_eq_poisson_expectation (F := ouDrift1D)
    (pbar := ouStationaryDensity1D) (S := S) (ψ := ψ) 1 0 0 0 hS_meas hψ_cd hpoisson
    ouStationaryDensity1D_cd_alpha hF_cd hstat hSp_int hU hbound_int hbound
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 0 0 (-1 / 4) 0 (1 / 2) 0
        (fun x ↦ by rw [hδp_eq x]; simp [ouDrift1D_apply, ψ]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 0 (-1 / 2) 0 1 0 0
        (fun x ↦ by rw [hψ_grad x, hδp_eq x]; simp [ouDrift1D_apply]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 0 (-1 / 4) 0 2 0 (-1)
        (fun x ↦ by
          have hfun : (fun y ↦ eucPartial 0 (fun α ↦ ouStationaryDensity1D 0 α y) 0 *
                ouDrift1D 0 0 y 0) =
              fun y ↦ (-1 / 2 * y 0 + (y 0) ^ 3) *
                ((1 / Real.sqrt Real.pi) * Real.exp (-(y 0) ^ 2)) := by
            ext y; rw [hδp_eq y, ouStationaryDensity1D_zero_eq y]; simp [ouDrift1D_apply]; ring
          let g : ℝ → ℝ := fun u ↦
            (-1 / 2 * u + u ^ 3) * ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))
          have hg : HasDerivAt g ((-1 / 2 + 4 * (x 0) ^ 2 - 2 * (x 0) ^ 4) *
              ((1 / Real.sqrt Real.pi) * Real.exp (-(x 0) ^ 2))) (x 0) := by
            have ha : HasDerivAt (fun u : ℝ ↦ -1 / 2 * u + u ^ 3)
                (-1 / 2 + 3 * (x 0) ^ 2) (x 0) :=
              (((hasDerivAt_id' (x 0)).const_mul (-1 / 2)).congr_deriv (by ring)).add
                ((hasDerivAt_pow 3 (x 0)).congr_deriv (by norm_num))
            exact (ha.mul (hasDerivAt_gauss0 (x 0))).congr_deriv (by ring)
          rw [hfun, eucPartial_zero_comp 0 (g := g) hg, ouStationaryDensity1D_zero_eq x]
          dsimp [ψ]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 0 0 (-3 / 2) 0 1 0
        (fun x ↦ by rw [hδp'_eq x]; dsimp [ψ]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 (1 / 2) 0 (-1) 0 0 0
        (fun x ↦ by rw [hδp_eq x, hψ_grad x]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 0 (-3) 0 2 0 0
        (fun x ↦ by rw [hψ_grad x, hδp'_eq x]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 0 (-3 / 2) 0 6 0 (-2)
        (fun x ↦ by rw [hδp''_eq x]; dsimp [ψ]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D (1 / 2) 0 (-1) 0 0 0 0
        (fun x ↦ by rw [hψ_hess x, hδp_eq x]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 0 0 (-1 / 2) 0 0 0
        (fun x ↦ by rw [hδF_eq x]; dsimp [ψ]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 0 (-1) 0 0 0 0
        (fun x ↦ by rw [hψ_grad x, hδF_eq x]; ring))
    (fun (j : Fin 1) ↦ by
      obtain rfl := Fin.eq_zero j
      exact integrable_poly6_ouStationaryDensity1D 0 0 (-1 / 2) 0 1 0 0
        (fun x ↦ by
          have hfun : (fun y ↦ ouStationaryDensity1D 0 0 y *
                adaptationPartialDrift ouDrift1D 0 0 0 y 0) =
              fun y ↦ (-y 0) * ((1 / Real.sqrt Real.pi) * Real.exp (-(y 0) ^ 2)) := by
            ext y; rw [hδF_eq y, ouStationaryDensity1D_zero_eq y]; ring
          let g : ℝ → ℝ := fun u ↦ (-u) * ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))
          have hg : HasDerivAt g ((2 * (x 0) ^ 2 - 1) * ((1 / Real.sqrt Real.pi) *
              Real.exp (-(x 0) ^ 2))) (x 0) := by
            have ha : HasDerivAt (fun u : ℝ ↦ -u) (-1) (x 0) := (hasDerivAt_id' (x 0)).neg
            exact (ha.mul (hasDerivAt_gauss0 (x 0))).congr_deriv (by ring)
          rw [hfun, eucPartial_zero_comp 0 (g := g) hg, ouStationaryDensity1D_zero_eq x]
          dsimp [ψ]; ring))
  have hsecond_moment : ∫ x : StateSpace 1, (x 0) ^ 2 * ouStationaryDensity1D 0 0 x = 1 / 2 := by
    have hibp := integral_mul_eucPartial_eq_neg (d := 1) (u := fun x ↦ x 0)
      (v := ouStationaryDensity1D 0 0) 0 (by
        have heq : (fun x : StateSpace 1 ↦ x 0) = coord0 := funext hcoord0
        rw [heq]; exact coord0.contDiff)
      (by
        have heq : ouStationaryDensity1D 0 0 =
            fun x ↦ (1 / Real.sqrt Real.pi) * Real.exp (-(coord0 x) ^ 2) :=
          funext fun x ↦ by rw [ouStationaryDensity1D_zero_eq x, hcoord0 x]
        rw [heq]; exact contDiff_const.mul (ContDiff.exp (coord0.contDiff.pow 2).neg))
      (integrable_poly6_ouStationaryDensity1D 0 1 0 0 0 0 0 (fun x ↦ by ring))
      (integrable_poly6_ouStationaryDensity1D 1 0 0 0 0 0 0 (fun x ↦ by
        rw [eucPartial_zero_comp 0 (g := fun u : ℝ ↦ u) (hasDerivAt_id' (x 0))]; ring))
      (integrable_poly6_ouStationaryDensity1D 0 0 (-2) 0 0 0 0 (fun x ↦ by
        rw [ouStationaryDensity1D_zero_x_deriv x]; ring))
    have hlhs : ∫ x : StateSpace 1, x 0 * eucPartial 0 (ouStationaryDensity1D 0 0) x =
        -2 * ∫ x : StateSpace 1, (x 0) ^ 2 * ouStationaryDensity1D 0 0 x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [ouStationaryDensity1D_zero_x_deriv x]; ring
    have hrhs_ibp : - ∫ x : StateSpace 1,
        eucPartial 0 (fun y ↦ y 0) x * ouStationaryDensity1D 0 0 x = -1 := by
      have heq : (fun x : StateSpace 1 ↦
          eucPartial 0 (fun y ↦ y 0) x * ouStationaryDensity1D 0 0 x) =
          ouStationaryDensity1D 0 0 := funext fun x ↦ by
        rw [eucPartial_zero_comp 0 (g := fun u : ℝ ↦ u) (hasDerivAt_id' (x 0)), one_mul]
      rw [heq, integral_ouStationaryDensity1D_eq_one 0 0]
    rw [hlhs, hrhs_ibp] at hibp
    linarith
  have hrhs : ∫ x, ⟪adaptationPartialDrift ouDrift1D 0 0 0 x, eucGrad ψ x⟫ *
      ouStationaryDensity1D 0 0 x = -1 / 2 := by
    have heq : (fun x : StateSpace 1 ↦ ⟪adaptationPartialDrift ouDrift1D 0 0 0 x, eucGrad ψ x⟫ *
        ouStationaryDensity1D 0 0 x) =
        fun x ↦ -((x 0) ^ 2 * ouStationaryDensity1D 0 0 x) := by
      ext x
      rw [real_inner_comm, inner_eucGrad_eq_sum, Fin.sum_univ_one, hδF_eq x, hψ_grad x]
      ring
    rw [heq, integral_neg, hsecond_moment]
    ring
  exact ⟨hmain, hmain.trans hrhs, by norm_num⟩

end OrnsteinUhlenbeckSensitivityWitnesses

end Papers.arxiv_2307_06974
