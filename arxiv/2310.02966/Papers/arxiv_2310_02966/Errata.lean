/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Teresa Chiri, Kenneth D Czuprynski,
   Ludmil T Zikatanov, "Weakly coupled systems of eikonal equations in path-planning problems"
   (arXiv metadata title: "Weakly coupled systems of eikonal equations for autonomous vehicles"),
   arXiv:2310.02966v2, https://arxiv.org/abs/2310.02966v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2310_02966.Model

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2310_02966.CantorSingular
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.CantorFunction

/-!
# Counterexamples Supporting the Formalization Notes for Weakly Coupled Eikonal Systems

This module formalizes four explicit counterexamples on genuine Euclidean and real-interval
carriers demonstrating the sharpness of the hypotheses documented in `README.md`
(`## Formalization Notes`) for `arXiv:2310.02966v2`:

1. `errata_cp_counterexample_zero_coupling`: counterexample to the comparison principle when
   $\phi_1 \equiv 0$ is merely nonnegative rather than strictly positive.
2. `errata_cp_counterexample_non_lipschitz_speed`: counterexample to the comparison principle even
   when all coupling and running-cost coefficients equal $1 > 0$, if the speeds
   $f_1(x) = f_2(x) = \mathrm{dist}(x, \mathcal{C})^{1/4}$ are merely $\frac{1}{4}$-Hölder
   continuous rather than Lipschitz continuous, built from `TauCeti.cantorFunction` and
   `cantorSuper` (`CantorSingular.lean`).
3. `errata_lemma1_counterexample`: counterexample to the claim that every bounded upper
   semicontinuous viscosity subsolution is Lipschitz continuous when the speeds $f_1, f_2$
   degenerate at the boundary without a positive lower bound.
4. `errata_example1_sign`: sign discrepancy in the explicit 1D boundary-condition formula
   `brokenSol C x = min (1 - x ^ 2) (x ^ 2 - C)` at $C = \frac{1}{2}$, $x = 0$.

## Main declarations

* `Papers.arxiv_2310_02966.errata_cp_counterexample_zero_coupling`
* `Papers.arxiv_2310_02966.errata_cp_counterexample_non_lipschitz_speed`
* `Papers.arxiv_2310_02966.errata_lemma1_counterexample`
* `Papers.arxiv_2310_02966.brokenSol`, `Papers.arxiv_2310_02966.errata_example1_sign`

## Source correspondence

* Theorem 1 (Comparison Principle, Section III): `errata_cp_counterexample_zero_coupling` and
  `errata_cp_counterexample_non_lipschitz_speed`.
* Lemma 1 (Section III): `errata_lemma1_counterexample`.
* Example 1 (Section III, system Eq. (7)): `errata_example1_sign`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02966

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

/-! ### 1. Zero-Coupling Counterexample to the Comparison Principle -/

section ZeroCoupling

private abbrev rectDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x.ofLp 0 ∧ x.ofLp 0 < 2 ∧ 0 < x.ofLp 1 ∧ x.ofLp 1 < 1}

private abbrev coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma continuous_coord (i : Fin 2) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp i) := (coordCLM i).continuous

private lemma isOpen_rectDomain : IsOpen rectDomain :=
  IsOpen.and (isOpen_lt continuous_const (continuous_coord 0))
    (IsOpen.and (isOpen_lt (continuous_coord 0) continuous_const)
      (IsOpen.and (isOpen_lt continuous_const (continuous_coord 1))
        (isOpen_lt (continuous_coord 1) continuous_const)))

private lemma mem_closure_rectDomain_bounds {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure rectDomain) :
    0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 2 ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 1 := by
  have hS : IsClosed {y : EuclideanSpace ℝ (Fin 2) |
      0 ≤ y.ofLp 0 ∧ y.ofLp 0 ≤ 2 ∧ 0 ≤ y.ofLp 1 ∧ y.ofLp 1 ≤ 1} :=
    IsClosed.and (isClosed_le continuous_const (continuous_coord 0))
      (IsClosed.and (isClosed_le (continuous_coord 0) continuous_const)
        (IsClosed.and (isClosed_le continuous_const (continuous_coord 1))
          (isClosed_le (continuous_coord 1) continuous_const)))
  exact hS.closure_subset_iff.mpr (fun _ (hy : _ ∈ rectDomain) ↦
    ⟨le_of_lt hy.1, le_of_lt hy.2.1, le_of_lt hy.2.2.1, le_of_lt hy.2.2.2⟩) hx

private lemma frontier_rectDomain_coord_eq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier rectDomain) :
    x.ofLp 0 = 0 ∨ x.ofLp 0 = 2 ∨ x.ofLp 1 = 0 ∨ x.ofLp 1 = 1 := by
  rw [isOpen_rectDomain.frontier_eq] at hx
  obtain ⟨h0l, h0u, h1l, h1u⟩ := mem_closure_rectDomain_bounds hx.1
  have hnot := hx.2; simp only [mem_ofPred_eq, not_and, not_lt] at hnot
  rcases lt_or_eq_of_le h0l with h0l' | h0l'
  · rcases lt_or_eq_of_le h0u with h0u' | h0u'
    · rcases lt_or_eq_of_le h1l with h1l' | h1l'
      · exact Or.inr (Or.inr (Or.inr (le_antisymm h1u (hnot h0l' h0u' h1l'))))
      · exact Or.inr (Or.inr (Or.inl h1l'.symm))
    · exact Or.inr (Or.inl h0u')
  · exact Or.inl h0l'.symm

/-- Counterexample to the comparison principle when a breakdown rate vanishes identically
(`φ₁ ≡ 0`): on the open rectangle `(0, 2) × (0, 1)`, all coefficients are continuous and
nonnegative on the closure, the Aubry set is empty, `u = (0, 1)` is a viscosity subsolution,
`v = (w, w + 1)` with `w(x) = -sin(π x₀ / 2) sin(π x₁)` is a viscosity supersolution, and
`u ≤ v` holds componentwise on the boundary, yet `v(1, 1/2).1 = -1 < 0 = u(1, 1/2).1`. -/
theorem errata_cp_counterexample_zero_coupling :
    (let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | 0 < x.ofLp 0 ∧ x.ofLp 0 < 2 ∧ 0 < x.ofLp 1 ∧ x.ofLp 1 < 1}
    ∃ (φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (u v : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ),
      ContinuousOn φ₁ (closure Ω) ∧ (∀ x ∈ closure Ω, 0 ≤ φ₁ x) ∧
      ContinuousOn φ₂ (closure Ω) ∧ (∀ x ∈ closure Ω, 0 ≤ φ₂ x) ∧
      ContinuousOn lam (closure Ω) ∧ (∀ x ∈ closure Ω, 0 ≤ lam x) ∧
      ContinuousOn R (closure Ω) ∧ (∀ x ∈ closure Ω, 0 ≤ R x) ∧
      ContinuousOn K₁ (closure Ω) ∧ (∀ x ∈ closure Ω, 0 ≤ K₁ x) ∧
      ContinuousOn K₂ (closure Ω) ∧ (∀ x ∈ closure Ω, 0 ≤ K₂ x) ∧
      ContinuousOn f₁ (closure Ω) ∧ (∀ x ∈ closure Ω, 0 ≤ f₁ x) ∧
      ContinuousOn f₂ (closure Ω) ∧ (∀ x ∈ closure Ω, 0 ≤ f₂ x) ∧
      ContinuousOn u (closure Ω) ∧ Bornology.IsBounded (u '' closure Ω) ∧
      ContinuousOn v (closure Ω) ∧ Bornology.IsBounded (v '' closure Ω) ∧
      aubrySet Ω K₁ K₂ lam R φ₂ = ∅ ∧
      IsViscositySubsolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u ∧
      IsViscositySupersolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ v ∧
      (∀ x ∈ aubrySet Ω K₁ K₂ lam R φ₂ ∪ frontier Ω,
        (u x).1 ≤ (v x).1 ∧ (u x).2 ≤ (v x).2) ∧
      ∃ x₀ ∈ closure Ω, (v x₀).1 < (u x₀).1) := by
  intro Ω
  let φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let lam : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let R : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let K₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let K₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let w : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ -Real.sin (Real.pi * x.ofLp 0 / 2) * Real.sin (Real.pi * x.ofLp 1)
  let u : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun _ ↦ (0, 1)
  let v : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x ↦ (w x, w x + 1)
  have hw_cont : Continuous w :=
    (Real.continuous_sin.comp ((continuous_const.mul (continuous_coord 0)).div_const 2)).neg.mul
      (Real.continuous_sin.comp (continuous_const.mul (continuous_coord 1)))
  have hw_diff : Differentiable ℝ w := by
    have hw_eq : w = fun x : EuclideanSpace ℝ (Fin 2) ↦
        -Real.sin (Real.pi * coordCLM 0 x * (2 : ℝ)⁻¹) * Real.sin (Real.pi * coordCLM 1 x) := by
      ext x; simp [w, div_eq_mul_inv]
    rw [hw_eq]
    have hd0 :
        Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.pi * coordCLM 0 x * (2 : ℝ)⁻¹) :=
      ((coordCLM 0).differentiable.const_mul Real.pi).mul_const ((2 : ℝ)⁻¹)
    have hd1 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.pi * coordCLM 1 x) :=
      (coordCLM 1).differentiable.const_mul Real.pi
    exact (Real.differentiable_sin.comp hd0).neg.mul (Real.differentiable_sin.comp hd1)
  have haubry : aubrySet Ω K₁ K₂ lam R φ₂ = ∅ :=
    aubrySet_eq_empty_of_ne_zero fun _ _ ↦ Or.inr (by norm_num [K₂, φ₂, R])
  have hu_sub : IsViscositySubsolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u :=
    isViscositySubsolution_of_classical isOpen_rectDomain
      (differentiableOn_const 0) (differentiableOn_const 1)
      (fun _ _ ↦ by simp [φ₁, f₁, K₁, lam, R, u]) (fun _ _ ↦ by simp [φ₂, f₂, K₂, R, u])
  have hv_sup : IsViscositySupersolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ v :=
    isViscositySupersolution_of_classical isOpen_rectDomain
      hw_diff.differentiableOn (hw_diff.add_const 1).differentiableOn
      (fun x _ ↦ by
        simp [K₁, lam, R, φ₁, f₁, v])
      (fun x _ ↦ by
        simp only [K₂, φ₂, R, f₂, v, mul_one]
        linarith [norm_nonneg (gradient (fun y ↦ w y + 1) x)])
  have hu_bdd : Bornology.IsBounded (u '' closure Ω) :=
    isBounded_iff_forall_norm_le.mpr ⟨‖((0 : ℝ), (1 : ℝ))‖, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  have hv_bdd : Bornology.IsBounded (v '' closure Ω) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨2, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    have hw1 : |w x| ≤ 1 := by
      dsimp only [w]; rw [abs_mul, abs_neg]
      simpa only [one_mul] using mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (by linarith)
      (abs_le.mpr ⟨by linarith [abs_le.mp hw1], by linarith [abs_le.mp hw1]⟩)
  refine ⟨φ₁, φ₂, lam, R, K₁, K₂, f₁, f₂, u, v,
    continuousOn_const, fun _ _ ↦ le_rfl, continuousOn_const, fun _ _ ↦ zero_le_one,
    continuousOn_const, fun _ _ ↦ le_rfl, continuousOn_const, fun _ _ ↦ le_rfl,
    continuousOn_const, fun _ _ ↦ le_rfl, continuousOn_const, fun _ _ ↦ zero_le_one,
    continuousOn_const, fun _ _ ↦ zero_le_one, continuousOn_const, fun _ _ ↦ zero_le_one,
    continuousOn_const, hu_bdd, (hw_cont.prodMk (hw_cont.add continuous_const)).continuousOn,
    hv_bdd, haubry, hu_sub, hv_sup, fun x hx ↦ ?_, ?_⟩
  · rw [haubry, empty_union] at hx
    have hw0 : w x = 0 := by
      rcases frontier_rectDomain_coord_eq hx with h | h | h | h <;>
        simp [w, h, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    simp [u, v, hw0]
  · let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
    refine ⟨x₀, subset_closure (by
      simp only [Ω, mem_ofPred_eq, x₀, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num), ?_⟩
    have hw_x₀ : w x₀ = -1 := by
      dsimp only [w, x₀]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
    simp [u, v, hw_x₀]

end ZeroCoupling

/-! ### 2. Non-Lipschitz Speed Counterexample to the Comparison Principle -/

section NonLipschitzSpeedCP

private lemma rpow_quarter_holderWith :
    HolderWith 1 ((1 : NNReal) / 4) (fun x : ℝ ↦ (Metric.infDist x cantorSet) ^ ((1 : ℝ) / 4)) := by
  intro x y
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg (x := x) (y := y)) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), Real.dist_eq]
  have hsub : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a ^ ((1 : ℝ) / 4) - b ^ ((1 : ℝ) / 4) ≤ (a - b) ^ ((1 : ℝ) / 4) := fun a b hb hba ↦ by
    have hadd := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hba) hb
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    rw [sub_add_cancel] at hadd; linarith
  have habs : |(Metric.infDist x cantorSet) ^ ((1 : ℝ) / 4) -
      (Metric.infDist y cantorSet) ^ ((1 : ℝ) / 4)| ≤
      |Metric.infDist x cantorSet - Metric.infDist y cantorSet| ^ ((1 : ℝ) / 4) := by
    rcases le_total (Metric.infDist x cantorSet) (Metric.infDist y cantorSet) with hxy | hyx
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (Real.rpow_le_rpow Metric.infDist_nonneg hxy (by norm_num))),
        abs_sub_comm (Metric.infDist x cantorSet), abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hsub _ _ Metric.infDist_nonneg hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr
        (Real.rpow_le_rpow Metric.infDist_nonneg hyx (by norm_num))),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hsub _ _ Metric.infDist_nonneg hyx
  exact habs.trans (Real.rpow_le_rpow (abs_nonneg _) (by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (Metric.lipschitz_infDist_pt cantorSet).dist_le_mul x y)
    (by norm_num))

private lemma cantorFunction_one_third : TauCeti.cantorFunction (1 / 3) = 1 / 2 := by
  let s : ℕ → Bool := fun i ↦ decide (i ≠ 0)
  have h3 : (cantorSetEquivNatToBool.symm s : ℝ) = 1 / 3 := by
    change Real.ofDigits (fun i ↦ cond (s i) (2 : Fin 3) 0) = 1 / 3
    rw [Real.ofDigits, (Real.summable_ofDigitsTerm (b := 3)).tsum_eq_zero_add]
    have h0 : Real.ofDigitsTerm (fun i ↦ cond (s i) (2 : Fin 3) 0) 0 = 0 := by
      simp [Real.ofDigitsTerm, s]
    have htail : (∑' i : ℕ, Real.ofDigitsTerm (fun i ↦ cond (s i) (2 : Fin 3) 0) (i + 1)) =
        (2 / 9 : ℝ) * ∑' i : ℕ, ((3 : ℝ)⁻¹) ^ i := by
      rw [← tsum_mul_left]
      refine tsum_congr fun i ↦ ?_
      simp [Real.ofDigitsTerm, s, pow_add, inv_pow]; ring
    rw [h0, zero_add, htail, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  have h2 : Real.ofDigits (fun i ↦ cond (s i) (1 : Fin 2) 0) = 1 / 2 := by
    rw [Real.ofDigits, (Real.summable_ofDigitsTerm (b := 2)).tsum_eq_zero_add]
    have h0 : Real.ofDigitsTerm (fun i ↦ cond (s i) (1 : Fin 2) 0) 0 = 0 := by
      simp [Real.ofDigitsTerm, s]
    have htail : (∑' i : ℕ, Real.ofDigitsTerm (fun i ↦ cond (s i) (1 : Fin 2) 0) (i + 1)) =
        (1 / 4 : ℝ) * ∑' i : ℕ, ((2 : ℝ)⁻¹) ^ i := by
      rw [← tsum_mul_left]
      refine tsum_congr fun i ↦ ?_
      simp [Real.ofDigitsTerm, s, pow_add, inv_pow]; ring
    rw [h0, zero_add, htail, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  have h := TauCeti.cantorFunction_cantorSetEquivNatToBool_symm s
  rwa [h3, h2] at h

/-- Counterexample to the comparison principle when all coupling and cost coefficients are
strictly positive constants (`φ₁ = φ₂ = lam = R = K₁ = K₂ ≡ 1 > 0`), but the speeds
`f₁(x) = f₂(x) = (Metric.infDist x cantorSet) ^ (1 / 4)` are merely `1/4`-Hölder continuous rather
than Lipschitz continuous: on `Ω = Set.Ioo 0 1`, `u` and `v` agree on `aubrySet ∪ frontier Ω`,
`u` is a viscosity subsolution, `v` is a viscosity supersolution, yet `v (1 / 3) < u (1 / 3)`. -/
theorem errata_cp_counterexample_non_lipschitz_speed :
    (let Ω : Set ℝ := Set.Ioo 0 1
    ∃ (φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : ℝ → ℝ) (u v : ℝ → ℝ × ℝ),
      ContinuousOn φ₁ (closure Ω) ∧ (∀ x ∈ closure Ω, 0 < φ₁ x) ∧
      ContinuousOn φ₂ (closure Ω) ∧ (∀ x ∈ closure Ω, 0 < φ₂ x) ∧
      ContinuousOn lam (closure Ω) ∧ (∀ x ∈ closure Ω, 0 < lam x) ∧
      ContinuousOn R (closure Ω) ∧ (∀ x ∈ closure Ω, 0 < R x) ∧
      ContinuousOn K₁ (closure Ω) ∧ (∀ x ∈ closure Ω, 0 < K₁ x) ∧
      ContinuousOn K₂ (closure Ω) ∧ (∀ x ∈ closure Ω, 0 < K₂ x) ∧
      HolderWith 1 ((1 : NNReal) / 4) f₁ ∧ (∀ x ∈ closure Ω, 0 ≤ f₁ x) ∧
      HolderWith 1 ((1 : NNReal) / 4) f₂ ∧ (∀ x ∈ closure Ω, 0 ≤ f₂ x) ∧
      ContinuousOn u (closure Ω) ∧ Bornology.IsBounded (u '' closure Ω) ∧
      ContinuousOn v (closure Ω) ∧ Bornology.IsBounded (v '' closure Ω) ∧
      aubrySet Ω K₁ K₂ lam R φ₂ = ∅ ∧
      IsViscositySubsolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u ∧
      IsViscositySupersolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ v ∧
      (∀ x ∈ aubrySet Ω K₁ K₂ lam R φ₂ ∪ frontier Ω, u x = v x) ∧
      ∃ x₀ ∈ closure Ω, (v x₀).1 < (u x₀).1) := by
  intro Ω
  let φ₁ : ℝ → ℝ := fun _ ↦ 1; let φ₂ : ℝ → ℝ := fun _ ↦ 1; let lam : ℝ → ℝ := fun _ ↦ 1
  let R : ℝ → ℝ := fun _ ↦ 1; let K₁ : ℝ → ℝ := fun _ ↦ 1; let K₂ : ℝ → ℝ := fun _ ↦ 1
  let f₁ : ℝ → ℝ := fun x ↦ (Metric.infDist x cantorSet) ^ ((1 : ℝ) / 4); let f₂ : ℝ → ℝ := f₁
  let M : ℝ := cantorSuper 1
  let u : ℝ → ℝ × ℝ :=
    fun x ↦ (-M * (1 - TauCeti.cantorFunction x), -M * (1 - TauCeti.cantorFunction x))
  let v : ℝ → ℝ × ℝ := fun x ↦ (cantorSuper (clamp01 x) - M, cantorSuper (clamp01 x) - M)
  have hM_pos : 0 < M := cantorSuper_one_pos
  have hf_nonneg : ∀ x, 0 ≤ f₁ x := fun x ↦ Real.rpow_nonneg Metric.infDist_nonneg _
  have hu_cont : Continuous u :=
    (continuous_const.mul (continuous_const.sub TauCeti.continuous_cantorFunction)).prodMk
      (continuous_const.mul (continuous_const.sub TauCeti.continuous_cantorFunction))
  have hv_cont : Continuous v :=
    ((continuous_cantorSuper.comp continuous_clamp01).sub continuous_const).prodMk
      ((continuous_cantorSuper.comp continuous_clamp01).sub continuous_const)
  have hu_bdd : Bornology.IsBounded (u '' closure Ω) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    have h0 := TauCeti.cantorFunction_nonneg x
    have h1 := TauCeti.cantorFunction_le_one x
    have habs : |-M * (1 - TauCeti.cantorFunction x)| ≤ M := by
      rw [abs_mul, abs_neg, abs_of_pos hM_pos, abs_of_nonneg (by linarith)]; nlinarith
    rw [Prod.norm_mk, Real.norm_eq_abs]; exact max_le habs habs
  have hv_bdd : Bornology.IsBounded (v '' closure Ω) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨x, _, rfl⟩; have hmem := clamp01_mem_Icc x
    have h0 : 0 ≤ cantorSuper (clamp01 x) :=
      cantorSuper_zero ▸ monotoneOn_cantorSuper ⟨le_rfl, zero_le_one⟩ hmem hmem.1
    have h1 : cantorSuper (clamp01 x) ≤ M :=
      monotoneOn_cantorSuper hmem ⟨zero_le_one, le_rfl⟩ hmem.2
    have habs : |cantorSuper (clamp01 x) - M| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Prod.norm_mk, Real.norm_eq_abs]; exact max_le habs habs
  have haubry : aubrySet Ω K₁ K₂ lam R φ₂ = ∅ :=
    aubrySet_eq_empty_of_ne_zero fun _ _ ↦ Or.inl (by norm_num [K₁, lam, R])
  have hu_sub_comp : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → ∀ x ∈ Ω,
      IsLocalMaxOn (fun y ↦ -M * (1 - TauCeti.cantorFunction y) - φ y) Ω x →
        ‖gradient φ x‖ * f₁ x ≤ 2 := by
    intro φ hφ x hx hmax; by_cases hxC : x ∈ cantorSet
    · simp [f₁, Metric.infDist_zero_of_mem hxC]
    · have hd_u : HasDerivAt (fun y ↦ -M * (1 - TauCeti.cantorFunction y)) 0 x := by
        simpa using ((TauCeti.hasDerivAt_cantorFunction_of_notMem hxC).const_sub 1).const_mul (-M)
      have hf0 := (hmax.isLocalMax (isOpen_Ioo.mem_nhds hx)).fderiv_eq_zero
      have hgrad0 : gradient φ x = 0 := by
        rw [TauCeti.gradient_eq_zero_iff]
        have hsub : fderiv ℝ (fun y ↦ -M * (1 - TauCeti.cantorFunction y) - φ y) x =
            fderiv ℝ (fun y ↦ -M * (1 - TauCeti.cantorFunction y)) x - fderiv ℝ φ x :=
          (hd_u.differentiableAt.hasFDerivAt.sub
            (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
        rw [hsub, hd_u.hasFDerivAt.fderiv] at hf0; simpa using hf0
      simp [hgrad0]
  have hu_sub : IsViscositySubsolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u :=
    ⟨fun φ hφ x hx hmax ↦ by
        have := hu_sub_comp φ hφ x hx hmax; simp only [φ₁, K₁, lam, R, one_mul, u]; linarith,
     fun φ hφ x hx hmax ↦ by
        have := hu_sub_comp φ hφ x hx hmax; simp only [φ₂, f₂, K₂, R, one_mul, u]; linarith⟩
  have hv_sup_comp : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → ∀ x ∈ Ω,
      IsLocalMinOn (fun y ↦ cantorSuper (clamp01 y) - M - φ y) Ω x → 2 ≤ ‖gradient φ x‖ * f₁ x := by
    intro φ hφ x hx hmin; by_cases hxC : x ∈ cantorSet
    · exact absurd hmin (cantorSuper_not_touchesFromBelow hxC hx M
        (hφ.differentiable one_ne_zero x))
    · have hev : (fun y ↦ cantorSuper (clamp01 y) - M + M) =ᶠ[𝓝 x] cantorSuper :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
          dsimp only; rw [clamp01_eq_self ⟨le_of_lt hy.1, le_of_lt hy.2⟩]; ring
      have hd_v : HasDerivAt (fun y ↦ cantorSuper (clamp01 y) - M) (2 / f₁ x) x := by
        simpa [f₁] using
          ((hasDerivAt_cantorSuper_of_notMem ⟨hx, hxC⟩).congr_of_eventuallyEq hev).sub_const M
      have hf0 := (hmin.isLocalMin (isOpen_Ioo.mem_nhds hx)).fderiv_eq_zero
      have hnorm_grad : ‖gradient φ x‖ = |2 / f₁ x| := by
        have hsub : fderiv ℝ (fun y ↦ cantorSuper (clamp01 y) - M - φ y) x =
            fderiv ℝ (fun y ↦ cantorSuper (clamp01 y) - M) x - fderiv ℝ φ x :=
          (hd_v.differentiableAt.hasFDerivAt.sub
            (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
        have hfeq : fderiv ℝ φ x = fderiv ℝ (fun y ↦ cantorSuper (clamp01 y) - M) x :=
          (sub_eq_zero.mp (hsub.symm.trans hf0)).symm
        rw [TauCeti.norm_gradient_eq_norm_fderiv, hfeq, hd_v.hasFDerivAt.fderiv,
          ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
      have hf_pos : 0 < f₁ x := Real.rpow_pos_of_pos
        ((isClosed_cantorSet.notMem_iff_infDist_pos ⟨0, zero_mem_cantorSet⟩).mp hxC) _
      rw [hnorm_grad, abs_of_pos (div_pos zero_lt_two hf_pos), div_mul_cancel₀ _ (ne_of_gt hf_pos)]
  have hv_sup : IsViscositySupersolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ v :=
    ⟨fun φ hφ x hx hmin ↦ by
        have := hv_sup_comp φ hφ x hx hmin; simp only [K₁, lam, R, φ₁, one_mul, v]; linarith,
     fun φ hφ x hx hmin ↦ by
        have := hv_sup_comp φ hφ x hx hmin; simp only [K₂, φ₂, R, f₂, one_mul, v]; linarith⟩
  refine ⟨φ₁, φ₂, lam, R, K₁, K₂, f₁, f₂, u, v,
    continuousOn_const, fun _ _ ↦ zero_lt_one, continuousOn_const, fun _ _ ↦ zero_lt_one,
    continuousOn_const, fun _ _ ↦ zero_lt_one, continuousOn_const, fun _ _ ↦ zero_lt_one,
    continuousOn_const, fun _ _ ↦ zero_lt_one, continuousOn_const, fun _ _ ↦ zero_lt_one,
    rpow_quarter_holderWith, fun x _ ↦ hf_nonneg x, rpow_quarter_holderWith, fun x _ ↦ hf_nonneg x,
    hu_cont.continuousOn, hu_bdd, hv_cont.continuousOn, hv_bdd, haubry, hu_sub, hv_sup,
    fun x hx ↦ ?_, ⟨1 / 3, subset_closure ⟨by norm_num, by norm_num⟩, ?_⟩⟩
  · rw [haubry, empty_union, frontier_Ioo zero_lt_one] at hx
    rcases hx with rfl | rfl <;> simp [u, v, M]
  · dsimp only [u, v]
    rw [clamp01_eq_self (x := (1 / 3 : ℝ)) ⟨by norm_num, by norm_num⟩,
      cantorFunction_one_third, cantorSuper_one_third]
    have hlt : (3 : ℝ) ^ (-(3 : ℝ) / 4) < 1 / 2 := by
      have hpos : (0 : ℝ) < 3 := by norm_num
      have h1 : ((3 : ℝ) ^ (-(3 : ℝ) / 4)) ^ (4 : ℕ) = (3 : ℝ) ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hpos)]; norm_num
      have h2 : (3 : ℝ) ^ (-3 : ℝ) < (1 / 2 : ℝ) ^ (4 : ℕ) := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]; norm_num
      exact (pow_lt_pow_iff_left₀ (le_of_lt (Real.rpow_pos_of_pos hpos _))
        (by norm_num) (by norm_num)).mp (h1.trans_lt h2)
    nlinarith

end NonLipschitzSpeedCP

/-! ### 3. Boundedness-Implies-Lipschitz Counterexample and Example 1 Sign Discrepancy -/

section Lemma1AndExample1

private lemma sqrt_coord_hasFDerivAt {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x.ofLp 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (max 0 (y.ofLp 0)))
      ((1 / (2 * Real.sqrt (x.ofLp 0))) • coordCLM 0) x := by
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (x.ofLp 0))) (x.ofLp 0) :=
    Real.hasDerivAt_sqrt (ne_of_gt hx0)
  have hev : (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (max 0 (y.ofLp 0))) =ᶠ[𝓝 x]
      (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_coord 0)).mem_nhds hx0)
      fun y hy ↦ by simp [max_eq_right (le_of_lt hy)]
  exact (hsqrt.comp_hasFDerivAt x (coordCLM 0).hasFDerivAt).congr_of_eventuallyEq hev

/-- Counterexample to the claim that every bounded upper semicontinuous viscosity subsolution is
Lipschitz continuous when the speeds degenerate without a positive lower bound: on
`(0, 2) × (0, 1)`, `u(x) = (√(max 0 x₀), √(max 0 x₀))` is continuous and bounded on the closure and
is a viscosity subsolution for `f₁(x) = f₂(x) = 2 √(max 0 x₀)`, yet fails to be Lipschitz on `Ω`
and on `closure Ω`. -/
theorem errata_lemma1_counterexample :
    (let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | 0 < x.ofLp 0 ∧ x.ofLp 0 < 2 ∧ 0 < x.ofLp 1 ∧ x.ofLp 1 < 1}
    ∃ (φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (u : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ),
      ContinuousOn φ₁ (closure Ω) ∧ (∀ x ∈ closure Ω, 0 < φ₁ x) ∧
      ContinuousOn φ₂ (closure Ω) ∧ (∀ x ∈ closure Ω, 0 < φ₂ x) ∧
      ContinuousOn lam (closure Ω) ∧ (∀ x ∈ closure Ω, 0 < lam x) ∧
      ContinuousOn R (closure Ω) ∧ (∀ x ∈ closure Ω, 0 < R x) ∧
      ContinuousOn K₁ (closure Ω) ∧ (∀ x ∈ closure Ω, 0 < K₁ x) ∧
      ContinuousOn K₂ (closure Ω) ∧ (∀ x ∈ closure Ω, 0 < K₂ x) ∧
      ContinuousOn f₁ (closure Ω) ∧ (∀ x ∈ Ω, 0 < f₁ x) ∧ (∀ x ∈ closure Ω, 0 ≤ f₁ x) ∧
      ContinuousOn f₂ (closure Ω) ∧ (∀ x ∈ Ω, 0 < f₂ x) ∧ (∀ x ∈ closure Ω, 0 ≤ f₂ x) ∧
      ContinuousOn u (closure Ω) ∧ Bornology.IsBounded (u '' closure Ω) ∧
      IsViscositySubsolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u ∧
      (¬ ∃ L : NNReal, LipschitzOnWith L (fun x ↦ (u x).1) Ω) ∧
      (¬ ∃ L : NNReal, LipschitzOnWith L (fun x ↦ (u x).1) (closure Ω))) := by
  intro Ω
  let φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let lam : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let R : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let K₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let K₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.sqrt (max 0 (x.ofLp 0))
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 * g x
  let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := f₁
  let u : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x ↦ (g x, g x)
  have hg_cont : Continuous g :=
    Real.continuous_sqrt.comp (continuous_const.max (continuous_coord 0))
  have hg_diff : DifferentiableOn ℝ g Ω := fun _ hx ↦
    (sqrt_coord_hasFDerivAt hx.1).differentiableAt.differentiableWithinAt
  have hu_bdd : Bornology.IsBounded (u '' closure Ω) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt 2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; obtain ⟨_, h0u, _, _⟩ := mem_closure_rectDomain_bounds hx
    have hg_le : g x ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (max_le (by norm_num) h0u)
    rw [Prod.norm_mk, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact max_le hg_le hg_le
  have hsub_pt : ∀ x ∈ Ω, ‖gradient g x‖ * f₁ x + 1 * g x ≤ 1 + 1 * 1 + 1 * g x := by
    intro x hx; have hx0 : 0 < x.ofLp 0 := hx.1
    have hp0_norm : ‖coordCLM 0‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa using PiLp.norm_apply_le v 0
    have hgrad_le : ‖gradient g x‖ ≤ 1 / (2 * Real.sqrt (x.ofLp 0)) := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv, (sqrt_coord_hasFDerivAt hx0).fderiv,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hp0_norm
    have hf_eq : f₁ x = 2 * Real.sqrt (x.ofLp 0) := by simp [f₁, g, max_eq_right (le_of_lt hx0)]
    have hmul_le : ‖gradient g x‖ * f₁ x ≤ 1 := by
      rw [hf_eq]; have hsqrt_ne : Real.sqrt (x.ofLp 0) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx0)
      calc ‖gradient g x‖ * (2 * Real.sqrt (x.ofLp 0))
          ≤ (1 / (2 * Real.sqrt (x.ofLp 0))) * (2 * Real.sqrt (x.ofLp 0)) :=
            mul_le_mul_of_nonneg_right hgrad_le (by positivity)
        _ = 1 := by field_simp
    linarith
  have hu_sub : IsViscositySubsolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u :=
    isViscositySubsolution_of_classical isOpen_rectDomain hg_diff hg_diff hsub_pt hsub_pt
  have hnot_lip_Ω : ¬ ∃ L : NNReal, LipschitzOnWith L (fun x ↦ (u x).1) Ω := by
    rintro ⟨L, hL⟩; let N : ℕ := Nat.ceil (2 * (L : ℝ)) + 1
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hN_gt : 2 * (L : ℝ) < N :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_self _)
    have hsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
    let t₁ : ℝ := 1 / (4 * (N : ℝ) ^ 2); let t₂ : ℝ := 1 / (N : ℝ) ^ 2
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t₁, 1 / 2]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t₂, 1 / 2]
    have hx_mem : ∀ t : ℝ, 0 < t → t < 2 → WithLp.toLp 2 ![t, 1 / 2] ∈ Ω := fun t ht0 ht2 ↦ by
      simp only [Ω, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨ht0, ht2, by norm_num, by norm_num⟩
    have hx₁ : x₁ ∈ Ω := hx_mem t₁ (by positivity)
      (by dsimp only [t₁]; rw [div_lt_iff₀ (by positivity)]; nlinarith)
    have hx₂ : x₂ ∈ Ω := hx_mem t₂ (by positivity)
      (by dsimp only [t₂]; rw [div_lt_iff₀ hsq_pos]; nlinarith)
    have hg_inv : ∀ a : ℝ, 0 < a → g (WithLp.toLp 2 ![1 / a ^ 2, 1 / 2]) = 1 / a := fun a ha ↦ by
      simp only [g, Matrix.cons_val_zero, max_eq_right (by positivity : 0 ≤ 1 / a ^ 2)]
      rw [one_div, Real.sqrt_inv, Real.sqrt_sq (le_of_lt ha), ← one_div]
    have hdist_u : dist (u x₂).1 (u x₁).1 = 1 / (2 * (N : ℝ)) := by
      have ht₁ : g x₁ = 1 / (2 * (N : ℝ)) := by
        have h := hg_inv (2 * N) (by positivity)
        have heq : (1 : ℝ) / (2 * (N : ℝ)) ^ 2 = t₁ := by dsimp only [t₁]; ring
        rwa [heq] at h
      have ht₂ : g x₂ = 1 / (N : ℝ) := by simpa [x₂, t₂] using hg_inv N hN_pos
      change |g x₂ - g x₁| = 1 / (2 * (N : ℝ))
      rw [ht₁, ht₂, abs_of_pos (by
        have h1 : (0 : ℝ) < 1 / (2 * (N : ℝ)) := by positivity
        have h2 : (1 : ℝ) / (N : ℝ) - 1 / (2 * (N : ℝ)) = 1 / (2 * (N : ℝ)) := by field_simp; ring
        linarith)]; field_simp; ring
    have hdist_x : dist x₂ x₁ ≤ 1 / (N : ℝ) ^ 2 := by
      have hsum : ∑ i : Fin 2, dist (x₂ i) (x₁ i) ^ 2 = (t₂ - t₁) ^ 2 := by
        simp [Fin.sum_univ_two, x₁, x₂, Real.dist_eq]
      have hsq_le : dist x₂ x₁ ^ 2 ≤ (1 / (N : ℝ) ^ 2) ^ 2 := by
        rw [PiLp.dist_sq_eq_of_L2, hsum]
        have h1 : 0 ≤ t₂ - t₁ := by
          dsimp only [t₁, t₂]
          have hpos1 : (0 : ℝ) < 1 / (4 * (N : ℝ) ^ 2) := by positivity
          have heq : 1 / (N : ℝ) ^ 2 - 1 / (4 * (N : ℝ) ^ 2) = 3 / (4 * (N : ℝ) ^ 2) := by
            field_simp; ring
          linarith [show (0 : ℝ) < 3 / (4 * (N : ℝ) ^ 2) by positivity]
        have h2 : t₂ - t₁ ≤ 1 / (N : ℝ) ^ 2 := by
          dsimp only [t₁, t₂]; linarith [show (0 : ℝ) < 1 / (4 * (N : ℝ) ^ 2) by positivity]
        exact pow_le_pow_left₀ h1 h2 2
      exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
    have hlip_ineq := (lipschitzOnWith_iff_dist_le_mul.mp hL) x₂ hx₂ x₁ hx₁
    rw [hdist_u] at hlip_ineq
    have hmul : 1 / (2 * (N : ℝ)) ≤ (L : ℝ) * (1 / (N : ℝ) ^ 2) :=
      hlip_ineq.trans (mul_le_mul_of_nonneg_left hdist_x L.coe_nonneg)
    rw [div_le_iff₀ (by positivity)] at hmul
    have h1 : (N : ℝ) * 1 ≤ (N : ℝ) * ((L : ℝ) * (1 / (N : ℝ) ^ 2) * (2 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hmul (le_of_lt hN_pos)
    have h2 : (N : ℝ) * ((L : ℝ) * (1 / (N : ℝ) ^ 2) * (2 * (N : ℝ))) = 2 * (L : ℝ) := by
      have hne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos; field_simp
    linarith [hN1]
  exact ⟨φ₁, φ₂, lam, R, K₁, K₂, f₁, f₂, u,
    continuousOn_const, fun _ _ ↦ zero_lt_one, continuousOn_const, fun _ _ ↦ zero_lt_one,
    continuousOn_const, fun _ _ ↦ zero_lt_one, continuousOn_const, fun _ _ ↦ zero_lt_one,
    continuousOn_const, fun _ _ ↦ zero_lt_one, continuousOn_const, fun _ _ ↦ zero_lt_one,
    (continuous_const.mul hg_cont).continuousOn,
    fun x hx ↦ mul_pos zero_lt_two (Real.sqrt_pos.mpr (lt_max_iff.mpr (Or.inr hx.1))),
    fun x _ ↦ mul_nonneg zero_le_two (Real.sqrt_nonneg _),
    (continuous_const.mul hg_cont).continuousOn,
    fun x hx ↦ mul_pos zero_lt_two (Real.sqrt_pos.mpr (lt_max_iff.mpr (Or.inr hx.1))),
    fun x _ ↦ mul_nonneg zero_le_two (Real.sqrt_nonneg _),
    (hg_cont.prodMk hg_cont).continuousOn, hu_bdd, hu_sub, hnot_lip_Ω,
    fun ⟨L, hL⟩ ↦ hnot_lip_Ω ⟨L, hL.mono subset_closure⟩⟩

/-- Candidate piecewise-quadratic function `min (1 - x ^ 2) (x ^ 2 - C)` from the
one-dimensional boundary-condition example. -/
@[expose, nolint defsWithUnderscore]
def brokenSol (C x : ℝ) : ℝ := min (1 - x ^ 2) (x ^ 2 - C)

/-- Definitional unfolding of `brokenSol`. -/
theorem brokenSol_def (C x : ℝ) : brokenSol C x = min (1 - x ^ 2) (x ^ 2 - C) := rfl

@[simp, grind =]
theorem brokenSol_apply (C x : ℝ) : brokenSol C x = min (1 - x ^ 2) (x ^ 2 - C) := rfl

/-- For every `C ∈ (0, 1)` (and in particular `C = 1 / 2`), `brokenSol C 0 = -C ≠ C`, catching
the sign discrepancy in Example 1 (Section III, system Eq. (7)) where achieving `u_i(0) = C > 0`
requires `min (1 - x ^ 2) (x ^ 2 + C)`. -/
theorem errata_example1_sign :
    (∀ C ∈ Set.Ioo (0 : ℝ) 1, brokenSol C 0 = -C ∧ brokenSol C 0 ≠ C) ∧
    (brokenSol (1 / 2) 0 = -1 / 2 ∧ brokenSol (1 / 2) 0 ≠ 1 / 2) := by
  refine ⟨fun C hC ↦ ?_, by simp only [brokenSol]; norm_num⟩
  simp only [brokenSol, min_eq_right (by linarith [hC.1] : (0 : ℝ) ^ 2 - C ≤ 1 - (0 : ℝ) ^ 2)]
  refine ⟨by ring, ?_⟩
  intro h; linarith [hC.1]

end Lemma1AndExample1

end Papers.arxiv_2310_02966
