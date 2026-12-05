module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arzu Ahmadova, "Convergence results for
   gradient flow and gradient descent systems in the artificial neural network training",
   arXiv:2306.13086, https://arxiv.org/abs/2306.13086v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2306_13086/README.md.
-/

public import Papers.arxiv_2306_13086.GradientDescent
public import Papers.arxiv_2306_13086.GradientFlow

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Intended-Domain Witnesses and Sharpness Counterexample for Gradient Systems

Concrete two-dimensional (`d = 2`) joint-satisfiability witnesses for the continuous-time gradient
flow convergence theorems and discrete-time gradient descent convergence theorems of Arzu Ahmadova,
*Convergence results for gradient flow and gradient descent systems in the artificial neural network
training* (`arXiv:2306.13086`), together with a sharpness counterexample showing that divergence of
the step-size series is essential for gradient vanishing in bounded gradient descent.

## Main declarations

- `Papers.arxiv_2306_13086.weightedL1Norm`, `Papers.arxiv_2306_13086.weightedL1Norm_def`,
  `Papers.arxiv_2306_13086.weightedL1Norm_apply`,
  `Papers.arxiv_2306_13086.isDefinite_weightedL1Norm`: weighted `ℓ¹` definite seminorm on
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2306_13086.gradientFlow_anisotropic_ell1_witness`: non-degenerate `d = 2`
  anisotropic quadratic gradient flow trajectory measured in the weighted `ℓ¹` norm.
- `Papers.arxiv_2306_13086.gradientDescent_quadratic_ell1_witness`: non-degenerate `d = 2`,
  `α = 1` anisotropic quadratic gradient descent trajectory measured in the weighted `ℓ¹` norm.
- `Papers.arxiv_2306_13086.gradientDescent_fractional_holder_witness`: non-degenerate `d = 2`,
  `α = 1 / 2` non-quadratic one-sided Hölder gradient descent witness.
- `Papers.arxiv_2306_13086.gradientDescent_not_tendsto_zero_of_summable_gamma`: sharpness
  counterexample showing that `¬ Summable γ` cannot be dropped from the bounded gradient-vanishing
  conclusion.

## Source correspondence

`main.tex` (`arXiv:2306.13086`):

-  and :
  `Papers.arxiv_2306_13086.gradientFlow_anisotropic_ell1_witness`.
-  and  (`α = 1`):
  `Papers.arxiv_2306_13086.gradientDescent_quadratic_ell1_witness`.
-  and  (`α ∈ (0, 1)`):
  `Papers.arxiv_2306_13086.gradientDescent_fractional_holder_witness`.
-  (`(iii)` sharpness for `\sum_{n=0}^{\infty}\gamma_n=\infty`):
  `Papers.arxiv_2306_13086.gradientDescent_not_tendsto_zero_of_summable_gamma`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_13086

open Filter Set
open scoped InnerProductSpace Topology

section WeightedL1

/-- Weighted `ℓ¹` seminorm `v ↦ w₀ * |v 0| + w₁ * |v 1|` on `EuclideanSpace ℝ (Fin 2)` for
nonnegative weights `w₀, w₁ ≥ 0`. -/
@[expose] def weightedL1Norm (w₀ w₁ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) :
    Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Seminorm.of (fun v ↦ w₀ * |v 0| + w₁ * |v 1|)
    (fun x y ↦ by
      have h0 : w₀ * |(x + y) 0| ≤ w₀ * (|x 0| + |y 0|) := by
        simpa only [PiLp.add_apply] using mul_le_mul_of_nonneg_left (abs_add_le (x 0) (y 0)) hw₀
      have h1 : w₁ * |(x + y) 1| ≤ w₁ * (|x 1| + |y 1|) := by
        simpa only [PiLp.add_apply] using mul_le_mul_of_nonneg_left (abs_add_le (x 1) (y 1)) hw₁
      linarith)
    (fun a x ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs]
      ring)

/-- Definitional unfolding of `Papers.arxiv_2306_13086.weightedL1Norm`. -/
theorem weightedL1Norm_def (w₀ w₁ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) :
    (weightedL1Norm w₀ w₁ hw₀ hw₁ : EuclideanSpace ℝ (Fin 2) → ℝ) =
      fun v ↦ w₀ * |v 0| + w₁ * |v 1| :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2306_13086.weightedL1Norm`. -/
@[simp, grind =]
theorem weightedL1Norm_apply (w₀ w₁ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (v : EuclideanSpace ℝ (Fin 2)) :
    weightedL1Norm w₀ w₁ hw₀ hw₁ v = w₀ * |v 0| + w₁ * |v 1| :=
  rfl

/-- `Papers.arxiv_2306_13086.weightedL1Norm` is definite whenever both weights `w₀` and `w₁` are
strictly positive. -/
theorem isDefinite_weightedL1Norm {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) :
    (weightedL1Norm w₀ w₁ hw₀.le hw₁.le).IsDefinite := by
  rw [Seminorm.isDefinite_iff]
  intro v hv
  rw [weightedL1Norm_apply] at hv
  have h0_nn : 0 ≤ w₀ * |v 0| := mul_nonneg hw₀.le (abs_nonneg _)
  have h1_nn : 0 ≤ w₁ * |v 1| := mul_nonneg hw₁.le (abs_nonneg _)
  have hv0 : v 0 = 0 := by
    have hmul : w₀ * |v 0| = 0 := by linarith
    exact abs_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hw₀.ne')
  have hv1 : v 1 = 0 := by
    have hmul : w₁ * |v 1| = 0 := by linarith
    exact abs_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hw₁.ne')
  ext i
  fin_cases i
  · exact hv0
  · exact hv1

end WeightedL1

section SharedHelpers

private lemma euclideanFin2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

private lemma euclideanFin2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply]
  simp only [conj_trivial]
  ring

private lemma anisotropicQuad_contDiff :
    ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (v 0 ^ 2 + 2 * v 1 ^ 2)) := by
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have heq : (fun v : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (v 0 ^ 2 + 2 * v 1 ^ 2)) =
      fun v ↦ (1 / 2 : ℝ) * (L₀ v ^ 2 + 2 * L₁ v ^ 2) := rfl
  rw [heq]
  have h0 : ContDiff ℝ 1 (fun v ↦ L₀ v ^ 2) := (L₀.contDiff.pow 2).of_le le_top
  have h1 : ContDiff ℝ 1 (fun v ↦ 2 * L₁ v ^ 2) :=
    (contDiff_const.mul (L₁.contDiff.pow 2)).of_le le_top
  exact contDiff_const.mul (h0.add h1)

private lemma anisotropicQuad_hasFDerivAt (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (u 0 ^ 2 + 2 * u 1 ^ 2))
      (v 0 • EuclideanSpace.proj (𝕜 := ℝ) 0 + (2 * v 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) v := by
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have h0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ L₀ u ^ 2) ((2 * v 0) • L₀) v := by
    refine (L₀.hasFDerivAt.pow 2).congr_fderiv ?_
    ext h
    simp [L₀]
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ 2 * L₁ u ^ 2)
      ((4 * v 1) • L₁) v := by
    have hp := ((L₁.hasFDerivAt (x := v)).pow 2).const_mul (2 : ℝ)
    refine hp.congr_fderiv ?_
    ext h
    simp only [smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, L₁]
    ring
  have hsum := (h0.add h1).const_mul (1 / 2 : ℝ)
  refine hsum.congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, L₀, L₁]
  ring

private lemma anisotropicQuad_gradient (v : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (u 0 ^ 2 + 2 * u 1 ^ 2)) v =
      WithLp.toLp 2 ![v 0, 2 * v 1] := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (anisotropicQuad_hasFDerivAt v).congr_fderiv ?_
  ext h
  rw [InnerProductSpace.toDual_apply_apply, euclideanFin2_inner]
  simp [add_apply, smul_apply, smul_eq_mul]

private lemma harmonicStep_pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 2) := by positivity

private lemma harmonicStep_le_half (n : ℕ) : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma harmonicStep_tendsto :
    Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

private lemma harmonicStep_limsup :
    Filter.limsup (fun n : ℕ ↦ ((1 / ((n : ℝ) + 2) : ℝ) : EReal)) Filter.atTop = 0 :=
  (ereal_limsup_eq_zero_iff_tendsto_zero
    (Eventually.of_forall fun n ↦ (harmonicStep_pos n).le)).mpr harmonicStep_tendsto

private lemma harmonicStep_not_summable : ¬ Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) := by
  intro hsum
  have hshift : Summable (fun n : ℕ ↦ 1 / ((n : ℝ))) := by
    rw [← summable_nat_add_iff 2]
    simpa [Nat.cast_add, Nat.cast_ofNat] using hsum
  exact Real.not_summable_one_div_natCast hshift

end SharedHelpers

section GradientFlowWitness

/-- Non-degenerate `d = 2` joint-satisfiability witness for the continuous-time gradient flow
convergence theorems: `F(v) = (1 / 2) * (v 0 ^ 2 + 2 * v 1 ^ 2)` along
`x(t) = (exp (-t), exp (-2 * t))` with respect to the weighted `ℓ¹` norm `weightedL1Norm 1 2`. -/
theorem gradientFlow_anisotropic_ell1_witness :
    (let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun v ↦ (1 / 2 : ℝ) * (v 0 ^ 2 + 2 * v 1 ^ 2)
    let x : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![Real.exp (-t), Real.exp (-2 * t)]
    let N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) :=
      weightedL1Norm 1 2 zero_le_one zero_le_two
    ContDiff ℝ 1 F ∧
      ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)) ∧
      N.IsDefinite ∧
      N ≠ normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      Bornology.IsBounded (x '' Set.Ici (0 : ℝ)) ∧
      BddBelow ((fun t ↦ F (x t)) '' Set.Ici (0 : ℝ)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t)) ∧
      F (x 1) ≠ F (x 0) ∧
      (∃ L : ℝ, Filter.Tendsto (fun t ↦ F (x t)) Filter.atTop (𝓝 L)) ∧
      MeasureTheory.IntegrableOn (fun s ↦ N (gradient F (x s)) ^ 2)
        (Set.Ici (0 : ℝ)) MeasureTheory.volume ∧
      Filter.limsup (fun t ↦ (N (gradient F (x t)) : EReal)) Filter.atTop = 0) := by
  dsimp only
  let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun v ↦ (1 / 2 : ℝ) * (v 0 ^ 2 + 2 * v 1 ^ 2)
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let x : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![Real.exp (-t), Real.exp (-2 * t)]
  let N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) :=
    weightedL1Norm 1 2 zero_le_one zero_le_two
  have hx_eq : x = fun t ↦ Real.exp (-t) • e₀ + Real.exp (-2 * t) • e₁ := by
    ext t i
    fin_cases i <;> simp [x, e₀, e₁]
  have hF : ContDiff ℝ 1 F := anisotropicQuad_contDiff
  have hx_cd_all : ContDiff ℝ 1 x := by
    rw [hx_eq]
    have h0 : ContDiff ℝ 1 (fun t : ℝ ↦ Real.exp (-t)) :=
      (Real.contDiff_exp.comp contDiff_id.neg).of_le le_top
    have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ Real.exp (-2 * t)) :=
      (Real.contDiff_exp.comp (contDiff_id.const_smul (-2 : ℝ))).of_le le_top
    exact (h0.smul contDiff_const).add (h1.smul contDiff_const)
  have hx : ContDiffOn ℝ 1 x (Set.Ici (0 : ℝ)) := hx_cd_all.contDiffOn
  have hN : N.IsDefinite := isDefinite_weightedL1Norm zero_lt_one zero_lt_two
  have hN_ne : N ≠ normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) := by
    intro heq
    have hval := congrArg (fun S : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) ↦ S e₁) heq
    have hNe₁ : N e₁ = 2 := by simp [N, e₁]
    have hnorme₁ : normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) e₁ = 1 := by
      rw [coe_normSeminorm]
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, euclideanFin2_norm_sq]
      simp [e₁]
    linarith
  have hx_bdd : Bornology.IsBounded (x '' Set.Ici (0 : ℝ)) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))).mpr ⟨2, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ici.mp ht])
    have h1_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ici.mp ht])
    have h0_pos : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have h1_pos : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
    have hsq : ‖x t‖ ^ 2 ≤ 2 ^ 2 := by
      rw [euclideanFin2_norm_sq]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have hinf : BddBelow ((fun t ↦ F (x t)) '' Set.Ici (0 : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    dsimp [F]
    positivity
  have hode : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = -gradient F (x t) := by
    intro t ht
    have hd0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      have h := (hasDerivAt_id t).neg.exp
      simpa using h
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      have h := ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
      refine h.congr_deriv ?_
      dsimp
      ring
    have hdx : HasDerivAt x
        ((-Real.exp (-t)) • e₀ + (-2 * Real.exp (-2 * t)) • e₁) t := by
      rw [hx_eq]
      exact (hd0.smul_const e₀).add (hd1.smul_const e₁)
    rw [hdx.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici (0 : ℝ)) t ht),
      anisotropicQuad_gradient]
    ext i
    fin_cases i <;> simp [x, e₀, e₁]
  have hneq : F (x 1) ≠ F (x 0) := by
    have hF0 : F (x 0) = 3 / 2 := by
      simp only [F, x, Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, mul_zero,
        Real.exp_zero]
      norm_num
    have hexp1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hexp2 : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hF1 : F (x 1) < 3 / 2 := by
      have hF1_eq : F (x 1) = (1 / 2 : ℝ) * (Real.exp (-1) ^ 2 + 2 * Real.exp (-2) ^ 2) := by
        simp only [F, x, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      have hsq1 : Real.exp (-1 : ℝ) ^ 2 < 1 := by nlinarith [Real.exp_pos (-1 : ℝ)]
      have hsq2 : Real.exp (-2 : ℝ) ^ 2 < 1 := by nlinarith [Real.exp_pos (-2 : ℝ)]
      linarith
    linarith
  obtain ⟨htend, hint⟩ := gradientFlow_converges hx hF hN hinf hode
  obtain ⟨_, hsup⟩ := gradientFlow_bounded_converges hF hx hx_bdd hN hode
  exact ⟨hF, hx, hN, hN_ne, hx_bdd, hinf, hode, hneq, htend, hint, hsup⟩

end GradientFlowWitness

section GradientDescentQuadraticWitness

/-- Non-degenerate `d = 2`, `α = 1` joint-satisfiability witness for the discrete gradient descent
convergence theorems: `F(v) = (1 / 2) * (v 0 ^ 2 + 2 * v 1 ^ 2)` with `c = 2`, `α = 1`,
`N = weightedL1Norm 1 2`, `C = Metric.closedBall 0 1`, `γ n = 1 / (n + 2)`, and
`x₀ = (1 / 2, 1 / 2)`. -/
theorem gradientDescent_quadratic_ell1_witness :
    (let c : ℝ := 2
    let α : ℝ := 1
    let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun v ↦ (1 / 2 : ℝ) * (v 0 ^ 2 + 2 * v 1 ^ 2)
    let N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) :=
      weightedL1Norm 1 2 zero_le_one zero_le_two
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let γ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      Nat.rec (WithLp.toLp 2 ![1 / 2, 1 / 2]) (fun n prev ↦ prev - γ n • gradient F prev)
    0 < c ∧
      α ∈ Set.Ioc (0 : ℝ) 1 ∧
      ContDiff ℝ 1 F ∧
      N.IsDefinite ∧
      Bornology.IsBounded C ∧
      Convex ℝ C ∧
      (∀ n : ℕ, 0 < γ n) ∧
      Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0 ∧
      (∀ u ∈ C, ∀ v ∈ C, (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α)) ∧
      Summable (fun n ↦
        Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α) ∧
      (∀ n : ℕ, x n ∈ C) ∧
      BddBelow (Set.range (fun n ↦ F (x n))) ∧
      (∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n)) ∧
      ¬ Summable γ ∧
      x 1 ≠ x 0 ∧
      (∃ L : ℝ, Filter.Tendsto (fun n ↦ F (x n)) Filter.atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * N (gradient F (x n)) ^ 2) ∧
      Filter.limsup (fun n ↦ (N (gradient F (x n)) : EReal)) Filter.atTop = 0) := by
  dsimp only
  let c : ℝ := 2
  let α : ℝ := 1
  let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun v ↦ (1 / 2 : ℝ) * (v 0 ^ 2 + 2 * v 1 ^ 2)
  let N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) :=
    weightedL1Norm 1 2 zero_le_one zero_le_two
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let γ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (WithLp.toLp 2 ![1 / 2, 1 / 2]) (fun n prev ↦ prev - γ n • gradient F prev)
  have hc : 0 < c := by norm_num [c]
  have hα : α ∈ Set.Ioc (0 : ℝ) 1 := by simp [α]
  have hF : ContDiff ℝ 1 F := anisotropicQuad_contDiff
  have hN : N.IsDefinite := isDefinite_weightedL1Norm zero_lt_one zero_lt_two
  have hC_bdd : Bornology.IsBounded C := Metric.isBounded_closedBall
  have hC_conv : Convex ℝ C := convex_closedBall 0 1
  have hγ_pos : ∀ n : ℕ, 0 < γ n := harmonicStep_pos
  have hγ_limsup : Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0 := harmonicStep_limsup
  have hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α) := by
    intro u _ v _
    have hdu : fderiv ℝ F u =
        u 0 • EuclideanSpace.proj (𝕜 := ℝ) 0 + (2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) 1 :=
      (anisotropicQuad_hasFDerivAt u).fderiv
    have hdv : fderiv ℝ F v =
        v 0 • EuclideanSpace.proj (𝕜 := ℝ) 0 + (2 * v 1) • EuclideanSpace.proj (𝕜 := ℝ) 1 :=
      (anisotropicQuad_hasFDerivAt v).fderiv
    rw [sub_apply, hdu, hdv]
    simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, PiLp.sub_apply]
    have hlhs : u 0 * (u 0 - v 0) + 2 * u 1 * (u 1 - v 1) -
        (v 0 * (u 0 - v 0) + 2 * v 1 * (u 1 - v 1)) =
        (u 0 - v 0) ^ 2 + 2 * (u 1 - v 1) ^ 2 := by ring
    rw [hlhs, weightedL1Norm_apply, show (1 + α : ℝ) = 2 by norm_num [α], Real.rpow_two]
    simp only [PiLp.sub_apply]
    have ha0 : (u 0 - v 0) ^ 2 = |u 0 - v 0| ^ 2 := (sq_abs _).symm
    have ha1 : (u 1 - v 1) ^ 2 = |u 1 - v 1| ^ 2 := (sq_abs _).symm
    have hcross : 0 ≤ 4 * |u 0 - v 0| * |u 1 - v 1| := by positivity
    rw [ha0, ha1]
    nlinarith [sq_nonneg |u 1 - v 1|]
  have hγ_sum : Summable (fun n ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α) := by
    rw [summable_indicator_Ioo_iff hα]
    intro hlt
    exfalso
    linarith [show α = 1 from rfl]
  have hx_gd : ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n) := fun _ ↦ rfl
  have hx_bounds : ∀ n : ℕ,
      0 ≤ x n 0 ∧ x n 0 ≤ 1 / 2 ∧ 0 ≤ x n 1 ∧ x n 1 ≤ 1 / 2 := by
    intro n
    induction n with
    | zero => norm_num [x]
    | succ n ih =>
      rw [hx_gd n, anisotropicQuad_gradient]
      have hγ_le : γ n ≤ 1 / 2 := harmonicStep_le_half n
      have hγ_p : 0 < γ n := hγ_pos n
      have hc0 : x n 0 - γ n * x n 0 = (1 - γ n) * x n 0 := by ring
      have hc1 : x n 1 - γ n * (2 * x n 1) = (1 - 2 * γ n) * x n 1 := by ring
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, hc0, hc1]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  have hx_mem : ∀ n : ℕ, x n ∈ C := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨h0l, h0u, h1l, h1u⟩ := hx_bounds n
    have hsq : ‖x n‖ ^ 2 ≤ 1 ^ 2 := by
      rw [euclideanFin2_norm_sq]
      nlinarith
    exact le_of_sq_le_sq hsq zero_le_one
  have hF_bdd : BddBelow (Set.range (fun n ↦ F (x n))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [F]
    positivity
  have hγ_div : ¬ Summable γ := harmonicStep_not_summable
  have hx_neq : x 1 ≠ x 0 := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have hx1 : x 1 0 = 1 / 4 := by
      have hstep0 := hx_gd 0
      simp only [Nat.reduceAdd] at hstep0
      rw [hstep0, anisotropicQuad_gradient]
      simp [x, γ]
      norm_num
    have hx0 : x 0 0 = 1 / 2 := by simp [x]
    linarith
  obtain ⟨htend, hsum⟩ := gradientDescent_converges hc hα hF hN hγ_pos hγ_limsup hC_conv
    hF_holder hγ_sum hx_mem hF_bdd hx_gd
  obtain ⟨_, _, hsup⟩ := gradientDescent_bounded_converges hc hα hF hN hC_bdd hC_conv hγ_pos
    hγ_limsup hF_holder hγ_sum hx_mem hx_gd
  exact ⟨hc, hα, hF, hN, hC_bdd, hC_conv, hγ_pos, hγ_limsup, hF_holder, hγ_sum, hx_mem,
    hF_bdd, hx_gd, hγ_div, hx_neq, htend, hsum, hsup hγ_div⟩

end GradientDescentQuadraticWitness

section FractionalHolderWitness

private lemma abs_sqrt_sub_sqrt_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  refine Real.abs_le_sqrt ?_
  have hsq : (Real.sqrt x - Real.sqrt y) ^ 2 = x - 2 * (Real.sqrt x * Real.sqrt y) + y := by
    rw [sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    ring
  rw [hsq]
  rcases le_total x y with hxy | hyx
  · have hmul : x ≤ Real.sqrt x * Real.sqrt y := by
      have hle : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
      calc x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
        _ ≤ Real.sqrt x * Real.sqrt y := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
    have habs : |x - y| = y - x := (abs_of_nonpos (sub_nonpos.mpr hxy)).trans (by ring)
    linarith
  · have hmul : y ≤ Real.sqrt x * Real.sqrt y := by
      have hle : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hyx
      calc y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt hy).symm
        _ ≤ Real.sqrt x * Real.sqrt y := mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
    have habs : |x - y| = x - y := abs_of_nonneg (sub_nonneg.mpr hyx)
    linarith

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) :
    |max (0 : ℝ) a - max 0 b| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_left ha, max_eq_left hb]
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
    exact le_trans (by linarith) (neg_le_abs (a - b))
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
    exact le_trans (by linarith) (le_abs_self (a - b))
  · simp [max_eq_right ha, max_eq_right hb]

private lemma fracPower_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * (max 0 s) ^ (3 / 2 : ℝ))
      (Real.sqrt (max 0 t)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ (2 / 3 : ℝ) * (max 0 s) ^ (3 / 2 : ℝ)) =ᶠ[𝓝 t]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [max_eq_left (Set.mem_Iio.mp hs).le]
    have hconst : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (Real.sqrt (max 0 t)) t := by
      rw [max_eq_left ht.le, Real.sqrt_zero]
      exact hasDerivAt_const t 0
    exact hconst.congr_of_eventuallyEq hev
  · rw [max_eq_left le_rfl, Real.sqrt_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' (a := fun s : ℝ ↦ Real.sqrt |s|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
      rw [zero_add]
      rcases le_or_gt s 0 with hs_le | hs_gt
      · simp [max_eq_left hs_le]
      · have hrpow : s ^ (3 / 2 : ℝ) = s * Real.sqrt s := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs_gt, Real.rpow_one,
            ← Real.sqrt_eq_rpow]
        rw [max_eq_right hs_gt.le, max_eq_left le_rfl]
        simp only [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero, sub_zero,
          smul_eq_mul, hrpow, Real.norm_eq_abs]
        have hcalc : s⁻¹ * ((2 / 3 : ℝ) * (s * Real.sqrt s)) = (2 / 3 : ℝ) * Real.sqrt s := by
          field_simp [hs_gt.ne']
        rw [hcalc, abs_of_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)),
          abs_of_pos hs_gt]
        linarith [Real.sqrt_nonneg s]
    · have hcont : Continuous (fun s : ℝ ↦ Real.sqrt |s|) :=
        Real.continuous_sqrt.comp continuous_abs
      have h0 : Real.sqrt |(0 : ℝ)| = 0 := by simp
      simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · have hev : (fun s : ℝ ↦ (2 / 3 : ℝ) * (max 0 s) ^ (3 / 2 : ℝ)) =ᶠ[𝓝 t]
        fun s ↦ (2 / 3 : ℝ) * s ^ (3 / 2 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [max_eq_right (Set.mem_Ioi.mp hs).le]
    have hpow := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl ht.ne')).const_mul
      (2 / 3 : ℝ)
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [max_eq_right ht.le, Real.sqrt_eq_rpow]
    norm_num
    ring

private lemma fracObj_contDiff :
    ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin 2) ↦
      (2 / 3 : ℝ) * (max 0 (v 0)) ^ (3 / 2 : ℝ) + (1 / 2 : ℝ) * v 1 ^ 2) := by
  let φ : ℝ → ℝ := fun s ↦ (2 / 3 : ℝ) * (max 0 s) ^ (3 / 2 : ℝ)
  have hφ : ContDiff ℝ 1 φ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (fracPower_hasDerivAt t).differentiableAt, ?_⟩
    have hd : deriv φ = fun t ↦ Real.sqrt (max 0 t) :=
      funext fun t ↦ (fracPower_hasDerivAt t).deriv
    rw [hd]
    exact Real.continuous_sqrt.comp (continuous_const.max continuous_id)
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have h0 : ContDiff ℝ 1 (fun v ↦ φ (L₀ v)) := hφ.comp (L₀.contDiff.of_le le_top)
  have h1 : ContDiff ℝ 1 (fun v ↦ (1 / 2 : ℝ) * L₁ v ^ 2) :=
    contDiff_const.mul ((L₁.contDiff.pow 2).of_le le_top)
  exact h0.add h1

private lemma fracObj_hasFDerivAt (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (2 / 3 : ℝ) * (max 0 (u 0)) ^ (3 / 2 : ℝ) + (1 / 2 : ℝ) * u 1 ^ 2)
      (Real.sqrt (max 0 (v 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        v 1 • EuclideanSpace.proj (𝕜 := ℝ) 1) v := by
  let φ : ℝ → ℝ := fun s ↦ (2 / 3 : ℝ) * (max 0 s) ^ (3 / 2 : ℝ)
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have h0 : HasFDerivAt (fun u ↦ (2 / 3 : ℝ) * (max 0 (L₀ u)) ^ (3 / 2 : ℝ))
      (Real.sqrt (max 0 (v 0)) • L₀) v := by
    change HasFDerivAt (φ ∘ L₀) (Real.sqrt (max 0 (v 0)) • L₀) v
    exact (fracPower_hasDerivAt (v 0)).comp_hasFDerivAt v L₀.hasFDerivAt
  have h1 : HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * L₁ u ^ 2) (v 1 • L₁) v := by
    have hp := ((L₁.hasFDerivAt (x := v)).pow 2).const_mul (1 / 2 : ℝ)
    refine hp.congr_fderiv ?_
    ext h
    simp only [smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, L₁]
    ring
  exact h0.add h1

private lemma fracObj_gradient (v : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (2 / 3 : ℝ) * (max 0 (u 0)) ^ (3 / 2 : ℝ) + (1 / 2 : ℝ) * u 1 ^ 2) v =
      WithLp.toLp 2 ![Real.sqrt (max 0 (v 0)), v 1] := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (fracObj_hasFDerivAt v).congr_fderiv ?_
  ext h
  rw [InnerProductSpace.toDual_apply_apply, euclideanFin2_inner]
  simp [add_apply, smul_apply, smul_eq_mul]

/-- Non-degenerate `d = 2`, `α = 1 / 2 ∈ (0, 1)` joint-satisfiability witness for discrete gradient
descent with a non-quadratic `(1 + 1 / 2)`-Hölder potential:
`F(v) = (2 / 3) * (max 0 (v 0)) ^ (3 / 2) + (1 / 2) * v 1 ^ 2`, `c = 3`, `α = 1 / 2`,
`N = normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))`, `C = Metric.closedBall 0 1`, `γ n = 1 / (n + 2)`,
and `x₀ = (1 / 4, 1 / 4)`. -/
theorem gradientDescent_fractional_holder_witness :
    (let c : ℝ := 3
    let α : ℝ := 1 / 2
    let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun v ↦ (2 / 3 : ℝ) * (max 0 (v 0)) ^ (3 / 2 : ℝ) + (1 / 2 : ℝ) * v 1 ^ 2
    let N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) :=
      normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let γ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      Nat.rec (WithLp.toLp 2 ![1 / 4, 1 / 4]) (fun n prev ↦ prev - γ n • gradient F prev)
    0 < c ∧
      α ∈ Set.Ioc (0 : ℝ) 1 ∧
      ContDiff ℝ 1 F ∧
      N.IsDefinite ∧
      Bornology.IsBounded C ∧
      Convex ℝ C ∧
      (∀ n : ℕ, 0 < γ n) ∧
      Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0 ∧
      (∀ u ∈ C, ∀ v ∈ C, (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α)) ∧
      Summable (fun n ↦ γ n ^ ((1 + α) / (1 - α))) ∧
      Summable (fun n ↦
        Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α) ∧
      (∀ n : ℕ, x n ∈ C) ∧
      BddBelow (Set.range (fun n ↦ F (x n))) ∧
      (∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n)) ∧
      ¬ Summable γ ∧
      x 1 ≠ x 0 ∧
      (∃ L : ℝ, Filter.Tendsto (fun n ↦ F (x n)) Filter.atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * N (gradient F (x n)) ^ 2) ∧
      Filter.limsup (fun n ↦ (N (gradient F (x n)) : EReal)) Filter.atTop = 0) := by
  dsimp only
  let c : ℝ := 3
  let α : ℝ := 1 / 2
  let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun v ↦ (2 / 3 : ℝ) * (max 0 (v 0)) ^ (3 / 2 : ℝ) + (1 / 2 : ℝ) * v 1 ^ 2
  let N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) :=
    normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let γ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (WithLp.toLp 2 ![1 / 4, 1 / 4]) (fun n prev ↦ prev - γ n • gradient F prev)
  have hc : 0 < c := by norm_num [c]
  have hα : α ∈ Set.Ioc (0 : ℝ) 1 := by norm_num [α]
  have hF : ContDiff ℝ 1 F := fracObj_contDiff
  have hN : N.IsDefinite := Seminorm.isDefinite_normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
  have hC_bdd : Bornology.IsBounded C := Metric.isBounded_closedBall
  have hC_conv : Convex ℝ C := convex_closedBall 0 1
  have hγ_pos : ∀ n : ℕ, 0 < γ n := harmonicStep_pos
  have hγ_limsup : Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0 := harmonicStep_limsup
  have hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α) := by
    intro u hu v hv
    have hdu : fderiv ℝ F u =
        Real.sqrt (max 0 (u 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          u 1 • EuclideanSpace.proj (𝕜 := ℝ) 1 :=
      (fracObj_hasFDerivAt u).fderiv
    have hdv : fderiv ℝ F v =
        Real.sqrt (max 0 (v 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          v 1 • EuclideanSpace.proj (𝕜 := ℝ) 1 :=
      (fracObj_hasFDerivAt v).fderiv
    rw [sub_apply, hdu, hdv]
    simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, PiLp.sub_apply, N,
      coe_normSeminorm]
    have hlhs : Real.sqrt (max 0 (u 0)) * (u 0 - v 0) + u 1 * (u 1 - v 1) -
        (Real.sqrt (max 0 (v 0)) * (u 0 - v 0) + v 1 * (u 1 - v 1)) =
        (Real.sqrt (max 0 (u 0)) - Real.sqrt (max 0 (v 0))) * (u 0 - v 0) +
          (u 1 - v 1) ^ 2 := by ring
    rw [hlhs]
    have h0_le : |u 0 - v 0| ≤ ‖u - v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0
    have h1_le : |u 1 - v 1| ≤ ‖u - v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 1
    have hrpow_split : Real.sqrt ‖u - v‖ * ‖u - v‖ = ‖u - v‖ ^ (1 + α) := by
      rw [Real.sqrt_eq_rpow, add_comm,
        Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num [α]) (by norm_num),
        Real.rpow_one]
    have hterm1 : (Real.sqrt (max 0 (u 0)) - Real.sqrt (max 0 (v 0))) * (u 0 - v 0) ≤
        ‖u - v‖ ^ (1 + α) := by
      have h1 : (Real.sqrt (max 0 (u 0)) - Real.sqrt (max 0 (v 0))) * (u 0 - v 0) ≤
          |Real.sqrt (max 0 (u 0)) - Real.sqrt (max 0 (v 0))| * |u 0 - v 0| := by
        simpa [abs_mul] using le_abs_self
          ((Real.sqrt (max 0 (u 0)) - Real.sqrt (max 0 (v 0))) * (u 0 - v 0))
      have h2 : |Real.sqrt (max 0 (u 0)) - Real.sqrt (max 0 (v 0))| ≤ Real.sqrt |u 0 - v 0| :=
        (abs_sqrt_sub_sqrt_le (le_max_left 0 _) (le_max_left 0 _)).trans
          (Real.sqrt_le_sqrt (abs_max_zero_sub_max_zero_le (u 0) (v 0)))
      have h3 : |Real.sqrt (max 0 (u 0)) - Real.sqrt (max 0 (v 0))| * |u 0 - v 0| ≤
          Real.sqrt ‖u - v‖ * ‖u - v‖ :=
        mul_le_mul (h2.trans (Real.sqrt_le_sqrt h0_le)) h0_le (abs_nonneg _) (Real.sqrt_nonneg _)
      exact (h1.trans h3).trans_eq hrpow_split
    have hnorm_le2 : ‖u - v‖ ≤ 4 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hu hv
      linarith [norm_sub_le u v]
    have hsqrt_le2 : Real.sqrt ‖u - v‖ ≤ 2 := by
      have h := Real.sqrt_le_sqrt hnorm_le2
      rwa [show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h
    have hterm2 : (u 1 - v 1) ^ 2 ≤ 2 * ‖u - v‖ ^ (1 + α) := by
      have hsq : (u 1 - v 1) ^ 2 ≤ ‖u - v‖ ^ 2 := by
        rw [← sq_abs (u 1 - v 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1_le 2
      have hmul : ‖u - v‖ ^ 2 = Real.sqrt ‖u - v‖ * ‖u - v‖ ^ (1 + α) := by
        rw [← hrpow_split, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _), sq]
      calc (u 1 - v 1) ^ 2 ≤ ‖u - v‖ ^ 2 := hsq
        _ = Real.sqrt ‖u - v‖ * ‖u - v‖ ^ (1 + α) := hmul
        _ ≤ 2 * ‖u - v‖ ^ (1 + α) :=
          mul_le_mul_of_nonneg_right hsqrt_le2 (Real.rpow_nonneg (norm_nonneg _) _)
    linarith
  have hγ_pow_sum : Summable (fun n ↦ γ n ^ ((1 + α) / (1 - α))) := by
    have hexp : (1 + α) / (1 - α) = ((3 : ℕ) : ℝ) := by norm_num [α]
    have hbase : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (3 : ℕ)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hshift : Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ) ^ (3 : ℕ)) :=
      (summable_nat_add_iff 2).mpr hbase
    refine hshift.congr fun n ↦ ?_
    rw [hexp, Real.rpow_natCast, one_div_pow]
    simp only [Nat.cast_add, Nat.cast_ofNat]
  have hγ_sum : Summable (fun n ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α) :=
    (summable_indicator_Ioo_iff hα).mpr fun _ ↦ hγ_pow_sum
  have hx_gd : ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n) := fun _ ↦ rfl
  have hx_bounds : ∀ n : ℕ,
      -(1 / 16 : ℝ) ≤ x n 0 ∧ x n 0 ≤ 1 / 4 ∧ 0 ≤ x n 1 ∧ x n 1 ≤ 1 / 4 := by
    intro n
    induction n with
    | zero => norm_num [x]
    | succ n ih =>
      rw [hx_gd n, fracObj_gradient]
      have hγ_le : γ n ≤ 1 / 2 := harmonicStep_le_half n
      have hγ_p : 0 < γ n := hγ_pos n
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hc0_lo : -(1 / 16 : ℝ) ≤ x n 0 - γ n * Real.sqrt (max 0 (x n 0)) := by
        rcases le_or_gt (x n 0) 0 with hle0 | hgt0
        · rw [max_eq_left hle0, Real.sqrt_zero, mul_zero, sub_zero]
          exact ih.1
        · rw [max_eq_right hgt0.le]
          have hsq_s : Real.sqrt (x n 0) ^ 2 = x n 0 := Real.sq_sqrt hgt0.le
          have hcomp : x n 0 - γ n * Real.sqrt (x n 0) =
              (Real.sqrt (x n 0) - γ n / 2) ^ 2 - γ n ^ 2 / 4 := by
            nlinarith
          rw [hcomp]
          have hγ_sq : γ n ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hγ_p.le hγ_le 2
          nlinarith [sq_nonneg (Real.sqrt (x n 0) - γ n / 2)]
      have hc0_hi : x n 0 - γ n * Real.sqrt (max 0 (x n 0)) ≤ 1 / 4 := by
        have hnn : 0 ≤ γ n * Real.sqrt (max 0 (x n 0)) :=
          mul_nonneg hγ_p.le (Real.sqrt_nonneg _)
        linarith [ih.2.1]
      have hc1_lo : 0 ≤ x n 1 - γ n * x n 1 := by
        rw [show x n 1 - γ n * x n 1 = (1 - γ n) * x n 1 by ring]
        nlinarith [ih.2.2.1]
      have hc1_hi : x n 1 - γ n * x n 1 ≤ 1 / 4 := by
        rw [show x n 1 - γ n * x n 1 = (1 - γ n) * x n 1 by ring]
        nlinarith [ih.2.2.1, ih.2.2.2]
      exact ⟨hc0_lo, hc0_hi, hc1_lo, hc1_hi⟩
  have hx_mem : ∀ n : ℕ, x n ∈ C := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨h0l, h0u, h1l, h1u⟩ := hx_bounds n
    have hsq0 : x n 0 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
    have hsq1 : x n 1 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
    have hsq : ‖x n‖ ^ 2 ≤ 1 ^ 2 := by
      rw [euclideanFin2_norm_sq]
      linarith
    exact le_of_sq_le_sq hsq zero_le_one
  have hF_bdd : BddBelow (Set.range (fun n ↦ F (x n))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [F]
    exact add_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_max_left 0 _) _))
      (mul_nonneg (by norm_num) (sq_nonneg _))
  have hγ_div : ¬ Summable γ := harmonicStep_not_summable
  have hx_neq : x 1 ≠ x 0 := by
    intro heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    have hx1 : x 1 1 = 1 / 8 := by
      have hstep0 := hx_gd 0
      simp only [Nat.reduceAdd] at hstep0
      rw [hstep0, fracObj_gradient]
      simp [x, γ]
      norm_num
    have hx0 : x 0 1 = 1 / 4 := by simp [x]
    linarith
  obtain ⟨htend, hsum⟩ := gradientDescent_converges hc hα hF hN hγ_pos hγ_limsup hC_conv
    hF_holder hγ_sum hx_mem hF_bdd hx_gd
  obtain ⟨_, _, hsup⟩ := gradientDescent_bounded_converges hc hα hF hN hC_bdd hC_conv hγ_pos
    hγ_limsup hF_holder hγ_sum hx_mem hx_gd
  exact ⟨hc, hα, hF, hN, hC_bdd, hC_conv, hγ_pos, hγ_limsup, hF_holder, hγ_pow_sum, hγ_sum,
    hx_mem, hF_bdd, hx_gd, hγ_div, hx_neq, htend, hsum, hsup hγ_div⟩

end FractionalHolderWitness

section SharpnessCounterexample

private lemma one_sub_sum_le_prod_one_sub {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (ha1 : ∀ k, a k ≤ 1) (n : ℕ) :
    1 - ∑ k ∈ Finset.range n, a k ≤ ∏ k ∈ Finset.range n, (1 - a k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ k ∈ Finset.range n, a k := Finset.sum_nonneg fun k _ ↦ ha0 k
    have hmul : (1 - ∑ k ∈ Finset.range n, a k) * (1 - a n) ≤
        (∏ k ∈ Finset.range n, (1 - a k)) * (1 - a n) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (ha1 n))
    have hdiff : 1 - (∑ k ∈ Finset.range n, a k + a n) ≤
        (1 - ∑ k ∈ Finset.range n, a k) * (1 - a n) := by
      nlinarith [ha0 n]
    exact hdiff.trans hmul

private lemma geom_half_shift_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 2) = 1 / 2 - (1 / 2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Sharpness counterexample showing that the divergence assumption `¬ Summable γ` cannot be
omitted from the bounded gradient-vanishing theorem: for `F(v) = (1 / 2) * ‖v‖ ^ 2` on
`EuclideanSpace ℝ (Fin 2)` with `c = 1`, `α = 1`, `N = normSeminorm ℝ _`,
`C = Metric.closedBall 0 1`, `γ n = (1 / 2) ^ (n + 2)`, and `x₀ = (1, 0)`, all hypotheses of the
bounded convergence theorem hold except `¬ Summable γ`, yet `‖gradient F (x n)‖` fails to
converge to `0`. -/
theorem gradientDescent_not_tendsto_zero_of_summable_gamma :
    (let c : ℝ := 1
    let α : ℝ := 1
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2
    let N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) :=
      normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let γ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 2)
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      Nat.rec (WithLp.toLp 2 ![1, 0]) (fun n prev ↦ prev - γ n • gradient F prev)
    0 < c ∧
      α ∈ Set.Ioc (0 : ℝ) 1 ∧
      ContDiff ℝ 1 F ∧
      N.IsDefinite ∧
      Bornology.IsBounded C ∧
      Convex ℝ C ∧
      (∀ n : ℕ, 0 < γ n) ∧
      Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0 ∧
      (∀ u ∈ C, ∀ v ∈ C, (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α)) ∧
      Summable (fun n ↦
        Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α) ∧
      (∀ n : ℕ, x n ∈ C) ∧
      (∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n)) ∧
      Summable γ ∧
      (∃ L : ℝ, Filter.Tendsto (fun n ↦ F (x n)) Filter.atTop (𝓝 L)) ∧
      Summable (fun n ↦ γ n * N (gradient F (x n)) ^ 2) ∧
      ¬ Filter.Tendsto (fun n ↦ ‖gradient F (x n)‖) Filter.atTop (𝓝 0) ∧
      Filter.limsup (fun n ↦ (N (gradient F (x n)) : EReal)) Filter.atTop ≠ 0) := by
  dsimp only
  let c : ℝ := 1
  let α : ℝ := 1
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2
  let N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) :=
    normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let γ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 2)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec x₀ (fun n prev ↦ prev - γ n • gradient F prev)
  have hc : 0 < c := one_pos
  have hα : α ∈ Set.Ioc (0 : ℝ) 1 := by simp [α]
  have hF : ContDiff ℝ 1 F :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).of_le le_top
  have hN : N.IsDefinite := Seminorm.isDefinite_normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
  have hC_bdd : Bornology.IsBounded C := Metric.isBounded_closedBall
  have hC_conv : Convex ℝ C := convex_closedBall 0 1
  have hγ_pos : ∀ n : ℕ, 0 < γ n := fun n ↦ by positivity
  have hγ_tendsto : Filter.Tendsto γ Filter.atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact (tendsto_add_atTop_iff_nat 2).mpr h
  have hγ_limsup : Filter.limsup (fun n ↦ (γ n : EReal)) Filter.atTop = 0 :=
    (ereal_limsup_eq_zero_iff_tendsto_zero
      (Eventually.of_forall fun n ↦ (hγ_pos n).le)).mpr hγ_tendsto
  have hF_deriv : ∀ v : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt F (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v) v := by
    intro v
    have hsq := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (1 / 2 : ℝ)
    refine hsq.congr_fderiv ?_
    ext h
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply]
    ring
  have hF_grad : ∀ v : EuclideanSpace ℝ (Fin 2), gradient F v = v := fun v ↦ by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hF_deriv v
  have hF_holder : ∀ u ∈ C, ∀ v ∈ C,
      (fderiv ℝ F u - fderiv ℝ F v) (u - v) ≤ c * N (u - v) ^ (1 + α) := by
    intro u _ v _
    rw [(hF_deriv u).fderiv, (hF_deriv v).fderiv, sub_apply,
      InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      ← inner_sub_left, real_inner_self_eq_norm_sq]
    simp [c, α, N, coe_normSeminorm, show (1 + (1 : ℝ)) = 2 by norm_num]
  have hγ_sum : Summable (fun n ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α) := by
    rw [summable_indicator_Ioo_iff hα]
    intro hlt
    exfalso
    linarith [show α = 1 from rfl]
  have hx_gd : ∀ n : ℕ, x (n + 1) = x n - γ n • gradient F (x n) := fun _ ↦ rfl
  let p : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.range n, (1 - γ k)
  have hx_formula : ∀ n : ℕ, x n = p n • x₀ := by
    intro n
    induction n with
    | zero => simp [x, p]
    | succ n ih =>
      rw [hx_gd n, hF_grad, ih, ← mul_smul, ← sub_smul]
      congr 1
      simp only [p, Finset.prod_range_succ]
      ring
  have hγ_le1 : ∀ k : ℕ, γ k ≤ 1 := fun k ↦ by
    have h : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 0 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    simpa [γ] using h
  have hp_le1 : ∀ n : ℕ, p n ≤ 1 := fun n ↦
    Finset.prod_le_one₀ (fun k _ ↦ sub_nonneg.mpr (hγ_le1 k)) fun k _ ↦ by
      linarith [(hγ_pos k).le]
  have hp_ge_half : ∀ n : ℕ, 1 / 2 ≤ p n := by
    intro n
    have hprod := one_sub_sum_le_prod_one_sub (fun k ↦ (hγ_pos k).le) hγ_le1 n
    have hsum : ∑ k ∈ Finset.range n, γ k ≤ 1 / 2 := by
      rw [show (∑ k ∈ Finset.range n, γ k) = 1 / 2 - (1 / 2 : ℝ) ^ (n + 1) from
        geom_half_shift_sum n]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]
    linarith
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, euclideanFin2_norm_sq]
    simp [x₀]
  have hx_mem : ∀ n : ℕ, x n ∈ C := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, hx_formula n, norm_smul, hx₀_norm, mul_one,
      Real.norm_of_nonneg (by linarith [hp_ge_half n])]
    exact hp_le1 n
  have hγ_summable : Summable γ :=
    (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨htend_F, hsum_grad, _⟩ := gradientDescent_bounded_converges hc hα hF hN hC_bdd hC_conv
    hγ_pos hγ_limsup hF_holder hγ_sum hx_mem hx_gd
  have hnot_tendsto : ¬ Filter.Tendsto (fun n ↦ ‖gradient F (x n)‖) Filter.atTop (𝓝 0) := by
    intro htend
    have hev := htend (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp hev
    have hnorm_ge : 1 / 2 ≤ ‖gradient F (x n)‖ := by
      rw [hF_grad, hx_formula n, norm_smul, hx₀_norm, mul_one,
        Real.norm_of_nonneg (by linarith [hp_ge_half n])]
      exact hp_ge_half n
    have hlt : ‖gradient F (x n)‖ < 1 / 2 := hn n le_rfl
    linarith
  have hlimsup_ne : Filter.limsup (fun n ↦ (N (gradient F (x n)) : EReal)) Filter.atTop ≠ 0 := by
    change ¬ Filter.limsup (fun n ↦ (N (gradient F (x n)) : EReal)) Filter.atTop = 0
    rw [ereal_limsup_eq_zero_iff_tendsto_zero (Eventually.of_forall fun n ↦ apply_nonneg N _)]
    simpa [N, coe_normSeminorm] using hnot_tendsto
  exact ⟨hc, hα, hF, hN, hC_bdd, hC_conv, hγ_pos, hγ_limsup, hF_holder, hγ_sum, hx_mem, hx_gd,
    hγ_summable, htend_F, hsum_grad, hnot_tendsto, hlimsup_ne⟩

end SharpnessCounterexample

end Papers.arxiv_2306_13086
