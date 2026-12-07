module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Scieur, "Adaptive Quasi-Newton and
   Anderson Acceleration Framework with Explicit Global (Accelerated) Convergence Rates",
   arXiv:2305.19179 (v2), https://arxiv.org/abs/2305.19179. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19179.ConvergenceRates
public import Papers.arxiv_2305_19179.DirectionUpdates
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Global Lower Bounds, Random-Subspace Rates, and Joint Non-Vacuity Witness

Formalization under standard Lean axioms of the stochastic global decrease guarantee, the
random-subspace convex convergence rate, and a concrete joint non-vacuity witness for Damien Scieur,
*Adaptive Quasi-Newton and Anderson Acceleration Framework with Explicit Global (Accelerated)
Convergence Rates* (`arXiv:2305.19179v2`).

## Main declarations

* `global_lower_bound_xplus_stoch`: stochastic global lower bound
  (Proposition 9, `missingproofs.tex:292-347`).
* `randomConvexHessianSup`, `randomConvexTrajectoryConst`, `randomConvexRateConst`,
  `rate_randomconvex_of_recursion`, `rate_randomconvex_sharp`,
  `rate_randomconvex_sharp_of_backtrack`, `rate_randomconvex`, `rate_randomconvex_of_backtrack`:
  expected convex convergence rate over random subspace directions (Theorem 7,
  `ms.tex:430-437`, `missingproofs.tex:981-1047`).
* `witnessObj`, `witnessX₀`, `witnessX`, `witnessY`, `witnessZ`, `witnessAlpha`,
  `stochWitnessX₀`, `stochWitnessX`, `joint_nonvacuity_witness`: concrete 2D quadratic witnesses
  jointly inhabiting the standing assumptions, Type I and Type II backtracking steps, nonconvex,
  star-convex, and non-degenerate random-subspace `Fin 2` convergence rates.

## Source notes

* `ms.tex:431` requires `M_{i+1} ≤ 2L`; `rate_randomconvex_sharp` and `rate_randomconvex` make
  `M (i + 1) ω ≤ 2 * L` explicit, while `rate_randomconvex_sharp_of_backtrack` and
  `rate_randomconvex_of_backtrack` deduce it from `M₀ ≤ 2 * L` (see `Errata.lean` for a
  counterexample when `M₀ ≤ 2 * L` is omitted).
* `ms.tex:436` writes `C_3` with `\max_{i \in [0, t]} ‖∇²f(x_i)‖`; for random trajectories `X i ω`
  `randomConvexTrajectoryConst` takes the trajectory supremum `randomConvexHessianSup f X` over
  `(i, ω) ∈ Fin (t + 1) × (Fin t → Ω)` (matching `\max_{i \in [0, t]} ‖∇²f(x_i)‖` on deterministic
  iterates and bounded above by `‖hessianMatrix f xStar‖ + L * R`).
* `missingproofs.tex:292-298` (Proposition 9) omits the convexity hypothesis used in its proof at
  `missingproofs.tex:338`; `global_lower_bound_xplus_stoch` adds `(hf_conv : ConvexOn ℝ Set.univ f)`
  explicitly (see `ErrataStochastic.lean` for a counterexample without convexity).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_19179

open Matrix InnerProductSpace MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

section StochasticConvexConvergenceRate

private def matApplyLM {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun M := M.toEuclideanLin u
  map_add' M₁ M₂ := by ext i; simp [Matrix.toLpLin_apply]
  map_smul' r M := by ext i; simp [Matrix.toLpLin_apply]

private def matApplyCLM {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ⟨matApplyLM u, LinearMap.continuous_of_finiteDimensional (matApplyLM u)⟩

private def matInnerCLM {d : ℕ} (v u : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := (innerSL ℝ v).comp (matApplyCLM u)

private lemma nonempty_of_prob {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] : Nonempty Ω := by
  by_contra h
  have h1 : (volume : Measure Ω) Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty] at h1
  exact zero_ne_one h1

private lemma half_inner_type1Matrix_sub_hessian_le' {d N : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzHessian L f)
    {y z : Fin N → EuclideanSpace ℝ (Fin d)} (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z))
    {M : ℝ} (hM : 0 ≤ M) (x : EuclideanSpace ℝ (Fin d)) (β : EuclideanSpace ℝ (Fin N)) :
    let D := dirMatrix y z; let G := gradDiffMatrix f y z; let ε := errorVector y z x
    ((1 : ℝ) / 2) * ⟪β, (type1Matrix D G ε M).toEuclideanLin β⟫_ℝ -
        ((1 : ℝ) / 2) *
          ⟪D.toEuclideanLin β, (hessianMatrix f x).toEuclideanLin (D.toEuclideanLin β)⟫_ℝ ≤
      (‖D.toEuclideanLin β‖ ^ 2 / 4) *
        (L * ‖pseudoInvLeft D‖ * ‖ε‖ + M * ‖D‖ * ‖ε‖ * ‖pseudoInvLeft D‖ ^ 2) := by
  intro D G ε
  have hquad := inner_type1Matrix_self D G ε M β
  have hsec := (abs_le.mp
    (abs_inner_hessian_dirMatrix_sub_gradDiffMatrix_le hf y z x (D.toEuclideanLin β) β)).1
  rw [toEuclideanLin_hessianMatrix_mul_sub_gradDiffMatrix, inner_sub_right] at hsec
  have hβ_le := norm_le_opNorm_pseudoInvLeft_mul hD β
  have hsum_le : ∑ i : Fin N, |β i| * ε i ≤ (‖pseudoInvLeft D‖ * ‖D.toEuclideanLin β‖) * ‖ε‖ :=
    (sum_abs_mul_le_norm_mul_norm β ε).trans (mul_le_mul_of_nonneg_right hβ_le (norm_nonneg ε))
  have hterm1 : ⟪D.toEuclideanLin β, G.toEuclideanLin β⟫_ℝ -
        ⟪D.toEuclideanLin β, (hessianMatrix f x).toEuclideanLin (D.toEuclideanLin β)⟫_ℝ ≤
      (L * ‖pseudoInvLeft D‖ * ‖ε‖ / 2) * ‖D.toEuclideanLin β‖ ^ 2 := by
    have hmul1 : (L * ‖D.toEuclideanLin β‖ / 2) * ∑ i : Fin N, |β i| * ε i ≤
        (L * ‖pseudoInvLeft D‖ * ‖ε‖ / 2) * ‖D.toEuclideanLin β‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hsum_le
        (div_nonneg (mul_nonneg hf.nonneg (norm_nonneg _)) zero_le_two)).trans_eq (by ring)
    rw [toEuclideanLin_hessianMatrix_apply]; linarith only [hsec, hmul1]
  have hterm2 : ((1 : ℝ) / 2) * (M * ‖D‖ * ‖ε‖) * ‖β‖ ^ 2 ≤
      ((1 : ℝ) / 2) * (M * ‖D‖ * ‖ε‖ * ‖pseudoInvLeft D‖ ^ 2) * ‖D.toEuclideanLin β‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg β) hβ_le 2)
      (by positivity : 0 ≤ ((1 : ℝ) / 2) * (M * ‖D‖ * ‖ε‖))).trans_eq (by ring)
  rw [hquad]; linarith only [hterm1, hterm2]

private lemma pointwise_proj_model_bound {d N : ℕ} {L M M_bound δ κ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzHessian L f)
    {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    {x x_plus : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hε : ReqBoundedEpsilon (dirMatrix y z) (errorVector y z x) δ)
    (hκ : ReqBoundedCond (dirMatrix y z) κ) (hM_nn : 0 ≤ M) (hM_le : M ≤ M_bound)
    (hacc : BacktrackAccept f y z x M α x_plus) (w : EuclideanSpace ℝ (Fin d)) :
    let P := gramProj (dirMatrix y z)
    f x_plus ≤ f x + ⟪gradient f x, P.toEuclideanLin (w - x)⟫_ℝ +
      ((1 : ℝ) / 2) *
        ⟪P.toEuclideanLin (w - x),
          (hessianMatrix f x).toEuclideanLin (P.toEuclideanLin (w - x))⟫_ℝ +
      ((δ * (L * κ + M_bound * κ ^ 2)) / 4) * ‖P.toEuclideanLin (w - x)‖ ^ 2 +
      (M_bound / 6) * ‖P.toEuclideanLin (w - x)‖ ^ 3 := by
  intro P
  set D := dirMatrix y z; set G := gradDiffMatrix f y z; set ε := errorVector y z x
  obtain ⟨hD, hκ_le⟩ := reqBoundedCond_iff.mp hκ
  obtain ⟨hδ, hε_le⟩ := reqBoundedEpsilon_iff.mp hε
  have hL : 0 ≤ L := hf.nonneg
  have hMb_nn : 0 ≤ M_bound := hM_nn.trans hM_le
  by_cases hD0 : ‖D‖ = 0
  · have hDzero : D = 0 := norm_eq_zero.mp hD0
    have hP0 : P = 0 := by rw [show P = gramProj D from rfl, gramProj_def, hDzero]; simp
    have hT0 : type1Matrix D G ε M = 0 := by rw [type1Matrix_def, hDzero, norm_zero]; simp
    have hmodel0 : type1Model f D G ε M x α = f x := by rw [type1Model_def, hT0, hDzero]; simp
    simp [hP0, hmodel0 ▸ hacc.2.2]
  · have hD_pos : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg D) (Ne.symm hD0)
    set β : EuclideanSpace ℝ (Fin N) := (pseudoInvLeft D).toEuclideanLin (w - x)
    set p : EuclideanSpace ℝ (Fin d) := P.toEuclideanLin (w - x)
    have hDβ : D.toEuclideanLin β = p := by
      rw [toEuclideanLin_mul_apply, ← gramProj_eq_mul_pseudoInvLeft]
    have hmin_β : f x_plus ≤ type1Model f D G ε M x β := hacc.2.2.trans (hacc.2.1 (Set.mem_univ β))
    have hquad_err := half_inner_type1Matrix_sub_hessian_le' hf hD hM_nn x β
    dsimp only at hquad_err
    have hcoeff_le : L * ‖pseudoInvLeft D‖ * ‖ε‖ + M * ‖D‖ * ‖ε‖ * ‖pseudoInvLeft D‖ ^ 2 ≤
        δ * (L * κ + M_bound * κ ^ 2) := by
      have heq_cond : L * ‖pseudoInvLeft D‖ * ‖ε‖ + M * ‖D‖ * ‖ε‖ * ‖pseudoInvLeft D‖ ^ 2 =
          (‖ε‖ / ‖D‖) * (L * condNumber D + M * condNumber D ^ 2) := by
        rw [condNumber_def]; field_simp [hD0]
      have hpoly1 := mul_le_mul_of_nonneg_left hκ_le hL
      have hpoly2 := mul_le_mul hM_le (pow_le_pow_left₀ (condNumber_nonneg D) hκ_le 2)
        (sq_nonneg _) hMb_nn
      have hpoly : L * condNumber D + M * condNumber D ^ 2 ≤ L * κ + M_bound * κ ^ 2 := by
        linarith only [hpoly1, hpoly2]
      have hmul := mul_le_mul ((div_le_iff₀ hD_pos).mpr hε_le) hpoly
        (add_nonneg (mul_nonneg hL (condNumber_nonneg D)) (mul_nonneg hM_nn (sq_nonneg _))) hδ
      linarith only [heq_cond, hmul]
    have hquad_err_κ : ((1 : ℝ) / 2) * ⟪β, (type1Matrix D G ε M).toEuclideanLin β⟫_ℝ -
          ((1 : ℝ) / 2) * ⟪p, (hessianMatrix f x).toEuclideanLin p⟫_ℝ ≤
        ((δ * (L * κ + M_bound * κ ^ 2)) / 4) * ‖p‖ ^ 2 := by
      rw [← hDβ]
      have hmul := mul_le_mul_of_nonneg_left hcoeff_le
        (by positivity : 0 ≤ ‖D.toEuclideanLin β‖ ^ 2 / 4)
      linarith only [hquad_err, hmul]
    have hcube_le : (M / 6) * ‖p‖ ^ 3 ≤ (M_bound / 6) * ‖p‖ ^ 3 := by gcongr
    rw [type1Model_def, hDβ] at hmin_β
    linarith only [hmin_β, hquad_err_κ, hcube_le]

private lemma integrable_proj_quad_terms {Ω : Type*} {d N : ℕ} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {P : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hP : HasRandomProjectorMean Ω d N P)
    (A : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ ⟪(P ω).toEuclideanLin u, A.toEuclideanLin ((P ω).toEuclideanLin u)⟫_ℝ) ∧
      Integrable (fun ω ↦ ‖(P ω).toEuclideanLin u‖ ^ 2) ∧
      Integrable (fun ω ↦ ‖(P ω).toEuclideanLin u‖ ^ 3) := by
  have hΦ_ae : AEStronglyMeasurable (fun ω ↦ (P ω).toEuclideanLin u) volume :=
    (matApplyCLM u).continuous.comp_aestronglyMeasurable hP.1.aestronglyMeasurable
  have hnorm_le : ∀ ω, ‖(P ω).toEuclideanLin u‖ ≤ ‖u‖ := fun ω ↦ by
    have hsq : ‖(P ω).toEuclideanLin u‖ ^ 2 ≤ ‖(P ω).toEuclideanLin u‖ * ‖u‖ := by
      rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, toEuclideanLin_mul_apply,
        (hP.2.1 ω).1.eq, (hP.2.1 ω).2, real_inner_comm]
      exact real_inner_le_norm _ _
    by_cases h0 : ‖(P ω).toEuclideanLin u‖ = 0
    · rw [h0]; exact norm_nonneg u
    · exact le_of_mul_le_mul_left (by simpa [sq] using hsq)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  refine ⟨?_, ?_, ?_⟩
  · refine Integrable.of_bound (continuous_inner.comp_aestronglyMeasurable (hΦ_ae.prodMk
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.comp_aestronglyMeasurable hΦ_ae)))
      (‖A‖ * ‖u‖ ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪(P ω).toEuclideanLin u, A.toEuclideanLin ((P ω).toEuclideanLin u)⟫_ℝ|
        ≤ ‖(P ω).toEuclideanLin u‖ * ‖A.toEuclideanLin ((P ω).toEuclideanLin u)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖(P ω).toEuclideanLin u‖ * (‖A‖ * ‖(P ω).toEuclideanLin u‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A _) (norm_nonneg _)
      _ ≤ ‖u‖ * (‖A‖ * ‖u‖) := by gcongr <;> exact hnorm_le ω
      _ = ‖A‖ * ‖u‖ ^ 2 := by ring
  · refine Integrable.of_bound ((continuous_norm.pow 2).comp_aestronglyMeasurable hΦ_ae)
        (‖u‖ ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_le ω) 2
  · refine Integrable.of_bound ((continuous_norm.pow 3).comp_aestronglyMeasurable hΦ_ae)
        (‖u‖ ^ 3) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_le ω) 3

/-- **Stochastic global lower bound** (Proposition 9,
`missingproofs.tex:292-347`): expectation bound over random subspace projectors satisfying
`HasRandomProjectorMean` when `f` is convex with `L`-Lipschitz Hessian. -/
theorem global_lower_bound_xplus_stoch {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N : ℕ} (hd : 0 < d) (hNd : N ≤ d)
    {L M_bound δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f)
    {y z : Ω → Fin N → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    {x_plus : Ω → EuclideanSpace ℝ (Fin d)} {α : Ω → EuclideanSpace ℝ (Fin N)}
    {M_ω : Ω → ℝ}
    (hmean : HasRandomProjectorMean Ω d N (fun ω ↦ gramProj (dirMatrix (y ω) (z ω))))
    (hε : ∀ ω, ReqBoundedEpsilon (dirMatrix (y ω) (z ω)) (errorVector (y ω) (z ω) x) δ)
    (hκ : ∀ ω, ReqBoundedCond (dirMatrix (y ω) (z ω)) κ)
    (hM_nn : ∀ ω, 0 ≤ M_ω ω) (hM_le : ∀ ω, M_ω ω ≤ M_bound)
    (hacc : ∀ ω, BacktrackAccept f (y ω) (z ω) x (M_ω ω) (α ω) (x_plus ω))
    (hint : Integrable (fun ω ↦ f (x_plus ω))) (w : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, f (x_plus ω) ≤
      (1 - (N : ℝ) / d) * f x + ((N : ℝ) / d) * f w +
        ((N : ℝ) / d) * ((M_bound + L) / 6) * ‖w - x‖ ^ 3 +
        ((N : ℝ) / d) * (‖w - x‖ ^ 2 / 2) *
          (δ * ((L * κ + M_bound * κ ^ 2) / 2) + (((d : ℝ) - N) / d) * ‖hessianMatrix f x‖) := by
  let P : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦ gramProj (dirMatrix (y ω) (z ω))
  have ⟨hω₀⟩ : Nonempty Ω := nonempty_of_prob
  have hδ : 0 ≤ δ := (hε hω₀).1
  have hκ_nn : 0 ≤ κ := (condNumber_nonneg _).trans (hκ hω₀).2
  have hMb_nn : 0 ≤ M_bound := (hM_nn hω₀).trans (hM_le hω₀)
  let t1 : Ω → ℝ := fun ω ↦ ⟪gradient f x, (P ω).toEuclideanLin (w - x)⟫_ℝ
  let t2 : Ω → ℝ := fun ω ↦ ((1 : ℝ) / 2) * ⟪(P ω).toEuclideanLin (w - x),
    (hessianMatrix f x).toEuclideanLin ((P ω).toEuclideanLin (w - x))⟫_ℝ
  let t3 : Ω → ℝ := fun ω ↦
    ((δ * (L * κ + M_bound * κ ^ 2)) / 4) * ‖(P ω).toEuclideanLin (w - x)‖ ^ 2
  let t4 : Ω → ℝ := fun ω ↦ (M_bound / 6) * ‖(P ω).toEuclideanLin (w - x)‖ ^ 3
  have hpw : ∀ ω, f (x_plus ω) ≤ (((f x + t1 ω) + t2 ω) + t3 ω) + t4 ω :=
    fun ω ↦ pointwise_proj_model_bound hf (hε ω) (hκ ω) (hM_nn ω) (hM_le ω) (hacc ω) w
  have hint_t1 : Integrable t1 volume :=
    (matInnerCLM (gradient f x) (w - x)).integrable_comp hmean.1
  obtain ⟨hint_quad, hint_sq, hint_cube⟩ :=
    integrable_proj_quad_terms hmean (hessianMatrix f x) (w - x)
  have hint_t2 : Integrable t2 volume := hint_quad.const_mul _
  have hint_t3 : Integrable t3 volume := hint_sq.const_mul _
  have hint_t4 : Integrable t4 volume := hint_cube.const_mul _
  have hint_rhs : Integrable (fun ω ↦ (((f x + t1 ω) + t2 ω) + t3 ω) + t4 ω) volume :=
    (((integrable_const (f x)).add hint_t1).add hint_t2).add hint_t3 |>.add hint_t4
  have hint_mono := integral_mono hint hint_rhs hpw
  have hev_t1 : ∫ ω, t1 ω = ((N : ℝ) / d) * ⟪gradient f x, w - x⟫_ℝ := by
    change ∫ ω, matInnerCLM (gradient f x) (w - x) (P ω) = _
    rw [(matInnerCLM (gradient f x) (w - x)).integral_comp_comm hmean.1, hmean.2.2]
    change ⟪gradient f x,
      (((N : ℝ) / d) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (w - x)⟫_ℝ = _
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, real_inner_smul_right]
  have hev_rhs : (∫ ω, (((f x + t1 ω) + t2 ω) + t3 ω) + t4 ω) =
      f x + (∫ ω, t1 ω) + (∫ ω, t2 ω) + (∫ ω, t3 ω) + (∫ ω, t4 ω) := by
    have h01 : Integrable (fun ω ↦ f x + t1 ω) volume := (integrable_const (f x)).add hint_t1
    have h02 : Integrable (fun ω ↦ (f x + t1 ω) + t2 ω) volume := h01.add hint_t2
    have h03 : Integrable (fun ω ↦ ((f x + t1 ω) + t2 ω) + t3 ω) volume := h02.add hint_t3
    rw [integral_add h03 hint_t4, integral_add h02 hint_t3, integral_add h01 hint_t2,
      integral_add (integrable_const _) hint_t1, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  rw [hev_rhs, hev_t1] at hint_mono
  have ht2_eq : ∫ ω, t2 ω = ((1 : ℝ) / 2) * ∫ ω,
      ⟪(P ω).toEuclideanLin (w - x),
        (hessianMatrix f x).toEuclideanLin ((P ω).toEuclideanLin (w - x))⟫_ℝ :=
    integral_const_mul _ _
  have ht3_eq : ∫ ω, t3 ω =
      ((δ * (L * κ + M_bound * κ ^ 2)) / 4) * (((N : ℝ) / d) * ‖w - x‖ ^ 2) := by
    dsimp only [t3]; rw [integral_const_mul, integral_norm_proj_sq hmean (w - x)]
  have ht4_eq : ∫ ω, t4 ω = (M_bound / 6) * ∫ ω, ‖(P ω).toEuclideanLin (w - x)‖ ^ 3 :=
    integral_const_mul _ _
  rw [ht2_eq, ht3_eq, ht4_eq] at hint_mono
  have htaylor := hf.sub_cubic_le_apply x w
  have hhess_comm : ⟪(hessianMatrix f x).toEuclideanLin (w - x), w - x⟫_ℝ =
      ⟪w - x, (hessianMatrix f x).toEuclideanLin (w - x)⟫_ℝ := real_inner_comm _ _
  rw [← toEuclideanLin_hessianMatrix_apply, hhess_comm] at htaylor
  have hc_nn : 0 ≤ (N : ℝ) / d := by positivity
  have hc_le1 : (N : ℝ) / d ≤ 1 := (div_le_one (Nat.cast_pos.mpr hd)).mpr (Nat.cast_le.mpr hNd)
  have hf_fderiv : HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
    (hasGradientAt_iff_hasFDerivAt.mp (hf.differentiable x).hasGradientAt).congr_fderiv
      (by ext v; simp)
  have hconv_grad : f x + ⟪gradient f x, w - x⟫_ℝ ≤ f w :=
    hf_conv.add_inner_le_of_hasFDerivAt hf_fderiv w
  have hhess_bound : ((1 : ℝ) / 2) * (((N : ℝ) / d) ^ 2 *
        ⟪w - x, (hessianMatrix f x).toEuclideanLin (w - x)⟫_ℝ) ≤
      ((N : ℝ) / d) ^ 2 * (f w - f x - ⟪gradient f x, w - x⟫_ℝ) +
        ((N : ℝ) / d) * (L / 6) * ‖w - x‖ ^ 3 := by
    have h1 : (1 / 2) * ⟪w - x, (hessianMatrix f x).toEuclideanLin (w - x)⟫_ℝ ≤
        f w - f x - ⟪gradient f x, w - x⟫_ℝ + (L / 6) * ‖w - x‖ ^ 3 := by linarith only [htaylor]
    have h2 : ((N : ℝ) / d) ^ 2 * ((L / 6) * ‖w - x‖ ^ 3) ≤
        ((N : ℝ) / d) * ((L / 6) * ‖w - x‖ ^ 3) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hc_nn, hc_le1])
        (mul_nonneg (div_nonneg hf.nonneg (by norm_num)) (pow_nonneg (norm_nonneg _) 3))
    linarith only [h2, mul_le_mul_of_nonneg_left h1 (sq_nonneg ((N : ℝ) / d))]
  have hconv_term : ((N : ℝ) / d) * (1 - (N : ℝ) / d) * ⟪gradient f x, w - x⟫_ℝ ≤
      ((N : ℝ) / d) * (1 - (N : ℝ) / d) * (f w - f x) :=
    mul_le_mul_of_nonneg_left (by linarith only [hconv_grad])
      (mul_nonneg hc_nn (sub_nonneg.mpr hc_le1))
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hid12 : f x + ((N : ℝ) / d) * ⟪gradient f x, w - x⟫_ℝ +
        ((N : ℝ) / d) ^ 2 * (f w - f x - ⟪gradient f x, w - x⟫_ℝ) -
        ((N : ℝ) / d) * (1 - (N : ℝ) / d) * ⟪gradient f x, w - x⟫_ℝ +
        ((N : ℝ) / d) * (1 - (N : ℝ) / d) * (f w - f x) =
      (1 - (N : ℝ) / d) * f x + ((N : ℝ) / d) * f w := by ring
  have hid3 : ((1 : ℝ) / 2) * (((N : ℝ) * ((d : ℝ) - N) / d ^ 2) *
          ‖hessianMatrix f x‖ * ‖w - x‖ ^ 2) +
        ((δ * (L * κ + M_bound * κ ^ 2)) / 4) * (((N : ℝ) / d) * ‖w - x‖ ^ 2) =
      ((N : ℝ) / d) * (‖w - x‖ ^ 2 / 2) *
        (δ * ((L * κ + M_bound * κ ^ 2) / 2) + (((d : ℝ) - N) / d) * ‖hessianMatrix f x‖) := by
    field_simp [hd_ne]; ring
  have hquad_mul := mul_le_mul_of_nonneg_left
    (integral_inner_proj_hessian_proj_le hmean (hessianMatrix f x) (w - x))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hcube_mul := mul_le_mul_of_nonneg_left (integral_norm_proj_cube_le hmean (w - x))
    (div_nonneg hMb_nn (by norm_num : (0 : ℝ) ≤ 6))
  linarith only [hint_mono, hquad_mul, hcube_mul, hhess_bound, hconv_term, hid12, hid3]

/-- Supremum of `‖hessianMatrix f (X i ω)‖` over `i ∈ Fin (t + 1)` and `ω : Fin t → Ω`
(`ms.tex:436`). -/
def randomConvexHessianSup {Ω : Type*} {d t : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℕ → (Fin t → Ω) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun p : Fin (t + 1) × (Fin t → Ω) ↦ ‖hessianMatrix f (X p.1 p.2)‖) '' Set.univ)

theorem randomConvexHessianSup_def {Ω : Type*} {d t : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℕ → (Fin t → Ω) → EuclideanSpace ℝ (Fin d)) :
    randomConvexHessianSup f X =
      sSup ((fun p : Fin (t + 1) × (Fin t → Ω) ↦ ‖hessianMatrix f (X p.1 p.2)‖) '' Set.univ) := by
  with_unfolding_all rfl

/-- Sharp trajectory-Hessian constant `C₃` in Theorem 7 (`ms.tex:436`). -/
def randomConvexTrajectoryConst {Ω : Type*} {d' t : ℕ} (f : EuclideanSpace ℝ (Fin d') → ℝ)
    (X : ℕ → (Fin t → Ω) → EuclideanSpace ℝ (Fin d')) (L δ κ : ℝ) (d N : ℕ) : ℝ :=
  δ * L * ((κ + 2 * κ ^ 2) / 2) + (((d : ℝ) - N) / d) * randomConvexHessianSup f X

theorem randomConvexTrajectoryConst_def {Ω : Type*} {d' t : ℕ} (f : EuclideanSpace ℝ (Fin d') → ℝ)
    (X : ℕ → (Fin t → Ω) → EuclideanSpace ℝ (Fin d')) (L δ κ : ℝ) (d N : ℕ) :
    randomConvexTrajectoryConst f X L δ κ d N =
      δ * L * ((κ + 2 * κ ^ 2) / 2) + (((d : ℝ) - N) / d) * randomConvexHessianSup f X := by
  with_unfolding_all rfl

/-- On deterministic iterates `X i ω = x i` over a nonempty sample space `Ω`,
`randomConvexHessianSup f X` equals the finite trajectory maximum `\max_{i ∈ [0, t]} ‖∇²f(x_i)‖`. -/
theorem randomConvexHessianSup_const {Ω : Type*} [Nonempty Ω] {d t : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    randomConvexHessianSup f (fun i (_ : Fin t → Ω) ↦ x i) =
      Finset.sup' (Finset.range (t + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩
        (fun i ↦ ‖hessianMatrix f (x i)‖) := by
  have ⟨ω₀⟩ : Nonempty (Fin t → Ω) := ⟨fun _ ↦ Classical.arbitrary Ω⟩
  let S := (fun p : Fin (t + 1) × (Fin t → Ω) ↦ ‖hessianMatrix f (x p.1)‖) '' Set.univ
  let M_sup := Finset.sup' (Finset.range (t + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩
    (fun i ↦ ‖hessianMatrix f (x i)‖)
  have hne : S.Nonempty := ⟨‖hessianMatrix f (x 0)‖, ⟨(0, ω₀), Set.mem_univ _, rfl⟩⟩
  have hbdd : BddAbove S := ⟨M_sup, by
    rintro _ ⟨⟨i, _⟩, -, rfl⟩
    exact Finset.le_sup'_of_le _ (Finset.mem_range.mpr i.2) le_rfl⟩
  rw [randomConvexHessianSup_def]
  refine le_antisymm (csSup_le hne ?_) (Finset.sup'_le _ _ fun i hi ↦ ?_)
  · rintro _ ⟨⟨i, _⟩, -, rfl⟩
    exact Finset.le_sup'_of_le _ (Finset.mem_range.mpr i.2) le_rfl
  · exact le_csSup hbdd ⟨(⟨i, Finset.mem_range.mp hi⟩, ω₀), Set.mem_univ _, rfl⟩

/-- When `f (X i ω) ≤ f x₀` along the trajectory, `randomConvexHessianSup f X` is nonnegative,
bounds `‖hessianMatrix f (X i ω)‖`, and is at most `‖hessianMatrix f xStar‖ + L * R`. -/
theorem randomConvexHessianSup_bounds {Ω : Type*} [Nonempty Ω] {d t : ℕ}
    {L R : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzHessian L f) (hsub : HasBoundedSublevel f x₀ xStar R)
    {X : ℕ → (Fin t → Ω) → EuclideanSpace ℝ (Fin d)}
    (hmono : ∀ ω (i : ℕ), i ≤ t → f (X i ω) ≤ f x₀) :
    0 ≤ randomConvexHessianSup f X ∧
      (∀ (i : Fin (t + 1)) (ω : Fin t → Ω),
        ‖hessianMatrix f (X i ω)‖ ≤ randomConvexHessianSup f X) ∧
      randomConvexHessianSup f X ≤ ‖hessianMatrix f xStar‖ + L * R := by
  have ⟨ω₀⟩ : Nonempty (Fin t → Ω) := ⟨fun _ ↦ Classical.arbitrary Ω⟩
  let S := (fun p : Fin (t + 1) × (Fin t → Ω) ↦ ‖hessianMatrix f (X p.1 p.2)‖) '' Set.univ
  have hne : S.Nonempty := ⟨‖hessianMatrix f (X 0 ω₀)‖, ⟨(0, ω₀), Set.mem_univ _, rfl⟩⟩
  have hpt : ∀ p : Fin (t + 1) × (Fin t → Ω),
      ‖hessianMatrix f (X p.1 p.2)‖ ≤ ‖hessianMatrix f xStar‖ + L * R := fun p ↦
    norm_hessianMatrix_sublevel_le hf hsub (hmono p.2 p.1 (Nat.lt_succ_iff.mp p.1.2))
  have hbdd : BddAbove S := ⟨‖hessianMatrix f xStar‖ + L * R, by rintro _ ⟨p, -, rfl⟩; exact hpt p⟩
  have hmem : ∀ (i : Fin (t + 1)) (ω : Fin t → Ω),
      ‖hessianMatrix f (X i ω)‖ ≤ randomConvexHessianSup f X := fun i ω ↦ by
    rw [randomConvexHessianSup_def]; exact le_csSup hbdd ⟨(i, ω), Set.mem_univ _, rfl⟩
  refine ⟨(norm_nonneg _).trans (hmem 0 ω₀), hmem, ?_⟩
  rw [randomConvexHessianSup_def]
  exact csSup_le hne (by rintro _ ⟨p, -, rfl⟩; exact hpt p)

/-- Constant `C₃` in Theorem 7 (`ms.tex:436`) using the uniform sublevel
Hessian bound `‖hessianMatrix f xStar‖ + L * R`. -/
def randomConvexRateConst {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L R δ κ : ℝ) (d N : ℕ) : ℝ :=
  δ * L * ((κ + 2 * κ ^ 2) / 2) + (((d : ℝ) - N) / d) * (‖hessianMatrix f xStar‖ + L * R)

theorem randomConvexRateConst_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L R δ κ : ℝ) (d N : ℕ) :
    randomConvexRateConst f xStar L R δ κ d N =
      δ * L * ((κ + 2 * κ ^ 2) / 2) + (((d : ℝ) - N) / d) * (‖hessianMatrix f xStar‖ + L * R) := by
  with_unfolding_all rfl

theorem randomConvexRateConst_nonneg {d' : ℕ} (f : EuclideanSpace ℝ (Fin d') → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d')) {L R δ κ : ℝ} {d N : ℕ} (hNd : N ≤ d)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) :
    0 ≤ randomConvexRateConst f xStar L R δ κ d N := by
  rw [randomConvexRateConst_def]
  have hdiff : 0 ≤ ((d : ℝ) - N) / d :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hNd)) (Nat.cast_nonneg d)
  positivity

/-- `randomConvexTrajectoryConst` is bounded above by `randomConvexRateConst` whenever
`f (X i ω) ≤ f x₀`. -/
theorem randomConvexTrajectoryConst_le_rateConst {Ω : Type*} [Nonempty Ω] {d N t : ℕ}
    (hNd : N ≤ d) {L R δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} (hf : TauCeti.HasLipschitzHessian L f)
    (hsub : HasBoundedSublevel f x₀ xStar R)
    {X : ℕ → (Fin t → Ω) → EuclideanSpace ℝ (Fin d)}
    (hmono : ∀ ω (i : ℕ), i ≤ t → f (X i ω) ≤ f x₀) :
    randomConvexTrajectoryConst f X L δ κ d N ≤ randomConvexRateConst f xStar L R δ κ d N := by
  rw [randomConvexTrajectoryConst_def, randomConvexRateConst_def]
  have hdiff : 0 ≤ ((d : ℝ) - N) / d :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hNd)) (Nat.cast_nonneg d)
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (randomConvexHessianSup_bounds hf hsub hmono).2.2 hdiff) _

private lemma sum_sq_ge_cube_div_three (m : ℕ) :
    (m : ℝ) ^ 3 / 3 ≤ ∑ i ∈ Finset.range (m + 1), (i : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep : ((n : ℝ) + 1) ^ 3 / 3 - (n : ℝ) ^ 3 / 3 ≤ ((n : ℝ) + 1) ^ 2 := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith only [hn]
    push_cast; linarith only [ih, hstep]

private lemma step_beta_le_one {r : ℝ} (hr : 0 < r) (m : ℕ) :
    r * ((m : ℝ) + 1) ^ 2 ≤ (4 / 3) * r ^ 3 + ∑ i ∈ Finset.range (m + 2), (i : ℝ) ^ 2 := by
  have h1 : (((m : ℝ) + 1) ^ 3) / 3 ≤ ∑ i ∈ Finset.range (m + 2), (i : ℝ) ^ 2 := by
    simpa [Nat.cast_add, Nat.cast_one] using sum_sq_ge_cube_div_three (m + 1)
  have hpoly : 0 ≤ ((m : ℝ) + 1 + r) * ((m : ℝ) + 1 - 2 * r) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have halg : (4 / 3) * r ^ 3 + ((m : ℝ) + 1) ^ 3 / 3 - r * ((m : ℝ) + 1) ^ 2 =
      ((m : ℝ) + 1 + r) * ((m : ℝ) + 1 - 2 * r) ^ 2 / 3 := by ring
  linarith only [h1, hpoly, halg]

/-- Pure recursive convergence rate (Theorem 7,
`missingproofs.tex:1005-1046`) for any sequence `E : ℕ → ℝ` with `E t ≤ E 0 ≤ f_diff`
satisfying the expected one-step descent recursion for all `β ∈ [0, 1]`. -/
theorem rate_randomconvex_of_recursion {d N t : ℕ} (hd : 0 < d) (hN : 0 < N) (ht : 1 ≤ t)
    {L R C₃ f_diff : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hC₃ : 0 ≤ C₃)
    {E : ℕ → ℝ} (hE0 : E 0 ≤ f_diff) (hEt : E t ≤ E 0)
    (hrec : ∀ i < t, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      E (i + 1) ≤ (1 - ((N : ℝ) / d) * β) * E i +
        ((N : ℝ) / d) * (β ^ 2 * (C₃ * R ^ 2 / 2) + β ^ 3 * (L * R ^ 3 / 2))) :
    E t ≤
      (1 / (1 + (1 / 4) * (((N : ℝ) / d) * t) ^ 3)) * f_diff +
        (1 / (((N : ℝ) / d) * t) ^ 2) * (L * (3 * R) ^ 3 / 2) +
        (1 / (((N : ℝ) / d) * t)) * (C₃ * (3 * R) ^ 2 / 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  let c : ℝ := (N : ℝ) / d; let r : ℝ := (d : ℝ) / N
  have hr_pos : 0 < r := div_pos hd_pos hN_pos
  have hcr : c * r = 1 := by dsimp [c, r]; field_simp [hd_pos.ne', hN_pos.ne']
  by_cases hf_neg : f_diff < 0
  · have hden_ge : 1 ≤ 1 + (1 / 4) * (c * t) ^ 3 := by
      have : 0 ≤ (1 / 4) * (c * t) ^ 3 := by positivity
      linarith only [this]
    have hfrac_le : 1 / (1 + (1 / 4) * (c * t) ^ 3) ≤ 1 := (div_le_one (by positivity)).mpr hden_ge
    have h2 : f_diff ≤ (1 / (1 + (1 / 4) * (c * t) ^ 3)) * f_diff := by
      nlinarith only [hfrac_le, hf_neg]
    have hnn1 : 0 ≤ (1 / (c * t) ^ 2) * (L * (3 * R) ^ 3 / 2) := by positivity
    have hnn2 : 0 ≤ (1 / (c * t)) * (C₃ * (3 * R) ^ 2 / 2) := by positivity
    linarith only [hEt, hE0, h2, hnn1, hnn2]
  · have hf_nn : 0 ≤ f_diff := not_lt.mp hf_neg
    let B₀ : ℝ := (4 / 3) * r ^ 3; let b : ℕ → ℝ := fun i ↦ (i : ℝ) ^ 2
    let B : ℕ → ℝ := fun i ↦ B₀ + ∑ j ∈ Finset.range (i + 1), b j
    have hB_pos : ∀ i : ℕ, 0 < B i := fun i ↦ by
      have : 0 ≤ ∑ j ∈ Finset.range (i + 1), b j := Finset.sum_nonneg fun j _ ↦ sq_nonneg (j : ℝ)
      dsimp [B, B₀]; positivity
    have hB_succ : ∀ i : ℕ, B (i + 1) = B i + b (i + 1) := fun i ↦ by
      dsimp [B]; rw [Finset.sum_range_succ]; ring
    have hB_lb : ∀ i : ℕ, B₀ + (i : ℝ) ^ 3 / 3 ≤ B i := fun i ↦ by
      dsimp [B, b]; linarith only [sum_sq_ge_cube_div_three i]
    have hstep_tel : ∀ i ∈ Finset.range t,
        B (i + 1) * E (i + 1) - B i * E i ≤
          r * (b (i + 1) ^ 2 / B (i + 1)) * (C₃ * R ^ 2 / 2) +
            r ^ 2 * (b (i + 1) ^ 3 / B (i + 1) ^ 2) * (L * R ^ 3 / 2) := fun i hi ↦ by
      let β : ℝ := r * (b (i + 1) / B (i + 1))
      have hβ_nn : 0 ≤ β := mul_nonneg hr_pos.le (div_nonneg (sq_nonneg _) (hB_pos (i + 1)).le)
      have hβ_le : β ≤ 1 := by
        dsimp [β]; rw [← mul_div_assoc, div_le_one (hB_pos (i + 1))]
        simpa [B, B₀, b, Nat.cast_add, Nat.cast_one] using step_beta_le_one hr_pos i
      have hBi1 : B (i + 1) ≠ 0 := (hB_pos (i + 1)).ne'
      have h1sub : 1 - c * β = B i / B (i + 1) := by
        calc 1 - c * (r * (b (i + 1) / B (i + 1)))
            = 1 - (c * r) * (b (i + 1) / B (i + 1)) := by ring
          _ = 1 - b (i + 1) / B (i + 1) := by rw [hcr, one_mul]
          _ = (B (i + 1) - b (i + 1)) / B (i + 1) := by field_simp [hBi1]
          _ = B i / B (i + 1) := by rw [hB_succ i]; ring
      have hri := hrec i (Finset.mem_range.mp hi) β ⟨hβ_nn, hβ_le⟩; rw [h1sub] at hri
      have hmul := mul_le_mul_of_nonneg_left hri (hB_pos (i + 1)).le
      have hid0 : B (i + 1) * ((B i / B (i + 1)) * E i) = B i * E i := by field_simp [hBi1]
      have hid1 : B (i + 1) * (c * (β ^ 2 * (C₃ * R ^ 2 / 2))) =
          r * (b (i + 1) ^ 2 / B (i + 1)) * (C₃ * R ^ 2 / 2) := by
        dsimp [β]
        calc B (i + 1) * (c * ((r * (b (i + 1) / B (i + 1))) ^ 2 * (C₃ * R ^ 2 / 2)))
            = (c * r) * r * (b (i + 1) ^ 2 / B (i + 1)) * (C₃ * R ^ 2 / 2) := by field_simp [hBi1]
          _ = r * (b (i + 1) ^ 2 / B (i + 1)) * (C₃ * R ^ 2 / 2) := by rw [hcr, one_mul]
      have hid2 : B (i + 1) * (c * (β ^ 3 * (L * R ^ 3 / 2))) =
          r ^ 2 * (b (i + 1) ^ 3 / B (i + 1) ^ 2) * (L * R ^ 3 / 2) := by
        dsimp [β]
        calc B (i + 1) * (c * ((r * (b (i + 1) / B (i + 1))) ^ 3 * (L * R ^ 3 / 2)))
            = (c * r) * r ^ 2 * (b (i + 1) ^ 3 / B (i + 1) ^ 2) * (L * R ^ 3 / 2) := by
              field_simp [hBi1]
          _ = r ^ 2 * (b (i + 1) ^ 3 / B (i + 1) ^ 2) * (L * R ^ 3 / 2) := by rw [hcr, one_mul]
      rw [mul_add, mul_add, mul_add, hid0, hid1, hid2] at hmul; linarith only [hmul]
    have hb2_le : ∀ i ∈ Finset.range t,
        b (i + 1) ^ 2 / B (i + 1) ≤ 3 * ((i : ℝ) + 1) := fun i _ ↦ by
      have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hlb : ((i : ℝ) + 1) ^ 3 / 3 ≤ B (i + 1) := by
        have h1 := hB_lb (i + 1); push_cast at h1; linarith only [h1, show 0 ≤ B₀ by positivity]
      rw [show b (i + 1) = ((i : ℝ) + 1) ^ 2 by dsimp [b]; push_cast; ring]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hlb).trans_eq
        (by field_simp [hi1_pos.ne'])
    have hb3_le : ∀ i ∈ Finset.range t, b (i + 1) ^ 3 / B (i + 1) ^ 2 ≤ 9 := fun i _ ↦ by
      have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hlb : ((i : ℝ) + 1) ^ 3 / 3 ≤ B (i + 1) := by
        have h1 := hB_lb (i + 1); push_cast at h1; linarith only [h1, show 0 ≤ B₀ by positivity]
      rw [show b (i + 1) = ((i : ℝ) + 1) ^ 2 by dsimp [b]; push_cast; ring]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hlb 2)).trans_eq (by field_simp [hi1_pos.ne']; ring)
    have hsum_add : ∑ i ∈ Finset.range t, ((i : ℝ) + 1) = (t : ℝ) * ((t : ℝ) + 1) / 2 := by
      have hgen : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((i : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
        intro m; induction m with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      exact hgen t
    have hsum_b2 : ∑ i ∈ Finset.range t, b (i + 1) ^ 2 / B (i + 1) ≤ 3 * (t : ℝ) ^ 2 := by
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      calc ∑ i ∈ Finset.range t, b (i + 1) ^ 2 / B (i + 1)
          ≤ ∑ i ∈ Finset.range t, 3 * ((i : ℝ) + 1) := Finset.sum_le_sum hb2_le
        _ = 3 * ((t : ℝ) * ((t : ℝ) + 1) / 2) := by rw [← Finset.mul_sum, hsum_add]
        _ ≤ 3 * (t : ℝ) ^ 2 := by nlinarith only [ht1]
    have hsum_b3 : ∑ i ∈ Finset.range t, b (i + 1) ^ 3 / B (i + 1) ^ 2 ≤ 9 * (t : ℝ) := by
      calc ∑ i ∈ Finset.range t, b (i + 1) ^ 3 / B (i + 1) ^ 2
          ≤ ∑ _i ∈ Finset.range t, (9 : ℝ) := Finset.sum_le_sum hb3_le
        _ = 9 * (t : ℝ) := by simp [nsmul_eq_mul]; ring
    have htel := Finset.sum_le_sum hstep_tel
    rw [Finset.sum_range_sub (fun i ↦ B i * E i), Finset.sum_add_distrib,
      show B 0 = B₀ by simp [B, b], ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum] at htel
    have hb0_e0 := mul_le_mul_of_nonneg_left hE0 (by positivity : 0 ≤ B₀)
    have hb2_m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_b2 hr_pos.le)
      (by positivity : 0 ≤ C₃ * R ^ 2 / 2)
    have hb3_m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_b3 (sq_nonneg r))
      (by positivity : 0 ≤ L * R ^ 3 / 2)
    have hdiv : E t ≤ (B₀ * f_diff + r * (3 * (t : ℝ) ^ 2) * (C₃ * R ^ 2 / 2) +
          r ^ 2 * (9 * (t : ℝ)) * (L * R ^ 3 / 2)) / B t :=
      (le_div_iff₀' (hB_pos t)).mpr (by linarith only [htel, hb0_e0, hb2_m, hb3_m])
    have hBt_ge_sum := hB_lb t
    have hBt_ge_cube : (t : ℝ) ^ 3 / 3 ≤ B t :=
      (le_add_of_nonneg_left (by positivity)).trans hBt_ge_sum
    have hterm_0 : B₀ * f_diff / B t ≤ (1 / (1 + (1 / 4) * (c * t) ^ 3)) * f_diff := by
      have hid : B₀ / (B₀ + (t : ℝ) ^ 3 / 3) = 1 / (1 + (1 / 4) * (c * t) ^ 3) := by
        dsimp [B₀, c, r]; field_simp [hd_pos.ne', hN_pos.ne', ht_pos.ne']
      have hle_div := div_le_div_of_nonneg_left (by positivity : 0 ≤ B₀) (by positivity) hBt_ge_sum
      rw [hid] at hle_div; exact (mul_le_mul_of_nonneg_right hle_div hf_nn).trans_eq' (by ring)
    have hterm_1 : r * (3 * (t : ℝ) ^ 2) * (C₃ * R ^ 2 / 2) / B t ≤
        (1 / (c * t)) * (C₃ * (3 * R) ^ 2 / 2) := by
      have hle_div : (3 * (t : ℝ) ^ 2) / B t ≤ 9 / t :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hBt_ge_cube).trans_eq
          (by field_simp [ht_pos.ne']; ring)
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_div hr_pos.le)
        (by positivity : 0 ≤ C₃ * R ^ 2 / 2)
      have hid_r : r * (9 / (t : ℝ)) * (C₃ * R ^ 2 / 2) =
          (1 / (c * t)) * (C₃ * (3 * R) ^ 2 / 2) := by
        dsimp [c, r]; field_simp [hd_pos.ne', hN_pos.ne', ht_pos.ne']; ring
      linarith only [hmul, hid_r, show r * (3 * (t : ℝ) ^ 2) * (C₃ * R ^ 2 / 2) / B t =
        r * ((3 * (t : ℝ) ^ 2) / B t) * (C₃ * R ^ 2 / 2) by ring]
    have hterm_2 : r ^ 2 * (9 * (t : ℝ)) * (L * R ^ 3 / 2) / B t ≤
        (1 / (c * t) ^ 2) * (L * (3 * R) ^ 3 / 2) := by
      have hle_div : (9 * (t : ℝ)) / B t ≤ 27 / (t : ℝ) ^ 2 :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hBt_ge_cube).trans_eq
          (by field_simp [ht_pos.ne']; ring)
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_div (sq_nonneg r))
        (by positivity : 0 ≤ L * R ^ 3 / 2)
      have hid_r : r ^ 2 * (27 / (t : ℝ) ^ 2) * (L * R ^ 3 / 2) =
          (1 / (c * t) ^ 2) * (L * (3 * R) ^ 3 / 2) := by
        dsimp [c, r]; field_simp [hd_pos.ne', hN_pos.ne', ht_pos.ne']; ring
      linarith only [hmul, hid_r, show r ^ 2 * (9 * (t : ℝ)) * (L * R ^ 3 / 2) / B t =
        r ^ 2 * ((9 * (t : ℝ)) / B t) * (L * R ^ 3 / 2) by ring]
    calc E t ≤ (B₀ * f_diff + r * (3 * (t : ℝ) ^ 2) * (C₃ * R ^ 2 / 2) +
          r ^ 2 * (9 * (t : ℝ)) * (L * R ^ 3 / 2)) / B t := hdiv
      _ = B₀ * f_diff / B t + r * (3 * (t : ℝ) ^ 2) * (C₃ * R ^ 2 / 2) / B t +
          r ^ 2 * (9 * (t : ℝ)) * (L * R ^ 3 / 2) / B t := by ring
      _ ≤ (1 / (1 + (1 / 4) * (c * t) ^ 3)) * f_diff +
          (1 / (c * t)) * (C₃ * (3 * R) ^ 2 / 2) +
          (1 / (c * t) ^ 2) * (L * (3 * R) ^ 3 / 2) :=
            add_le_add (add_le_add hterm_0 hterm_1) hterm_2
      _ = _ := by ring

private lemma randomconvex_cond_step {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N : ℕ} (hd : 0 < d) (hNd : N ≤ d)
    {L R δ κ H_max C₃ β : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} (hf : TauCeti.HasLipschitzHessian L f)
    (hf_conv : ConvexOn ℝ Set.univ f) (hsub : HasBoundedSublevel f x₀ xStar R)
    (hH_nn : 0 ≤ H_max)
    (hC₃ : δ * L * ((κ + 2 * κ ^ 2) / 2) + (((d : ℝ) - N) / d) * H_max = C₃)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {x_v : EuclideanSpace ℝ (Fin d)} (hsub_v : f x_v ≤ f x₀)
    (hH_v : ‖hessianMatrix f x_v‖ ≤ H_max)
    {y_u z_u : Ω → Fin N → EuclideanSpace ℝ (Fin d)}
    {x_plus_u : Ω → EuclideanSpace ℝ (Fin d)} {α_u : Ω → EuclideanSpace ℝ (Fin N)}
    {M_u : Ω → ℝ}
    (hmean_u : HasRandomProjectorMean Ω d N (fun u ↦ gramProj (dirMatrix (y_u u) (z_u u))))
    (hε_u : ∀ u, ReqBoundedEpsilon (dirMatrix (y_u u) (z_u u))
      (errorVector (y_u u) (z_u u) x_v) δ)
    (hκ_u : ∀ u, ReqBoundedCond (dirMatrix (y_u u) (z_u u)) κ)
    (hM_nn_u : ∀ u, 0 ≤ M_u u) (hM_le_u : ∀ u, M_u u ≤ 2 * L)
    (hacc_u : ∀ u, BacktrackAccept f (y_u u) (z_u u) x_v (M_u u) (α_u u) (x_plus_u u))
    (hint_u : Integrable (fun u ↦ f (x_plus_u u))) :
    (∫ u : Ω, f (x_plus_u u)) ≤
      (1 - ((N : ℝ) / d) * β) * f x_v + ((N : ℝ) / d) * β * f xStar +
        ((N : ℝ) / d) * (β ^ 2 * (C₃ * R ^ 2 / 2) + β ^ 3 * (L * R ^ 3 / 2)) := by
  have ⟨hω₀⟩ : Nonempty Ω := nonempty_of_prob
  have hδ : 0 ≤ δ := (hε_u hω₀).1
  have hL : 0 ≤ L := hf.nonneg
  have hR : 0 ≤ R := hsub.1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hκ_nn : 0 ≤ κ := (condNumber_nonneg _).trans (hκ_u hω₀).2
  have hdiff_nn : 0 ≤ (((d : ℝ) - N) / d) :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hNd)) hd_pos.le
  have hC₃_nn : 0 ≤ C₃ := by rw [← hC₃]; positivity
  have hrad_v : ‖xStar - x_v‖ ≤ R := by rw [norm_sub_rev]; exact hsub.2 x_v hsub_v
  let w_v : EuclideanSpace ℝ (Fin d) := (1 - β) • x_v + β • xStar
  have hnorm_w : ‖w_v - x_v‖ ≤ β * R := by
    rw [show w_v - x_v = β • (xStar - x_v) by dsimp [w_v]; module, norm_smul,
      Real.norm_of_nonneg hβ.1]
    exact mul_le_mul_of_nonneg_left hrad_v hβ.1
  have hglb := global_lower_bound_xplus_stoch hd hNd hf hf_conv hmean_u hε_u hκ_u hM_nn_u
    hM_le_u hacc_u hint_u w_v
  have hfw : f w_v ≤ (1 - β) * f x_v + β * f xStar := by
    simpa [w_v, smul_eq_mul] using hf_conv.2 (Set.mem_univ x_v) (Set.mem_univ xStar)
      (sub_nonneg.mpr hβ.2) hβ.1 (sub_add_cancel 1 β)
  have hC_v : δ * ((L * κ + (2 * L) * κ ^ 2) / 2) + (((d : ℝ) - N) / d) * ‖hessianMatrix f x_v‖ ≤
      C₃ := by
    have h1 : δ * ((L * κ + (2 * L) * κ ^ 2) / 2) = δ * L * ((κ + 2 * κ ^ 2) / 2) := by ring
    have h2 := mul_le_mul_of_nonneg_left hH_v hdiff_nn
    rw [← hC₃, h1]
    exact add_le_add_right h2 _
  have hcube_v : ((N : ℝ) / d) * ((2 * L + L) / 6) * ‖w_v - x_v‖ ^ 3 ≤
      ((N : ℝ) / d) * (β ^ 3 * (L * R ^ 3 / 2)) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left
        (show (2 * L + L) / 6 = L / 2 by ring).le (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_w 3) (by positivity) (by positivity)).trans_eq
      (by ring)
  have hsq_v : ((N : ℝ) / d) * (‖w_v - x_v‖ ^ 2 / 2) *
        (δ * ((L * κ + (2 * L) * κ ^ 2) / 2) + (((d : ℝ) - N) / d) * ‖hessianMatrix f x_v‖) ≤
      ((N : ℝ) / d) * (β ^ 2 * (C₃ * R ^ 2 / 2)) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm_w 2) (by norm_num))
      (by positivity)) hC_v (by positivity) (by positivity)).trans_eq (by ring)
  have hlin_f : (1 - (N : ℝ) / d) * f x_v + ((N : ℝ) / d) * f w_v ≤
      (1 - ((N : ℝ) / d) * β) * f x_v + ((N : ℝ) / d) * β * f xStar := by
    have hmul := mul_le_mul_of_nonneg_left hfw (by positivity : 0 ≤ (N : ℝ) / d)
    exact (add_le_add_right hmul _).trans_eq (by ring)
  have hrhs_eq :
      (1 - ((N : ℝ) / d) * β) * f x_v + ((N : ℝ) / d) * β * f xStar +
          ((N : ℝ) / d) * (β ^ 3 * (L * R ^ 3 / 2)) +
          ((N : ℝ) / d) * (β ^ 2 * (C₃ * R ^ 2 / 2)) =
        (1 - ((N : ℝ) / d) * β) * f x_v + ((N : ℝ) / d) * β * f xStar +
          ((N : ℝ) / d) * (β ^ 2 * (C₃ * R ^ 2 / 2) + β ^ 3 * (L * R ^ 3 / 2)) := by ring
  exact hglb.trans ((add_le_add (add_le_add hlin_f hcube_v) hsq_v).trans_eq hrhs_eq)

/-- **Sharp random-subspace convex convergence rate** (Theorem 7,
`ms.tex:430-437`, `missingproofs.tex:981-1047`) on `Fin t → Ω` with `X i` independent of
coordinate `i` and sharp trajectory-Hessian constant `randomConvexTrajectoryConst`. -/
theorem rate_randomconvex_sharp {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N t : ℕ}
    (hd : 0 < d) (hN : 0 < N) (hNd : N ≤ d) (ht : 1 ≤ t)
    {L R δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hsub : HasBoundedSublevel f x₀ xStar R)
    (X : ℕ → (Fin t → Ω) → EuclideanSpace ℝ (Fin d))
    (y z : ℕ → (Fin t → Ω) → Fin N → EuclideanSpace ℝ (Fin d))
    (M : ℕ → (Fin t → Ω) → ℝ) (α : ℕ → (Fin t → Ω) → EuclideanSpace ℝ (Fin N))
    (hX₀ : ∀ ω, X 0 ω = x₀)
    (hX_indep : ∀ i (hi : i < t) (ω : Fin t → Ω) (u : Ω),
      X i (Function.update ω ⟨i, hi⟩ u) = X i ω)
    (hmean : ∀ i (hi : i < t) (ω : Fin t → Ω),
      HasRandomProjectorMean Ω d N
        (fun u ↦ gramProj (dirMatrix (y i (Function.update ω ⟨i, hi⟩ u))
          (z i (Function.update ω ⟨i, hi⟩ u)))))
    (hε : ∀ i < t, ∀ ω,
      ReqBoundedEpsilon (dirMatrix (y i ω) (z i ω)) (errorVector (y i ω) (z i ω) (X i ω)) δ)
    (hκ : ∀ i < t, ∀ ω, ReqBoundedCond (dirMatrix (y i ω) (z i ω)) κ)
    (hM_nn : ∀ i < t, ∀ ω, 0 ≤ M (i + 1) ω)
    (hM_le : ∀ i < t, ∀ ω, M (i + 1) ω ≤ 2 * L)
    (hacc : ∀ i < t, ∀ ω,
      BacktrackAccept f (y i ω) (z i ω) (X i ω) (M (i + 1) ω) (α i ω) (X (i + 1) ω))
    (hint : ∀ i ≤ t, Integrable (fun ω ↦ f (X i ω))) :
    let C₃ := randomConvexTrajectoryConst f X L δ κ d N
    ∫ ω : Fin t → Ω, (f (X t ω) - f xStar) ≤
      (1 / (1 + (1 / 4) * (((N : ℝ) / d) * t) ^ 3)) * (f x₀ - f xStar) +
        (1 / (((N : ℝ) / d) * t) ^ 2) * (L * (3 * R) ^ 3 / 2) +
        (1 / (((N : ℝ) / d) * t)) * (C₃ * (3 * R) ^ 2 / 2) := by
  cases t with
  | zero => exact absurd ht (by norm_num)
  | succ n =>
    intro C₃
    have hne_Ω : Nonempty Ω := nonempty_of_prob
    have hω₀ : Ω := Classical.choice hne_Ω
    have hω_pi₀ : Fin (n + 1) → Ω := fun _ ↦ hω₀
    have h0_lt : 0 < n + 1 := Nat.succ_pos n
    have hδ : 0 ≤ δ := (hε 0 h0_lt hω_pi₀).1
    have hκ_nn : 0 ≤ κ := (condNumber_nonneg _).trans (hκ 0 h0_lt hω_pi₀).2
    have hmono_pt : ∀ ω i, i ≤ n + 1 → f (X i ω) ≤ f x₀ := fun ω i hi ↦ by
      have hsteps_ω : IsType1Steps f (fun j ↦ X j ω) (fun j ↦ y j ω) (fun j ↦ z j ω)
          (fun j ↦ M j ω) (fun j ↦ α j ω) (n + 1) := fun j hj ↦ hacc j hj ω
      rw [← hX₀ ω]
      exact apply_le_init_of_isType1Steps (fun j hj ↦ hM_nn j hj ω) hsteps_ω i hi
    have hH_bds := randomConvexHessianSup_bounds hf hsub hmono_pt
    have hdiff_nn : 0 ≤ ((d : ℝ) - N) / d :=
      div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hNd)) (Nat.cast_nonneg d)
    have hC₃_nn : 0 ≤ C₃ := by
      dsimp only [C₃]; rw [randomConvexTrajectoryConst_def]
      have hH_nn := hH_bds.1; have hL_nn := hf.nonneg; positivity
    have hEt_le : (∫ ω : Fin (n + 1) → Ω, f (X (n + 1) ω) - f xStar) ≤
        (∫ ω : Fin (n + 1) → Ω, f (X 0 ω) - f xStar) := by
      refine integral_mono ((hint (n + 1) le_rfl).sub (integrable_const _))
        ((hint 0 (Nat.zero_le _)).sub (integrable_const _)) fun ω ↦ ?_
      rw [hX₀ ω]; exact sub_le_sub_right (hmono_pt ω (n + 1) le_rfl) _
    have hE0_eq : (∫ ω : Fin (n + 1) → Ω, f (X 0 ω) - f xStar) = f x₀ - f xStar := by
      have heq : (fun ω : Fin (n + 1) → Ω ↦ f (X 0 ω) - f xStar) = fun _ ↦ f x₀ - f xStar :=
        funext fun ω ↦ by rw [hX₀ ω]
      rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hrec : ∀ i < n + 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
        (∫ ω : Fin (n + 1) → Ω, f (X (i + 1) ω) - f xStar) ≤
          (1 - ((N : ℝ) / d) * β) * (∫ ω : Fin (n + 1) → Ω, f (X i ω) - f xStar) +
            ((N : ℝ) / d) * (β ^ 2 * (C₃ * R ^ 2 / 2) + β ^ 3 * (L * R ^ 3 / 2)) := by
      intro i hi β hβ
      let k₀ : Fin (n + 1) := ⟨i, hi⟩
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) k₀
      have hmp : MeasurePreserving e.symm (volume.prod volume)
          (volume : Measure (Fin (n + 1) → Ω)) :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) k₀).symm
      have hint_i1_prod : Integrable (fun p : Ω × (Fin n → Ω) ↦ f (X (i + 1) (e.symm p)))
          (volume.prod volume) :=
        (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr (hint (i + 1) hi)
      have hint_i_prod : Integrable (fun p : Ω × (Fin n → Ω) ↦ f (X i (e.symm p)))
          (volume.prod volume) :=
        (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr (hint i hi.le)
      have hfub_i1 : ∫ ω : Fin (n + 1) → Ω, f (X (i + 1) ω) =
          ∫ v : Fin n → Ω, ∫ u : Ω, f (X (i + 1) (e.symm (u, v))) := by
        rw [← hmp.integral_comp']; exact integral_prod_symm _ hint_i1_prod
      have hfub_i : ∫ ω : Fin (n + 1) → Ω, f (X i ω) =
          ∫ v : Fin n → Ω, ∫ u : Ω, f (X i (e.symm (u, v))) := by
        rw [← hmp.integral_comp']; exact integral_prod_symm _ hint_i_prod
      have he_upd : ∀ (v : Fin n → Ω) (u : Ω),
          e.symm (u, v) = Function.update (e.symm (hω₀, v)) k₀ u := fun v u ↦ by
        ext j
        by_cases hj : j = k₀
        · subst hj; simp [e]
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj; simp [e, Fin.succAbove_ne]
      have hae_bd : ∀ᵐ v : Fin n → Ω ∂volume,
          (∫ u : Ω, f (X (i + 1) (e.symm (u, v)))) ≤
            (1 - ((N : ℝ) / d) * β) * (∫ u : Ω, f (X i (e.symm (u, v)))) +
              ((N : ℝ) / d) * β * f xStar +
              ((N : ℝ) / d) * (β ^ 2 * (C₃ * R ^ 2 / 2) + β ^ 3 * (L * R ^ 3 / 2)) := by
        filter_upwards [hint_i1_prod.prod_left_ae] with v hv
        let ω_v : Fin (n + 1) → Ω := e.symm (hω₀, v)
        have hx_eq : ∀ u : Ω, X i (Function.update ω_v k₀ u) = X i ω_v :=
          fun u ↦ hX_indep i hi ω_v u
        have hint_u : Integrable (fun u : Ω ↦ f (X (i + 1) (Function.update ω_v k₀ u))) volume := by
          have heq_fun : (fun u : Ω ↦ f (X (i + 1) (Function.update ω_v k₀ u))) =
              fun u : Ω ↦ f (X (i + 1) (e.symm (u, v))) := funext fun u ↦ by rw [he_upd v u]
          rw [heq_fun]; exact hv
        have hstep_v := randomconvex_cond_step hd hNd hf hf_conv hsub hH_bds.1
          (randomConvexTrajectoryConst_def f X L δ κ d N).symm hβ
          (hmono_pt ω_v i hi.le) (hH_bds.2.1 ⟨i, Nat.lt_succ_of_lt hi⟩ ω_v) (hmean i hi ω_v)
          (fun u ↦ by simpa only [hx_eq u] using hε i hi (Function.update ω_v k₀ u))
          (fun u ↦ hκ i hi (Function.update ω_v k₀ u))
          (fun u ↦ hM_nn i hi (Function.update ω_v k₀ u))
          (fun u ↦ hM_le i hi (Function.update ω_v k₀ u))
          (fun u ↦ by simpa only [hx_eq u] using hacc i hi (Function.update ω_v k₀ u)) hint_u
        have hint_xv : ∫ u : Ω, f (X i (e.symm (u, v))) = f (X i ω_v) := by
          have heq_fun : (fun u : Ω ↦ f (X i (e.symm (u, v)))) = fun _ ↦ f (X i ω_v) :=
            funext fun u ↦ by rw [he_upd v u, hx_eq u]
          rw [heq_fun, integral_const, probReal_univ, smul_eq_mul, one_mul]
        have hint_lhs : ∫ u : Ω, f (X (i + 1) (e.symm (u, v))) =
            ∫ u : Ω, f (X (i + 1) (Function.update ω_v k₀ u)) :=
          integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [he_upd v u])
        rw [hint_lhs, hint_xv]; exact hstep_v
      have hint_mul := hint_i_prod.integral_prod_right.const_mul (1 - ((N : ℝ) / d) * β)
      have hint_add1 : Integrable (fun v : Fin n → Ω ↦
          (1 - ((N : ℝ) / d) * β) * (∫ u : Ω, f (X i (e.symm (u, v)))) +
            ((N : ℝ) / d) * β * f xStar) volume := by
        rw [← Pi.add_def]; exact hint_mul.add (integrable_const _)
      have hint_add2 : Integrable (fun v : Fin n → Ω ↦
          ((1 - ((N : ℝ) / d) * β) * (∫ u : Ω, f (X i (e.symm (u, v)))) +
            ((N : ℝ) / d) * β * f xStar) +
            ((N : ℝ) / d) * (β ^ 2 * (C₃ * R ^ 2 / 2) + β ^ 3 * (L * R ^ 3 / 2))) volume := by
        rw [← Pi.add_def]; exact hint_add1.add (integrable_const _)
      have houter := integral_mono_ae hint_i1_prod.integral_prod_right hint_add2 hae_bd
      rw [integral_add hint_add1 (integrable_const _), integral_add hint_mul (integrable_const _),
        integral_const_mul, integral_const, integral_const, probReal_univ, smul_eq_mul,
        smul_eq_mul, one_mul, one_mul, ← hfub_i1, ← hfub_i] at houter
      have hsub1 : ∫ ω : Fin (n + 1) → Ω, (f (X (i + 1) ω) - f xStar) =
          (∫ ω : Fin (n + 1) → Ω, f (X (i + 1) ω)) - f xStar := by
        rw [integral_sub (hint (i + 1) hi) (integrable_const _), integral_const, probReal_univ,
          smul_eq_mul, one_mul]
      have hsub0 : ∫ ω : Fin (n + 1) → Ω, (f (X i ω) - f xStar) =
          (∫ ω : Fin (n + 1) → Ω, f (X i ω)) - f xStar := by
        rw [integral_sub (hint i hi.le) (integrable_const _), integral_const, probReal_univ,
          smul_eq_mul, one_mul]
      rw [hsub1, hsub0]; linarith only [houter]
    exact rate_randomconvex_of_recursion (E := fun i ↦ ∫ ω : Fin (n + 1) → Ω, f (X i ω) - f xStar)
      hd hN ht hf.nonneg hsub.1 hC₃_nn hE0_eq.le hEt_le hrec

/-- Backtracking-trajectory corollary for `rate_randomconvex_sharp` under `0 < M₀ ≤ 2 * L`. -/
theorem rate_randomconvex_sharp_of_backtrack {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N t : ℕ}
    (hd : 0 < d) (hN : 0 < N) (hNd : N ≤ d) (ht : 1 ≤ t)
    {L M₀ R δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hsub : HasBoundedSublevel f x₀ xStar R) (hM₀ : 0 < M₀) (hM₀_le : M₀ ≤ 2 * L)
    (X : ℕ → (Fin t → Ω) → EuclideanSpace ℝ (Fin d))
    (y z : ℕ → (Fin t → Ω) → Fin N → EuclideanSpace ℝ (Fin d))
    (M : ℕ → (Fin t → Ω) → ℝ) (k : ℕ → (Fin t → Ω) → ℕ)
    (α : ℕ → (Fin t → Ω) → EuclideanSpace ℝ (Fin N))
    (hX₀ : ∀ ω, X 0 ω = x₀) (hM_init : ∀ ω, M 0 ω = M₀)
    (hX_indep : ∀ i (hi : i < t) (ω : Fin t → Ω) (u : Ω),
      X i (Function.update ω ⟨i, hi⟩ u) = X i ω)
    (hmean : ∀ i (hi : i < t) (ω : Fin t → Ω),
      HasRandomProjectorMean Ω d N
        (fun u ↦ gramProj (dirMatrix (y i (Function.update ω ⟨i, hi⟩ u))
          (z i (Function.update ω ⟨i, hi⟩ u)))))
    (hε : ∀ i < t, ∀ ω,
      ReqBoundedEpsilon (dirMatrix (y i ω) (z i ω)) (errorVector (y i ω) (z i ω) (X i ω)) δ)
    (hκ : ∀ i < t, ∀ ω, ReqBoundedCond (dirMatrix (y i ω) (z i ω)) κ)
    (htraj : ∀ ω, IsType1BacktrackTrajectory f (fun i ↦ X i ω) (fun i ↦ y i ω) (fun i ↦ z i ω)
      (fun i ↦ M i ω) (fun i ↦ k i ω) (fun i ↦ α i ω) t)
    (hint : ∀ i ≤ t, Integrable (fun ω ↦ f (X i ω))) :
    let C₃ := randomConvexTrajectoryConst f X L δ κ d N
    ∫ ω : Fin t → Ω, (f (X t ω) - f xStar) ≤
      (1 / (1 + (1 / 4) * (((N : ℝ) / d) * t) ^ 3)) * (f x₀ - f xStar) +
        (1 / (((N : ℝ) / d) * t) ^ 2) * (L * (3 * R) ^ 3 / 2) +
        (1 / (((N : ℝ) / d) * t)) * (C₃ * (3 * R) ^ 2 / 2) := by
  have hM0_pos : ∀ ω, 0 < M 0 ω := fun ω ↦ by rw [hM_init ω]; exact hM₀
  have hM0_le' : ∀ ω, M 0 ω ≤ 2 * L := fun ω ↦ by rw [hM_init ω]; exact hM₀_le
  exact rate_randomconvex_sharp hd hN hNd ht hf hf_conv hsub X y z M α hX₀ hX_indep hmean hε hκ
    (fun i hi ω ↦ (IsType1BacktrackTrajectory.pos_M (hM0_pos ω) (htraj ω) (i + 1) hi).le)
    (fun i hi ω ↦ (IsType1BacktrackTrajectory.M_lt_two_mul_of_init_le hf (hM0_pos ω) (hM0_le' ω)
      (fun j hj ↦ (hκ j hj ω).1) (htraj ω) i hi).le)
    (fun i hi ω ↦ IsType1BacktrackTrajectory.isType1Steps (htraj ω) i hi) hint

/-- **Random-subspace convex convergence rate** (Theorem 7,
`ms.tex:430-437`, `missingproofs.tex:981-1047`) on `Fin t → Ω` with `X i` independent of
coordinate `i` and uniform sublevel Hessian constant `randomConvexRateConst`. -/
theorem rate_randomconvex {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N t : ℕ}
    (hd : 0 < d) (hN : 0 < N) (hNd : N ≤ d) (ht : 1 ≤ t)
    {L R δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hsub : HasBoundedSublevel f x₀ xStar R)
    (X : ℕ → (Fin t → Ω) → EuclideanSpace ℝ (Fin d))
    (y z : ℕ → (Fin t → Ω) → Fin N → EuclideanSpace ℝ (Fin d))
    (M : ℕ → (Fin t → Ω) → ℝ) (α : ℕ → (Fin t → Ω) → EuclideanSpace ℝ (Fin N))
    (hX₀ : ∀ ω, X 0 ω = x₀)
    (hX_indep : ∀ i (hi : i < t) (ω : Fin t → Ω) (u : Ω),
      X i (Function.update ω ⟨i, hi⟩ u) = X i ω)
    (hmean : ∀ i (hi : i < t) (ω : Fin t → Ω),
      HasRandomProjectorMean Ω d N
        (fun u ↦ gramProj (dirMatrix (y i (Function.update ω ⟨i, hi⟩ u))
          (z i (Function.update ω ⟨i, hi⟩ u)))))
    (hε : ∀ i < t, ∀ ω,
      ReqBoundedEpsilon (dirMatrix (y i ω) (z i ω)) (errorVector (y i ω) (z i ω) (X i ω)) δ)
    (hκ : ∀ i < t, ∀ ω, ReqBoundedCond (dirMatrix (y i ω) (z i ω)) κ)
    (hM_nn : ∀ i < t, ∀ ω, 0 ≤ M (i + 1) ω)
    (hM_le : ∀ i < t, ∀ ω, M (i + 1) ω ≤ 2 * L)
    (hacc : ∀ i < t, ∀ ω,
      BacktrackAccept f (y i ω) (z i ω) (X i ω) (M (i + 1) ω) (α i ω) (X (i + 1) ω))
    (hint : ∀ i ≤ t, Integrable (fun ω ↦ f (X i ω))) :
    let C₃ := randomConvexRateConst f xStar L R δ κ d N
    ∫ ω : Fin t → Ω, (f (X t ω) - f xStar) ≤
      (1 / (1 + (1 / 4) * (((N : ℝ) / d) * t) ^ 3)) * (f x₀ - f xStar) +
        (1 / (((N : ℝ) / d) * t) ^ 2) * (L * (3 * R) ^ 3 / 2) +
        (1 / (((N : ℝ) / d) * t)) * (C₃ * (3 * R) ^ 2 / 2) := by
  intro C₃
  have : Nonempty Ω := nonempty_of_prob
  have hsharp := rate_randomconvex_sharp hd hN hNd ht hf hf_conv hsub X y z M α hX₀ hX_indep hmean
    hε hκ hM_nn hM_le hacc hint
  have hmono : ∀ ω i, i ≤ t → f (X i ω) ≤ f x₀ := fun ω i hi ↦ by
    have hsteps_ω : IsType1Steps f (fun j ↦ X j ω) (fun j ↦ y j ω) (fun j ↦ z j ω)
        (fun j ↦ M j ω) (fun j ↦ α j ω) t := fun j hj ↦ hacc j hj ω
    rw [← hX₀ ω]
    exact apply_le_init_of_isType1Steps (fun j hj ↦ hM_nn j hj ω) hsteps_ω i hi
  have hC_le := randomConvexTrajectoryConst_le_rateConst (δ := δ) (κ := κ) hNd hf hsub hmono
  have hterm3 : (1 / (((N : ℝ) / d) * t)) *
        (randomConvexTrajectoryConst f X L δ κ d N * (3 * R) ^ 2 / 2) ≤
      (1 / (((N : ℝ) / d) * t)) * (C₃ * (3 * R) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)) zero_le_two)
      (by positivity)
  exact hsharp.trans (add_le_add_right hterm3 _)

/-- Backtracking-trajectory corollary for `rate_randomconvex` under `0 < M₀ ≤ 2 * L`. -/
theorem rate_randomconvex_of_backtrack {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N t : ℕ}
    (hd : 0 < d) (hN : 0 < N) (hNd : N ≤ d) (ht : 1 ≤ t)
    {L M₀ R δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hsub : HasBoundedSublevel f x₀ xStar R) (hM₀ : 0 < M₀) (hM₀_le : M₀ ≤ 2 * L)
    (X : ℕ → (Fin t → Ω) → EuclideanSpace ℝ (Fin d))
    (y z : ℕ → (Fin t → Ω) → Fin N → EuclideanSpace ℝ (Fin d))
    (M : ℕ → (Fin t → Ω) → ℝ) (k : ℕ → (Fin t → Ω) → ℕ)
    (α : ℕ → (Fin t → Ω) → EuclideanSpace ℝ (Fin N))
    (hX₀ : ∀ ω, X 0 ω = x₀) (hM_init : ∀ ω, M 0 ω = M₀)
    (hX_indep : ∀ i (hi : i < t) (ω : Fin t → Ω) (u : Ω),
      X i (Function.update ω ⟨i, hi⟩ u) = X i ω)
    (hmean : ∀ i (hi : i < t) (ω : Fin t → Ω),
      HasRandomProjectorMean Ω d N
        (fun u ↦ gramProj (dirMatrix (y i (Function.update ω ⟨i, hi⟩ u))
          (z i (Function.update ω ⟨i, hi⟩ u)))))
    (hε : ∀ i < t, ∀ ω,
      ReqBoundedEpsilon (dirMatrix (y i ω) (z i ω)) (errorVector (y i ω) (z i ω) (X i ω)) δ)
    (hκ : ∀ i < t, ∀ ω, ReqBoundedCond (dirMatrix (y i ω) (z i ω)) κ)
    (htraj : ∀ ω, IsType1BacktrackTrajectory f (fun i ↦ X i ω) (fun i ↦ y i ω) (fun i ↦ z i ω)
      (fun i ↦ M i ω) (fun i ↦ k i ω) (fun i ↦ α i ω) t)
    (hint : ∀ i ≤ t, Integrable (fun ω ↦ f (X i ω))) :
    let C₃ := randomConvexRateConst f xStar L R δ κ d N
    ∫ ω : Fin t → Ω, (f (X t ω) - f xStar) ≤
      (1 / (1 + (1 / 4) * (((N : ℝ) / d) * t) ^ 3)) * (f x₀ - f xStar) +
        (1 / (((N : ℝ) / d) * t) ^ 2) * (L * (3 * R) ^ 3 / 2) +
        (1 / (((N : ℝ) / d) * t)) * (C₃ * (3 * R) ^ 2 / 2) := by
  have hM0_pos : ∀ ω, 0 < M 0 ω := fun ω ↦ by rw [hM_init ω]; exact hM₀
  have hM0_le' : ∀ ω, M 0 ω ≤ 2 * L := fun ω ↦ by rw [hM_init ω]; exact hM₀_le
  exact rate_randomconvex hd hN hNd ht hf hf_conv hsub X y z M α hX₀ hX_indep hmean hε hκ
    (fun i hi ω ↦ (IsType1BacktrackTrajectory.pos_M (hM0_pos ω) (htraj ω) (i + 1) hi).le)
    (fun i hi ω ↦ (IsType1BacktrackTrajectory.M_lt_two_mul_of_init_le hf (hM0_pos ω) (hM0_le' ω)
      (fun j hj ↦ (hκ j hj ω).1) (htraj ω) i hi).le)
    (fun i hi ω ↦ IsType1BacktrackTrajectory.isType1Steps (htraj ω) i hi) hint

end StochasticConvexConvergenceRate

section JointNonVacuityWitness

/-- Concrete 2D quadratic objective `f x = ‖x‖ ^ 2 / 2` for joint non-vacuity checking. -/
@[expose]
def witnessObj : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2

/-- Initial point `x₀ = ![1, 0]` for the 2D witness. -/
@[expose]
def witnessX₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- First step `x₁ = (1 / 3) • x₀` for the 2D witness. -/
def witnessX : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => witnessX₀
  | _ + 1 => (1 / 3 : ℝ) • witnessX₀

/-- Secant pairs `(y_i, z_i)` along the `e₀` coordinate direction with step `1 / 3`. -/
def witnessY : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2)
  | 0 => fun _ ↦ (4 / 3 : ℝ) • witnessX₀
  | _ + 1 => fun _ ↦ (2 / 3 : ℝ) • witnessX₀

/-- Base secant points `z_i` for the 2D witness. -/
def witnessZ : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2)
  | 0 => fun _ ↦ witnessX₀
  | _ + 1 => fun _ ↦ (1 / 3 : ℝ) • witnessX₀

/-- Exact global minimizer `α₀ = ![-2 / 3]` of `type1Model` at `(witnessX₀, M = 1)`. -/
def witnessAlpha : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![-2 / 3]

/-- Exact global minimizer `α₂ = ![-5 / 6]` of `type2Model` at `(witnessX₀, M = 1)`. -/
def witnessType2Alpha : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-5 / 6]

private lemma norm_witnessX₀ : ‖witnessX₀‖ = 1 := by
  have hsq : ‖witnessX₀‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [witnessX₀, Fin.sum_univ_two]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma gradient_witnessObj (x : EuclideanSpace ℝ (Fin 2)) : gradient witnessObj x = x :=
  TauCeti.gradient_half_norm_sq x

private lemma witnessYZ_diff (i : ℕ) :
    witnessY i 0 - witnessZ i 0 = (1 / 3 : ℝ) • witnessX₀ := by
  cases i <;> dsimp [witnessY, witnessZ] <;> module

private lemma witnessYZ_norm (i : ℕ) : ‖witnessY i 0 - witnessZ i 0‖ = 1 / 3 := by
  rw [witnessYZ_diff i, norm_smul, Real.norm_of_nonneg (by norm_num), norm_witnessX₀, mul_one]

private lemma dirMatrix_witness_val (i : ℕ) :
    dirMatrix (witnessY i) (witnessZ i) = Matrix.of fun k _ ↦ witnessX₀ k := by
  ext k j
  have hcomp : (witnessY i j - witnessZ i j) k = ((1 / 3 : ℝ) • witnessX₀) k := by
    fin_cases j; exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) (witnessYZ_diff i)
  have hj0 : j = 0 := Subsingleton.elim j 0
  rw [dirMatrix_apply, hj0, witnessYZ_norm i]; rw [hj0] at hcomp
  rw [hcomp, PiLp.smul_apply, smul_eq_mul]; norm_num

private lemma dirMatrix_witness_eq (i : ℕ) (β : EuclideanSpace ℝ (Fin 1)) :
    (dirMatrix (witnessY i) (witnessZ i)).toEuclideanLin β = (β 0) • witnessX₀ := by
  rw [dirMatrix_witness_val]; ext k
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

private lemma isOrthonormalCols_witness (i : ℕ) :
    IsOrthonormalCols (dirMatrix (witnessY i) (witnessZ i)) := by
  rw [isOrthonormalCols_iff, dirMatrix_witness_val]; ext a b; fin_cases a; fin_cases b
  simp [Matrix.mul_apply, witnessX₀, Fin.sum_univ_two, Function.swap]

private lemma gradDiffMatrix_witness_eq_dirMatrix (i : ℕ) :
    gradDiffMatrix witnessObj (witnessY i) (witnessZ i) = dirMatrix (witnessY i) (witnessZ i) := by
  ext k j; rw [gradDiffMatrix_apply, gradient_witnessObj, gradient_witnessObj, dirMatrix_apply]

private lemma reqProjectorGrad_witness (i : ℕ) :
    ReqProjectorGrad witnessObj (dirMatrix (witnessY i) (witnessZ i)) (witnessX i) := by
  rw [reqProjectorGrad_iff, gramProj_eq_mul_transpose (isOrthonormalCols_witness i),
    ← toEuclideanLin_mul_apply, gradient_witnessObj, dirMatrix_witness_val]
  ext k
  cases i <;> fin_cases k <;>
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, vecHead, Function.swap, witnessX,
      witnessX₀]

private lemma norm_errorVector_witness (i : ℕ) :
    ‖errorVector (witnessY i) (witnessZ i) (witnessX i)‖ = 1 / 3 := by
  have hzx : witnessZ i 0 - witnessX i = 0 := by cases i <;> simp [witnessZ, witnessX]
  have hε0 : errorVector (witnessY i) (witnessZ i) (witnessX i) 0 = 1 / 3 := by
    rw [errorVector_apply, witnessYZ_norm i, hzx, norm_zero, mul_zero, add_zero]
  have hsq : ‖errorVector (witnessY i) (witnessZ i) (witnessX i)‖ ^ 2 = (1 / 3 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, hε0]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

private lemma reqBoundedEpsilon_witness (i : ℕ) :
    ReqBoundedEpsilon (dirMatrix (witnessY i) (witnessZ i))
      (errorVector (witnessY i) (witnessZ i) (witnessX i)) (1 / 2) := by
  rw [reqBoundedEpsilon_iff, l2_opNorm_of_isOrthonormalCols (by norm_num)
    (isOrthonormalCols_witness i), norm_errorVector_witness i, mul_one]; norm_num

private lemma backtrackAccept_witness :
    BacktrackAccept witnessObj (witnessY 0) (witnessZ 0) (witnessX 0) 1
      (witnessAlpha 0) (witnessX 1) := by
  set D := dirMatrix (witnessY 0) (witnessZ 0)
  set G := gradDiffMatrix witnessObj (witnessY 0) (witnessZ 0)
  set ε := errorVector (witnessY 0) (witnessZ 0) (witnessX 0)
  have hx1 : witnessX 1 = witnessX 0 + D.toEuclideanLin (witnessAlpha 0) := by
    rw [dirMatrix_witness_eq 0 (witnessAlpha 0), show witnessAlpha 0 0 = -2 / 3 from rfl]
    dsimp [witnessX]; module
  have hGD : G = D := gradDiffMatrix_witness_eq_dirMatrix 0
  have hD_norm : ‖D‖ = 1 :=
    l2_opNorm_of_isOrthonormalCols (by norm_num) (isOrthonormalCols_witness 0)
  have hε_norm : ‖ε‖ = 1 / 3 := norm_errorVector_witness 0
  have hmodel_eval : ∀ β : EuclideanSpace ℝ (Fin 1),
      type1Model witnessObj D G ε 1 (witnessX 0) β =
        1 / 2 + β 0 + (7 / 12) * (β 0) ^ 2 + (1 / 6) * |β 0| ^ 3 := fun β ↦ by
    have hf0 : witnessObj (witnessX 0) = 1 / 2 := by
      dsimp [witnessObj, witnessX]; rw [norm_witnessX₀]; norm_num
    have hgrad : ⟪gradient witnessObj (witnessX 0), D.toEuclideanLin β⟫_ℝ = β 0 := by
      rw [gradient_witnessObj, show witnessX 0 = witnessX₀ from rfl, dirMatrix_witness_eq 0 β,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_witnessX₀]; ring
    have hH : ⟪β, (type1Matrix D G ε 1).toEuclideanLin β⟫_ℝ = (7 / 6) * (β 0) ^ 2 := by
      rw [inner_type1Matrix_self, hGD, hD_norm, hε_norm, dirMatrix_witness_eq 0 β,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_witnessX₀,
        show ‖β‖ ^ 2 = (β 0) ^ 2 by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp]
      ring
    have hcube : ‖D.toEuclideanLin β‖ ^ 3 = |β 0| ^ 3 := by
      rw [dirMatrix_witness_eq 0 β, norm_smul, Real.norm_eq_abs, norm_witnessX₀, mul_one]
    rw [type1Model_def, hf0, hgrad, hH, hcube]; ring
  have hmin : IsMinOn (type1Model witnessObj D G ε 1 (witnessX 0)) Set.univ (witnessAlpha 0) := by
    intro β _
    change type1Model witnessObj D G ε 1 (witnessX 0) (witnessAlpha 0) ≤
      type1Model witnessObj D G ε 1 (witnessX 0) β
    rw [hmodel_eval, hmodel_eval, show witnessAlpha 0 0 = -2 / 3 from rfl,
      show |(-2 / 3 : ℝ)| = 2 / 3 by norm_num]
    rcases le_or_gt (β 0) 0 with hs | hs
    · rw [abs_of_nonpos hs]
      have hfac : (1 / 2 + β 0 + (7 / 12) * (β 0) ^ 2 + (1 / 6) * (-β 0) ^ 3) -
          (1 / 2 + (-2 / 3) + (7 / 12) * (-2 / 3) ^ 2 + (1 / 6) * (2 / 3) ^ 3) =
          (β 0 + 2 / 3) ^ 2 * (-β 0 / 6 + 29 / 36) := by ring
      have hpos : 0 ≤ (β 0 + 2 / 3) ^ 2 * (-β 0 / 6 + 29 / 36) :=
        mul_nonneg (sq_nonneg _) (by linarith only [hs])
      linarith only [hfac, hpos]
    · rw [abs_of_pos hs]; nlinarith only [sq_nonneg (β 0), pow_nonneg hs.le 3, hs]
  have hacc_val : witnessObj (witnessX 1) ≤
      type1Model witnessObj D G ε 1 (witnessX 0) (witnessAlpha 0) := by
    rw [hmodel_eval, show witnessAlpha 0 0 = -2 / 3 from rfl,
      show |(-2 / 3 : ℝ)| = 2 / 3 by norm_num,
      show witnessObj (witnessX 1) = 1 / 18 by
        dsimp [witnessObj, witnessX]
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_witnessX₀]; norm_num]; norm_num
  exact ⟨hx1, hmin, hacc_val⟩

private lemma type2BacktrackAccept_witness :
    Type2BacktrackAccept witnessObj (witnessY 0) (witnessZ 0) (witnessX 0) 1
      witnessType2Alpha ((witnessX 0) + (dirMatrix (witnessY 0) (witnessZ 0)).toEuclideanLin
        witnessType2Alpha) := by
  set D := dirMatrix (witnessY 0) (witnessZ 0)
  set G := gradDiffMatrix witnessObj (witnessY 0) (witnessZ 0)
  set ε := errorVector (witnessY 0) (witnessZ 0) (witnessX 0)
  have hGD : G = D := gradDiffMatrix_witness_eq_dirMatrix 0
  have hε0 : ε 0 = 1 / 3 := by
    rw [show ε = errorVector (witnessY 0) (witnessZ 0) (witnessX 0) from rfl,
      errorVector_apply, witnessYZ_norm 0,
      show witnessZ 0 0 - witnessX 0 = 0 by simp [witnessZ, witnessX], norm_zero, mul_zero,
      add_zero]
  have hmodel_eval : ∀ β : EuclideanSpace ℝ (Fin 1),
      type2Model witnessObj D G ε 1 (witnessX 0) β =
        |1 + β 0| + (1 / 2) * (|β 0| / 3 + (β 0) ^ 2) := fun β ↦ by
    have hgrad_sum : gradient witnessObj (witnessX 0) + G.toEuclideanLin β =
        (1 + β 0) • witnessX₀ := by
      rw [gradient_witnessObj, show witnessX 0 = witnessX₀ from rfl, hGD,
        dirMatrix_witness_eq 0 β]; module
    have hn1 : ‖gradient witnessObj (witnessX 0) + G.toEuclideanLin β‖ = |1 + β 0| := by
      rw [hgrad_sum, norm_smul, Real.norm_eq_abs, norm_witnessX₀, mul_one]
    have hsum : ∑ i : Fin 1, |β i| * ε i = |β 0| / 3 := by rw [Fin.sum_univ_one, hε0]; ring
    have hDsq : ‖D.toEuclideanLin β‖ ^ 2 = (β 0) ^ 2 := by
      rw [dirMatrix_witness_eq 0 β, norm_smul, Real.norm_eq_abs, norm_witnessX₀, mul_one, sq_abs]
    rw [type2Model_def, hn1, hsum, hDsq]
  have hval_opt : type2Model witnessObj D G ε 1 (witnessX 0) witnessType2Alpha = 47 / 72 := by
    rw [hmodel_eval, show witnessType2Alpha 0 = -5 / 6 from rfl]; norm_num
  have hmin : IsMinOn (type2Model witnessObj D G ε 1 (witnessX 0)) Set.univ witnessType2Alpha := by
    intro β _
    change type2Model witnessObj D G ε 1 (witnessX 0) witnessType2Alpha ≤
      type2Model witnessObj D G ε 1 (witnessX 0) β
    rw [hval_opt, hmodel_eval]
    rcases le_or_gt (β 0) (-1) with hlt | hge1
    · rw [abs_of_nonpos (by linarith only [hlt]), abs_of_nonpos (by linarith only [hlt])]
      nlinarith only [hlt, sq_nonneg (β 0 + 1)]
    · rcases le_or_gt (β 0) 0 with hle0 | hgt0
      · rw [abs_of_nonneg (by linarith only [hge1]), abs_of_nonpos hle0]
        nlinarith only [sq_nonneg (β 0 + 5 / 6)]
      · rw [abs_of_nonneg (by linarith only [hgt0]), abs_of_nonneg hgt0.le]
        nlinarith only [hgt0, sq_nonneg (β 0)]
  have hgrad_le : ‖gradient witnessObj (witnessX 0 + D.toEuclideanLin witnessType2Alpha)‖ ≤
      type2Model witnessObj D G ε 1 (witnessX 0) witnessType2Alpha := by
    rw [hval_opt, gradient_witnessObj, show witnessX 0 = witnessX₀ from rfl,
      dirMatrix_witness_eq 0 witnessType2Alpha,
      show witnessX₀ + (witnessType2Alpha 0) • witnessX₀ = (1 / 6 : ℝ) • witnessX₀ by
        rw [show witnessType2Alpha 0 = -5 / 6 from rfl]; module,
      norm_smul, Real.norm_of_nonneg (by norm_num), norm_witnessX₀]; norm_num
  exact ⟨rfl, hmin, hgrad_le⟩

private lemma witness_hf : TauCeti.HasLipschitzHessian 1 witnessObj :=
  (TauCeti.hasLipschitzHessian_half_norm_sq (E := EuclideanSpace ℝ (Fin 2))).mono zero_le_one

private lemma witness_hsub : HasBoundedSublevel witnessObj witnessX₀ 0 1 := by
  refine ⟨zero_le_one, fun x hx ↦ ?_⟩
  dsimp [witnessObj] at hx; rw [norm_witnessX₀] at hx
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [sub_zero]; linarith only [hx])

private lemma witness_hconv : ConvexOn ℝ Set.univ witnessObj := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans_eq ?_) 2
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by
    calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
        = a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
          rw [hab, mul_one, mul_one]
      _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
  change ‖a • x + b • y‖ ^ 2 / 2 ≤ a * (‖x‖ ^ 2 / 2) + b * (‖y‖ ^ 2 / 2)
  nlinarith only [hsq, hdiff, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]

private lemma witness_hsteps :
    IsType1Steps witnessObj witnessX witnessY witnessZ (fun _ ↦ 1) witnessAlpha 1 :=
  fun i hi ↦ by obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; exact backtrackAccept_witness

/-- Non-degenerate initial point `![7 / 25, 24 / 25]` (`‖x₀‖ = 1`) for the random-subspace witness
with `Ω = Fin 2`, `d = 2`, `N = 1`. -/
def stochWitnessX₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 25, 24 / 25]

/-- Exact random step `α₀(ω)` (`![-1 / 5]` for `ω 0 = 0`, `![-3 / 5]` for `ω 0 = 1`) minimizing
`type1Model` along `coordDirMatrix (ω 0)` with finite-difference step `3 / 5` and `M = 1`. -/
def stochWitnessAlpha : ℕ → (Fin 1 → Fin 2) → EuclideanSpace ℝ (Fin 1) :=
  fun _ ω ↦ if ω 0 = 0 then WithLp.toLp 2 ![-1 / 5] else WithLp.toLp 2 ![-3 / 5]

/-- Random-subspace trajectory `stochWitnessX` (`t = 1`, `d = 2`, `N = 1`, `Ω = Fin 2`). -/
def stochWitnessX : ℕ → (Fin 1 → Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0 => fun _ ↦ stochWitnessX₀
  | _ + 1 => fun ω ↦ stochWitnessX₀ + (coordDirMatrix (ω 0)).toEuclideanLin (stochWitnessAlpha 0 ω)

/-- Forward points `y_i(ω)` for `stochWitnessX` via `orthoRandomY` (`h = 3 / 5`). -/
def stochWitnessY : ℕ → (Fin 1 → Fin 2) → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun i ω ↦ orthoRandomY (stochWitnessX i ω) (3 / 5) (coordDirMatrix (ω 0))

/-- Base points `z_i(ω)` for `stochWitnessX` via `orthoRandomZ`. -/
def stochWitnessZ : ℕ → (Fin 1 → Fin 2) → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun i ω ↦ orthoRandomZ (stochWitnessX i ω) 1

/-- Regularization parameters `M_0 = 2`, `M_1 = 1` (`k_0 = 1`) for `stochWitnessX`. -/
def stochWitnessM : ℕ → (Fin 1 → Fin 2) → ℝ
  | 0 => fun _ ↦ 2
  | _ + 1 => fun _ ↦ 1

private lemma norm_stochWitnessX₀ : ‖stochWitnessX₀‖ = 1 := by
  have hsq : ‖stochWitnessX₀‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [stochWitnessX₀]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma stochWitness_hsub : HasBoundedSublevel witnessObj stochWitnessX₀ 0 1 := by
  refine ⟨zero_le_one, fun x hx ↦ ?_⟩
  dsimp [witnessObj] at hx; rw [norm_stochWitnessX₀] at hx
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [sub_zero]; linarith only [hx])

private lemma backtrackAccept_stochWitness (ω : Fin 1 → Fin 2) :
    BacktrackAccept witnessObj (stochWitnessY 0 ω) (stochWitnessZ 0 ω)
      (stochWitnessX 0 ω) 1 (stochWitnessAlpha 0 ω) (stochWitnessX 1 ω) := by
  have hortho : IsOrthonormalCols (coordDirMatrix (ω 0)) := isOrthonormalCols_coordDirMatrix (ω 0)
  have hD : dirMatrix (stochWitnessY 0 ω) (stochWitnessZ 0 ω) = coordDirMatrix (ω 0) :=
    dirMatrix_orthoRandom hortho (stochWitnessX 0 ω) (by norm_num)
  have hGD : gradDiffMatrix witnessObj (stochWitnessY 0 ω) (stochWitnessZ 0 ω) =
      dirMatrix (stochWitnessY 0 ω) (stochWitnessZ 0 ω) := by
    ext k j; rw [gradDiffMatrix_apply, gradient_witnessObj, gradient_witnessObj, dirMatrix_apply]
  have hD_norm : ‖coordDirMatrix (ω 0)‖ = 1 := l2_opNorm_of_isOrthonormalCols (by norm_num) hortho
  have hε_norm : ‖errorVector (stochWitnessY 0 ω) (stochWitnessZ 0 ω) (stochWitnessX 0 ω)‖ =
      3 / 5 := by
    rw [stochWitnessY, stochWitnessZ, norm_errorVector_orthoRandom hortho _ (by norm_num)]; simp
  have hf0 : witnessObj (stochWitnessX 0 ω) = 1 / 2 := by
    dsimp [witnessObj, stochWitnessX]; rw [norm_stochWitnessX₀]; norm_num
  have hω_cases : ω 0 = 0 ∨ ω 0 = 1 := by generalize ω 0 = j; fin_cases j <;> simp
  have hmodel : ∀ β : EuclideanSpace ℝ (Fin 1),
      type1Model witnessObj (dirMatrix (stochWitnessY 0 ω) (stochWitnessZ 0 ω))
        (gradDiffMatrix witnessObj (stochWitnessY 0 ω) (stochWitnessZ 0 ω))
        (errorVector (stochWitnessY 0 ω) (stochWitnessZ 0 ω) (stochWitnessX 0 ω))
        1 (stochWitnessX 0 ω) β =
        1 / 2 + stochWitnessX₀ (ω 0) * β 0 + (13 / 20) * (β 0) ^ 2 + (1 / 6) * |β 0| ^ 3 :=
    fun β ↦ by
      have hgrad : ⟪gradient witnessObj (stochWitnessX 0 ω),
          (coordDirMatrix (ω 0)).toEuclideanLin β⟫_ℝ = stochWitnessX₀ (ω 0) * β 0 := by
        rw [gradient_witnessObj, show stochWitnessX 0 ω = stochWitnessX₀ from rfl,
          PiLp.inner_apply, Fin.sum_univ_two]
        rcases hω_cases with h0 | h1 <;> [rw [h0]; rw [h1]] <;>
          simp [coordDirMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
      have hnDβ : ‖(coordDirMatrix (ω 0)).toEuclideanLin β‖ = |β 0| := by
        rw [norm_toEuclideanLin_of_isOrthonormalCols hortho]
        have hsq : ‖β‖ ^ 2 = |β 0| ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp
        exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
      have hH : ⟪β, (type1Matrix (coordDirMatrix (ω 0)) (coordDirMatrix (ω 0))
          (errorVector (stochWitnessY 0 ω) (stochWitnessZ 0 ω) (stochWitnessX 0 ω))
          1).toEuclideanLin β⟫_ℝ = (13 / 10) * (β 0) ^ 2 := by
        rw [inner_type1Matrix_self, real_inner_self_eq_norm_sq, hnDβ, sq_abs, hD_norm, hε_norm,
          show ‖β‖ ^ 2 = (β 0) ^ 2 by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp]; ring
      rw [type1Model_def, hGD, hD, hf0, hgrad, hH, hnDβ]; ring
  refine ⟨by rw [hD]; rfl, ?_, ?_⟩
  · intro β _
    change type1Model witnessObj _ _ _ 1 (stochWitnessX 0 ω) (stochWitnessAlpha 0 ω) ≤
      type1Model witnessObj _ _ _ 1 (stochWitnessX 0 ω) β
    rw [hmodel, hmodel]
    rcases hω_cases with h0 | h1
    · rw [show stochWitnessX₀ (ω 0) = 7 / 25 by rw [h0]; rfl,
        show stochWitnessAlpha 0 ω 0 = -1 / 5 by simp [stochWitnessAlpha, h0],
        show |(-1 / 5 : ℝ)| = 1 / 5 by norm_num]
      rcases le_or_gt (β 0) 0 with hs | hs
      · rw [abs_of_nonpos hs]
        have hfac : (1 / 2 + (7 / 25) * β 0 + (13 / 20) * (β 0) ^ 2 + (1 / 6) * (-β 0) ^ 3) -
            (1 / 2 + (7 / 25) * (-1 / 5) + (13 / 20) * (-1 / 5) ^ 2 + (1 / 6) * (1 / 5) ^ 3) =
            (5 * β 0 + 1) ^ 2 * (43 - 10 * β 0) / 1500 := by ring
        have hpos : 0 ≤ (5 * β 0 + 1) ^ 2 * (43 - 10 * β 0) / 1500 :=
          div_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hs])) (by norm_num)
        linarith only [hfac, hpos]
      · rw [abs_of_pos hs]; nlinarith only [sq_nonneg (β 0), pow_nonneg hs.le 3, hs]
    · rw [show stochWitnessX₀ (ω 0) = 24 / 25 by rw [h1]; rfl,
        show stochWitnessAlpha 0 ω 0 = -3 / 5 by simp [stochWitnessAlpha, h1],
        show |(-3 / 5 : ℝ)| = 3 / 5 by norm_num]
      rcases le_or_gt (β 0) 0 with hs | hs
      · rw [abs_of_nonpos hs]
        have hfac : (1 / 2 + (24 / 25) * β 0 + (13 / 20) * (β 0) ^ 2 + (1 / 6) * (-β 0) ^ 3) -
            (1 / 2 + (24 / 25) * (-3 / 5) + (13 / 20) * (-3 / 5) ^ 2 + (1 / 6) * (3 / 5) ^ 3) =
            (5 * β 0 + 3) ^ 2 * (51 - 10 * β 0) / 1500 := by ring
        have hpos : 0 ≤ (5 * β 0 + 3) ^ 2 * (51 - 10 * β 0) / 1500 :=
          div_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hs])) (by norm_num)
        linarith only [hfac, hpos]
      · rw [abs_of_pos hs]; nlinarith only [sq_nonneg (β 0), pow_nonneg hs.le 3, hs]
  · have hup := type1_upper_bound witness_hf (stochWitnessY 0 ω) (stochWitnessZ 0 ω)
      (stochWitnessX 0 ω) (stochWitnessAlpha 0 ω)
    have hx1 : stochWitnessX 1 ω =
        stochWitnessX 0 ω + (dirMatrix (stochWitnessY 0 ω) (stochWitnessZ 0 ω)).toEuclideanLin
          (stochWitnessAlpha 0 ω) := by rw [hD]; rfl
    rwa [← hx1] at hup

section StochWitness

/-- Uniform probability measure space on `Fin 2` for the stochastic witness. -/
local instance instUniformFin2MeasureSpace : MeasureSpace (Fin 2) :=
  instUniformFinMeasureSpace 2

private lemma witness_rate_nonconvex :
    Finset.inf' (Finset.Icc 1 1) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
        (fun i ↦ ‖gradient witnessObj (witnessX i)‖) ≤
      max ((3 * 1 / (1 : ℝ) ^ ((2 : ℝ) / 3)) *
          (12 * (witnessObj (witnessX 0) - 0) / 1) ^ ((2 : ℝ) / 3))
        (((2 * nonconvexRateConst witnessObj witnessY witnessZ witnessX 1 (1 / 2) 1 1) /
            (1 : ℝ) ^ ((1 : ℝ) / 3)) *
          (12 * (witnessObj (witnessX 0) - 0) / 1) ^ ((1 : ℝ) / 3)) := by
  simpa only [Nat.cast_one] using rate_nonconvex (f_star := (0 : ℝ)) (x := witnessX)
    (y := witnessY) (z := witnessZ) (M := fun _ ↦ (1 : ℝ)) (α := witnessAlpha) (t := 1)
    (δ := (1 / 2 : ℝ)) (κ := (1 : ℝ)) witness_hf zero_lt_one le_rfl (by norm_num : 0 < 1)
    (by norm_num : (0 : ℝ) < 1) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num) witness_hsteps
    (fun i _ ↦ reqProjectorGrad_witness i) (fun i _ ↦ reqBoundedEpsilon_witness i)
    (fun i _ ↦ reqBoundedCond_of_isOrthonormalCols (isOrthonormalCols_witness i))
    (fun i _ ↦ by dsimp [witnessObj]; positivity)

private lemma witness_rate_starconvex :
    witnessObj (witnessX 1) - witnessObj 0 ≤
      6 * (witnessObj (witnessX 0) - witnessObj 0) / ((1 : ℝ) * (1 + 1) * (1 + 2)) +
        (1 / (((1 : ℝ) + 1) * ((1 : ℝ) + 2))) * (1 * (3 * 1) ^ 3 / 2) +
        (1 / ((1 : ℝ) + 2)) *
          (starConvexRateConst witnessObj witnessY witnessZ witnessX 1 (1 / 2) 1 1 *
            (3 * 1) ^ 2 / 4) := by
  simpa only [Nat.cast_one] using rate_starconvex (xStar := 0) (x := witnessX) (y := witnessY)
    (z := witnessZ) (M := fun _ ↦ (1 : ℝ)) (α := witnessAlpha) (t := 1) (δ := (1 / 2 : ℝ))
    (κ := (1 : ℝ)) witness_hf le_rfl witness_hsub (IsStarConvexAt.of_convexOn witness_hconv 0)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ by norm_num) witness_hsteps
    (fun i _ ↦ reqProjectorGrad_witness i) (fun i _ ↦ reqBoundedEpsilon_witness i)
    (fun i _ ↦ reqBoundedCond_of_isOrthonormalCols (isOrthonormalCols_witness i))

private lemma witness_hasRandomProjectorMean :
    HasRandomProjectorMean (Fin 2) 2 1 (fun ω ↦ gramProj (coordDirMatrix ω)) :=
  hasRandomProjectorMean_coordDirMatrix (by norm_num)

private lemma witness_rate_randomconvex :
    let C₃ := randomConvexTrajectoryConst witnessObj stochWitnessX 1 (3 / 5) 1 2 1
    ∫ ω : Fin 1 → Fin 2, (witnessObj (stochWitnessX 1 ω) - witnessObj 0) ≤
      (1 / (1 + (1 / 4) * (((1 : ℝ) / 2) * 1) ^ 3)) * (witnessObj stochWitnessX₀ - witnessObj 0) +
        (1 / (((1 : ℝ) / 2) * 1) ^ 2) * (1 * (3 * 1) ^ 3 / 2) +
        (1 / (((1 : ℝ) / 2) * 1)) * (C₃ * (3 * 1) ^ 2 / 2) := by
  have : IsProbabilityMeasure (volume : Measure (Fin 2)) :=
    isProbabilityMeasure_uniformFin (by norm_num)
  have hmean : ∀ i (hi : i < 1) (ω : Fin 1 → Fin 2),
      HasRandomProjectorMean (Fin 2) 2 1
        (fun u ↦ gramProj (dirMatrix (stochWitnessY i (Function.update ω ⟨i, hi⟩ u))
          (stochWitnessZ i (Function.update ω ⟨i, hi⟩ u)))) := fun i hi ω ↦ by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    have heq : (fun u : Fin 2 ↦ gramProj (dirMatrix (stochWitnessY 0 (Function.update ω ⟨0, hi⟩ u))
        (stochWitnessZ 0 (Function.update ω ⟨0, hi⟩ u)))) =
        fun u : Fin 2 ↦ gramProj (coordDirMatrix u) := funext fun u ↦ by
      have h0 : Function.update ω ⟨0, hi⟩ u 0 = u := Function.update_self ⟨0, hi⟩ u ω
      rw [stochWitnessY, stochWitnessZ,
        dirMatrix_orthoRandom (isOrthonormalCols_coordDirMatrix _) _ (by norm_num), h0]
    rw [heq]; exact witness_hasRandomProjectorMean
  have hε : ∀ i < 1, ∀ ω, ReqBoundedEpsilon (dirMatrix (stochWitnessY i ω) (stochWitnessZ i ω))
      (errorVector (stochWitnessY i ω) (stochWitnessZ i ω) (stochWitnessX i ω)) (3 / 5) :=
    fun i hi ω ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      have hortho := isOrthonormalCols_coordDirMatrix (ω 0)
      rw [reqBoundedEpsilon_iff, stochWitnessY, stochWitnessZ,
        dirMatrix_orthoRandom hortho _ (by norm_num),
        l2_opNorm_of_isOrthonormalCols (by norm_num) hortho,
        norm_errorVector_orthoRandom hortho _ (by norm_num)]; simp; norm_num
  have hκ : ∀ i < 1, ∀ ω, ReqBoundedCond (dirMatrix (stochWitnessY i ω) (stochWitnessZ i ω)) 1 :=
    fun i hi ω ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      rw [stochWitnessY, stochWitnessZ,
        dirMatrix_orthoRandom (isOrthonormalCols_coordDirMatrix (ω 0)) _ (by norm_num)]
      exact reqBoundedCond_of_isOrthonormalCols (isOrthonormalCols_coordDirMatrix (ω 0))
  have htraj : ∀ ω, IsType1BacktrackTrajectory witnessObj (fun i ↦ stochWitnessX i ω)
      (fun i ↦ stochWitnessY i ω) (fun i ↦ stochWitnessZ i ω) (fun i ↦ stochWitnessM i ω)
      (fun _ ↦ 1) (fun i ↦ stochWitnessAlpha i ω) 1 := fun ω i hi ↦ by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact ⟨le_rfl, by simp [stochWitnessM], backtrackAccept_stochWitness ω,
      fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  have h := rate_randomconvex_sharp_of_backtrack (Ω := Fin 2) (d := 2) (N := 1) (t := 1)
    (L := 1) (M₀ := 2) (R := 1) (δ := 3 / 5) (κ := 1) (x₀ := stochWitnessX₀) (xStar := 0)
    (by norm_num) (by norm_num) (by norm_num) le_rfl witness_hf witness_hconv stochWitness_hsub
    (by norm_num) (by norm_num) stochWitnessX stochWitnessY stochWitnessZ stochWitnessM
    (fun _ _ ↦ 1) stochWitnessAlpha (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun i hi _ _ ↦ by obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; rfl)
    hmean hε hκ htraj (fun _ _ ↦ Integrable.of_finite)
  simpa only [Nat.cast_one, Nat.cast_ofNat] using h

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`witnessObj`, `xStar = 0`, `R = 1`,
`L = 1`, `κ = 1`): establishes joint satisfiability of all standing hypotheses, non-degeneracy
(`x₁ ≠ x₀`, `f(x₁) < f(x₀)`, `∇f(x₁) ≠ 0`, and genuine sample-dependence
`stochWitnessX 1 (fun _ ↦ 0) ≠ stochWitnessX 1 (fun _ ↦ 1)`), `Type1BacktrackStep`,
`Type2BacktrackStep`, `rate_nonconvex`, `rate_starconvex`, `HasRandomProjectorMean`, and
`rate_randomconvex_sharp_of_backtrack`. -/
theorem joint_nonvacuity_witness :
    TauCeti.HasLipschitzHessian 1 witnessObj ∧
      HasBoundedSublevel witnessObj witnessX₀ 0 1 ∧
      IsStarConvexAt witnessObj 0 ∧
      ConvexOn ℝ Set.univ witnessObj ∧
      witnessX 1 ≠ witnessX 0 ∧
      witnessObj (witnessX 1) < witnessObj (witnessX 0) ∧
      gradient witnessObj (witnessX 1) ≠ 0 ∧
      Type1BacktrackStep witnessObj (witnessY 0) (witnessZ 0) (witnessX 0) 1 1 1
        (witnessAlpha 0) (witnessX 1) ∧
      Type2BacktrackStep witnessObj (witnessY 0) (witnessZ 0) (witnessX 0) 1 1 1
        witnessType2Alpha ((witnessX 0) + (dirMatrix (witnessY 0) (witnessZ 0)).toEuclideanLin
          witnessType2Alpha) ∧
      Finset.inf' (Finset.Icc 1 1) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
          (fun i ↦ ‖gradient witnessObj (witnessX i)‖) ≤
        max ((3 * 1 / (1 : ℝ) ^ ((2 : ℝ) / 3)) *
            (12 * (witnessObj (witnessX 0) - 0) / 1) ^ ((2 : ℝ) / 3))
          (((2 * nonconvexRateConst witnessObj witnessY witnessZ witnessX 1 (1 / 2) 1 1) /
              (1 : ℝ) ^ ((1 : ℝ) / 3)) *
            (12 * (witnessObj (witnessX 0) - 0) / 1) ^ ((1 : ℝ) / 3)) ∧
      witnessObj (witnessX 1) - witnessObj 0 ≤
        6 * (witnessObj (witnessX 0) - witnessObj 0) / ((1 : ℝ) * (1 + 1) * (1 + 2)) +
          (1 / (((1 : ℝ) + 1) * ((1 : ℝ) + 2))) * (1 * (3 * 1) ^ 3 / 2) +
          (1 / ((1 : ℝ) + 2)) *
            (starConvexRateConst witnessObj witnessY witnessZ witnessX 1 (1 / 2) 1 1 *
              (3 * 1) ^ 2 / 4) ∧
      HasRandomProjectorMean (Fin 2) 2 1 (fun ω ↦ gramProj (coordDirMatrix ω)) ∧
      stochWitnessX 1 (fun _ ↦ 0) ≠ stochWitnessX 1 (fun _ ↦ 1) ∧
      (∫ ω : Fin 1 → Fin 2, witnessObj (stochWitnessX 1 ω)) < witnessObj stochWitnessX₀ ∧
      (let C₃ := randomConvexTrajectoryConst witnessObj stochWitnessX 1 (3 / 5) 1 2 1
       ∫ ω : Fin 1 → Fin 2, (witnessObj (stochWitnessX 1 ω) - witnessObj 0) ≤
         (1 / (1 + (1 / 4) * (((1 : ℝ) / 2) * 1) ^ 3)) *
             (witnessObj stochWitnessX₀ - witnessObj 0) +
           (1 / (((1 : ℝ) / 2) * 1) ^ 2) * (1 * (3 * 1) ^ 3 / 2) +
           (1 / (((1 : ℝ) / 2) * 1)) * (C₃ * (3 * 1) ^ 2 / 2)) := by
  have hstar : IsStarConvexAt witnessObj 0 := IsStarConvexAt.of_convexOn witness_hconv 0
  have hne : witnessX 1 ≠ witnessX 0 := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [witnessX, witnessX₀] at h0
  have hdec : witnessObj (witnessX 1) < witnessObj (witnessX 0) := by
    dsimp [witnessObj, witnessX]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_witnessX₀]; norm_num
  have hg1 : gradient witnessObj (witnessX 1) ≠ 0 := fun h0 ↦ by
    rw [gradient_witnessObj] at h0
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [witnessX, witnessX₀] at h0'
  have hbt : Type1BacktrackStep witnessObj (witnessY 0) (witnessZ 0) (witnessX 0) 1 1 1
      (witnessAlpha 0) (witnessX 1) :=
    ⟨le_rfl, by simp, backtrackAccept_witness, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  have hbt2 : Type2BacktrackStep witnessObj (witnessY 0) (witnessZ 0) (witnessX 0) 1 1 1
      witnessType2Alpha ((witnessX 0) + (dirMatrix (witnessY 0) (witnessZ 0)).toEuclideanLin
        witnessType2Alpha) :=
    ⟨le_rfl, by simp, type2BacktrackAccept_witness, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  have hstoch_ne : stochWitnessX 1 (fun _ ↦ 0) ≠ stochWitnessX 1 (fun _ ↦ 1) := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [stochWitnessX, stochWitnessX₀, stochWitnessAlpha, coordDirMatrix_def,
      Matrix.toLpLin_apply] at h0
  have hstoch_dec : (∫ ω : Fin 1 → Fin 2, witnessObj (stochWitnessX 1 ω)) <
      witnessObj stochWitnessX₀ := by
    have : IsProbabilityMeasure (volume : Measure (Fin 2)) :=
      isProbabilityMeasure_uniformFin (by norm_num)
    have hpt : ∀ ω : Fin 1 → Fin 2,
        witnessObj (stochWitnessX 1 ω) ≤ witnessObj stochWitnessX₀ - 1 / (12 * 125) := fun ω ↦ by
      have hmd := minimal_decrease_of_accept (zero_le_one : (0 : ℝ) ≤ 1)
        (backtrackAccept_stochWitness ω)
      have hn : (1 / 5 : ℝ) ≤ ‖stochWitnessX 1 ω - stochWitnessX 0 ω‖ := by
        dsimp only [stochWitnessX]
        rw [add_sub_cancel_left,
          norm_toEuclideanLin_of_isOrthonormalCols (isOrthonormalCols_coordDirMatrix (ω 0))]
        have hα : (1 / 5 : ℝ) ^ 2 ≤ ‖stochWitnessAlpha 0 ω‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
          by_cases h0 : ω 0 = 0
          · simp [stochWitnessAlpha, h0]
          · simp [stochWitnessAlpha, h0]; norm_num
        exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp hα
      have hcb : (1 / 5 : ℝ) ^ 3 ≤ ‖stochWitnessX 1 ω - stochWitnessX 0 ω‖ ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hn 3
      change witnessObj (stochWitnessX 1 ω) ≤ witnessObj (stochWitnessX 0 ω) - 1 / (12 * 125)
      linarith only [hmd, hcb]
    have hint1 : Integrable (fun ω : Fin 1 → Fin 2 ↦ witnessObj (stochWitnessX 1 ω)) volume :=
      Integrable.of_finite
    have hle := integral_mono hint1 (integrable_const _) hpt
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
    linarith only [hle]
  exact ⟨witness_hf, witness_hsub, hstar, witness_hconv, hne, hdec, hg1, hbt, hbt2,
    witness_rate_nonconvex, witness_rate_starconvex, witness_hasRandomProjectorMean,
    hstoch_ne, hstoch_dec, witness_rate_randomconvex⟩

end StochWitness

end JointNonVacuityWitness

end Papers.arxiv_2305_19179
