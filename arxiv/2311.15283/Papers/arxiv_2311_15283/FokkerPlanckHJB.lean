module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Zhouhao Yang, Yezhen Wang,
   George E. Karniadakis, Kenji Kawaguchi, "Bias-Variance Trade-Off in Physics-Informed Neural
   Networks with Randomized Smoothing for High-Dimensional PDEs", arXiv:2311.15283,
   https://arxiv.org/abs/2311.15283, DOI: https://doi.org/10.1137/23m1621356. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15283.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Linear Fokker-Planck and Hamilton-Jacobi-Bellman PDE Benchmarks

Formalization of Subsections 5.1 (*Isotropic and Anisotropic Linear Fokker-Planck PDEs*) and 5.2
(*Hamilton-Jacobi-Bellman PDEs*) of Zheyuan Hu, Zhouhao Yang, Yezhen Wang, George Em Karniadakis,
and Kenji Kawaguchi, *Bias-Variance Trade-Off in Physics-Informed Neural Networks with Randomized
Smoothing for High-Dimensional PDEs*, `arXiv:2311.15283`
(`main.tex`, lines 327–502), verified under standard Lean axioms.

## Main declarations

- **Spatial calculus**: `gradient_apply_eq_fderiv_single`,
  `gradient_space_apply_eq_fderiv_single`, `laplacian_norm_sq_sub`, `laplacian_comp_real`.
- **Section 5.1 (Fokker-Planck)**: `fokkerPlanckResidual`, `fokkerPlanckExact`,
  `fokkerPlanckResidual_fokkerPlanckExact`, `fokkerPlanckOnes`, `fokkerPlanckBenchmarkDrift`,
  `hardInitialAnsatz`, `hardInitialAnsatz_fokkerPlanckExact`.
- **Section 5.2 (HJB & Cole-Hopf)**: `hjbResidual`, `coleHopfTransform`,
  `coleHopf_heat_eq_neg_exp_mul_hjbResidual`, `coleHopf_heat_eq_zero_iff_hjbResidual_eq_zero`,
  `hjbColeHopfSol`, `hjbQuadraticExact`, `hjbResidual_hjbQuadraticExact`,
  `hjbColeHopfSol_norm_sq_eq_hjbQuadraticExact`, `hjbRosenbrockCost`,
  `integral_exp_neg_hjbRosenbrockCost_pos`, `hjb_terminal_ansatz_erratum`,
  `hjb_unit_horizon_formula_erratum`, `hardTerminalAnsatz`, `hardTerminalAnsatz_hjbQuadraticExact`.

## Source correspondence

- `main.tex`: Subsections 5.1 (`\label{subsec:fp}`, lines 327–432)
  and 5.2 (lines 434–502).

## Formalization Notes

Two statement discrepancies in Subsection 5.2 of `main.tex`
(`arXiv:2311.15283`) are accompanied by counterexamples and sharp repairs:
1. **Cole-Hopf horizon specialization (line 446)**: the PDE (lines 440–441) has terminal horizon
   $T$, whereas line 446 writes $\sqrt{2(1 - t)}$ instead of $\sqrt{2(T - t)}$. At $T = 2$,
   $d = 1$, $t = 1$, $g(z) = \|z\|^2$, line 446 gives $0 \neq \frac{1}{2}\log 5 = u(0, 1)$
   (`hjb_unit_horizon_formula_erratum`); repaired by `hjbColeHopfSol`.
2. **Terminal boundary augmentation (line 463)**: line 463 writes $u_\theta(x, t) t + g(x)$,
   which at $t = T \neq 0$ evaluates to $T + g(x) \neq g(x)$ for $u_\theta \equiv 1$
   (`hjb_terminal_ansatz_erratum`); repaired by `hardTerminalAnsatz`.
-/

public section

open InnerProductSpace MeasureTheory ProbabilityTheory Laplacian NeuralNetwork
open scoped ContDiff RealInnerProductSpace NNReal

namespace Papers.arxiv_2311_15283

/-! ### Spatial Calculus Bridges and Reusable Laplacian Identities -/

section SpatialCalculus

variable {d : ℕ}

/-- On `EuclideanSpace ℝ (Fin d)`, the `i`-th coordinate of `gradient f x` coincides with the
directional Fréchet derivative `fderiv ℝ f x (EuclideanSpace.single i 1)`. -/
theorem gradient_apply_eq_fderiv_single (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]

/-- Space-time specialization of `gradient_apply_eq_fderiv_single`. -/
theorem gradient_space_apply_eq_fderiv_single (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    gradient (fun y ↦ u y t) x i = fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) :=
  gradient_apply_eq_fderiv_single (fun y ↦ u y t) x i

/-- Smoothness (`ContDiff ℝ k`) of the `i`-th coordinate projection on
`EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_euclid_coord {k : WithTop ℕ∞} (i : Fin d) :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) =
      fun x ↦ ⟪EuclideanSpace.single i (1 : ℝ), x⟫ := by
    ext x; rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  rw [heq]; exact (contDiff_const (c := EuclideanSpace.single i (1 : ℝ))).inner ℝ contDiff_id

private lemma iteratedFDeriv_two_eq_inner_fderiv_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (f : E → ℝ) (x e : E) :
    iteratedFDeriv ℝ 2 f x ![e, e] = ⟪fderiv ℝ (gradient f) x e, e⟫ := by
  rw [iteratedFDeriv_two_apply]
  have hcomp :
      fderiv ℝ f = ⇑(InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv ∘ gradient f :=
    (toDual_comp_gradient (𝕜 := ℝ) (F := E) (f := f)).symm
  rw [hcomp, ContinuousLinearEquiv.comp_fderiv]; simp [InnerProductSpace.toDual_apply_apply]

/-- Orthonormal-basis trace formula expressing `(Δ f) x` via `fderiv ℝ (gradient f) x`. -/
theorem laplacian_eq_sum_fderiv_gradient {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (f : E → ℝ) (x : E) :
    (Δ f) x = ∑ i : ι, ⟪fderiv ℝ (gradient f) x (b i), b i⟫ := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  exact Finset.sum_congr rfl fun i _ ↦ iteratedFDeriv_two_eq_inner_fderiv_gradient f x (b i)

private lemma hasGradientAt_norm_sq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a x : E) :
    HasGradientAt (fun y : E ↦ ‖y - a‖ ^ 2) ((2 : ℝ) • (x - a)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasFDerivAt_id x).sub_const a).norm_sq).congr_fderiv ?_
  ext v; simp [InnerProductSpace.toDual_apply_apply]

/-- Laplacian of the shifted squared Euclidean norm `y ↦ ‖y - a‖ ^ 2` equals `2 * d`. -/
theorem laplacian_norm_sq_sub (a x : EuclideanSpace ℝ (Fin d)) :
    (Δ fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - a‖ ^ 2) x = 2 * (d : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [laplacian_eq_sum_fderiv_gradient b]
  have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - a‖ ^ 2) =
      fun y ↦ (2 : ℝ) • (y - a) := funext fun y ↦ (hasGradientAt_norm_sq_sub a y).gradient
  have hfderiv : fderiv ℝ (gradient fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - a‖ ^ 2) x =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [hgrad]; exact (((hasFDerivAt_id x).sub_const a).const_smul (2 : ℝ)).fderiv
  rw [hfderiv]
  have hterm : ∀ i : Fin d,
      ⟪((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (b i), b i⟫ = 2 :=
    fun i ↦ by simp [real_inner_smul_left]
  simp_rw [hterm]; simp [mul_comm]

/-- Gradient of an affine functional `y ↦ ⟪v, y⟫ + c` equals `v`. -/
theorem hasGradientAt_inner_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E) (c : ℝ) (x : E) :
    HasGradientAt (fun y : E ↦ ⟪v, y⟫ + c) v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasFDerivAt_const v x).inner ℝ (hasFDerivAt_id x)).add
    (hasFDerivAt_const c x)).congr_fderiv ?_
  ext w; simp [InnerProductSpace.toDual_apply_apply]

/-- Chain rule for `HasGradientAt` of a scalar composition `g ∘ w`. -/
theorem hasGradientAt_comp_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : ℝ → ℝ} {w : E → ℝ} {x : E} {g' : ℝ} {w' : E}
    (hg : HasDerivAt g g' (w x)) (hw : HasGradientAt w w' x) :
    HasGradientAt (fun y ↦ g (w y)) (g' • w') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hw ⊢
  refine (hg.hasFDerivAt.comp x hw).congr_fderiv ?_
  ext v; simp [InnerProductSpace.toDual_apply_apply, mul_comm]

/-- Chain rule for the Laplacian of a $C^2$ composition `g ∘ w`:
`Δ(g ∘ w)(x) = g''(w(x)) ‖∇w(x)‖^2 + g'(w(x)) Δw(x)`. -/
theorem laplacian_comp_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {g : ℝ → ℝ} {w : E → ℝ}
    (hg : ContDiff ℝ 2 g) (hw : ContDiff ℝ 2 w) (x : E) :
    (Δ fun y ↦ g (w y)) x =
      deriv (deriv g) (w x) * ‖gradient w x‖ ^ 2 + deriv g (w x) * (Δ w) x := by
  let b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_sum_fderiv_gradient b, laplacian_eq_sum_fderiv_gradient b]
  have hgrad_eq : gradient (fun y ↦ g (w y)) = fun y ↦ deriv g (w y) • gradient w y :=
    funext fun y ↦ (hasGradientAt_comp_real ((hg.differentiable two_ne_zero (w y)).hasDerivAt)
      ((hw.differentiable two_ne_zero y).hasGradientAt)).gradient
  have hdg : DifferentiableAt ℝ (deriv g) (w x) :=
    ((contDiff_succ_iff_deriv.mp hg).2.2.differentiable one_ne_zero) (w x)
  have hw_diff : DifferentiableAt ℝ w x := hw.differentiable two_ne_zero x
  have hgradw_diff : DifferentiableAt ℝ (gradient w) x := by
    change DifferentiableAt ℝ
      (⇑(InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv ∘ fderiv ℝ w) x
    exact ((InnerProductSpace.toDual ℝ E).symm.contDiff.differentiable one_ne_zero _).comp x
      (((contDiff_succ_iff_fderiv.mp hw).2.2.differentiable one_ne_zero) x)
  have hfderiv_comp : HasFDerivAt (gradient fun y ↦ g (w y))
      (deriv g (w x) • fderiv ℝ (gradient w) x +
        (fderiv ℝ (deriv g ∘ w) x).smulRight (gradient w x)) x := by
    rw [hgrad_eq]; exact (hdg.comp x hw_diff).hasFDerivAt.smul hgradw_diff.hasFDerivAt
  rw [hfderiv_comp.fderiv]
  have hchain : ∀ i, fderiv ℝ (deriv g ∘ w) x (b i) =
      deriv (deriv g) (w x) * ⟪gradient w x, b i⟫ := fun i ↦ by
    rw [(hdg.hasDerivAt.comp_hasFDerivAt x hw_diff.hasFDerivAt).fderiv]
    simp [← inner_gradient_left]
  have hsum : ∑ i, ⟪(deriv g (w x) • fderiv ℝ (gradient w) x +
        (fderiv ℝ (deriv g ∘ w) x).smulRight (gradient w x)) (b i), b i⟫ =
      ∑ i, (deriv (deriv g) (w x) * ⟪gradient w x, b i⟫ ^ 2 +
        deriv g (w x) * ⟪fderiv ℝ (gradient w) x (b i), b i⟫) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        hchain i]
      ring
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    b.sum_sq_inner_left (gradient w x)]

end SpatialCalculus

/-! ### Section 5.1: Isotropic and Anisotropic Linear Fokker-Planck PDEs -/

section FokkerPlanck

variable {d : ℕ}

/-- Pointwise PDE residual `∂_t u - ((1 / 2) Δ_x u - ∑_i μ_i ∂_{x_i} u)` for the `d`-dimensional
anisotropic linear Fokker-Planck equation. -/
noncomputable def fokkerPlanckResidual (μ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  deriv (u x) t -
    ((1 / 2 : ℝ) * (Δ fun y ↦ u y t) x - ∑ i : Fin d, μ i * gradient (fun y ↦ u y t) x i)

/-- Definitional unfolding of `fokkerPlanckResidual`. -/
theorem fokkerPlanckResidual_def (μ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    fokkerPlanckResidual μ u = fun x t ↦ deriv (u x) t -
      ((1 / 2 : ℝ) * (Δ fun y ↦ u y t) x -
        ∑ i : Fin d, μ i * gradient (fun y ↦ u y t) x i) := by rfl

@[simp]
theorem fokkerPlanckResidual_apply (μ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fokkerPlanckResidual μ u x t = deriv (u x) t -
      ((1 / 2 : ℝ) * (Δ fun y ↦ u y t) x -
        ∑ i : Fin d, μ i * gradient (fun y ↦ u y t) x i) := by rfl

/-- Exact analytical solution `u(x, t) = ‖x - t • μ‖ ^ 2 + d * t` to the `d`-dimensional
anisotropic linear Fokker-Planck equation with drift `μ` and initial condition `‖x‖ ^ 2`. -/
noncomputable def fokkerPlanckExact (μ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ‖x - t • μ‖ ^ 2 + (d : ℝ) * t

/-- Definitional unfolding of `fokkerPlanckExact`. -/
theorem fokkerPlanckExact_def (μ : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckExact μ = fun x t ↦ ‖x - t • μ‖ ^ 2 + (d : ℝ) * t := by rfl

@[simp]
theorem fokkerPlanckExact_apply (μ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fokkerPlanckExact μ x t = ‖x - t • μ‖ ^ 2 + (d : ℝ) * t := by rfl

private lemma fokkerPlanckExact_expand (μ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fokkerPlanckExact μ x t =
      (‖x‖ ^ 2 - 2 * t * ⟪μ, x⟫ + t ^ 2 * ‖μ‖ ^ 2) + (d : ℝ) * t := by
  rw [fokkerPlanckExact_apply, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_comm x μ]
  ring

/-- Joint space-time smoothness (`C^∞`) of `fokkerPlanckExact μ`. -/
theorem contDiff_uncurry_fokkerPlanckExact (μ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ⊤ (Function.uncurry (fokkerPlanckExact μ)) := by
  have heq : Function.uncurry (fokkerPlanckExact μ) = fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (‖p.1‖ ^ 2 - 2 * p.2 * ⟪μ, p.1⟫ + p.2 ^ 2 * ‖μ‖ ^ 2) + (d : ℝ) * p.2 :=
    funext fun p ↦ fokkerPlanckExact_expand μ p.1 p.2
  rw [heq]
  exact ((((contDiff_fst.norm_sq ℝ).sub
    ((contDiff_const.mul contDiff_snd).mul
      ((contDiff_const (c := μ)).inner ℝ contDiff_fst))).add
    ((contDiff_snd.pow 2).mul contDiff_const)).add (contDiff_const.mul contDiff_snd))

/-- Exact initial trace `fokkerPlanckExact μ x 0 = ‖x‖ ^ 2` at `t = 0`. -/
theorem fokkerPlanckExact_zero (μ : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckExact μ x 0 = ‖x‖ ^ 2 := by simp

/-- Exact spatial gradient `∇_x (fokkerPlanckExact μ)(x, t) = 2 • (x - t • μ)`. -/
theorem gradient_fokkerPlanckExact (μ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    gradient (fun y ↦ fokkerPlanckExact μ y t) x = (2 : ℝ) • (x - t • μ) := by
  have h : HasGradientAt (fun y ↦ ‖y - t • μ‖ ^ 2 + (d : ℝ) * t)
      ((2 : ℝ) • (x - t • μ) + 0) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hasGradientAt_norm_sq_sub (t • μ) x).hasFDerivAt.add
      (hasFDerivAt_const ((d : ℝ) * t) x) using 1
    simp
  simpa using h.gradient

/-- Exact spatial Laplacian `Δ_x (fokkerPlanckExact μ)(x, t) = 2 * d`. -/
theorem laplacian_fokkerPlanckExact (μ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (Δ fun y ↦ fokkerPlanckExact μ y t) x = 2 * (d : ℝ) := by
  let f₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖y - t • μ‖ ^ 2
  let f₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ (d : ℝ) * t
  have h1 : ContDiffAt ℝ 2 f₁ x := ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
  have hfun : (fun y ↦ fokkerPlanckExact μ y t) = f₁ + f₂ := by
    ext1 y; simp [f₁, f₂]
  rw [hfun, h1.laplacian_add contDiffAt_const, laplacian_norm_sq_sub]
  simp

/-- Exact time derivative `∂_t (fokkerPlanckExact μ)(x, t) = -2 * ⟪μ, x - t • μ⟫ + d`. -/
theorem deriv_fokkerPlanckExact (μ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (fokkerPlanckExact μ x) t = -2 * ⟪μ, x - t • μ⟫ + (d : ℝ) := by
  have hd : HasDerivAt (fokkerPlanckExact μ x)
      ((0 - 2 * 1 * ⟪μ, x⟫ + (2 * t ^ (2 - 1)) * ‖μ‖ ^ 2) + (d : ℝ) * 1) t := by
    rw [funext (fokkerPlanckExact_expand μ x)]
    exact (((hasDerivAt_const t (‖x‖ ^ 2)).sub
      (((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const ⟪μ, x⟫)).add
      ((hasDerivAt_pow 2 t).mul_const (‖μ‖ ^ 2))).add ((hasDerivAt_id t).const_mul (d : ℝ))
  rw [hd.deriv, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- `fokkerPlanckExact μ` satisfies `∂_t u = (1 / 2) Δ_x u - ∑_i μ_i ∂_{x_i} u` everywhere. -/
theorem deriv_fokkerPlanckExact_eq_laplacian_sub_drift (μ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (fokkerPlanckExact μ x) t = (1 / 2 : ℝ) * (Δ fun y ↦ fokkerPlanckExact μ y t) x -
      ∑ i : Fin d, μ i * gradient (fun y ↦ fokkerPlanckExact μ y t) x i := by
  rw [deriv_fokkerPlanckExact, laplacian_fokkerPlanckExact, gradient_fokkerPlanckExact]
  have hinner : ⟪μ, x - t • μ⟫ = ∑ i : Fin d, μ i * (x i - t * μ i) := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hsum : ∑ i : Fin d, μ i * ((2 : ℝ) • (x - t • μ)) i =
      2 * ∑ i : Fin d, μ i * (x i - t * μ i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  rw [hinner, hsum]; ring

/-- Vanishing of `fokkerPlanckResidual μ` on `fokkerPlanckExact μ`. -/
theorem fokkerPlanckResidual_fokkerPlanckExact (μ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fokkerPlanckResidual μ (fokkerPlanckExact μ) x t = 0 := by
  rw [fokkerPlanckResidual_apply, deriv_fokkerPlanckExact_eq_laplacian_sub_drift, sub_self]

/-- All-ones drift vector `(1, …, 1)` in `EuclideanSpace ℝ (Fin d)` for the isotropic benchmark. -/
noncomputable def fokkerPlanckOnes (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)

/-- Definitional unfolding of `fokkerPlanckOnes`. -/
theorem fokkerPlanckOnes_def (d : ℕ) :
    fokkerPlanckOnes d = WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ) := by rfl

@[simp, grind =]
theorem fokkerPlanckOnes_apply (d : ℕ) (i : Fin d) : fokkerPlanckOnes d i = 1 := by rfl

/-- Squared Euclidean norm `‖fokkerPlanckOnes d‖ ^ 2 = d` of the isotropic drift vector. -/
@[simp]
theorem norm_sq_fokkerPlanckOnes (d : ℕ) : ‖fokkerPlanckOnes d‖ ^ 2 = (d : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp

/-- Isotropic Fokker-Planck PDE identity for `fokkerPlanckExact (fokkerPlanckOnes d)`. -/
theorem deriv_fokkerPlanckExact_ones (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (fokkerPlanckExact (fokkerPlanckOnes d) x) t =
      (1 / 2 : ℝ) * (Δ fun y ↦ fokkerPlanckExact (fokkerPlanckOnes d) y t) x -
        ∑ i : Fin d, gradient (fun y ↦ fokkerPlanckExact (fokkerPlanckOnes d) y t) x i := by
  simpa using deriv_fokkerPlanckExact_eq_laplacian_sub_drift (fokkerPlanckOnes d) x t

/-- Deterministic anisotropic benchmark drift vector in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def fokkerPlanckBenchmarkDrift (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    1 + Real.sin 1 + Real.cos ((i : ℝ) + 1) + ((i : ℝ) + 1) / (d : ℝ)

/-- Definitional unfolding of `fokkerPlanckBenchmarkDrift`. -/
theorem fokkerPlanckBenchmarkDrift_def (d : ℕ) : fokkerPlanckBenchmarkDrift d =
    WithLp.toLp 2 fun i : Fin d ↦
      1 + Real.sin 1 + Real.cos ((i : ℝ) + 1) + ((i : ℝ) + 1) / (d : ℝ) := by rfl

@[simp, grind =]
theorem fokkerPlanckBenchmarkDrift_apply (d : ℕ) (i : Fin d) :
    fokkerPlanckBenchmarkDrift d i =
      1 + Real.sin 1 + Real.cos ((i : ℝ) + 1) + ((i : ℝ) + 1) / (d : ℝ) := by rfl

/-- Exact satisfaction of the anisotropic Fokker-Planck PDE for `fokkerPlanckBenchmarkDrift d`. -/
theorem fokkerPlanckResidual_benchmarkDrift (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fokkerPlanckResidual (fokkerPlanckBenchmarkDrift d)
      (fokkerPlanckExact (fokkerPlanckBenchmarkDrift d)) x t = 0 :=
  fokkerPlanckResidual_fokkerPlanckExact (fokkerPlanckBenchmarkDrift d) x t

/-- Hard initial-condition boundary augmentation `u_θ(x, t) * t + g(x)` enforcing `u(x, 0) = g(x)`
identically for every network surrogate `uθ`. -/
def hardInitialAnsatz (uθ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  uθ x t * t + g x

/-- Definitional unfolding of `hardInitialAnsatz`. -/
theorem hardInitialAnsatz_def (uθ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    hardInitialAnsatz uθ g = fun x t ↦ uθ x t * t + g x := by rfl

@[simp, grind =]
theorem hardInitialAnsatz_apply (uθ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    hardInitialAnsatz uθ g x t = uθ x t * t + g x := by rfl

/-- `hardInitialAnsatz uθ g` satisfies `u(x, 0) = g(x)` for every `uθ`. -/
theorem hardInitialAnsatz_zero (uθ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hardInitialAnsatz uθ g x 0 = g x := by simp

/-- Explicit smooth (`C^∞`) backbone `u_θ(x, t) = -2 * ⟪μ, x⟫ + t * ‖μ‖ ^ 2 + d` realizing
`fokkerPlanckExact μ` through `hardInitialAnsatz`. -/
theorem hardInitialAnsatz_fokkerPlanckExact (μ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ⊤ (Function.uncurry
      (fun (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) ↦ -2 * ⟪μ, x⟫ + t * ‖μ‖ ^ 2 + (d : ℝ))) ∧
    hardInitialAnsatz (fun x t ↦ -2 * ⟪μ, x⟫ + t * ‖μ‖ ^ 2 + (d : ℝ)) (fun x ↦ ‖x‖ ^ 2) =
      fokkerPlanckExact μ := by
  refine ⟨((contDiff_const.mul ((contDiff_const (c := μ)).inner ℝ contDiff_fst)).add
    (contDiff_snd.mul contDiff_const)).add contDiff_const, ?_⟩
  ext x t; simp only [hardInitialAnsatz_apply, fokkerPlanckExact_expand]; ring

end FokkerPlanck

/-! ### Section 5.2: Hamilton-Jacobi-Bellman PDEs, Cole-Hopf Theory, and Errata -/

section HJB

variable {d : ℕ}

/-- Pointwise PDE residual `∂_t u + Δ_x u - ‖∇_x u‖ ^ 2` for the LQG HJB equation. -/
noncomputable def hjbResidual (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  deriv (u x) t + (Δ fun y ↦ u y t) x - ‖gradient (fun y ↦ u y t) x‖ ^ 2

/-- Definitional unfolding of `hjbResidual`. -/
theorem hjbResidual_def (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : hjbResidual u =
    fun x t ↦ deriv (u x) t + (Δ fun y ↦ u y t) x - ‖gradient (fun y ↦ u y t) x‖ ^ 2 := by rfl

@[simp]
theorem hjbResidual_apply (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : hjbResidual u x t =
      deriv (u x) t + (Δ fun y ↦ u y t) x - ‖gradient (fun y ↦ u y t) x‖ ^ 2 := by rfl

/-- Exponential Cole-Hopf transformation `v(x, t) = exp(-u(x, t))` linearizing the HJB operator
into the backward heat operator `∂_t v + Δ_x v`. -/
noncomputable def coleHopfTransform {E : Type*} (u : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ :=
  Real.exp (-u x t)

/-- Definitional unfolding of `coleHopfTransform`. -/
theorem coleHopfTransform_def {E : Type*} (u : E → ℝ → ℝ) :
    coleHopfTransform u = fun x t ↦ Real.exp (-u x t) := by rfl

@[simp, grind =]
theorem coleHopfTransform_apply {E : Type*} (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    coleHopfTransform u x t = Real.exp (-u x t) := by rfl

/-- **Cole-Hopf Linearization Identity**: for any `u` that is `C^2` in space at time `t` and
differentiable in time at `(x, t)`, `v = exp(-u)` satisfies
`∂_t v + Δ_x v = -exp(-u(x, t)) * hjbResidual u x t`. -/
theorem coleHopf_heat_eq_neg_exp_mul_hjbResidual
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hx : ContDiff ℝ 2 (fun y ↦ u y t)) (ht : DifferentiableAt ℝ (u x) t) :
    deriv (coleHopfTransform u x) t + (Δ fun y ↦ coleHopfTransform u y t) x =
      -Real.exp (-u x t) * hjbResidual u x t := by
  let g : ℝ → ℝ := fun r ↦ Real.exp (-r)
  have hg : ContDiff ℝ 2 g := Real.contDiff_exp.comp contDiff_neg
  have hdg_at : ∀ r, HasDerivAt g (-Real.exp (-r)) r := fun r ↦
    ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_id r).neg).congr_deriv (by ring)
  have hdg : deriv g = fun r ↦ -Real.exp (-r) := funext fun r ↦ (hdg_at r).deriv
  have hddg : ∀ r, deriv (deriv g) r = Real.exp (-r) := fun r ↦ by
    rw [hdg]; exact ((hdg_at r).neg.congr_deriv (neg_neg _)).deriv
  have hlap : (Δ fun y ↦ coleHopfTransform u y t) x =
      Real.exp (-u x t) * ‖gradient (fun y ↦ u y t) x‖ ^ 2 -
        Real.exp (-u x t) * (Δ fun y ↦ u y t) x := by
    have hfun : (fun y ↦ coleHopfTransform u y t) = fun y ↦ g (u y t) := by
      ext1 y; simp [g]
    rw [hfun, laplacian_comp_real hg hx x, hddg (u x t), hdg]; ring
  have htime : deriv (coleHopfTransform u x) t = -Real.exp (-u x t) * deriv (u x) t := by
    have hfun_t : coleHopfTransform u x = fun s ↦ g (u x s) := by ext1 s; simp [g]
    rw [hfun_t]
    exact ((hdg_at (u x t)).comp t ht.hasDerivAt).deriv
  rw [htime, hlap, hjbResidual_apply]; ring

/-- **Cole-Hopf Linearization Equivalence**: under `C^2` spatial regularity and temporal
differentiability, `v = exp(-u)` solves `∂_t v + Δ_x v = 0` at `(x, t)` iff
`hjbResidual u x t = 0`. -/
theorem coleHopf_heat_eq_zero_iff_hjbResidual_eq_zero
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hx : ContDiff ℝ 2 (fun y ↦ u y t)) (ht : DifferentiableAt ℝ (u x) t) :
    deriv (coleHopfTransform u x) t + (Δ fun y ↦ coleHopfTransform u y t) x = 0 ↔
      hjbResidual u x t = 0 := by
  rw [coleHopf_heat_eq_neg_exp_mul_hjbResidual hx ht, mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr (Real.exp_ne_zero _))]

/-- Repaired Cole-Hopf Monte Carlo Gaussian expectation representation on `[0, T]`:
`u(x, t) = -log ∫ exp(-g(x - √(2(T - t)) y)) dγ_d(y)`. -/
noncomputable def hjbColeHopfSol (T : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  -Real.log (∫ y : EuclideanSpace ℝ (Fin d),
    Real.exp (-g (x - Real.sqrt (2 * (T - t)) • y)) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))

/-- Definitional unfolding of `hjbColeHopfSol`. -/
theorem hjbColeHopfSol_def (T : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    hjbColeHopfSol T g = fun x t ↦ -Real.log (∫ y : EuclideanSpace ℝ (Fin d),
      Real.exp (-g (x - Real.sqrt (2 * (T - t)) • y))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by rfl

/-- At the terminal horizon `t = T`, `hjbColeHopfSol T g x T = g x` for every terminal cost `g`. -/
@[simp, grind =]
theorem hjbColeHopfSol_terminal (T : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hjbColeHopfSol T g x T = g x := by simp [hjbColeHopfSol_def]

/-- Symmetry bridge expressing `hjbColeHopfSol` via `ProbabilityTheory.gaussianHeatSemigroup`. -/
theorem hjbColeHopfSol_eq_neg_log_gaussianHeatSemigroup (T : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    hjbColeHopfSol T g x t =
      -Real.log (gaussianHeatSemigroup (2 * (T - t)) (fun z ↦ Real.exp (-g z)) x) := by
  rw [hjbColeHopfSol_def, gaussianHeatSemigroup_def]; dsimp only; congr 2
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).toMeasurableEquiv =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    simpa using stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d)))
  conv_rhs => rw [← hmap]
  rw [integral_map_equiv]; congr 1; ext y; simp [sub_eq_add_neg]

/-- Exact analytical solution `‖x‖ ^ 2 / (1 + 4 * (T - t)) + (d / 2) * log (1 + 4 * (T - t))`
to the HJB equation with quadratic terminal cost `g(x) = ‖x‖ ^ 2`. -/
noncomputable def hjbQuadraticExact (d : ℕ) (T : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ‖x‖ ^ 2 / (1 + 4 * (T - t)) + ((d : ℝ) / 2) * Real.log (1 + 4 * (T - t))

/-- Definitional unfolding of `hjbQuadraticExact`. -/
theorem hjbQuadraticExact_def (d : ℕ) (T : ℝ) : hjbQuadraticExact d T = fun x t ↦
    ‖x‖ ^ 2 / (1 + 4 * (T - t)) + ((d : ℝ) / 2) * Real.log (1 + 4 * (T - t)) := by rfl

/-- Terminal trace `hjbQuadraticExact d T x T = ‖x‖ ^ 2` at `t = T`. -/
@[simp, grind =]
theorem hjbQuadraticExact_terminal (d : ℕ) (T : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hjbQuadraticExact d T x T = ‖x‖ ^ 2 := by
  simp [hjbQuadraticExact_def]

/-- `hjbQuadraticExact d T` satisfies `hjbResidual (hjbQuadraticExact d T) x t = 0` for all `x`
and all `t` in `0 < 1 + 4 * (T - t)`. -/
theorem hjbResidual_hjbQuadraticExact (d : ℕ) (T : ℝ) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}
    (ht : 0 < 1 + 4 * (T - t)) : hjbResidual (hjbQuadraticExact d T) x t = 0 := by
  let α : ℝ := 1 + 4 * (T - t)
  have hα : α ≠ 0 := ht.ne'
  have hgrad : gradient (fun y ↦ hjbQuadraticExact d T y t) x = (2 * α⁻¹) • x := by
    have hg : HasGradientAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦ α⁻¹ * ‖y - 0‖ ^ 2 + ((d : ℝ) / 2) * Real.log α)
        ((2 * α⁻¹) • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (((hasGradientAt_norm_sq_sub 0 x).hasFDerivAt.const_mul α⁻¹).add
        (hasFDerivAt_const (((d : ℝ) / 2) * Real.log α) x)).congr_fderiv ?_
      ext v
      simp only [smul_apply, add_zero, sub_zero,
        InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
      ring
    have hfun : (fun y ↦ hjbQuadraticExact d T y t) =
        fun y : EuclideanSpace ℝ (Fin d) ↦
          α⁻¹ * ‖y - 0‖ ^ 2 + ((d : ℝ) / 2) * Real.log α := by
      ext1 y; simp [hjbQuadraticExact_def, α, div_eq_inv_mul]
    rw [hfun, hg.gradient]
  have hlap : (Δ fun y ↦ hjbQuadraticExact d T y t) x = 2 * (d : ℝ) / α := by
    let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖y - 0‖ ^ 2
    let c : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ ((d : ℝ) / 2) * Real.log α
    have hq : ContDiffAt ℝ 2 q x := ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
    have hsmul : ContDiffAt ℝ 2 (α⁻¹ • q) x := contDiffAt_const.smul hq
    have hc : ContDiffAt ℝ 2 c x := contDiffAt_const
    have hfun : (fun y ↦ hjbQuadraticExact d T y t) = α⁻¹ • q + c := by
      ext1 y; simp [hjbQuadraticExact_def, α, q, c, div_eq_inv_mul]
    rw [hfun, hsmul.laplacian_add hc, InnerProductSpace.laplacian_smul α⁻¹ hq,
      laplacian_norm_sq_sub]
    simp [c, div_eq_inv_mul, mul_comm]
  have htime : deriv (hjbQuadraticExact d T x) t =
      4 * ‖x‖ ^ 2 / α ^ 2 - 2 * (d : ℝ) / α := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + 4 * (T - s)) (-4 : ℝ) t :=
      ((hasDerivAt_const t (1 : ℝ)).add
        (((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul 4)).congr_deriv (by ring)
    have hd : HasDerivAt (hjbQuadraticExact d T x)
        ((0 * α - ‖x‖ ^ 2 * (-4)) / α ^ 2 + ((d : ℝ) / 2) * (-4 / α)) t := by
      rw [hjbQuadraticExact_def]
      exact ((hasDerivAt_const t (‖x‖ ^ 2)).div hlin hα).add
        ((hlin.log hα).const_mul ((d : ℝ) / 2))
    rw [hd.deriv]; field_simp; ring
  rw [hjbResidual_apply, htime, hlap, hgrad, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp; ring

/-- On `t ≤ T`, `hjbQuadraticExact d T` satisfies the HJB PDE (`0 < 1 + 4 * (T - t)` holds). -/
theorem hjbResidual_hjbQuadraticExact_of_le (d : ℕ) {T t : ℝ} (ht : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) : hjbResidual (hjbQuadraticExact d T) x t = 0 :=
  hjbResidual_hjbQuadraticExact d T x (by linarith)

private lemma integral_exp_neg_sq_gaussianReal (a r : ℝ) :
    ∫ z : ℝ, Real.exp (-(a - r * z) ^ 2) ∂(gaussianReal 0 1) =
      (Real.sqrt (1 + 2 * r ^ 2))⁻¹ * Real.exp (-a ^ 2 / (1 + 2 * r ^ 2)) := by
  let α : ℝ := 1 + 2 * r ^ 2
  have hα : 0 < α := by positivity
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hcongr : (fun z : ℝ ↦ gaussianPDFReal 0 1 z • Real.exp (-(a - r * z) ^ 2)) =
      fun z : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / α)) *
        Real.exp (-(α / 2) * (z - 2 * a * r / α) ^ 2) := by
    ext1 z; rw [gaussianPDFReal_def, smul_eq_mul]; dsimp only
    rw [NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2; have hne : α ≠ 0 := hα.ne'; field_simp [α]; ring
  rw [hcongr, integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(α / 2) * u ^ 2)) (2 * a * r / α),
    integral_gaussian (α / 2)]
  have hpi : Real.pi / (α / 2) = (2 * Real.pi) * α⁻¹ := by field_simp
  have hsqrt : Real.sqrt (Real.pi / (α / 2)) =
      Real.sqrt (2 * Real.pi) * (Real.sqrt α)⁻¹ := by
    rw [hpi, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) α⁻¹, Real.sqrt_inv α]
  rw [hsqrt]; have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  dsimp only [α]; field_simp

/-- Integrability of the quadratic Cole-Hopf integrand under `stdGaussian` (guarding Bochner
integral totalization). -/
theorem integrable_exp_neg_norm_sq_stdGaussian (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-‖x - Real.sqrt (2 * (T - t)) • y‖ ^ 2))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-‖x - Real.sqrt (2 * (T - t)) • y‖ ^ 2)) := by fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  linarith [sq_nonneg ‖x - Real.sqrt (2 * (T - t)) • y‖]

/-- **Exact Gaussian Expectation Identity**: `hjbColeHopfSol T (fun z ↦ ‖z‖ ^ 2) x t =
hjbQuadraticExact d T x t` for all `t ≤ T`. -/
theorem hjbColeHopfSol_norm_sq_eq_hjbQuadraticExact {T t : ℝ} (ht : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    hjbColeHopfSol T (fun z ↦ ‖z‖ ^ 2) x t = hjbQuadraticExact d T x t := by
  let r : ℝ := Real.sqrt (2 * (T - t))
  let α : ℝ := 1 + 4 * (T - t)
  have hα : 0 < α := by dsimp only [α]; linarith
  have hα_eq : 1 + 2 * r ^ 2 = α := by rw [Real.sq_sqrt (by linarith)]; ring
  have hint_eq : (∫ y : EuclideanSpace ℝ (Fin d),
      Real.exp (-‖x - r • y‖ ^ 2) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      ((Real.sqrt α)⁻¹) ^ d * Real.exp (-‖x‖ ^ 2 / α) := by
    rw [← map_pi_eq_stdGaussian (ι := Fin d), integral_map (Measurable.aemeasurable (by fun_prop))
      (Continuous.aestronglyMeasurable (by fun_prop))]
    have hprod_fn : (fun y : Fin d → ℝ ↦ Real.exp (-‖x - r • WithLp.toLp 2 y‖ ^ 2)) =
        fun y : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-(x i - r * y i) ^ 2) := by
      ext1 y; rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [PiLp.sub_apply, PiLp.smul_apply]
    rw [hprod_fn, integral_fintype_prod_eq_prod (f := fun i z ↦ Real.exp (-(x i - r * z) ^ 2))]
    simp_rw [integral_exp_neg_sq_gaussianReal, hα_eq]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    congr 2; rw [EuclideanSpace.real_norm_sq_eq, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ neg_div _ _
  rw [hjbColeHopfSol_def, hjbQuadraticExact_def]; dsimp only
  change -Real.log (∫ y : EuclideanSpace ℝ (Fin d),
      Real.exp (-‖x - r • y‖ ^ 2) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) =
    ‖x‖ ^ 2 / α + ((d : ℝ) / 2) * Real.log α
  rw [hint_eq, Real.log_mul (pow_ne_zero d (inv_ne_zero (Real.sqrt_pos.mpr hα).ne'))
    (Real.exp_ne_zero _), Real.log_pow, Real.log_inv, Real.log_sqrt hα.le, Real.log_exp]; ring

/-- Anisotropic Rosenbrock terminal cost on `EuclideanSpace ℝ (Fin (2 * m))`. -/
def hjbRosenbrockCost {m : ℕ} (c₁ c₂ : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin (2 * m))) : ℝ :=
  ∑ i : Fin m, (c₁ i * (x ⟨2 * i.1, by omega⟩ - x ⟨2 * i.1 + 1, by omega⟩) ^ 2 +
    c₂ i * (x ⟨2 * i.1 + 1, by omega⟩) ^ 2)

/-- Definitional unfolding of `hjbRosenbrockCost`. -/
theorem hjbRosenbrockCost_def {m : ℕ} (c₁ c₂ : Fin m → ℝ) : hjbRosenbrockCost c₁ c₂ = fun x ↦
    ∑ i : Fin m, (c₁ i * (x ⟨2 * i.1, by omega⟩ - x ⟨2 * i.1 + 1, by omega⟩) ^ 2 +
      c₂ i * (x ⟨2 * i.1 + 1, by omega⟩) ^ 2) := by rfl

@[simp, grind =]
theorem hjbRosenbrockCost_apply {m : ℕ} (c₁ c₂ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * m))) : hjbRosenbrockCost c₁ c₂ x =
      ∑ i : Fin m, (c₁ i * (x ⟨2 * i.1, by omega⟩ - x ⟨2 * i.1 + 1, by omega⟩) ^ 2 +
        c₂ i * (x ⟨2 * i.1 + 1, by omega⟩) ^ 2) := by rfl

/-- Smoothness (`C^∞`) of `hjbRosenbrockCost c₁ c₂`. -/
theorem contDiff_hjbRosenbrockCost {m : ℕ} (c₁ c₂ : Fin m → ℝ) :
    ContDiff ℝ ⊤ (hjbRosenbrockCost c₁ c₂) := by
  rw [hjbRosenbrockCost_def]
  refine ContDiff.sum fun i _ ↦ ?_
  have hc0 := contDiff_euclid_coord (k := ⊤) (⟨2 * i.1, by omega⟩ : Fin (2 * m))
  have hc1 := contDiff_euclid_coord (k := ⊤) (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m))
  exact (contDiff_const.mul ((hc0.sub hc1).pow 2)).add (contDiff_const.mul (hc1.pow 2))

/-- Nonnegativity of `hjbRosenbrockCost c₁ c₂` whenever `∀ i, 0 ≤ c₁ i ∧ 0 ≤ c₂ i`. -/
theorem hjbRosenbrockCost_nonneg {m : ℕ} {c₁ c₂ : Fin m → ℝ}
    (hc : ∀ i, 0 ≤ c₁ i ∧ 0 ≤ c₂ i) (x : EuclideanSpace ℝ (Fin (2 * m))) :
    0 ≤ hjbRosenbrockCost c₁ c₂ x := by
  rw [hjbRosenbrockCost_apply]
  exact Finset.sum_nonneg fun i _ ↦ add_nonneg
    (mul_nonneg (hc i).1 (sq_nonneg _)) (mul_nonneg (hc i).2 (sq_nonneg _))

/-- Integrability of `y ↦ exp(-hjbRosenbrockCost c₁ c₂ (x - √(2(T - t)) • y))` under `stdGaussian`
when `∀ i, 0 ≤ c₁ i ∧ 0 ≤ c₂ i` (guarding Bochner integral totalization). -/
theorem integrable_exp_neg_hjbRosenbrockCost {m : ℕ} {c₁ c₂ : Fin m → ℝ}
    (hc : ∀ i, 0 ≤ c₁ i ∧ 0 ≤ c₂ i) (T t : ℝ) (x : EuclideanSpace ℝ (Fin (2 * m))) :
    Integrable (fun y : EuclideanSpace ℝ (Fin (2 * m)) ↦
      Real.exp (-hjbRosenbrockCost c₁ c₂ (x - Real.sqrt (2 * (T - t)) • y)))
      (stdGaussian (EuclideanSpace ℝ (Fin (2 * m)))) := by
  have hcost : Continuous (hjbRosenbrockCost c₁ c₂) :=
    (contDiff_hjbRosenbrockCost c₁ c₂).continuous
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin (2 * m)) ↦
      Real.exp (-hjbRosenbrockCost c₁ c₂ (x - Real.sqrt (2 * (T - t)) • y))) := by fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  linarith [hjbRosenbrockCost_nonneg hc (x - Real.sqrt (2 * (T - t)) • y)]

/-- Strict positivity of the Rosenbrock Cole-Hopf Gaussian expectation when
`∀ i, 0 ≤ c₁ i ∧ 0 ≤ c₂ i` (guarding `Real.log` totalization in `hjbColeHopfSol`). -/
theorem integral_exp_neg_hjbRosenbrockCost_pos {m : ℕ} {c₁ c₂ : Fin m → ℝ}
    (hc : ∀ i, 0 ≤ c₁ i ∧ 0 ≤ c₂ i) (T t : ℝ) (x : EuclideanSpace ℝ (Fin (2 * m))) :
    0 < ∫ y : EuclideanSpace ℝ (Fin (2 * m)),
      Real.exp (-hjbRosenbrockCost c₁ c₂ (x - Real.sqrt (2 * (T - t)) • y))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin (2 * m)))) := by
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_neg_hjbRosenbrockCost hc T t x)]
  have hsupp : Function.support (fun y : EuclideanSpace ℝ (Fin (2 * m)) ↦
      Real.exp (-hjbRosenbrockCost c₁ c₂ (x - Real.sqrt (2 * (T - t)) • y))) = Set.univ := by
    ext y; simp [(Real.exp_pos _).ne']
  rw [hsupp, measure_univ]; exact zero_lt_one

/-- Counterexample showing that for any nonzero terminal horizon `T ≠ 0` and unit constant output
`uθ x t = 1`, the initial-time boundary ansatz `uθ(x, t) * t + g(x)` fails to satisfy the terminal
condition `u(x, T) = g(x)`. -/
theorem hjb_terminal_ansatz_erratum {T : ℝ} (hT : T ≠ 0)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hardInitialAnsatz (fun _ _ ↦ (1 : ℝ)) g x T ≠ g x := by
  rw [hardInitialAnsatz_apply]; rw [one_mul]; exact fun h ↦ hT (by linarith)

/-- Counterexample at `T = 2`, `d = 1`, `t = 1`, `x = 0` showing that the unit-horizon Cole-Hopf
variance `2 * (1 - t)` (`hjbColeHopfSol 1`) evaluates to `0`, whereas the true `T = 2`
quadratic-cost HJB solution equals `(1 / 2) * log 5 ≠ 0`. -/
theorem hjb_unit_horizon_formula_erratum :
    hjbColeHopfSol 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) 0 1 = 0 ∧
      hjbQuadraticExact 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 1 = (1 / 2 : ℝ) * Real.log 5 ∧
      hjbColeHopfSol 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) 0 1 ≠
        hjbQuadraticExact 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  have h1 : hjbColeHopfSol 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) 0 1 = 0 := by simp
  have h2 : hjbQuadraticExact 1 2 (0 : EuclideanSpace ℝ (Fin 1)) 1 =
      (1 / 2 : ℝ) * Real.log 5 := by rw [hjbQuadraticExact_def]; norm_num
  refine ⟨h1, h2, ?_⟩; rw [h1, h2]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 5)]

/-- Repaired hard terminal-condition boundary augmentation `(T - t) * u_θ(x, t) + g(x)` enforcing
`u(x, T) = g(x)` identically for every network surrogate `uθ`. -/
def hardTerminalAnsatz (T : ℝ) (uθ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (T - t) * uθ x t + g x

/-- Definitional unfolding of `hardTerminalAnsatz`. -/
theorem hardTerminalAnsatz_def (T : ℝ) (uθ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    hardTerminalAnsatz T uθ g = fun x t ↦ (T - t) * uθ x t + g x := by rfl

@[simp, grind =]
theorem hardTerminalAnsatz_apply (T : ℝ) (uθ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    hardTerminalAnsatz T uθ g x t = (T - t) * uθ x t + g x := by rfl

/-- `hardTerminalAnsatz T uθ g` satisfies `u(x, T) = g(x)` at `t = T` for every `uθ`. -/
theorem hardTerminalAnsatz_terminal (T : ℝ)
    (uθ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hardTerminalAnsatz T uθ g x T = g x := by
  simp

/-- Exact realization of `hjbQuadraticExact d T` on `t < T` through `hardTerminalAnsatz T`. -/
theorem hardTerminalAnsatz_hjbQuadraticExact (d : ℕ) {T t : ℝ} (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    hardTerminalAnsatz T
      (fun y s ↦ -4 * ‖y‖ ^ 2 / (1 + 4 * (T - s)) +
        ((d : ℝ) / 2) * (Real.log (1 + 4 * (T - s)) / (T - s)))
      (fun y ↦ ‖y‖ ^ 2) x t = hjbQuadraticExact d T x t := by
  have hsub : T - t ≠ 0 := sub_ne_zero.mpr ht.ne'
  have hden : 1 + 4 * (T - t) ≠ 0 := by linarith
  rw [hardTerminalAnsatz_apply, hjbQuadraticExact_def]
  dsimp only
  field_simp
  ring

end HJB

end Papers.arxiv_2311_15283
