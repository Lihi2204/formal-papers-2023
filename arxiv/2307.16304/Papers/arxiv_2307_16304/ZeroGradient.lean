module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Veviurko, Wendelin Böhmer, Mathijs
   de Weerdt, "You Shall Pass: Dealing with the Zero-Gradient Problem in Predict and Optimize
   for Convex Optimization", arXiv:2307.16304 (v1), https://arxiv.org/abs/2307.16304. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2307_16304.Defs

import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The Zero-Gradient Theorem and Equality-Constraint Reduction

This module formalizes the chain-rule decomposition of the Predict-and-Optimize (P&O) task loss,
the gradient-cone characterization of internal optimal solutions, the left-null-space property of
the solution Jacobian, the Zero-Gradient Theorem, and the equality-constraint reduction from
Grigorii Veviurko, Wendelin Böhmer, and Mathijs de Weerdt, *You Shall Pass: Dealing with the
Zero-Gradient Problem in Predict and Optimize for Convex Optimization* (`arXiv:2307.16304v1`).

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16304.fderiv_comp_solution_predictor`,
  `Papers.arxiv_2307_16304.gradient_comp_solution_predictor`,
  `Papers.arxiv_2307_16304.inner_gradient_comp_solution_predictor`,
  `Papers.arxiv_2307_16304.fderiv_poLoss`, `Papers.arxiv_2307_16304.gradient_poLoss`:
  three-factor chain rule for $\nabla_\theta f(x^\ast(\phi_\theta(o)), w)$ and differentiation of
  the empirical Predict-and-Optimize task loss $L(\theta)$.
* `Papers.arxiv_2307_16304.unique_kktMultiplier_of_assumption2`,
  `Papers.arxiv_2307_16304.isInternalSolution_of_gradient_mem_gradientCone`,
  `Papers.arxiv_2307_16304.gradient_mem_gradientCone_of_isInternalSolution`,
  `Papers.arxiv_2307_16304.isInternalSolution_iff_gradient_mem_gradientCone`,
  `Papers.arxiv_2307_16304.existsUnique_kktMultiplier_of_isInternalSolution`:
  uniqueness of KKT multipliers under LICQ and equivalence between internal optimality
  $x \in \arg\max_{y \in \mathcal{C}} f(y, \hat{w})$ and membership of $\nabla_x f(x, \hat{w})$ in
  the gradient cone $G(x)$.
* `Papers.arxiv_2307_16304.inner_fderiv_solution_eq_zero_of_mem_activeIndices`,
  `Papers.arxiv_2307_16304.inner_fderiv_solution_eq_zero_of_mem_gradientConeSpan`,
  `Papers.arxiv_2307_16304.adjoint_fderiv_solution_eq_zero_of_mem_gradientConeSpan`,
  `Papers.arxiv_2307_16304.inner_rightDeriv_eq_zero_of_strictComplementarySlackness`:
  inclusion of $\mathcal{N}(\hat{x}) = \mathrm{span}\{n_i(\hat{x}) \mid i \in I(\hat{x})\}$ in the
  left null space of $\nabla_{\hat{w}} x^\ast(\hat{w})$.
* `Papers.arxiv_2307_16304.fderiv_theta_eq_zero_of_gradient_mem_gradientConeSpan`,
  `Papers.arxiv_2307_16304.gradient_theta_eq_zero_of_gradient_mem_gradientConeSpan`,
  `Papers.arxiv_2307_16304.gradient_theta_eq_zero_forall_of_gradientConeSpan_eq_top`:
  the Zero-Gradient Theorem ($\nabla_x f(\hat{x}, w) \in \mathcal{N}(\hat{x}) \implies
  \nabla_\theta f(x^\ast(\phi_\theta(o)), w) = 0$) and its full-dimensional active-span corollary.
* `Papers.arxiv_2307_16304.feasibleSet_cons_eq_inter`,
  `Papers.arxiv_2307_16304.isKKTMultiplier_drop_neg_eqCon_of_lt`,
  `Papers.arxiv_2307_16304.hasStrictComplementarySlackness_drop_neg_eqCon_of_lt`,
  `Papers.arxiv_2307_16304.isInternalSolution_drop_neg_eqCon_of_lt`,
  `Papers.arxiv_2307_16304.exists_reduced_eqCon_of_ne`,
  `Papers.arxiv_2307_16304.inner_fderiv_solution_eqCon_eq_zero`,
  `Papers.arxiv_2307_16304.gradient_theta_eq_zero_eqCon`:
  reduction of an active equality constraint $g^{\mathrm{eq}}(x) = 0$ with unequal split multipliers
  $\alpha_1^{\mathrm{eq}} \neq \alpha_2^{\mathrm{eq}}$ to a strictly complementary inequality
  system preserving optimality, the left-null-space property, and the Zero-Gradient Theorem.

## Source correspondence

* Section 2.2:
  `fderiv_comp_solution_predictor`, `gradient_comp_solution_predictor`,
  `inner_gradient_comp_solution_predictor`, `fderiv_poLoss`, `gradient_poLoss`.
* Section 3.1 (`\label{property:kkt}`, Property 3.5):
  `unique_kktMultiplier_of_assumption2`, `isInternalSolution_of_gradient_mem_gradientCone`,
  `gradient_mem_gradientCone_of_isInternalSolution`,
  `isInternalSolution_iff_gradient_mem_gradientCone`,
  `existsUnique_kktMultiplier_of_isInternalSolution`.
* Section 3.1 & Appendix A (`\label{lemma:null space}`, Lemma 3.7; `\label{theorem:zg}`,
  Theorem 3.8):
  `inner_fderiv_solution_eq_zero_of_mem_activeIndices`,
  `inner_fderiv_solution_eq_zero_of_mem_gradientConeSpan`,
  `adjoint_fderiv_solution_eq_zero_of_mem_gradientConeSpan`,
  `inner_rightDeriv_eq_zero_of_strictComplementarySlackness`,
  `fderiv_theta_eq_zero_of_gradient_mem_gradientConeSpan`,
  `gradient_theta_eq_zero_of_gradient_mem_gradientConeSpan`,
  `gradient_theta_eq_zero_forall_of_gradientConeSpan_eq_top`.
* Appendix B (Equality constraints, lines 619–629):
  `feasibleSet_cons_eq_inter`, `isKKTMultiplier_drop_neg_eqCon_of_lt`,
  `hasStrictComplementarySlackness_drop_neg_eqCon_of_lt`,
  `isInternalSolution_drop_neg_eqCon_of_lt`, `exists_reduced_eqCon_of_ne`,
  `inner_fderiv_solution_eqCon_eq_zero`, `gradient_theta_eq_zero_eqCon`.

## Formalization Notes

No mathematical discrepancies arise in the results proved in this module; see
`Papers/arxiv_2307_16304/Sensitivity.lean` and `README.md#formalization-notes` for parametric
KKT sensitivity analysis and the omitted second-order sufficient condition in Lemma 3.6.
-/

public section

namespace Papers.arxiv_2307_16304

open Filter Set Finset InnerProductSpace
open scoped Topology Gradient RealInnerProductSpace BigOperators

/-! ### Section 2.2: Chain Rule Decomposition and Task Loss Differentiation -/

/-- Three-factor Fréchet derivative chain rule for the composite Predict-and-Optimize sample
objective $\theta' \mapsto f(x^\ast(\phi_{\theta'}(o)), w)$ at model parameter $\theta$. -/
theorem fderiv_comp_solution_predictor {n : ℕ} {Θ O W : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : EuclideanSpace ℝ (Fin n) → W → ℝ) (xStar : W → EuclideanSpace ℝ (Fin n))
    (φ : Θ → O → W) (θ : Θ) (o : O) (w : W)
    (hf : DifferentiableAt ℝ (fun x ↦ f x w) (xStar (φ θ o)))
    (hx : DifferentiableAt ℝ xStar (φ θ o))
    (hφ : DifferentiableAt ℝ (fun θ' ↦ φ θ' o) θ) :
    fderiv ℝ (fun θ' ↦ f (xStar (φ θ' o)) w) θ =
      (fderiv ℝ (fun x ↦ f x w) (xStar (φ θ o))).comp
        ((fderiv ℝ xStar (φ θ o)).comp (fderiv ℝ (fun θ' ↦ φ θ' o) θ)) := by
  change fderiv ℝ (((fun x ↦ f x w) ∘ xStar) ∘ fun θ' ↦ φ θ' o) θ = _
  rw [fderiv_comp θ (hf.comp (φ θ o) hx) hφ, fderiv_comp (φ θ o) hf hx]; rfl

/-- Directional inner-product form of the three-factor chain rule for the gradient
$\nabla_\theta f(x^\ast(\phi_\theta(o)), w)$ on a complete inner product parameter space. -/
theorem inner_gradient_comp_solution_predictor {n : ℕ} {Θ O W : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : EuclideanSpace ℝ (Fin n) → W → ℝ) (xStar : W → EuclideanSpace ℝ (Fin n))
    (φ : Θ → O → W) (θ dθ : Θ) (o : O) (w : W)
    (hf : DifferentiableAt ℝ (fun x ↦ f x w) (xStar (φ θ o)))
    (hx : DifferentiableAt ℝ xStar (φ θ o))
    (hφ : DifferentiableAt ℝ (fun θ' ↦ φ θ' o) θ) :
    ⟪∇ (fun θ' ↦ f (xStar (φ θ' o)) w) θ, dθ⟫_ℝ =
      ⟪∇ (fun x ↦ f x w) (xStar (φ θ o)),
        fderiv ℝ xStar (φ θ o) (fderiv ℝ (fun θ' ↦ φ θ' o) θ dθ)⟫_ℝ := by
  change toDual ℝ Θ (∇ (fun θ' ↦ f (xStar (φ θ' o)) w) θ) dθ =
    toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ (fun x ↦ f x w) (xStar (φ θ o)))
      (fderiv ℝ xStar (φ θ o) (fderiv ℝ (fun θ' ↦ φ θ' o) θ dθ))
  simp only [gradient, LinearIsometryEquiv.apply_symm_apply]
  rw [fderiv_comp_solution_predictor f xStar φ θ o w hf hx hφ]; rfl

/-- Adjoint-operator form of the three-factor chain rule for the Riesz gradient
$\nabla_\theta f(x^\ast(\phi_\theta(o)), w)$ when $\Theta$ and $W$ are finite-dimensional inner
product spaces. -/
theorem gradient_comp_solution_predictor {n : ℕ} {Θ O W : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (f : EuclideanSpace ℝ (Fin n) → W → ℝ) (xStar : W → EuclideanSpace ℝ (Fin n))
    (φ : Θ → O → W) (θ : Θ) (o : O) (w : W)
    (hf : DifferentiableAt ℝ (fun x ↦ f x w) (xStar (φ θ o)))
    (hx : DifferentiableAt ℝ xStar (φ θ o))
    (hφ : DifferentiableAt ℝ (fun θ' ↦ φ θ' o) θ) :
    ∇ (fun θ' ↦ f (xStar (φ θ' o)) w) θ =
      (fderiv ℝ (fun θ' ↦ φ θ' o) θ).adjoint
        ((fderiv ℝ xStar (φ θ o)).adjoint (∇ (fun x ↦ f x w) (xStar (φ θ o)))) := by
  have : CompleteSpace Θ := FiniteDimensional.completeSpace ℝ Θ
  refine ext_inner_right ℝ fun dθ ↦ ?_
  rw [inner_gradient_comp_solution_predictor f xStar φ θ dθ o w hf hx hφ,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]

/-- Fréchet derivative of the empirical Predict-and-Optimize task loss `poLoss D f xStar φ` at
parameter $\theta$, decomposed via the three-factor chain rule over each sample
$(o, w) \in \mathcal{D}$. -/
theorem fderiv_poLoss {n : ℕ} {Θ O W : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : Finset (O × W)) (f : EuclideanSpace ℝ (Fin n) → W → ℝ)
    (xStar : W → EuclideanSpace ℝ (Fin n)) (φ : Θ → O → W) (θ : Θ)
    (hf : ∀ ow ∈ D, DifferentiableAt ℝ (fun x ↦ f x ow.2) (xStar (φ θ ow.1)))
    (hx : ∀ ow ∈ D, DifferentiableAt ℝ xStar (φ θ ow.1))
    (hφ : ∀ ow ∈ D, DifferentiableAt ℝ (fun θ' ↦ φ θ' ow.1) θ) :
    fderiv ℝ (poLoss D f xStar φ) θ =
      -(1 / (D.card : ℝ)) • ∑ ow ∈ D,
        (fderiv ℝ (fun x ↦ f x ow.2) (xStar (φ θ ow.1))).comp
          ((fderiv ℝ xStar (φ θ ow.1)).comp (fderiv ℝ (fun θ' ↦ φ θ' ow.1) θ)) := by
  have hsum : HasFDerivAt (fun θ' ↦ ∑ ow ∈ D, f (xStar (φ θ' ow.1)) ow.2)
      (∑ ow ∈ D, (fderiv ℝ (fun x ↦ f x ow.2) (xStar (φ θ ow.1))).comp
        ((fderiv ℝ xStar (φ θ ow.1)).comp (fderiv ℝ (fun θ' ↦ φ θ' ow.1) θ))) θ :=
    HasFDerivAt.fun_sum fun ow how ↦ by
      rw [← fderiv_comp_solution_predictor f xStar φ θ ow.1 ow.2 (hf ow how) (hx ow how)
        (hφ ow how)]
      exact (((hf ow how).comp (φ θ ow.1) (hx ow how)).comp θ (hφ ow how)).hasFDerivAt
  have hloss : HasFDerivAt (poLoss D f xStar φ)
      (-(1 / (D.card : ℝ)) • ∑ ow ∈ D,
        (fderiv ℝ (fun x ↦ f x ow.2) (xStar (φ θ ow.1))).comp
          ((fderiv ℝ xStar (φ θ ow.1)).comp (fderiv ℝ (fun θ' ↦ φ θ' ow.1) θ))) θ :=
    hsum.const_mul (-(1 / (D.card : ℝ)))
  exact hloss.fderiv

/-- Gradient of the empirical Predict-and-Optimize task loss `poLoss D f xStar φ` at parameter
$\theta$ on a complete inner product space $\Theta$. -/
theorem gradient_poLoss {n : ℕ} {Θ O W : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : Finset (O × W)) (f : EuclideanSpace ℝ (Fin n) → W → ℝ)
    (xStar : W → EuclideanSpace ℝ (Fin n)) (φ : Θ → O → W) (θ : Θ)
    (hf : ∀ ow ∈ D, DifferentiableAt ℝ (fun x ↦ f x ow.2) (xStar (φ θ ow.1)))
    (hx : ∀ ow ∈ D, DifferentiableAt ℝ xStar (φ θ ow.1))
    (hφ : ∀ ow ∈ D, DifferentiableAt ℝ (fun θ' ↦ φ θ' ow.1) θ) :
    ∇ (poLoss D f xStar φ) θ =
      -(1 / (D.card : ℝ)) • ∑ ow ∈ D, ∇ (fun θ' ↦ f (xStar (φ θ' ow.1)) ow.2) θ := by
  have hsum : HasGradientAt (fun θ' ↦ ∑ ow ∈ D, f (xStar (φ θ' ow.1)) ow.2)
      (∑ ow ∈ D, ∇ (fun θ' ↦ f (xStar (φ θ' ow.1)) ow.2) θ) θ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    refine HasFDerivAt.fun_sum fun ow how ↦ ?_
    rw [← hasGradientAt_iff_hasFDerivAt]
    exact (((hf ow how).comp (φ θ ow.1) (hx ow how)).comp θ (hφ ow how)).hasGradientAt
  have hmul : HasFDerivAt (poLoss D f xStar φ)
      (toDual ℝ Θ (-(1 / (D.card : ℝ)) •
        ∑ ow ∈ D, ∇ (fun θ' ↦ f (xStar (φ θ' ow.1)) ow.2) θ)) θ := by
    rw [map_smul]
    exact (hasGradientAt_iff_hasFDerivAt.1 hsum).const_mul (-(1 / (D.card : ℝ)))
  exact (hasGradientAt_iff_hasFDerivAt.2 hmul).gradient

/-! ### Section 3.1: KKT Multiplier Uniqueness and Gradient-Cone Optimality Characterization -/

private lemma sum_active_smul_eq_sum {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    [DecidablePred fun i : Fin l ↦ i ∈ activeIndices g x]
    (α : Fin l → ℝ) (v : Fin l → EuclideanSpace ℝ (Fin n))
    (hzero : ∀ i, i ∉ activeIndices g x → α i = 0) :
    (∑ i : activeIndices g x, α i.1 • v i.1) = ∑ i : Fin l, α i • v i := by
  have hi : ∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i ∉ activeIndices g x), α i • v i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hzero i (Finset.mem_filter.1 hi).2, zero_smul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin l ↦ i ∈ activeIndices g x),
    hi, add_zero]
  exact (Finset.sum_subtype (Finset.univ.filter (fun i : Fin l ↦ i ∈ activeIndices g x))
    (p := fun i : Fin l ↦ i ∈ activeIndices g x) (fun _ ↦ by simp) (fun i ↦ α i • v i)).symm

/-- Under the active-constraint linear independence assumption `SatisfiesAssumption2 g`, the KKT
multiplier vector $\alpha \in \mathbb{R}^l$ at any $(x, \hat{w})$ is unique. -/
theorem unique_kktMultiplier_of_assumption2 {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {what : W} {α₁ α₂ : Fin l → ℝ}
    (hg : SatisfiesAssumption2 g)
    (h₁ : IsKKTMultiplier f g x what α₁) (h₂ : IsKKTMultiplier f g x what α₂) :
    α₁ = α₂ := by
  classical
  have hzero : ∀ i, i ∉ activeIndices g x → (α₁ - α₂) i = 0 := fun i hi ↦ by
    simp [h₁.eq_zero_of_not_mem_activeIndices hi, h₂.eq_zero_of_not_mem_activeIndices hi]
  have hsum : ∑ i : activeIndices g x, (α₁ - α₂) i.1 • constraintNormal g i.1 x = 0 := by
    rw [sum_active_smul_eq_sum (α₁ - α₂) (fun i ↦ constraintNormal g i x) hzero]
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, ← h₁.2.2.2, ← h₂.2.2.2, sub_self]
  have hli := Fintype.linearIndependent_iff.1 (hg.2 x h₁.1)
    (fun i : activeIndices g x ↦ (α₁ - α₂) i.1) hsum
  ext i
  by_cases hi : i ∈ activeIndices g x
  · exact sub_eq_zero.1 (hli ⟨i, hi⟩)
  · exact sub_eq_zero.1 (hzero i hi)

private lemma hasDerivAt_line {n : ℕ} (x v : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ x + t • v) v t₀ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ) • v) t₀ := (hasDerivAt_id t₀).smul_const v
  rw [one_smul] at h1
  exact h1.const_add x

private lemma hasDerivAt_comp_line {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} (hd : DifferentiableAt ℝ h x) :
    HasDerivAt (fun t : ℝ ↦ h (x + t • v)) ⟪∇ h x, v⟫_ℝ 0 := by
  have hdf : HasFDerivAt h (toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ h x)) x :=
    hasGradientAt_iff_hasFDerivAt.1 hd.hasGradientAt
  have h0 : x + (0 : ℝ) • v = x := by simp
  have hc : HasDerivAt (h ∘ fun t : ℝ ↦ x + t • v)
      (toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ h x) v) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (h0.symm ▸ hdf) (hasDerivAt_line x v 0)
  exact hc

private lemma deriv_le_of_hasDerivAt_of_eventually_le {φ : ℝ → ℝ} {d c : ℝ}
    (hφ : HasDerivAt φ d 0) (hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), φ t - φ 0 ≤ t * c) :
    d ≤ c := by
  have hsl : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    refine ((hasDerivAt_iff_tendsto_slope.1 hφ).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _; simp [slope_def_field]
  refine le_of_tendsto hsl ?_
  filter_upwards [hle, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
  exact (div_le_iff₀ ht0).2 (by linarith)

/-- First-order global underestimator inequality for a differentiable convex function on
$\mathbb{R}^n$: $\langle \nabla h(x), y - x \rangle \le h(y) - h(x)$. -/
private lemma inner_gradient_sub_le_of_convexOn {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ h) (hdiff : DifferentiableAt ℝ h x) :
    ⟪∇ h x, y - x⟫_ℝ ≤ h y - h x := by
  refine deriv_le_of_hasDerivAt_of_eventually_le (hasDerivAt_comp_line hdiff) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by rw [sub_smul, one_smul, smul_sub]; abel
  have hle : h (x + t • (y - x)) ≤ (1 - t) * h x + t * h y := by
    rw [hcomb]
    simpa [smul_eq_mul] using
      hconv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have h0 : x + (0 : ℝ) • (y - x) = x := by simp
  rw [h0]; linarith

/-- First-order global overestimator inequality for a differentiable concave function on
$\mathbb{R}^n$: $h(y) - h(x) \le \langle \nabla h(x), y - x \rangle$. -/
private lemma sub_le_inner_gradient_of_concaveOn {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hconc : ConcaveOn ℝ Set.univ h) (hdiff : DifferentiableAt ℝ h x) :
    h y - h x ≤ ⟪∇ h x, y - x⟫_ℝ := by
  have hneg := inner_gradient_sub_le_of_convexOn (y := y) hconc.neg hdiff.neg
  have hgrad : ∇ (fun z ↦ -h z) x = -∇ h x := by
    have hd : HasGradientAt (fun z ↦ -h z) (-∇ h x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact (hasGradientAt_iff_hasFDerivAt.1 hdiff.hasGradientAt).neg
    exact hd.gradient
  change ⟪∇ (fun z ↦ -h z) x, y - x⟫_ℝ ≤ -h y - -h x at hneg
  rw [hgrad, inner_neg_left] at hneg; linarith

/-- Sufficiency direction of the gradient-cone characterization: if $y \mapsto f(y, \hat{w})$ is
concave and differentiable at $x \in \mathcal{C}$, each constraint $g_i$ is convex and
differentiable at $x$, and $\nabla_x f(x, \hat{w}) \in G(x)$, then $x$ is an optimal solution of
the internal optimization problem. -/
theorem isInternalSolution_of_gradient_mem_gradientCone {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {what : W} {x : EuclideanSpace ℝ (Fin n)}
    (hf_conc : ConcaveOn ℝ Set.univ (fun y ↦ f y what))
    (hf_diff : DifferentiableAt ℝ (fun y ↦ f y what) x)
    (hg : ∀ i : Fin l, ConvexOn ℝ Set.univ (g i) ∧ DifferentiableAt ℝ (g i) x)
    (hx : x ∈ feasibleSet g)
    (hcone : ∇ (fun y ↦ f y what) x ∈ gradientCone g x) :
    IsInternalSolution f g what x := by
  rcases hcone with ⟨α, hα_nonneg, hα_inact, hgrad⟩
  refine ⟨hx, fun y hy ↦ ?_⟩
  have hle := sub_le_inner_gradient_of_concaveOn (y := y) hf_conc hf_diff
  have hinner_nonpos : ⟪∇ (fun z ↦ f z what) x, y - x⟫_ℝ ≤ 0 := by
    rw [hgrad, sum_inner]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [real_inner_smul_left]
    by_cases hi : i ∈ activeIndices g x
    · have hg_le := inner_gradient_sub_le_of_convexOn (y := y) (hg i).1 (hg i).2
      rw [mem_activeIndices_iff.1 hi, sub_zero] at hg_le
      exact mul_nonpos_of_nonneg_of_nonpos (hα_nonneg i) (hg_le.trans (hy i))
    · rw [hα_inact i hi, zero_mul]
  linarith

/-- Necessity direction of the gradient-cone characterization: under `SatisfiesAssumption1 f` and
`SatisfiesAssumption2 g`, any internal optimal solution $x \in \arg\max_{y \in \mathcal{C}}
f(y, \hat{w})$ satisfies $\nabla_x f(x, \hat{w}) \in G(x)$. -/
theorem gradient_mem_gradientCone_of_isInternalSolution {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {what : W} {x : EuclideanSpace ℝ (Fin n)}
    (hf : SatisfiesAssumption1 f) (hg : SatisfiesAssumption2 g)
    (hsol : IsInternalSolution f g what x) :
    ∇ (fun y ↦ f y what) x ∈ gradientCone g x := by
  classical
  let A := activeIndices g x
  have hx : x ∈ feasibleSet g := hsol.1
  have hf_diff : DifferentiableAt ℝ (fun y ↦ f y what) x :=
    (hf what).2.contDiffAt.differentiableAt (by norm_num)
  have hstrict_dir : ∀ v : EuclideanSpace ℝ (Fin n),
      (∀ i : A, ⟪constraintNormal g i.1 x, v⟫_ℝ < 0) →
      ⟪∇ (fun y ↦ f y what) x, v⟫_ℝ ≤ 0 := by
    intro v hv
    have hfeas_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • v ∈ feasibleSet g := by
      rw [eventually_nhdsWithin_iff]
      have hall : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ i : Fin l, 0 < t → g i (x + t • v) ≤ 0 := by
        refine Filter.eventually_all.2 fun i ↦ ?_
        by_cases hi : i ∈ A
        · have hcomp := hasDerivAt_comp_line (v := v) ((hg.1 i).2 x)
          have hsl := (hasDerivAt_iff_tendsto_slope.1 hcomp).eventually (Iio_mem_nhds (hv ⟨i, hi⟩))
          rw [eventually_nhdsWithin_iff] at hsl
          filter_upwards [hsl] with t ht htpos
          have hslt : (g i (x + t • v) - g i x) / t < 0 := by
            simpa [slope_def_field] using ht (ne_of_gt htpos)
          rw [mem_activeIndices_iff.1 hi, sub_zero, div_lt_iff₀ htpos, zero_mul] at hslt
          exact hslt.le
        · have hneg : g i (x + (0 : ℝ) • v) < 0 := by simpa using lt_of_le_of_ne (hx i) hi
          have hcont : ContinuousAt (fun t : ℝ ↦ g i (x + t • v)) 0 :=
            (hasDerivAt_comp_line (v := v) ((hg.1 i).2 x)).continuousAt
          filter_upwards [hcont.eventually (Iio_mem_nhds hneg)] with t ht _ using ht.le
      filter_upwards [hall] with t ht htpos i using ht i htpos
    refine deriv_le_of_hasDerivAt_of_eventually_le (c := 0) (hasDerivAt_comp_line hf_diff) ?_
    filter_upwards [hfeas_ev] with t htfeas
    have h0 : x + (0 : ℝ) • v = x := by simp
    rw [h0, mul_zero, sub_nonpos]; exact hsol.2 _ htfeas
  let T : (A → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun c ↦ ∑ i : A, c i • constraintNormal g i.1 x
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [mul_smul, Finset.smul_sum] }
  have hT_ker : LinearMap.ker T = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun c hc ↦
      funext (Fintype.linearIndependent_iff.1 (hg.2 x hx) c hc)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective T hT_ker
  let φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    (∑ j : A, -(LinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) j)).comp L
  let u : EuclideanSpace ℝ (Fin n) := (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    φ.toContinuousLinearMap
  have hu_neg : ∀ i : A, ⟪constraintNormal g i.1 x, u⟫_ℝ = -1 := fun i ↦ by
    rw [real_inner_comm]
    change (toDual ℝ (EuclideanSpace ℝ (Fin n))) u (constraintNormal g i.1 x) = -1
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hTi : T (Pi.single i (1 : ℝ)) = constraintNormal g i.1 x := by
      change ∑ j : A, (Pi.single i (1 : ℝ) : A → ℝ) j • constraintNormal g j.1 x =
        constraintNormal g i.1 x
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi'; exact (hi' (Finset.mem_univ i)).elim
    change φ (constraintNormal g i.1 x) = -1
    rw [← hTi]
    have hLTi : L (T (Pi.single i (1 : ℝ))) = Pi.single i (1 : ℝ) :=
      congr_arg (fun f : (A → ℝ) →ₗ[ℝ] (A → ℝ) ↦ f (Pi.single i 1)) hL
    dsimp [φ]; rw [hLTi]; simp [LinearMap.sum_apply, Pi.single_apply]
  have hforall_nonneg : ∀ d : EuclideanSpace ℝ (Fin n),
      (∀ i : A, 0 ≤ toDual ℝ _ (constraintNormal g i.1 x) d) →
      0 ≤ toDual ℝ _ (∇ (fun y ↦ f y what) x) d := by
    intro d hd
    have hle_eps : ∀ ε > (0 : ℝ),
        ⟪∇ (fun y ↦ f y what) x, -d⟫_ℝ + ε * ⟪∇ (fun y ↦ f y what) x, u⟫_ℝ ≤ 0 := by
      intro ε hε
      have h1 := hstrict_dir (-d + ε • u) fun i ↦ by
        rw [inner_add_right, inner_neg_right, real_inner_smul_right, hu_neg i]
        have hdi : 0 ≤ ⟪constraintNormal g i.1 x, d⟫_ℝ := hd i
        linarith
      rwa [inner_add_right, real_inner_smul_right] at h1
    have htend : Tendsto
        (fun ε : ℝ ↦ ⟪∇ (fun y ↦ f y what) x, -d⟫_ℝ + ε * ⟪∇ (fun y ↦ f y what) x, u⟫_ℝ)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪∇ (fun y ↦ f y what) x, -d⟫_ℝ) := by
      have hc : Continuous (fun ε : ℝ ↦
          ⟪∇ (fun y ↦ f y what) x, -d⟫_ℝ + ε * ⟪∇ (fun y ↦ f y what) x, u⟫_ℝ) :=
        continuous_const.add (continuous_id.mul continuous_const)
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    have hnonpos : ⟪∇ (fun y ↦ f y what) x, -d⟫_ℝ ≤ 0 := by
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε using hle_eps ε hε
    rw [inner_neg_right] at hnonpos
    change 0 ≤ ⟪∇ (fun y ↦ f y what) x, d⟫_ℝ; linarith
  obtain ⟨c, hc_nonneg, hcsum⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg
    (fun i : A ↦ toDual ℝ _ (constraintNormal g i.1 x))
    (toDual ℝ _ (∇ (fun y ↦ f y what) x)) hforall_nonneg
  let α : Fin l → ℝ := fun i ↦ if hi : i ∈ A then c ⟨i, hi⟩ else 0
  have hα_nonneg : ∀ i, 0 ≤ α i := fun i ↦ by
    dsimp [α]; split_ifs with hi
    · exact hc_nonneg ⟨i, hi⟩
    · exact le_rfl
  have hα_inact : ∀ i, i ∉ activeIndices g x → α i = 0 := fun i hi ↦
    dite_eq_right_iff.2 fun h ↦ (hi h).elim
  refine ⟨α, hα_nonneg, hα_inact, ?_⟩
  rw [← sum_active_smul_eq_sum α (fun i ↦ constraintNormal g i x) hα_inact]
  have hsum_eq : (∑ i : A, α i.1 • constraintNormal g i.1 x) =
      ∑ i : A, c i • constraintNormal g i.1 x :=
    Finset.sum_congr rfl fun i _ ↦ by simp [α, i.2]
  rw [hsum_eq]
  apply (toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  simpa [map_sum, map_smul] using hcsum.symm

/-- Gradient-cone characterization of internal optimal solutions: under `SatisfiesAssumption1 f`
and `SatisfiesAssumption2 g`, a feasible point $x \in \mathcal{C}$ solves the internal optimization
problem $\arg\max_{y \in \mathcal{C}} f(y, \hat{w})$ if and only if the internal objective gradient
$\nabla_x f(x, \hat{w})$ lies in the gradient cone $G(x)$. -/
theorem isInternalSolution_iff_gradient_mem_gradientCone {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {what : W} {x : EuclideanSpace ℝ (Fin n)}
    (hf : SatisfiesAssumption1 f) (hg : SatisfiesAssumption2 g)
    (hx : x ∈ feasibleSet g) :
    IsInternalSolution f g what x ↔ ∇ (fun y ↦ f y what) x ∈ gradientCone g x :=
  ⟨gradient_mem_gradientCone_of_isInternalSolution hf hg,
    isInternalSolution_of_gradient_mem_gradientCone (hf what).1
      ((hf what).2.contDiffAt.differentiableAt (by norm_num))
      (fun i ↦ ⟨(hg.1 i).1, (hg.1 i).2 x⟩) hx⟩

/-- Under `SatisfiesAssumption1 f` and `SatisfiesAssumption2 g`, every internal optimal solution
$x$ at parameter $\hat{w}$ admits a unique KKT multiplier vector $\alpha \in \mathbb{R}^l$. -/
theorem existsUnique_kktMultiplier_of_isInternalSolution {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {what : W} {x : EuclideanSpace ℝ (Fin n)}
    (hf : SatisfiesAssumption1 f) (hg : SatisfiesAssumption2 g)
    (hsol : IsInternalSolution f g what x) :
    ∃! α : Fin l → ℝ, IsKKTMultiplier f g x what α := by
  obtain ⟨α, hα_nonneg, hα_inact, hgrad⟩ :=
    gradient_mem_gradientCone_of_isInternalSolution hf hg hsol
  have hkkt : IsKKTMultiplier f g x what α := by
    refine ⟨hsol.1, hα_nonneg, fun i ↦ ?_, hgrad⟩
    by_cases hi : i ∈ activeIndices g x
    · rw [mem_activeIndices_iff.1 hi, mul_zero]
    · rw [hα_inact i hi, zero_mul]
  exact ⟨α, hkkt, fun α' hα' ↦ unique_kktMultiplier_of_assumption2 hg hα' hkkt⟩

/-! ### Section 3.1 & Appendix A: Left Null Space of the Solution Jacobian and Zero-Gradient -/

/-- If $x^\ast(w)$ remains feasible for $w$ in a neighborhood of $\hat{w}$, $x^\ast$ is Fréchet
differentiable at $\hat{w}$, and constraint $i \in I(x^\ast(\hat{w}))$ is active and
differentiable at $\hat{x} = x^\ast(\hat{w})$, then the active constraint normal $n_i(\hat{x})$ is
orthogonal to the directional derivative $D_{\hat{w}} x^\ast(\hat{w})\, dw$ for every perturbation
$dw$. -/
theorem inner_fderiv_solution_eq_zero_of_mem_activeIndices {n l : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : W → EuclideanSpace ℝ (Fin n)} {what : W} {i : Fin l}
    (hfeas : ∀ᶠ w in 𝓝 what, xStar w ∈ feasibleSet g)
    (hi : i ∈ activeIndices g (xStar what))
    (hgi : DifferentiableAt ℝ (g i) (xStar what))
    (hx : DifferentiableAt ℝ xStar what) (dw : W) :
    ⟪constraintNormal g i (xStar what), fderiv ℝ xStar what dw⟫_ℝ = 0 := by
  have hmax : IsLocalMax (fun w ↦ g i (xStar w)) what := by
    filter_upwards [hfeas] with w hw
    rw [mem_activeIndices_iff.1 hi]; exact hw i
  have hcomp : HasFDerivAt (fun w ↦ g i (xStar w))
      ((toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ (g i) (xStar what))).comp
        (fderiv ℝ xStar what)) what :=
    (hasGradientAt_iff_hasFDerivAt.1 hgi.hasGradientAt).comp what hx.hasFDerivAt
  have hzero : fderiv ℝ (fun w ↦ g i (xStar w)) what = 0 := hmax.fderiv_eq_zero
  rw [hcomp.fderiv] at hzero
  exact congr_arg (fun L : StrongDual ℝ W ↦ L dw) hzero

/-- The linear span $\mathcal{N}(\hat{x}) = \mathrm{span}\{n_i(\hat{x}) \mid i \in I(\hat{x})\}$ of
the active constraint normals at $\hat{x} = x^\ast(\hat{w})$ is orthogonal to every image vector of
the solution Fréchet derivative $D_{\hat{w}} x^\ast(\hat{w})$ whenever $x^\ast$ is differentiable
at $\hat{w}$. -/
theorem inner_fderiv_solution_eq_zero_of_mem_gradientConeSpan {n l : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : W → EuclideanSpace ℝ (Fin n)} {what : W}
    (hg : ∀ i ∈ activeIndices g (xStar what), DifferentiableAt ℝ (g i) (xStar what))
    (hfeas : ∀ᶠ w in 𝓝 what, xStar w ∈ feasibleSet g)
    (hx : DifferentiableAt ℝ xStar what)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ gradientConeSpan g (xStar what)) (dw : W) :
    ⟪v, fderiv ℝ xStar what dw⟫_ℝ = 0 := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨i, hi, rfl⟩
    exact inner_fderiv_solution_eq_zero_of_mem_activeIndices hfeas hi (hg i hi) hx dw
  | zero => exact inner_zero_left _
  | add u₁ u₂ _ _ hu₁ hu₂ => rw [inner_add_left, hu₁, hu₂, add_zero]
  | smul r u _ hu => rw [real_inner_smul_left, hu, mul_zero]

/-- Adjoint formulation of the left-null-space property: on a finite-dimensional inner product
parameter space $W$, when $x^\ast$ is differentiable at $\hat{w}$, the active-normal span
$\mathcal{N}(\hat{x})$ is contained in the kernel of $(D_{\hat{w}} x^\ast(\hat{w}))^\ast$. -/
theorem adjoint_fderiv_solution_eq_zero_of_mem_gradientConeSpan {n l : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : W → EuclideanSpace ℝ (Fin n)} {what : W}
    (hg : SatisfiesAssumption2 g)
    (hfeas : ∀ᶠ w in 𝓝 what, xStar w ∈ feasibleSet g)
    (hx : DifferentiableAt ℝ xStar what)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ gradientConeSpan g (xStar what)) :
    (fderiv ℝ xStar what).adjoint v = 0 := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  refine ext_inner_right ℝ fun dw ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left,
    inner_fderiv_solution_eq_zero_of_mem_gradientConeSpan
      (fun i _ ↦ (hg.1 i).2 (xStar what)) hfeas hx hv dw]

/-- One-sided right directional derivative formulation of the left-null-space lemma: if the ray
$t \mapsto x^\ast(\hat{w} + t \cdot dw)$ has right derivative $d$ at $t = 0^+$, admits KKT
multipliers $\alpha(\hat{w} + t \cdot dw)$ for $t \ge 0$ near $0$ that are right-continuous at
$t = 0^+$, and satisfies strict complementary slackness $\alpha_i(\hat{w}) > 0$ for all
$i \in I(\hat{x})$ at $\hat{x} = x^\ast(\hat{w})$, then $\langle n_i(\hat{x}), d \rangle = 0$ for
every $i \in I(\hat{x})$ and $\langle v, d \rangle = 0$ for every $v \in \mathcal{N}(\hat{x})$. -/
theorem inner_rightDeriv_eq_zero_of_strictComplementarySlackness {n l : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : W → EuclideanSpace ℝ (Fin n)} {αMap : W → Fin l → ℝ}
    {what dw : W} {d : EuclideanSpace ℝ (Fin n)}
    (hd : HasDerivWithinAt (fun t : ℝ ↦ xStar (what + t • dw)) d (Set.Ici 0) 0)
    (hg : ∀ i ∈ activeIndices g (xStar what), DifferentiableAt ℝ (g i) (xStar what))
    (hkkt : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ),
      IsKKTMultiplier f g (xStar (what + t • dw)) (what + t • dw) (αMap (what + t • dw)))
    (hstrict : HasStrictComplementarySlackness f g (xStar what) what (αMap what))
    (hα_cont : ∀ i ∈ activeIndices g (xStar what),
      ContinuousWithinAt (fun t : ℝ ↦ αMap (what + t • dw) i) (Set.Ici 0) 0) :
    (∀ i ∈ activeIndices g (xStar what), ⟪constraintNormal g i (xStar what), d⟫_ℝ = 0) ∧
    ∀ v ∈ gradientConeSpan g (xStar what), ⟪v, d⟫_ℝ = 0 := by
  have hact : ∀ i ∈ activeIndices g (xStar what),
      ⟪constraintNormal g i (xStar what), d⟫_ℝ = 0 := by
    intro i hi
    have h0 : what + (0 : ℝ) • dw = what := by simp
    have hgi : HasFDerivAt (g i)
        (toDual ℝ (EuclideanSpace ℝ (Fin n)) (constraintNormal g i (xStar what)))
        (xStar (what + (0 : ℝ) • dw)) := by
      rw [h0]; exact hasGradientAt_iff_hasFDerivAt.1 (hg i hi).hasGradientAt
    have hcomp : HasDerivWithinAt ((g i) ∘ fun t : ℝ ↦ xStar (what + t • dw))
        (toDual ℝ (EuclideanSpace ℝ (Fin n)) (constraintNormal g i (xStar what)) d)
        (Set.Ici 0) 0 := HasFDerivAt.comp_hasDerivWithinAt 0 hgi hd
    have hpos_ev : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), 0 < αMap (what + t • dw) i :=
      (hα_cont i hi).eventually (Ioi_mem_nhds (by dsimp only; rw [h0]; exact hstrict.2 i hi))
    have hgi_zero : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), g i (xStar (what + t • dw)) = 0 := by
      filter_upwards [hkkt, hpos_ev] with t hkt hpt
      exact (mul_eq_zero.1 (hkt.2.2.1 i)).resolve_left hpt.ne'
    have hconst : HasDerivWithinAt (fun t : ℝ ↦ g i (xStar (what + t • dw))) 0 (Set.Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).congr_of_eventuallyEq hgi_zero
        (by rw [h0]; exact mem_activeIndices_iff.1 hi)
    exact (uniqueDiffOn_Ici 0 0 (Set.mem_Ici.2 le_rfl)).eq_deriv _ hcomp hconst
  refine ⟨hact, fun v hv ↦ ?_⟩
  induction hv using Submodule.span_induction with
  | mem u hu => rcases hu with ⟨i, hi, rfl⟩; exact hact i hi
  | zero => exact inner_zero_left _
  | add u₁ u₂ _ _ hu₁ hu₂ => rw [inner_add_left, hu₁, hu₂, add_zero]
  | smul r u _ hu => rw [real_inner_smul_left, hu, mul_zero]

/-- The Zero-Gradient Theorem (Fréchet derivative form): if $x^\ast(w')$ solves the internal
problem for $w'$ near $\hat{w} = \phi_\theta(o)$ and the true objective gradient
$\nabla_x f(\hat{x}, w)$ at $\hat{x} = x^\ast(\hat{w})$ lies in the linear span
$\mathcal{N}(\hat{x})$ of the active constraint normals, then the composite parameter Fréchet
derivative $D_\theta (f(x^\ast(\phi_\theta(o)), w))$ vanishes at $\theta$. -/
theorem fderiv_theta_eq_zero_of_gradient_mem_gradientConeSpan {n l : ℕ} {Θ O W : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : W → EuclideanSpace ℝ (Fin n)} {φ : Θ → O → W} {θ : Θ} {o : O} {w : W}
    (hg : SatisfiesAssumption2 g)
    (hsol : ∀ᶠ w' in 𝓝 (φ θ o), IsInternalSolution f g w' (xStar w'))
    (hf : DifferentiableAt ℝ (fun x ↦ f x w) (xStar (φ θ o)))
    (hx : DifferentiableAt ℝ xStar (φ θ o))
    (hφ : DifferentiableAt ℝ (fun θ' ↦ φ θ' o) θ)
    (hmem : ∇ (fun x ↦ f x w) (xStar (φ θ o)) ∈ gradientConeSpan g (xStar (φ θ o))) :
    fderiv ℝ (fun θ' ↦ f (xStar (φ θ' o)) w) θ = 0 := by
  rw [fderiv_comp_solution_predictor f xStar φ θ o w hf hx hφ]; ext dθ
  simp only [ContinuousLinearMap.comp_apply, zero_apply]
  rw [(hasGradientAt_iff_hasFDerivAt.1 hf.hasGradientAt).fderiv]
  exact inner_fderiv_solution_eq_zero_of_mem_gradientConeSpan
    (fun i _ ↦ (hg.1 i).2 (xStar (φ θ o))) (hsol.mono fun _ hw ↦ hw.1) hx hmem
    (fderiv ℝ (fun θ' ↦ φ θ' o) θ dθ)

/-- The Zero-Gradient Theorem (Riesz gradient form): on a complete inner product parameter space
$\Theta$, if $x^\ast(w')$ solves the internal problem for $w'$ near $\hat{w} = \phi_\theta(o)$ and
$\nabla_x f(\hat{x}, w) \in \mathcal{N}(\hat{x})$ at $\hat{x} = x^\ast(\hat{w})$, then the
parameter gradient $\nabla_\theta (f(x^\ast(\phi_\theta(o)), w))(\theta)$ is zero. -/
theorem gradient_theta_eq_zero_of_gradient_mem_gradientConeSpan {n l : ℕ} {Θ O W : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : W → EuclideanSpace ℝ (Fin n)} {φ : Θ → O → W} {θ : Θ} {o : O} {w : W}
    (hg : SatisfiesAssumption2 g)
    (hsol : ∀ᶠ w' in 𝓝 (φ θ o), IsInternalSolution f g w' (xStar w'))
    (hf : DifferentiableAt ℝ (fun x ↦ f x w) (xStar (φ θ o)))
    (hx : DifferentiableAt ℝ xStar (φ θ o))
    (hφ : DifferentiableAt ℝ (fun θ' ↦ φ θ' o) θ)
    (hmem : ∇ (fun x ↦ f x w) (xStar (φ θ o)) ∈ gradientConeSpan g (xStar (φ θ o))) :
    ∇ (fun θ' ↦ f (xStar (φ θ' o)) w) θ = 0 := by
  simp [gradient, fderiv_theta_eq_zero_of_gradient_mem_gradientConeSpan hg hsol hf hx hφ hmem]

/-- Full-dimensional active-span corollary of the Zero-Gradient Theorem: when the active constraint
normals at $\hat{x} = x^\ast(\phi_\theta(o))$ span the entire decision space $\mathbb{R}^n$
(`gradientConeSpan g (xStar (φ θ o)) = ⊤`), the parameter gradient
$\nabla_\theta (f_{\mathrm{true}}(x^\ast(\phi_\theta(o)), w))(\theta)$ vanishes for every
differentiable true objective $f_{\mathrm{true}}(\cdot, w)$. -/
theorem gradient_theta_eq_zero_forall_of_gradientConeSpan_eq_top {n l : ℕ} {Θ O W : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : W → EuclideanSpace ℝ (Fin n)} {φ : Θ → O → W} {θ : Θ} {o : O}
    (hg : SatisfiesAssumption2 g)
    (hsol : ∀ᶠ w' in 𝓝 (φ θ o), IsInternalSolution f g w' (xStar w'))
    (hx : DifferentiableAt ℝ xStar (φ θ o))
    (hφ : DifferentiableAt ℝ (fun θ' ↦ φ θ' o) θ)
    (htop : gradientConeSpan g (xStar (φ θ o)) = ⊤)
    (fTrue : EuclideanSpace ℝ (Fin n) → W → ℝ) (w : W)
    (hfTrue : DifferentiableAt ℝ (fun x ↦ fTrue x w) (xStar (φ θ o))) :
    ∇ (fun θ' ↦ fTrue (xStar (φ θ' o)) w) θ = 0 := by
  refine ext_inner_right ℝ fun dθ ↦ ?_
  rw [inner_zero_left, inner_gradient_comp_solution_predictor fTrue xStar φ θ dθ o w hfTrue hx hφ]
  have hmem : ∇ (fun x ↦ fTrue x w) (xStar (φ θ o)) ∈ gradientConeSpan g (xStar (φ θ o)) := by
    rw [htop]; trivial
  exact inner_fderiv_solution_eq_zero_of_mem_gradientConeSpan
    (fun i _ ↦ (hg.1 i).2 (xStar (φ θ o))) (hsol.mono fun _ hw ↦ hw.1) hx hmem
    (fderiv ℝ (fun θ' ↦ φ θ' o) θ dθ)

/-! ### Appendix B: Equality Constraints Reduction -/

/-- Representing an equality constraint $g^{\mathrm{eq}}(x) = 0$ by the pair of opposite inequality
constraints $g^{\mathrm{eq}}(x) \le 0$ and $-g^{\mathrm{eq}}(x) \le 0$ cuts out the intersection
$\mathcal{C} \cap \{x \mid g^{\mathrm{eq}}(x) = 0\}$. -/
theorem feasibleSet_cons_eq_inter {n l : ℕ}
    (gEq : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) :
    feasibleSet (Fin.cons gEq (Fin.cons (-gEq) g)) = feasibleSet g ∩ {x | gEq x = 0} := by
  ext x
  simp only [mem_feasibleSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ,
    Fin.cons_zero, Fin.cons_succ, Pi.neg_apply, neg_nonpos]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3, le_antisymm h1 h2⟩, fun ⟨h3, heq⟩ ↦ ⟨heq.le, heq.ge, h3⟩⟩

private lemma mem_feasibleSet_cons_eq_iff {n l : ℕ}
    {gEq : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ feasibleSet (Fin.cons gEq (Fin.cons (-gEq) g)) ↔ x ∈ feasibleSet g ∧ gEq x = 0 := by
  rw [feasibleSet_cons_eq_inter]; rfl

/-- If an equality constraint $g^{\mathrm{eq}}(x) = 0$ is encoded as $g^{\mathrm{eq}}(x) \le 0$ and
$-g^{\mathrm{eq}}(x) \le 0$ with KKT multipliers $\alpha_1^{\mathrm{eq}} >
\alpha_2^{\mathrm{eq}}$, then dropping the redundant constraint $-g^{\mathrm{eq}}(x) \le 0$ yields
a valid KKT multiplier vector `Fin.cons (α₁ - α₂) α` for the reduced constraint family
`Fin.cons gEq g`. -/
theorem isKKTMultiplier_drop_neg_eqCon_of_lt {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ}
    {gEq : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {xhat : EuclideanSpace ℝ (Fin n)} {what : W} {α₁ α₂ : ℝ} {α : Fin l → ℝ}
    (hx : xhat ∈ feasibleSet (Fin.cons gEq (Fin.cons (-gEq) g))) (hlt : α₂ < α₁)
    (hα : ∀ i : Fin l, 0 ≤ α i) (hcs : ∀ i : Fin l, α i * g i xhat = 0)
    (hgrad : ∇ (fun y ↦ f y what) xhat =
      α₁ • ∇ gEq xhat - α₂ • ∇ gEq xhat + ∑ i : Fin l, α i • constraintNormal g i xhat) :
    IsKKTMultiplier f (Fin.cons gEq g) xhat what (Fin.cons (α₁ - α₂) α) := by
  have hx_inter := mem_feasibleSet_cons_eq_iff.1 hx
  refine ⟨fun i ↦ Fin.cases (by simp [hx_inter.2]) (fun j ↦ hx_inter.1 j) i,
    fun i ↦ Fin.cases (by simp [sub_nonneg.2 hlt.le]) (fun j ↦ hα j) i,
    fun i ↦ Fin.cases (by simp [hx_inter.2]) (fun j ↦ by simpa using hcs j) i, ?_⟩
  rw [Fin.sum_univ_succ, Fin.cons_zero, constraintNormal_apply, Fin.cons_zero, sub_smul]
  simpa [constraintNormal_apply] using hgrad

/-- Under the equality-constraint multiplier condition $\alpha_1^{\mathrm{eq}} >
\alpha_2^{\mathrm{eq}}$ and strict complementary slackness $\alpha_i > 0$ for the active inequality
constraints $i \in I(\hat{x})$, the reduced inequality system `Fin.cons gEq g` satisfies
`HasStrictComplementarySlackness` at $(\hat{x}, \hat{w})$. -/
theorem hasStrictComplementarySlackness_drop_neg_eqCon_of_lt {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ}
    {gEq : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {xhat : EuclideanSpace ℝ (Fin n)} {what : W} {α₁ α₂ : ℝ} {α : Fin l → ℝ}
    (hx : xhat ∈ feasibleSet (Fin.cons gEq (Fin.cons (-gEq) g))) (hlt : α₂ < α₁)
    (hα : ∀ i : Fin l, 0 ≤ α i) (hcs : ∀ i : Fin l, α i * g i xhat = 0)
    (hstrict : ∀ i ∈ activeIndices g xhat, 0 < α i)
    (hgrad : ∇ (fun y ↦ f y what) xhat =
      α₁ • ∇ gEq xhat - α₂ • ∇ gEq xhat + ∑ i : Fin l, α i • constraintNormal g i xhat) :
    HasStrictComplementarySlackness f (Fin.cons gEq g) xhat what (Fin.cons (α₁ - α₂) α) := by
  refine ⟨isKKTMultiplier_drop_neg_eqCon_of_lt hx hlt hα hcs hgrad, fun i ↦ ?_⟩
  refine Fin.cases (fun _ ↦ by simpa using sub_pos.2 hlt) (fun j hi ↦ ?_) i
  exact hstrict j (by simpa [mem_activeIndices_iff] using hi)

/-- Removing the constraint $-g^{\mathrm{eq}}(x) \le 0$ when $\alpha_1^{\mathrm{eq}} >
\alpha_2^{\mathrm{eq}}$ preserves internal optimality of $\hat{x}$: $\hat{x}$ solves both the
reduced inequality problem `Fin.cons gEq g` and the equality-constrained problem
`Fin.cons gEq (Fin.cons (-gEq) g)`. -/
theorem isInternalSolution_drop_neg_eqCon_of_lt {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ}
    {gEq : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {xhat : EuclideanSpace ℝ (Fin n)} {what : W} {α₁ α₂ : ℝ} {α : Fin l → ℝ}
    (hf_conc : ConcaveOn ℝ Set.univ (fun y ↦ f y what))
    (hf_diff : DifferentiableAt ℝ (fun y ↦ f y what) xhat)
    (hgEq_conv : ConvexOn ℝ Set.univ gEq) (hgEq_diff : DifferentiableAt ℝ gEq xhat)
    (hg : ∀ i : Fin l, ConvexOn ℝ Set.univ (g i) ∧ DifferentiableAt ℝ (g i) xhat)
    (hx : xhat ∈ feasibleSet (Fin.cons gEq (Fin.cons (-gEq) g))) (hlt : α₂ < α₁)
    (hα : ∀ i : Fin l, 0 ≤ α i) (hcs : ∀ i : Fin l, α i * g i xhat = 0)
    (hgrad : ∇ (fun y ↦ f y what) xhat =
      α₁ • ∇ gEq xhat - α₂ • ∇ gEq xhat + ∑ i : Fin l, α i • constraintNormal g i xhat) :
    IsInternalSolution f (Fin.cons gEq g) what xhat ∧
      IsInternalSolution f (Fin.cons gEq (Fin.cons (-gEq) g)) what xhat := by
  have hkkt := isKKTMultiplier_drop_neg_eqCon_of_lt hx hlt hα hcs hgrad
  have hcone : ∇ (fun y ↦ f y what) xhat ∈ gradientCone (Fin.cons gEq g) xhat :=
    ⟨Fin.cons (α₁ - α₂) α, hkkt.2.1,
      fun i hi ↦ hkkt.eq_zero_of_not_mem_activeIndices hi, hkkt.2.2.2⟩
  let gRed : Fin (l + 1) → EuclideanSpace ℝ (Fin n) → ℝ := Fin.cons gEq g
  have hg_red : ∀ i : Fin (l + 1),
      ConvexOn ℝ Set.univ (gRed i) ∧ DifferentiableAt ℝ (gRed i) xhat :=
    fun i ↦ Fin.cases ⟨hgEq_conv, hgEq_diff⟩ (fun j ↦ hg j) i
  have hsol_red :=
    isInternalSolution_of_gradient_mem_gradientCone hf_conc hf_diff hg_red hkkt.1 hcone
  refine ⟨hsol_red, ⟨hx, fun y hy ↦ hsol_red.2 y fun i ↦ ?_⟩⟩
  have hy_inter := mem_feasibleSet_cons_eq_iff.1 hy
  exact Fin.cases (by change gEq y ≤ 0; linarith [hy_inter.2]) (fun j ↦ hy_inter.1 j) i

/-- Symmetric equality-constraint reduction under the extended complementary slackness condition
$\alpha_1^{\mathrm{eq}} \neq \alpha_2^{\mathrm{eq}}$: when both $g^{\mathrm{eq}}$ and
$-g^{\mathrm{eq}}$ are convex on $\mathbb{R}^n$, dropping whichever of $g^{\mathrm{eq}} \le 0$ or
$-g^{\mathrm{eq}} \le 0$ carries the smaller multiplier yields a reduced constraint family
`gRed` (equal to `Fin.cons gEq g` or `Fin.cons (-gEq) g`) and multiplier vector `αRed` satisfying
strict complementary slackness while preserving internal optimality of $\hat{x}$ for both the
reduced inequality problem and the original equality-constrained problem. -/
theorem exists_reduced_eqCon_of_ne {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ}
    {gEq : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {xhat : EuclideanSpace ℝ (Fin n)} {what : W} {α₁ α₂ : ℝ} {α : Fin l → ℝ}
    (hf_conc : ConcaveOn ℝ Set.univ (fun y ↦ f y what))
    (hf_diff : DifferentiableAt ℝ (fun y ↦ f y what) xhat)
    (hgEq_conv : ConvexOn ℝ Set.univ gEq ∧ ConvexOn ℝ Set.univ (-gEq))
    (hgEq_diff : DifferentiableAt ℝ gEq xhat)
    (hg : ∀ i : Fin l, ConvexOn ℝ Set.univ (g i) ∧ DifferentiableAt ℝ (g i) xhat)
    (hx : xhat ∈ feasibleSet (Fin.cons gEq (Fin.cons (-gEq) g)))
    (hne : α₁ ≠ α₂)
    (hα : ∀ i : Fin l, 0 ≤ α i) (hcs : ∀ i : Fin l, α i * g i xhat = 0)
    (hstrict : ∀ i ∈ activeIndices g xhat, 0 < α i)
    (hgrad : ∇ (fun y ↦ f y what) xhat =
      α₁ • ∇ gEq xhat - α₂ • ∇ gEq xhat + ∑ i : Fin l, α i • constraintNormal g i xhat) :
    ∃ (gRed : Fin (l + 1) → EuclideanSpace ℝ (Fin n) → ℝ) (αRed : Fin (l + 1) → ℝ),
      (gRed = Fin.cons gEq g ∨ gRed = Fin.cons (-gEq) g) ∧
      HasStrictComplementarySlackness f gRed xhat what αRed ∧
      IsInternalSolution f gRed what xhat ∧
      IsInternalSolution f (Fin.cons gEq (Fin.cons (-gEq) g)) what xhat := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hfeas_swap : feasibleSet (Fin.cons (-gEq) (Fin.cons (- -gEq) g)) =
        feasibleSet (Fin.cons gEq (Fin.cons (-gEq) g)) := by
      rw [feasibleSet_cons_eq_inter, feasibleSet_cons_eq_inter]
      ext x; simp [Pi.neg_apply]
    have hx' : xhat ∈ feasibleSet (Fin.cons (-gEq) (Fin.cons (- -gEq) g)) := by
      rwa [hfeas_swap]
    have hgrad_neg : ∇ (-gEq) xhat = -∇ gEq xhat := by
      have hd : HasGradientAt (-gEq) (-∇ gEq xhat) xhat := by
        rw [hasGradientAt_iff_hasFDerivAt, map_neg]
        exact (hasGradientAt_iff_hasFDerivAt.1 hgEq_diff.hasGradientAt).neg
      exact hd.gradient
    have hgrad' : ∇ (fun y ↦ f y what) xhat =
        α₂ • ∇ (-gEq) xhat - α₁ • ∇ (-gEq) xhat + ∑ i : Fin l, α i • constraintNormal g i xhat := by
      rw [hgrad_neg, smul_neg, smul_neg, sub_neg_eq_add, neg_add_eq_sub]; exact hgrad
    have hsc := hasStrictComplementarySlackness_drop_neg_eqCon_of_lt hx' hlt hα hcs hstrict hgrad'
    have hsol := isInternalSolution_drop_neg_eqCon_of_lt hf_conc hf_diff hgEq_conv.2
      hgEq_diff.neg hg hx' hlt hα hcs hgrad'
    refine ⟨Fin.cons (-gEq) g, Fin.cons (α₂ - α₁) α, Or.inr rfl, hsc, hsol.1, ?_⟩
    exact ⟨hx, fun y hy ↦ hsol.2.2 y (by rwa [hfeas_swap])⟩
  · have hsc := hasStrictComplementarySlackness_drop_neg_eqCon_of_lt hx hlt hα hcs hstrict hgrad
    have hsol := isInternalSolution_drop_neg_eqCon_of_lt hf_conc hf_diff hgEq_conv.1
      hgEq_diff hg hx hlt hα hcs hgrad
    exact ⟨Fin.cons gEq g, Fin.cons (α₁ - α₂) α, Or.inl rfl, hsc, hsol.1, hsol.2⟩

/-- Along any solution map $x^\ast$ that is differentiable at $\hat{w}$ and remains feasible for
the equality-constrained system near $\hat{w}$, both the equality constraint normal
$\nabla g^{\mathrm{eq}}(\hat{x})$ and all active inequality normals $n_i(\hat{x})$
($i \in I(\hat{x})$) lie in the left null space of $D_{\hat{w}} x^\ast(\hat{w})$. -/
theorem inner_fderiv_solution_eqCon_eq_zero {n l : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {gEq : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : W → EuclideanSpace ℝ (Fin n)} {what : W}
    (hgEq_diff : DifferentiableAt ℝ gEq (xStar what))
    (hg_diff : ∀ i ∈ activeIndices g (xStar what), DifferentiableAt ℝ (g i) (xStar what))
    (hfeas : ∀ᶠ w in 𝓝 what, xStar w ∈ feasibleSet (Fin.cons gEq (Fin.cons (-gEq) g)))
    (hx : DifferentiableAt ℝ xStar what) (dw : W) :
    ⟪∇ gEq (xStar what), fderiv ℝ xStar what dw⟫_ℝ = 0 ∧
      ∀ i ∈ activeIndices g (xStar what),
        ⟪constraintNormal g i (xStar what), fderiv ℝ xStar what dw⟫_ℝ = 0 := by
  have hfeas_red : ∀ᶠ w in 𝓝 what, xStar w ∈ feasibleSet (Fin.cons gEq g) := by
    filter_upwards [hfeas] with w hw i
    have hw_inter := mem_feasibleSet_cons_eq_iff.1 hw
    exact Fin.cases (by simp [hw_inter.2]) (fun j ↦ hw_inter.1 j) i
  have hx0_inter := mem_feasibleSet_cons_eq_iff.1 hfeas.self_of_nhds
  have h0_act : (0 : Fin (l + 1)) ∈ activeIndices (Fin.cons gEq g) (xStar what) := by
    simp [mem_activeIndices_iff, hx0_inter.2]
  refine ⟨by
    simpa [constraintNormal_apply] using
      inner_fderiv_solution_eq_zero_of_mem_activeIndices hfeas_red h0_act hgEq_diff hx dw,
    fun i hi ↦ inner_fderiv_solution_eq_zero_of_mem_activeIndices
      (hfeas.mono fun _ hw ↦ (mem_feasibleSet_cons_eq_iff.1 hw).1) hi (hg_diff i hi) hx dw⟩

/-- Zero-Gradient Theorem in the presence of an equality constraint $g^{\mathrm{eq}}(x) = 0$: if
$x^\ast$ is differentiable at $\hat{w} = \phi_\theta(o)$ and remains feasible for the
equality-constrained system near $\hat{w}$, and the true objective gradient
$\nabla_x f(\hat{x}, w)$ lies in the linear span of $\nabla g^{\mathrm{eq}}(\hat{x})$ and the
active inequality constraint normals $\{n_i(\hat{x}) \mid i \in I(\hat{x})\}$, then the parameter
gradient $\nabla_\theta (f(x^\ast(\phi_\theta(o)), w))(\theta)$ vanishes. -/
theorem gradient_theta_eq_zero_eqCon {n l : ℕ} {Θ O W : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ}
    {gEq : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : W → EuclideanSpace ℝ (Fin n)} {φ : Θ → O → W} {θ : Θ} {o : O} {w : W}
    (hgEq_diff : DifferentiableAt ℝ gEq (xStar (φ θ o)))
    (hg_diff : ∀ i ∈ activeIndices g (xStar (φ θ o)),
      DifferentiableAt ℝ (g i) (xStar (φ θ o)))
    (hfeas : ∀ᶠ w' in 𝓝 (φ θ o),
      xStar w' ∈ feasibleSet (Fin.cons gEq (Fin.cons (-gEq) g)))
    (hf : DifferentiableAt ℝ (fun x ↦ f x w) (xStar (φ θ o)))
    (hx : DifferentiableAt ℝ xStar (φ θ o))
    (hφ : DifferentiableAt ℝ (fun θ' ↦ φ θ' o) θ)
    (hmem : ∇ (fun x ↦ f x w) (xStar (φ θ o)) ∈
      Submodule.span ℝ (insert (∇ gEq (xStar (φ θ o)))
        (Set.image (fun i ↦ constraintNormal g i (xStar (φ θ o)))
          (activeIndices g (xStar (φ θ o)))))) :
    ∇ (fun θ' ↦ f (xStar (φ θ' o)) w) θ = 0 := by
  refine ext_inner_right ℝ fun dθ ↦ ?_
  rw [inner_zero_left, inner_gradient_comp_solution_predictor f xStar φ θ dθ o w hf hx hφ]
  have hnull := inner_fderiv_solution_eqCon_eq_zero hgEq_diff hg_diff hfeas hx
    (fderiv ℝ (fun θ' ↦ φ θ' o) θ dθ)
  generalize ∇ (fun x ↦ f x w) (xStar (φ θ o)) = v at hmem ⊢
  induction hmem using Submodule.span_induction with
  | mem u hu =>
    rcases hu with rfl | ⟨i, hi, rfl⟩
    · exact hnull.1
    · exact hnull.2 i hi
  | zero => exact inner_zero_left _
  | add u₁ u₂ _ _ hu₁ hu₂ => rw [inner_add_left, hu₁, hu₂, add_zero]
  | smul r u _ hu => rw [real_inner_smul_left, hu, mul_zero]

end Papers.arxiv_2307_16304
