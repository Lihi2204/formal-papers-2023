module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias D. Cattaneo, Jason M. Klusowski,
   Boris Shigida, "On the Implicit Bias of Adam", arXiv:2309.00079 (v4),
   https://arxiv.org/abs/2309.00079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions and Calculus Infrastructure for Backward Error Analysis

This module formalizes the parameter space, iterated coordinate Fréchet derivatives,
interval Taylor remainder bounds, fourth-order smoothness assumptions, and gradient norms
for *On the Implicit Bias of Adam* (`arXiv:2309.00079v4`) by Matias D. Cattaneo,
Jason M. Klusowski, and Boris Shigida:

1. The Euclidean parameter space $\mathbb{R}^p$ (`ParamSpace p := EuclideanSpace ℝ (Fin p)`),
   standard basis vectors, coordinate projections, and norm comparison bounds.
2. Iterated coordinate Fréchet partial derivatives $\nabla_i E$, $\nabla_{i j} E$,
   $\nabla_{i j s} E$, $\nabla_{i j s r} E$ (`partial1`, `partial2`, `partial3`, `partial4`),
   chain-rule lemmas along smooth trajectories $\tilde{\theta} : \mathbb{R} \to \mathbb{R}^p$,
   and the uniform fourth-order derivative bound assumption (`HasBoundedFourDerivatives`
   and `HasUniformSmoothnessBound`).
3. Interval Mean-Value Theorem and Taylor remainder bounds of orders 1, 2, and 3, plus the
   parameter-space Lipschitz bound `abs_partial1_sub_le`.
4. The one-norm $\|\cdot\|_1$ (`oneNorm`), the perturbed one-norm
   $\|\mathbf{v}\|_{1,\varepsilon} = \sum_{i=1}^p \sqrt{v_i^2 + \varepsilon}$
   (`perturbedOneNorm`), the gradient vector `gradVec`, and Remark 1.2 on the bounded
   derivative of $x \mapsto (\sqrt{x + \varepsilon})^{-1}$ for $x \ge 0$.

## Main declarations

* `Papers.«arxiv-2309.00079».ParamSpace`: Euclidean parameter space `EuclideanSpace ℝ (Fin p)`.
* `Papers.«arxiv-2309.00079».basisVec`, `coordDeriv`, `partial1`, `partial2`, `partial3`,
  `partial4`: Coordinate basis vectors and iterated partial derivatives of orders 1 to 4.
* `Papers.«arxiv-2309.00079».taylor2_right_bound`, `taylor2_left_bound`,
  `taylor3_right_bound`, `abs_partial1_sub_le`: Taylor remainder and Lipschitz gradient bounds.
* `Papers.«arxiv-2309.00079».HasBoundedFourDerivatives`, `HasUniformSmoothnessBound`:
  Fourth-order smoothness and uniform partial derivative bounds.
* `Papers.«arxiv-2309.00079».oneNorm`, `perturbedOneNorm`, `gradVec`,
  `remark_inv_sqrt_deriv_bound`: Norm quantities on $\mathbb{R}^p$ and Remark 1.2.

## Source correspondence

* `main.tex`, Section 1.2 (Notation: Euclidean norm, one-norm, perturbed one-norm)
* `main.tex`, Section 1.2, Remark 1.2 (boundedness of derivative of $(\sqrt{x+\varepsilon})^{-1}$)
* `main.tex`, Section 3 (`eq:bounded-smoothness-assumption`)
* `main.tex`, Appendices B–E (Part 1 of Assumptions B.2, C.2, D.2, E.2)
-/

public section

namespace Papers.arxiv_2309_00079

open Set
open scoped BigOperators Topology

/-! ### 1. Parameter Space $\mathbb{R}^p$ and Coordinate Norms -/

/-- The parameter space $\mathbb{R}^p$ equipped with the canonical Euclidean $L^2$ norm. -/
abbrev ParamSpace (p : ℕ) : Type := EuclideanSpace ℝ (Fin p)

/-- The $i$-th standard basis vector in $\mathbb{R}^p$. -/
noncomputable def basisVec {p : ℕ} (i : Fin p) : ParamSpace p :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

/-- Definitional unfolding of `basisVec`. -/
lemma basisVec_def {p : ℕ} (i : Fin p) :
    basisVec i = WithLp.toLp 2 (Pi.single i (1 : ℝ)) := by rfl

@[simp]
lemma basisVec_ofLp_apply {p : ℕ} (i j : Fin p) :
    (basisVec i).ofLp j = if j = i then (1 : ℝ) else 0 := by
  simp [basisVec]

/-- Diagonal evaluation of the $i$-th standard basis vector. -/
lemma basisVec_ofLp_self {p : ℕ} (i : Fin p) :
    (basisVec i).ofLp i = 1 := by
  simp

/-- Every parameter vector decomposes in the standard coordinate basis. -/
lemma paramSpace_eq_sum_basisVec {p : ℕ} (θ : ParamSpace p) :
    θ = ∑ i : Fin p, θ.ofLp i • basisVec i := by
  ext j
  simp [basisVec_ofLp_apply]

/-- The squared value of any coordinate is bounded by the squared Euclidean norm. -/
lemma sq_coord_le_norm_sq {p : ℕ} (θ : ParamSpace p) (j : Fin p) :
    (θ.ofLp j) ^ 2 ≤ ‖θ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h1 : (θ.ofLp j) ^ 2 = ‖θ.ofLp j‖ ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
  rw [h1]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖θ.ofLp i‖) (Finset.mem_univ j)

/-- The absolute value of any coordinate is bounded by the Euclidean norm. -/
lemma abs_coord_le_norm {p : ℕ} (θ : ParamSpace p) (j : Fin p) :
    |θ.ofLp j| ≤ ‖θ‖ :=
  abs_le.mpr (abs_le_of_sq_le_sq' (sq_coord_le_norm_sq θ j) (norm_nonneg θ))

/-- If every coordinate of $\theta \in \mathbb{R}^p$ is bounded in absolute value by $B \ge 0$,
then $\|\theta\| \le B \sqrt{p}$. -/
lemma norm_le_mul_sqrt_dim {p : ℕ} {θ : ParamSpace p} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ j : Fin p, |θ.ofLp j| ≤ B) :
    ‖θ‖ ≤ B * Real.sqrt p := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin p, ‖θ.ofLp i‖ ^ 2 ≤ (p : ℝ) * B ^ 2 := by
    calc
      ∑ i : Fin p, ‖θ.ofLp i‖ ^ 2
        ≤ ∑ _i : Fin p, B ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, ← sq_abs B]
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg hB] using h i)
      _ = (p : ℝ) * B ^ 2 := by simp
  calc
    Real.sqrt (∑ i : Fin p, ‖θ.ofLp i‖ ^ 2)
      ≤ Real.sqrt ((p : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt p * Real.sqrt (B ^ 2) := Real.sqrt_mul (Nat.cast_nonneg p) (B ^ 2)
    _ = B * Real.sqrt p := by rw [Real.sqrt_sq hB, mul_comm]

/-- Symmetric form $\|\theta\| \le \sqrt{p} B$ for coordinatewise bounded vectors. -/
lemma norm_le_sqrt_dim_mul {p : ℕ} {θ : ParamSpace p} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ j : Fin p, |θ.ofLp j| ≤ B) :
    ‖θ‖ ≤ Real.sqrt p * B := by
  rw [mul_comm]
  exact norm_le_mul_sqrt_dim hB h

/-! ### 2. Iterated Coordinate Fréchet Derivatives and Chain Rule -/

/-- Directional Fréchet derivative $\nabla_i f(\theta)$ along the $i$-th coordinate axis. -/
noncomputable def coordDeriv {p : ℕ} (f : ParamSpace p → ℝ) (i : Fin p) (θ : ParamSpace p) : ℝ :=
  fderiv ℝ f θ (basisVec i)

/-- Definitional unfolding of `coordDeriv`. -/
lemma coordDeriv_def {p : ℕ} (f : ParamSpace p → ℝ) (i : Fin p) (θ : ParamSpace p) :
    coordDeriv f i θ = fderiv ℝ f θ (basisVec i) := by rfl

/-- First partial derivative $\nabla_i E(\theta) = \frac{\partial E}{\partial \theta_i}(\theta)$. -/
noncomputable def partial1 {p : ℕ} (f : ParamSpace p → ℝ) (i : Fin p) (θ : ParamSpace p) : ℝ :=
  coordDeriv f i θ

/-- Definitional unfolding of `partial1`. -/
lemma partial1_def {p : ℕ} (f : ParamSpace p → ℝ) (i : Fin p) (θ : ParamSpace p) :
    partial1 f i θ = coordDeriv f i θ := by rfl

/-- Second partial derivative
$\nabla_{i j} E(\theta) = \frac{\partial^2 E}{\partial \theta_i \partial \theta_j}(\theta)$. -/
noncomputable def partial2 {p : ℕ} (f : ParamSpace p → ℝ) (i j : Fin p) (θ : ParamSpace p) : ℝ :=
  coordDeriv (partial1 f j) i θ

/-- Definitional unfolding of `partial2`. -/
lemma partial2_def {p : ℕ} (f : ParamSpace p → ℝ) (i j : Fin p) (θ : ParamSpace p) :
    partial2 f i j θ = coordDeriv (partial1 f j) i θ := by rfl

/-- Third partial derivative
$\nabla_{i j s} E(\theta) =
\frac{\partial^3 E}{\partial \theta_s \partial \theta_i \partial \theta_j}(\theta)$. -/
noncomputable def partial3 {p : ℕ} (f : ParamSpace p → ℝ) (i j s : Fin p) (θ : ParamSpace p) : ℝ :=
  coordDeriv (partial2 f i j) s θ

/-- Definitional unfolding of `partial3`. -/
lemma partial3_def {p : ℕ} (f : ParamSpace p → ℝ) (i j s : Fin p) (θ : ParamSpace p) :
    partial3 f i j s θ = coordDeriv (partial2 f i j) s θ := by rfl

/-- Fourth partial derivative
$\nabla_{i j s r} E(\theta) =
\frac{\partial^4 E}
{\partial \theta_r \partial \theta_s \partial \theta_i \partial \theta_j}(\theta)$. -/
noncomputable def partial4 {p : ℕ} (f : ParamSpace p → ℝ) (i j s r : Fin p)
    (θ : ParamSpace p) : ℝ :=
  coordDeriv (partial3 f i j s) r θ

/-- Definitional unfolding of `partial4`. -/
lemma partial4_def {p : ℕ} (f : ParamSpace p → ℝ) (i j s r : Fin p) (θ : ParamSpace p) :
    partial4 f i j s r θ = coordDeriv (partial3 f i j s) r θ := by rfl

/-- Taking a coordinate derivative lowers $C^{n+1}$ smoothness to $C^n$. -/
lemma contDiff_coordDeriv {p : ℕ} {f : ParamSpace p → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (i : Fin p) :
    ContDiff ℝ (n : ℕ) (coordDeriv f i) := by
  have h1 : ContDiff ℝ (n : ℕ) (fderiv ℝ f) :=
    hf.fderiv_right (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).contDiff.comp h1

/-- If $f$ is $C^4$, then $\nabla_j f$ is $C^3$. -/
lemma contDiff_partial1 {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) (j : Fin p) :
    ContDiff ℝ (3 : ℕ) (partial1 f j) :=
  contDiff_coordDeriv (n := 3) hf j

/-- If $f$ is $C^4$, then $\nabla_{i j} f$ is $C^2$. -/
lemma contDiff_partial2 {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) (i j : Fin p) :
    ContDiff ℝ (2 : ℕ) (partial2 f i j) :=
  contDiff_coordDeriv (n := 2) (contDiff_partial1 hf j) i

/-- If $f$ is $C^4$, then $\nabla_{i j s} f$ is $C^1$. -/
lemma contDiff_partial3 {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) (i j s : Fin p) :
    ContDiff ℝ (1 : ℕ) (partial3 f i j s) :=
  contDiff_coordDeriv (n := 1) (contDiff_partial2 hf i j) s

/-- If $f$ is $C^4$, then $f$ is differentiable everywhere. -/
lemma differentiable_of_contDiff_four {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) : Differentiable ℝ f :=
  hf.differentiable (by decide)

/-- If $f$ is $C^4$, then $\nabla_j f$ is differentiable everywhere. -/
lemma differentiable_partial1 {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) (j : Fin p) :
    Differentiable ℝ (partial1 f j) :=
  (contDiff_partial1 hf j).differentiable (by decide)

/-- If $f$ is $C^4$, then $\nabla_{i j} f$ is differentiable everywhere. -/
lemma differentiable_partial2 {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) (i j : Fin p) :
    Differentiable ℝ (partial2 f i j) :=
  (contDiff_partial2 hf i j).differentiable (by decide)

/-- If $f$ is $C^4$, then $\nabla_{i j s} f$ is differentiable everywhere. -/
lemma differentiable_partial3 {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) (i j s : Fin p) :
    Differentiable ℝ (partial3 f i j s) :=
  (contDiff_partial3 hf i j s).differentiable (by decide)

/-- Chain rule for a scalar function $f : \mathbb{R}^p \to \mathbb{R}$ composed with a curve
$\gamma : \mathbb{R} \to \mathbb{R}^p$ within a set $s \subseteq \mathbb{R}$. -/
lemma hasDerivWithinAt_comp_paramSpace {p : ℕ} {f : ParamSpace p → ℝ}
    {γ : ℝ → ParamSpace p} {v : ParamSpace p} {s : Set ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (γ t)) (hγ : HasDerivWithinAt γ v s t) :
    HasDerivWithinAt (fun τ ↦ f (γ τ)) (∑ i : Fin p, coordDeriv f i (γ t) * v.ofLp i) s t := by
  have hcomp := HasFDerivAt.comp_hasDerivWithinAt t hf.hasFDerivAt hγ
  have heq : (fderiv ℝ f (γ t)) v = ∑ i : Fin p, coordDeriv f i (γ t) * v.ofLp i := by
    conv_lhs => rw [paramSpace_eq_sum_basisVec v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  simpa [Function.comp_def, heq] using hcomp

/-- Chain rule for $\nabla_j f(\gamma(t))$ along a curve $\gamma : \mathbb{R} \to \mathbb{R}^p$. -/
lemma hasDerivWithinAt_partial1_comp {p : ℕ} {f : ParamSpace p → ℝ}
    {γ : ℝ → ParamSpace p} {v : ParamSpace p} {s : Set ℝ} {t : ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) (j : Fin p) (hγ : HasDerivWithinAt γ v s t) :
    HasDerivWithinAt (fun τ ↦ partial1 f j (γ τ))
      (∑ i : Fin p, partial2 f i j (γ t) * v.ofLp i) s t :=
  hasDerivWithinAt_comp_paramSpace ((differentiable_partial1 hf j) (γ t)) hγ

/-- Chain rule for $\nabla_{i j} f(\gamma(t))$ along a curve
$\gamma : \mathbb{R} \to \mathbb{R}^p$. -/
lemma hasDerivWithinAt_partial2_comp {p : ℕ} {f : ParamSpace p → ℝ}
    {γ : ℝ → ParamSpace p} {v : ParamSpace p} {s : Set ℝ} {t : ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) (i j : Fin p) (hγ : HasDerivWithinAt γ v s t) :
    HasDerivWithinAt (fun τ ↦ partial2 f i j (γ τ))
      (∑ u : Fin p, partial3 f i j u (γ t) * v.ofLp u) s t :=
  hasDerivWithinAt_comp_paramSpace ((differentiable_partial2 hf i j) (γ t)) hγ

/-- Chain rule for $\nabla_{i j u} f(\gamma(t))$ along a curve
$\gamma : \mathbb{R} \to \mathbb{R}^p$. -/
lemma hasDerivWithinAt_partial3_comp {p : ℕ} {f : ParamSpace p → ℝ}
    {γ : ℝ → ParamSpace p} {v : ParamSpace p} {s : Set ℝ} {t : ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) (i j u : Fin p) (hγ : HasDerivWithinAt γ v s t) :
    HasDerivWithinAt (fun τ ↦ partial3 f i j u (γ τ))
      (∑ r : Fin p, partial4 f i j u r (γ t) * v.ofLp r) s t :=
  hasDerivWithinAt_comp_paramSpace ((differentiable_partial3 hf i j u) (γ t)) hγ

/-- Coordinatewise derivative of a curve $\gamma : \mathbb{R} \to \mathbb{R}^p$. -/
lemma hasDerivWithinAt_coord {p : ℕ} {γ : ℝ → ParamSpace p} {v : ParamSpace p}
    {s : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ v s t) (j : Fin p) :
    HasDerivWithinAt (fun τ ↦ (γ τ).ofLp j) (v.ofLp j) s t := by
  have h := ((EuclideanSpace.proj j : ParamSpace p →L[ℝ] ℝ).hasFDerivAt (x := γ t))
  exact HasFDerivAt.comp_hasDerivWithinAt t h hγ

/-! ### 3. 1D Interval Mean-Value and Taylor Remainder Bounds -/

/-- First-order Mean Value Theorem bound on $[a, b]$. -/
lemma abs_sub_le_of_hasDerivWithinAt_le {g g' : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (hM : ∀ t ∈ Icc a b, |g' t| ≤ M) :
    |g b - g a| ≤ M * (b - a) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun t ht ↦ by simpa [Real.norm_eq_abs] using hM t (Ico_subset_Icc_self ht))
    b (right_mem_Icc.mpr hab)
  simpa [Real.norm_eq_abs] using h

/-- Fencing inequality on $[a, b]$ for scalar functions with bounded derivative within $[a, b]$. -/
private lemma image_abs_le_of_abs_hasDerivWithinAt_Icc_le {f f' B B' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (ha : |f a| ≤ B a) (hB : ∀ x, HasDerivAt B (B' x) x)
    (bound : ∀ x ∈ Ico a b, |f' x| ≤ B' x) :
    ∀ x ∈ Icc a b, |f x| ≤ B x := by
  have hcont : ContinuousOn f (Icc a b) := fun x hx ↦ (hf x hx).continuousWithinAt
  have hf_right : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x :=
    fun x hx ↦ (hf x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)
  intro x hx
  simpa [Real.norm_eq_abs] using
    image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont hf_right
      (by simpa [Real.norm_eq_abs] using ha) hB
      (fun y hy ↦ by simpa [Real.norm_eq_abs] using bound y hy) hx

/-- Second-order Taylor remainder bound on $[a, b]$ expanded at the left endpoint $a$. -/
lemma taylor2_right_bound_on {g g' g'' : ℝ → ℝ} {a b M : ℝ}
    (hd1 : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (hd2 : ∀ t ∈ Icc a b, HasDerivWithinAt g' (g'' t) (Icc a b) t)
    (hM : ∀ t ∈ Icc a b, |g'' t| ≤ M) :
    ∀ x ∈ Icc a b, |g x - g a - g' a * (x - a)| ≤ (M / 2) * (x - a) ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ g x - g a - g' a * (x - a)
  let f' : ℝ → ℝ := fun x ↦ g' x - g' a
  have hdf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x := by
    intro x hx
    have h1 : HasDerivWithinAt (fun y ↦ g y - g a) (g' x) (Icc a b) x :=
      (hd1 x hx).sub_const (g a)
    have h2 : HasDerivWithinAt (fun y ↦ g' a * (y - a)) (g' a * 1) (Icc a b) x :=
      ((hasDerivWithinAt_id x (Icc a b)).sub_const a).const_mul (g' a)
    have hsub := h1.sub h2
    have hfeq : (fun y ↦ g y - g a) - (fun y ↦ g' a * (y - a)) = f := rfl
    have hdeq : g' x - g' a * 1 = f' x := by dsimp [f']; ring
    rwa [hfeq, hdeq] at hsub
  let B : ℝ → ℝ := fun x ↦ (M / 2) * (x - a) ^ 2
  let B' : ℝ → ℝ := fun x ↦ M * (x - a)
  have hdB : ∀ x, HasDerivAt B (B' x) x := by
    intro x
    have hpow : HasDerivAt (fun y ↦ (M / 2) * (y - a) ^ 2)
        ((M / 2) * (↑(2 : ℕ) * (x - a) ^ (2 - 1) * 1)) x :=
      (((hasDerivAt_id x).sub_const a).pow 2).const_mul (M / 2)
    have hdeq : (M / 2) * (↑(2 : ℕ) * (x - a) ^ (2 - 1) * 1) = B' x := by
      dsimp [B']; ring
    rwa [hdeq] at hpow
  have hbound : ∀ x ∈ Ico a b, |f' x| ≤ B' x := by
    intro x hx
    have hseg := norm_image_sub_le_of_norm_deriv_le_segment' hd2
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using hM t (Ico_subset_Icc_self ht))
      x (Ico_subset_Icc_self hx)
    simpa [f', B', Real.norm_eq_abs] using hseg
  have ha0 : |f a| ≤ B a := by dsimp [f, B]; simp
  exact image_abs_le_of_abs_hasDerivWithinAt_Icc_le hdf ha0 hdB hbound

/-- Second-order Taylor remainder bound at $b$ expanded from the left endpoint $a$. -/
lemma taylor2_right_bound {g g' g'' : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b)
    (hd1 : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (hd2 : ∀ t ∈ Icc a b, HasDerivWithinAt g' (g'' t) (Icc a b) t)
    (hM : ∀ t ∈ Icc a b, |g'' t| ≤ M) :
    |g b - g a - g' a * (b - a)| ≤ (M / 2) * (b - a) ^ 2 :=
  taylor2_right_bound_on hd1 hd2 hM b (right_mem_Icc.mpr hab)

/-- Second-order Taylor remainder bound on $[a, b]$ expanded at the right endpoint $b$. -/
lemma taylor2_left_bound {g g' g'' : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b)
    (hd1 : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (hd2 : ∀ t ∈ Icc a b, HasDerivWithinAt g' (g'' t) (Icc a b) t)
    (hM : ∀ t ∈ Icc a b, |g'' t| ≤ M) :
    |g a - g b + g' b * (b - a)| ≤ (M / 2) * (b - a) ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ g x - g a - g' x * (x - a)
  let f' : ℝ → ℝ := fun x ↦ -g'' x * (x - a)
  have hdf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x := by
    intro x hx
    have h1 : HasDerivWithinAt (fun y ↦ g y - g a) (g' x) (Icc a b) x :=
      (hd1 x hx).sub_const (g a)
    have h2 : HasDerivWithinAt (fun y ↦ g' y * (y - a))
        (g'' x * (x - a) + g' x * 1) (Icc a b) x :=
      (hd2 x hx).mul ((hasDerivWithinAt_id x (Icc a b)).sub_const a)
    have hsub := h1.sub h2
    have hfeq : (fun y ↦ g y - g a) - (fun y ↦ g' y * (y - a)) = f := rfl
    have hdeq : g' x - (g'' x * (x - a) + g' x * 1) = f' x := by dsimp [f']; ring
    rwa [hfeq, hdeq] at hsub
  let B : ℝ → ℝ := fun x ↦ (M / 2) * (x - a) ^ 2
  let B' : ℝ → ℝ := fun x ↦ M * (x - a)
  have hdB : ∀ x, HasDerivAt B (B' x) x := by
    intro x
    have hpow : HasDerivAt (fun y ↦ (M / 2) * (y - a) ^ 2)
        ((M / 2) * (↑(2 : ℕ) * (x - a) ^ (2 - 1) * 1)) x :=
      (((hasDerivAt_id x).sub_const a).pow 2).const_mul (M / 2)
    have hdeq : (M / 2) * (↑(2 : ℕ) * (x - a) ^ (2 - 1) * 1) = B' x := by
      dsimp [B']; ring
    rwa [hdeq] at hpow
  have hbound : ∀ x ∈ Ico a b, |f' x| ≤ B' x := by
    intro x hx
    have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
    calc
      |f' x| = |g'' x| * (x - a) := by
        dsimp [f']
        rw [abs_mul, abs_neg, abs_of_nonneg hxa]
      _ ≤ M * (x - a) := mul_le_mul_of_nonneg_right (hM x (Ico_subset_Icc_self hx)) hxa
  have ha0 : |f a| ≤ B a := by dsimp [f, B]; simp
  have hfb := image_abs_le_of_abs_hasDerivWithinAt_Icc_le hdf ha0 hdB hbound
    b (right_mem_Icc.mpr hab)
  have heq : |g a - g b + g' b * (b - a)| = |f b| := by
    rw [← abs_neg]
    congr 1
    dsimp [f]
    ring
  rw [heq]
  exact hfb

/-- Third-order Taylor remainder bound on $[a, b]$ expanded at the left endpoint $a$. -/
lemma taylor3_right_bound {g g' g'' g''' : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b)
    (hd1 : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (hd2 : ∀ t ∈ Icc a b, HasDerivWithinAt g' (g'' t) (Icc a b) t)
    (hd3 : ∀ t ∈ Icc a b, HasDerivWithinAt g'' (g''' t) (Icc a b) t)
    (hM : ∀ t ∈ Icc a b, |g''' t| ≤ M) :
    |g b - g a - g' a * (b - a) - (g'' a / 2) * (b - a) ^ 2| ≤ (M / 6) * (b - a) ^ 3 := by
  let f : ℝ → ℝ := fun x ↦ g x - g a - g' a * (x - a) - (g'' a / 2) * (x - a) ^ 2
  let f' : ℝ → ℝ := fun x ↦ g' x - g' a - g'' a * (x - a)
  have hdf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x := by
    intro x hx
    have h1 : HasDerivWithinAt (fun y ↦ g y - g a) (g' x) (Icc a b) x :=
      (hd1 x hx).sub_const (g a)
    have h2 : HasDerivWithinAt (fun y ↦ g' a * (y - a)) (g' a * 1) (Icc a b) x :=
      ((hasDerivWithinAt_id x (Icc a b)).sub_const a).const_mul (g' a)
    have h3 : HasDerivWithinAt (fun y ↦ (g'' a / 2) * (y - a) ^ 2)
        ((g'' a / 2) * (↑(2 : ℕ) * (x - a) ^ (2 - 1) * 1)) (Icc a b) x :=
      (((hasDerivWithinAt_id x (Icc a b)).sub_const a).pow 2).const_mul (g'' a / 2)
    have hsub := (h1.sub h2).sub h3
    have hfeq : (fun y ↦ g y - g a) - (fun y ↦ g' a * (y - a)) -
        (fun y ↦ (g'' a / 2) * (y - a) ^ 2) = f := rfl
    have hdeq : g' x - g' a * 1 - (g'' a / 2) * (↑(2 : ℕ) * (x - a) ^ (2 - 1) * 1) = f' x := by
      dsimp [f']; ring
    rwa [hfeq, hdeq] at hsub
  let B : ℝ → ℝ := fun x ↦ (M / 6) * (x - a) ^ 3
  let B' : ℝ → ℝ := fun x ↦ (M / 2) * (x - a) ^ 2
  have hdB : ∀ x, HasDerivAt B (B' x) x := by
    intro x
    have hpow : HasDerivAt (fun y ↦ (M / 6) * (y - a) ^ 3)
        ((M / 6) * (↑(3 : ℕ) * (x - a) ^ (3 - 1) * 1)) x :=
      (((hasDerivAt_id x).sub_const a).pow 3).const_mul (M / 6)
    have hdeq : (M / 6) * (↑(3 : ℕ) * (x - a) ^ (3 - 1) * 1) = B' x := by
      dsimp [B']; ring
    rwa [hdeq] at hpow
  have hbound : ∀ x ∈ Ico a b, |f' x| ≤ B' x := by
    intro x hx
    exact taylor2_right_bound_on hd2 hd3 hM x (Ico_subset_Icc_self hx)
  have ha0 : |f a| ≤ B a := by dsimp [f, B]; simp
  exact image_abs_le_of_abs_hasDerivWithinAt_Icc_le hdf ha0 hdB hbound
    b (right_mem_Icc.mpr hab)

/-- Parameter-space Lipschitz bound for first partial derivatives:
$|\nabla_j f(\theta_1) - \nabla_j f(\theta_2)| \le M_2 \sqrt{p} \|\theta_1 - \theta_2\|$. -/
lemma abs_partial1_sub_le {p : ℕ} {f : ParamSpace p → ℝ} {M₂ : ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) (hM₂ : 0 ≤ M₂)
    (hb : ∀ (i j : Fin p) (θ : ParamSpace p), |partial2 f i j θ| ≤ M₂)
    (j : Fin p) (θ₁ θ₂ : ParamSpace p) :
    |partial1 f j θ₁ - partial1 f j θ₂| ≤ M₂ * Real.sqrt p * ‖θ₁ - θ₂‖ := by
  let γ : ℝ → ParamSpace p := fun t ↦ θ₂ + t • (θ₁ - θ₂)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (θ₁ - θ₂) (Icc 0 1) t := by
    intro t _ht
    have hsmul : HasDerivWithinAt (fun τ : ℝ ↦ τ • (θ₁ - θ₂))
        ((1 : ℝ) • (θ₁ - θ₂)) (Icc 0 1) t :=
      (hasDerivWithinAt_id t (Icc 0 1)).smul_const (θ₁ - θ₂)
    simpa [γ] using hsmul.const_add θ₂
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ partial1 f j (γ τ))
        (∑ i : Fin p, partial2 f i j (γ t) * (θ₁ - θ₂).ofLp i) (Icc 0 1) t :=
    fun t ht ↦ hasDerivWithinAt_partial1_comp hf j (hγ t ht)
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      |∑ i : Fin p, partial2 f i j (γ t) * (θ₁ - θ₂).ofLp i| ≤ M₂ * Real.sqrt p * ‖θ₁ - θ₂‖ := by
    intro t _ht
    let u : ParamSpace p := WithLp.toLp 2 (fun i : Fin p ↦ partial2 f i j (γ t))
    have hinner : ∑ i : Fin p, partial2 f i j (γ t) * (θ₁ - θ₂).ofLp i =
        @inner ℝ (ParamSpace p) _ u (θ₁ - θ₂) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [u, mul_comm]
    rw [hinner]
    calc
      |@inner ℝ (ParamSpace p) _ u (θ₁ - θ₂)|
        ≤ ‖u‖ * ‖θ₁ - θ₂‖ := abs_real_inner_le_norm u (θ₁ - θ₂)
      _ ≤ (M₂ * Real.sqrt p) * ‖θ₁ - θ₂‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact norm_le_mul_sqrt_dim hM₂ (fun i ↦ hb i j (γ t))
  have hmvt := abs_sub_le_of_hasDerivWithinAt_le zero_le_one hd hbound
  have hγ0 : γ 0 = θ₂ := by simp [γ]
  have hγ1 : γ 1 = θ₁ := by simp [γ]
  simpa [hγ0, hγ1] using hmvt

/-! ### 4. Bounded Fourth-Order Smoothness Assumptions -/

/-- Standing smoothness and uniform partial derivative bounds up to fourth order for a
mini-batch loss sequence $E_k : \mathbb{R}^p \to \mathbb{R}$
(Part 1 of Assumptions B.2, C.2, D.2, and E.2). -/
structure HasBoundedFourDerivatives {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (M₁ M₂ M₃ M₄ : ℝ) : Prop where
  /-- Positivity of the first-derivative bound $M_1$. -/
  m1_pos : 0 < M₁
  /-- Positivity of the second-derivative bound $M_2$. -/
  m2_pos : 0 < M₂
  /-- Positivity of the third-derivative bound $M_3$. -/
  m3_pos : 0 < M₃
  /-- Positivity of the fourth-derivative bound $M_4$. -/
  m4_pos : 0 < M₄
  /-- Every mini-batch loss $E_k$ is four times continuously differentiable. -/
  contDiff : ∀ k : ℕ, ContDiff ℝ (4 : ℕ) (E k)
  /-- Uniform bound $|\nabla_i E_k(\theta)| \le M_1$. -/
  bound_partial1 : ∀ (k : ℕ) (i : Fin p) (θ : ParamSpace p), |partial1 (E k) i θ| ≤ M₁
  /-- Uniform bound $|\nabla_{i j} E_k(\theta)| \le M_2$. -/
  bound_partial2 : ∀ (k : ℕ) (i j : Fin p) (θ : ParamSpace p), |partial2 (E k) i j θ| ≤ M₂
  /-- Uniform bound $|\nabla_{i j s} E_k(\theta)| \le M_3$. -/
  bound_partial3 : ∀ (k : ℕ) (i j s : Fin p) (θ : ParamSpace p), |partial3 (E k) i j s θ| ≤ M₃
  /-- Uniform bound $|\nabla_{i j s r} E_k(\theta)| \le M_4$. -/
  bound_partial4 : ∀ (k : ℕ) (i j s r : Fin p) (θ : ParamSpace p),
    |partial4 (E k) i j s r θ| ≤ M₄

/-- Single-constant fourth-order smoothness bound (`eq:bounded-smoothness-assumption` in
`main.tex:204`), where $M_1 = M_2 = M_3 = M_4 = M$. -/
def HasUniformSmoothnessBound {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (M : ℝ) : Prop :=
  HasBoundedFourDerivatives E M M M M

/-- Characterization of `HasUniformSmoothnessBound`. -/
lemma hasUniformSmoothnessBound_iff {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (M : ℝ) :
    HasUniformSmoothnessBound E M ↔ HasBoundedFourDerivatives E M M M M :=
  Iff.rfl

/-- Projection from `HasUniformSmoothnessBound` to `HasBoundedFourDerivatives`. -/
lemma HasUniformSmoothnessBound.toHasBoundedFourDerivatives {p : ℕ}
    {E : ℕ → ParamSpace p → ℝ} {M : ℝ} (h : HasUniformSmoothnessBound E M) :
    HasBoundedFourDerivatives E M M M M :=
  h

/-! ### 5. One-Norm, Perturbed One-Norm, and Remark 1.2 -/

/-- The standard $\ell_1$ norm $\|\mathbf{v}\|_1 = \sum_{i=1}^p |v_i|$ on $\mathbb{R}^p$. -/
noncomputable def oneNorm {p : ℕ} (v : ParamSpace p) : ℝ :=
  ∑ i : Fin p, |v.ofLp i|

/-- Definitional unfolding of `oneNorm`. -/
lemma oneNorm_def {p : ℕ} (v : ParamSpace p) :
    oneNorm v = ∑ i : Fin p, |v.ofLp i| := by rfl

/-- The perturbed one-norm
$\|\mathbf{v}\|_{1,\varepsilon} = \sum_{i=1}^p \sqrt{v_i^2 + \varepsilon}$
(`main.tex:95, 114`). -/
noncomputable def perturbedOneNorm {p : ℕ} (ε : ℝ) (v : ParamSpace p) : ℝ :=
  ∑ i : Fin p, Real.sqrt ((v.ofLp i) ^ 2 + ε)

/-- Definitional unfolding of `perturbedOneNorm`. -/
lemma perturbedOneNorm_def {p : ℕ} (ε : ℝ) (v : ParamSpace p) :
    perturbedOneNorm ε v = ∑ i : Fin p, Real.sqrt ((v.ofLp i) ^ 2 + ε) := by rfl

/-- The Euclidean gradient vector $\nabla f(\theta) \in \mathbb{R}^p$ with components
$\nabla_i f(\theta)$. -/
noncomputable def gradVec {p : ℕ} (f : ParamSpace p → ℝ) (θ : ParamSpace p) : ParamSpace p :=
  WithLp.toLp 2 (fun i : Fin p ↦ partial1 f i θ)

/-- Definitional unfolding of `gradVec`. -/
lemma gradVec_def {p : ℕ} (f : ParamSpace p → ℝ) (θ : ParamSpace p) :
    gradVec f θ = WithLp.toLp 2 (fun i : Fin p ↦ partial1 f i θ) := by rfl

@[simp]
lemma gradVec_ofLp_apply {p : ℕ} (f : ParamSpace p → ℝ) (θ : ParamSpace p) (i : Fin p) :
    (gradVec f θ).ofLp i = partial1 f i θ := by
  rfl

/-- Squared Euclidean norm of `gradVec f θ` expressed as sum of squared partial derivatives. -/
lemma norm_sq_gradVec_eq {p : ℕ} (f : ParamSpace p → ℝ) (θ : ParamSpace p) :
    ‖gradVec f θ‖ ^ 2 = ∑ i : Fin p, (partial1 f i θ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- At $\varepsilon = 0$, the perturbed one-norm coincides with the standard one-norm
(`main.tex:114`). -/
@[simp]
lemma perturbedOneNorm_zero_eq_oneNorm {p : ℕ} (v : ParamSpace p) :
    perturbedOneNorm 0 v = oneNorm v := by
  unfold perturbedOneNorm oneNorm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_zero, Real.sqrt_sq_eq_abs]

/-- At the zero vector $\mathbf{0} \in \mathbb{R}^p$,
$\|\mathbf{0}\|_{1,\varepsilon} = p \sqrt{\varepsilon}$, which is strictly positive whenever
$p \ge 1$ and $\varepsilon > 0$ (confirming `main.tex:114` that $\|\cdot\|_{1,\varepsilon}$ is not
a norm for $\varepsilon > 0$). -/
@[simp]
lemma perturbedOneNorm_zero_vec {p : ℕ} (ε : ℝ) :
    perturbedOneNorm ε (0 : ParamSpace p) = (p : ℝ) * Real.sqrt ε := by
  simp [perturbedOneNorm]

/-- Remark 1.2 (`main.tex`, Section 1.2): for $\varepsilon > 0$, the function
$x \mapsto (\sqrt{x + \varepsilon})^{-1}$ has derivative
$-\frac{1}{2 (x + \varepsilon)^{3/2}}$ on $[0, \infty)$, which is uniformly bounded in absolute
value by $\frac{1}{2 \varepsilon \sqrt{\varepsilon}}$. -/
lemma remark_inv_sqrt_deriv_bound {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ ↦ (Real.sqrt (y + ε))⁻¹)
      (-(1 / (2 * (Real.sqrt (x + ε)) ^ 3))) x ∧
    |-(1 / (2 * (Real.sqrt (x + ε)) ^ 3))| ≤ 1 / (2 * (Real.sqrt ε) ^ 3) := by
  have hxε : 0 < x + ε := by linarith
  have hsqrt_pos : 0 < Real.sqrt (x + ε) := Real.sqrt_pos.mpr hxε
  have hd_add : HasDerivAt (fun y : ℝ ↦ y + ε) 1 x := by
    simpa using (hasDerivAt_id x).add_const ε
  have hd_sqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y + ε))
      (1 / (2 * Real.sqrt (x + ε))) x := by
    simpa using hd_add.sqrt hxε.ne'
  have hd_inv : HasDerivAt (fun y : ℝ ↦ (Real.sqrt (y + ε))⁻¹)
      (-(1 / (2 * Real.sqrt (x + ε))) / (Real.sqrt (x + ε)) ^ 2) x :=
    hd_sqrt.inv hsqrt_pos.ne'
  refine ⟨?_, ?_⟩
  · convert hd_inv using 1
    ring
  · rw [abs_neg, abs_of_pos (by positivity)]
    have hle : Real.sqrt ε ≤ Real.sqrt (x + ε) := Real.sqrt_le_sqrt (by linarith)
    have hpow : (Real.sqrt ε) ^ 3 ≤ (Real.sqrt (x + ε)) ^ 3 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg ε) hle 3
    have hεsqrt : 0 < (Real.sqrt ε) ^ 3 := pow_pos (Real.sqrt_pos.mpr hε) 3
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

end Papers.arxiv_2309_00079
