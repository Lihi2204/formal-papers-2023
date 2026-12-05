module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Anastasios Kyrillidis,
   "Provable Accelerated Convergence of Nesterov's Momentum for Deep ReLU Neural Networks",
   arXiv:2306.08109 (v1), https://arxiv.org/abs/2306.08109. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Optimization.FirstOrder.PolyakStepsize
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Partitioned Optimization Setup, Partial Strong Convexity, and Auxiliary Gradient Bounds

Foundational definitions, standing assumptions, partition-agnostic dynamics, auxiliary gradient
bounds, and smooth strongly convex embedding for `arXiv:2306.08109v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_08109.concatPermEquiv`, `Papers.arxiv_2306_08109.IsPartitionedEquiv`:
  isometric coordinate-permutation splitting of `ℝ^d` and partitioned objective equivalence.
* `Papers.arxiv_2306_08109.grad₁`, `Papers.arxiv_2306_08109.grad₁_def`,
  `Papers.arxiv_2306_08109.grad₂`, `Papers.arxiv_2306_08109.grad₂_def`,
  `Papers.arxiv_2306_08109.jointGrad`,
  `Papers.arxiv_2306_08109.gradient_comp_ofLp_eq_jointGrad`:
  partial Euclidean gradients and joint `L²`-product gradient.
* `Papers.arxiv_2306_08109.gdIter`, `Papers.arxiv_2306_08109.nesterovIter`,
  `Papers.arxiv_2306_08109.nesterovFlatIter`,
  `Papers.arxiv_2306_08109.nesterovFlatIter_partition_agnostic`: partitioned gradient descent
  and Nesterov momentum recursions with partition-agnosticism under coordinate permutations.
* `Papers.arxiv_2306_08109.paramBall`, `Papers.arxiv_2306_08109.conditionNumber`,
  `Papers.arxiv_2306_08109.IsPartialStronglyConvex`, `Papers.arxiv_2306_08109.IsPartialSmooth`,
  `Papers.arxiv_2306_08109.partialMinimizer`, `Papers.arxiv_2306_08109.IsLossSmoothMatch`,
  `Papers.arxiv_2306_08109.IsSecondLipschitz`,
  `Papers.arxiv_2306_08109.IsFirstGradSecondLipschitz`,
  `Papers.arxiv_2306_08109.HasUniversalPartialMin`: extended-radius parameter balls, partial
  condition number, slice minimizers, and standing assumptions.
* `Papers.arxiv_2306_08109.norm_grad₁_sq_le`, `Papers.arxiv_2306_08109.norm_grad_loss_sq_le`,
  `Papers.arxiv_2306_08109.norm_grad₂_sq_le`,
  `Papers.arxiv_2306_08109.strongConvex_smooth_satisfies_assumptions`: self-bounding gradient
  inequalities and embedding of globally strongly convex smooth objectives.

## Source correspondence

Read against `main.tex` (`arXiv:2306.08109v1`):

* Section `\label{sec:preliminary}` (Partitioned Equivalence, Condition
  Number, Remark 1): `concatPermEquiv`, `IsPartitionedEquiv`, `grad₁`, `grad₂`, `jointGrad`,
  `gdIter`, `nesterovIter`, `nesterovFlatIter`, `nesterovFlatIter_partition_agnostic`, `paramBall`,
  `conditionNumber`.
* Assumptions `\label{asump:strong_cvx}`–`\label{asump:universal_opt}`: `IsPartialStronglyConvex`,
  `IsPartialSmooth`, `IsLossSmoothMatch`, `IsSecondLipschitz`, `IsFirstGradSecondLipschitz`,
  `HasUniversalPartialMin`, `partialMinimizer`.
* Theorem `\label{theo:strong_cvx_smooth_suffice}`:
  `strongConvex_smooth_satisfies_assumptions`.
* Auxiliary Lemmas `\label{lem:smooth_grad_bound}`,
  `\label{lem:du_grad_bound}`: `norm_grad₁_sq_le`, `norm_grad_loss_sq_le`, `norm_grad₂_sq_le`.

## Formalization Notes

1. In `\label{asump:g_smooth}` (`main.tex` line 309), the display inequality swaps `g(s₁)` and
   `g(s₂)`; the swapped inequality fails on `g(s) = ‖s‖₂² / 2` and forces any differentiable `g`
   to be constant (`errata_asump_g_smooth_swapped_forces_constant`,
   `errata_asump_g_smooth_swapped_mse_counterexample`).
2. In `\label{lem:du_grad_bound}` (`main.tex` line 1848), the statement omits squaring `G₁`
   (whereas line 1858 derives `2 G₁² L₂ (f(x, u) - f⋆)`) and omits `0 < Ru` when `d₂ > 0`
   (`errata_du_grad_bound_zero_radius_counterexample`,
   `errata_du_grad_bound_linear_G1_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2306_08109

open Filter Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

local notation "Euc" d:max => EuclideanSpace ℝ (Fin d)

/-! ### Partitioned Euclidean parameter spaces and partitioned equivalence -/

section Partition

variable {d₁ d₂ d : ℕ}

/-- Isometric linear equivalence permuting coordinates of `EuclideanSpace ℝ (Fin d)` by `σ` and
splitting them into `WithLp 2 (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂))`. -/
noncomputable def concatPermEquiv (hd : d₁ + d₂ = d) (σ : Equiv.Perm (Fin d)) :
    Euc d ≃ₗᵢ[ℝ] WithLp 2 (Euc d₁ × Euc d₂) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((σ.trans (finCongr hd.symm)).trans finSumFinEquiv.symm)).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 fun _ ↦ ℝ)

theorem concatPermEquiv_def (hd : d₁ + d₂ = d) (σ : Equiv.Perm (Fin d)) :
    concatPermEquiv hd σ =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        ((σ.trans (finCongr hd.symm)).trans finSumFinEquiv.symm)).trans
        (PiLp.sumPiLpEquivProdLpPiLp 2 fun _ ↦ ℝ) := rfl

@[simp, grind =]
theorem concatPermEquiv_fst_apply (hd : d₁ + d₂ = d) (σ : Equiv.Perm (Fin d)) (w : Euc d)
    (i : Fin d₁) :
    (concatPermEquiv hd σ w).fst i = w (σ.symm (Fin.cast hd (Fin.castAdd d₂ i))) := rfl

@[simp, grind =]
theorem concatPermEquiv_snd_apply (hd : d₁ + d₂ = d) (σ : Equiv.Perm (Fin d)) (w : Euc d)
    (j : Fin d₂) :
    (concatPermEquiv hd σ w).snd j = w (σ.symm (Fin.cast hd (Fin.natAdd d₁ j))) := rfl

@[simp, grind =]
theorem concatPermEquiv_add_zero_refl_fst (w : Euc d) :
    (concatPermEquiv (Nat.add_zero d) (Equiv.refl (Fin d)) w).fst = w :=
  PiLp.ext fun _ ↦ congrArg w (Fin.ext rfl)

/-- Partitioned equivalence between `f : ℝ^{d₁} × ℝ^{d₂} → ℝ` and `fHat : ℝ^d → ℝ`: `d₁ + d₂ = d`
and a coordinate permutation `σ` identifies `fHat` with `f` via `concatPermEquiv`. -/
def IsPartitionedEquiv (f : Euc d₁ × Euc d₂ → ℝ) (fHat : Euc d → ℝ) : Prop :=
  ∃ (hd : d₁ + d₂ = d) (σ : Equiv.Perm (Fin d)), ∀ w, fHat w = f (concatPermEquiv hd σ w).ofLp

theorem isPartitionedEquiv_def (f : Euc d₁ × Euc d₂ → ℝ) (fHat : Euc d → ℝ) :
    IsPartitionedEquiv f fHat =
      (∃ (hd : d₁ + d₂ = d) (σ : Equiv.Perm (Fin d)),
        ∀ w, fHat w = f (concatPermEquiv hd σ w).ofLp) := rfl

@[simp, grind =]
theorem isPartitionedEquiv_iff {f : Euc d₁ × Euc d₂ → ℝ} {fHat : Euc d → ℝ} :
    IsPartitionedEquiv f fHat ↔
      ∃ (hd : d₁ + d₂ = d) (σ : Equiv.Perm (Fin d)),
        ∀ w, fHat w = f (concatPermEquiv hd σ w).ofLp := Iff.rfl

end Partition

/-! ### Partial Euclidean gradients and joint gradient -/

private lemma toDual_real_eq_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v : E) : InnerProductSpace.toDual ℝ E v = innerSL ℝ v := by ext; rfl

private lemma hasGradientAt_iff_hasFDerivAt_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ϕ : E → ℝ} {g x : E} :
    HasGradientAt ϕ g x ↔ HasFDerivAt ϕ (innerSL ℝ g) x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_real_eq_innerSL]

private lemma linearIsometryEquiv_map_gradient {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (e : E ≃ₗᵢ[ℝ] F) (ϕ : F → ℝ) (x : E) :
    e (gradient (ϕ ∘ e) x) = gradient ϕ (e x) := by
  by_cases hd : DifferentiableAt ℝ ϕ (e x)
  · have hg := hasGradientAt_iff_hasFDerivAt_innerSL.mp hd.hasGradientAt
    have hcomp := hg.comp x e.toContinuousLinearEquiv.hasFDerivAt
    have hdual : (innerSL ℝ (gradient ϕ (e x))).comp
        e.toContinuousLinearEquiv.toContinuousLinearMap =
        innerSL ℝ (e.symm (gradient ϕ (e x))) := by
      ext u
      simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe, innerSL_apply_apply]
      rw [← e.symm.inner_map_map (gradient ϕ (e x)) (e u), e.symm_apply_apply]
    rw [(hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hdual ▸ hcomp)).gradient, e.apply_symm_apply]
  · have hnd : ¬ DifferentiableAt ℝ (ϕ ∘ e) x := fun hc ↦ hd <| by
      have heq : ϕ = (ϕ ∘ e) ∘ e.symm := by ext y; simp
      have hc' : DifferentiableAt ℝ (ϕ ∘ e) (e.symm (e x)) := (e.symm_apply_apply x).symm ▸ hc
      exact heq ▸ hc'.comp (e x) e.symm.toContinuousLinearEquiv.differentiableAt
    rw [gradient_eq_zero_of_not_differentiableAt hd, gradient_eq_zero_of_not_differentiableAt hnd,
      map_zero]

section Gradients

variable {d₁ d₂ : ℕ}

/-- Partial Euclidean gradient `∇₁f(x, u)` of `f` with respect to `x`. -/
noncomputable def grad₁ (f : Euc d₁ × Euc d₂ → ℝ) (x : Euc d₁) (u : Euc d₂) : Euc d₁ :=
  gradient (fun x' ↦ f (x', u)) x

theorem grad₁_def (f : Euc d₁ × Euc d₂ → ℝ) (x : Euc d₁) (u : Euc d₂) :
    grad₁ f x u = gradient (fun x' ↦ f (x', u)) x := rfl

/-- Partial Euclidean gradient `∇₂f(x, u)` of `f` with respect to `u`. -/
noncomputable def grad₂ (f : Euc d₁ × Euc d₂ → ℝ) (x : Euc d₁) (u : Euc d₂) : Euc d₂ :=
  gradient (fun u' ↦ f (x, u')) u

theorem grad₂_def (f : Euc d₁ × Euc d₂ → ℝ) (x : Euc d₁) (u : Euc d₂) :
    grad₂ f x u = gradient (fun u' ↦ f (x, u')) u := rfl

/-- Characterization of `grad₁` from a partial Fréchet derivative in the first variable. -/
theorem grad₁_eq_of_hasFDerivAt {f : Euc d₁ × Euc d₂ → ℝ} {x g : Euc d₁} {u : Euc d₂}
    (hd : HasFDerivAt (fun x' ↦ f (x', u)) (innerSL ℝ g) x) : grad₁ f x u = g :=
  (hasGradientAt_iff_hasFDerivAt_innerSL.mpr hd).gradient

/-- Characterization of `grad₂` from a partial Fréchet derivative in the second variable. -/
theorem grad₂_eq_of_hasFDerivAt {f : Euc d₁ × Euc d₂ → ℝ} {x : Euc d₁} {u g : Euc d₂}
    (hd : HasFDerivAt (fun u' ↦ f (x, u')) (innerSL ℝ g) u) : grad₂ f x u = g :=
  (hasGradientAt_iff_hasFDerivAt_innerSL.mpr hd).gradient

/-- Joint Euclidean gradient `∇f(x, u) = (∇₁f(x, u), ∇₂f(x, u))` in the `L²` product space. -/
noncomputable def jointGrad (f : Euc d₁ × Euc d₂ → ℝ) (x : Euc d₁) (u : Euc d₂) :
    WithLp 2 (Euc d₁ × Euc d₂) :=
  WithLp.toLp 2 (grad₁ f x u, grad₂ f x u)

theorem jointGrad_def (f : Euc d₁ × Euc d₂ → ℝ) (x : Euc d₁) (u : Euc d₂) :
    jointGrad f x u = WithLp.toLp 2 (grad₁ f x u, grad₂ f x u) := rfl

@[simp, grind =] theorem jointGrad_fst (f : Euc d₁ × Euc d₂ → ℝ) (x : Euc d₁) (u : Euc d₂) :
    (jointGrad f x u).fst = grad₁ f x u := rfl

@[simp, grind =] theorem jointGrad_snd (f : Euc d₁ × Euc d₂ → ℝ) (x : Euc d₁) (u : Euc d₂) :
    (jointGrad f x u).snd = grad₂ f x u := rfl

theorem jointGrad_ofLp (f : Euc d₁ × Euc d₂ → ℝ) (x : Euc d₁) (u : Euc d₂) :
    (jointGrad f x u).ofLp = (grad₁ f x u, grad₂ f x u) := rfl

/-- Squared Euclidean norm decomposition `‖∇f(x, u)‖² = ‖∇₁f(x, u)‖² + ‖∇₂f(x, u)‖²`. -/
@[simp, grind =] theorem norm_jointGrad_sq (f : Euc d₁ × Euc d₂ → ℝ) (x : Euc d₁) (u : Euc d₂) :
    ‖jointGrad f x u‖ ^ 2 = ‖grad₁ f x u‖ ^ 2 + ‖grad₂ f x u‖ ^ 2 := by
  simp [jointGrad_def, WithLp.prod_norm_sq_eq_of_L2]

/-- Lower bound `‖∇₁f(x, u)‖² ≤ ‖∇f(x, u)‖²` from orthogonal decomposition of `jointGrad`. -/
theorem le_norm_jointGrad_sq_left (f : Euc d₁ × Euc d₂ → ℝ) (x : Euc d₁) (u : Euc d₂) :
    ‖grad₁ f x u‖ ^ 2 ≤ ‖jointGrad f x u‖ ^ 2 := by
  rw [norm_jointGrad_sq]; linarith [sq_nonneg ‖grad₂ f x u‖]

/-- Lower bound `‖∇₂f(x, u)‖² ≤ ‖∇f(x, u)‖²` from orthogonal decomposition of `jointGrad`. -/
theorem le_norm_jointGrad_sq_right (f : Euc d₁ × Euc d₂ → ℝ) (x : Euc d₁) (u : Euc d₂) :
    ‖grad₂ f x u‖ ^ 2 ≤ ‖jointGrad f x u‖ ^ 2 := by
  rw [norm_jointGrad_sq]; linarith [sq_nonneg ‖grad₁ f x u‖]

/-- When `f ∘ WithLp.ofLp` is Fréchet differentiable at `(x, u)`, its gradient on the `L²` product
space coincides with `jointGrad f x u`. -/
theorem gradient_comp_ofLp_eq_jointGrad {f : Euc d₁ × Euc d₂ → ℝ} {x : Euc d₁} {u : Euc d₂}
    (hd : DifferentiableAt ℝ (f ∘ WithLp.ofLp) (WithLp.toLp 2 (x, u))) :
    gradient (f ∘ WithLp.ofLp) (WithLp.toLp 2 (x, u)) = jointGrad f x u := by
  set F : WithLp 2 (Euc d₁ × Euc d₂) → ℝ := f ∘ WithLp.ofLp
  set p := WithLp.toLp 2 (x, u)
  have hg : HasFDerivAt F (innerSL ℝ (gradient F p)) p :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp hd.hasGradientAt
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d₁) (Euc d₂)).symm
  have hx_emb : HasFDerivAt (fun x' ↦ WithLp.toLp 2 (x', u))
      (e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)) x :=
    e.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const u x))
  have hu_emb : HasFDerivAt (fun u' ↦ WithLp.toLp 2 (x, u'))
      (e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)) u :=
    e.hasFDerivAt.comp u ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id u))
  have hdx := hg.comp x hx_emb
  have hdu := hg.comp u hu_emb
  have hg₁ : grad₁ f x u = (gradient F p).fst :=
    grad₁_eq_of_hasFDerivAt (hdx.congr_fderiv (by
      ext dx; simp [e, -inner_gradient_left]))
  have hg₂ : grad₂ f x u = (gradient F p).snd :=
    grad₂_eq_of_hasFDerivAt (hdu.congr_fderiv (by
      ext du; simp [e, -inner_gradient_left]))
  exact WithLp.ofLp_injective 2 (Prod.ext hg₁.symm hg₂.symm)

end Gradients

/-! ### Gradient descent, Nesterov's momentum, and partition-agnosticism -/

section Dynamics

variable {d₁ d₂ d : ℕ} (f : Euc d₁ × Euc d₂ → ℝ) (η β : ℝ) (x₀ : Euc d₁) (u₀ : Euc d₂)

/-- Constant-stepsize gradient descent trajectory `(x_k, u_k)` for a partitioned objective `f`. -/
noncomputable def gdIter : ℕ → Euc d₁ × Euc d₂ :=
  Nat.rec (x₀, u₀) fun _ p ↦ (p.1 - η • grad₁ f p.1 p.2, p.2 - η • grad₂ f p.1 p.2)

theorem gdIter_def (k : ℕ) :
    gdIter f η x₀ u₀ k =
      Nat.rec (x₀, u₀) (fun _ p ↦ (p.1 - η • grad₁ f p.1 p.2, p.2 - η • grad₂ f p.1 p.2)) k := rfl

@[simp, grind =] theorem gdIter_zero : gdIter f η x₀ u₀ 0 = (x₀, u₀) := rfl

theorem gdIter_succ (k : ℕ) :
    gdIter f η x₀ u₀ (k + 1) =
      ((gdIter f η x₀ u₀ k).1 - η • grad₁ f (gdIter f η x₀ u₀ k).1 (gdIter f η x₀ u₀ k).2,
       (gdIter f η x₀ u₀ k).2 - η • grad₂ f (gdIter f η x₀ u₀ k).1 (gdIter f η x₀ u₀ k).2) := rfl

@[simp, grind =] theorem gdIter_succ_fst (k : ℕ) :
    (gdIter f η x₀ u₀ (k + 1)).1 =
      (gdIter f η x₀ u₀ k).1 - η • grad₁ f (gdIter f η x₀ u₀ k).1 (gdIter f η x₀ u₀ k).2 := rfl

@[simp, grind =] theorem gdIter_succ_snd (k : ℕ) :
    (gdIter f η x₀ u₀ (k + 1)).2 =
      (gdIter f η x₀ u₀ k).2 - η • grad₂ f (gdIter f η x₀ u₀ k).1 (gdIter f η x₀ u₀ k).2 := rfl

/-- Nesterov's momentum state sequence `((x_k, u_k), (y_k, v_k))` with step size `η`, momentum
parameter `β`, and initialization `y₀ = x₀`, `v₀ = u₀`. -/
noncomputable def nesterovIter : ℕ → (Euc d₁ × Euc d₂) × (Euc d₁ × Euc d₂) :=
  Nat.rec ((x₀, u₀), (x₀, u₀)) fun _ s ↦
    let xNext := s.2.1 - η • grad₁ f s.2.1 s.2.2
    let uNext := s.2.2 - η • grad₂ f s.2.1 s.2.2
    ((xNext, uNext), (xNext + β • (xNext - s.1.1), uNext + β • (uNext - s.1.2)))

theorem nesterovIter_def (k : ℕ) :
    nesterovIter f η β x₀ u₀ k =
      Nat.rec ((x₀, u₀), (x₀, u₀))
        (fun _ s ↦
          let xNext := s.2.1 - η • grad₁ f s.2.1 s.2.2
          let uNext := s.2.2 - η • grad₂ f s.2.1 s.2.2
          ((xNext, uNext), (xNext + β • (xNext - s.1.1), uNext + β • (uNext - s.1.2)))) k := rfl

@[simp, grind =]
theorem nesterovIter_zero : nesterovIter f η β x₀ u₀ 0 = ((x₀, u₀), (x₀, u₀)) := rfl

/-- First primary iterate `x_k` of partitioned Nesterov momentum. -/
noncomputable def nesterovX (k : ℕ) : Euc d₁ := (nesterovIter f η β x₀ u₀ k).1.1

/-- Second primary iterate `u_k` of partitioned Nesterov momentum. -/
noncomputable def nesterovU (k : ℕ) : Euc d₂ := (nesterovIter f η β x₀ u₀ k).1.2

/-- First extrapolated iterate `y_k` of partitioned Nesterov momentum. -/
noncomputable def nesterovY (k : ℕ) : Euc d₁ := (nesterovIter f η β x₀ u₀ k).2.1

/-- Second extrapolated iterate `v_k` of partitioned Nesterov momentum. -/
noncomputable def nesterovV (k : ℕ) : Euc d₂ := (nesterovIter f η β x₀ u₀ k).2.2

theorem nesterovX_def (k : ℕ) : nesterovX f η β x₀ u₀ k = (nesterovIter f η β x₀ u₀ k).1.1 := rfl
theorem nesterovU_def (k : ℕ) : nesterovU f η β x₀ u₀ k = (nesterovIter f η β x₀ u₀ k).1.2 := rfl
theorem nesterovY_def (k : ℕ) : nesterovY f η β x₀ u₀ k = (nesterovIter f η β x₀ u₀ k).2.1 := rfl
theorem nesterovV_def (k : ℕ) : nesterovV f η β x₀ u₀ k = (nesterovIter f η β x₀ u₀ k).2.2 := rfl

@[simp, grind =] theorem nesterovX_zero : nesterovX f η β x₀ u₀ 0 = x₀ := rfl
@[simp, grind =] theorem nesterovU_zero : nesterovU f η β x₀ u₀ 0 = u₀ := rfl
@[simp, grind =] theorem nesterovY_zero : nesterovY f η β x₀ u₀ 0 = x₀ := rfl
@[simp, grind =] theorem nesterovV_zero : nesterovV f η β x₀ u₀ 0 = u₀ := rfl

@[simp, grind =] theorem nesterovX_succ (k : ℕ) :
    nesterovX f η β x₀ u₀ (k + 1) =
      nesterovY f η β x₀ u₀ k -
        η • grad₁ f (nesterovY f η β x₀ u₀ k) (nesterovV f η β x₀ u₀ k) := rfl

@[simp, grind =] theorem nesterovU_succ (k : ℕ) :
    nesterovU f η β x₀ u₀ (k + 1) =
      nesterovV f η β x₀ u₀ k -
        η • grad₂ f (nesterovY f η β x₀ u₀ k) (nesterovV f η β x₀ u₀ k) := rfl

@[simp, grind =] theorem nesterovY_succ (k : ℕ) :
    nesterovY f η β x₀ u₀ (k + 1) =
      nesterovX f η β x₀ u₀ (k + 1) +
        β • (nesterovX f η β x₀ u₀ (k + 1) - nesterovX f η β x₀ u₀ k) := rfl

@[simp, grind =] theorem nesterovV_succ (k : ℕ) :
    nesterovV f η β x₀ u₀ (k + 1) =
      nesterovU f η β x₀ u₀ (k + 1) +
        β • (nesterovU f η β x₀ u₀ (k + 1) - nesterovU f η β x₀ u₀ k) := rfl

theorem nesterovY_sub_nesterovX (k : ℕ) :
    nesterovY f η β x₀ u₀ (k + 1) - nesterovX f η β x₀ u₀ (k + 1) =
      β • (nesterovX f η β x₀ u₀ (k + 1) - nesterovX f η β x₀ u₀ k) := add_sub_cancel_left _ _

theorem nesterovV_sub_nesterovU (k : ℕ) :
    nesterovV f η β x₀ u₀ (k + 1) - nesterovU f η β x₀ u₀ (k + 1) =
      β • (nesterovU f η β x₀ u₀ (k + 1) - nesterovU f η β x₀ u₀ k) := add_sub_cancel_left _ _

/-- Unpartitioned Nesterov momentum sequence `(w_k, z_k)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def nesterovFlatIter (fHat : Euc d → ℝ) (η β : ℝ) (w₀ : Euc d) :
    ℕ → Euc d × Euc d :=
  Nat.rec (w₀, w₀) fun _ p ↦
    let wNext := p.2 - η • gradient fHat p.2
    (wNext, wNext + β • (wNext - p.1))

theorem nesterovFlatIter_def (fHat : Euc d → ℝ) (η β : ℝ) (w₀ : Euc d) (k : ℕ) :
    nesterovFlatIter fHat η β w₀ k =
      Nat.rec (w₀, w₀)
        (fun _ p ↦
          let wNext := p.2 - η • gradient fHat p.2
          (wNext, wNext + β • (wNext - p.1))) k := rfl

@[simp, grind =] theorem nesterovFlatIter_zero (fHat : Euc d → ℝ) (η β : ℝ) (w₀ : Euc d) :
    nesterovFlatIter fHat η β w₀ 0 = (w₀, w₀) := rfl

@[simp, grind =] theorem nesterovFlatIter_succ_fst (fHat : Euc d → ℝ) (η β : ℝ) (w₀ : Euc d)
    (k : ℕ) :
    (nesterovFlatIter fHat η β w₀ (k + 1)).1 =
      (nesterovFlatIter fHat η β w₀ k).2 -
        η • gradient fHat (nesterovFlatIter fHat η β w₀ k).2 := rfl

@[simp, grind =] theorem nesterovFlatIter_succ_snd (fHat : Euc d → ℝ) (η β : ℝ) (w₀ : Euc d)
    (k : ℕ) :
    (nesterovFlatIter fHat η β w₀ (k + 1)).2 =
      (nesterovFlatIter fHat η β w₀ (k + 1)).1 +
        β • ((nesterovFlatIter fHat η β w₀ (k + 1)).1 -
          (nesterovFlatIter fHat η β w₀ k).1) := rfl

/-- Partition-agnosticism of Nesterov's momentum: for any differentiable `fHat` related to `f` by
`concatPermEquiv hd σ`, unpartitioned Nesterov momentum on `ℝ^d` maps identically at every step `k`
onto `nesterovIter f η β`. -/
theorem nesterovFlatIter_partition_agnostic (hd : d₁ + d₂ = d) (σ : Equiv.Perm (Fin d))
    {f : Euc d₁ × Euc d₂ → ℝ} {fHat : Euc d → ℝ} (hDiff : Differentiable ℝ fHat)
    (hf : ∀ w : Euc d, fHat w = f (concatPermEquiv hd σ w).ofLp)
    (η β : ℝ) (w₀ : Euc d) (k : ℕ) :
    let p₀ := (concatPermEquiv hd σ w₀).ofLp
    ((concatPermEquiv hd σ (nesterovFlatIter fHat η β w₀ k).1).ofLp,
     (concatPermEquiv hd σ (nesterovFlatIter fHat η β w₀ k).2).ofLp) =
      nesterovIter f η β p₀.1 p₀.2 k := by
  set e := concatPermEquiv hd σ
  set F : WithLp 2 (Euc d₁ × Euc d₂) → ℝ := f ∘ WithLp.ofLp
  have hf_comp : fHat = F ∘ e := funext hf
  have hF_diff : Differentiable ℝ F := by
    have hEq : F = fHat ∘ e.symm := by ext q; simp [hf_comp]
    exact hEq ▸ hDiff.comp e.symm.toContinuousLinearEquiv.differentiable
  induction k with
  | zero => rfl
  | succ k ih =>
    set wk := (nesterovFlatIter fHat η β w₀ k).1
    set zk := (nesterovFlatIter fHat η β w₀ k).2
    have ih₁ : (e wk).ofLp = (nesterovIter f η β (e w₀).ofLp.1 (e w₀).ofLp.2 k).1 :=
      congrArg Prod.fst ih
    have ih₂ : (e zk).ofLp = (nesterovIter f η β (e w₀).ofLp.1 (e w₀).ofLp.2 k).2 :=
      congrArg Prod.snd ih
    have hgrad : (e (gradient fHat zk)).ofLp =
        (grad₁ f (e zk).ofLp.1 (e zk).ofLp.2, grad₂ f (e zk).ofLp.1 (e zk).ofLp.2) := by
      have hezk : e zk = WithLp.toLp 2 ((e zk).ofLp.1, (e zk).ofLp.2) := rfl
      rw [hf_comp, linearIsometryEquiv_map_gradient e F zk, hezk]
      dsimp only [F]
      rw [gradient_comp_ofLp_eq_jointGrad
        (hF_diff (WithLp.toLp 2 ((e zk).ofLp.1, (e zk).ofLp.2))), jointGrad_ofLp]
    have hstep₁ : (e (nesterovFlatIter fHat η β w₀ (k + 1)).1).ofLp =
        (nesterovIter f η β (e w₀).ofLp.1 (e w₀).ofLp.2 (k + 1)).1 := by
      rw [nesterovFlatIter_succ_fst, map_sub, map_smul, WithLp.ofLp_sub, WithLp.ofLp_smul,
        hgrad, ih₂]
      rfl
    have hstep₂ : (e (nesterovFlatIter fHat η β w₀ (k + 1)).2).ofLp =
        (nesterovIter f η β (e w₀).ofLp.1 (e w₀).ofLp.2 (k + 1)).2 := by
      rw [nesterovFlatIter_succ_snd, map_add, map_smul, map_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
        WithLp.ofLp_sub, hstep₁, ih₁]
      rfl
    exact Prod.ext hstep₁ hstep₂

end Dynamics

/-! ### Extended-radius parameter balls, condition number, and standing assumptions -/

/-- Closed parameter ball `{x | ENNReal.ofReal ‖x - c‖ ≤ R}` of extended radius `R : ℝ≥0∞`. -/
def paramBall {E : Type*} [SeminormedAddCommGroup E] (c : E) (R : ℝ≥0∞) : Set E :=
  {x | ENNReal.ofReal ‖x - c‖ ≤ R}

theorem paramBall_def {E : Type*} [SeminormedAddCommGroup E] (c : E) (R : ℝ≥0∞) :
    paramBall c R = {x | ENNReal.ofReal ‖x - c‖ ≤ R} := rfl

@[simp, grind =]
theorem mem_paramBall_iff {E : Type*} [SeminormedAddCommGroup E] {c x : E} {R : ℝ≥0∞} :
    x ∈ paramBall c R ↔ ENNReal.ofReal ‖x - c‖ ≤ R := Iff.rfl

theorem center_mem_paramBall {E : Type*} [SeminormedAddCommGroup E] (c : E) (R : ℝ≥0∞) :
    c ∈ paramBall c R := by simp

@[simp, grind =]
theorem paramBall_top {E : Type*} [SeminormedAddCommGroup E] (c : E) :
    paramBall c ⊤ = Set.univ := by ext; simp

@[simp, grind =]
theorem paramBall_zero {E : Type*} [NormedAddCommGroup E] (c : E) :
    paramBall c 0 = {c} := by ext x; simp [nonpos_iff_eq_zero, sub_eq_zero]

theorem paramBall_mono {E : Type*} [SeminormedAddCommGroup E] {c : E} {R₁ R₂ : ℝ≥0∞}
    (h : R₁ ≤ R₂) : paramBall c R₁ ⊆ paramBall c R₂ := fun _ hx ↦ hx.trans h

theorem paramBall_ofReal_eq_closedBall {E : Type*} [SeminormedAddCommGroup E] (c : E) {r : ℝ}
    (hr : 0 ≤ r) : paramBall c (ENNReal.ofReal r) = Metric.closedBall c r := by
  ext x; rw [mem_paramBall_iff, mem_closedBall_iff_norm, ENNReal.ofReal_le_ofReal_iff hr]

theorem mem_paramBall_ofReal_iff {E : Type*} [SeminormedAddCommGroup E] {c x : E} {r : ℝ}
    (hr : 0 ≤ r) : x ∈ paramBall c (ENNReal.ofReal r) ↔ ‖x - c‖ ≤ r :=
  ENNReal.ofReal_le_ofReal_iff hr

/-- Partial condition number `κ = L₁ / μ` of `f` with respect to its first parameter block. -/
noncomputable def conditionNumber (L₁ μ : ℝ) : ℝ := L₁ / μ

theorem conditionNumber_def (L₁ μ : ℝ) : conditionNumber L₁ μ = L₁ / μ := rfl

section Assumptions

variable {d₁ d₂ dHat : ℕ}

/-- Partial `μ`-strong convexity of `f` in its first parameter block over `u ∈ paramBall u₀ Ru`. -/
def IsPartialStronglyConvex (f : Euc d₁ × Euc d₂ → ℝ) (u₀ : Euc d₂) (Ru : ℝ≥0∞) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ u ∈ paramBall u₀ Ru, ∀ x y : Euc d₁,
    f (x, u) + ⟪grad₁ f x u, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f (y, u)

theorem isPartialStronglyConvex_def (f : Euc d₁ × Euc d₂ → ℝ) (u₀ : Euc d₂) (Ru : ℝ≥0∞) (μ : ℝ) :
    IsPartialStronglyConvex f u₀ Ru μ =
      (0 < μ ∧ ∀ u ∈ paramBall u₀ Ru, ∀ x y : Euc d₁,
        f (x, u) + ⟪grad₁ f x u, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f (y, u)) := rfl

@[simp, grind =]
theorem isPartialStronglyConvex_iff {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ : ℝ} :
    IsPartialStronglyConvex f u₀ Ru μ ↔
      0 < μ ∧ ∀ u ∈ paramBall u₀ Ru, ∀ x y : Euc d₁,
        f (x, u) + ⟪grad₁ f x u, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f (y, u) := Iff.rfl

/-- Partial `L₁`-smoothness of `f` in its first parameter block over `u ∈ paramBall u₀ Ru`. -/
def IsPartialSmooth (f : Euc d₁ × Euc d₂ → ℝ) (u₀ : Euc d₂) (Ru : ℝ≥0∞) (L₁ : ℝ) : Prop :=
  0 ≤ L₁ ∧ ∀ u ∈ paramBall u₀ Ru, ∀ x y : Euc d₁,
    f (y, u) ≤ f (x, u) + ⟪grad₁ f x u, y - x⟫_ℝ + L₁ / 2 * ‖y - x‖ ^ 2

theorem isPartialSmooth_def (f : Euc d₁ × Euc d₂ → ℝ) (u₀ : Euc d₂) (Ru : ℝ≥0∞) (L₁ : ℝ) :
    IsPartialSmooth f u₀ Ru L₁ =
      (0 ≤ L₁ ∧ ∀ u ∈ paramBall u₀ Ru, ∀ x y : Euc d₁,
        f (y, u) ≤ f (x, u) + ⟪grad₁ f x u, y - x⟫_ℝ + L₁ / 2 * ‖y - x‖ ^ 2) := rfl

@[simp, grind =]
theorem isPartialSmooth_iff {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂} {Ru : ℝ≥0∞} {L₁ : ℝ} :
    IsPartialSmooth f u₀ Ru L₁ ↔
      0 ≤ L₁ ∧ ∀ u ∈ paramBall u₀ Ru, ∀ x y : Euc d₁,
        f (y, u) ≤ f (x, u) + ⟪grad₁ f x u, y - x⟫_ℝ + L₁ / 2 * ‖y - x‖ ^ 2 := Iff.rfl

/-- Partial `μ`-strong convexity implies `StrongConvexOn Set.univ μ (fun x ↦ f (x, u))` for every
`u ∈ paramBall u₀ Ru`. -/
theorem IsPartialStronglyConvex.strongConvexOn_fst {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂}
    {Ru : ℝ≥0∞} {μ : ℝ} (hStrong : IsPartialStronglyConvex f u₀ Ru μ)
    {u : Euc d₂} (hu : u ∈ paramBall u₀ Ru) :
    StrongConvexOn Set.univ μ (fun x ↦ f (x, u)) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  set z := a • x₁ + b • x₂
  have hz₁ : x₁ - z = b • (x₁ - x₂) := by
    have hb1 : 1 - a = b := by linarith
    calc x₁ - (a • x₁ + b • x₂) = (1 - a) • x₁ - b • x₂ := by rw [sub_smul, one_smul]; abel
    _ = b • (x₁ - x₂) := by rw [hb1, smul_sub]
  have hz₂ : x₂ - z = -(a • (x₁ - x₂)) := by
    have ha1 : 1 - b = a := by linarith
    calc x₂ - (a • x₁ + b • x₂) = (1 - b) • x₂ - a • x₁ := by rw [sub_smul, one_smul]; abel
    _ = -(a • (x₁ - x₂)) := by rw [ha1, smul_sub]; abel
  have h₁ := hStrong.2 u hu z x₁
  have h₂ := hStrong.2 u hu z x₂
  rw [hz₁, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hb, mul_pow] at h₁
  rw [hz₂, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_of_nonneg ha,
    mul_pow] at h₂
  have hsum : (a + b) * f (z, u) +
      (a * (μ / 2 * (b ^ 2 * ‖x₁ - x₂‖ ^ 2)) + b * (μ / 2 * (a ^ 2 * ‖x₁ - x₂‖ ^ 2))) ≤
      a * f (x₁, u) + b * f (x₂, u) := by
    calc (a + b) * f (z, u) + _
        = a * (f (z, u) + b * ⟪grad₁ f z u, x₁ - x₂⟫_ℝ + μ / 2 * (b ^ 2 * ‖x₁ - x₂‖ ^ 2)) +
          b * (f (z, u) + -(a * ⟪grad₁ f z u, x₁ - x₂⟫_ℝ) + μ / 2 * (a ^ 2 * ‖x₁ - x₂‖ ^ 2)) := by
            ring
      _ ≤ a * f (x₁, u) + b * f (x₂, u) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
  have hcomb : a * (μ / 2 * (b ^ 2 * ‖x₁ - x₂‖ ^ 2)) + b * (μ / 2 * (a ^ 2 * ‖x₁ - x₂‖ ^ 2)) =
      a * b * (μ / 2 * ‖x₁ - x₂‖ ^ 2) := by
    calc _ = (a + b) * (a * b * (μ / 2 * ‖x₁ - x₂‖ ^ 2)) := by ring
    _ = a * b * (μ / 2 * ‖x₁ - x₂‖ ^ 2) := by rw [hab, one_mul]
  rw [hab, one_mul, hcomb] at hsum
  simp only [smul_eq_mul]; linarith

/-- Partial `μ`-strong convexity implies `ConvexOn ℝ Set.univ (fun x ↦ f (x, u))`. -/
theorem IsPartialStronglyConvex.convexOn_fst {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂}
    {Ru : ℝ≥0∞} {μ : ℝ} (hStrong : IsPartialStronglyConvex f u₀ Ru μ)
    {u : Euc d₂} (hu : u ∈ paramBall u₀ Ru) :
    ConvexOn ℝ Set.univ (fun x ↦ f (x, u)) := by
  refine ⟨convex_univ, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have hle := (hStrong.strongConvexOn_fst hu).2 hx₁ hx₂ ha hb hab
  have hnn : 0 ≤ a * b * (μ / 2 * ‖x₁ - x₂‖ ^ 2) := by have := hStrong.1; positivity
  simp only [smul_eq_mul] at hle ⊢; linarith

/-- Combining `IsPartialStronglyConvex` and `IsPartialSmooth` yields Fréchet differentiability of
`y ↦ f (y, u)` with derivative `innerSL ℝ (grad₁ f x u)`. -/
theorem IsPartialStronglyConvex.hasFDerivAt_fst {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂}
    {Ru : ℝ≥0∞} {μ L₁ : ℝ} (hStrong : IsPartialStronglyConvex f u₀ Ru μ)
    (hSmooth : IsPartialSmooth f u₀ Ru L₁) {u : Euc d₂} (hu : u ∈ paramBall u₀ Ru) (x : Euc d₁) :
    HasFDerivAt (fun y ↦ f (y, u)) (innerSL ℝ (grad₁ f x u)) x := by
  rw [← hasGradientAt_iff_hasFDerivAt_innerSL, hasGradientAt_iff_tendsto]
  have hμ : 0 < μ := hStrong.1
  have hbound : ∀ y : Euc d₁,
      ‖y - x‖⁻¹ * ‖f (y, u) - f (x, u) - ⟪grad₁ f x u, y - x⟫_ℝ‖ ≤ L₁ / 2 * ‖y - x‖ := fun y ↦ by
    by_cases hyx : y = x
    · subst hyx; simp
    · have hlow := hStrong.2 u hu x y
      have hupp := hSmooth.2 u hu x y
      have hnn : 0 ≤ μ / 2 * ‖y - x‖ ^ 2 := by positivity
      have habs : ‖f (y, u) - f (x, u) - ⟪grad₁ f x u, y - x⟫_ℝ‖ ≤ L₁ / 2 * ‖y - x‖ ^ 2 := by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
      have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      calc ‖y - x‖⁻¹ * ‖f (y, u) - f (x, u) - ⟪grad₁ f x u, y - x⟫_ℝ‖
          ≤ ‖y - x‖⁻¹ * (L₁ / 2 * ‖y - x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hpos.le)
        _ = L₁ / 2 * ‖y - x‖ := by field_simp
  have hlim : Tendsto (fun y : Euc d₁ ↦ L₁ / 2 * ‖y - x‖) (𝓝 x) (𝓝 (L₁ / 2 * ‖x - x‖)) :=
    (by fun_prop : Continuous _).tendsto x
  simp only [sub_self, norm_zero, mul_zero] at hlim
  exact squeeze_zero (fun _ ↦ by positivity) hbound hlim

/-- Combining `IsPartialStronglyConvex` and `IsPartialSmooth` yields global `L₁`-Lipschitzness of
`x ↦ grad₁ f x u` (`TauCeti.HasLipschitzGrad`) for every `u ∈ paramBall u₀ Ru`. -/
theorem IsPartialStronglyConvex.hasLipschitzGrad_fst {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂}
    {Ru : ℝ≥0∞} {μ L₁ : ℝ} (hStrong : IsPartialStronglyConvex f u₀ Ru μ)
    (hSmooth : IsPartialSmooth f u₀ Ru L₁) {u : Euc d₂} (hu : u ∈ paramBall u₀ Ru) :
    TauCeti.HasLipschitzGrad L₁ (fun x ↦ f (x, u)) (fun x ↦ grad₁ f x u) := by
  refine ⟨hSmooth.1, hStrong.hasFDerivAt_fst hSmooth hu, fun x y ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d₁ with rfl | hd₁
  · simp [Subsingleton.elim x y]
  · have hμL : μ ≤ L₁ := by
      let e₀ : Euc d₁ := EuclideanSpace.single ⟨0, hd₁⟩ 1
      have he₀ : ‖e₀ - 0‖ ^ 2 = 1 := by simp [e₀]
      have hlow := hStrong.2 u hu 0 e₀
      have hupp := hSmooth.2 u hu 0 e₀
      rw [he₀] at hlow hupp; linarith
    have hL₁ : 0 < L₁ := hStrong.1.trans_le hμL
    have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hL₁
      (hStrong.convexOn_fst hu) (hStrong.hasFDerivAt_fst hSmooth hu) (hSmooth.2 u hu) x y
    by_cases hg : ‖grad₁ f x u - grad₁ f y u‖ = 0
    · rw [hg]; positivity
    · have hg_pos : 0 < ‖grad₁ f x u - grad₁ f y u‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg)
      have hcs : ‖grad₁ f x u - grad₁ f y u‖ ^ 2 ≤
          L₁ * (‖grad₁ f x u - grad₁ f y u‖ * ‖x - y‖) :=
        hbh.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hL₁.le)
      exact le_of_mul_le_mul_left (by nlinarith) hg_pos

/-- When `0 < d₁`, partial `μ`-strong convexity and `L₁`-smoothness imply `μ ≤ L₁`, `0 < L₁`, and
`1 ≤ conditionNumber L₁ μ`. -/
theorem IsPartialStronglyConvex.mu_le_and_one_le_conditionNumber (hd₁ : 0 < d₁)
    {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ L₁ : ℝ}
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) (hSmooth : IsPartialSmooth f u₀ Ru L₁) :
    μ ≤ L₁ ∧ 0 < L₁ ∧ 1 ≤ conditionNumber L₁ μ := by
  let : Nontrivial (Euc d₁) := ⟨⟨0, EuclideanSpace.single ⟨0, hd₁⟩ 1, fun h ↦ by
    simpa using congrArg (fun v : Euc d₁ ↦ v ⟨0, hd₁⟩) h⟩⟩
  have h₀ := center_mem_paramBall u₀ Ru
  have hle : μ ≤ L₁ :=
    (hStrong.strongConvexOn_fst h₀).le_of_hasLipschitzGrad (hStrong.hasLipschitzGrad_fst hSmooth h₀)
  exact ⟨hle, hStrong.1.trans_le hle, (one_le_div hStrong.1).mpr hle⟩

/-- Slice minimizer `x⋆(u) = argmin_x f(x, u)` on `EuclideanSpace ℝ (Fin d₁)`, defaulting to `0`
when no global slice minimizer exists. -/
noncomputable def partialMinimizer (f : Euc d₁ × Euc d₂ → ℝ) (u : Euc d₂) : Euc d₁ := by
  classical
  exact if h : ∃ xStar, IsMinOn (fun x ↦ f (x, u)) Set.univ xStar then Classical.choose h else 0

theorem partialMinimizer_def (f : Euc d₁ × Euc d₂ → ℝ) (u : Euc d₂) :
    partialMinimizer f u = by
      classical
      exact if h : ∃ xStar, IsMinOn (fun x ↦ f (x, u)) Set.univ xStar
        then Classical.choose h else 0 := rfl

private lemma exists_isMinOn_slice {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ : ℝ}
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) {u : Euc d₂} (hu : u ∈ paramBall u₀ Ru) :
    ∃ xStar : Euc d₁, IsMinOn (fun x ↦ f (x, u)) Set.univ xStar := by
  have hμ : 0 < μ := hStrong.1
  have hcont : Continuous (fun x ↦ f (x, u)) :=
    continuousOn_univ.mp ((hStrong.convexOn_fst hu).continuousOn isOpen_univ)
  set R : ℝ := 2 * ‖grad₁ f 0 u‖ / μ + 1
  have hR_nn : 0 ≤ R := by positivity
  obtain ⟨xStar, _, hx_min⟩ := (isCompact_closedBall (0 : Euc d₁) R).exists_isMinOn
    ⟨0, mem_closedBall_self hR_nn⟩ hcont.continuousOn
  refine ⟨xStar, fun x _ ↦ ?_⟩
  by_cases hxR : x ∈ Metric.closedBall (0 : Euc d₁) R
  · exact hx_min hxR
  · have hfx0 : f (xStar, u) ≤ f (0, u) := hx_min (mem_closedBall_self hR_nn)
    have hgt : R < ‖x‖ := by simpa [mem_closedBall_iff_norm] using hxR
    have hlow := hStrong.2 u hu 0 x
    have hcs : -‖grad₁ f 0 u‖ * ‖x‖ ≤ ⟪grad₁ f 0 u, x⟫_ℝ := by
      have := abs_real_inner_le_norm (grad₁ f 0 u) x; linarith [(abs_le.mp this).1]
    rw [sub_zero] at hlow
    have hmul : 2 * ‖grad₁ f 0 u‖ < ‖x‖ * μ :=
      (div_lt_iff₀ hμ).mp (by linarith : 2 * ‖grad₁ f 0 u‖ / μ < ‖x‖)
    have hx_pos : 0 < ‖x‖ := hR_nn.trans_lt hgt
    have hquad : 0 < -‖grad₁ f 0 u‖ * ‖x‖ + μ / 2 * ‖x‖ ^ 2 := by nlinarith
    change f (xStar, u) ≤ f (x, u)
    linarith

/-- Under `IsPartialStronglyConvex`, `partialMinimizer f u` globally minimizes `x ↦ f (x, u)`. -/
theorem isMinOn_partialMinimizer {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ : ℝ}
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) {u : Euc d₂} (hu : u ∈ paramBall u₀ Ru) :
    IsMinOn (fun x ↦ f (x, u)) Set.univ (partialMinimizer f u) := by
  rw [partialMinimizer_def]
  split_ifs with hex
  · exact Classical.choose_spec hex
  · exact False.elim (hex (exists_isMinOn_slice hStrong hu))

theorem partialMinimizer_le {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ : ℝ}
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) {u : Euc d₂} (hu : u ∈ paramBall u₀ Ru)
    (x : Euc d₁) : f (partialMinimizer f u, u) ≤ f (x, u) :=
  isMinOn_partialMinimizer hStrong hu (mem_univ x)

/-- First-order stationarity `grad₁ f (partialMinimizer f u) u = 0` for `u ∈ paramBall u₀ Ru`. -/
theorem grad₁_partialMinimizer {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ : ℝ}
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) {u : Euc d₂} (hu : u ∈ paramBall u₀ Ru) :
    grad₁ f (partialMinimizer f u) u = 0 := by
  rw [grad₁_def]
  set ϕ : Euc d₁ → ℝ := fun x' ↦ f (x', u)
  set xStar := partialMinimizer f u
  by_cases hd : DifferentiableAt ℝ ϕ xStar
  · rw [gradient, ((isMinOn_partialMinimizer hStrong hu).isLocalMin univ_mem).fderiv_eq_zero,
      map_zero]
  · exact gradient_eq_zero_of_not_differentiableAt hd

/-- Quadratic growth of `f (·, u)` around `partialMinimizer f u`. -/
theorem norm_sub_partialMinimizer_sq_le {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂} {Ru : ℝ≥0∞}
    {μ : ℝ} (hStrong : IsPartialStronglyConvex f u₀ Ru μ) {u : Euc d₂}
    (hu : u ∈ paramBall u₀ Ru) (x : Euc d₁) :
    μ / 2 * ‖x - partialMinimizer f u‖ ^ 2 ≤ f (x, u) - f (partialMinimizer f u, u) :=
  (hStrong.strongConvexOn_fst hu).half_mul_norm_sub_sq_le_of_isMin
    (isMinOn_partialMinimizer hStrong hu) x

/-- Uniqueness of the global slice minimizer `partialMinimizer f u`. -/
theorem eq_partialMinimizer_of_isMinOn {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂} {Ru : ℝ≥0∞}
    {μ : ℝ} (hStrong : IsPartialStronglyConvex f u₀ Ru μ) {u : Euc d₂}
    (hu : u ∈ paramBall u₀ Ru) {x : Euc d₁} (hmin : IsMinOn (fun y ↦ f (y, u)) Set.univ x) :
    x = partialMinimizer f u := by
  have hq := norm_sub_partialMinimizer_sq_le hStrong hu x
  have hle : f (x, u) ≤ f (partialMinimizer f u, u) := hmin (mem_univ _)
  have hμ : 0 < μ := hStrong.1
  have hsq : ‖x - partialMinimizer f u‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Composite loss smoothness and global minimum matching: `f(x, u) = g(h(x, u))`, `g` is
`L₂`-smooth, and `inf g = inf f = fStar`. -/
def IsLossSmoothMatch (f : Euc d₁ × Euc d₂ → ℝ) (g : Euc dHat → ℝ)
    (h : Euc d₁ × Euc d₂ → Euc dHat) (L₂ fStar : ℝ) : Prop :=
  (∀ x u, f (x, u) = g (h (x, u))) ∧ TauCeti.HasLipschitzGrad L₂ g (gradient g) ∧
    IsGLB (Set.range g) fStar ∧ IsGLB (Set.range f) fStar

theorem isLossSmoothMatch_def (f : Euc d₁ × Euc d₂ → ℝ) (g : Euc dHat → ℝ)
    (h : Euc d₁ × Euc d₂ → Euc dHat) (L₂ fStar : ℝ) :
    IsLossSmoothMatch f g h L₂ fStar =
      ((∀ x u, f (x, u) = g (h (x, u))) ∧ TauCeti.HasLipschitzGrad L₂ g (gradient g) ∧
        IsGLB (Set.range g) fStar ∧ IsGLB (Set.range f) fStar) := rfl

@[simp, grind =]
theorem isLossSmoothMatch_iff {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ}
    {h : Euc d₁ × Euc d₂ → Euc dHat} {L₂ fStar : ℝ} :
    IsLossSmoothMatch f g h L₂ fStar ↔
      (∀ x u, f (x, u) = g (h (x, u))) ∧ TauCeti.HasLipschitzGrad L₂ g (gradient g) ∧
        IsGLB (Set.range g) fStar ∧ IsGLB (Set.range f) fStar := Iff.rfl

theorem IsLossSmoothMatch.fStar_le_loss {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ}
    {h : Euc d₁ × Euc d₂ → Euc dHat} {L₂ fStar : ℝ}
    (hLoss : IsLossSmoothMatch f g h L₂ fStar) (s : Euc dHat) : fStar ≤ g s :=
  hLoss.2.2.1.1 ⟨s, rfl⟩

theorem IsLossSmoothMatch.fStar_le_obj {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ}
    {h : Euc d₁ × Euc d₂ → Euc dHat} {L₂ fStar : ℝ}
    (hLoss : IsLossSmoothMatch f g h L₂ fStar) (x : Euc d₁) (u : Euc d₂) : fStar ≤ f (x, u) :=
  hLoss.2.2.2.1 ⟨(x, u), rfl⟩

/-- Second-argument `G₁`-Lipschitz continuity of `h(x, u)` on
`paramBall x₀ Rx × paramBall u₀ Ru`. -/
def IsSecondLipschitz (h : Euc d₁ × Euc d₂ → Euc dHat) (x₀ : Euc d₁) (Rx : ℝ≥0∞)
    (u₀ : Euc d₂) (Ru : ℝ≥0∞) (G₁ : ℝ) : Prop :=
  0 ≤ G₁ ∧ ∀ x ∈ paramBall x₀ Rx, ∀ u ∈ paramBall u₀ Ru, ∀ v ∈ paramBall u₀ Ru,
    ‖h (x, u) - h (x, v)‖ ≤ G₁ * ‖u - v‖

theorem isSecondLipschitz_def (h : Euc d₁ × Euc d₂ → Euc dHat) (x₀ : Euc d₁) (Rx : ℝ≥0∞)
    (u₀ : Euc d₂) (Ru : ℝ≥0∞) (G₁ : ℝ) :
    IsSecondLipschitz h x₀ Rx u₀ Ru G₁ =
      (0 ≤ G₁ ∧ ∀ x ∈ paramBall x₀ Rx, ∀ u ∈ paramBall u₀ Ru, ∀ v ∈ paramBall u₀ Ru,
        ‖h (x, u) - h (x, v)‖ ≤ G₁ * ‖u - v‖) := rfl

@[simp, grind =]
theorem isSecondLipschitz_iff {h : Euc d₁ × Euc d₂ → Euc dHat} {x₀ : Euc d₁} {Rx : ℝ≥0∞}
    {u₀ : Euc d₂} {Ru : ℝ≥0∞} {G₁ : ℝ} :
    IsSecondLipschitz h x₀ Rx u₀ Ru G₁ ↔
      0 ≤ G₁ ∧ ∀ x ∈ paramBall x₀ Rx, ∀ u ∈ paramBall u₀ Ru, ∀ v ∈ paramBall u₀ Ru,
        ‖h (x, u) - h (x, v)‖ ≤ G₁ * ‖u - v‖ := Iff.rfl

/-- Second-argument `G₂`-Lipschitz continuity of `grad₁ f x u` on
`paramBall x₀ Rx × paramBall u₀ Ru`. -/
def IsFirstGradSecondLipschitz (f : Euc d₁ × Euc d₂ → ℝ) (x₀ : Euc d₁) (Rx : ℝ≥0∞)
    (u₀ : Euc d₂) (Ru : ℝ≥0∞) (G₂ : ℝ) : Prop :=
  0 ≤ G₂ ∧ ∀ x ∈ paramBall x₀ Rx, ∀ u ∈ paramBall u₀ Ru, ∀ v ∈ paramBall u₀ Ru,
    ‖grad₁ f x u - grad₁ f x v‖ ≤ G₂ * ‖u - v‖

theorem isFirstGradSecondLipschitz_def (f : Euc d₁ × Euc d₂ → ℝ) (x₀ : Euc d₁) (Rx : ℝ≥0∞)
    (u₀ : Euc d₂) (Ru : ℝ≥0∞) (G₂ : ℝ) :
    IsFirstGradSecondLipschitz f x₀ Rx u₀ Ru G₂ =
      (0 ≤ G₂ ∧ ∀ x ∈ paramBall x₀ Rx, ∀ u ∈ paramBall u₀ Ru, ∀ v ∈ paramBall u₀ Ru,
        ‖grad₁ f x u - grad₁ f x v‖ ≤ G₂ * ‖u - v‖) := rfl

@[simp, grind =]
theorem isFirstGradSecondLipschitz_iff {f : Euc d₁ × Euc d₂ → ℝ} {x₀ : Euc d₁} {Rx : ℝ≥0∞}
    {u₀ : Euc d₂} {Ru : ℝ≥0∞} {G₂ : ℝ} :
    IsFirstGradSecondLipschitz f x₀ Rx u₀ Ru G₂ ↔
      0 ≤ G₂ ∧ ∀ x ∈ paramBall x₀ Rx, ∀ u ∈ paramBall u₀ Ru, ∀ v ∈ paramBall u₀ Ru,
        ‖grad₁ f x u - grad₁ f x v‖ ≤ G₂ * ‖u - v‖ := Iff.rfl

/-- Universal partial optimality: `fStar` is both the global infimum of `f` and the slice infimum
`inf_x f(x, u)` for every `u ∈ paramBall u₀ Ru`. -/
def HasUniversalPartialMin (f : Euc d₁ × Euc d₂ → ℝ) (u₀ : Euc d₂) (Ru : ℝ≥0∞) (fStar : ℝ) :
    Prop :=
  IsGLB (Set.range f) fStar ∧ ∀ u ∈ paramBall u₀ Ru, IsGLB (Set.range fun x ↦ f (x, u)) fStar

theorem hasUniversalPartialMin_def (f : Euc d₁ × Euc d₂ → ℝ) (u₀ : Euc d₂) (Ru : ℝ≥0∞)
    (fStar : ℝ) :
    HasUniversalPartialMin f u₀ Ru fStar =
      (IsGLB (Set.range f) fStar ∧
        ∀ u ∈ paramBall u₀ Ru, IsGLB (Set.range fun x ↦ f (x, u)) fStar) := rfl

@[simp, grind =]
theorem hasUniversalPartialMin_iff {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂} {Ru : ℝ≥0∞}
    {fStar : ℝ} :
    HasUniversalPartialMin f u₀ Ru fStar ↔
      IsGLB (Set.range f) fStar ∧
        ∀ u ∈ paramBall u₀ Ru, IsGLB (Set.range fun x ↦ f (x, u)) fStar := Iff.rfl

theorem HasUniversalPartialMin.fStar_le {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂} {Ru : ℝ≥0∞}
    {fStar : ℝ} (hUniv : HasUniversalPartialMin f u₀ Ru fStar) (x : Euc d₁) (u : Euc d₂) :
    fStar ≤ f (x, u) := hUniv.1.1 ⟨(x, u), rfl⟩

/-- Under `IsPartialStronglyConvex` and `HasUniversalPartialMin`, `f (partialMinimizer f u, u)`
equals `fStar` for every `u ∈ paramBall u₀ Ru`. -/
theorem HasUniversalPartialMin.apply_partialMinimizer_eq {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂}
    {Ru : ℝ≥0∞} {μ fStar : ℝ} (hUniv : HasUniversalPartialMin f u₀ Ru fStar)
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) {u : Euc d₂} (hu : u ∈ paramBall u₀ Ru) :
    f (partialMinimizer f u, u) = fStar := by
  have hglb := hUniv.2 u hu
  exact le_antisymm (hglb.2 fun _ ⟨x, hx⟩ ↦ hx ▸ partialMinimizer_le hStrong hu x)
    (hglb.1 ⟨partialMinimizer f u, rfl⟩)

/-- Criterion for `HasUniversalPartialMin` from global lower bound and slice attainment. -/
theorem hasUniversalPartialMin_of_eq_fStar {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂} {Ru : ℝ≥0∞}
    {fStar : ℝ} (hlow : ∀ x u, fStar ≤ f (x, u))
    (hatt : ∀ u ∈ paramBall u₀ Ru, ∃ x, f (x, u) = fStar) :
    HasUniversalPartialMin f u₀ Ru fStar :=
  ⟨⟨fun _ ⟨⟨x, u⟩, h⟩ ↦ h ▸ hlow x u, fun _ hb ↦
      let ⟨x, hx⟩ := hatt u₀ (center_mem_paramBall u₀ Ru); hx ▸ hb ⟨(x, u₀), rfl⟩⟩,
   fun u hu ↦ ⟨fun _ ⟨x, h⟩ ↦ h ▸ hlow x u, fun _ hb ↦
      let ⟨x, hx⟩ := hatt u hu; hx ▸ hb ⟨x, rfl⟩⟩⟩

/-! ### Auxiliary self-bounding gradient lemmas -/

/-- Self-bounding partial gradient inequality `‖∇₁f(x, u)‖² ≤ 2 L₁ (f(x, u) - fStar)`. -/
theorem norm_grad₁_sq_le {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂} {Ru : ℝ≥0∞} {L₁ fStar : ℝ}
    (hSmooth : IsPartialSmooth f u₀ Ru L₁) (hlow : ∀ x' u', fStar ≤ f (x', u'))
    (x : Euc d₁) {u : Euc d₂} (hu : u ∈ paramBall u₀ Ru) :
    ‖grad₁ f x u‖ ^ 2 ≤ 2 * L₁ * (f (x, u) - fStar) := by
  rcases hSmooth.1.eq_or_lt with hL0 | hLpos
  · rw [← hL0, mul_zero, zero_mul, sq_nonpos_iff, norm_eq_zero]
    by_contra hne
    have hgn : 0 < ‖grad₁ f x u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    set t : ℝ := (f (x, u) - fStar + 1) / ‖grad₁ f x u‖ ^ 2
    have hupp := hSmooth.2 u hu x (x - t • grad₁ f x u)
    have hsub : (x - t • grad₁ f x u) - x = -(t • grad₁ f x u) := by abel
    rw [hsub, ← hL0, zero_div, zero_mul, add_zero, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hgn.ne'] at hupp
    linarith [hlow (x - t • grad₁ f x u) u]
  · exact TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hLpos
      (hSmooth.2 u hu x) (fun y ↦ hlow y u)

/-- Self-bounding loss gradient inequality `‖∇g(s)‖² ≤ 2 L₂ (g(s) - fStar)`. -/
theorem norm_grad_loss_sq_le {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ}
    {h : Euc d₁ × Euc d₂ → Euc dHat} {L₂ fStar : ℝ}
    (hLoss : IsLossSmoothMatch f g h L₂ fStar) (s : Euc dHat) :
    ‖gradient g s‖ ^ 2 ≤ 2 * L₂ * (g s - fStar) := by
  rcases hLoss.2.1.nonneg.eq_or_lt with hL0 | hLpos
  · rw [← hL0, mul_zero, zero_mul, sq_nonpos_iff, norm_eq_zero]
    by_contra hne
    have hgn : 0 < ‖gradient g s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    set t : ℝ := (g s - fStar + 1) / ‖gradient g s‖ ^ 2
    have hupp := hLoss.2.1.apply_le_add_inner_add_div_norm_sq s (s - t • gradient g s)
    have hsub : (s - t • gradient g s) - s = -(t • gradient g s) := by abel
    rw [hsub, ← hL0, zero_div, zero_mul, add_zero, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hgn.ne'] at hupp
    linarith [hLoss.fStar_le_loss (s - t • gradient g s)]
  · exact TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hLpos
      (hLoss.2.1.apply_le_add_inner_add_div_norm_sq s) hLoss.fStar_le_loss

/-- When `0 < d₁` and `IsPartialStronglyConvex` holds, `L₂` is strictly positive. -/
theorem IsLossSmoothMatch.L₂_pos_of_partialStronglyConvex (hd₁ : 0 < d₁)
    {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ} {h : Euc d₁ × Euc d₂ → Euc dHat}
    {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ L₂ fStar : ℝ} (hLoss : IsLossSmoothMatch f g h L₂ fStar)
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) : 0 < L₂ := by
  rcases hLoss.2.1.nonneg.eq_or_lt with hL0 | hpos
  · exfalso
    have hg0 : ∀ s, HasFDerivAt g (0 : Euc dHat →L[ℝ] ℝ) s := fun s ↦ by
      have hsq := norm_grad_loss_sq_le hLoss s
      rw [← hL0, mul_zero, zero_mul, sq_nonpos_iff, norm_eq_zero] at hsq
      simpa [hsq] using hLoss.2.1.hasFDerivAt s
    have hdiff : Differentiable ℝ g := fun s ↦ (hg0 s).differentiableAt
    have hf_const : ∀ x u, f (x, u) = g 0 := fun x u ↦
      (hLoss.1 x u).trans (is_const_of_fderiv_eq_zero hdiff (fun s ↦ (hg0 s).fderiv) (h (x, u)) 0)
    let e₀ : Euc d₁ := EuclideanSpace.single ⟨0, hd₁⟩ 1
    have hlow := hStrong.2 u₀ (center_mem_paramBall u₀ Ru) 0 e₀
    have hg1 : grad₁ f 0 u₀ = 0 := by
      rw [grad₁_def, show (fun x' ↦ f (x', u₀)) = fun _ ↦ g 0 from funext fun x' ↦ hf_const x' u₀]
      exact gradient_fun_const 0 (g 0)
    have he₀ : ‖e₀ - 0‖ ^ 2 = 1 := by simp [e₀]
    rw [hf_const 0 u₀, hf_const e₀ u₀, hg1, inner_zero_left, he₀] at hlow
    linarith [hStrong.1]
  · exact hpos

private lemma abs_inner_grad₂_le_of_ray {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ}
    {h : Euc d₁ × Euc d₂ → Euc dHat} {x₀ : Euc d₁} {Rx : ℝ≥0∞} {u₀ : Euc d₂} {Ru : ℝ≥0∞}
    {L₂ G₁ fStar : ℝ} (hLoss : IsLossSmoothMatch f g h L₂ fStar)
    (hLip : IsSecondLipschitz h x₀ Rx u₀ Ru G₁) {x : Euc d₁} (hx : x ∈ paramBall x₀ Rx)
    {u w : Euc d₂} (hu : u ∈ paramBall u₀ Ru) (hd : DifferentiableAt ℝ (fun u' ↦ f (x, u')) u)
    (hray : ∀ᶠ t : ℝ in 𝓝[>] 0, u + t • w ∈ paramBall u₀ Ru) :
    |⟪grad₂ f x u, w⟫_ℝ| ≤ G₁ * ‖gradient g (h (x, u))‖ * ‖w‖ := by
  set ϕ : Euc d₂ → ℝ := fun u' ↦ f (x, u')
  set M : ℝ := G₁ * ‖gradient g (h (x, u))‖
  have hpath : HasDerivAt (fun t : ℝ ↦ u + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
  have hf0 : HasFDerivAt ϕ (innerSL ℝ (grad₂ f x u)) (u + (0 : ℝ) • w) := by
    simpa [ϕ, grad₂_def] using hasGradientAt_iff_hasFDerivAt_innerSL.mp hd.hasGradientAt
  have hd_comp : HasDerivAt (fun t : ℝ ↦ ϕ (u + t • w)) ⟪grad₂ f x u, w⟫_ℝ 0 := by
    simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hpath
  have hslope_lim : Tendsto (fun t : ℝ ↦ |slope (fun s ↦ ϕ (u + s • w)) 0 t|) (𝓝[>] 0)
      (𝓝 |⟪grad₂ f x u, w⟫_ℝ|) :=
    continuous_abs.continuousAt.tendsto.comp
      ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd_comp.hasDerivWithinAt)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |slope (fun s ↦ ϕ (u + s • w)) 0 t| ≤ M * ‖w‖ + t * (L₂ / 2 * (G₁ * ‖w‖) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, hray] with t ht hmem
    have ht_pos : 0 < t := ht
    have hhlip : ‖h (x, u + t • w) - h (x, u)‖ ≤ t * (G₁ * ‖w‖) :=
      (hLip.2 x hx _ hmem u hu).trans_eq <| by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]; ring
    have hsand := hLoss.2.1.abs_sub_sub_inner_le (h (x, u)) (h (x, u + t • w))
    have hin : |⟪gradient g (h (x, u)), h (x, u + t • w) - h (x, u)⟫_ℝ| ≤ t * (M * ‖w‖) :=
      (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_left hhlip (norm_nonneg _)).trans_eq (by dsimp [M]; ring)
    have hsq : L₂ / 2 * ‖h (x, u + t • w) - h (x, u)‖ ^ 2 ≤
        t ^ 2 * (L₂ / 2 * (G₁ * ‖w‖) ^ 2) := by
      have hL2 : 0 ≤ L₂ / 2 := div_nonneg hLoss.2.1.nonneg zero_le_two
      have hnn : 0 ≤ t * (G₁ * ‖w‖) := mul_nonneg ht_pos.le (mul_nonneg hLip.1 (norm_nonneg _))
      have hsq_le : ‖h (x, u + t • w) - h (x, u)‖ ^ 2 ≤ (t * (G₁ * ‖w‖)) ^ 2 := by
        nlinarith [norm_nonneg (h (x, u + t • w) - h (x, u))]
      exact (mul_le_mul_of_nonneg_left hsq_le hL2).trans_eq (by ring)
    have htri := abs_add_le
      (g (h (x, u + t • w)) - g (h (x, u)) -
        ⟪gradient g (h (x, u)), h (x, u + t • w) - h (x, u)⟫_ℝ)
      ⟪gradient g (h (x, u)), h (x, u + t • w) - h (x, u)⟫_ℝ
    simp only [sub_add_cancel] at htri
    simp only [slope_def_field, sub_zero, zero_smul, add_zero, abs_div, abs_of_pos ht_pos, ϕ]
    rw [hLoss.1 x (u + t • w), hLoss.1 x u]
    exact (div_le_iff₀ ht_pos).mpr (by linarith)
  have hrhs_lim : Tendsto (fun t : ℝ ↦ M * ‖w‖ + t * (L₂ / 2 * (G₁ * ‖w‖) ^ 2)) (𝓝[>] 0)
      (𝓝 (M * ‖w‖ + 0 * (L₂ / 2 * (G₁ * ‖w‖) ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto_of_tendsto hslope_lim hrhs_lim hev

/-- Second-block self-bounding gradient inequality
`‖∇₂f(x, u)‖² ≤ 2 G₁² L₂ (f(x, u) - fStar)` on `paramBall x₀ Rx × paramBall u₀ Ru` when
`0 < Ru ∨ d₂ = 0`. -/
theorem norm_grad₂_sq_le {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ}
    {h : Euc d₁ × Euc d₂ → Euc dHat} {x₀ : Euc d₁} {Rx : ℝ≥0∞} {u₀ : Euc d₂} {Ru : ℝ≥0∞}
    {L₂ G₁ fStar : ℝ} (hLoss : IsLossSmoothMatch f g h L₂ fStar)
    (hLip : IsSecondLipschitz h x₀ Rx u₀ Ru G₁) (hRu : 0 < Ru ∨ d₂ = 0)
    {x : Euc d₁} (hx : x ∈ paramBall x₀ Rx) {u : Euc d₂} (hu : u ∈ paramBall u₀ Ru) :
    ‖grad₂ f x u‖ ^ 2 ≤ 2 * G₁ ^ 2 * L₂ * (f (x, u) - fStar) := by
  have hrhs_nn : 0 ≤ 2 * G₁ ^ 2 * L₂ * (f (x, u) - fStar) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg G₁)) hLoss.2.1.nonneg)
      (sub_nonneg.mpr (hLoss.fStar_le_obj x u))
  rcases hRu with hRu_pos | rfl
  · by_cases hd : DifferentiableAt ℝ (fun u' ↦ f (x, u')) u
    · set v₀ := grad₂ f x u
      set M := G₁ * ‖gradient g (h (x, u))‖
      suffices hv₀_le : ‖v₀‖ ≤ M by
        have hsq := mul_self_le_mul_self (norm_nonneg v₀) hv₀_le
        have hloss_sq := norm_grad_loss_sq_le hLoss (h (x, u))
        rw [← hLoss.1 x u] at hloss_sq
        nlinarith [sq_nonneg G₁]
      by_cases hv₀0 : ‖v₀‖ = 0
      · rw [hv₀0]; exact mul_nonneg hLip.1 (norm_nonneg _)
      · have hv₀_pos : 0 < ‖v₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv₀0)
        set r : ℝ := if Ru = ⊤ then ‖u - u₀‖ + 1 else Ru.toReal
        have hr_pos : 0 < r := by
          dsimp only [r]; split_ifs with htop
          · positivity
          · exact ENNReal.toReal_pos hRu_pos.ne' htop
        have hsub_ball : Metric.closedBall u₀ r ⊆ paramBall u₀ Ru := fun z hz ↦ by
          rw [mem_closedBall_iff_norm] at hz
          dsimp only [r] at hz; split_ifs at hz with htop
          · simp [htop]
          · rw [← ENNReal.ofReal_toReal htop, mem_paramBall_ofReal_iff ENNReal.toReal_nonneg]
            exact hz
        have hu_le : ‖u - u₀‖ ≤ r := by
          dsimp only [r]; split_ifs with htop
          · linarith
          · exact (mem_paramBall_ofReal_iff ENNReal.toReal_nonneg).mp
              ((ENNReal.ofReal_toReal htop).symm ▸ hu)
        by_cases hu0 : u = u₀
        · have hray : ∀ᶠ t : ℝ in 𝓝[>] 0, u + t • v₀ ∈ paramBall u₀ Ru := by
            filter_upwards [Ioo_mem_nhdsGT (div_pos hr_pos hv₀_pos)] with t ht
            refine hsub_ball (mem_closedBall_iff_norm.mpr ?_)
            rw [hu0, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
            exact ((lt_div_iff₀ hv₀_pos).mp ht.2).le
          have hin := abs_inner_grad₂_le_of_ray hLoss hLip hx hu hd hray
          rw [real_inner_self_eq_norm_sq v₀, abs_of_nonneg (sq_nonneg _)] at hin
          exact le_of_mul_le_mul_right (by simpa [sq] using hin) hv₀_pos
        · have hu_pos : 0 < ‖u - u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu0))
          set s : ℝ := if ⟪v₀, u - u₀⟫_ℝ ≤ 0 then 1 else -1
          have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
          have hs_in : s * ⟪v₀, u - u₀⟫_ℝ ≤ 0 := by dsimp only [s]; split_ifs <;> linarith
          let w : ℝ → Euc d₂ := fun ε ↦ s • v₀ - ε • (u - u₀)
          have hw_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, |⟪v₀, w ε⟫_ℝ| ≤ M * ‖w ε‖ := by
            filter_upwards [self_mem_nhdsWithin] with ε hε
            have hε_pos : 0 < ε := hε
            have hneg : ⟪u - u₀, w ε⟫_ℝ < 0 := by
              dsimp only [w]
              rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
                real_inner_comm v₀ (u - u₀), real_inner_self_eq_norm_sq]
              nlinarith
            set δ : ℝ := (-2 * ⟪u - u₀, w ε⟫_ℝ) / (‖w ε‖ ^ 2 + 1)
            have hδ_pos : 0 < δ := div_pos (by linarith [hneg]) (by positivity)
            have hray : ∀ᶠ t : ℝ in 𝓝[>] 0, u + t • w ε ∈ paramBall u₀ Ru := by
              filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
              refine hsub_ball (mem_closedBall_iff_norm.mpr ((sq_le_sq₀ (norm_nonneg _)
                hr_pos.le).mp ?_))
              have hrew : (u + t • w ε) - u₀ = (u - u₀) + t • w ε := by abel
              rw [hrew, norm_add_sq_real, real_inner_smul_right, norm_smul,
                Real.norm_of_nonneg ht.1.le, mul_pow]
              have ht_lt : t * (‖w ε‖ ^ 2 + 1) < -2 * ⟪u - u₀, w ε⟫_ℝ :=
                (lt_div_iff₀ (by positivity)).mp ht.2
              have hterm : t * (2 * ⟪u - u₀, w ε⟫_ℝ + t * ‖w ε‖ ^ 2) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos ht.1.le (by nlinarith [ht.1])
              have hr2 := mul_self_le_mul_self (norm_nonneg _) hu_le
              nlinarith
            exact abs_inner_grad₂_le_of_ray hLoss hLip hx hu hd hray
          have hlhs : Tendsto (fun ε : ℝ ↦ |⟪v₀, w ε⟫_ℝ|) (𝓝[>] 0) (𝓝 |⟪v₀, w 0⟫_ℝ|) :=
            (by fun_prop : Continuous _).continuousWithinAt
          have hrhs : Tendsto (fun ε : ℝ ↦ M * ‖w ε‖) (𝓝[>] 0) (𝓝 (M * ‖w 0‖)) :=
            (by fun_prop : Continuous _).continuousWithinAt
          have hlim := le_of_tendsto_of_tendsto hlhs hrhs hw_ev
          have hw0 : w 0 = s • v₀ := by simp [w]
          rw [hw0, real_inner_smul_right, real_inner_self_eq_norm_sq v₀, abs_mul, hs_abs, one_mul,
            abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, hs_abs, one_mul] at hlim
          exact le_of_mul_le_mul_right (by simpa [sq] using hlim) hv₀_pos
    · rw [grad₂_def, gradient_eq_zero_of_not_differentiableAt hd, norm_zero, sq, zero_mul]
      exact hrhs_nn
  · rw [Subsingleton.elim (grad₂ f x u) 0, norm_zero, sq, zero_mul]; exact hrhs_nn

end Assumptions

/-! ### Source discrepancy counterexamples and smooth strongly convex embedding -/

/-- If a differentiable function `g` satisfies the swapped smoothness inequality
`∀ s₁ s₂, g s₁ ≤ g s₂ + ⟪gradient g s₁, s₂ - s₁⟫_ℝ + (L₂ / 2) * ‖s₂ - s₁‖ ^ 2`, then
`gradient g = 0` and `g` is constant. -/
theorem errata_asump_g_smooth_swapped_forces_constant {dHat : ℕ} {g : Euc dHat → ℝ} {L₂ : ℝ}
    (hg : Differentiable ℝ g)
    (hSwap : ∀ s₁ s₂ : Euc dHat,
      g s₁ ≤ g s₂ + ⟪gradient g s₁, s₂ - s₁⟫_ℝ + L₂ / 2 * ‖s₂ - s₁‖ ^ 2) :
    gradient g = 0 ∧ ∀ s₁ s₂ : Euc dHat, g s₁ = g s₂ := by
  have hgrad0 : ∀ s : Euc dHat, gradient g s = 0 := fun s ↦ by
    set v := gradient g s
    have hpath : HasDerivAt (fun t : ℝ ↦ s + t • (-v)) (-v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-v)).const_add s
    have hf0 : HasFDerivAt g (innerSL ℝ v) (s + (0 : ℝ) • (-v)) := by
      simpa [v] using hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg s).hasGradientAt
    have hd_comp : HasDerivAt (fun t : ℝ ↦ g (s + t • (-v))) (-‖v‖ ^ 2) 0 := by
      simpa [Function.comp_def, inner_neg_right, real_inner_self_eq_norm_sq] using
        hf0.comp_hasDerivAt (0 : ℝ) hpath
    have hslope_lim : Tendsto (slope (fun t : ℝ ↦ g (s + t • (-v))) 0) (𝓝[>] 0) (𝓝 (-‖v‖ ^ 2)) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd_comp.hasDerivWithinAt
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ‖v‖ ^ 2 - t * (L₂ / 2 * ‖v‖ ^ 2) ≤ slope (fun r : ℝ ↦ g (s + r • (-v))) 0 t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hsw := hSwap s (s + t • (-v))
      have hin : ⟪gradient g s, (s + t • (-v)) - s⟫_ℝ = -(t * ‖v‖ ^ 2) := by
        rw [add_sub_cancel_left, smul_neg, inner_neg_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
      have hnm : ‖(s + t • (-v)) - s‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
        rw [add_sub_cancel_left, smul_neg, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le,
          mul_pow]
      rw [hin, hnm] at hsw
      simp only [slope_def_field, sub_zero, zero_smul, add_zero]
      exact (le_div_iff₀ ht_pos).mpr (by nlinarith)
    have hlhs_lim : Tendsto (fun t : ℝ ↦ ‖v‖ ^ 2 - t * (L₂ / 2 * ‖v‖ ^ 2)) (𝓝[>] 0)
        (𝓝 (‖v‖ ^ 2 - 0 * (L₂ / 2 * ‖v‖ ^ 2))) :=
      (by fun_prop : Continuous _).continuousWithinAt
    have hle := le_of_tendsto_of_tendsto hlhs_lim hslope_lim hev
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  refine ⟨funext hgrad0, fun s₁ s₂ ↦ ?_⟩
  have hf0 : ∀ s, HasFDerivAt g (0 : Euc dHat →L[ℝ] ℝ) s := fun s ↦ by
    simpa [hgrad0 s] using hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg s).hasGradientAt
  exact is_const_of_fderiv_eq_zero hg (fun s ↦ (hf0 s).fderiv) s₁ s₂

/-- Concrete `1`-smooth MSE loss `g(s) = ‖s‖ ^ 2 / 2` on `EuclideanSpace ℝ (Fin 1)` refuting the
swapped display inequality at `s₁ = single 0 2`, `s₂ = 0`. -/
theorem errata_asump_g_smooth_swapped_mse_counterexample :
    let g : Euc 1 → ℝ := fun s ↦ ‖s‖ ^ 2 / 2
    TauCeti.HasLipschitzGrad 1 g (gradient g) ∧ IsGLB (Set.range g) 0 ∧
      ¬ (∀ s₁ s₂ : Euc 1,
        g s₁ ≤ g s₂ + ⟪gradient g s₁, s₂ - s₁⟫_ℝ + (1 : ℝ) / 2 * ‖s₂ - s₁‖ ^ 2) := by
  intro g
  have hgrad_id : gradient g = id := funext fun s ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr
      (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt s)).gradient
  refine ⟨hgrad_id ▸ TauCeti.hasLipschitzGrad_half_norm_sq,
    ⟨fun _ ⟨s, hs⟩ ↦ hs ▸ by dsimp [g]; positivity, fun b hb ↦ by simpa [g] using hb ⟨0, rfl⟩⟩,
    fun hSwap ↦ ?_⟩
  let s₁ : Euc 1 := EuclideanSpace.single 0 2
  have hs₁ : ‖s₁‖ = 2 := by simp [s₁]
  have hbad := hSwap s₁ 0
  rw [hgrad_id, id_eq, zero_sub, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg] at hbad
  dsimp only [g] at hbad; rw [norm_zero, hs₁] at hbad; norm_num at hbad

private lemma shifted_mse_core (c : ℝ) (Ru : ℝ≥0∞) :
    let g : Euc 1 → ℝ := fun s ↦ ‖s‖ ^ 2 / 2
    let h : Euc 1 × Euc 1 → Euc 1 := fun p ↦ p.1 + c • p.2
    let f : Euc 1 × Euc 1 → ℝ := fun p ↦ g (h p)
    (∀ x u, grad₁ f x u = x + c • u) ∧ (∀ x u, grad₂ f x u = c • (x + c • u)) ∧
      IsPartialStronglyConvex f 0 Ru 1 ∧ IsPartialSmooth f 0 Ru 1 ∧
      IsLossSmoothMatch f g h 1 0 ∧ HasUniversalPartialMin f 0 Ru 0 := by
  intro g h f
  have hsm := TauCeti.hasLipschitzGrad_half_norm_sq (E := Euc 1)
  have hgrad_g : gradient g = id := funext fun s ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hsm.hasFDerivAt s)).gradient
  have hg₁ : ∀ x u, grad₁ f x u = x + c • u := fun x u ↦ by
    have haff : HasFDerivAt (fun x' : Euc 1 ↦ x' + c • u) (ContinuousLinearMap.id ℝ (Euc 1)) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).add_const (c • u)
    have hcomp := (hsm.hasFDerivAt (x + c • u)).comp x haff
    exact grad₁_eq_of_hasFDerivAt (hcomp.congr_fderiv (by ext v; simp))
  have hg₂ : ∀ x u, grad₂ f x u = c • (x + c • u) := fun x u ↦ by
    have haff : HasFDerivAt (fun u' : Euc 1 ↦ x + c • u')
        (c • ContinuousLinearMap.id ℝ (Euc 1)) u :=
      ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul c).const_add x
    have hcomp := (hsm.hasFDerivAt (x + c • u)).comp u haff
    refine grad₂_eq_of_hasFDerivAt (hcomp.congr_fderiv ?_)
    ext v; simp
  have hquad : ∀ x y u,
      f (y, u) = f (x, u) + ⟪grad₁ f x u, y - x⟫_ℝ + (1 : ℝ) / 2 * ‖y - x‖ ^ 2 := fun x y u ↦ by
    rw [hg₁ x u]; dsimp only [f, g, h]
    have hrew : y + c • u = (x + c • u) + (y - x) := by abel
    rw [hrew, norm_add_sq_real]; ring
  refine ⟨hg₁, hg₂, ⟨zero_lt_one, fun u _ x y ↦ (hquad x y u).ge⟩,
    ⟨zero_le_one, fun u _ x y ↦ (hquad x y u).le⟩,
    ⟨fun _ _ ↦ rfl, hgrad_g ▸ hsm,
      ⟨fun _ ⟨s, hs⟩ ↦ hs ▸ by dsimp [g]; positivity, fun b hb ↦ by simpa [g] using hb ⟨0, rfl⟩⟩,
      ⟨fun _ ⟨p, hp⟩ ↦ hp ▸ by dsimp [f, g]; positivity,
        fun b hb ↦ by simpa [f, g, h] using hb ⟨(0, 0), rfl⟩⟩⟩,
    hasUniversalPartialMin_of_eq_fStar (fun _ _ ↦ by dsimp [f, g]; positivity)
      (fun u _ ↦ ⟨-(c • u), by simp [f, g, h]⟩)⟩

/-- Zero-radius (`Ru = 0`) counterexample on `EuclideanSpace ℝ (Fin 1)` satisfying all six standing
assumptions with `G₁ = 0`, `L₂ = 1`, `fStar = 0`, while `‖grad₂ f x₀ 0‖ ^ 2 = 10000 > 0`. -/
theorem errata_du_grad_bound_zero_radius_counterexample :
    let g : Euc 1 → ℝ := fun s ↦ ‖s‖ ^ 2 / 2
    let h : Euc 1 × Euc 1 → Euc 1 := fun p ↦ p.1 + (100 : ℝ) • p.2
    let f : Euc 1 × Euc 1 → ℝ := fun p ↦ g (h p)
    let x₀ : Euc 1 := EuclideanSpace.single 0 1
    (IsPartialStronglyConvex f 0 0 1 ∧ IsPartialSmooth f 0 0 1 ∧
      IsLossSmoothMatch f g h 1 0 ∧ IsSecondLipschitz h x₀ ⊤ 0 0 0 ∧
      IsFirstGradSecondLipschitz f x₀ ⊤ 0 0 0 ∧ HasUniversalPartialMin f 0 0 0) ∧
      ¬ (‖grad₂ f x₀ 0‖ ^ 2 ≤ 2 * (0 : ℝ) ^ 2 * 1 * (f (x₀, 0) - 0)) := by
  intro g h f x₀
  obtain ⟨_, hg₂, hS, hSm, hL, hU⟩ := shifted_mse_core 100 0
  refine ⟨⟨hS, hSm, hL,
    ⟨le_rfl, fun x _ u hu v hv ↦ by
      rw [paramBall_zero] at hu hv; rw [hu, hv, sub_self, norm_zero, zero_mul]⟩,
    ⟨le_rfl, fun x _ u hu v hv ↦ by
      rw [paramBall_zero] at hu hv; rw [hu, hv, sub_self, norm_zero, zero_mul]⟩, hU⟩, ?_⟩
  have hx₀ : ‖x₀‖ = 1 := by simp [x₀]
  rw [hg₂ x₀ 0, smul_zero, add_zero, norm_smul, Real.norm_eq_abs, hx₀]; norm_num

/-- Positive-radius (`Ru = ⊤`) counterexample with `G₁ = 2` on `EuclideanSpace ℝ (Fin 1)`
satisfying all six standing assumptions globally while refuting the unsquared bound
`‖grad₂ f x₀ 0‖ ^ 2 ≤ 2 * G₁ * L₂ * (f (x₀, 0) - fStar)` (`4 ≤ 2` fails). -/
theorem errata_du_grad_bound_linear_G1_counterexample :
    let g : Euc 1 → ℝ := fun s ↦ ‖s‖ ^ 2 / 2
    let h : Euc 1 × Euc 1 → Euc 1 := fun p ↦ p.1 + (2 : ℝ) • p.2
    let f : Euc 1 × Euc 1 → ℝ := fun p ↦ g (h p)
    let x₀ : Euc 1 := EuclideanSpace.single 0 1
    (IsPartialStronglyConvex f 0 ⊤ 1 ∧ IsPartialSmooth f 0 ⊤ 1 ∧
      IsLossSmoothMatch f g h 1 0 ∧ IsSecondLipschitz h x₀ ⊤ 0 ⊤ 2 ∧
      IsFirstGradSecondLipschitz f x₀ ⊤ 0 ⊤ 2 ∧ HasUniversalPartialMin f 0 ⊤ 0) ∧
      ¬ (‖grad₂ f x₀ 0‖ ^ 2 ≤ 2 * (2 : ℝ) * 1 * (f (x₀, 0) - 0)) := by
  intro g h f x₀
  obtain ⟨hg₁, hg₂, hS, hSm, hL, hU⟩ := shifted_mse_core 2 ⊤
  have hsub2 : ∀ x u v : Euc 1, ‖(x + (2 : ℝ) • u) - (x + (2 : ℝ) • v)‖ ≤ 2 * ‖u - v‖ :=
    fun x u v ↦ by
      have : (x + (2 : ℝ) • u) - (x + (2 : ℝ) • v) = (2 : ℝ) • (u - v) := by rw [smul_sub]; abel
      rw [this, norm_smul, Real.norm_of_nonneg zero_le_two]
  refine ⟨⟨hS, hSm, hL, ⟨zero_le_two, fun x _ u _ v _ ↦ hsub2 x u v⟩,
    ⟨zero_le_two, fun x _ u _ v _ ↦ by rw [hg₁ x u, hg₁ x v]; exact hsub2 x u v⟩, hU⟩, ?_⟩
  have hx₀ : ‖x₀‖ = 1 := by simp [x₀]
  rw [hg₂ x₀ 0, smul_zero, add_zero, norm_smul, Real.norm_eq_abs]
  dsimp only [f, g, h]; rw [smul_zero, add_zero, hx₀]; norm_num

/-- Every globally `μTilde`-strongly convex and `LTilde`-smooth objective `fTilde` on
`EuclideanSpace ℝ (Fin d)` admits a partitioned equivalence `f : ℝ^d × ℝ^0 → ℝ`
(`f(x, u) = fTilde x`) satisfying all six standing assumptions with `Rx = Ru = ⊤`, `μ = μTilde`,
`L₁ = L₂ = LTilde`, and `G₁ = G₂ = 0`. -/
theorem strongConvex_smooth_satisfies_assumptions {d : ℕ} {fTilde : Euc d → ℝ}
    {μTilde LTilde : ℝ} (hμ : 0 < μTilde) (hStrong : StrongConvexOn Set.univ μTilde fTilde)
    (hSmooth : TauCeti.HasLipschitzGrad LTilde fTilde (gradient fTilde)) :
    let f : Euc d × Euc 0 → ℝ := fun p ↦ fTilde p.1
    let h : Euc d × Euc 0 → Euc d := Prod.fst
    IsPartitionedEquiv f fTilde ∧
      ∃ fStar : ℝ, ∀ (x₀ : Euc d) (u₀ : Euc 0),
        IsPartialStronglyConvex f u₀ ⊤ μTilde ∧ IsPartialSmooth f u₀ ⊤ LTilde ∧
        IsLossSmoothMatch f fTilde h LTilde fStar ∧ IsSecondLipschitz h x₀ ⊤ u₀ ⊤ 0 ∧
        IsFirstGradSecondLipschitz f x₀ ⊤ u₀ ⊤ 0 ∧ HasUniversalPartialMin f u₀ ⊤ fStar := by
  intro f h
  have hpart : IsPartitionedEquiv f fTilde :=
    ⟨Nat.add_zero d, Equiv.refl (Fin d), fun w ↦ by simp [f]⟩
  have hg₁ : ∀ x u, grad₁ f x u = gradient fTilde x := fun _ _ ↦ rfl
  have hpStrong : ∀ u₀, IsPartialStronglyConvex f u₀ ⊤ μTilde := fun u₀ ↦
    ⟨hμ, fun u _ x y ↦ hg₁ x u ▸ hStrong.add_inner_add_half_le_of_hasFDerivAt
      (hSmooth.hasFDerivAt x) y⟩
  have hpSmooth : ∀ u₀, IsPartialSmooth f u₀ ⊤ LTilde := fun u₀ ↦
    ⟨hSmooth.nonneg, fun u _ x y ↦ hg₁ x u ▸ hSmooth.apply_le_add_inner_add_div_norm_sq x y⟩
  set xStar : Euc d := partialMinimizer f 0
  have hxStar_le : ∀ x, fTilde xStar ≤ fTilde x :=
    fun x ↦ partialMinimizer_le (hpStrong 0) (center_mem_paramBall 0 ⊤) x
  refine ⟨hpart, fTilde xStar, fun x₀ u₀ ↦ ⟨hpStrong u₀, hpSmooth u₀,
    ⟨fun _ _ ↦ rfl, hSmooth,
      ⟨fun _ ⟨s, hs⟩ ↦ hs ▸ hxStar_le s, fun _ hb ↦ hb ⟨xStar, rfl⟩⟩,
      ⟨fun _ ⟨p, hp⟩ ↦ hp ▸ hxStar_le p.1, fun _ hb ↦ hb ⟨(xStar, 0), rfl⟩⟩⟩,
    ⟨le_rfl, fun _ _ _ _ _ _ ↦ by simp [h]⟩,
    ⟨le_rfl, fun _ _ _ _ _ _ ↦ by simp [hg₁]⟩,
    hasUniversalPartialMin_of_eq_fStar (fun x _ ↦ hxStar_le x) (fun _ _ ↦ ⟨xStar, rfl⟩)⟩⟩

end Papers.arxiv_2306_08109
