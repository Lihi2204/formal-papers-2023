module

public import Papers.arxiv_2301_06806.MinibatchSampling
public import Papers.arxiv_2301_06806.MoreauProperties

import Papers.arxiv_2301_06806.InexactSGD

/-!
# Perturbed-Iterate Theory and Strongly Convex Convergence (`arXiv:2301.06806v1`)

Formalization of the virtual-iterate (perturbed-iterate) convergence theory and its strongly convex
appendix proofs from Konstantin Mishchenko, Slavomír Hanzely, and Peter Richtárik, *Convergence of
First-Order Algorithms for Meta-Learning with Moreau Envelopes* (`arXiv:2301.06806v1`,
`arxiv.tex`):

1. **Virtual iterates and outer-step implicit-gradient rewrites**: defines `virtualIter gf α z =
   z + α • gf z`, identifies `gf z = ∇ (moreauEnv f α) (virtualIter gf α z)` in both convex
   (`0 < α`) and nonconvex `L`-smooth (`0 < α`, `α * L < 1`) regimes, rewrites
   `Papers.arxiv_2301_06806.inexactProxStep` via Moreau-envelope gradients at virtual iterates,
   and proves `‖virtualIter gf α z - x‖ ≤ (1 + α * L) * α * δ * ‖∇ (moreauEnv f α) x‖`.
2. **Strongly convex perturbed-iterate convergence**: proves geometric convergence of
   `Papers.arxiv_2301_06806.inexactProxIter`, `Papers.arxiv_2301_06806.foMumlIter` (arbitrary
   `s : ℕ`), and `Papers.arxiv_2301_06806.foMamlIter` to an
   `O((β / τ + δ ^ 2 * α ^ 2 * L) * σ_*^2 / μ)` neighborhood under `α ≤ 1 / (√6 * L)` and
   `β ≤ 1 / (4 * L)` on arbitrary real Hilbert spaces `H`.

## Main declarations

* `Papers.arxiv_2301_06806.virtualIter`, `Papers.arxiv_2301_06806.virtualIter_def`,
  `Papers.arxiv_2301_06806.virtualIter_apply`,
  `Papers.arxiv_2301_06806.grad_eq_gradient_moreauEnv_virtualIter_of_convexOn`,
  `Papers.arxiv_2301_06806.eq_virtualIter_sub_smul_gradient_moreauEnv_of_convexOn`,
  `Papers.arxiv_2301_06806.grad_eq_gradient_moreauEnv_virtualIter_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.eq_virtualIter_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.inexactProxStep_eq_sub_smul_gradient_virtualIter_of_convexOn`,
  `Papers.arxiv_2301_06806.inexactProxStep_eq_sub_smul_gradient_virtualIter_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.norm_virtualIter_sub_le_of_convexOn`,
  `Papers.arxiv_2301_06806.norm_virtualIter_sub_le_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.norm_virtualIter_sub_le_of_proxEst_of_convexOn`,
  `Papers.arxiv_2301_06806.norm_virtualIter_sub_le_of_proxEst_of_hasLipschitzGrad`.
* `Papers.arxiv_2301_06806.convergence_of_inexactProxIter_perturbed`,
  `Papers.arxiv_2301_06806.convergence_of_inexactProxIter_perturbed_minibatchMeasure`,
  `Papers.arxiv_2301_06806.convergence_of_foMumlIter_perturbed`,
  `Papers.arxiv_2301_06806.convergence_of_foMumlIter_perturbed_minibatchMeasure`,
  `Papers.arxiv_2301_06806.convergence_of_foMamlIter_perturbed`,
  `Papers.arxiv_2301_06806.convergence_of_foMamlIter_perturbed_minibatchMeasure`.

## Source correspondence

* `\label{sec:better_theory}`, `\label{lem:explicit_grad_to_implicit}` (lines 435–510):
  `Papers.arxiv_2301_06806.virtualIter`,
  `Papers.arxiv_2301_06806.grad_eq_gradient_moreauEnv_virtualIter_of_convexOn`,
  `Papers.arxiv_2301_06806.eq_virtualIter_sub_smul_gradient_moreauEnv_of_convexOn`,
  `Papers.arxiv_2301_06806.grad_eq_gradient_moreauEnv_virtualIter_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.eq_virtualIter_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.inexactProxStep_eq_sub_smul_gradient_virtualIter_of_convexOn`,
  `Papers.arxiv_2301_06806.inexactProxStep_eq_sub_smul_gradient_virtualIter_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.norm_virtualIter_sub_le_of_convexOn`,
  `Papers.arxiv_2301_06806.norm_virtualIter_sub_le_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.norm_virtualIter_sub_le_of_proxEst_of_convexOn`,
  `Papers.arxiv_2301_06806.norm_virtualIter_sub_le_of_proxEst_of_hasLipschitzGrad`.
* `\label{th:convengence_of_mamlP_no_stepsize}` (lines 512–519, proof lines 1202–1304):
  `Papers.arxiv_2301_06806.convergence_of_inexactProxIter_perturbed`,
  `Papers.arxiv_2301_06806.convergence_of_inexactProxIter_perturbed_minibatchMeasure`,
  `Papers.arxiv_2301_06806.convergence_of_foMumlIter_perturbed`,
  `Papers.arxiv_2301_06806.convergence_of_foMumlIter_perturbed_minibatchMeasure`,
  `Papers.arxiv_2301_06806.convergence_of_foMamlIter_perturbed`,
  `Papers.arxiv_2301_06806.convergence_of_foMamlIter_perturbed_minibatchMeasure`.

## Formalization Notes

* In `\label{th:convengence_of_mamlP_no_stepsize}` (line 514, proof lines 1238 and 1300), Jensen's
  inequality introduces an extra `1 / τ` factor, printing `β ≤ τ / (4 * L)` instead of
  `β ≤ 1 / (4 * L)` (`Papers.arxiv_2301_06806.errata_thm5_stepsize_fomaml`,
  `Papers.arxiv_2301_06806.errata_thm5_stepsize_exact_prox`), and line 1300 uses `0 ≤ δ ≤ 1`
  without stating it for general `δ` (`Papers.arxiv_2301_06806.errata_thm5_delta_unconstrained`).
  Both repaired hypotheses are used here (`δ ≤ 1` is automatic for `FO-MuML` and `FO-MAML`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2301_06806

/-! ### Virtual Iterates and Perturbation Bounds -/

section VirtualIterDef

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Virtual iterate `y = z + α • gf z` associated with an approximate proximal point `z : H`,
gradient operator `gf : H → H`, and regularization parameter `α : ℝ`. -/
def virtualIter (gf : H → H) (α : ℝ) (z : H) : H := z + α • gf z

/-- Definitional unfolding of `Papers.arxiv_2301_06806.virtualIter`. -/
theorem virtualIter_def (gf : H → H) (α : ℝ) : virtualIter gf α = fun z ↦ z + α • gf z := rfl

@[simp, grind =]
theorem virtualIter_apply (gf : H → H) (α : ℝ) (z : H) : virtualIter gf α z = z + α • gf z := rfl

end VirtualIterDef

section VirtualIterProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Virtual-iterate gradient identity (convex case)**: for convex `f : H → ℝ` with Fréchet
gradient `gf` and `0 < α`, `gf z = ∇ (moreauEnv f α) (virtualIter gf α z)`. -/
theorem grad_eq_gradient_moreauEnv_virtualIter_of_convexOn {f : H → ℝ} {gf : H → H}
    (hf : ConvexOn ℝ univ f) (hdf : ∀ w, HasFDerivAt f (innerSL ℝ (gf w)) w)
    {α : ℝ} (hα : 0 < α) (z : H) :
    gf z = ∇ (moreauEnv f α) (virtualIter gf α z) :=
  grad_eq_gradient_moreauEnv_of_eq_add_smul_of_convexOn hf hdf hα (virtualIter_apply gf α z)

/-- **Proximal fixed-point identity at `virtualIter` (convex case)**: for convex `f : H → ℝ` with
Fréchet gradient `gf` and `0 < α`,
`z = virtualIter gf α z - α • ∇ (moreauEnv f α) (virtualIter gf α z)`. -/
theorem eq_virtualIter_sub_smul_gradient_moreauEnv_of_convexOn {f : H → ℝ} {gf : H → H}
    (hf : ConvexOn ℝ univ f) (hdf : ∀ w, HasFDerivAt f (innerSL ℝ (gf w)) w)
    {α : ℝ} (hα : 0 < α) (z : H) :
    z = virtualIter gf α z - α • ∇ (moreauEnv f α) (virtualIter gf α z) :=
  (eq_add_smul_grad_iff_eq_sub_smul_gradient_moreauEnv_of_convexOn hf hdf hα
    (virtualIter gf α z) z).1 (virtualIter_apply gf α z)

/-- **Virtual-iterate gradient identity (nonconvex `L`-smooth case)**: if `f : H → ℝ` has
`L`-Lipschitz gradient `gf`, `0 < α`, and `α * L < 1`, then
`gf z = ∇ (moreauEnv f α) (virtualIter gf α z)`. -/
theorem grad_eq_gradient_moreauEnv_virtualIter_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {gf : H → H}
    (hf : TauCeti.HasLipschitzGrad L f gf) {α : ℝ} (hα : 0 < α) (hαL : α * L < 1) (z : H) :
    gf z = ∇ (moreauEnv f α) (virtualIter gf α z) :=
  grad_eq_gradient_moreauEnv_of_eq_add_smul_of_hasLipschitzGrad hf hα hαL (virtualIter_apply gf α z)

/-- **Proximal fixed-point identity at `virtualIter` (nonconvex `L`-smooth case)**: if `f : H → ℝ`
has `L`-Lipschitz gradient `gf`, `0 < α`, and `α * L < 1`, then
`z = virtualIter gf α z - α • ∇ (moreauEnv f α) (virtualIter gf α z)`. -/
theorem eq_virtualIter_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ}
    {gf : H → H} (hf : TauCeti.HasLipschitzGrad L f gf) {α : ℝ} (hα : 0 < α) (hαL : α * L < 1)
    (z : H) :
    z = virtualIter gf α z - α • ∇ (moreauEnv f α) (virtualIter gf α z) :=
  (eq_add_smul_grad_iff_eq_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad hf hα hαL
    (virtualIter gf α z) z).1 (virtualIter_apply gf α z)

/-- **Outer-step implicit-gradient rewrite (convex case)**: rewrites `inexactProxStep` in terms of
exact Moreau-envelope gradients evaluated at `virtualIter`. -/
theorem inexactProxStep_eq_sub_smul_gradient_virtualIter_of_convexOn {ι : Type*} {τ : ℕ}
    {f : ι → H → ℝ} {gf proxEst : ι → H → H}
    (hf : ∀ i, ConvexOn ℝ univ (f i)) (hdf : ∀ i w, HasFDerivAt (f i) (innerSL ℝ (gf i w)) w)
    {α : ℝ} (hα : 0 < α) (β : ℝ) (b : Fin τ → ι) (x : H) :
    inexactProxStep gf proxEst β b x =
      x - (β / (τ : ℝ)) • ∑ j : Fin τ,
        ∇ (moreauEnv (f (b j)) α) (virtualIter (gf (b j)) α (proxEst (b j) x)) := by
  rw [inexactProxStep_def]; congr 2
  exact Finset.sum_congr rfl fun j _ ↦
    grad_eq_gradient_moreauEnv_virtualIter_of_convexOn (hf (b j)) (hdf (b j)) hα (proxEst (b j) x)

/-- **Outer-step implicit-gradient rewrite (nonconvex `L`-smooth case)**: rewrites
`inexactProxStep` via exact Moreau-envelope gradients at `virtualIter` when `0 < α` and
`α * L < 1`. -/
theorem inexactProxStep_eq_sub_smul_gradient_virtualIter_of_hasLipschitzGrad {ι : Type*} {τ : ℕ}
    {L : ℝ} {f : ι → H → ℝ} {gf proxEst : ι → H → H}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    {α : ℝ} (hα : 0 < α) (hαL : α * L < 1) (β : ℝ) (b : Fin τ → ι) (x : H) :
    inexactProxStep gf proxEst β b x =
      x - (β / (τ : ℝ)) • ∑ j : Fin τ,
        ∇ (moreauEnv (f (b j)) α) (virtualIter (gf (b j)) α (proxEst (b j) x)) := by
  rw [inexactProxStep_def]; congr 2
  exact Finset.sum_congr rfl fun j _ ↦
    grad_eq_gradient_moreauEnv_virtualIter_of_hasLipschitzGrad (hf (b j)) hα hαL (proxEst (b j) x)

end VirtualIterProperties

section VirtualIterFixedPoint

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma norm_virtualIter_sub_le_of_fixedPoint {L α : ℝ} {gf : H → H}
    (hL : 0 ≤ L) (hlip : ∀ u v : H, ‖gf u - gf v‖ ≤ L * ‖u - v‖) (hα : 0 < α)
    {x p gF : H} (hp : p = x - α • gF) (hgp : gf p = gF) (z : H) :
    ‖virtualIter gf α z - x‖ ≤ (1 + α * L) * α * ‖(1 / α) • (x - z) - gF‖ := by
  have hx : x = p + α • gf p := by rw [hgp, hp, sub_add_cancel]
  have hdiff : virtualIter gf α z - x = (z - p) + α • (gf z - gf p) := by
    rw [virtualIter_apply, hx]; module
  have hzp : z - p = -(α • ((1 / α) • (x - z) - gF)) := by
    rw [hp, smul_sub, smul_smul, mul_one_div_cancel hα.ne', one_smul]; abel
  have hnorm_zp : ‖z - p‖ = α * ‖(1 / α) • (x - z) - gF‖ := by
    rw [hzp, norm_neg, norm_smul, Real.norm_of_nonneg hα.le]
  have h1αL : 0 ≤ 1 + α * L := by nlinarith
  calc
    ‖virtualIter gf α z - x‖
        ≤ ‖z - p‖ + ‖α • (gf z - gf p)‖ := by rw [hdiff]; exact norm_add_le _ _
    _ = ‖z - p‖ + α * ‖gf z - gf p‖ := by rw [norm_smul, Real.norm_of_nonneg hα.le]
    _ ≤ ‖z - p‖ + α * (L * ‖z - p‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hlip z p) hα.le)
    _ = (1 + α * L) * α * ‖(1 / α) • (x - z) - gF‖ := by rw [hnorm_zp]; ring

end VirtualIterFixedPoint

section VirtualIterBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Virtual-iterate perturbation bound (convex `L`-smooth case)**: for convex `L`-smooth `f` and
`0 < α`, `‖virtualIter gf α z - x‖ ≤ (1 + α * L) * α * ‖(1 / α) • (x - z) - ∇ (moreauEnv f α) x‖`.
-/
theorem norm_virtualIter_sub_le_of_convexOn {L α : ℝ} {f : H → ℝ} {gf : H → H}
    (hf_conv : ConvexOn ℝ univ f) (hf : TauCeti.HasLipschitzGrad L f gf) (hα : 0 < α) (x z : H) :
    ‖virtualIter gf α z - x‖ ≤
      (1 + α * L) * α * ‖(1 / α) • (x - z) - ∇ (moreauEnv f α) x‖ := by
  have hlsc : LowerSemicontinuous f := hf.continuous.lowerSemicontinuous
  have hp : moreauProx f α x = x - α • ∇ (moreauEnv f α) x := by
    rw [gradient_moreauEnv_of_convexOn hf_conv hlsc hα x, smul_smul, mul_one_div_cancel hα.ne',
      one_smul, sub_sub_cancel]
  exact norm_virtualIter_sub_le_of_fixedPoint hf.nonneg hf.lipschitz hα hp
    (gradient_moreauEnv_eq_grad_moreauProx_of_convexOn hf_conv hf.hasFDerivAt hα x).symm z

/-- **Virtual-iterate perturbation bound (nonconvex `L`-smooth case)**: if `f` is `L`-smooth with
`0 < α` and `α * L < 1`, then
`‖virtualIter gf α z - x‖ ≤ (1 + α * L) * α * ‖(1 / α) • (x - z) - ∇ (moreauEnv f α) x‖`. -/
theorem norm_virtualIter_sub_le_of_hasLipschitzGrad {L α : ℝ} {f : H → ℝ} {gf : H → H}
    (hf : TauCeti.HasLipschitzGrad L f gf) (hα : 0 < α) (hαL : α * L < 1) (x z : H) :
    ‖virtualIter gf α z - x‖ ≤
      (1 + α * L) * α * ‖(1 / α) • (x - z) - ∇ (moreauEnv f α) x‖ :=
  norm_virtualIter_sub_le_of_fixedPoint hf.nonneg hf.lipschitz hα
    (moreauProx_eq_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad hf hα hαL x)
    (gradient_moreauEnv_eq_grad_moreauProx_of_hasLipschitzGrad hf hα hαL x).symm z

/-- **Relative-accuracy virtual-iterate perturbation bound (convex `L`-smooth case)**: under
`‖(1 / α) • (x - z) - ∇ (moreauEnv f α) x‖ ≤ δ * ‖∇ (moreauEnv f α) x‖`,
`‖virtualIter gf α z - x‖ ≤ (1 + α * L) * α * δ * ‖∇ (moreauEnv f α) x‖`. -/
theorem norm_virtualIter_sub_le_of_proxEst_of_convexOn {L α δ : ℝ} {f : H → ℝ} {gf : H → H}
    (hf_conv : ConvexOn ℝ univ f) (hf : TauCeti.HasLipschitzGrad L f gf) (hα : 0 < α) {x z : H}
    (hz : ‖(1 / α) • (x - z) - ∇ (moreauEnv f α) x‖ ≤ δ * ‖∇ (moreauEnv f α) x‖) :
    ‖virtualIter gf α z - x‖ ≤ (1 + α * L) * α * δ * ‖∇ (moreauEnv f α) x‖ := by
  have hc : 0 ≤ (1 + α * L) * α := mul_nonneg (by nlinarith [hf.nonneg]) hα.le
  exact (norm_virtualIter_sub_le_of_convexOn hf_conv hf hα x z).trans
    ((mul_le_mul_of_nonneg_left hz hc).trans_eq (by ring))

/-- **Relative-accuracy virtual-iterate perturbation bound (nonconvex `L`-smooth case)**: for
`L`-smooth `f` with `0 < α` and `α * L < 1`, relative proximal accuracy `δ` implies
`‖virtualIter gf α z - x‖ ≤ (1 + α * L) * α * δ * ‖∇ (moreauEnv f α) x‖`. -/
theorem norm_virtualIter_sub_le_of_proxEst_of_hasLipschitzGrad {L α δ : ℝ} {f : H → ℝ} {gf : H → H}
    (hf : TauCeti.HasLipschitzGrad L f gf) (hα : 0 < α) (hαL : α * L < 1) {x z : H}
    (hz : ‖(1 / α) • (x - z) - ∇ (moreauEnv f α) x‖ ≤ δ * ‖∇ (moreauEnv f α) x‖) :
    ‖virtualIter gf α z - x‖ ≤ (1 + α * L) * α * δ * ‖∇ (moreauEnv f α) x‖ := by
  have hc : 0 ≤ (1 + α * L) * α := mul_nonneg (by nlinarith [hf.nonneg]) hα.le
  exact (norm_virtualIter_sub_le_of_hasLipschitzGrad hf hα hαL x z).trans
    ((mul_le_mul_of_nonneg_left hz hc).trans_eq (by ring))

end VirtualIterBounds

/-! ### Shared Combinatorial, Conditional-Expectation & Recurrence Infrastructure -/

section SharedHelpers

private lemma convexOn_of_strongConvexOn {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : ℝ} {f : H → ℝ} (hμ : 0 ≤ μ) (hf : StrongConvexOn univ μ f) : ConvexOn ℝ univ f :=
  ⟨convex_univ, fun u hu v hv a b ha hb hab ↦ by
    have hsc := hf.2 hu hv ha hb hab
    simp only [smul_eq_mul] at hsc ⊢
    nlinarith [mul_nonneg ha hb, mul_nonneg hμ (sq_nonneg ‖u - v‖)]⟩

private lemma avg_fintype_le {α : Type*} [Fintype α] {u v : α → ℝ} (h : ∀ a, u a ≤ v a) :
    (Fintype.card α : ℝ)⁻¹ * ∑ a : α, u a ≤ (Fintype.card α : ℝ)⁻¹ * ∑ a : α, v a :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ h a) (inv_nonneg.2 (Nat.cast_nonneg _))

private lemma avg_fintype_quad {α : Type*} [Fintype α] [Nonempty α] (c₀ c₁ c₂ c₃ : ℝ)
    (s₁ s₂ s₃ : α → ℝ) :
    (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (c₀ + c₁ * s₁ a - c₂ * s₂ a + c₃ * s₃ a) =
      c₀ + c₁ * ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, s₁ a) -
        c₂ * ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, s₂ a) +
        c₃ * ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, s₃ a) := by
  have hn : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hn]

private lemma linear_recurrence_le {a : ℕ → ℝ} {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hc : 0 ≤ c) (hstep : ∀ k, a (k + 1) ≤ r * a k + c) (k : ℕ) :
    a k ≤ r ^ k * a 0 + c / (1 - r) := by
  have h1mr : 0 < 1 - r := sub_pos.2 hr1
  have hgeom : ∀ m : ℕ, a m ≤ r ^ m * a 0 + c * ((1 - r ^ m) / (1 - r)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ n ih =>
      have halg : r * (r ^ n * a 0 + c * ((1 - r ^ n) / (1 - r))) + c =
          r ^ (n + 1) * a 0 + c * ((1 - r ^ (n + 1)) / (1 - r)) := by
        rw [pow_succ']; field_simp [h1mr.ne']; ring
      linarith [hstep n, mul_le_mul_of_nonneg_left ih hr0]
  have hfrac : (1 - r ^ k) / (1 - r) ≤ 1 / (1 - r) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 k]) h1mr.le
  linarith [hgeom k, mul_le_mul_of_nonneg_left hfrac hc,
    show c * (1 / (1 - r)) = c / (1 - r) by ring]

private lemma integral_inexactProxIter_succ_le {Ω ι H : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [AddCommGroup H] [Module ℝ H] {τ : ℕ}
    (gf : ι → H → H) (proxEst : ℕ → ι → H → H) (β : ℝ)
    {T : ℕ → Ω → Fin τ → ι} (hT_meas : ∀ m, Measurable (T m)) (hT_indep : iIndepFun T μ_prob)
    (hT_map : ∀ m, μ_prob.map (T m) = uniformOn (Set.univ : Set (Fin τ → ι)))
    (x₀ : H) (m : ℕ) {h ψ : H → ℝ}
    (hstep : ∀ x : H, (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
      ∑ b : Fin τ → ι, h (inexactProxStep gf (proxEst m) β b x) ≤ ψ x) :
    ∫ ω, h (inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ (m + 1)) ∂μ_prob ≤
      ∫ ω, ψ (inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ m) ∂μ_prob := by
  let φ : (Fin τ → ι) × (Fin m → Fin τ → ι) → ℝ := fun p ↦
    h (inexactProxStep gf (proxEst m) β p.1
      (inexactProxPrefixMap gf proxEst β x₀ m p.2))
  have hstep_eq : (fun ω ↦
        h (inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ (m + 1))) =
      fun ω ↦ φ (T m ω, minibatchPrefix T m ω) := by
    ext ω
    simp only [φ, inexactProxIter_succ, inexactProxIter_eq_prefixMap]
  have hφ_int : ∀ b : Fin τ → ι,
      Integrable (fun ω ↦ φ (b, minibatchPrefix T m ω)) μ_prob := fun b ↦ by
    have heq : (fun ω ↦ φ (b, minibatchPrefix T m ω)) =
        fun ω ↦ h (inexactProxStep gf (proxEst m) β b
          (inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ m)) := by
      ext ω; simp only [φ, inexactProxIter_eq_prefixMap]
    rw [heq]
    exact integrable_comp_inexactProxIter (F := ℝ) (μ := μ_prob) gf proxEst β
      hT_meas x₀ m (fun y ↦ h (inexactProxStep gf (proxEst m) β b y))
  rw [hstep_eq, integral_comp_indepFun_uniformOn_eq (hT_meas m)
    (indepFun_minibatchPrefix hT_meas hT_indep m) (hT_map m)
    (fun _ ↦ Measurable.of_discrete) hφ_int]
  simp only [smul_eq_mul]
  refine integral_mono ((integrable_finsetSum Finset.univ fun b _ ↦ hφ_int b).const_mul _)
    (integrable_comp_inexactProxIter (μ := μ_prob) gf proxEst β hT_meas x₀ m ψ)
    fun ω ↦ ?_
  simpa only [φ, inexactProxIter_eq_prefixMap] using
    hstep (inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ m)

end SharedHelpers

/-! ### Strongly Convex Perturbed-Iterate Convergence -/

section StronglyConvexPerturbed

variable {ι H : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma alpha_mul_L_bounds_of_le_inv_sqrt6 {L α : ℝ} (hL : 0 < L) (hα : 0 < α)
    (hαL : α ≤ 1 / (Real.sqrt 6 * L)) :
    (α * L) ^ 2 ≤ 1 / 6 ∧ α * L ≤ 1 / 2 := by
  have hs6_pos : 0 < Real.sqrt 6 := by positivity
  have hprod : α * L * Real.sqrt 6 ≤ 1 := by
    linarith [(le_div_iff₀ (mul_pos hs6_pos hL)).1 hαL]
  have hsq : (α * L * Real.sqrt 6) ^ 2 ≤ 1 ^ 2 := by
    nlinarith [show 0 ≤ α * L * Real.sqrt 6 by positivity]
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), one_pow] at hsq
  have hs4 : (2 : ℝ) ≤ Real.sqrt 6 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  exact ⟨by linarith, by nlinarith [mul_pos hα hL]⟩

end StronglyConvexPerturbed

section BregmanTaskHelper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma bregman_virtualIter_term_le {L μ α β δ : ℝ} {f : H → ℝ} {gf prox : H → H}
    (hL : 0 < L) (hμ : 0 < μ) (hf_sm : TauCeti.HasLipschitzGrad L f gf)
    (hf_sc : StrongConvexOn univ μ f) (hα : 0 < α) (hαL : α ≤ 1 / (Real.sqrt 6 * L))
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (4 * L)) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) {x xStar : H}
    (hprox : ‖(1 / α) • (x - prox x) - ∇ (moreauEnv f α) x‖ ≤ δ * ‖∇ (moreauEnv f α) x‖) :
    let y := virtualIter gf α (prox x)
    let gStar := ∇ (moreauEnv f α) xStar
    let gDiff := ∇ (moreauEnv f α) y - gStar
    let ρ := β * (μ / (1 + α * μ)) * (1 - 2 * α ^ 2 * δ ^ 2 * L ^ 2)
    0 + (-2 * β) * ⟪gDiff, x - xStar⟫ - 0 * 0 + 2 * β ^ 2 * ‖gDiff‖ ^ 2 ≤
      -ρ * ‖x - xStar‖ ^ 2 +
        2 * β * (1 + α * L) * δ ^ 2 * α ^ 2 * L * ‖gStar‖ ^ 2 - 0 * 0 + 0 * 0 := by
  intro y gStar gDiff ρ
  obtain ⟨hαL_sq, _⟩ := alpha_mul_L_bounds_of_le_inv_sqrt6 hL hα hαL
  have hf_conv := convexOn_of_strongConvexOn hμ.le hf_sc
  let L_F : ℝ := L / (1 + α * L)
  let μ_F : ℝ := μ / (1 + α * μ)
  have h1αL_pos : 0 < 1 + α * L := by positivity
  have hLF_pos : 0 < L_F := div_pos hL h1αL_pos
  set Fi := moreauEnv f α
  have hF_conv : ConvexOn ℝ univ Fi :=
    convexOn_moreauEnv_of_convexOn hf_conv hf_sm.continuous.lowerSemicontinuous hα
  have hF_sm : TauCeti.HasLipschitzGrad L_F Fi (∇ Fi) :=
    hasLipschitzGrad_moreauEnv_of_convexOn_of_hasLipschitzGrad hf_conv hf_sm hα
  have hF_sc : StrongConvexOn univ μ_F Fi :=
    strongConvexOn_moreauEnv_of_strongConvexOn hμ.le hf_sc hf_sm.continuous.lowerSemicontinuous hα
  have h3pt := bregman_three_point_inner (hF_sm.hasFDerivAt y) (hF_sm.hasFDerivAt xStar) x
  have hb_star_y : (1 / (2 * L_F)) * ‖gDiff‖ ^ 2 ≤ bregmanDivergence Fi xStar y := by
    rw [(hF_sm.hasFDerivAt y).bregmanDivergence_eq xStar, innerSL_apply_apply]
    have hc := sub_le_bregman_of_hasLipschitzGrad_convex hLF_pos hF_conv hF_sm y xStar
    rw [show y - xStar = -(xStar - y) by abel, inner_neg_right] at hc; linarith
  have hb_x_star_grad : ‖∇ Fi x - gStar‖ ^ 2 ≤ 2 * L_F * bregmanDivergence Fi x xStar := by
    have hc := sub_le_bregman_of_hasLipschitzGrad_convex hLF_pos hF_conv hF_sm xStar x
    rw [(hF_sm.hasFDerivAt xStar).bregmanDivergence_eq x, innerSL_apply_apply]
    rw [norm_sub_rev gStar (∇ Fi x), show xStar - x = -(x - xStar) by abel, inner_neg_right] at hc
    have hm := mul_le_mul_of_nonneg_left
      (show (1 / (2 * L_F)) * ‖∇ Fi x - gStar‖ ^ 2 ≤
        Fi x - Fi xStar - ⟪gStar, x - xStar⟫ by linarith) (by positivity : 0 ≤ 2 * L_F)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * L_F ≠ 0), one_mul] at hm
  have hgx_sq : ‖∇ Fi x‖ ^ 2 ≤ 2 * ‖gStar‖ ^ 2 + 4 * L_F * bregmanDivergence Fi x xStar := by
    have h2 := norm_add_sq_le gStar (∇ Fi x - gStar)
    rw [show gStar + (∇ Fi x - gStar) = ∇ Fi x by abel] at h2; linarith
  have hy_pert := norm_virtualIter_sub_le_of_proxEst_of_convexOn hf_conv hf_sm hα hprox
  have hy_sq : ‖y - x‖ ^ 2 ≤ ((1 + α * L) * α * δ) ^ 2 * ‖∇ Fi x‖ ^ 2 := by
    nlinarith [norm_nonneg (y - x), show 0 ≤ (1 + α * L) * α * δ * ‖∇ Fi x‖ by positivity]
  have hb_x_y : bregmanDivergence Fi x y ≤
      (1 + α * L) * δ ^ 2 * α ^ 2 * L * ‖gStar‖ ^ 2 +
        2 * α ^ 2 * δ ^ 2 * L ^ 2 * bregmanDivergence Fi x xStar := by
    have hsm_ub : bregmanDivergence Fi x y ≤ L_F / 2 * ‖y - x‖ ^ 2 := by
      rw [(hF_sm.hasFDerivAt y).bregmanDivergence_eq x, innerSL_apply_apply, norm_sub_rev y x]
      linarith [apply_le_add_inner_add_half_norm_sq_of_hasLipschitzGrad hF_sm y x]
    have h1 : L_F / 2 * (((1 + α * L) * α * δ) ^ 2 * ‖∇ Fi x‖ ^ 2) =
        (1 / 2) * (1 + α * L) * δ ^ 2 * α ^ 2 * L * ‖∇ Fi x‖ ^ 2 := by
      dsimp only [L_F]; field_simp [h1αL_pos.ne']
    have h2 : (1 / 2) * (1 + α * L) * δ ^ 2 * α ^ 2 * L *
        (2 * ‖gStar‖ ^ 2 + 4 * L_F * bregmanDivergence Fi x xStar) =
        (1 + α * L) * δ ^ 2 * α ^ 2 * L * ‖gStar‖ ^ 2 +
          2 * α ^ 2 * δ ^ 2 * L ^ 2 * bregmanDivergence Fi x xStar := by
      dsimp only [L_F]; field_simp [h1αL_pos.ne']; ring
    exact (hsm_ub.trans (mul_le_mul_of_nonneg_left hy_sq (by positivity))).trans
      ((h1.trans_le (mul_le_mul_of_nonneg_left hgx_sq (by positivity))).trans_eq h2)
  have hb_sc : μ_F / 2 * ‖x - xStar‖ ^ 2 ≤ bregmanDivergence Fi x xStar := by
    rw [(hF_sm.hasFDerivAt xStar).bregmanDivergence_eq x, innerSL_apply_apply]
    linarith [hF_sc.add_inner_add_half_le_of_hasFDerivAt (hF_sm.hasFDerivAt xStar) x]
  have hcoef_gdiff : 2 * β ^ 2 - β / L_F ≤ 0 := by
    have hinv : β / L_F = β * (1 + α * L) / L := by dsimp only [L_F]; field_simp [h1αL_pos.ne']
    have hβL : 4 * β * L ≤ 1 := by linarith [(le_div_iff₀ (by positivity : 0 < 4 * L)).1 hβ]
    rw [hinv, sub_nonpos, le_div_iff₀ hL]; nlinarith [mul_pos hα hL]
  have hcoef_breg : 0 ≤ 1 - 2 * α ^ 2 * δ ^ 2 * L ^ 2 := by
    have : α ^ 2 * L ^ 2 * δ ^ 2 ≤ 1 / 6 := by
      nlinarith [sq_nonneg δ, show δ ^ 2 ≤ 1 by nlinarith, show α ^ 2 * L ^ 2 = (α * L) ^ 2 by ring]
    linarith
  have hdiff_np := mul_nonpos_of_nonpos_of_nonneg hcoef_gdiff (sq_nonneg ‖gDiff‖)
  have hsc_sc := mul_le_mul_of_nonneg_left hb_sc
    (mul_nonneg (by positivity : 0 ≤ 2 * β) hcoef_breg)
  have h3_sc := mul_le_mul_of_nonneg_left hb_star_y (by positivity : 0 ≤ 2 * β)
  have hy_sc := mul_le_mul_of_nonneg_left hb_x_y (by positivity : 0 ≤ 2 * β)
  have hLF_c : 2 * β * (1 / (2 * L_F) * ‖gDiff‖ ^ 2) = β / L_F * ‖gDiff‖ ^ 2 := by
    field_simp [hLF_pos.ne']
  dsimp only [gDiff, ρ, μ_F] at h3pt hsc_sc ⊢
  rw [h3pt]; linarith

end BregmanTaskHelper

section StronglyConvexStepAvg

variable {ι H : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma one_step_avg_inexactProxStep_perturbed_le {L μ α β δ : ℝ}
    {f : ι → H → ℝ} {gf prox : ι → H → H}
    (hL : 0 < L) (hμ : 0 < μ) (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hf_sc : ∀ i, StrongConvexOn univ μ (f i)) {τ : ℕ} (hτ : 0 < τ)
    (hα : 0 < α) (hαL : α ≤ 1 / (Real.sqrt 6 * L)) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (4 * L))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hprox : ∀ i x, ‖(1 / α) • (x - prox i x) - ∇ (moreauEnv (f i) α) x‖ ≤
      δ * ‖∇ (moreauEnv (f i) α) x‖)
    {xStar : H} (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar) (x : H) :
    let ρ := β * (μ / (1 + α * μ)) * (1 - 2 * α ^ 2 * δ ^ 2 * L ^ 2)
    (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
        ∑ b : Fin τ → ι, ‖inexactProxStep gf prox β b x - xStar‖ ^ 2 ≤
      (1 - ρ) * ‖x - xStar‖ ^ 2 +
        2 * β * (β / (τ : ℝ) + (1 + α * L) * δ ^ 2 * α ^ 2 * L) *
          gradVarianceAt Finset.univ f α xStar := by
  intro ρ
  have hf_conv : ∀ i, ConvexOn ℝ univ (f i) := fun i ↦ convexOn_of_strongConvexOn hμ.le (hf_sc i)
  have hF_sm : ∀ i, TauCeti.HasLipschitzGrad (L / (1 + α * L)) (moreauEnv (f i) α)
      (∇ (moreauEnv (f i) α)) := fun i ↦
    hasLipschitzGrad_moreauEnv_of_convexOn_of_hasLipschitzGrad (hf_conv i) (hf_sm i) hα
  let y : ι → H := fun i ↦ virtualIter (gf i) α (prox i x)
  let gStar : ι → H := fun i ↦ ∇ (moreauEnv (f i) α) xStar
  let gDiff : ι → H := fun i ↦ ∇ (moreauEnv (f i) α) (y i) - gStar i
  have hgy : ∀ i, gf i (prox i x) = ∇ (moreauEnv (f i) α) (y i) := fun i ↦
    grad_eq_gradient_moreauEnv_virtualIter_of_convexOn (hf_conv i) (hf_sm i).hasFDerivAt hα
      (prox i x)
  have htask_term : ∀ i : ι,
      0 + (-2 * β) * ⟪gDiff i, x - xStar⟫ - 0 * 0 + 2 * β ^ 2 * ‖gDiff i‖ ^ 2 ≤
        -ρ * ‖x - xStar‖ ^ 2 +
          2 * β * (1 + α * L) * δ ^ 2 * α ^ 2 * L * ‖gStar i‖ ^ 2 - 0 * 0 + 0 * 0 := fun i ↦
    bregman_virtualIter_term_le hL hμ (hf_sm i) (hf_sc i) hα hαL hβ0 hβ hδ0 hδ (hprox i x)
  have hpt : ∀ b : Fin τ → ι,
      ‖inexactProxStep gf prox β b x - xStar‖ ^ 2 ≤
        (1 - ρ) * ‖x - xStar‖ ^ 2 +
          (2 * β * (1 + α * L) * δ ^ 2 * α ^ 2 * L) * ((τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gStar (b j)‖ ^ 2) -
          (2 * β) * ⟪minibatchMean gStar b, x - xStar⟫ +
          (2 * β ^ 2) * ‖minibatchMean gStar b‖ ^ 2 := fun b ↦ by
    have hmb_eq : minibatchMean (fun i ↦ gf i (prox i x)) b =
        minibatchMean gDiff b + minibatchMean gStar b := by
      rw [← minibatchMean_add]; congr 1; ext i; rw [hgy i]; dsimp only [gDiff]; abel
    have hstep_sub : inexactProxStep gf prox β b x - xStar =
        (x - xStar) - β • (minibatchMean gDiff b + minibatchMean gStar b) := by
      rw [inexactProxStep_eq_sub_smul_minibatchMean, hmb_eq]; abel
    have hexp : ‖inexactProxStep gf prox β b x - xStar‖ ^ 2 ≤
        ‖x - xStar‖ ^ 2 - 2 * β * ⟪minibatchMean gDiff b, x - xStar⟫ +
          2 * β ^ 2 * ‖minibatchMean gDiff b‖ ^ 2 -
          2 * β * ⟪minibatchMean gStar b, x - xStar⟫ +
          2 * β ^ 2 * ‖minibatchMean gStar b‖ ^ 2 := by
      rw [hstep_sub, norm_sub_sq_real, real_inner_smul_right, inner_add_right,
        real_inner_comm (x - xStar) (minibatchMean gDiff b),
        real_inner_comm (x - xStar) (minibatchMean gStar b),
        norm_smul, Real.norm_of_nonneg hβ0, mul_pow]
      linarith [mul_le_mul_of_nonneg_left
        (norm_add_sq_le (minibatchMean gDiff b) (minibatchMean gStar b)) (sq_nonneg β)]
    have hjensen : ‖minibatchMean gDiff b‖ ^ 2 ≤
        (τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gDiff (b j)‖ ^ 2 := by
      simpa only [minibatchMean_def, Finset.card_univ, Fintype.card_fin] using
        norm_avg_sq_le (Finset.univ : Finset (Fin τ)) (fun j ↦ gDiff (b j))
    have hinner_gdiff : ⟪minibatchMean gDiff b, x - xStar⟫ =
        (τ : ℝ)⁻¹ * ∑ j : Fin τ, ⟪gDiff (b j), x - xStar⟫ := by
      rw [minibatchMean_def, real_inner_smul_left, sum_inner]
    have havg_j := avg_fintype_le (α := Fin τ) fun j ↦ htask_term (b j)
    rw [@avg_fintype_quad (Fin τ) _ (Fin.pos_iff_nonempty.1 hτ),
      @avg_fintype_quad (Fin τ) _ (Fin.pos_iff_nonempty.1 hτ), Fintype.card_fin] at havg_j
    simp only [zero_mul, sub_zero, add_zero, zero_add] at havg_j
    rw [hinner_gdiff] at hexp
    linarith [mul_le_mul_of_nonneg_left hjensen (by positivity : 0 ≤ 2 * β ^ 2),
      show (1 - ρ) * ‖x - xStar‖ ^ 2 = ‖x - xStar‖ ^ 2 - ρ * ‖x - xStar‖ ^ 2 by ring]
  have htm_gStar : taskMean gStar = 0 := by
    have hd : ∀ i ∈ (Finset.univ : Finset ι),
        DifferentiableAt ℝ (moreauEnv (f i) α) xStar := fun i _ ↦
      ((hF_sm i).hasFDerivAt xStar).differentiableAt
    rw [taskMean_def, ← Finset.card_univ, ← gradient_metaLoss hd]
    exact gradient_metaLoss_eq_zero_of_isMinOn hmin hd
  have havg_cross : (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
      ∑ b : Fin τ → ι, ⟪minibatchMean gStar b, x - xStar⟫ = 0 := by
    rw [← sum_inner, ← real_inner_smul_left, sum_minibatchMean_eq hτ gStar,
      htm_gStar, inner_zero_left]
  have havg_mb_gStar : (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
      ∑ b : Fin τ → ι, ‖minibatchMean gStar b‖ ^ 2 =
      (τ : ℝ)⁻¹ * gradVarianceAt Finset.univ f α xStar := by
    have h := sum_norm_minibatchMean_sub_taskMean_sq_eq hτ gStar
    simp only [htm_gStar, sub_zero] at h
    rw [h, gradVarianceAt_apply, Finset.card_univ]
  have havg_scal : (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
      ∑ b : Fin τ → ι, ((τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gStar (b j)‖ ^ 2) =
      gradVarianceAt Finset.univ f α xStar := by
    have h := sum_minibatchMean_eq (E := ℝ) hτ (fun i ↦ ‖gStar i‖ ^ 2)
    simp only [minibatchMean_def, taskMean_def, smul_eq_mul] at h
    rw [h, gradVarianceAt_apply, Finset.card_univ]
  refine (avg_fintype_le hpt).trans_eq ?_
  rw [avg_fintype_quad, havg_scal, havg_cross, havg_mb_gStar, div_eq_mul_inv]
  ring

end StronglyConvexStepAvg

section StronglyConvexTheorems

variable {Ω ι H : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
  [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Perturbed-iterate convergence of general inexact-proximal meta-learning**: for `L`-smooth,
`μ`-strongly convex task losses on a real Hilbert space `H` with `0 < α ≤ 1 / (√6 * L)`,
`0 ≤ β ≤ 1 / (4 * L)`, and relative proximal accuracy `0 ≤ δ ≤ 1`, `inexactProxIter` converges
geometrically to a `6 * (β / τ + 3 * δ ^ 2 * α ^ 2 * L) * σ_*^2 / μ` neighborhood of `xStar`. -/
theorem convergence_of_inexactProxIter_perturbed [IsProbabilityMeasure μ_prob] {L μ α β δ : ℝ}
    {f : ι → H → ℝ} {gf : ι → H → H} (proxEst : ℕ → ι → H → H)
    (hL : 0 < L) (hμ : 0 < μ) (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hf_sc : ∀ i, StrongConvexOn univ μ (f i)) {τ : ℕ} (hτ : 0 < τ)
    (hα : 0 < α) (hαL : α ≤ 1 / (Real.sqrt 6 * L)) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (4 * L))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hprox : ∀ m i x, ‖(1 / α) • (x - proxEst m i x) - ∇ (moreauEnv (f i) α) x‖ ≤
      δ * ‖∇ (moreauEnv (f i) α) x‖)
    {xStar : H} (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar)
    {T : ℕ → Ω → Fin τ → ι} (hT_meas : ∀ m, Measurable (T m)) (hT_indep : iIndepFun T μ_prob)
    (hT_map : ∀ m, μ_prob.map (T m) = uniformOn (Set.univ : Set (Fin τ → ι)))
    (x₀ : H) (k : ℕ) :
    ∫ ω, ‖inexactProxIter gf proxEst β (fun m ↦ T m ω) x₀ k - xStar‖ ^ 2 ∂μ_prob ≤
      (1 - β * μ / 12) ^ k * ‖x₀ - xStar‖ ^ 2 +
        6 * (β / (τ : ℝ) + 3 * δ ^ 2 * α ^ 2 * L) *
          gradVarianceAt Finset.univ f α xStar / μ := by
  by_cases hsub : Subsingleton H
  · have hiter0 : ∀ ω,
        ‖inexactProxIter gf proxEst β (fun m ↦ T m ω) x₀ k - xStar‖ ^ 2 = 0 :=
      fun ω ↦ by
        rw [Subsingleton.elim (inexactProxIter gf proxEst β (fun m ↦ T m ω) x₀ k)
          xStar, sub_self, norm_zero, zero_pow two_ne_zero]
    have hx0 : ‖x₀ - xStar‖ ^ 2 = 0 := by
      rw [Subsingleton.elim x₀ xStar, sub_self, norm_zero, zero_pow two_ne_zero]
    have hvar0 : gradVarianceAt Finset.univ f α xStar = 0 := by
      rw [gradVarianceAt_apply]
      simp [fun i : ι ↦ Subsingleton.elim (∇ (moreauEnv (f i) α) xStar) 0]
    simp_rw [hiter0, hx0, hvar0]; simp
  · have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hμL : μ ≤ L := (hf_sc i₀).le_of_hasLipschitzGrad (hf_sm i₀)
    let a : ℕ → ℝ := fun m ↦
      ∫ ω, ‖inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ m - xStar‖ ^ 2 ∂μ_prob
    have hvar_nn := gradVarianceAt_nonneg Finset.univ f α xStar
    rcases hβ0.eq_or_lt with rfl | hβ_pos
    · have hconst : ∀ m ω,
          inexactProxIter gf proxEst 0 (fun j ↦ T j ω) x₀ m = x₀ := fun m ω ↦ by
        induction m with
        | zero => rfl
        | succ n ih =>
          rw [inexactProxIter_succ, ih, inexactProxStep_def, zero_div, zero_smul, sub_zero]
      change a k ≤ _
      have hak : a k = ‖x₀ - xStar‖ ^ 2 := by simp [a, hconst k]
      rw [hak]; simp only [zero_mul, zero_div, sub_zero, one_pow, one_mul, zero_add]
      linarith [show 0 ≤ 6 * (3 * δ ^ 2 * α ^ 2 * L) * gradVarianceAt Finset.univ f α xStar / μ
        by positivity]
    · obtain ⟨hαL_sq, hαL_half⟩ := alpha_mul_L_bounds_of_le_inv_sqrt6 hL hα hαL
      let μ_F : ℝ := μ / (1 + α * μ)
      let ρ : ℝ := β * μ_F * (1 - 2 * α ^ 2 * δ ^ 2 * L ^ 2)
      let c : ℝ := 2 * β * (β / (τ : ℝ) + (1 + α * L) * δ ^ 2 * α ^ 2 * L) *
        gradVarianceAt Finset.univ f α xStar
      have hμF_lb : μ / 2 ≤ μ_F := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hμL hα.le]
      have hμF_ub : μ_F ≤ L := (div_le_iff₀ (by positivity)).2 (by nlinarith [mul_pos hα hL])
      have hfactor_lb : 2 / 3 ≤ 1 - 2 * α ^ 2 * δ ^ 2 * L ^ 2 := by
        have : α ^ 2 * L ^ 2 * δ ^ 2 ≤ 1 / 6 := by
          nlinarith [sq_nonneg δ, show α ^ 2 * L ^ 2 = (α * L) ^ 2 by ring]
        linarith
      have hρ_lb : β * μ / 3 ≤ ρ := by
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hμF_lb hβ_pos.le) hfactor_lb
          (by positivity) (by positivity)
        dsimp only [ρ]; linarith
      have hρ_ub : ρ ≤ 1 / 4 := by
        have hβL : β * L ≤ 1 / 4 := by linarith [(le_div_iff₀ (by positivity : 0 < 4 * L)).1 hβ]
        have hf_ub : 1 - 2 * α ^ 2 * δ ^ 2 * L ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg α, sq_nonneg δ, sq_nonneg L]
        dsimp only [ρ]; nlinarith [show 0 ≤ β * μ_F by positivity]
      have hr0 : 0 ≤ 1 - ρ := by linarith
      have hr1 : 1 - ρ < 1 := by linarith [show 0 < β * μ / 3 by positivity]
      have hrec : ∀ m : ℕ, a (m + 1) ≤ (1 - ρ) * a m + c := fun m ↦ by
        have hstep := integral_inexactProxIter_succ_le gf proxEst β hT_meas hT_indep hT_map x₀ m
          (h := fun y ↦ ‖y - xStar‖ ^ 2) (ψ := fun y ↦ (1 - ρ) * ‖y - xStar‖ ^ 2 + c)
          (fun x ↦ one_step_avg_inexactProxStep_perturbed_le hL hμ hf_sm hf_sc hτ hα hαL
            hβ_pos.le hβ hδ0 hδ (hprox m) hmin x)
        have hint := integrable_comp_inexactProxIter (μ := μ_prob) gf proxEst β
          hT_meas x₀ m (fun y ↦ ‖y - xStar‖ ^ 2)
        rw [integral_add (hint.const_mul _) (integrable_const c), integral_const_mul,
          integral_const, probReal_univ, one_smul] at hstep
        exact hstep
      have hlin := linear_recurrence_le hr0 hr1 (by positivity) hrec k
      have ha0 : a 0 = ‖x₀ - xStar‖ ^ 2 := by simp [a]
      rw [ha0, show 1 - (1 - ρ) = ρ by ring] at hlin
      have hpow_term := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hr0 (by linarith [mul_pos hβ_pos hμ] : 1 - ρ ≤ 1 - β * μ / 12) k)
        (sq_nonneg ‖x₀ - xStar‖)
      have hc_ub : c ≤ 2 * β * (β / (τ : ℝ) + 3 * δ ^ 2 * α ^ 2 * L) *
          gradVarianceAt Finset.univ f α xStar := by
        dsimp only [c]
        refine mul_le_mul_of_nonneg_right ?_ hvar_nn
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h3 := mul_le_mul_of_nonneg_right (show 1 + α * L ≤ 3 by linarith)
          (by positivity : 0 ≤ δ ^ 2 * α ^ 2 * L)
        linarith
      have hnoise_le : c / ρ ≤
          6 * (β / (τ : ℝ) + 3 * δ ^ 2 * α ^ 2 * L) * gradVarianceAt Finset.univ f α xStar / μ := by
        refine (div_le_div₀ (by positivity) hc_ub (by positivity) hρ_lb).trans_eq ?_
        field_simp [hβ_pos.ne', hμ.ne']; ring
      linarith

/-- Concrete instantiation of `convergence_of_inexactProxIter_perturbed` on
`(MinibatchSampleSpace ι τ, minibatchMeasure ι τ)`. -/
theorem convergence_of_inexactProxIter_perturbed_minibatchMeasure {L μ α β δ : ℝ}
    {f : ι → H → ℝ} {gf : ι → H → H} (proxEst : ℕ → ι → H → H)
    (hL : 0 < L) (hμ : 0 < μ) (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hf_sc : ∀ i, StrongConvexOn univ μ (f i)) {τ : ℕ} (hτ : 0 < τ)
    (hα : 0 < α) (hαL : α ≤ 1 / (Real.sqrt 6 * L)) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (4 * L))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hprox : ∀ m i x, ‖(1 / α) • (x - proxEst m i x) - ∇ (moreauEnv (f i) α) x‖ ≤
      δ * ‖∇ (moreauEnv (f i) α) x‖)
    {xStar : H} (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar) (x₀ : H) (k : ℕ) :
    ∫ ω, ‖inexactProxIter gf proxEst β ω x₀ k - xStar‖ ^ 2
        ∂(minibatchMeasure ι τ) ≤
      (1 - β * μ / 12) ^ k * ‖x₀ - xStar‖ ^ 2 +
        6 * (β / (τ : ℝ) + 3 * δ ^ 2 * α ^ 2 * L) *
          gradVarianceAt Finset.univ f α xStar / μ :=
  convergence_of_inexactProxIter_perturbed proxEst hL hμ hf_sm hf_sc hτ hα hαL hβ0 hβ hδ0 hδ
    hprox hmin measurable_minibatchCoord (iIndepFun_minibatchCoord ι τ)
    (map_minibatchCoord ι τ) x₀ k

/-- **Perturbed-iterate convergence of `s`-step `FO-MuML`**: for any `s : ℕ`, `foMumlIter`
converges geometrically with accuracy `δ = (α * L) ^ s` under `0 < α ≤ 1 / (√6 * L)` and
`0 ≤ β ≤ 1 / (4 * L)`. -/
theorem convergence_of_foMumlIter_perturbed [IsProbabilityMeasure μ_prob] {L μ α β : ℝ}
    {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hμ : 0 < μ) (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hf_sc : ∀ i, StrongConvexOn univ μ (f i)) {τ : ℕ} (hτ : 0 < τ) (s : ℕ)
    (hα : 0 < α) (hαL : α ≤ 1 / (Real.sqrt 6 * L)) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (4 * L))
    {xStar : H} (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar)
    {T : ℕ → Ω → Fin τ → ι} (hT_meas : ∀ m, Measurable (T m)) (hT_indep : iIndepFun T μ_prob)
    (hT_map : ∀ m, μ_prob.map (T m) = uniformOn (Set.univ : Set (Fin τ → ι)))
    (x₀ : H) (k : ℕ) :
    ∫ ω, ‖foMumlIter gf α β s (fun m ↦ T m ω) x₀ k - xStar‖ ^ 2 ∂μ_prob ≤
      (1 - β * μ / 12) ^ k * ‖x₀ - xStar‖ ^ 2 +
        6 * (β / (τ : ℝ) + 3 * ((α * L) ^ s) ^ 2 * α ^ 2 * L) *
          gradVarianceAt Finset.univ f α xStar / μ := by
  have hαL_le1 : α * L ≤ 1 := by linarith [(alpha_mul_L_bounds_of_le_inv_sqrt6 hL hα hαL).2]
  simp_rw [foMumlIter_eq_inexactProxIter]
  exact convergence_of_inexactProxIter_perturbed
    (fun _ i y ↦ innerGradLoop (gf i) α s y) hL hμ hf_sm hf_sc hτ hα hαL hβ0 hβ
    (by positivity) (pow_le_one₀ (by positivity) hαL_le1)
    (fun _ i x ↦ by
      simpa only [one_div] using
        norm_inv_smul_sub_innerGradLoop_sub_gradient_moreauEnv_le_of_convexOn
          (convexOn_of_strongConvexOn hμ.le (hf_sc i)) (hf_sm i) hα s x)
    hmin hT_meas hT_indep hT_map x₀ k

/-- Concrete instantiation of `convergence_of_foMumlIter_perturbed` on
`(MinibatchSampleSpace ι τ, minibatchMeasure ι τ)`. -/
theorem convergence_of_foMumlIter_perturbed_minibatchMeasure {L μ α β : ℝ}
    {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hμ : 0 < μ) (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hf_sc : ∀ i, StrongConvexOn univ μ (f i)) {τ : ℕ} (hτ : 0 < τ) (s : ℕ)
    (hα : 0 < α) (hαL : α ≤ 1 / (Real.sqrt 6 * L)) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (4 * L))
    {xStar : H} (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar) (x₀ : H) (k : ℕ) :
    ∫ ω, ‖foMumlIter gf α β s ω x₀ k - xStar‖ ^ 2
        ∂(minibatchMeasure ι τ) ≤
      (1 - β * μ / 12) ^ k * ‖x₀ - xStar‖ ^ 2 +
        6 * (β / (τ : ℝ) + 3 * ((α * L) ^ s) ^ 2 * α ^ 2 * L) *
          gradVarianceAt Finset.univ f α xStar / μ :=
  convergence_of_foMumlIter_perturbed hL hμ hf_sm hf_sc hτ s hα hαL hβ0 hβ hmin
    measurable_minibatchCoord (iIndepFun_minibatchCoord ι τ)
    (map_minibatchCoord ι τ) x₀ k

/-- **Perturbed-iterate convergence of `FO-MAML`**: under `0 < α ≤ 1 / (√6 * L)` and
`0 ≤ β ≤ 1 / (4 * L)`, `foMamlIter` converges geometrically with accuracy `δ = α * L` without any
condition-number restriction on `α`. -/
theorem convergence_of_foMamlIter_perturbed [IsProbabilityMeasure μ_prob] {L μ α β : ℝ}
    {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hμ : 0 < μ) (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hf_sc : ∀ i, StrongConvexOn univ μ (f i)) {τ : ℕ} (hτ : 0 < τ)
    (hα : 0 < α) (hαL : α ≤ 1 / (Real.sqrt 6 * L)) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (4 * L))
    {xStar : H} (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar)
    {T : ℕ → Ω → Fin τ → ι} (hT_meas : ∀ m, Measurable (T m)) (hT_indep : iIndepFun T μ_prob)
    (hT_map : ∀ m, μ_prob.map (T m) = uniformOn (Set.univ : Set (Fin τ → ι)))
    (x₀ : H) (k : ℕ) :
    ∫ ω, ‖foMamlIter gf α β (fun m ↦ T m ω) x₀ k - xStar‖ ^ 2 ∂μ_prob ≤
      (1 - β * μ / 12) ^ k * ‖x₀ - xStar‖ ^ 2 +
        6 * (β / (τ : ℝ) + 3 * (α * L) ^ 2 * α ^ 2 * L) *
          gradVarianceAt Finset.univ f α xStar / μ := by
  simpa only [foMamlIter_eq_foMumlIter_one, pow_one] using
    convergence_of_foMumlIter_perturbed hL hμ hf_sm hf_sc hτ 1 hα hαL hβ0 hβ hmin
      hT_meas hT_indep hT_map x₀ k

/-- Concrete instantiation of `convergence_of_foMamlIter_perturbed` on
`(MinibatchSampleSpace ι τ, minibatchMeasure ι τ)`. -/
theorem convergence_of_foMamlIter_perturbed_minibatchMeasure {L μ α β : ℝ}
    {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hμ : 0 < μ) (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hf_sc : ∀ i, StrongConvexOn univ μ (f i)) {τ : ℕ} (hτ : 0 < τ)
    (hα : 0 < α) (hαL : α ≤ 1 / (Real.sqrt 6 * L)) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (4 * L))
    {xStar : H} (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar) (x₀ : H) (k : ℕ) :
    ∫ ω, ‖foMamlIter gf α β ω x₀ k - xStar‖ ^ 2
        ∂(minibatchMeasure ι τ) ≤
      (1 - β * μ / 12) ^ k * ‖x₀ - xStar‖ ^ 2 +
        6 * (β / (τ : ℝ) + 3 * (α * L) ^ 2 * α ^ 2 * L) *
          gradVarianceAt Finset.univ f α xStar / μ :=
  convergence_of_foMamlIter_perturbed hL hμ hf_sm hf_sc hτ hα hαL hβ0 hβ hmin
    measurable_minibatchCoord (iIndepFun_minibatchCoord ι τ)
    (map_minibatchCoord ι τ) x₀ k

end StronglyConvexTheorems

end Papers.arxiv_2301_06806

end
