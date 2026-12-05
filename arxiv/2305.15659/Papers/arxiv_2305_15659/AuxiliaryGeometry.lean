module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra,
   "How to escape sharp minima with random perturbations", arXiv:2305.15659 (v1),
   https://arxiv.org/abs/2305.15659v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2305_15659.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.Calculus.Gradient

/-!
# Auxiliary Geometric and Gradient-Flow Lemmas Near Local Minima

This module establishes the deterministic descent, local Polyak--Łojasiewicz, and gradient-flow
limit-map estimates in a `ζ`-neighborhood `Metric.thickening ζ XStar` of the set of local minima
`XStar`.

## Main declarations

- `Papers.arxiv_2305_15659.descent_lemma_of_lipschitz_gradient`: quadratic upper bound along a
  line segment inside `Metric.thickening ζ XStar`.
- `Papers.arxiv_2305_15659.perturbed_descent_step`: one-step descent inequality for an
  orthogonally perturbed gradient step.
- `Papers.arxiv_2305_15659.gradient_descent_pl_step` and
  `Papers.arxiv_2305_15659.gradient_descent_pl_convergence`: linear convergence of unperturbed
  gradient descent under the local Polyak--Łojasiewicz condition.
- `Papers.arxiv_2305_15659.local_pl_and_lipschitz_bounds`: six mutual bounds comparing
  `‖x - Φ(x)‖`, `√(f(x) - f(Φ(x)))`, and `‖∇f(x)‖` near `XStar`.
- `Papers.arxiv_2305_15659.fderiv_Phi_apply_gradient_eq_zero`,
  `Papers.arxiv_2305_15659.fderiv_Phi_apply_projPerp_gradient`, and
  `Papers.arxiv_2305_15659.adjoint_fderiv_Phi_gradient_eq_zero`: orthogonality of `DΦ(x)` to
  `∇f(x)`.
- `Papers.arxiv_2305_15659.f_Phi_eq_of_segment_mem`: constancy of `f ∘ Φ` along segments in
  `Metric.thickening ζ XStar`.
- `Papers.arxiv_2305_15659.Phi_sub_Phi_estimates`: first- and second-order estimates on
  `Φ(x⁺) - Φ(x)` and `|f(Φ(x⁺)) - f(Φ(x))|`.
- `Papers.arxiv_2305_15659.stay_near_local_minima`: sublevel-set and neighborhood invariance of
  perturbed gradient steps for small learning rate `η > 0`.
- `Papers.arxiv_2305_15659.eq_Phi_of_isGradientFlowLimit` and
  `Papers.arxiv_2305_15659.isGradientFlowLimit_iff_eq_Phi`: uniqueness of gradient-flow limit
  points starting inside `Metric.thickening ζ XStar`.
- `Papers.arxiv_2305_15659.isLocalMin_of_mem_xStar`: every point of `XStar` is a genuine local
  minimum of `f`.

## Source correspondence

- Perturbed descent step:
  `main_ICML.tex` (Section 3.2 and Appendix D.1).
- Local Polyak--Łojasiewicz linear convergence of gradient descent:
  `main_ICML.tex` (Sections 3, 4, Appendix B, and Appendix C).
- Local cost, gradient, and distance comparison:
  `main_ICML.tex` (Appendix A.1 and Appendix D.2).
- Gradient-flow invariance of `Φ`: `main_ICML.tex` (Appendix A.1).
- Adjacent-iterate `Φ` differences:
  `main_ICML.tex` (Appendix A.1 and Appendix D.3).
- Iterates staying near local minima:
  `main_ICML.tex` (Appendix A.1 and Appendix D.4).

## Formalization Notes

- In `Appendix A.1` (`\label{lem:Phi_diff}`, line 875 of `main_ICML.tex`) and `Appendix D.3`
  (`\label{pf:lem:Phi_diff}`, lines 1184--1192), the non-asymptotic bound on `‖Φ(x⁺) - Φ(x)‖²`
  places `L_{∂Φ}²` instead of `L_{∂²Φ}²` on the `η⁴ ‖∇f(x)‖⁴` term (and line 1185 omits the
  exponent `2` on `‖∇f(x)‖`, while line 876 omits `η²` on `‖v‖²`). `Phi_sub_Phi_estimates` proves
  the repaired bound using `sb.bound_d2Phi`, and `scaledEllipsePhiDiff_counterexample` refutes the
  verbatim `L_{∂Φ}` claim.
-/

open Filter Metric Set Topology
open scoped Gradient RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

section SegmentHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mem_of_segment_subset {S : Set E} {x y : E}
    (hseg : segment ℝ x y ⊆ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    x + t • (y - x) ∈ S := by
  apply hseg
  rw [segment_eq_image']
  exact ⟨t, ht, rfl⟩

private lemma segment_subset_thickening_of_norm_lt {XStar : Set E} {ζ : ℝ} {c x y : E}
    (hc : c ∈ XStar) (hx : ‖x - c‖ < ζ) (hy : ‖y - c‖ < ζ) :
    segment ℝ x y ⊆ Metric.thickening ζ XStar :=
  ((convex_ball c ζ).segment_subset (by simpa only [mem_ball, dist_eq_norm] using hx)
    (by simpa only [mem_ball, dist_eq_norm] using hy)).trans (Metric.ball_subset_thickening hc ζ)

end SegmentHelpers

section AuxiliaryGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma differentiableAt_f_of_mem {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) {x : E} (hx : x ∈ Metric.thickening ζ XStar) :
    DifferentiableAt ℝ f x :=
  (hnb.contDiffOn_f.contDiffAt
    (Metric.isOpen_thickening.mem_nhds hx)).differentiableAt (by norm_num)

private lemma differentiableAt_Phi_of_mem {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) {x : E} (hx : x ∈ Metric.thickening ζ XStar) :
    DifferentiableAt ℝ Φ x :=
  (hnb.contDiffOn_Phi.contDiffAt
    (Metric.isOpen_thickening.mem_nhds hx)).differentiableAt (by norm_num)

private lemma antitoneOn_comp_neg_gradient_flow
    {f : E → ℝ} {γ : ℝ → E}
    (hγderiv : ∀ t ≥ 0, HasDerivAt γ (-gradient f (γ t)) t)
    (hfdiff : ∀ t ≥ 0, DifferentiableAt ℝ f (γ t)) :
    AntitoneOn (f ∘ γ) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
  · intro t ht
    exact ((hfdiff t ht).continuousAt.comp (hγderiv t ht).continuousAt).continuousWithinAt
  · intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    exact ((hfdiff t ht0).comp t (hγderiv t ht0).differentiableAt).differentiableWithinAt
  · intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    have hd : HasDerivAt (f ∘ γ) (-‖gradient f (γ t)‖ ^ 2) t :=
      ((hfdiff t ht0).hasFDerivAt.comp_hasDerivAt t (hγderiv t ht0)).congr_deriv
        (by rw [map_neg, ← inner_gradient_left, real_inner_self_eq_norm_sq])
    rw [hd.deriv]
    exact neg_nonpos.mpr (sq_nonneg _)

private lemma f_Phi_le_f_of_mem {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) {x : E} (hx : x ∈ Metric.thickening ζ XStar) :
    f (Φ x) ≤ f x := by
  obtain ⟨γ, hγ0, hγderiv, hγmem, hγlim⟩ := hnb.gradientFlow_in_neighborhood x hx
  have hanti : AntitoneOn (f ∘ γ) (Ici 0) :=
    antitoneOn_comp_neg_gradient_flow hγderiv
      fun t ht ↦ differentiableAt_f_of_mem hnb (hγmem t ht)
  have hmem_Phi : Φ x ∈ Metric.thickening ζ XStar :=
    Metric.self_subset_thickening hnb.zeta_pos XStar (hnb.Phi_mem_xStar x hx)
  have hcont_Phi : ContinuousAt f (Φ x) :=
    (differentiableAt_f_of_mem hnb hmem_Phi).continuousAt
  have htend : Tendsto (fun t ↦ f (γ t)) atTop (𝓝 (f (Φ x))) :=
    hcont_Phi.tendsto.comp hγlim
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [Function.comp_apply, hγ0] using hanti (mem_Ici.mpr le_rfl) ht ht

/-- Quadratic upper bound for a function with `β`-Lipschitz gradient along a line segment
contained in `Metric.thickening ζ XStar`:
`f y ≤ f x + ⟪∇f(x), y - x⟫ + (β / 2) * ‖y - x‖ ^ 2`. -/
theorem descent_lemma_of_lipschitz_gradient
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x y : E} (hseg : segment ℝ x y ⊆ Metric.thickening ζ XStar) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ + (sb.beta / 2) * ‖y - x‖ ^ 2 := by
  let d : E := y - x
  let φ : ℝ → ℝ := fun t ↦ f (x + t • d) - f x - t * ⟪gradient f x, d⟫
  let B : ℝ → ℝ := fun t ↦ (sb.beta / 2) * t ^ 2 * ‖d‖ ^ 2
  have hx : x ∈ Metric.thickening ζ XStar := hseg (left_mem_segment ℝ x y)
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (⟪gradient f (x + t • d), d⟫ - ⟪gradient f x, d⟫) t := by
    intro t ht
    have hxt : x + t • d ∈ Metric.thickening ζ XStar := mem_of_segment_subset hseg ht
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using (hasDerivAt_id t).smul_const d |>.const_add x
    have hf_comp : HasDerivAt (fun s : ℝ ↦ f (x + s • d)) ⟪gradient f (x + t • d), d⟫ t := by
      have hc := (differentiableAt_f_of_mem hnb hxt).hasFDerivAt.comp_hasDerivAt t hline
      rwa [← inner_gradient_left] at hc
    exact (hf_comp.sub_const (f x)).sub
      (by simpa using (hasDerivAt_id t).mul_const ⟪gradient f x, d⟫)
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (sb.beta * t * ‖d‖ ^ 2) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact (by ring : (sb.beta / 2) * (2 * t) * ‖d‖ ^ 2 = sb.beta * t * ‖d‖ ^ 2) ▸
      (hsq.const_mul (sb.beta / 2)).mul_const (‖d‖ ^ 2)
  have hmono : MonotoneOn (fun t ↦ B t - φ t) (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ ((hB_deriv t).fun_sub (hφ_deriv t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hB_deriv t).fun_sub
        (hφ_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have hti : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [((hB_deriv t).fun_sub (hφ_deriv t hti)).deriv]
    have hxt : x + t • d ∈ Metric.thickening ζ XStar := mem_of_segment_subset hseg hti
    have hcs : ⟪gradient f (x + t • d), d⟫ - ⟪gradient f x, d⟫ ≤ sb.beta * t * ‖d‖ ^ 2 := by
      calc
        ⟪gradient f (x + t • d), d⟫ - ⟪gradient f x, d⟫
            = ⟪gradient f (x + t • d) - gradient f x, d⟫ := (inner_sub_left _ _ _).symm
        _ ≤ ‖gradient f (x + t • d) - gradient f x‖ * ‖d‖ := real_inner_le_norm _ _
        _ ≤ (sb.beta * ‖(x + t • d) - x‖) * ‖d‖ :=
            mul_le_mul_of_nonneg_right (sb.lipschitz_gradient _ hxt _ hx) (norm_nonneg d)
        _ = (sb.beta * (t * ‖d‖)) * ‖d‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hti.1]
        _ = sb.beta * t * ‖d‖ ^ 2 := by ring
    linarith
  have h01 : B 0 - φ 0 ≤ B 1 - φ 1 :=
    hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hy_eq : x + (1 : ℝ) • d = y := by simp [d]
  simp only [B, φ, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_smul, add_zero, sub_self,
    zero_mul, one_pow, mul_one, one_mul, hy_eq] at h01
  linarith

/-- One-step descent inequality for an orthogonally perturbed gradient step: when `0 < η ≤ 1 / β`,
`⟪v, ∇f(x)⟫ = 0`, and the segment from `x` to `x - η • (∇f(x) + v)` stays inside
`Metric.thickening ζ XStar`, we have
`f (x - η • (∇f(x) + v)) ≤ f x - (1 / 2) * η * ‖∇f(x)‖ ^ 2 + (β * η ^ 2 / 2) * ‖v‖ ^ 2`. -/
theorem perturbed_descent_step
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x v : E} {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / sb.beta)
    (horth : ⟪v, gradient f x⟫ = 0)
    (hseg : segment ℝ x (x - η • (gradient f x + v)) ⊆ Metric.thickening ζ XStar) :
    f (x - η • (gradient f x + v)) ≤
      f x - (1 / 2) * η * ‖gradient f x‖ ^ 2 + (sb.beta * η ^ 2 / 2) * ‖v‖ ^ 2 := by
  have hdesc := descent_lemma_of_lipschitz_gradient hnb sb hseg
  have hsub : x - η • (gradient f x + v) - x = -(η • (gradient f x + v)) := sub_sub_cancel_left _ _
  have horth' : ⟪gradient f x, v⟫ = 0 := by rwa [real_inner_comm]
  have hinner : ⟪gradient f x, -(η • (gradient f x + v))⟫ = -η * ‖gradient f x‖ ^ 2 := by
    rw [inner_neg_right, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
      horth', add_zero]
    ring
  have hnorm_sq : ‖-(η • (gradient f x + v))‖ ^ 2 =
      η ^ 2 * (‖gradient f x‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow,
      norm_add_sq_real, horth', mul_zero, add_zero]
  rw [hsub, hinner, hnorm_sq] at hdesc
  have hβ_η : sb.beta * η ≤ 1 := by
    exact (le_div_iff₀' sb.beta_pos).mp hη_le
  have hcoeff : -η + (sb.beta / 2) * η ^ 2 ≤ -(1 / 2) * η := by
    nlinarith [hη_pos, hβ_η]
  have hterm : (-η + (sb.beta / 2) * η ^ 2) * ‖gradient f x‖ ^ 2 ≤
      (-(1 / 2) * η) * ‖gradient f x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  linarith

private lemma neg_gradient_flow_unique_on_Ici
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    {γ₁ γ₂ : ℝ → E}
    (h0 : γ₁ 0 = γ₂ 0)
    (h₁ : ∀ t ≥ 0, HasDerivAt γ₁ (-gradient f (γ₁ t)) t)
    (hm₁ : ∀ t ≥ 0, γ₁ t ∈ Metric.thickening ζ XStar)
    (h₂ : ∀ t ≥ 0, HasDerivAt γ₂ (-gradient f (γ₂ t)) t)
    (hm₂ : ∀ t ≥ 0, γ₂ t ∈ Metric.thickening ζ XStar) :
    EqOn γ₁ γ₂ (Ici (0 : ℝ)) := by
  have hloc : LocallyLipschitzOn (Metric.thickening ζ XStar) (fun y ↦ -gradient f y) := by
    intro y hy
    have hc4 : ContDiffAt ℝ 4 f y :=
      hnb.contDiffOn_f.contDiffAt (Metric.isOpen_thickening.mem_nhds hy)
    have hc1 : ContDiffAt ℝ 1 (fun z ↦ -gradient f z) y :=
      (hc4.gradient_right (m := 1) (by norm_num)).neg
    obtain ⟨K, U, hU, hLip⟩ := hc1.exists_lipschitzOnWith
    exact ⟨K, U, nhdsWithin_le_nhds hU, hLip⟩
  intro T hT
  have hcont₁ : ContinuousOn γ₁ (Icc 0 T) :=
    fun t ht ↦ (h₁ t ht.1).continuousAt.continuousWithinAt
  have hcont₂ : ContinuousOn γ₂ (Icc 0 T) :=
    fun t ht ↦ (h₂ t ht.1).continuousAt.continuousWithinAt
  let Kset : Set E := γ₁ '' Icc 0 T ∪ γ₂ '' Icc 0 T
  have hK_compact : IsCompact Kset :=
    (isCompact_Icc.image_of_continuousOn hcont₁).union
      (isCompact_Icc.image_of_continuousOn hcont₂)
  have hK_sub : Kset ⊆ Metric.thickening ζ XStar := by
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hm₁ t ht.1
    · exact hm₂ t ht.1
  obtain ⟨K, hLipK⟩ := (hloc.mono hK_sub).exists_lipschitzOnWith_of_compact hK_compact
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ y ↦ -gradient f y) (s := fun _ ↦ Kset)
    (fun _ _ ↦ hLipK) hcont₁ (fun t ht ↦ (h₁ t ht.1).hasDerivWithinAt)
    (fun t ht ↦ Or.inl ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)
    hcont₂ (fun t ht ↦ (h₂ t ht.1).hasDerivWithinAt)
    (fun t ht ↦ Or.inr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)
    h0 ⟨hT, le_rfl⟩

/-- Differentiating the gradient-flow invariance `Φ(γ(t)) = Φ(x)` at `t = 0` shows that the
Fréchet derivative `DΦ(x)` annihilates `∇f(x)`. -/
theorem fderiv_Phi_apply_gradient_eq_zero
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    {x : E} (hx : x ∈ Metric.thickening ζ XStar) :
    fderiv ℝ Φ x (gradient f x) = 0 := by
  obtain ⟨γ, hγ0, hγderiv, hγmem, hγlim⟩ := hnb.gradientFlow_in_neighborhood x hx
  have hPhi_diff : DifferentiableAt ℝ Φ x := differentiableAt_Phi_of_mem hnb hx
  have hγ_const : ∀ s ≥ 0, Φ (γ s) = Φ x := by
    intro s hs
    obtain ⟨γs, hγs0, hγsderiv, hγsmem, hγslim⟩ :=
      hnb.gradientFlow_in_neighborhood (γ s) (hγmem s hs)
    have hshift_deriv : ∀ t ≥ 0, HasDerivAt (fun u ↦ γ (u + s)) (-gradient f (γ (t + s))) t :=
      fun t ht ↦ (hγderiv (t + s) (add_nonneg ht hs)).comp_add_const t s
    have hshift_mem : ∀ t ≥ 0, γ (t + s) ∈ Metric.thickening ζ XStar :=
      fun t ht ↦ hγmem (t + s) (add_nonneg ht hs)
    have heq : EqOn γs (fun u ↦ γ (u + s)) (Ici (0 : ℝ)) :=
      neg_gradient_flow_unique_on_Ici hnb (by simp [hγs0]) hγsderiv hγsmem hshift_deriv hshift_mem
    have hshift_lim : Tendsto (fun u ↦ γ (u + s)) atTop (𝓝 (Φ x)) :=
      hγlim.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
    have hγs_lim' : Tendsto γs atTop (𝓝 (Φ x)) :=
      hshift_lim.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
        exact (heq hu).symm)
    exact tendsto_nhds_unique hγslim hγs_lim'
  have hcomp_deriv : HasDerivWithinAt (Φ ∘ γ) (fderiv ℝ Φ x (-gradient f x)) (Ici 0) 0 := by
    have hPhi0 : HasFDerivAt Φ (fderiv ℝ Φ x) (γ 0) := hγ0.symm ▸ hPhi_diff.hasFDerivAt
    have hd0 : HasDerivWithinAt γ (-gradient f x) (Ici 0) 0 := by
      simpa only [hγ0] using (hγderiv 0 le_rfl).hasDerivWithinAt
    exact hPhi0.comp_hasDerivWithinAt 0 hd0
  have hconst_deriv : HasDerivWithinAt (Φ ∘ γ) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (Φ x)).congr
      (fun s hs ↦ hγ_const s hs) (hγ_const 0 le_rfl)
  have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
  have huniq : fderiv ℝ Φ x (-gradient f x) = 0 := by
    rw [← hcomp_deriv.derivWithin hu, hconst_deriv.derivWithin hu]
  simpa only [map_neg, neg_eq_zero] using huniq

/-- Since `DΦ(x)(∇f(x)) = 0`, applying `DΦ(x)` after projecting out `∇f(x)` agrees with applying
`DΦ(x)` directly. -/
theorem fderiv_Phi_apply_projPerp_gradient
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    {x : E} (hx : x ∈ Metric.thickening ζ XStar) (w : E) :
    fderiv ℝ Φ x (projPerp (gradient f x) w) = fderiv ℝ Φ x w := by
  rw [projPerp_eq_sub, map_sub, map_smul, fderiv_Phi_apply_gradient_eq_zero hnb hx, smul_zero,
    sub_zero]

/-- At any local minimum `x ∈ XStar`, the adjoint `(DΦ(x))^*` annihilates `∇f(x)`. -/
theorem adjoint_fderiv_Phi_gradient_eq_zero
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    {x : E} (hx : x ∈ XStar) :
    (fderiv ℝ Φ x).adjoint (gradient f x) = 0 := by
  rw [hnb.gradient_eq_zero_of_mem x hx, map_zero]

/-- Because `Φ` maps `Metric.thickening ζ XStar` into the critical locus `XStar` where `∇f = 0`,
`f ∘ Φ` has zero directional derivative and is therefore constant along every line segment
contained in `Metric.thickening ζ XStar`. -/
theorem f_Phi_eq_of_segment_mem
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    {x y : E} (hseg : segment ℝ x y ⊆ Metric.thickening ζ XStar) :
    f (Φ y) = f (Φ x) := by
  let g : ℝ → ℝ := fun t ↦ f (Φ (x + t • (y - x)))
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have hxt : x + t • (y - x) ∈ Metric.thickening ζ XStar := mem_of_segment_subset hseg ht
    have hPhi_mem : Φ (x + t • (y - x)) ∈ XStar := hnb.Phi_mem_xStar _ hxt
    have hPhi_thick : Φ (x + t • (y - x)) ∈ Metric.thickening ζ XStar :=
      Metric.self_subset_thickening hnb.zeta_pos XStar hPhi_mem
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using (hasDerivAt_id t).smul_const (y - x) |>.const_add x
    have hPhi_d : HasDerivAt (fun s ↦ Φ (x + s • (y - x)))
        (fderiv ℝ Φ (x + t • (y - x)) (y - x)) t :=
      (differentiableAt_Phi_of_mem hnb hxt).hasFDerivAt.comp_hasDerivAt t hline
    have hf_d : HasDerivAt g
        (fderiv ℝ f (Φ (x + t • (y - x))) (fderiv ℝ Φ (x + t • (y - x)) (y - x))) t :=
      (differentiableAt_f_of_mem hnb hPhi_thick).hasFDerivAt.comp_hasDerivAt t hPhi_d
    have hzero : fderiv ℝ f (Φ (x + t • (y - x))) (fderiv ℝ Φ (x + t • (y - x)) (y - x)) = 0 := by
      rw [← inner_gradient_left, hnb.gradient_eq_zero_of_mem _ hPhi_mem, inner_zero_left]
    rwa [hzero] at hf_d
  have hconst := constant_of_has_deriv_right_zero
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    1 (right_mem_Icc.mpr zero_le_one)
  simpa only [g, zero_smul, add_zero, one_smul, add_sub_cancel] using hconst

private lemma fence_norm_sub_on_pos_gap
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    {x : E} {γ : ℝ → E} {S : ℝ}
    (hS : 0 ≤ S) (hγ0 : γ 0 = x)
    (hγderiv : ∀ t ≥ 0, HasDerivAt γ (-gradient f (γ t)) t)
    (hγmem : ∀ t ≥ 0, γ t ∈ Metric.thickening ζ XStar)
    (hγ_const : ∀ t ≥ 0, Φ (γ t) = Φ x)
    (hpos : ∀ t ∈ Ico 0 S, 0 < f (γ t) - f (Φ x)) :
    ‖γ S - x‖ ≤ Real.sqrt (2 / α) * Real.sqrt (f x - f (Φ x)) := by
  have hα_pos : 0 < α := hnb.alpha_pos
  let B : ℝ → ℝ := fun t ↦
    Real.sqrt (2 / α) * (Real.sqrt (f x - f (Φ x)) - Real.sqrt (f (γ t) - f (Φ x)))
  have hB_cont : ContinuousOn B (Icc 0 S) := by
    refine continuousOn_const.mul (continuousOn_const.sub (Continuous.comp_continuousOn
      Real.continuous_sqrt ?_))
    refine ContinuousOn.sub ?_ continuousOn_const
    intro t ht
    exact (differentiableAt_f_of_mem hnb
      (hγmem t ht.1)).continuousAt.comp_continuousWithinAt
      (hγderiv t ht.1).continuousAt.continuousWithinAt
  have hγ_sub_cont : ContinuousOn (fun t ↦ γ t - x) (Icc 0 S) :=
    fun t ht ↦ ((hγderiv t ht.1).continuousAt.sub continuousAt_const).continuousWithinAt
  have hB_deriv : ∀ t ∈ Ico 0 S,
      HasDerivWithinAt B
        (Real.sqrt (2 / α) *
          (‖gradient f (γ t)‖ ^ 2 / (2 * Real.sqrt (f (γ t) - f (Φ x)))))
        (Ici t) t := by
    intro t ht
    have hpos_t : 0 < f (γ t) - f (Φ x) := hpos t ht
    have hfγ_deriv : HasDerivAt (fun s ↦ f (γ s) - f (Φ x)) (-‖gradient f (γ t)‖ ^ 2) t := by
      have hc := (differentiableAt_f_of_mem hnb (hγmem t ht.1)).hasFDerivAt.comp_hasDerivAt t
        (hγderiv t ht.1)
      have hc' : HasDerivAt (fun s ↦ f (γ s)) (-‖gradient f (γ t)‖ ^ 2) t :=
        hc.congr_deriv (by rw [map_neg, ← inner_gradient_left, real_inner_self_eq_norm_sq])
      exact hc'.sub_const (f (Φ x))
    have hsqrt_d : HasDerivAt (fun s ↦ Real.sqrt (f (γ s) - f (Φ x)))
        ((-‖gradient f (γ t)‖ ^ 2) / (2 * Real.sqrt (f (γ t) - f (Φ x)))) t :=
      ((Real.hasDerivAt_sqrt hpos_t.ne').comp t hfγ_deriv).congr_deriv (by ring)
    have hsub_d := ((hasDerivAt_const t (Real.sqrt (f x - f (Φ x)))).sub hsqrt_d).const_mul
      (Real.sqrt (2 / α))
    exact (hsub_d.congr_deriv (by ring)).hasDerivWithinAt
  have hfence := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    hγ_sub_cont
    (fun t ht ↦ ((hγderiv t ht.1).sub_const x).hasDerivWithinAt)
    (by simp [B, hγ0])
    hB_cont
    hB_deriv
    (fun t ht ↦ by
      rw [norm_neg]
      have hpos_t : 0 < f (γ t) - f (Φ x) := hpos t ht
      have hpl_t : f (γ t) - f (Φ x) ≤ (1 / (2 * α)) * ‖gradient f (γ t)‖ ^ 2 := by
        simpa only [hγ_const t ht.1] using hnb.local_pl (γ t) (hγmem t ht.1)
      have hsqrt_t : Real.sqrt (f (γ t) - f (Φ x)) ≤
          (1 / Real.sqrt (2 * α)) * ‖gradient f (γ t)‖ := by
        calc
          Real.sqrt (f (γ t) - f (Φ x))
              ≤ Real.sqrt ((1 / (2 * α)) * ‖gradient f (γ t)‖ ^ 2) := Real.sqrt_le_sqrt hpl_t
          _ = (1 / Real.sqrt (2 * α)) * ‖gradient f (γ t)‖ := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
                Real.sqrt_sq (norm_nonneg _)]
      have hdenom_pos : 0 < 2 * Real.sqrt (f (γ t) - f (Φ x)) :=
        mul_pos two_pos (Real.sqrt_pos.mpr hpos_t)
      rw [← mul_div_assoc, le_div_iff₀ hdenom_pos]
      calc
        ‖gradient f (γ t)‖ * (2 * Real.sqrt (f (γ t) - f (Φ x)))
            ≤ ‖gradient f (γ t)‖ * (2 * ((1 / Real.sqrt (2 * α)) * ‖gradient f (γ t)‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_t zero_le_two)
                (norm_nonneg _)
        _ = (2 / Real.sqrt (2 * α)) * ‖gradient f (γ t)‖ ^ 2 := by ring
        _ = Real.sqrt (2 / α) * ‖gradient f (γ t)‖ ^ 2 := by
              congr 1
              have h2 : Real.sqrt (2 * α) = Real.sqrt 2 * Real.sqrt α :=
                Real.sqrt_mul zero_le_two α
              have h1 : Real.sqrt (2 / α) = Real.sqrt 2 / Real.sqrt α :=
                Real.sqrt_div zero_le_two α
              have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
              rw [h2, h1]
              field_simp [(Real.sqrt_pos.mpr hα_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
              linarith [hsq2])
    (right_mem_Icc.mpr hS)
  have hB_le : B S ≤ Real.sqrt (2 / α) * Real.sqrt (f x - f (Φ x)) := by
    dsimp [B]
    nlinarith [Real.sqrt_nonneg (2 / α), Real.sqrt_nonneg (f (γ S) - f (Φ x))]
  exact hfence.trans hB_le

private lemma dist_le_sqrt_gap_of_mem
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    {x : E} (hx : x ∈ Metric.thickening ζ XStar) :
    ‖x - Φ x‖ ≤ Real.sqrt (2 / α) * Real.sqrt (f x - f (Φ x)) := by
  obtain ⟨γ, hγ0, hγderiv, hγmem, hγlim⟩ := hnb.gradientFlow_in_neighborhood x hx
  have hγ_const : ∀ t ≥ 0, Φ (γ t) = Φ x := by
    intro t ht
    obtain ⟨γt, hγt0, hγtderiv, hγtmem, hγtlim⟩ :=
      hnb.gradientFlow_in_neighborhood (γ t) (hγmem t ht)
    have hshift_deriv : ∀ u ≥ 0, HasDerivAt (fun s ↦ γ (s + t)) (-gradient f (γ (u + t))) u :=
      fun u hu ↦ (hγderiv (u + t) (add_nonneg hu ht)).comp_add_const u t
    have hshift_mem : ∀ u ≥ 0, γ (u + t) ∈ Metric.thickening ζ XStar :=
      fun u hu ↦ hγmem (u + t) (add_nonneg hu ht)
    have heq : EqOn γt (fun s ↦ γ (s + t)) (Ici (0 : ℝ)) :=
      neg_gradient_flow_unique_on_Ici hnb (by simp [hγt0]) hγtderiv hγtmem hshift_deriv hshift_mem
    have hshift_lim : Tendsto (fun s ↦ γ (s + t)) atTop (𝓝 (Φ x)) :=
      hγlim.comp (tendsto_atTop_add_const_right atTop t tendsto_id)
    exact tendsto_nhds_unique hγtlim (hshift_lim.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      exact (heq hs).symm))
  have hanti : AntitoneOn (f ∘ γ) (Ici 0) :=
    antitoneOn_comp_neg_gradient_flow hγderiv
      fun t ht ↦ differentiableAt_f_of_mem hnb (hγmem t ht)
  have hbound_T : ∀ T ≥ (0 : ℝ),
      ‖γ T - x‖ ≤ Real.sqrt (2 / α) * Real.sqrt (f x - f (Φ x)) := by
    intro T hT
    by_cases hpos_all : ∀ t ∈ Ico 0 T, 0 < f (γ t) - f (Φ x)
    · exact fence_norm_sub_on_pos_gap hnb hT hγ0 hγderiv hγmem hγ_const hpos_all
    · push Not at hpos_all
      obtain ⟨t₁, ht₁, hle0⟩ := hpos_all
      let Z : Set ℝ := {t ∈ Icc 0 T | f (γ t) - f (Φ x) ≤ 0}
      have hZ_nonempty : Z.Nonempty := ⟨t₁, ⟨ht₁.1, ht₁.2.le⟩, hle0⟩
      have hZ_bdd : BddBelow Z := ⟨0, fun t ht ↦ ht.1.1⟩
      let t₀ : ℝ := sInf Z
      have ht₀_ge : 0 ≤ t₀ := le_csInf hZ_nonempty fun t ht ↦ ht.1.1
      have ht₀_le_T : t₀ ≤ T := (csInf_le hZ_bdd ⟨⟨ht₁.1, ht₁.2.le⟩, hle0⟩).trans ht₁.2.le
      have hZ_closed : IsClosed Z := by
        have heqZ : Z = Icc 0 T ∩ (fun t ↦ f (γ t) - f (Φ x)) ⁻¹' Iic 0 := rfl
        rw [heqZ]
        refine ContinuousOn.preimage_isClosed_of_isClosed ?_ isClosed_Icc isClosed_Iic
        intro t ht
        exact ((differentiableAt_f_of_mem hnb
          (hγmem t ht.1)).continuousAt.comp_continuousWithinAt
          (hγderiv t ht.1).continuousAt.continuousWithinAt).sub continuousWithinAt_const
      have ht₀_mem : t₀ ∈ Z := hZ_closed.csInf_mem hZ_nonempty hZ_bdd
      have hγ_eq_after : ∀ t ∈ Icc t₀ T, γ t = γ t₀ := by
        have hconst_f : ∀ u ≥ t₀, f (γ u) = f (Φ x) := fun u hu ↦ by
          have hle_u : f (γ u) ≤ f (γ t₀) := hanti ht₀_ge (ht₀_ge.trans hu) hu
          have hge_u : f (Φ x) ≤ f (γ u) := by
            rw [← hγ_const u (ht₀_ge.trans hu)]
            exact f_Phi_le_f_of_mem hnb (hγmem u (ht₀_ge.trans hu))
          linarith [ht₀_mem.2]
        have hgrad_zero_after : ∀ u > t₀, gradient f (γ u) = 0 := fun u hu ↦ by
          have hu_nn : 0 ≤ u := ht₀_ge.trans hu.le
          have hd_u : HasDerivAt (fun s ↦ f (γ s)) (-‖gradient f (γ u)‖ ^ 2) u :=
            ((differentiableAt_f_of_mem hnb (hγmem u hu_nn)).hasFDerivAt.comp_hasDerivAt u
              (hγderiv u hu_nn)).congr_deriv
              (by rw [map_neg, ← inner_gradient_left, real_inner_self_eq_norm_sq])
          have hd_const : HasDerivAt (fun s ↦ f (γ s)) 0 u :=
            (hasDerivAt_const u (f (Φ x))).congr_of_eventuallyEq (by
              filter_upwards [Ioi_mem_nhds hu] with s hs
              exact hconst_f s hs.le)
          simpa only [neg_eq_zero, sq_eq_zero_iff, norm_eq_zero] using hd_u.unique hd_const
        intro t ht
        have hnorm0 := norm_image_sub_le_of_norm_deriv_right_le_segment
          (a := t₀) (b := T) (C := 0)
          (fun u hu ↦ (hγderiv u (ht₀_ge.trans hu.1)).continuousAt.continuousWithinAt)
          (fun u hu ↦ (hγderiv u (ht₀_ge.trans hu.1)).hasDerivWithinAt)
          (fun u hu ↦ by
            rcases eq_or_lt_of_le hu.1 with rfl | hlt
            · have hc4 : ContDiffAt ℝ 4 f (γ t₀) :=
                hnb.contDiffOn_f.contDiffAt
                  (Metric.isOpen_thickening.mem_nhds (hγmem t₀ ht₀_ge))
              have hcont_g : ContinuousAt (fun s ↦ gradient f (γ s)) t₀ :=
                (hc4.gradient_right (m := 1) (by norm_num)).continuousAt.comp
                  (hγderiv t₀ ht₀_ge).continuousAt
              have htend0 : Tendsto (fun s ↦ gradient f (γ s)) (𝓝[>] t₀) (𝓝 0) :=
                tendsto_const_nhds.congr' (by
                  filter_upwards [self_mem_nhdsWithin] with s hs
                  exact (hgrad_zero_after s hs).symm)
              simp [tendsto_nhds_unique (hcont_g.mono_left nhdsWithin_le_nhds) htend0]
            · simp [hgrad_zero_after u hlt])
          t ht
        rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm0
      rw [hγ_eq_after T ⟨ht₀_le_T, le_rfl⟩]
      refine fence_norm_sub_on_pos_gap hnb ht₀_ge hγ0 hγderiv hγmem hγ_const fun t ht ↦ ?_
      by_contra hle
      push Not at hle
      exact not_lt_of_ge (csInf_le hZ_bdd ⟨⟨ht.1, ht.2.le.trans ht₀_le_T⟩, hle⟩) ht.2
  have hlim_le : ‖Φ x - x‖ ≤ Real.sqrt (2 / α) * Real.sqrt (f x - f (Φ x)) :=
    le_of_tendsto (hγlim.sub_const x).norm (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      exact hbound_T T hT)
  rwa [norm_sub_rev] at hlim_le

/-- Six local Polyak--Łojasiewicz and `β`-smoothness bounds comparing `‖x - Φ(x)‖`,
`√(f(x) - f(Φ(x)))`, and `‖∇f(x)‖` for `x ∈ Metric.thickening ζ XStar`. -/
theorem local_pl_and_lipschitz_bounds
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x : E} (hx : x ∈ Metric.thickening ζ XStar) :
    ‖x - Φ x‖ ≤ Real.sqrt (2 / α) * Real.sqrt (f x - f (Φ x)) ∧
    Real.sqrt (f x - f (Φ x)) ≤ (sb.beta / Real.sqrt (2 * α)) * ‖x - Φ x‖ ∧
    ‖x - Φ x‖ ≤ (1 / α) * ‖gradient f x‖ ∧
    ‖gradient f x‖ ≤ sb.beta * ‖x - Φ x‖ ∧
    Real.sqrt (f x - f (Φ x)) ≤ (1 / Real.sqrt (2 * α)) * ‖gradient f x‖ ∧
    ‖gradient f x‖ ≤ Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x - f (Φ x)) := by
  have hα_pos : 0 < α := hnb.alpha_pos
  have hPhi_xStar : Φ x ∈ XStar := hnb.Phi_mem_xStar x hx
  have hPhi_mem : Φ x ∈ Metric.thickening ζ XStar :=
    Metric.self_subset_thickening hnb.zeta_pos XStar hPhi_xStar
  have hgrad_le_dist : ‖gradient f x‖ ≤ sb.beta * ‖x - Φ x‖ := by
    have hlip := sb.lipschitz_gradient x hx (Φ x) hPhi_mem
    rwa [hnb.gradient_eq_zero_of_mem (Φ x) hPhi_xStar, sub_zero] at hlip
  have hpl : f x - f (Φ x) ≤ (1 / (2 * α)) * ‖gradient f x‖ ^ 2 := hnb.local_pl x hx
  have hsqrt_le_grad : Real.sqrt (f x - f (Φ x)) ≤ (1 / Real.sqrt (2 * α)) * ‖gradient f x‖ := by
    calc
      Real.sqrt (f x - f (Φ x))
          ≤ Real.sqrt ((1 / (2 * α)) * ‖gradient f x‖ ^ 2) := Real.sqrt_le_sqrt hpl
      _ = (1 / Real.sqrt (2 * α)) * ‖gradient f x‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
            Real.sqrt_sq (norm_nonneg _)]
  have hsqrt_le_dist :
      Real.sqrt (f x - f (Φ x)) ≤ (sb.beta / Real.sqrt (2 * α)) * ‖x - Φ x‖ := by
    calc
      Real.sqrt (f x - f (Φ x))
          ≤ (1 / Real.sqrt (2 * α)) * ‖gradient f x‖ := hsqrt_le_grad
      _ ≤ (1 / Real.sqrt (2 * α)) * (sb.beta * ‖x - Φ x‖) :=
          mul_le_mul_of_nonneg_left hgrad_le_dist (by positivity)
      _ = (sb.beta / Real.sqrt (2 * α)) * ‖x - Φ x‖ := by ring
  have hdist_le_sqrt : ‖x - Φ x‖ ≤ Real.sqrt (2 / α) * Real.sqrt (f x - f (Φ x)) :=
    dist_le_sqrt_gap_of_mem hnb hx
  have hdist_le_grad : ‖x - Φ x‖ ≤ (1 / α) * ‖gradient f x‖ := by
    calc
      ‖x - Φ x‖ ≤ Real.sqrt (2 / α) * Real.sqrt (f x - f (Φ x)) := hdist_le_sqrt
      _ ≤ Real.sqrt (2 / α) * ((1 / Real.sqrt (2 * α)) * ‖gradient f x‖) :=
          mul_le_mul_of_nonneg_left hsqrt_le_grad (Real.sqrt_nonneg _)
      _ = (Real.sqrt (2 / α) / Real.sqrt (2 * α)) * ‖gradient f x‖ := by ring
      _ = (1 / α) * ‖gradient f x‖ := by
          congr 1
          have h1 : Real.sqrt (2 / α) = Real.sqrt 2 / Real.sqrt α := Real.sqrt_div zero_le_two α
          have h2 : Real.sqrt (2 * α) = Real.sqrt 2 * Real.sqrt α := Real.sqrt_mul zero_le_two α
          have hsqα : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα_pos.le
          rw [h1, h2]
          field_simp [(Real.sqrt_pos.mpr hα_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
          linarith [hsqα]
  have hgrad_le_sqrt :
      ‖gradient f x‖ ≤ Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x - f (Φ x)) := by
    calc
      ‖gradient f x‖ ≤ sb.beta * ‖x - Φ x‖ := hgrad_le_dist
      _ ≤ sb.beta * (Real.sqrt (2 / α) * Real.sqrt (f x - f (Φ x))) :=
          mul_le_mul_of_nonneg_left hdist_le_sqrt sb.beta_pos.le
      _ = (sb.beta * Real.sqrt (2 / α)) * Real.sqrt (f x - f (Φ x)) := by ring
      _ = Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x - f (Φ x)) := by
          congr 1
          have h1 : 2 * sb.beta ^ 2 / α = sb.beta ^ 2 * (2 / α) := by ring
          rw [h1, Real.sqrt_mul (sq_nonneg sb.beta), Real.sqrt_sq sb.beta_pos.le]
  exact ⟨hdist_le_sqrt, hsqrt_le_dist, hdist_le_grad, hgrad_le_dist, hsqrt_le_grad, hgrad_le_sqrt⟩

private lemma norm_Phi_sub_Phi_sub_fderiv_le
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x y : E} (hseg : segment ℝ x y ⊆ Metric.thickening ζ XStar) :
    ‖Φ y - Φ x - fderiv ℝ Φ x (y - x)‖ ≤ (sb.bound_d2Phi / 2) * ‖y - x‖ ^ 2 := by
  let d : E := y - x
  let ψ : ℝ → E := fun t ↦ Φ (x + t • d) - Φ x - t • fderiv ℝ Φ x d
  let B : ℝ → ℝ := fun t ↦ (sb.bound_d2Phi / 2) * t ^ 2 * ‖d‖ ^ 2
  have hx : x ∈ Metric.thickening ζ XStar := hseg (left_mem_segment ℝ x y)
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ (fderiv ℝ Φ (x + t • d) d - fderiv ℝ Φ x d) t := by
    intro t ht
    have hxt : x + t • d ∈ Metric.thickening ζ XStar := mem_of_segment_subset hseg ht
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using (hasDerivAt_id t).smul_const d |>.const_add x
    have hPhi_d : HasDerivAt (fun s : ℝ ↦ Φ (x + s • d)) (fderiv ℝ Φ (x + t • d) d) t :=
      (differentiableAt_Phi_of_mem hnb hxt).hasFDerivAt.comp_hasDerivAt t hline
    exact (hPhi_d.sub_const (Φ x)).sub
      (by simpa using (hasDerivAt_id t).smul_const (fderiv ℝ Φ x d))
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (sb.bound_d2Phi * t * ‖d‖ ^ 2) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact (by ring : (sb.bound_d2Phi / 2) * (2 * t) * ‖d‖ ^ 2 = sb.bound_d2Phi * t * ‖d‖ ^ 2) ▸
      (hsq.const_mul (sb.bound_d2Phi / 2)).mul_const (‖d‖ ^ 2)
  have hfence := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := 0) (b := 1)
    (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hψ_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (by simp [ψ, B])
    hB_deriv
    (fun t ht ↦ by
      have hti : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      have hxt : x + t • d ∈ Metric.thickening ζ XStar := mem_of_segment_subset hseg hti
      calc
        ‖fderiv ℝ Φ (x + t • d) d - fderiv ℝ Φ x d‖
            = ‖(fderiv ℝ Φ (x + t • d) - fderiv ℝ Φ x) d‖ := by simp
        _ ≤ ‖fderiv ℝ Φ (x + t • d) - fderiv ℝ Φ x‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (sb.bound_d2Phi * ‖(x + t • d) - x‖) * ‖d‖ :=
            mul_le_mul_of_nonneg_right (sb.lipschitz_fderiv_Phi _ hxt _ hx) (norm_nonneg d)
        _ = (sb.bound_d2Phi * (t * ‖d‖)) * ‖d‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hti.1]
        _ = sb.bound_d2Phi * t * ‖d‖ ^ 2 := by ring)
    (right_mem_Icc.mpr zero_le_one)
  have hy_eq : x + d = y := add_sub_cancel x y
  simpa only [ψ, B, one_smul, hy_eq, one_pow, mul_one] using hfence

/-- Estimates on the gradient-flow limit difference `Φ(x⁺) - Φ(x)` and the objective value change
`|f(Φ(x⁺)) - f(Φ(x))|` for one orthogonally perturbed gradient step
`x⁺ = x - η • (∇f(x) + v)` whose segment `[x, x⁺]` stays inside `Metric.thickening ζ XStar`. -/
theorem Phi_sub_Phi_estimates
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x v : E} {η : ℝ}
    (hη_pos : 0 < η)
    (horth : ⟪v, gradient f x⟫ = 0)
    (hη_small : 3 * sb.bound_d2Phi ^ 2 * η ^ 2 * ‖v‖ ^ 2 ≤ 4 * sb.bound_dPhi ^ 2)
    (hseg : segment ℝ x (x - η • (gradient f x + v)) ⊆ Metric.thickening ζ XStar) :
    let xPlus := x - η • (gradient f x + v)
    ‖Φ xPlus - Φ x - (-η • fderiv ℝ Φ x v)‖ ≤
      (sb.bound_d2Phi / 2) * η ^ 2 * (‖gradient f x‖ ^ 2 + ‖v‖ ^ 2) ∧
    ‖Φ xPlus - Φ x‖ ^ 2 ≤
      4 * sb.bound_dPhi ^ 2 * η ^ 2 * ‖v‖ ^ 2 +
        3 * sb.bound_d2Phi ^ 2 * η ^ 4 * ‖gradient f x‖ ^ 4 ∧
    |f (Φ xPlus) - f (Φ x)| ≤
      sb.bound_dPhi ^ 3 * sb.beta * η ^ 2 *
        (4 * ‖v‖ ^ 2 + 3 * (sb.bound_d2Phi / sb.bound_dPhi) ^ 2 * η ^ 2 * ‖gradient f x‖ ^ 4) := by
  intro xPlus
  have hx : x ∈ Metric.thickening ζ XStar := hseg (left_mem_segment ℝ x xPlus)
  have htaylor := norm_Phi_sub_Phi_sub_fderiv_le hnb sb hseg
  have hsub : xPlus - x = -(η • (gradient f x + v)) := sub_sub_cancel_left _ _
  have hfderiv_step : fderiv ℝ Φ x (xPlus - x) = -η • fderiv ℝ Φ x v := by
    rw [hsub, map_neg, map_smul, map_add, fderiv_Phi_apply_gradient_eq_zero hnb hx, zero_add,
      neg_smul]
  have horth' : ⟪gradient f x, v⟫ = 0 := by rwa [real_inner_comm]
  have hnorm_step_sq : ‖xPlus - x‖ ^ 2 = η ^ 2 * (‖gradient f x‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow,
      norm_add_sq_real, horth', mul_zero, add_zero]
  have hest1 : ‖Φ xPlus - Φ x - (-η • fderiv ℝ Φ x v)‖ ≤
      (sb.bound_d2Phi / 2) * η ^ 2 * (‖gradient f x‖ ^ 2 + ‖v‖ ^ 2) := by
    calc
      ‖Φ xPlus - Φ x - (-η • fderiv ℝ Φ x v)‖
          = ‖Φ xPlus - Φ x - fderiv ℝ Φ x (xPlus - x)‖ := by rw [hfderiv_step]
      _ ≤ (sb.bound_d2Phi / 2) * ‖xPlus - x‖ ^ 2 := htaylor
      _ = (sb.bound_d2Phi / 2) * η ^ 2 * (‖gradient f x‖ ^ 2 + ‖v‖ ^ 2) := by
          rw [hnorm_step_sq]; ring
  have hest2 : ‖Φ xPlus - Φ x‖ ^ 2 ≤
      4 * sb.bound_dPhi ^ 2 * η ^ 2 * ‖v‖ ^ 2 +
        3 * sb.bound_d2Phi ^ 2 * η ^ 4 * ‖gradient f x‖ ^ 4 := by
    let r : E := Φ xPlus - Φ x - (-η • fderiv ℝ Φ x v)
    have hsplit : Φ xPlus - Φ x = (-η • fderiv ℝ Φ x v) + r := (add_sub_cancel _ _).symm
    have hnorm_lin : ‖-η • fderiv ℝ Φ x v‖ ≤ sb.bound_dPhi * η * ‖v‖ := by
      rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
      calc
        η * ‖fderiv ℝ Φ x v‖ ≤ η * (‖fderiv ℝ Φ x‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hη_pos.le
        _ ≤ η * (sb.bound_dPhi * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (sb.norm_fderiv_Phi_le x hx) (norm_nonneg v)) hη_pos.le
        _ = sb.bound_dPhi * η * ‖v‖ := by ring
    have hnorm_sum : ‖Φ xPlus - Φ x‖ ≤ sb.bound_dPhi * η * ‖v‖ + ‖r‖ := by
      rw [hsplit]
      linarith [norm_add_le (-η • fderiv ℝ Φ x v) r, hnorm_lin]
    have hsq_step : (sb.bound_dPhi * η * ‖v‖ + ‖r‖) ^ 2 ≤
        3 * (sb.bound_dPhi * η * ‖v‖) ^ 2 + (3 / 2) * ‖r‖ ^ 2 := by
      nlinarith [sq_nonneg (2 * (sb.bound_dPhi * η * ‖v‖) - ‖r‖)]
    have hr_sq : ‖r‖ ^ 2 ≤
        (sb.bound_d2Phi ^ 2 / 2) * η ^ 4 * (‖gradient f x‖ ^ 4 + ‖v‖ ^ 4) := by
      have hr_le : ‖r‖ ≤ (sb.bound_d2Phi / 2) * η ^ 2 * (‖gradient f x‖ ^ 2 + ‖v‖ ^ 2) := hest1
      have h1 : ‖r‖ ^ 2 ≤ ((sb.bound_d2Phi / 2) * η ^ 2 * (‖gradient f x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg r) hr_le 2
      have h2 : (‖gradient f x‖ ^ 2 + ‖v‖ ^ 2) ^ 2 ≤ 2 * (‖gradient f x‖ ^ 4 + ‖v‖ ^ 4) := by
        nlinarith [sq_nonneg (‖gradient f x‖ ^ 2 - ‖v‖ ^ 2)]
      calc
        ‖r‖ ^ 2 ≤ ((sb.bound_d2Phi / 2) * η ^ 2) ^ 2 * (‖gradient f x‖ ^ 2 + ‖v‖ ^ 2) ^ 2 := by
            nlinarith [h1]
        _ ≤ ((sb.bound_d2Phi / 2) * η ^ 2) ^ 2 * (2 * (‖gradient f x‖ ^ 4 + ‖v‖ ^ 4)) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = (sb.bound_d2Phi ^ 2 / 2) * η ^ 4 * (‖gradient f x‖ ^ 4 + ‖v‖ ^ 4) := by ring
    have hv4_bound : (3 / 4) * sb.bound_d2Phi ^ 2 * η ^ 4 * ‖v‖ ^ 4 ≤
        sb.bound_dPhi ^ 2 * η ^ 2 * ‖v‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hη_small
        (by positivity : 0 ≤ (1 / 4) * η ^ 2 * ‖v‖ ^ 2)
      linarith
    have hnorm_sq_le : ‖Φ xPlus - Φ x‖ ^ 2 ≤ (sb.bound_dPhi * η * ‖v‖ + ‖r‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
    have hnn_g4 : 0 ≤ sb.bound_d2Phi ^ 2 * η ^ 4 * ‖gradient f x‖ ^ 4 :=
      mul_nonneg (by positivity) (pow_nonneg (norm_nonneg (gradient f x)) 4)
    nlinarith [hnorm_sq_le, hsq_step, hr_sq, hv4_bound, hnn_g4]
  have hest3 : |f (Φ xPlus) - f (Φ x)| ≤
      sb.bound_dPhi ^ 3 * sb.beta * η ^ 2 *
        (4 * ‖v‖ ^ 2 + 3 * (sb.bound_d2Phi / sb.bound_dPhi) ^ 2 * η ^ 2 * ‖gradient f x‖ ^ 4) := by
    rw [f_Phi_eq_of_segment_mem hnb hseg, sub_self, abs_zero]
    have hpos1 : 0 ≤ sb.bound_dPhi ^ 3 * sb.beta * η ^ 2 := by
      positivity [sb.bound_dPhi_pos, sb.beta_pos, hη_pos]
    have hpos2 : 0 ≤ 4 * ‖v‖ ^ 2 +
        3 * (sb.bound_d2Phi / sb.bound_dPhi) ^ 2 * η ^ 2 * ‖gradient f x‖ ^ 4 := by
      positivity
    exact mul_nonneg hpos1 hpos2
  exact ⟨hest1, hest2, hest3⟩

/-- Sublevel-set and neighborhood invariance of an orthogonally perturbed gradient step
`x⁺ = x - η • (∇f(x) + v)`: when `0 < η ≤ min (1 / β, 2 / α)` is small enough that `x` and `x⁺`
stay inside `B(Φ(x), ζ) ⊆ Metric.thickening ζ XStar`, the sublevel condition
`f(x) - f(Φ(x)) ≤ (2 * β / α) * η * ‖v‖ ^ 2` is preserved at `x⁺` together with
`x⁺ ∈ Metric.thickening ζ XStar`. -/
theorem stay_near_local_minima
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x v : E} {η : ℝ}
    (hx : x ∈ Metric.thickening ζ XStar)
    (hη_pos : 0 < η)
    (hη_beta : η ≤ 1 / sb.beta)
    (hη_alpha : η ≤ 2 / α)
    (horth : ⟪v, gradient f x⟫ = 0)
    (hsublevel : f x - f (Φ x) ≤ (2 * sb.beta / α) * η * ‖v‖ ^ 2)
    (hstep_rad :
      (2 / α) * (1 + sb.beta * η) * Real.sqrt (sb.beta * η) * ‖v‖ + η * ‖v‖ < ζ) :
    let xPlus := x - η • (gradient f x + v)
    xPlus ∈ Metric.thickening ζ XStar ∧
    f xPlus - f (Φ xPlus) ≤ (2 * sb.beta / α) * η * ‖v‖ ^ 2 := by
  intro xPlus
  have hα_pos : 0 < α := hnb.alpha_pos
  have hbounds := local_pl_and_lipschitz_bounds hnb sb hx
  obtain ⟨hdist_sqrt, _, _, hgrad_dist, _, _⟩ := hbounds
  -- Bound ‖x - Φ x‖ using hsublevel
  have hdist_le : ‖x - Φ x‖ ≤ (2 / α) * Real.sqrt (sb.beta * η) * ‖v‖ := by
    calc
      ‖x - Φ x‖ ≤ Real.sqrt (2 / α) * Real.sqrt (f x - f (Φ x)) := hdist_sqrt
      _ ≤ Real.sqrt (2 / α) * Real.sqrt ((2 * sb.beta / α) * η * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsublevel) (Real.sqrt_nonneg _)
      _ = (2 / α) * Real.sqrt (sb.beta * η) * ‖v‖ := by
          have hβ_pos : 0 < sb.beta := sb.beta_pos
          have hrew : (2 * sb.beta / α) * η * ‖v‖ ^ 2 =
              (2 / α) * ((sb.beta * η) * ‖v‖ ^ 2) := by ring
          rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq (norm_nonneg v)]
          have hsq : Real.sqrt (2 / α) * Real.sqrt (2 / α) = 2 / α :=
            Real.mul_self_sqrt (by positivity)
          calc
            Real.sqrt (2 / α) * (Real.sqrt (2 / α) * (Real.sqrt (sb.beta * η) * ‖v‖))
                = (Real.sqrt (2 / α) * Real.sqrt (2 / α)) * Real.sqrt (sb.beta * η) * ‖v‖ := by ring
            _ = (2 / α) * Real.sqrt (sb.beta * η) * ‖v‖ := by rw [hsq]
  have hx_lt_zeta : ‖x - Φ x‖ < ζ := by
    have hβ_pos : 0 < sb.beta := sb.beta_pos
    have hnonneg_extra : 0 ≤ (2 / α) * (sb.beta * η) * Real.sqrt (sb.beta * η) * ‖v‖ + η * ‖v‖ := by
      positivity
    linarith
  have hxPlus_lt_zeta : ‖xPlus - Φ x‖ < ζ := by
    have hβ_pos : 0 < sb.beta := sb.beta_pos
    have hsplit : xPlus - Φ x = (x - Φ x) - η • gradient f x - η • v := by
      dsimp [xPlus]
      rw [smul_add]
      abel
    have h1 : ‖xPlus - Φ x‖ ≤ ‖x - Φ x‖ + ‖η • gradient f x‖ + ‖η • v‖ := by
      rw [hsplit]
      linarith [norm_sub_le (x - Φ x - η • gradient f x) (η • v),
        norm_sub_le (x - Φ x) (η • gradient f x)]
    have h2 : ‖η • gradient f x‖ ≤ η * (sb.beta * ‖x - Φ x‖) := by
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
      exact mul_le_mul_of_nonneg_left hgrad_dist hη_pos.le
    have h3 : ‖η • v‖ = η * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
    have h4 : (1 + sb.beta * η) * ‖x - Φ x‖ ≤
        (1 + sb.beta * η) * ((2 / α) * Real.sqrt (sb.beta * η) * ‖v‖) :=
      mul_le_mul_of_nonneg_left hdist_le (by positivity)
    linarith
  have hseg : segment ℝ x xPlus ⊆ Metric.thickening ζ XStar :=
    segment_subset_thickening_of_norm_lt (hnb.Phi_mem_xStar x hx) hx_lt_zeta hxPlus_lt_zeta
  have hxPlus_mem : xPlus ∈ Metric.thickening ζ XStar := hseg (right_mem_segment ℝ x xPlus)
  have hPhi_eq : f (Φ xPlus) = f (Φ x) := f_Phi_eq_of_segment_mem hnb hseg
  have hdesc : f xPlus ≤
      f x - (1 / 2) * η * ‖gradient f x‖ ^ 2 + (sb.beta * η ^ 2 / 2) * ‖v‖ ^ 2 :=
    perturbed_descent_step hnb sb hη_pos hη_beta horth hseg
  refine ⟨hxPlus_mem, ?_⟩
  rw [hPhi_eq]
  by_cases hcase : ‖gradient f x‖ ^ 2 ≤ 2 * sb.beta * η * ‖v‖ ^ 2
  · have hpl_x : f x - f (Φ x) ≤ (sb.beta / α) * η * ‖v‖ ^ 2 := by
      have hpl := hnb.local_pl x hx
      have hdiv := mul_le_mul_of_nonneg_left hcase (by positivity : 0 ≤ 1 / (2 * α))
      calc
        f x - f (Φ x) ≤ (1 / (2 * α)) * ‖gradient f x‖ ^ 2 := hpl
        _ ≤ (1 / (2 * α)) * (2 * sb.beta * η * ‖v‖ ^ 2) := hdiv
        _ = (sb.beta / α) * η * ‖v‖ ^ 2 := by
            field_simp [hα_pos.ne']
    have hη_mul : η * α ≤ 2 := (le_div_iff₀ hα_pos).mp hη_alpha
    have hextra : (sb.beta * η ^ 2 / 2) * ‖v‖ ^ 2 ≤ (sb.beta / α) * η * ‖v‖ ^ 2 := by
      have hcoeff : sb.beta * η ^ 2 / 2 ≤ (sb.beta / α) * η := by
        rw [div_le_iff₀ two_pos]
        have hrew : (sb.beta / α) * η * 2 = (sb.beta * η * 2) / α := by ring
        rw [hrew, le_div_iff₀ hα_pos]
        have hmul_le := mul_le_mul_of_nonneg_left hη_mul (mul_pos sb.beta_pos hη_pos).le
        linarith
      exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    have hnn_grad : 0 ≤ (1 / 2) * η * ‖gradient f x‖ ^ 2 := by positivity
    have htwo : 2 * (sb.beta / α * η * ‖v‖ ^ 2) = (2 * sb.beta / α) * η * ‖v‖ ^ 2 := by ring
    linarith
  · push Not at hcase
    have hdrop : (sb.beta * η ^ 2 / 2) * ‖v‖ ^ 2 - (1 / 2) * η * ‖gradient f x‖ ^ 2 ≤ 0 := by
      nlinarith [hη_pos, hcase]
    linarith

/-- One step of unperturbed gradient descent `x⁺ = x - η' • ∇f(x)` with `0 < η' ≤ 1 / β` along a
segment inside `Metric.thickening ζ XStar` contracts the suboptimality gap `f(x) - f(Φ(x))` by the
factor `1 - α * η'`. -/
theorem gradient_descent_pl_step
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x : E} {η' : ℝ}
    (hη'_pos : 0 < η')
    (hη'_le : η' ≤ 1 / sb.beta)
    (hseg : segment ℝ x (x - η' • gradient f x) ⊆ Metric.thickening ζ XStar) :
    let xPlus := x - η' • gradient f x
    f xPlus - f (Φ xPlus) ≤ (1 - α * η') * (f x - f (Φ x)) := by
  intro xPlus
  have hx : x ∈ Metric.thickening ζ XStar := hseg (left_mem_segment ℝ x xPlus)
  have hseg0 : segment ℝ x (x - η' • (gradient f x + 0)) ⊆ Metric.thickening ζ XStar := by
    simpa only [add_zero] using hseg
  have hdesc := perturbed_descent_step hnb sb hη'_pos hη'_le (inner_zero_left _) hseg0
  simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero] at hdesc
  have hPhi_eq : f (Φ xPlus) = f (Φ x) := f_Phi_eq_of_segment_mem hnb hseg
  have hpl : f x - f (Φ x) ≤ (1 / (2 * α)) * ‖gradient f x‖ ^ 2 := hnb.local_pl x hx
  have hgrad_ge : 2 * α * (f x - f (Φ x)) ≤ ‖gradient f x‖ ^ 2 := by
    have h2α : 0 < 2 * α := by positivity [hnb.alpha_pos]
    have hmul := mul_le_mul_of_nonneg_left hpl h2α.le
    calc
      2 * α * (f x - f (Φ x)) ≤ 2 * α * (1 / (2 * α) * ‖gradient f x‖ ^ 2) := hmul
      _ = ‖gradient f x‖ ^ 2 := by field_simp [hnb.alpha_pos.ne']
  have hdrop : α * η' * (f x - f (Φ x)) ≤ (1 / 2) * η' * ‖gradient f x‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hgrad_ge (by positivity : 0 ≤ (1 / 2) * η')
    linarith
  rw [hPhi_eq]
  linarith

private lemma alpha_le_beta_of_gap_pos
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x0 : E} (hx0 : x0 ∈ Metric.thickening ζ XStar)
    (hΔ0_pos : 0 < f x0 - f (Φ x0)) :
    α ≤ sb.beta := by
  obtain ⟨_, _, hdist_grad, hgrad_dist, hsqrt_grad, _⟩ := local_pl_and_lipschitz_bounds hnb sb hx0
  have hgrad_pos : 0 < ‖gradient f x0‖ := by
    have hsqrt_pos : 0 < Real.sqrt (f x0 - f (Φ x0)) := Real.sqrt_pos.mpr hΔ0_pos
    by_contra hg0
    have hgn : ‖gradient f x0‖ = 0 := le_antisymm (not_lt.mp hg0) (norm_nonneg _)
    rw [hgn, mul_zero] at hsqrt_grad
    linarith
  have hchain : ‖gradient f x0‖ ≤ (sb.beta / α) * ‖gradient f x0‖ := by
    have hmul := mul_le_mul_of_nonneg_left hdist_grad sb.beta_pos.le
    calc
      ‖gradient f x0‖ ≤ sb.beta * ‖x0 - Φ x0‖ := hgrad_dist
      _ ≤ sb.beta * ((1 / α) * ‖gradient f x0‖) := hmul
      _ = (sb.beta / α) * ‖gradient f x0‖ := by ring
  have h1 : 1 ≤ sb.beta / α := le_of_mul_le_mul_right (by simpa using hchain) hgrad_pos
  exact (one_le_div hnb.alpha_pos).mp h1

private lemma pl_gd_iter_invariant
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x0 : E} {η' : ℝ}
    (hx0 : x0 ∈ Metric.thickening ζ XStar)
    (hη'_pos : 0 < η') (hη'_le : η' ≤ 1 / sb.beta)
    (hq_nn : 0 ≤ 1 - α * η')
    (hsum_bound : ∀ k : ℕ,
      ‖x0 - Φ x0‖ +
        (∑ j ∈ Finset.range k, (Real.sqrt (1 - α * η')) ^ j) *
          (η' * Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0))) < ζ) :
    let gdIter : ℕ → E := fun k ↦ (fun z ↦ z - η' • gradient f z)^[k] x0
    let r : ℝ := Real.sqrt (1 - α * η')
    let Cstep : ℝ := η' * Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0))
    ∀ k : ℕ,
      gdIter k ∈ Metric.thickening ζ XStar ∧
      f (gdIter k) - f (Φ (gdIter k)) ≤ (1 - α * η') ^ k * (f x0 - f (Φ x0)) ∧
      f (Φ (gdIter k)) = f (Φ x0) ∧
      ‖gdIter k - Φ x0‖ ≤ ‖x0 - Φ x0‖ + (∑ j ∈ Finset.range k, r ^ j) * Cstep := by
  intro gdIter r Cstep k
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 1 - α * η' := Real.sq_sqrt hq_nn
  induction k with
  | zero =>
    have h0 : gdIter 0 = x0 := rfl
    rw [h0, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero]
    exact ⟨hx0, le_rfl, rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨hmem_k, hgap_k, hPhi_k, hdist_k⟩ := ih
    have hstep_eq : gdIter (k + 1) = gdIter k - η' • gradient f (gdIter k) :=
      Function.iterate_succ_apply' (fun z ↦ z - η' • gradient f z) k x0
    have hb6_k := (local_pl_and_lipschitz_bounds hnb sb hmem_k).2.2.2.2.2
    have hsqrt_k : Real.sqrt (f (gdIter k) - f (Φ (gdIter k))) ≤
        r ^ k * Real.sqrt (f x0 - f (Φ x0)) := by
      calc
        Real.sqrt (f (gdIter k) - f (Φ (gdIter k)))
            ≤ Real.sqrt ((1 - α * η') ^ k * (f x0 - f (Φ x0))) := Real.sqrt_le_sqrt hgap_k
        _ = Real.sqrt ((1 - α * η') ^ k) * Real.sqrt (f x0 - f (Φ x0)) :=
            Real.sqrt_mul (pow_nonneg hq_nn k) _
        _ = r ^ k * Real.sqrt (f x0 - f (Φ x0)) := by
            congr 1
            rw [← hr_sq, ← pow_mul, mul_comm 2 k, pow_mul, Real.sqrt_sq (pow_nonneg hr_nn k)]
    have hstep_norm : ‖η' • gradient f (gdIter k)‖ ≤ r ^ k * Cstep := by
      rw [norm_smul, Real.norm_of_nonneg hη'_pos.le]
      calc
        η' * ‖gradient f (gdIter k)‖
            ≤ η' * (Real.sqrt (2 * sb.beta ^ 2 / α) *
                Real.sqrt (f (gdIter k) - f (Φ (gdIter k)))) :=
              mul_le_mul_of_nonneg_left hb6_k hη'_pos.le
        _ ≤ η' * (Real.sqrt (2 * sb.beta ^ 2 / α) * (r ^ k * Real.sqrt (f x0 - f (Φ x0)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsqrt_k (Real.sqrt_nonneg _)) hη'_pos.le
        _ = r ^ k * Cstep := by dsimp [Cstep]; ring
    have hdist_succ :
        ‖gdIter (k + 1) - Φ x0‖ ≤
          ‖x0 - Φ x0‖ + (∑ j ∈ Finset.range (k + 1), r ^ j) * Cstep := by
      have hsub_eq :
          gdIter (k + 1) - Φ x0 = (gdIter k - Φ x0) - η' • gradient f (gdIter k) := by
        rw [hstep_eq]; abel
      calc
        ‖gdIter (k + 1) - Φ x0‖
            ≤ ‖gdIter k - Φ x0‖ + ‖η' • gradient f (gdIter k)‖ := by
              rw [hsub_eq]; exact norm_sub_le _ _
        _ ≤ (‖x0 - Φ x0‖ + (∑ j ∈ Finset.range k, r ^ j) * Cstep) + r ^ k * Cstep :=
              add_le_add hdist_k hstep_norm
        _ = ‖x0 - Φ x0‖ + (∑ j ∈ Finset.range (k + 1), r ^ j) * Cstep := by
              rw [Finset.sum_range_succ]; ring
    have hk_lt_zeta : ‖gdIter k - Φ x0‖ < ζ := hdist_k.trans_lt (hsum_bound k)
    have hk1_lt_zeta : ‖gdIter (k + 1) - Φ x0‖ < ζ := hdist_succ.trans_lt (hsum_bound (k + 1))
    have hseg_k : segment ℝ (gdIter k) (gdIter (k + 1)) ⊆ Metric.thickening ζ XStar :=
      segment_subset_thickening_of_norm_lt (hnb.Phi_mem_xStar x0 hx0) hk_lt_zeta hk1_lt_zeta
    have hseg_k' : segment ℝ (gdIter k) (gdIter k - η' • gradient f (gdIter k)) ⊆
        Metric.thickening ζ XStar := by rwa [← hstep_eq]
    have hmem_succ : gdIter (k + 1) ∈ Metric.thickening ζ XStar :=
      hseg_k (right_mem_segment ℝ _ _)
    have hPhi_succ : f (Φ (gdIter (k + 1))) = f (Φ x0) :=
      (f_Phi_eq_of_segment_mem hnb hseg_k).trans hPhi_k
    have hpl_step :
        f (gdIter (k + 1)) - f (Φ (gdIter (k + 1))) ≤
          (1 - α * η') * (f (gdIter k) - f (Φ (gdIter k))) := by
      simpa only [hstep_eq] using gradient_descent_pl_step hnb sb hη'_pos hη'_le hseg_k'
    have hgap_succ :
        f (gdIter (k + 1)) - f (Φ (gdIter (k + 1))) ≤
          (1 - α * η') ^ (k + 1) * (f x0 - f (Φ x0)) := by
      calc
        f (gdIter (k + 1)) - f (Φ (gdIter (k + 1)))
            ≤ (1 - α * η') * (f (gdIter k) - f (Φ (gdIter k))) := hpl_step
        _ ≤ (1 - α * η') * ((1 - α * η') ^ k * (f x0 - f (Φ x0))) :=
            mul_le_mul_of_nonneg_left hgap_k hq_nn
        _ = (1 - α * η') ^ (k + 1) * (f x0 - f (Φ x0)) := by rw [pow_succ']; ring
    exact ⟨hmem_succ, hgap_succ, hPhi_succ, hdist_succ⟩

/-- Linear convergence of unperturbed gradient descent `x_{k+1} = x_k - η' • ∇f(x_k)` under the
local Polyak--Łojasiewicz inequality: when `0 < η' ≤ 1 / β` and `x₀` starts sufficiently close to
`Φ(x₀)` so that the telescope radius stays below `ζ`, every iterate `x_k` remains inside
`Metric.thickening ζ XStar`, satisfies geometric suboptimality decay
`f(x_k) - f(Φ(x_k)) ≤ (1 - α * η') ^ k * (f(x₀) - f(Φ(x₀)))`, and reaches `‖∇f(x_{T₀})‖ ≤ eps0`
within `T₀ = O((1 / (α * η')) * log(1 / eps0))` steps. -/
theorem gradient_descent_pl_convergence
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x0 : E} {η' eps0 : ℝ}
    (hx0 : x0 ∈ Metric.thickening ζ XStar)
    (hη'_pos : 0 < η')
    (hη'_le : η' ≤ 1 / sb.beta)
    (heps0_pos : 0 < eps0)
    (hrad :
      ‖x0 - Φ x0‖ +
        (2 * sb.beta / (α * η')) * η' * Real.sqrt (2 / α) * Real.sqrt (f x0 - f (Φ x0)) < ζ) :
    let gdIter : ℕ → E := fun k ↦ (fun z ↦ z - η' • gradient f z)^[k] x0
    (∀ k : ℕ, gdIter k ∈ Metric.thickening ζ XStar ∧
      f (gdIter k) - f (Φ (gdIter k)) ≤ (1 - α * η') ^ k * (f x0 - f (Φ x0))) ∧
    ∃ T0 : ℕ,
      (T0 : ℝ) ≤
        max 0 ((2 / (α * η')) *
          Real.log (Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0)) / eps0)) + 1 ∧
      ‖gradient f (gdIter T0)‖ ≤ eps0 := by
  intro gdIter
  have hα_pos : 0 < α := hnb.alpha_pos
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  have hΔ0_nn : 0 ≤ f x0 - f (Φ x0) := sub_nonneg.mpr (f_Phi_le_f_of_mem hnb hx0)
  rcases eq_or_lt_of_le hΔ0_nn with hΔ0_zero | hΔ0_pos
  · have hgrad0 : gradient f x0 = 0 := by
      have hb6 := (local_pl_and_lipschitz_bounds hnb sb hx0).2.2.2.2.2
      rw [← hΔ0_zero, Real.sqrt_zero, mul_zero] at hb6
      exact norm_le_zero_iff.mp hb6
    have hiter_const : ∀ k : ℕ, gdIter k = x0 := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hstep : gdIter (k + 1) = gdIter k - η' • gradient f (gdIter k) :=
          Function.iterate_succ_apply' (fun z ↦ z - η' • gradient f z) k x0
        rw [hstep, ih, hgrad0, smul_zero, sub_zero]
    refine ⟨fun k ↦ ?_, 0, ?_, ?_⟩
    · rw [hiter_const k, ← hΔ0_zero, mul_zero]
      exact ⟨hx0, le_rfl⟩
    · simp only [Nat.cast_zero]
      linarith [le_max_left (0 : ℝ)
        ((2 / (α * η')) *
          Real.log (Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0)) / eps0))]
    · rw [hiter_const 0, hgrad0, norm_zero]
      exact heps0_pos.le
  · have hα_le_β : α ≤ sb.beta := alpha_le_beta_of_gap_pos hnb sb hx0 hΔ0_pos
    have hαη_pos : 0 < α * η' := mul_pos hα_pos hη'_pos
    have hαη_le_one : α * η' ≤ 1 := by
      have h1 : sb.beta * η' ≤ 1 := (le_div_iff₀' hβ_pos).mp hη'_le
      nlinarith
    have hq_nn : 0 ≤ 1 - α * η' := sub_nonneg.mpr hαη_le_one
    let r : ℝ := Real.sqrt (1 - α * η')
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = 1 - α * η' := Real.sq_sqrt hq_nn
    have hr_lt_one : r < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hq_nn (by linarith)
    have hone_sub_r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
    have hinv_one_sub_r : 1 / (1 - r) ≤ 2 / (α * η') := by
      rw [div_le_div_iff₀ hone_sub_r_pos hαη_pos]
      nlinarith [hr_sq, hr_lt_one]
    let Cstep : ℝ := η' * Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0))
    have hCstep_nn : 0 ≤ Cstep := by positivity
    have hCstep_eq : (2 / (α * η')) * Cstep =
        (2 * sb.beta / (α * η')) * η' * Real.sqrt (2 / α) * Real.sqrt (f x0 - f (Φ x0)) := by
      dsimp [Cstep]
      have h1 : 2 * sb.beta ^ 2 / α = sb.beta ^ 2 * (2 / α) := by ring
      rw [h1, Real.sqrt_mul (sq_nonneg sb.beta), Real.sqrt_sq sb.beta_pos.le]
      ring
    have hsum_bound : ∀ k : ℕ,
        ‖x0 - Φ x0‖ + (∑ j ∈ Finset.range k, r ^ j) * Cstep < ζ := fun k ↦ by
      have hgeom_mul : (∑ j ∈ Finset.range k, r ^ j) * (1 - r) ≤ 1 := by
        have h1 : (∑ j ∈ Finset.range k, r ^ j) * (r - 1) = r ^ k - 1 := geom_sum_mul r k
        linarith [pow_nonneg hr_nn k]
      have hgeom : ∑ j ∈ Finset.range k, r ^ j ≤ 1 / (1 - r) :=
        (le_div_iff₀ hone_sub_r_pos).mpr hgeom_mul
      have hle_total : (∑ j ∈ Finset.range k, r ^ j) * Cstep ≤ (2 / (α * η')) * Cstep :=
        mul_le_mul_of_nonneg_right (hgeom.trans hinv_one_sub_r) hCstep_nn
      linarith [hCstep_eq]
    have hind := pl_gd_iter_invariant hnb sb hx0 hη'_pos hη'_le hq_nn hsum_bound
    refine ⟨fun k ↦ ⟨(hind k).1, (hind k).2.1⟩, ?_⟩
    let M0 : ℝ := Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0))
    have hM0_pos : 0 < M0 :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hΔ0_pos)
    let targetBound : ℝ := max 0 ((2 / (α * η')) * Real.log (M0 / eps0))
    let T0 : ℕ := ⌈targetBound⌉₊
    refine ⟨T0, (Nat.ceil_lt_add_one (le_max_left 0 _)).le, ?_⟩
    have hb6_T0 := (local_pl_and_lipschitz_bounds hnb sb (hind T0).1).2.2.2.2.2
    have hsqrt_T0 : Real.sqrt (f (gdIter T0) - f (Φ (gdIter T0))) ≤
        r ^ T0 * Real.sqrt (f x0 - f (Φ x0)) := by
      calc
        Real.sqrt (f (gdIter T0) - f (Φ (gdIter T0)))
            ≤ Real.sqrt ((1 - α * η') ^ T0 * (f x0 - f (Φ x0))) := Real.sqrt_le_sqrt (hind T0).2.1
        _ = Real.sqrt ((1 - α * η') ^ T0) * Real.sqrt (f x0 - f (Φ x0)) :=
            Real.sqrt_mul (pow_nonneg hq_nn T0) _
        _ = r ^ T0 * Real.sqrt (f x0 - f (Φ x0)) := by
            congr 1
            rw [← hr_sq, ← pow_mul, mul_comm 2 T0, pow_mul, Real.sqrt_sq (pow_nonneg hr_nn T0)]
    have hgrad_le_M0 : ‖gradient f (gdIter T0)‖ ≤ r ^ T0 * M0 := by
      calc
        ‖gradient f (gdIter T0)‖
            ≤ Real.sqrt (2 * sb.beta ^ 2 / α) *
                Real.sqrt (f (gdIter T0) - f (Φ (gdIter T0))) := hb6_T0
        _ ≤ Real.sqrt (2 * sb.beta ^ 2 / α) * (r ^ T0 * Real.sqrt (f x0 - f (Φ x0))) :=
            mul_le_mul_of_nonneg_left hsqrt_T0 (Real.sqrt_nonneg _)
        _ = r ^ T0 * M0 := by dsimp [M0]; ring
    have hr_le_exp : r ≤ Real.exp (-(α * η' / 2)) := by
      have hexp_sq : (Real.exp (-(α * η' / 2))) ^ 2 = Real.exp (-(α * η')) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h1_sub_le : 1 - α * η' ≤ Real.exp (-(α * η')) := by
        linarith [Real.add_one_le_exp (-(α * η'))]
      calc
        r ≤ Real.sqrt (Real.exp (-(α * η'))) := Real.sqrt_le_sqrt h1_sub_le
        _ = Real.exp (-(α * η' / 2)) := by rw [← hexp_sq, Real.sqrt_sq (Real.exp_pos _).le]
    have hr_pow_le : r ^ T0 ≤ Real.exp (-(α * η' / 2) * (T0 : ℝ)) := by
      calc
        r ^ T0 ≤ (Real.exp (-(α * η' / 2))) ^ T0 := pow_le_pow_left₀ hr_nn hr_le_exp T0
        _ = Real.exp ((T0 : ℝ) * (-(α * η' / 2))) := (Real.exp_nat_mul _ T0).symm
        _ = Real.exp (-(α * η' / 2) * (T0 : ℝ)) := by ring_nf
    have hT0_ge : (2 / (α * η')) * Real.log (M0 / eps0) ≤ (T0 : ℝ) :=
      (le_max_right 0 _).trans (Nat.le_ceil targetBound)
    have hexp_arg : -(α * η' / 2) * (T0 : ℝ) ≤ -Real.log (M0 / eps0) := by
      have hmul := mul_le_mul_of_nonneg_left hT0_ge (by positivity : 0 ≤ α * η' / 2)
      have hcancel : (α * η' / 2) * ((2 / (α * η')) * Real.log (M0 / eps0)) =
          Real.log (M0 / eps0) := by field_simp [hαη_pos.ne']
      linarith
    have hexp_le_ratio : Real.exp (-(α * η' / 2) * (T0 : ℝ)) ≤ eps0 / M0 := by
      calc
        Real.exp (-(α * η' / 2) * (T0 : ℝ))
            ≤ Real.exp (-Real.log (M0 / eps0)) := Real.exp_le_exp.mpr hexp_arg
        _ = (Real.exp (Real.log (M0 / eps0)))⁻¹ := Real.exp_neg _
        _ = (M0 / eps0)⁻¹ := by rw [Real.exp_log (div_pos hM0_pos heps0_pos)]
        _ = eps0 / M0 := inv_div M0 eps0
    calc
      ‖gradient f (gdIter T0)‖ ≤ r ^ T0 * M0 := hgrad_le_M0
      _ ≤ (eps0 / M0) * M0 :=
          mul_le_mul_of_nonneg_right (hr_pow_le.trans hexp_le_ratio) hM0_pos.le
      _ = eps0 := div_mul_cancel₀ eps0 hM0_pos.ne'

/-- Uniqueness of negative gradient-flow limits starting in `Metric.thickening ζ XStar`: any
negative gradient trajectory starting at `x ∈ Metric.thickening ζ XStar` coincides with the
reference trajectory from `hnb.gradientFlow_in_neighborhood` for all `t ≥ 0`, so its limit must
equal `Φ(x)`. -/
theorem eq_Phi_of_isGradientFlowLimit
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    {x xStar : E} (hx : x ∈ Metric.thickening ζ XStar)
    (hlim : IsGradientFlowLimit f x xStar) :
    xStar = Φ x := by
  obtain ⟨γ₁, hγ₁0, hγ₁d, hγ₁lim⟩ := hlim
  obtain ⟨γ₂, hγ₂0, hγ₂d, hγ₂mem, hγ₂lim⟩ := hnb.gradientFlow_in_neighborhood x hx
  let U : Set E := Metric.thickening ζ XStar
  have hloc : LocallyLipschitzOn U (fun y ↦ -gradient f y) := by
    intro y hy
    have hc4 : ContDiffAt ℝ 4 f y :=
      hnb.contDiffOn_f.contDiffAt (Metric.isOpen_thickening.mem_nhds hy)
    have hc1 : ContDiffAt ℝ 1 (fun z ↦ -gradient f z) y :=
      (hc4.gradient_right (m := 1) (by norm_num)).neg
    obtain ⟨K, V, hV, hLip⟩ := hc1.exists_lipschitzOnWith
    exact ⟨K, V, nhdsWithin_le_nhds hV, hLip⟩
  have heq_of_mem : ∀ {S : ℝ}, 0 ≤ S → (∀ t ∈ Icc 0 S, γ₁ t ∈ U) →
      ∀ t ∈ Icc 0 S, γ₁ t = γ₂ t := by
    intro S _ hm₁ t ht
    have hcont₁ : ContinuousOn γ₁ (Icc 0 S) :=
      fun u hu ↦ (hγ₁d u hu.1).continuousAt.continuousWithinAt
    have hcont₂ : ContinuousOn γ₂ (Icc 0 S) :=
      fun u hu ↦ (hγ₂d u hu.1).continuousAt.continuousWithinAt
    let Kset : Set E := γ₁ '' Icc 0 S ∪ γ₂ '' Icc 0 S
    have hK_compact : IsCompact Kset :=
      (isCompact_Icc.image_of_continuousOn hcont₁).union
        (isCompact_Icc.image_of_continuousOn hcont₂)
    have hK_sub : Kset ⊆ U := by
      rintro z (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact hm₁ u hu
      · exact hγ₂mem u hu.1
    obtain ⟨K, hLipK⟩ := (hloc.mono hK_sub).exists_lipschitzOnWith_of_compact hK_compact
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ y ↦ -gradient f y) (s := fun _ ↦ Kset)
      (fun _ _ ↦ hLipK) hcont₁ (fun u hu ↦ (hγ₁d u hu.1).hasDerivWithinAt)
      (fun u hu ↦ Or.inl ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩)
      hcont₂ (fun u hu ↦ (hγ₂d u hu.1).hasDerivWithinAt)
      (fun u hu ↦ Or.inr ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩)
      (hγ₁0.trans hγ₂0.symm) ht
  have hm₁_all : ∀ T ≥ (0 : ℝ), γ₁ T ∈ U := by
    intro T hT
    by_contra hnot
    let B : Set ℝ := Icc 0 T ∩ γ₁ ⁻¹' Uᶜ
    have hB_ne : B.Nonempty := ⟨T, ⟨hT, le_rfl⟩, hnot⟩
    have hB_bdd : BddBelow B := ⟨0, fun t ht ↦ ht.1.1⟩
    have hcont₁ : ContinuousOn γ₁ (Icc 0 T) :=
      fun u hu ↦ (hγ₁d u hu.1).continuousAt.continuousWithinAt
    have hB_closed : IsClosed B :=
      hcont₁.preimage_isClosed_of_isClosed isClosed_Icc Metric.isOpen_thickening.isClosed_compl
    let t₀ : ℝ := sInf B
    have ht₀_mem : t₀ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦
      ht₀_mem.2 (by simpa [← h0, hγ₁0] using hx)
    have heq_lt : ∀ s ∈ Iio t₀, 0 ≤ s → γ₁ s = γ₂ s := by
      intro s hs hs0
      refine heq_of_mem hs0 (fun u hu ↦ ?_) s ⟨hs0, le_rfl⟩
      by_contra hu_not
      have hle : t₀ ≤ u :=
        csInf_le hB_bdd ⟨⟨hu.1, hu.2.trans ( hs.le.trans ht₀_mem.1.2 )⟩, hu_not⟩
      exact not_lt_of_ge hle (hu.2.trans_lt hs)
    have hev : γ₁ =ᶠ[𝓝[<] t₀] γ₂ := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs
      exact heq_lt s hs.2 hs.1.le
    have hlim₁ : Tendsto γ₁ (𝓝[<] t₀) (𝓝 (γ₁ t₀)) :=
      (hγ₁d t₀ ht₀_mem.1.1).continuousAt.mono_left nhdsWithin_le_nhds
    have hlim₂ : Tendsto γ₂ (𝓝[<] t₀) (𝓝 (γ₂ t₀)) :=
      (hγ₂d t₀ ht₀_mem.1.1).continuousAt.mono_left nhdsWithin_le_nhds
    have heq_t₀ : γ₁ t₀ = γ₂ t₀ := tendsto_nhds_unique (hlim₁.congr' hev) hlim₂
    exact ht₀_mem.2 (heq_t₀ ▸ hγ₂mem t₀ ht₀_mem.1.1)
  have heq_Ici : EqOn γ₁ γ₂ (Ici (0 : ℝ)) := fun t ht ↦
    heq_of_mem ht (fun u hu ↦ hm₁_all u hu.1) t ⟨ht, le_rfl⟩
  exact tendsto_nhds_unique hγ₁lim (hγ₂lim.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (heq_Ici ht).symm))

/-- Within `Metric.thickening ζ XStar`, `xStar` is a negative gradient-flow limit point of `f`
starting at `x` if and only if `xStar = Φ(x)`. -/
theorem isGradientFlowLimit_iff_eq_Phi
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    {x xStar : E} (hx : x ∈ Metric.thickening ζ XStar) :
    IsGradientFlowLimit f x xStar ↔ xStar = Φ x :=
  ⟨eq_Phi_of_isGradientFlowLimit hnb hx, fun h ↦ h ▸ hnb.isGradientFlowLimit hx⟩

/-- Every point `xStar ∈ XStar` is a genuine local minimum of `f`: on `Metric.ball xStar ζ`,
`f ∘ Φ` is constant with value `f(xStar)` while `f(Φ(y)) ≤ f(y)`. -/
theorem isLocalMin_of_mem_xStar
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    {xStar : E} (hxStar : xStar ∈ XStar) :
    IsLocalMin f xStar := by
  filter_upwards [Metric.ball_mem_nhds xStar hnb.zeta_pos] with y hy
  have hball_sub : Metric.ball xStar ζ ⊆ Metric.thickening ζ XStar :=
    fun z hz ↦ Metric.mem_thickening_iff.mpr ⟨xStar, hxStar, hz⟩
  have hseg : segment ℝ xStar y ⊆ Metric.thickening ζ XStar :=
    ((convex_ball xStar ζ).segment_subset (Metric.mem_ball_self hnb.zeta_pos) hy).trans hball_sub
  have hPhi_eq : f (Φ y) = f xStar := by
    rw [f_Phi_eq_of_segment_mem hnb hseg, hnb.Phi_eq_self_of_mem xStar hxStar]
  exact hPhi_eq ▸ f_Phi_le_f_of_mem hnb (hball_sub hy)

end AuxiliaryGeometry

end Papers.arxiv_2305_15659
