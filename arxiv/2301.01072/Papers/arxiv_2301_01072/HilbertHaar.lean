module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01072.Assumptions
public import Papers.arxiv_2301_01072.HilbertHaarBasic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.LevelSet

/-!
# Hilbert–Haar Existence Theorem for Strictly Convex Splitting Functionals on Balls

Massari–Miranda / Hilbert–Haar existence, uniqueness, maximum principle, uniform Lipschitz bound,
zero-trace Dirichlet boundary condition, and local minimality on a Euclidean ball
$D = B_R(x_0) \subset \mathbb{R}^n$ ($n \ge 1$) for strictly convex $C^2$ splitting functionals
with $C^2$ boundary data $\varphi : \mathbb{R}^n \to \mathbb{R}$.

## Main declarations

* `Papers.arxiv_2301_01072.bounded_slope_condition_ball`: re-exported from `HilbertHaarBasic`.
* `Papers.arxiv_2301_01072.exists_hilbertHaar_minimizer_ball`: full Hilbert–Haar existence,
  Lipschitz bound, maximum principle, $W^{1,p}_0$ boundary trace, local minimality, and energy
  comparison on a Euclidean ball.

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 3 (`\label{regular}`, `\cite{MM:1984_1}`): `bounded_slope_condition_ball`,
    `exists_hilbertHaar_minimizer_ball`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_01072

/-! ### Affine barriers and boundary Lipschitz estimate -/

section AffineBarrier

private lemma isFiniteMeasure_restrict_ball {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    IsFiniteMeasure (volume.restrict (Metric.ball x₀ R)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

private lemma gradient_eq_toDual_symm_fderiv {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient f x = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f x) :=
  rfl

private lemma gradient_affine {n : ℕ} (c : ℝ) (p x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ c + ⟪p, z⟫_ℝ) x = p := by
  have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ c + ⟪p, z⟫_ℝ) (innerSL ℝ p) x := by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ c + ⟪p, z⟫_ℝ)
        (0 + innerSL ℝ p) x :=
      (hasFDerivAt_const c x).add (innerSL ℝ p).hasFDerivAt
    simpa using h1
  rw [hfd.hasGradientAt.gradient]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective (by
    ext y
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply])

private lemma lipschitzOnWith_affine {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (c : ℝ)
    {p : EuclideanSpace ℝ (Fin n)} (hp : ‖p‖ ≤ L) (s : Set (EuclideanSpace ℝ (Fin n))) :
    LipschitzOnWith L.toNNReal (fun z : EuclideanSpace ℝ (Fin n) ↦ c + ⟪p, z⟫_ℝ) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL]
  have hsub : c + ⟪p, x⟫_ℝ - (c + ⟪p, y⟫_ℝ) = ⟪p, x - y⟫_ℝ := by
    rw [inner_sub_right]; ring
  rw [hsub]
  calc
    |⟪p, x - y⟫_ℝ| ≤ ‖p‖ * ‖x - y‖ := abs_real_inner_le_norm p (x - y)
    _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)

private lemma lipschitzOnWith_max {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {s : Set (EuclideanSpace ℝ (Fin n))} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LipschitzOnWith L.toNNReal u s) (hv : LipschitzOnWith L.toNNReal v s) :
    LipschitzOnWith L.toNNReal (fun x ↦ max (u x) (v x)) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have h1 := hu.dist_le_mul x hx y hy
  have h2 := hv.dist_le_mul x hx y hy
  rw [Real.dist_eq, Real.coe_toNNReal _ hL] at h1 h2 ⊢
  rw [abs_le]
  constructor
  · have hmy : max (u y) (v y) ≤ max (u x) (v x) + L * dist x y :=
      max_le (by linarith [le_max_left (u x) (v x), (abs_le.mp h1).1])
        (by linarith [le_max_right (u x) (v x), (abs_le.mp h2).1])
    linarith
  · have hmx : max (u x) (v x) ≤ max (u y) (v y) + L * dist x y :=
      max_le (by linarith [le_max_left (u y) (v y), (abs_le.mp h1).2])
        (by linarith [le_max_right (u y) (v y), (abs_le.mp h2).2])
    linarith

private lemma lipschitzOnWith_min {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {s : Set (EuclideanSpace ℝ (Fin n))} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LipschitzOnWith L.toNNReal u s) (hv : LipschitzOnWith L.toNNReal v s) :
    LipschitzOnWith L.toNNReal (fun x ↦ min (u x) (v x)) s := by
  have hneg : LipschitzOnWith L.toNNReal (fun x ↦ max (-u x) (-v x)) s :=
    lipschitzOnWith_max hL hu.neg hv.neg
  have hEq : (fun x ↦ min (u x) (v x)) = fun x ↦ -max (-u x) (-v x) := by
    ext x; rw [max_neg_neg, neg_neg]
  rw [hEq]
  exact hneg.neg

private lemma energy_le_of_eq_or_affine {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_c1 : ContDiff ℝ 1 g) (hg_conv : ConvexOn ℝ univ g)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hL : 0 ≤ L) {w v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_lip : LipschitzOnWith L.toNNReal w (Metric.closedBall x₀ R))
    (hv_lip : LipschitzOnWith L.toNNReal v (Metric.closedBall x₀ R))
    (hbdry : ∀ x ∈ Metric.sphere x₀ R, v x = w x)
    (c : ℝ) {p : EuclideanSpace ℝ (Fin n)} (hp : ‖p‖ ≤ L)
    (hchoice : ∀ x ∈ Metric.ball x₀ R, v x = w x ∨ v x = c + ⟪p, x⟫_ℝ) :
    (∫ x in Metric.ball x₀ R, g (gradient v x)) ≤
      ∫ x in Metric.ball x₀ R, g (gradient w x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let D : Opens E := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  let Ds : Set E := D
  have hfin : IsFiniteMeasure (volume.restrict Ds) := isFiniteMeasure_restrict_ball x₀ R
  let π : E → ℝ := fun x ↦ c + ⟪p, x⟫_ℝ
  have hπ_lip : LipschitzOnWith L.toNNReal π (Metric.closedBall x₀ R) :=
    lipschitzOnWith_affine hL c hp (Metric.closedBall x₀ R)
  obtain ⟨uv, huv_val, huv_grad, huv_norm⟩ := exists_w1p_of_lipschitzOn_closedBall hR 1 hL hv_lip
  obtain ⟨uw, huw_val, huw_grad, huw_norm⟩ := exists_w1p_of_lipschitzOn_closedBall hR 1 hL hw_lip
  obtain ⟨uπ, huπ_val, huπ_grad, _⟩ := exists_w1p_of_lipschitzOn_closedBall hR 1 hL hπ_lip
  have hsub_lip : LipschitzOnWith (2 * L).toNNReal (fun x ↦ v x - w x)
      (Metric.closedBall x₀ R) := by
    refine (hv_lip.sub hw_lip).weaken ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hL,
      Real.coe_toNNReal _ (by linarith)]
    linarith
  have hval_sub : W1p.value (uv - uw) =ᵐ[volume.restrict Ds] fun x ↦ v x - w x := by
    have hlin : W1p.value (uv - uw) = W1p.value uv - W1p.value uw := by
      simp only [← W1p.valueL_apply, map_sub]
    rw [hlin]
    filter_upwards [Lp.coeFn_sub (W1p.value uv) (W1p.value uw), huv_val, huw_val] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hmem0 : uv - uw ∈ w1p0Submodule volume D 1 :=
    mem_w1p0Submodule_of_lipschitzOn_sphere_eq_zero hR ENNReal.one_ne_top (by linarith) hsub_lip
      (fun x hx ↦ sub_eq_zero.mpr (hbdry x hx)) hval_sub
  have hint_zero : ∫ x in Ds, ⟪gradient g p, W1p.gradient uv x - W1p.gradient uw x⟫_ℝ = 0 := by
    have h0 := W1p0.setIntegral_inner_gradient_eq_zero (mu := volume) (Omega := D) (p := 1)
      Metric.isBounded_ball ⟨uv - uw, hmem0⟩ (gradient g p)
    have hgrad_sub : W1p.gradient (uv - uw) =ᵐ[volume.restrict Ds]
        fun x ↦ W1p.gradient uv x - W1p.gradient uw x := by
      have hlin : W1p.gradient (uv - uw) = W1p.gradient uv - W1p.gradient uw := by
        simp only [← W1p.gradientL_apply, map_sub]
      rw [hlin]
      exact Lp.coeFn_sub (W1p.gradient uv) (W1p.gradient uw)
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_sub] with x hx
    rw [hx, real_inner_comm]
  have heq_w := W1p.gradient_ae_eq_on_eq ENNReal.one_ne_top uv uw
  have heq_π := W1p.gradient_ae_eq_on_eq ENNReal.one_ne_top uv uπ
  have hpt : ∀ᵐ x ∂volume.restrict Ds,
      g (W1p.gradient uv x) ≤
        g (W1p.gradient uw x) + ⟪gradient g p, W1p.gradient uv x - W1p.gradient uw x⟫_ℝ := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, huv_val, huw_val, huπ_val,
      huπ_grad, heq_w, heq_π] with x hxD hvv hvw hvπ hgπ hgw hgπ_eq
    rcases hchoice x hxD with h1 | h2
    · have hge : W1p.gradient uv x = W1p.gradient uw x := hgw (by rw [hvv, hvw, h1])
      rw [hge, sub_self, inner_zero_right, add_zero]
    · have hge : W1p.gradient uv x = p := by
        rw [hgπ_eq (by rw [hvv, hvπ, h2]), hgπ, gradient_affine]
      rw [hge]
      have hconv := convex_subgradient_le hg_c1 hg_conv p (W1p.gradient uw x)
      have hneg : ⟪gradient g p, p - W1p.gradient uw x⟫_ℝ =
          -⟪gradient g p, W1p.gradient uw x - p⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      linarith
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : E) L).exists_bound_of_continuousOn
    hg_c1.continuous.continuousOn
  have hint_uv : Integrable (fun x ↦ g (W1p.gradient uv x)) (volume.restrict Ds) := by
    refine (integrable_const (max Mg 0)).mono'
      (hg_c1.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.gradient uv))) ?_
    filter_upwards [huv_norm] with x hx
    exact (hMg _ (by simpa [Metric.mem_closedBall,
      dist_zero_right] using hx)).trans (le_max_left _ _)
  have hint_uw : Integrable (fun x ↦ g (W1p.gradient uw x)) (volume.restrict Ds) := by
    refine (integrable_const (max Mg 0)).mono'
      (hg_c1.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.gradient uw))) ?_
    filter_upwards [huw_norm] with x hx
    exact (hMg _ (by simpa [Metric.mem_closedBall,
      dist_zero_right] using hx)).trans (le_max_left _ _)
  have hint_lin : Integrable (fun x ↦ ⟪gradient g p, W1p.gradient uv x - W1p.gradient uw x⟫_ℝ)
      (volume.restrict Ds) :=
    (((Lp.memLp (W1p.gradient uv)).integrable le_rfl).sub
      ((Lp.memLp (W1p.gradient uw)).integrable le_rfl)).const_inner (gradient g p)
  have h1 : (∫ x in Ds, g (gradient v x)) = ∫ x in Ds, g (W1p.gradient uv x) :=
    integral_congr_ae (by filter_upwards [huv_grad] with x hx; rw [hx])
  have h2 : (∫ x in Ds, g (gradient w x)) = ∫ x in Ds, g (W1p.gradient uw x) :=
    integral_congr_ae (by filter_upwards [huw_grad] with x hx; rw [hx])
  change (∫ x in Ds, g (gradient v x)) ≤ ∫ x in Ds, g (gradient w x)
  rw [h1, h2]
  calc
    ∫ x in Ds, g (W1p.gradient uv x)
      ≤ ∫ x in Ds, (g (W1p.gradient uw x) +
          ⟪gradient g p, W1p.gradient uv x - W1p.gradient uw x⟫_ℝ) :=
        integral_mono_ae hint_uv (hint_uw.add hint_lin) hpt
    _ = (∫ x in Ds, g (W1p.gradient uw x)) +
          ∫ x in Ds, ⟪gradient g p, W1p.gradient uv x - W1p.gradient uw x⟫_ℝ :=
        integral_add hint_uw hint_lin
    _ = ∫ x in Ds, g (W1p.gradient uw x) := by rw [hint_zero, add_zero]

private lemma affine_le_minimizer {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_c1 : ContDiff ℝ 1 g) (hg_conv : ConvexOn ℝ univ g)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hL : 0 ≤ L) {φ w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_lip : LipschitzOnWith L.toNNReal w (Metric.closedBall x₀ R))
    (hw_bdry : ∀ x ∈ Metric.sphere x₀ R, w x = φ x)
    (hw_uniq : ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
      LipschitzOnWith L.toNNReal v (Metric.closedBall x₀ R) →
      (∀ x ∈ Metric.sphere x₀ R, v x = φ x) →
      (∫ x in Metric.ball x₀ R, g (gradient v x)) ≤
        (∫ x in Metric.ball x₀ R, g (gradient w x)) →
      ∀ x ∈ Metric.closedBall x₀ R, v x = w x)
    (c : ℝ) {p : EuclideanSpace ℝ (Fin n)} (hp : ‖p‖ ≤ L)
    (hπ_le : ∀ x ∈ Metric.sphere x₀ R, c + ⟪p, x⟫_ℝ ≤ φ x) :
    ∀ x ∈ Metric.closedBall x₀ R, c + ⟪p, x⟫_ℝ ≤ w x := by
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (w x) (c + ⟪p, x⟫_ℝ)
  have hv_lip : LipschitzOnWith L.toNNReal v (Metric.closedBall x₀ R) :=
    lipschitzOnWith_max hL hw_lip (lipschitzOnWith_affine hL c hp (Metric.closedBall x₀ R))
  have hv_bdry : ∀ x ∈ Metric.sphere x₀ R, v x = φ x := fun x hx ↦ by
    simp only [v, hw_bdry x hx]
    exact max_eq_left (hπ_le x hx)
  have hJ : (∫ x in Metric.ball x₀ R, g (gradient v x)) ≤
      ∫ x in Metric.ball x₀ R, g (gradient w x) :=
    energy_le_of_eq_or_affine hg_c1 hg_conv hR hL hw_lip hv_lip
      (fun x hx ↦ (hv_bdry x hx).trans (hw_bdry x hx).symm) c hp
      (fun x _ ↦ max_choice (w x) (c + ⟪p, x⟫_ℝ))
  have heq := hw_uniq v hv_lip hv_bdry hJ
  intro x hx
  have hvx : max (w x) (c + ⟪p, x⟫_ℝ) = w x := heq x hx
  exact le_trans (le_max_right _ _) hvx.le

private lemma minimizer_le_affine {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_c1 : ContDiff ℝ 1 g) (hg_conv : ConvexOn ℝ univ g)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hL : 0 ≤ L) {φ w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_lip : LipschitzOnWith L.toNNReal w (Metric.closedBall x₀ R))
    (hw_bdry : ∀ x ∈ Metric.sphere x₀ R, w x = φ x)
    (hw_uniq : ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
      LipschitzOnWith L.toNNReal v (Metric.closedBall x₀ R) →
      (∀ x ∈ Metric.sphere x₀ R, v x = φ x) →
      (∫ x in Metric.ball x₀ R, g (gradient v x)) ≤
        (∫ x in Metric.ball x₀ R, g (gradient w x)) →
      ∀ x ∈ Metric.closedBall x₀ R, v x = w x)
    (c : ℝ) {p : EuclideanSpace ℝ (Fin n)} (hp : ‖p‖ ≤ L)
    (hφ_le : ∀ x ∈ Metric.sphere x₀ R, φ x ≤ c + ⟪p, x⟫_ℝ) :
    ∀ x ∈ Metric.closedBall x₀ R, w x ≤ c + ⟪p, x⟫_ℝ := by
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ min (w x) (c + ⟪p, x⟫_ℝ)
  have hv_lip : LipschitzOnWith L.toNNReal v (Metric.closedBall x₀ R) :=
    lipschitzOnWith_min hL hw_lip (lipschitzOnWith_affine hL c hp (Metric.closedBall x₀ R))
  have hv_bdry : ∀ x ∈ Metric.sphere x₀ R, v x = φ x := fun x hx ↦ by
    simp only [v, hw_bdry x hx]
    exact min_eq_left (hφ_le x hx)
  have hJ : (∫ x in Metric.ball x₀ R, g (gradient v x)) ≤
      ∫ x in Metric.ball x₀ R, g (gradient w x) :=
    energy_le_of_eq_or_affine hg_c1 hg_conv hR hL hw_lip hv_lip
      (fun x hx ↦ (hv_bdry x hx).trans (hw_bdry x hx).symm) c hp
      (fun x _ ↦ min_choice (w x) (c + ⟪p, x⟫_ℝ))
  have heq := hw_uniq v hv_lip hv_bdry hJ
  intro x hx
  have hvx : min (w x) (c + ⟪p, x⟫_ℝ) = w x := heq x hx
  exact le_trans hvx.ge (min_le_right _ _)

end AffineBarrier

/-! ### Haar translation trick: global `K`-Lipschitz regularity -/

section HaarTranslation

private lemma exists_segment_hit_sphere {n : ℕ}
    {x₀ x x' h : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hx : x ∈ Metric.closedBall x₀ R) (hx' : x' ∈ Metric.closedBall x₀ R)
    (hxh : x + h ∈ Metric.closedBall x₀ R) (hx'h : x' + h ∉ Metric.closedBall x₀ R) :
    ∃ z ∈ Metric.closedBall x₀ R, z + h ∈ Metric.sphere x₀ R ∧
      dist x z + dist z x' = dist x x' := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • x + t • x'
  let ψ : ℝ → ℝ := fun t ↦ dist (γ t + h) x₀
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1) :=
    ((hγ_cont.add continuous_const).dist continuous_const).continuousOn
  have hψ0 : ψ 0 ≤ R := by simpa [ψ, γ, Metric.mem_closedBall] using hxh
  have hψ1 : R ≤ ψ 1 := by
    have hgt : R < dist (x' + h) x₀ := not_le.mp (by simpa [Metric.mem_closedBall] using hx'h)
    simpa [ψ, γ] using hgt.le
  obtain ⟨t, ht, hψt⟩ := intermediate_value_Icc zero_le_one hψ_cont ⟨hψ0, hψ1⟩
  refine ⟨γ t, (convex_closedBall x₀ R) hx hx' (sub_nonneg.mpr ht.2) ht.1 (by ring),
    Metric.mem_sphere.mpr hψt, ?_⟩
  have h1 : x - γ t = t • (x - x') := by
    simp only [γ, sub_smul, one_smul, smul_sub]; abel
  have h2 : γ t - x' = (1 - t) • (x - x') := by
    simp only [γ, sub_smul, one_smul, smul_sub]; abel
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2, norm_smul, norm_smul,
    Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  ring

private lemma haar_shift_min_lipschitz {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} {K L : ℝ} (hL : 0 ≤ L)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_lip : LipschitzOnWith L.toNNReal w (Metric.closedBall x₀ R))
    (hbdry_lip : ∀ x ∈ Metric.closedBall x₀ R, ∀ y ∈ Metric.sphere x₀ R,
      |w x - w y| ≤ K * ‖x - y‖)
    (h : EuclideanSpace ℝ (Fin n)) :
    let v₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      if dist (x + h) x₀ ≤ R then min (w x) (w (x + h) + K * ‖h‖) else w x
    LipschitzOnWith L.toNNReal v₁ (Metric.closedBall x₀ R) := by
  intro v₁
  let B := Metric.closedBall x₀ R
  let S := {x ∈ B | x + h ∈ B}
  have hv₁_S : LipschitzOnWith L.toNNReal v₁ S := by
    have hshift : LipschitzOnWith L.toNNReal (fun x ↦ w (x + h) + K * ‖h‖) S := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      have h1 := hw_lip.dist_le_mul (x + h) hx.2 (y + h) hy.2
      simpa [Real.dist_eq, dist_eq_norm] using h1
    have hmin := lipschitzOnWith_min hL (hw_lip.mono (fun _ (hx : _ ∈ S) ↦ hx.1)) hshift
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hx' : dist (x + h) x₀ ≤ R := Metric.mem_closedBall.mp hx.2
    have hy' : dist (y + h) x₀ ≤ R := Metric.mem_closedBall.mp hy.2
    simpa [v₁, hx', hy'] using hmin.dist_le_mul x hx y hy
  have hcross : ∀ x ∈ S, ∀ x' ∈ B, x' + h ∉ B →
      dist (v₁ x) (v₁ x') ≤ L * dist x x' := by
    intro x hx x' hx' hx'h
    obtain ⟨z, hzB, hzsph, hseg⟩ := exists_segment_hit_sphere hx.1 hx' hx.2 hx'h
    have hzS : z ∈ S := ⟨hzB, Metric.sphere_subset_closedBall hzsph⟩
    have hvz : v₁ z = w z := by
      have hb := hbdry_lip z hzB (z + h) hzsph
      have hnorm : ‖z - (z + h)‖ = ‖h‖ := by simp
      rw [hnorm, abs_le] at hb
      have hle : w z ≤ w (z + h) + K * ‖h‖ := by linarith [hb.2]
      have hdz : dist (z + h) x₀ ≤ R := Metric.mem_closedBall.mp hzS.2
      simp [v₁, hdz, min_eq_left hle]
    have hvx' : v₁ x' = w x' := by
      have hdx' : ¬ dist (x' + h) x₀ ≤ R := by simpa [B, Metric.mem_closedBall] using hx'h
      simp [v₁, hdx']
    have h1 : dist (v₁ x) (v₁ z) ≤ L * dist x z := by
      simpa [Real.coe_toNNReal _ hL] using hv₁_S.dist_le_mul x hx z hzS
    have h2 : dist (v₁ z) (v₁ x') ≤ L * dist z x' := by
      rw [hvz, hvx']
      simpa [Real.coe_toNNReal _ hL] using hw_lip.dist_le_mul z hzB x' hx'
    calc
      dist (v₁ x) (v₁ x') ≤ dist (v₁ x) (v₁ z) + dist (v₁ z) (v₁ x') := dist_triangle _ _ _
      _ ≤ L * dist x z + L * dist z x' := add_le_add h1 h2
      _ = L * (dist x z + dist z x') := by ring
      _ = L * dist x x' := by rw [hseg]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ hL]
  by_cases hxh : x + h ∈ B <;> by_cases hyh : y + h ∈ B
  · simpa [Real.coe_toNNReal _ hL] using hv₁_S.dist_le_mul x ⟨hx, hxh⟩ y ⟨hy, hyh⟩
  · exact hcross x ⟨hx, hxh⟩ y hy hyh
  · rw [dist_comm, dist_comm x y]
    exact hcross y ⟨hy, hyh⟩ x hx hxh
  · have hdx : ¬ dist (x + h) x₀ ≤ R := by simpa [B, Metric.mem_closedBall] using hxh
    have hdy : ¬ dist (y + h) x₀ ≤ R := by simpa [B, Metric.mem_closedBall] using hyh
    simp only [v₁, hdx, hdy, ↓reduceIte]
    simpa [Real.coe_toNNReal _ hL] using hw_lip.dist_le_mul x hx y hy

private lemma haar_shift_max_lipschitz {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} {K L : ℝ} (hL : 0 ≤ L)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_lip : LipschitzOnWith L.toNNReal w (Metric.closedBall x₀ R))
    (hbdry_lip : ∀ x ∈ Metric.closedBall x₀ R, ∀ y ∈ Metric.sphere x₀ R,
      |w x - w y| ≤ K * ‖x - y‖)
    (h : EuclideanSpace ℝ (Fin n)) :
    let v₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      if dist (y - h) x₀ ≤ R then max (w y) (w (y - h) - K * ‖h‖) else w y
    LipschitzOnWith L.toNNReal v₂ (Metric.closedBall x₀ R) := by
  intro v₂
  have hneg_lip : LipschitzOnWith L.toNNReal (fun x ↦ -w x) (Metric.closedBall x₀ R) := hw_lip.neg
  have hneg_bdry : ∀ x ∈ Metric.closedBall x₀ R, ∀ y ∈ Metric.sphere x₀ R,
      |(-w x) - (-w y)| ≤ K * ‖x - y‖ := fun x hx y hy ↦ by
    have hEq : (-w x) - (-w y) = -(w x - w y) := by ring
    rw [hEq, abs_neg]
    exact hbdry_lip x hx y hy
  have h1 := haar_shift_min_lipschitz hL hneg_lip hneg_bdry (-h)
  have hEq : v₂ = fun y ↦ -(if dist (y + (-h)) x₀ ≤ R then
      min (-w y) (-w (y + (-h)) + K * ‖-h‖) else -w y) := by
    ext y
    by_cases hy : dist (y - h) x₀ ≤ R
    · simp only [v₂, ← sub_eq_add_neg, hy, ↓reduceIte, norm_neg]
      have harg : -w (y - h) + K * ‖h‖ = -(w (y - h) - K * ‖h‖) := by ring
      rw [harg, min_neg_neg, neg_neg]
    · simp only [v₂, ← sub_eq_add_neg, hy, ↓reduceIte, neg_neg]
  rw [hEq]
  exact h1.neg

private lemma haar_lipschitz_K_of_boundary_bound {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_c1 : ContDiff ℝ 1 g)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) {φ w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_lip : LipschitzOnWith L.toNNReal w (Metric.closedBall x₀ R))
    (hw_bdry : ∀ x ∈ Metric.sphere x₀ R, w x = φ x)
    (hw_min : ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
      LipschitzOnWith L.toNNReal v (Metric.closedBall x₀ R) →
      (∀ x ∈ Metric.sphere x₀ R, v x = φ x) →
      (∫ x in Metric.ball x₀ R, g (gradient w x)) ≤
        ∫ x in Metric.ball x₀ R, g (gradient v x))
    (hw_uniq : ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
      LipschitzOnWith L.toNNReal v (Metric.closedBall x₀ R) →
      (∀ x ∈ Metric.sphere x₀ R, v x = φ x) →
      (∫ x in Metric.ball x₀ R, g (gradient v x)) ≤
        (∫ x in Metric.ball x₀ R, g (gradient w x)) →
      ∀ x ∈ Metric.closedBall x₀ R, v x = w x)
    (hbdry_lip : ∀ x ∈ Metric.closedBall x₀ R, ∀ y ∈ Metric.sphere x₀ R,
      |w x - w y| ≤ K * ‖x - y‖) :
    LipschitzOnWith K.toNNReal w (Metric.closedBall x₀ R) := by
  let E := EuclideanSpace ℝ (Fin n)
  let D : Opens E := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  let Ds : Set E := D
  have hfin : IsFiniteMeasure (volume.restrict Ds) := isFiniteMeasure_restrict_ball x₀ R
  have hstep : ∀ h : E, ∀ x ∈ Metric.closedBall x₀ R,
      x + h ∈ Metric.closedBall x₀ R → w x ≤ w (x + h) + K * ‖h‖ := by
    intro h
    let v₁ : E → ℝ := fun x ↦
      if dist (x + h) x₀ ≤ R then min (w x) (w (x + h) + K * ‖h‖) else w x
    let v₂ : E → ℝ := fun y ↦
      if dist (y - h) x₀ ≤ R then max (w y) (w (y - h) - K * ‖h‖) else w y
    have hv₁_lip : LipschitzOnWith L.toNNReal v₁ (Metric.closedBall x₀ R) :=
      haar_shift_min_lipschitz hL hw_lip hbdry_lip h
    have hv₂_lip : LipschitzOnWith L.toNNReal v₂ (Metric.closedBall x₀ R) :=
      haar_shift_max_lipschitz hL hw_lip hbdry_lip h
    have hv₁_bdry : ∀ x ∈ Metric.sphere x₀ R, v₁ x = φ x := fun x hx ↦ by
      by_cases hxh : dist (x + h) x₀ ≤ R
      · have hb := hbdry_lip (x + h) (Metric.mem_closedBall.mpr hxh) x hx
        have hnorm : ‖(x + h) - x‖ = ‖h‖ := by simp
        rw [hnorm, abs_le] at hb
        have hle : w x ≤ w (x + h) + K * ‖h‖ := by linarith [hb.1]
        simp only [v₁, hxh, ↓reduceIte]
        rw [min_eq_left hle, hw_bdry x hx]
      · simp only [v₁, hxh, ↓reduceIte, hw_bdry x hx]
    have hv₂_bdry : ∀ y ∈ Metric.sphere x₀ R, v₂ y = φ y := fun y hy ↦ by
      by_cases hyh : dist (y - h) x₀ ≤ R
      · have hb := hbdry_lip (y - h) (Metric.mem_closedBall.mpr hyh) y hy
        have hnorm : ‖(y - h) - y‖ = ‖h‖ := by simp
        rw [hnorm, abs_le] at hb
        have hle : w (y - h) - K * ‖h‖ ≤ w y := by linarith [hb.2]
        simp only [v₂, hyh, ↓reduceIte]
        rw [max_eq_left hle, hw_bdry y hy]
      · simp only [v₂, hyh, ↓reduceIte, hw_bdry y hy]
    let E₁ : Set E := {x ∈ Ds | x + h ∈ Ds ∧ w (x + h) + K * ‖h‖ < w x}
    let E₂ : Set E := {y ∈ Ds | y - h ∈ Ds ∧ w y < w (y - h) - K * ‖h‖}
    have hE₁_open : IsOpen E₁ := by
      let U₁ : Set E := Ds ∩ (· + h) ⁻¹' Ds
      have hU₁_open : IsOpen U₁ :=
        Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (continuous_id.add continuous_const))
      have hc : ContinuousOn (fun x ↦ w x - (w (x + h) + K * ‖h‖)) U₁ := by
        have hc1 : ContinuousOn w U₁ :=
          hw_lip.continuousOn.mono (fun x hx ↦ Metric.ball_subset_closedBall hx.1)
        have hc2 : ContinuousOn (fun x ↦ w (x + h)) U₁ :=
          hw_lip.continuousOn.comp (continuous_id.add continuous_const).continuousOn
            (fun x hx ↦ Metric.ball_subset_closedBall hx.2)
        exact hc1.sub (hc2.add continuousOn_const)
      have hEq : E₁ = U₁ ∩ (fun x ↦ w x - (w (x + h) + K * ‖h‖)) ⁻¹' Ioi 0 := by
        ext x
        simp only [E₁, U₁, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, sub_pos]
        tauto
      rw [hEq]
      exact hc.isOpen_inter_preimage hU₁_open isOpen_Ioi
    have hE₂_open : IsOpen E₂ := by
      let U₂ : Set E := Ds ∩ (· - h) ⁻¹' Ds
      have hU₂_open : IsOpen U₂ :=
        Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (continuous_id.sub continuous_const))
      have hc : ContinuousOn (fun y ↦ (w (y - h) - K * ‖h‖) - w y) U₂ := by
        have hc1 : ContinuousOn w U₂ :=
          hw_lip.continuousOn.mono (fun y hy ↦ Metric.ball_subset_closedBall hy.1)
        have hc2 : ContinuousOn (fun y ↦ w (y - h)) U₂ :=
          hw_lip.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
            (fun y hy ↦ Metric.ball_subset_closedBall hy.2)
        exact (hc2.sub continuousOn_const).sub hc1
      have hEq : E₂ = U₂ ∩ (fun y ↦ (w (y - h) - K * ‖h‖) - w y) ⁻¹' Ioi 0 := by
        ext y
        simp only [E₂, U₂, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, sub_pos]
        tauto
      rw [hEq]
      exact hc.isOpen_inter_preimage hU₂_open isOpen_Ioi
    have hv₁_compl : ∀ x ∈ Ds \ E₁, v₁ x = w x := by
      rintro x ⟨hxD, hxE₁⟩
      by_cases hxh_cb : dist (x + h) x₀ ≤ R
      · by_cases hxh_b : x + h ∈ Metric.ball x₀ R
        · have hnot : ¬(w (x + h) + K * ‖h‖ < w x) := fun hlt ↦ hxE₁ ⟨hxD, hxh_b, hlt⟩
          simp only [v₁, hxh_cb, ↓reduceIte, min_eq_left (not_lt.mp hnot)]
        · have hsph : x + h ∈ Metric.sphere x₀ R := by
            have hge : R ≤ dist (x + h) x₀ := not_lt.mp (by simpa [Metric.mem_ball] using hxh_b)
            exact Metric.mem_sphere.mpr (le_antisymm hxh_cb hge)
          have hb := hbdry_lip x (Metric.ball_subset_closedBall hxD) (x + h) hsph
          have hnorm : ‖x - (x + h)‖ = ‖h‖ := by simp
          rw [hnorm, abs_le] at hb
          simp only [v₁, hxh_cb, ↓reduceIte,
            min_eq_left (by linarith [hb.2] : w x ≤ w (x + h) + K * ‖h‖)]
      · simp only [v₁, hxh_cb, ↓reduceIte]
    have hv₂_compl : ∀ y ∈ Ds \ E₂, v₂ y = w y := by
      rintro y ⟨hyD, hyE₂⟩
      by_cases hyh_cb : dist (y - h) x₀ ≤ R
      · by_cases hyh_b : y - h ∈ Metric.ball x₀ R
        · have hnot : ¬(w y < w (y - h) - K * ‖h‖) := fun hlt ↦ hyE₂ ⟨hyD, hyh_b, hlt⟩
          simp only [v₂, hyh_cb, ↓reduceIte, max_eq_left (not_lt.mp hnot)]
        · have hsph : y - h ∈ Metric.sphere x₀ R := by
            have hge : R ≤ dist (y - h) x₀ := not_lt.mp (by simpa [Metric.mem_ball] using hyh_b)
            exact Metric.mem_sphere.mpr (le_antisymm hyh_cb hge)
          have hb := hbdry_lip y (Metric.ball_subset_closedBall hyD) (y - h) hsph
          have hnorm : ‖y - (y - h)‖ = ‖h‖ := by simp
          rw [hnorm, abs_le] at hb
          simp only [v₂, hyh_cb, ↓reduceIte,
            max_eq_left (by linarith [hb.1] : w (y - h) - K * ‖h‖ ≤ w y)]
      · simp only [v₂, hyh_cb, ↓reduceIte]
    have hgrad_v₁_E₁ : ∀ x ∈ E₁, gradient v₁ x = gradient w (x + h) := fun x hx ↦ by
      have hev : v₁ =ᶠ[𝓝 x] fun z ↦ w (z + h) + K * ‖h‖ := by
        filter_upwards [hE₁_open.mem_nhds hx] with z hz
        have hdz : dist (z + h) x₀ ≤ R :=
          Metric.mem_closedBall.mp (Metric.ball_subset_closedBall hz.2.1)
        simp only [v₁, hdz, ↓reduceIte, min_eq_right hz.2.2.le]
      rw [gradient_eq_toDual_symm_fderiv, gradient_eq_toDual_symm_fderiv, hev.fderiv_eq,
        fderiv_add_const, fderiv_comp_add_right]
    have hgrad_v₂_E₂ : ∀ y ∈ E₂, gradient v₂ y = gradient w (y - h) := fun y hy ↦ by
      have hev : v₂ =ᶠ[𝓝 y] fun z ↦ w (z - h) - K * ‖h‖ := by
        filter_upwards [hE₂_open.mem_nhds hy] with z hz
        have hdz : dist (z - h) x₀ ≤ R :=
          Metric.mem_closedBall.mp (Metric.ball_subset_closedBall hz.2.1)
        simp only [v₂, hdz, ↓reduceIte, max_eq_right hz.2.2.le]
      rw [gradient_eq_toDual_symm_fderiv, gradient_eq_toDual_symm_fderiv, hev.fderiv_eq,
        fderiv_sub_const]
      have hsub : (fun z : E ↦ w (z - h)) = fun z ↦ w (z + (-h)) := by
        ext z; rw [sub_eq_add_neg]
      rw [hsub, fderiv_comp_add_right, ← sub_eq_add_neg]
    obtain ⟨uw, huw_v, huw_g, huw_n⟩ := exists_w1p_of_lipschitzOn_closedBall hR 1 hL hw_lip
    obtain ⟨uv₁, huv₁_v, huv₁_g, huv₁_n⟩ := exists_w1p_of_lipschitzOn_closedBall hR 1 hL hv₁_lip
    obtain ⟨uv₂, huv₂_v, huv₂_g, huv₂_n⟩ := exists_w1p_of_lipschitzOn_closedBall hR 1 hL hv₂_lip
    have hgrad_v₁_compl : ∀ᵐ x ∂volume.restrict (Ds \ E₁), gradient v₁ x = gradient w x := by
      have hsub : Ds \ E₁ ⊆ Ds := sdiff_subset
      have h1 := ae_restrict_of_ae_restrict_of_subset hsub
        (W1p.gradient_ae_eq_on_eq ENNReal.one_ne_top uv₁ uw)
      have h2 := ae_restrict_of_ae_restrict_of_subset hsub huv₁_v
      have h3 := ae_restrict_of_ae_restrict_of_subset hsub huw_v
      have h4 := ae_restrict_of_ae_restrict_of_subset hsub huv₁_g
      have h5 := ae_restrict_of_ae_restrict_of_subset hsub huw_g
      filter_upwards [
        ae_restrict_mem (Metric.isOpen_ball.measurableSet.diff hE₁_open.measurableSet),
        h1, h2, h3, h4, h5] with x hx heq hvv hvw hgv hgw
      rw [← hgv, ← hgw]
      exact heq (by rw [hvv, hvw, hv₁_compl x hx])
    have hgrad_v₂_compl : ∀ᵐ y ∂volume.restrict (Ds \ E₂), gradient v₂ y = gradient w y := by
      have hsub : Ds \ E₂ ⊆ Ds := sdiff_subset
      have h1 := ae_restrict_of_ae_restrict_of_subset hsub
        (W1p.gradient_ae_eq_on_eq ENNReal.one_ne_top uv₂ uw)
      have h2 := ae_restrict_of_ae_restrict_of_subset hsub huv₂_v
      have h3 := ae_restrict_of_ae_restrict_of_subset hsub huw_v
      have h4 := ae_restrict_of_ae_restrict_of_subset hsub huv₂_g
      have h5 := ae_restrict_of_ae_restrict_of_subset hsub huw_g
      filter_upwards [
        ae_restrict_mem (Metric.isOpen_ball.measurableSet.diff hE₂_open.measurableSet),
        h1, h2, h3, h4, h5] with y hy heq hvv hvw hgv hgw
      rw [← hgv, ← hgw]
      exact heq (by rw [hvv, hvw, hv₂_compl y hy])
    obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : E) L).exists_bound_of_continuousOn
      hg_c1.continuous.continuousOn
    have hint_g : ∀ (u : W1p volume D 1) (f_v : E → ℝ),
        W1p.gradient u =ᵐ[volume.restrict Ds] gradient f_v →
        (∀ᵐ x ∂volume.restrict Ds, ‖W1p.gradient u x‖ ≤ L) →
        IntegrableOn (fun x ↦ g (gradient f_v x)) Ds volume := by
      intro u f_v hgu hnu
      refine (integrable_const (max Mg 0)).mono'
        (hg_c1.continuous.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable (W1p.gradient u)).congr hgu)) ?_
      filter_upwards [hgu, hnu] with x h1 h2
      rw [← h1]
      have h2' : ‖W1p.gradient u x‖ ≤ L := h2
      exact (hMg _ (by simpa [Metric.mem_closedBall, dist_zero_right] using h2')).trans
        (le_max_left _ _)
    have hint_w : IntegrableOn (fun x ↦ g (gradient w x)) Ds volume := hint_g uw w huw_g huw_n
    have hint_v₁ : IntegrableOn (fun x ↦ g (gradient v₁ x)) Ds volume := hint_g uv₁ v₁ huv₁_g huv₁_n
    have hint_v₂ : IntegrableOn (fun x ↦ g (gradient v₂ x)) Ds volume := hint_g uv₂ v₂ huv₂_g huv₂_n
    have hE₁_sub : E₁ ⊆ Ds := fun _ hx ↦ hx.1
    have hE₂_sub : E₂ ⊆ Ds := fun _ hy ↦ hy.1
    have hpre₁ : (fun x : E ↦ x + h) ⁻¹' E₂ = E₁ := by
      ext x
      simp only [E₁, E₂, mem_preimage, mem_ofPred_eq, add_sub_cancel_right]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by linarith⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by linarith⟩
    have hpre₂ : (fun y : E ↦ y - h) ⁻¹' E₁ = E₂ := by
      ext y
      simp only [E₁, E₂, mem_preimage, mem_ofPred_eq, sub_add_cancel]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by linarith⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by linarith⟩
    have hshift₁ : (∫ x in E₁, g (gradient v₁ x)) = ∫ y in E₂, g (gradient w y) := by
      have h1 : (∫ x in E₁, g (gradient v₁ x)) = ∫ x in E₁, g (gradient w (x + h)) :=
        setIntegral_congr_fun hE₁_open.measurableSet fun x hx ↦ by rw [hgrad_v₁_E₁ x hx]
      rw [h1, ← hpre₁]
      exact (measurePreserving_add_right volume h).setIntegral_preimage_emb
        (measurableEmbedding_addRight h) (fun y ↦ g (gradient w y)) E₂
    have hshift₂ : (∫ y in E₂, g (gradient v₂ y)) = ∫ x in E₁, g (gradient w x) := by
      have h1 : (∫ y in E₂, g (gradient v₂ y)) = ∫ y in E₂, g (gradient w (y - h)) :=
        setIntegral_congr_fun hE₂_open.measurableSet fun y hy ↦ by rw [hgrad_v₂_E₂ y hy]
      rw [h1, ← hpre₂]
      have hmp : MeasurePreserving (fun y : E ↦ y - h) volume volume := by
        simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-h)
      have hemb : MeasurableEmbedding (fun y : E ↦ y - h) := by
        simpa [sub_eq_add_neg] using measurableEmbedding_addRight (-h)
      exact hmp.setIntegral_preimage_emb hemb (fun x ↦ g (gradient w x)) E₁
    have hsplit : ∀ (F : E → ℝ) (A : Set E), MeasurableSet A → A ⊆ Ds →
        IntegrableOn F Ds volume →
        (∫ x in Ds, F x) = (∫ x in A, F x) + ∫ x in Ds \ A, F x := fun F A hAm hAs hF ↦ by
      have hDs_meas : MeasurableSet Ds := Metric.isOpen_ball.measurableSet
      rw [← setIntegral_union disjoint_sdiff_self_right
        (hDs_meas.diff hAm) (hF.mono_set hAs) (hF.mono_set sdiff_subset),
        union_sdiff_cancel hAs]
    have hJv₁ : (∫ x in Ds, g (gradient v₁ x)) =
        (∫ y in E₂, g (gradient w y)) + ∫ x in Ds \ E₁, g (gradient w x) := by
      rw [hsplit _ E₁ hE₁_open.measurableSet hE₁_sub hint_v₁, hshift₁]
      congr 1
      exact integral_congr_ae (by filter_upwards [hgrad_v₁_compl] with x hx; rw [hx])
    have hJv₂ : (∫ y in Ds, g (gradient v₂ y)) =
        (∫ x in E₁, g (gradient w x)) + ∫ y in Ds \ E₂, g (gradient w y) := by
      rw [hsplit _ E₂ hE₂_open.measurableSet hE₂_sub hint_v₂, hshift₂]
      congr 1
      exact integral_congr_ae (by filter_upwards [hgrad_v₂_compl] with y hy; rw [hy])
    have hJw₁ : (∫ x in Ds, g (gradient w x)) =
        (∫ x in E₁, g (gradient w x)) + ∫ x in Ds \ E₁, g (gradient w x) :=
      hsplit _ E₁ hE₁_open.measurableSet hE₁_sub hint_w
    have hJw₂ : (∫ y in Ds, g (gradient w y)) =
        (∫ y in E₂, g (gradient w y)) + ∫ y in Ds \ E₂, g (gradient w y) :=
      hsplit _ E₂ hE₂_open.measurableSet hE₂_sub hint_w
    have hsum : (∫ x in Ds, g (gradient v₁ x)) + (∫ y in Ds, g (gradient v₂ y)) =
        2 * ∫ x in Ds, g (gradient w x) := by
      linarith [hJv₁, hJv₂, hJw₁, hJw₂]
    have hmin₁ : (∫ x in Ds, g (gradient w x)) ≤ ∫ x in Ds, g (gradient v₁ x) :=
      hw_min v₁ hv₁_lip hv₁_bdry
    have hmin₂ : (∫ x in Ds, g (gradient w x)) ≤ ∫ x in Ds, g (gradient v₂ x) :=
      hw_min v₂ hv₂_lip hv₂_bdry
    have hle₁ : (∫ x in Ds, g (gradient v₁ x)) ≤ ∫ x in Ds, g (gradient w x) := by linarith
    have heq₁ := hw_uniq v₁ hv₁_lip hv₁_bdry hle₁
    intro x hx hxh
    have hdxh : dist (x + h) x₀ ≤ R := Metric.mem_closedBall.mp hxh
    have hv₁x : min (w x) (w (x + h) + K * ‖h‖) = w x := by
      simpa only [v₁, hdxh, ↓reduceIte] using heq₁ x hx
    exact le_trans hv₁x.ge (min_le_right _ _)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hK, abs_le]
  have h1 := hstep (y - x) x hx (by simpa using hy)
  have h2 := hstep (x - y) y hy (by simpa using hx)
  simp only [add_sub_cancel, norm_sub_rev y x] at h1 h2
  exact ⟨by linarith, by linarith⟩

end HaarTranslation

/-! ### Euler–Lagrange equation and local minimality -/

section LocalMinimality

private lemma eulerLagrange_testFunction_of_lipschitz_min {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_c2 : ContDiff ℝ 2 g)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {K : ℝ} (hK : 0 ≤ K) {φ w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_lip : LipschitzOnWith K.toNNReal w (Metric.closedBall x₀ R))
    (hw_bdry : ∀ x ∈ Metric.sphere x₀ R, w x = φ x)
    (hw_min_all : ∀ L : ℝ, K ≤ L → ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
      LipschitzOnWith L.toNNReal v (Metric.closedBall x₀ R) →
      (∀ x ∈ Metric.sphere x₀ R, v x = φ x) →
      (∫ x in Metric.ball x₀ R, g (gradient w x)) ≤
        ∫ x in Metric.ball x₀ R, g (gradient v x))
    {u : W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 1}
    (hu_val : W1p.value u =ᵐ[volume.restrict (Metric.ball x₀ R)] w)
    (hu_grad : W1p.gradient u =ᵐ[volume.restrict (Metric.ball x₀ R)] gradient w)
    (hu_norm : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), ‖W1p.gradient u x‖ ≤ K)
    (ψ : 𝓓((⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ∫ x in Metric.ball x₀ R,
      ⟪gradient g (W1p.gradient u x), gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let D : Opens E := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  let Ds : Set E := D
  have hfin : IsFiniteMeasure (volume.restrict Ds) := isFiniteMeasure_restrict_ball x₀ R
  have hψ_c1 : ContDiff ℝ 1 (ψ : E → ℝ) := ψ.contDiff.of_le (by norm_num)
  have hψ_grad_cont : Continuous (gradient (ψ : E → ℝ)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hψ_c1.continuous_fderiv one_ne_zero)
  obtain ⟨Cψ, hCψ⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    hψ_grad_cont.continuousOn
  let Mψ : ℝ := max Cψ 0
  have hMψ0 : 0 ≤ Mψ := le_max_right _ _
  have hMψ : ∀ x ∈ Metric.closedBall x₀ R, ‖gradient (ψ : E → ℝ) x‖ ≤ Mψ := fun x hx ↦
    (hCψ x hx).trans (le_max_left _ _)
  have hψ_lip : LipschitzOnWith Mψ.toNNReal (ψ : E → ℝ) (Metric.closedBall x₀ R) := by
    refine (convex_closedBall x₀ R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ hψ_c1.differentiable one_ne_zero z) fun z hz ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hMψ0]
    have hnorm : ‖fderiv ℝ (ψ : E → ℝ) z‖ = ‖gradient (ψ : E → ℝ) z‖ := by
      rw [gradient_eq_toDual_symm_fderiv, LinearIsometryEquiv.norm_map]
    rw [hnorm]
    exact hMψ z hz
  have hψ_sph : ∀ x ∈ Metric.sphere x₀ R, (ψ : E → ℝ) x = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport (ψ : E → ℝ) := fun hmem ↦ by
      have hxb : x ∈ Metric.ball x₀ R := ψ.tsupport_subset hmem
      have h1 : dist x x₀ = R := Metric.mem_sphere.mp hx
      have h2 : dist x x₀ < R := Metric.mem_ball.mp hxb
      linarith
    exact (notMem_tsupport_iff_eventuallyEq.mp hnot).self_of_nhds
  let L : ℝ := K + Mψ + 1
  have hKL : K ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  let F : ℝ → ℝ := fun t ↦
    ∫ x in Ds, g (W1p.gradient u x + t • gradient (ψ : E → ℝ) x)
  have hF_min : IsLocalMin F 0 := by
    have hIcc : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hIcc] with t ht
    have htabs : |t| ≤ 1 := abs_le.mpr ht
    let vt : E → ℝ := fun x ↦ w x + t * (ψ : E → ℝ) x
    have hvt_lip : LipschitzOnWith L.toNNReal vt (Metric.closedBall x₀ R) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [Real.dist_eq, Real.coe_toNNReal _ hL0]
      have h1 := hw_lip.dist_le_mul x hx y hy
      have h2 := hψ_lip.dist_le_mul x hx y hy
      rw [Real.dist_eq, Real.coe_toNNReal _ hK] at h1
      rw [Real.dist_eq, Real.coe_toNNReal _ hMψ0] at h2
      have hEq : vt x - vt y = (w x - w y) + t * ((ψ : E → ℝ) x - (ψ : E → ℝ) y) := by
        simp only [vt]; ring
      rw [hEq]
      calc
        |(w x - w y) + t * ((ψ : E → ℝ) x - (ψ : E → ℝ) y)|
          ≤ |w x - w y| + |t * ((ψ : E → ℝ) x - (ψ : E → ℝ) y)| := abs_add_le _ _
        _ = |w x - w y| + |t| * |(ψ : E → ℝ) x - (ψ : E → ℝ) y| := by rw [abs_mul]
        _ ≤ K * dist x y + 1 * (Mψ * dist x y) := by gcongr
        _ ≤ L * dist x y := by
            have hd : 0 ≤ dist x y := dist_nonneg
            nlinarith
    have hvt_bdry : ∀ x ∈ Metric.sphere x₀ R, vt x = φ x := fun x hx ↦ by
      simp [vt, hw_bdry x hx, hψ_sph x hx]
    have hgrad_vt : gradient vt =ᵐ[volume.restrict Ds]
        fun x ↦ W1p.gradient u x + t • gradient (ψ : E → ℝ) x := by
      obtain ⟨uvt, huvt_v, huvt_g, _⟩ := exists_w1p_of_lipschitzOn_closedBall hR 1 hL0 hvt_lip
      let Φ : W1p volume D 1 := W1p.ofTestFunctionₗ volume D 1 ψ
      let ucomb : W1p volume D 1 := u + t • Φ
      have hval_comb : W1p.value ucomb =ᵐ[volume.restrict Ds] vt := by
        have hlin : W1p.value ucomb = W1p.value u + t • W1p.value Φ := by
          simp only [ucomb, ← W1p.valueL_apply, map_add, map_smul]
        rw [hlin]
        filter_upwards [Lp.coeFn_add (W1p.value u) (t • W1p.value Φ),
          Lp.coeFn_smul t (W1p.value Φ), testFunctionLp_apply_ae (mu := volume) 1 ψ, hu_val]
          with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, W1p.value_ofTestFunctionₗ, h3, h4]
        rfl
      have hgrad_comb : W1p.gradient ucomb =ᵐ[volume.restrict Ds]
          fun x ↦ W1p.gradient u x + t • gradient (ψ : E → ℝ) x := by
        have hlin : W1p.gradient ucomb = W1p.gradient u + t • W1p.gradient Φ := by
          simp only [ucomb, ← W1p.gradientL_apply, map_add, map_smul]
        rw [hlin]
        filter_upwards [Lp.coeFn_add (W1p.gradient u) (t • W1p.gradient Φ),
          Lp.coeFn_smul t (W1p.gradient Φ), gradientTestFunctionLp_apply_ae (mu := volume) 1 ψ]
          with x h1 h2 h3
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, W1p.gradient_ofTestFunctionₗ, h3]
      have hae := ((W1p.hasWeakFDerivOn uvt).congr_ae huvt_v).ae_eq
        ((W1p.hasWeakFDerivOn ucomb).congr_ae hval_comb)
      filter_upwards [huvt_g, hgrad_comb, hae] with x h1 h2 h3
      rw [← h1, ← h2]
      exact (InnerProductSpace.toDual ℝ E).injective (by
        ext y
        simpa [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply] using
          congrArg (fun l : E →L[ℝ] ℝ ↦ l y) h3)
    have hF0 : F 0 = ∫ x in Ds, g (gradient w x) := by
      refine integral_congr_ae ?_
      filter_upwards [hu_grad] with x hx
      simp only [zero_smul, add_zero]
      rw [hx]
    have hFt : F t = ∫ x in Ds, g (gradient vt x) :=
      integral_congr_ae (by filter_upwards [hgrad_vt] with x hx; rw [hx])
    rw [hF0, hFt]
    exact hw_min_all L hKL vt hvt_lip hvt_bdry
  have hg_c1 : ContDiff ℝ 1 g := hg_c2.of_le (by norm_num)
  have hDg_cont : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hg_c1.continuous_fderiv one_ne_zero)
  obtain ⟨Cg, hCg⟩ := (isCompact_closedBall (0 : E) L).exists_bound_of_continuousOn
    hDg_cont.continuousOn
  let Lg : ℝ := max Cg 0
  have hLg0 : 0 ≤ Lg := le_max_right _ _
  obtain ⟨Cg0, hCg0⟩ := (isCompact_closedBall (0 : E) L).exists_bound_of_continuousOn
    hg_c1.continuous.continuousOn
  have hF_deriv : HasDerivAt F
      (∫ x in Ds, ⟪gradient g (W1p.gradient u x), gradient (ψ : E → ℝ) x⟫_ℝ) 0 := by
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict Ds)
      (F := fun t x ↦ g (W1p.gradient u x + t • gradient (ψ : E → ℝ) x))
      (F' := fun t x ↦ ⟪gradient g (W1p.gradient u x + t • gradient (ψ : E → ℝ) x),
        gradient (ψ : E → ℝ) x⟫_ℝ)
      (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (bound := fun _ : E ↦ Lg * Mψ)
      (Eventually.of_forall fun t ↦
        hg_c1.continuous.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable (W1p.gradient u)).add
            (hψ_grad_cont.aestronglyMeasurable.const_smul t)))
      (by
        refine (integrable_const (max Cg0 0)).mono'
          (hg_c1.continuous.comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable (W1p.gradient u)).add
              (hψ_grad_cont.aestronglyMeasurable.const_smul (0 : ℝ)))) ?_
        filter_upwards [hu_norm] with x hx
        simp only [zero_smul, add_zero]
        exact (hCg0 _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hx.trans hKL)).trans
          (le_max_left _ _))
      ((hDg_cont.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (W1p.gradient u)).add
          (hψ_grad_cont.aestronglyMeasurable.const_smul (0 : ℝ)))).inner
        hψ_grad_cont.aestronglyMeasurable)
      (by
        filter_upwards [hu_norm,
          ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxD t ht
        have ht1 : |t| < 1 := by simpa [Real.dist_eq] using ht
        have hnorm_arg : ‖W1p.gradient u x + t • gradient (ψ : E → ℝ) x‖ ≤ L := by
          calc
            ‖W1p.gradient u x + t • gradient (ψ : E → ℝ) x‖
              ≤ ‖W1p.gradient u x‖ + ‖t • gradient (ψ : E → ℝ) x‖ := norm_add_le _ _
            _ = ‖W1p.gradient u x‖ + |t| * ‖gradient (ψ : E → ℝ) x‖ := by
                rw [norm_smul, Real.norm_eq_abs]
            _ ≤ K + 1 * Mψ := add_le_add hx
                (mul_le_mul ht1.le (hMψ x (Metric.ball_subset_closedBall hxD))
                  (norm_nonneg _) zero_le_one)
            _ ≤ L := by linarith
        have h1 : ‖gradient g (W1p.gradient u x + t • gradient (ψ : E → ℝ) x)‖ ≤ Lg :=
          (hCg _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_arg)).trans
            (le_max_left _ _)
        rw [Real.norm_eq_abs]
        calc
          |⟪gradient g (W1p.gradient u x + t • gradient (ψ : E → ℝ) x),
              gradient (ψ : E → ℝ) x⟫_ℝ|
            ≤ ‖gradient g (W1p.gradient u x + t • gradient (ψ : E → ℝ) x)‖ *
                ‖gradient (ψ : E → ℝ) x‖ := abs_real_inner_le_norm _ _
          _ ≤ Lg * Mψ := by gcongr; exact hMψ x (Metric.ball_subset_closedBall hxD))
      (integrable_const (Lg * Mψ))
      (Eventually.of_forall fun x t _ ↦ by
        have hγ : HasDerivAt (fun s : ℝ ↦ W1p.gradient u x + s • gradient (ψ : E → ℝ) x)
            (gradient (ψ : E → ℝ) x) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ W1p.gradient u x + s • gradient (ψ : E → ℝ) x)
              (0 + (1 : ℝ) • gradient (ψ : E → ℝ) x) t :=
            (hasDerivAt_const t _).add ((hasDerivAt_id t).smul_const _)
          simpa using h1
        have hf := (hg_c1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hγ
        simpa only [Function.comp_def, gradient_eq_toDual_symm_fderiv,
          InnerProductSpace.toDual_symm_apply] using hf)
    simpa only [F, zero_smul, add_zero] using hmain.2
  exact hF_min.hasDerivAt_eq_zero hF_deriv

private lemma isLocalMinimizer_of_eulerLagrange_testFunction {n : ℕ}
    {f : Fin n → ℝ → ℝ} (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    (hf_conv : ConvexOn ℝ univ (splittingIntegrand f))
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} {K : ℝ}
    {u : W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 1}
    (hu_norm : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), ‖W1p.gradient u x‖ ≤ K)
    (hEL : ∀ ψ : 𝓓((⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      ∫ x in Metric.ball x₀ R,
        ⟪gradient (splittingIntegrand f) (W1p.gradient u x),
          gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ = 0) :
    IsLocalMinimizer f ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ u := by
  let E := EuclideanSpace ℝ (Fin n)
  let D : Opens E := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  let Ds : Set E := D
  have hfin : IsFiniteMeasure (volume.restrict Ds) := isFiniteMeasure_restrict_ball x₀ R
  let g : E → ℝ := splittingIntegrand f
  have hg_c2 : ContDiff ℝ 2 g := contDiff_splittingIntegrand hf_c2
  have hg_c1 : ContDiff ℝ 1 g := hg_c2.of_le (by norm_num)
  have hDg_cont : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hg_c1.continuous_fderiv one_ne_zero)
  obtain ⟨Cg, hCg⟩ := (isCompact_closedBall (0 : E) K).exists_bound_of_continuousOn
    hDg_cont.continuousOn
  let Lg : ℝ := max Cg 0
  have hLg0 : 0 ≤ Lg := le_max_right _ _
  have hDg_bound : ∀ᵐ x ∂volume.restrict Ds, ‖gradient g (W1p.gradient u x)‖ ≤ Lg := by
    filter_upwards [hu_norm] with x hx
    exact (hCg _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).trans
      (le_max_left _ _)
  have hDg_aesm : AEStronglyMeasurable (fun x ↦ gradient g (W1p.gradient u x))
      (volume.restrict Ds) :=
    hDg_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.gradient u))
  have hlin_int : ∀ v : W1p volume D 1,
      Integrable (fun x ↦ ⟪gradient g (W1p.gradient u x), W1p.gradient v x⟫_ℝ)
        (volume.restrict Ds) := fun v ↦ by
    refine (((Lp.memLp (W1p.gradient v)).integrable le_rfl).norm.const_mul Lg).mono'
      (hDg_aesm.inner (Lp.aestronglyMeasurable (W1p.gradient v))) ?_
    filter_upwards [hDg_bound] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  let Λ : W1p volume D 1 → ℝ := fun v ↦
    ∫ x in Ds, ⟪gradient g (W1p.gradient u x), W1p.gradient v x⟫_ℝ
  have hΛ_cont : Continuous Λ := by
    have hlip : LipschitzWith Lg.toNNReal Λ := by
      refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hLg0]
      have hsub : Λ v₁ - Λ v₂ =
          ∫ x in Ds, ⟪gradient g (W1p.gradient u x), W1p.gradient (v₁ - v₂) x⟫_ℝ := by
        dsimp only [Λ]
        rw [← integral_sub (hlin_int v₁) (hlin_int v₂)]
        have hlin : W1p.gradient (v₁ - v₂) = W1p.gradient v₁ - W1p.gradient v₂ := by
          simp only [← W1p.gradientL_apply, map_sub]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (W1p.gradient v₁) (W1p.gradient v₂)] with x hx
        rw [hlin, hx, Pi.sub_apply, inner_sub_right]
      rw [hsub]
      calc
        |∫ x in Ds, ⟪gradient g (W1p.gradient u x), W1p.gradient (v₁ - v₂) x⟫_ℝ|
          ≤ ∫ x in Ds, |⟪gradient g (W1p.gradient u x), W1p.gradient (v₁ - v₂) x⟫_ℝ| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in Ds, Lg * ‖W1p.gradient (v₁ - v₂) x‖ := by
            refine integral_mono_ae (hlin_int (v₁ - v₂)).abs
              (((Lp.memLp (W1p.gradient (v₁ - v₂))).integrable le_rfl).norm.const_mul Lg) ?_
            filter_upwards [hDg_bound] with x hx
            exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
        _ = Lg * ∫ x in Ds, ‖W1p.gradient (v₁ - v₂) x‖ := integral_const_mul _ _
        _ = Lg * ‖W1p.gradient (v₁ - v₂)‖ := by
            congr 1
            exact (L1.norm_eq_integral_norm (W1p.gradient (v₁ - v₂))).symm
        _ ≤ Lg * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_left (W1p.norm_gradient_le _) hLg0
    exact hlip.continuous
  have hEL_w1p0 : ∀ v ∈ w1p0Submodule volume D 1, Λ v = 0 := by
    have hclosed : IsClosed {v : W1p volume D 1 | Λ v = 0} :=
      isClosed_eq hΛ_cont continuous_const
    have hsub := TauCeti.w1p0Submodule_subset_of_isClosed (mu := volume) (Omega := D) (p := 1)
      hclosed fun ψ ↦ by
        change Λ (W1p.ofTestFunctionₗ volume D 1 ψ) = 0
        dsimp only [Λ]
        have hEq : (∫ x in Ds, ⟪gradient g (W1p.gradient u x),
              W1p.gradient (W1p.ofTestFunctionₗ volume D 1 ψ) x⟫_ℝ) =
            ∫ x in Ds, ⟪gradient g (W1p.gradient u x), gradient (ψ : E → ℝ) x⟫_ℝ := by
          refine integral_congr_ae ?_
          filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 1 ψ] with x hx
          rw [W1p.gradient_ofTestFunctionₗ, hx]
        rw [hEq]
        exact hEL ψ
    exact fun v hv ↦ hsub hv
  obtain ⟨Cg0, hCg0⟩ := (isCompact_closedBall (0 : E) K).exists_bound_of_continuousOn
    hg_c1.continuous.continuousOn
  have hu_en : IsInEnergyClass f D u := by
    rw [isInEnergyClass_def]
    refine (integrable_const (max Cg0 0)).mono'
      (hg_c1.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.gradient u))) ?_
    filter_upwards [hu_norm] with x hx
    exact (hCg0 _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).trans
      (le_max_left _ _)
  rw [isLocalMinimizer_def]
  refine ⟨hu_en, fun w' hw' ⟨K', hK'D, hK'c, hsupp⟩ ↦ ?_⟩
  have hmem0 : w' - u ∈ w1p0Submodule volume D 1 := by
    refine W1p.mem_w1p0Submodule_of_isCompact ENNReal.one_ne_top hK'c hK'D ?_
    have hlin : W1p.value (w' - u) = W1p.value w' - W1p.value u := by
      simp only [← W1p.valueL_apply, map_sub]
    rw [hlin]
    filter_upwards [Lp.coeFn_sub (W1p.value w') (W1p.value u), hsupp] with x h1 h2 hxK
    rw [h1, Pi.sub_apply, h2 hxK, sub_self]
  have hΛ0 : Λ (w' - u) = 0 := hEL_w1p0 (w' - u) hmem0
  have hgrad_sub : W1p.gradient (w' - u) =ᵐ[volume.restrict Ds]
      fun x ↦ W1p.gradient w' x - W1p.gradient u x := by
    have hlin : W1p.gradient (w' - u) = W1p.gradient w' - W1p.gradient u := by
      simp only [← W1p.gradientL_apply, map_sub]
    rw [hlin]
    exact Lp.coeFn_sub (W1p.gradient w') (W1p.gradient u)
  rw [splittingEnergy_def, splittingEnergy_def]
  calc
    (∫ x in Ds, g (W1p.gradient u x))
      = (∫ x in Ds, g (W1p.gradient u x)) + Λ (w' - u) := by rw [hΛ0, add_zero]
    _ = ∫ x in Ds, (g (W1p.gradient u x) +
          ⟪gradient g (W1p.gradient u x), W1p.gradient (w' - u) x⟫_ℝ) :=
        (integral_add ((isInEnergyClass_def f D u).mp hu_en) (hlin_int (w' - u))).symm
    _ ≤ ∫ x in Ds, g (W1p.gradient w' x) := by
        refine integral_mono_ae
          (((isInEnergyClass_def f D u).mp hu_en).add (hlin_int (w' - u)))
          ((isInEnergyClass_def f D w').mp hw') ?_
        filter_upwards [hgrad_sub] with x hx
        rw [hx]
        exact convex_subgradient_le hg_c1 hf_conv (W1p.gradient u x) (W1p.gradient w' x)

end LocalMinimality

/-! ### Main Hilbert–Haar existence theorem on Euclidean balls -/

/-- **Hilbert–Haar existence theorem on Euclidean balls.**
For a strictly convex $C^2$ nonnegative splitting integrand $f(Z) = \sum_{i=1}^n f_i(Z_i)$ on a
Euclidean ball $D = B_R(x_0) \subset \mathbb{R}^n$ ($n \ge 1$) with $C^2$ boundary data
$\varphi : \mathbb{R}^n \to \mathbb{R}$, there exists a Lipschitz constant $K \ge 0$, a
$K$-Lipschitz function $w$ on $\overline{B_R(x_0)}$ with $w = \varphi$ on $\partial B_R(x_0)$, and
its Sobolev representative $u \in W^{1,1}(D)$ satisfying:
1. global a.e. gradient bound $\|\nabla u\| \le K$ on $D$;
2. boundary maximum principle $\sup_{\overline{B_R(x_0)}} |w| \le M$ whenever
   $\sup_{\partial B_R(x_0)} |\varphi| \le M$;
3. zero-trace Dirichlet condition $u_p - \varphi_p \in W^{1,p}_0(D)$ for every $1 \le p < \infty$;
4. local minimality `IsLocalMinimizer f D u`;
5. energy comparison $J[u, D] \le \int_D f(\nabla \varphi)\,dx$. -/
theorem exists_hilbertHaar_minimizer_ball {n : ℕ} (hn : 0 < n)
    {f : Fin n → ℝ → ℝ}
    (hf0 : ∀ i t, 0 ≤ f i t) (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    (hf_pos : ∀ i t, 0 < deriv (deriv (f i)) t)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ) :
    let D : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
    ∃ (K : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ) (u : W1p volume D 1),
      0 ≤ K ∧
      LipschitzOnWith K.toNNReal w (Metric.closedBall x₀ R) ∧
      (∀ x ∈ Metric.sphere x₀ R, w x = φ x) ∧
      W1p.value u =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] w ∧
      (∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient u x‖ ≤ K) ∧
      (∀ M : ℝ, (∀ y ∈ Metric.sphere x₀ R, |φ y| ≤ M) →
        ∀ x ∈ Metric.closedBall x₀ R, |w x| ≤ M) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ (∞ : ℝ≥0∞) →
        ∀ (u_p φ_p : W1p volume D p),
          W1p.value u_p =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] w →
          W1p.value φ_p =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] φ →
          u_p - φ_p ∈ w1p0Submodule volume D p) ∧
      IsLocalMinimizer f D u ∧
      splittingEnergy f D u ≤
        ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
          splittingIntegrand f (gradient φ x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let D : Opens E := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  let Ds : Set E := D
  let g : E → ℝ := splittingIntegrand f
  have hg0 : ∀ Z, 0 ≤ g Z := splittingIntegrand_nonneg hf0
  have hg_c2 : ContDiff ℝ 2 g := contDiff_splittingIntegrand hf_c2
  have hg_c1 : ContDiff ℝ 1 g := hg_c2.of_le (by norm_num)
  have hg_strict : StrictConvexOn ℝ univ g :=
    strictConvexOn_splittingIntegrand fun i ↦
      strictConvexOn_of_deriv2_pos convex_univ (hf_c2 i).continuous.continuousOn
        (fun t _ ↦ hf_pos i t)
  obtain ⟨K, hK0, hφ_lip, hslope⟩ := bounded_slope_condition_ball_and_lipschitz hR hφ
  obtain ⟨w, hw_lip, hw_bdry, hw_min_K, hw_uniq_K⟩ :=
    existsUnique_lipschitz_minimizer_ball hn hg0 hg_c2 hg_strict hR hK0 hφ_lip
  obtain ⟨u, hu_val, hu_grad, hu_norm⟩ := exists_w1p_of_lipschitzOn_closedBall hR 1 hK0 hw_lip
  -- Every L ≥ K minimizer coincides with w on closedBall x₀ R
  have hw_min_all : ∀ L : ℝ, K ≤ L → ∀ v : E → ℝ,
      LipschitzOnWith L.toNNReal v (Metric.closedBall x₀ R) →
      (∀ x ∈ Metric.sphere x₀ R, v x = φ x) →
      (∫ x in Ds, g (gradient w x)) ≤ ∫ x in Ds, g (gradient v x) := by
    intro L hKL v hv_lip hv_bdry
    have hL0 : 0 ≤ L := hK0.trans hKL
    have hφ_lipL : LipschitzOnWith L.toNNReal φ (Metric.closedBall x₀ R) :=
      hφ_lip.weaken (Real.toNNReal_le_toNNReal hKL)
    obtain ⟨wL, hwL_lip, hwL_bdry, hwL_min, hwL_uniq⟩ :=
      existsUnique_lipschitz_minimizer_ball hn hg0 hg_c2 hg_strict hR hL0 hφ_lipL
    have hwL_bdry_lip : ∀ x ∈ Metric.closedBall x₀ R, ∀ y ∈ Metric.sphere x₀ R,
        |wL x - wL y| ≤ K * ‖x - y‖ := by
      intro x hx y hy
      obtain ⟨p_lo, p_hi, hp_lo, hp_hi, hpi⟩ := hslope y hy
      have hlo := affine_le_minimizer hg_c1 hg_strict.convexOn hR hL0 hwL_lip hwL_bdry hwL_uniq
        (φ y - ⟪p_lo, y⟫_ℝ) (hp_lo.trans hKL)
        (fun z hz ↦ by
          have h1 := (hpi z hz).1
          rw [inner_sub_right] at h1
          linarith) x hx
      have hhi := minimizer_le_affine hg_c1 hg_strict.convexOn hR hL0 hwL_lip hwL_bdry hwL_uniq
        (φ y - ⟪p_hi, y⟫_ℝ) (hp_hi.trans hKL)
        (fun z hz ↦ by
          have h2 := (hpi z hz).2
          rw [inner_sub_right] at h2
          linarith) x hx
      rw [hwL_bdry y hy, abs_le]
      have hb_lo : |⟪p_lo, x - y⟫_ℝ| ≤ K * ‖x - y‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hp_lo (norm_nonneg _))
      have hb_hi : |⟪p_hi, x - y⟫_ℝ| ≤ K * ‖x - y‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hp_hi (norm_nonneg _))
      rw [inner_sub_right] at hb_lo hb_hi
      exact ⟨by linarith [(abs_le.mp hb_lo).1], by linarith [(abs_le.mp hb_hi).2]⟩
    have hwL_lipK : LipschitzOnWith K.toNNReal wL (Metric.closedBall x₀ R) :=
      haar_lipschitz_K_of_boundary_bound hg_c1 hR hK0 hL0 hwL_lip hwL_bdry hwL_min hwL_uniq
        hwL_bdry_lip
    have hJw_le_JwL : (∫ x in Ds, g (gradient w x)) ≤ ∫ x in Ds, g (gradient wL x) :=
      hw_min_K wL hwL_lipK hwL_bdry
    exact hJw_le_JwL.trans (hwL_min v hv_lip hv_bdry)
  -- Maximum principle
  have hmax_princ : ∀ M : ℝ, (∀ y ∈ Metric.sphere x₀ R, |φ y| ≤ M) →
      ∀ x ∈ Metric.closedBall x₀ R, |w x| ≤ M := by
    intro M hM x hx
    have hlo := affine_le_minimizer hg_c1 hg_strict.convexOn hR hK0 hw_lip hw_bdry hw_uniq_K
      (-M) (p := 0) (by simpa using hK0)
      (fun y hy ↦ by simp only [inner_zero_left, add_zero]; linarith [(abs_le.mp (hM y hy)).1]) x hx
    have hhi := minimizer_le_affine hg_c1 hg_strict.convexOn hR hK0 hw_lip hw_bdry hw_uniq_K
      M (p := 0) (by simpa using hK0)
      (fun y hy ↦ by simp only [inner_zero_left, add_zero]; linarith [(abs_le.mp (hM y hy)).2]) x hx
    simp only [inner_zero_left, add_zero] at hlo hhi
    exact abs_le.mpr ⟨hlo, hhi⟩
  -- Zero-trace in W^{1,p}_0(D) for all 1 ≤ p < ∞
  have htrace : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ (∞ : ℝ≥0∞) →
      ∀ (u_p φ_p : W1p volume D p),
        W1p.value u_p =ᵐ[volume.restrict Ds] w →
        W1p.value φ_p =ᵐ[volume.restrict Ds] φ →
        u_p - φ_p ∈ w1p0Submodule volume D p := by
    intro p _ hp u_p φ_p hup hφp
    have hsub_lip : LipschitzOnWith (2 * K).toNNReal (fun x ↦ w x - φ x)
        (Metric.closedBall x₀ R) := by
      refine (hw_lip.sub hφ_lip).weaken ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hK0,
        Real.coe_toNNReal _ (by linarith)]
      linarith
    have hval_sub : W1p.value (u_p - φ_p) =ᵐ[volume.restrict Ds] fun x ↦ w x - φ x := by
      have hlin : W1p.value (u_p - φ_p) = W1p.value u_p - W1p.value φ_p := by
        simp only [← W1p.valueL_apply, map_sub]
      rw [hlin]
      filter_upwards [Lp.coeFn_sub (W1p.value u_p) (W1p.value φ_p), hup, hφp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    exact mem_w1p0Submodule_of_lipschitzOn_sphere_eq_zero hR hp (by linarith) hsub_lip
      (fun x hx ↦ sub_eq_zero.mpr (hw_bdry x hx)) hval_sub
  -- Euler–Lagrange and local minimality
  have hEL : ∀ ψ : 𝓓(D, ℝ),
      ∫ x in Ds, ⟪gradient g (W1p.gradient u x), gradient (ψ : E → ℝ) x⟫_ℝ = 0 :=
    fun ψ ↦ eulerLagrange_testFunction_of_lipschitz_min hg_c2 hR hK0 hw_lip hw_bdry hw_min_all
      hu_val hu_grad hu_norm ψ
  have hloc_min : IsLocalMinimizer f D u :=
    isLocalMinimizer_of_eulerLagrange_testFunction hf_c2 hg_strict.convexOn hu_norm hEL
  -- Energy comparison with φ
  have henergy : splittingEnergy f D u ≤ ∫ x in Ds, splittingIntegrand f (gradient φ x) := by
    rw [splittingEnergy_def]
    have heq : (∫ x in Ds, g (W1p.gradient u x)) = ∫ x in Ds, g (gradient w x) :=
      integral_congr_ae (by filter_upwards [hu_grad] with x hx; rw [hx])
    rw [heq]
    exact hw_min_K φ hφ_lip (fun _ _ ↦ rfl)
  exact ⟨K, w, u, hK0, hw_lip, hw_bdry, hu_val, hu_norm, hmax_princ, htrace, hloc_min, henergy⟩

end Papers.arxiv_2301_01072
