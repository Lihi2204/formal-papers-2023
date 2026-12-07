module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xintai Chen, Biqian Feng, Yongpeng Wu,
   Derrick Wing Kwan Ng, Robert Schober, "Joint Beamforming and Antenna Movement Design for
   Moveable Antenna Systems Based on Statistical CSI", arXiv:2308.06720 (v2),
   https://arxiv.org/abs/2308.06720v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

import PaperLib.Optimization.GameTheory.VariationalInequality
import PaperLib.Optimization.SuccessiveConvex.Stationarity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Closed Convex Hilbert-Space Projection and Smooth Descent Lemmas

Hilbert-space projection helpers (`convexProj`, `convexProj_mem`, `convexProj_vi`,
`eq_convexProj`, `convexProj_self`, `norm_convexProj_sub`, `continuous_grad_convexProj`)
delegating to `GameTheory.hilbertProjection`, smooth Lipschitz-gradient descent bound
(`smooth_mvt_bound`), Young's squared-norm inequality (`norm_sq_add_young`), and the threshold
upcrossing lemma (`tendsto_zero_of_summable_mul_of_lipschitz`) delegating to
`Optimization.tendsto_zero_of_summable_mul_of_lipschitz`, used in the CSSCA convergence proofs
(`arXiv:2308.06720v2`, Section IV-C).
-/

public section
namespace Papers.arxiv_2308_06720
open scoped InnerProductSpace
noncomputable section

section Helpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

section Proj
variable {C : Set E} (h1 : C.Nonempty) (h2 : Convex ℝ C) (h3 : IsClosed C)

/-- Hilbert-space metric projection onto a nonempty closed convex set `C`. -/
noncomputable def convexProj (u : E) : E :=
  GameTheory.hilbertProjection C h1 h3.isComplete h2 u

lemma convexProj_mem (u : E) : convexProj h1 h2 h3 u ∈ C :=
  GameTheory.hilbertProjection_mem C h1 h3.isComplete h2 u

lemma convexProj_vi (u : E) {w : E} (hw : w ∈ C) :
    ⟪u - convexProj h1 h2 h3 u, w - convexProj h1 h2 h3 u⟫_ℝ ≤ 0 :=
  GameTheory.inner_hilbertProjection_le_zero h1 h3.isComplete h2 u hw

lemma eq_convexProj {u v : E} (hv : v ∈ C) (hvi : ∀ w ∈ C, ⟪u - v, w - v⟫_ℝ ≤ 0) :
    v = convexProj h1 h2 h3 u :=
  (GameTheory.eq_hilbertProjection_iff h1 h3.isComplete h2).mpr ⟨hv, hvi⟩

lemma convexProj_self {z : E} (hz : z ∈ C) : convexProj h1 h2 h3 z = z :=
  GameTheory.hilbertProjection_eq_self h1 h3.isComplete h2 hz

lemma norm_convexProj_sub (u v : E) :
    ‖convexProj h1 h2 h3 u - convexProj h1 h2 h3 v‖ ≤ ‖u - v‖ :=
  le_of_eq_of_le (dist_eq_norm _ _).symm
    (((GameTheory.lipschitzWith_one_hilbertProjection
        C h1 h3.isComplete h2).dist_le_mul u v).trans_eq
      (by rw [NNReal.coe_one, one_mul, dist_eq_norm]))

lemma continuous_grad_convexProj {f : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖) :
    Continuous (fun z ↦ gradient f (convexProj h1 h2 h3 z)) :=
  (LipschitzWith.of_dist_le_mul (K := (⟨L, hL⟩ : NNReal)) fun y z ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact (hlip _ (convexProj_mem h1 h2 h3 y) _ (convexProj_mem h1 h2 h3 z)).trans
      (mul_le_mul_of_nonneg_left (norm_convexProj_sub h1 h2 h3 y z) hL)).continuous
end Proj

theorem smooth_mvt_bound {C : Set E} (hC : Convex ℝ C) {f : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hdiff : ∀ z ∈ C, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤ L * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ_m : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ C := fun t ht ↦ by
    rw [show γ t = (1 - t) • x + t • y by dsimp [γ]; module]
    exact hC hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hφ_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ f (γ s)) ⟪gradient f (γ t), y - x⟫_ℝ t := fun t ht ↦ by
    have hγd : HasDerivAt γ (y - x) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      HasFDerivAt.comp_hasDerivAt t (hdiff (γ t) (hγ_m t ht)).hasGradientAt.hasFDerivAt hγd
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ f (γ s)) _ zero_lt_one
    (fun t ht ↦ (hφ_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ_d t (Set.Ioo_subset_Icc_self ht))
  rw [sub_zero, div_one, show γ 1 = y by simp [γ], show γ 0 = x by simp [γ]] at hslope
  have hLip := hlip (γ c) (hγ_m c (Set.Ioo_subset_Icc_self hc)) x hx
  rw [show ‖γ c - x‖ = c * ‖y - x‖ by simp [γ, norm_smul, Real.norm_of_nonneg hc.1.le]] at hLip
  rw [← hslope, ← inner_sub_left]; exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (hLip.trans (mul_le_mul_of_nonneg_left
      (by nlinarith [hc.2, norm_nonneg (y - x)]) hL)) (norm_nonneg _)).trans (by ring_nf; rfl))

omit [CompleteSpace E] in
theorem norm_sq_add_young {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1) (a b : E) :
    ‖a + b‖ ^ 2 ≤ (1 + τ / 2) * ‖a‖ ^ 2 + (3 / τ) * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real]
  suffices 2 * τ * (‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2) ≤
      2 * τ * ((1 + τ / 2) * ‖a‖ ^ 2) + 6 * ‖b‖ ^ 2 by
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (by positivity)
    field_simp [hτ_pos.ne']; ring
  nlinarith [sq_nonneg (τ * ‖a‖ - 2 * ‖b‖),
    mul_nonneg (sub_nonneg.mpr hτ_le) (sq_nonneg ‖b‖),
    mul_nonneg hτ_pos.le (sub_nonneg.mpr (real_inner_le_norm a b))]

end Helpers

/-- **Real-sequence threshold-upcrossing convergence lemma**: if `d r ≥ 0`, `γ r ≥ 0` satisfies
`∑ γ r = ∞` and `γ r → 0`, `∑ γ r * u r ^ 2 < ∞`, `d r - u r → 0`, and
`|d (r + 1) - d r| ≤ L * γ r`, then `d r → 0`. -/
theorem tendsto_zero_of_summable_mul_of_lipschitz
    {d u γ : ℕ → ℝ} (hd_nonneg : ∀ r, 0 ≤ d r) (hγ_nonneg : ∀ r, 0 ≤ γ r)
    (hγ_ns : ¬ Summable γ) (hγ_zero : Filter.Tendsto γ Filter.atTop (nhds 0))
    (hu_sum : Summable (fun r ↦ γ r * u r ^ 2))
    (hdu : Filter.Tendsto (fun r ↦ d r - u r) Filter.atTop (nhds 0))
    {L : ℝ} (hL : 0 ≤ L) (hd_lip : ∀ r, |d (r + 1) - d r| ≤ L * γ r) :
    Filter.Tendsto d Filter.atTop (nhds 0) :=
  Optimization.tendsto_zero_of_summable_mul_of_lipschitz
    hd_nonneg hγ_nonneg hγ_ns hγ_zero hu_sum hdu hL hd_lip

end
end Papers.arxiv_2308_06720
