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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_15659.AuxiliaryGeometry
public import Papers.arxiv_2305_15659.Defs
public import Papers.arxiv_2305_15659.TaylorCalculus
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Randomly Smoothed Perturbation Step, Proximity, and Trace Gradient

This module develops the one-step and multi-step deterministic guarantees and the uniform-sphere
expected trace-gradient estimate for the Randomly Smoothed Perturbation algorithm (`rsStep`,
`rsIterate`).

## Main declarations

- `Papers.arxiv_2305_15659.rsPerturbDir`: projected perturbation direction
  `Proj_{∇f(x)}^⊥ ∇f(x + ρ g)` for a unit-sphere sample `g`.
- `Papers.arxiv_2305_15659.inner_rsPerturbDir_gradient_eq_zero` and
  `Papers.arxiv_2305_15659.norm_rsPerturbDir_le`: orthogonality to `∇f(x)` and Lipschitz bound
  `‖rsPerturbDir f ρ x g‖ ≤ β ρ`.
- `Papers.arxiv_2305_15659.rsIterate_stay_near`: neighborhood, suboptimality, gradient-norm,
  and distance-to-`Φ` bounds across all `T` iterates of Randomly Smoothed Perturbation starting in
  the invariant sublevel basin.
- `Papers.arxiv_2305_15659.rs_trace_gradient_expectation`: uniform-sphere expectation estimate
  relating `𝔼_g[DΦ(x) v_t]` to `(1 / 2) ρ² • DΦ(Φ(x)) (∇ tr̄(Φ(x)))`.

## Source correspondence

- Perturbation direction bound:
  `main_ICML.tex` (Appendix B, lines 933--938, `arXiv:2305.15659v1`).
- Iterate proximity bounds:
  `main_ICML.tex` (Appendix B, lines 942--947, `arXiv:2305.15659v1`).
- Expected directional trace gradient: `main_ICML.tex` (Appendix B, lines 949--954, and Appendix
  D.5,
  lines 1255--1283, `arXiv:2305.15659v1`).

## Formalization Notes

None.
-/

open Filter MeasureTheory Metric Set Topology
open scoped Gradient RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

section PerturbationDirection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Projected perturbation direction `v_t = Proj_{∇f(x)}^⊥ ∇f(x + ρ g)` used in the
small-gradient regime of Randomly Smoothed Perturbation. -/
@[expose] def rsPerturbDir (f : E → ℝ) (ρ : ℝ) (x : E) (g : Metric.sphere (0 : E) 1) : E :=
  projPerp (gradient f x) (gradient f (x + ρ • (g : E)))

/-- Unfolding lemma for `rsPerturbDir`. -/
theorem rsPerturbDir_def (f : E → ℝ) (ρ : ℝ) (x : E) (g : Metric.sphere (0 : E) 1) :
    rsPerturbDir f ρ x g = projPerp (gradient f x) (gradient f (x + ρ • (g : E))) :=
  rfl

/-- `rsPerturbDir f ρ x g` is orthogonal to `∇f(x)`. -/
theorem inner_rsPerturbDir_gradient_eq_zero
    (f : E → ℝ) (ρ : ℝ) (x : E) (g : Metric.sphere (0 : E) 1) :
    ⟪rsPerturbDir f ρ x g, gradient f x⟫ = 0 := by
  rw [rsPerturbDir_def, inner_projPerp_right]

/-- Under `β`-Lipschitzness of `∇f` on `Metric.thickening ζ XStar`, the norm of the projected
perturbation direction `rsPerturbDir f ρ x g` is at most `β * ρ` whenever `0 ≤ ρ` and both `x` and
`x + ρ • g` lie in `Metric.thickening ζ XStar`. -/
theorem norm_rsPerturbDir_le
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (sb : SmoothnessBounds f Φ XStar ζ)
    {ρ : ℝ} {x : E} (hρ : 0 ≤ ρ)
    (hx : x ∈ Metric.thickening ζ XStar)
    (g : Metric.sphere (0 : E) 1)
    (hxρ : x + ρ • (g : E) ∈ Metric.thickening ζ XStar) :
    ‖rsPerturbDir f ρ x g‖ ≤ sb.beta * ρ := by
  have hsub : rsPerturbDir f ρ x g =
      projPerp (gradient f x) (gradient f (x + ρ • (g : E)) - gradient f x) := by
    rw [rsPerturbDir_def, projPerp_sub, projPerp_self, sub_zero]
  rw [hsub]
  calc
    ‖projPerp (gradient f x) (gradient f (x + ρ • (g : E)) - gradient f x)‖
        ≤ ‖gradient f (x + ρ • (g : E)) - gradient f x‖ := norm_projPerp_le _ _
    _ ≤ sb.beta * ‖(x + ρ • (g : E)) - x‖ := sb.lipschitz_gradient _ hxρ _ hx
    _ = sb.beta * ρ := by
        rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere g, mul_one,
          Real.norm_of_nonneg hρ]

end PerturbationDirection

section StayNearIterates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma rpow_five_halves_of_pos {b : ℝ} (hb : 0 < b) :
    b ^ (5 / 2 : ℝ) = b ^ 2 * Real.sqrt b := by
  have hsplit : (5 / 2 : ℝ) = (2 : ℝ) + (1 / 2 : ℝ) := by norm_num
  rw [hsplit, Real.rpow_add hb, Real.rpow_two, ← Real.sqrt_eq_rpow]

/-- If `x ∈ Metric.thickening ζ XStar` and both `x` and `y` lie inside `Metric.ball (Φ x) ζ`,
then the connecting line segment stays inside `Metric.thickening ζ XStar`. -/
theorem segment_subset_thickening_of_ball_Phi
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    {x y : E} (hx : x ∈ Metric.thickening ζ XStar)
    (hx_lt : ‖x - Φ x‖ < ζ) (hy_lt : ‖y - Φ x‖ < ζ) :
    segment ℝ x y ⊆ Metric.thickening ζ XStar :=
  ((convex_ball (Φ x) ζ).segment_subset
    (by simpa only [mem_ball, dist_eq_norm] using hx_lt)
    (by simpa only [mem_ball, dist_eq_norm] using hy_lt)).trans
    (Metric.ball_subset_thickening (hnb.Phi_mem_xStar x hx) ζ)

private lemma stay_near_step_of_norm_le
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x v : E} {η V : ℝ}
    (hx : x ∈ Metric.thickening ζ XStar)
    (hη_pos : 0 < η) (hη_beta : η ≤ 1 / sb.beta) (hη_alpha : η ≤ 2 / α)
    (hV_nn : 0 ≤ V) (hv_le : ‖v‖ ≤ V) (horth : ⟪v, gradient f x⟫ = 0)
    (hsublevel : f x - f (Φ x) ≤ (2 * sb.beta / α) * η * V ^ 2)
    (hstep_rad :
      (2 / α) * (1 + sb.beta * η) * Real.sqrt (sb.beta * η) * V + η * V < ζ) :
    let xPlus := x - η • (gradient f x + v)
    xPlus ∈ Metric.thickening ζ XStar ∧
    f xPlus - f (Φ xPlus) ≤ (2 * sb.beta / α) * η * V ^ 2 := by
  intro xPlus
  have hα_pos : 0 < α := hnb.alpha_pos
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  obtain ⟨hdist_sqrt, _, _, hgrad_dist, _, _⟩ := local_pl_and_lipschitz_bounds hnb sb hx
  have hdist_le : ‖x - Φ x‖ ≤ (2 / α) * Real.sqrt (sb.beta * η) * V := by
    have hrew : (2 * sb.beta / α) * η * V ^ 2 = (2 / α) * ((sb.beta * η) * V ^ 2) := by ring
    have hsq : Real.sqrt (2 / α) * Real.sqrt (2 / α) = 2 / α :=
      Real.mul_self_sqrt (by positivity)
    calc
      ‖x - Φ x‖ ≤ Real.sqrt (2 / α) * Real.sqrt (f x - f (Φ x)) := hdist_sqrt
      _ ≤ Real.sqrt (2 / α) * Real.sqrt ((2 * sb.beta / α) * η * V ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsublevel) (Real.sqrt_nonneg _)
      _ = (2 / α) * Real.sqrt (sb.beta * η) * V := by
          rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq hV_nn]
          linear_combination Real.sqrt (sb.beta * η) * V * hsq
  have hx_lt_zeta : ‖x - Φ x‖ < ζ := by
    have : 0 ≤ (2 / α) * (sb.beta * η) * Real.sqrt (sb.beta * η) * V + η * V := by positivity
    linarith
  have hxPlus_lt_zeta : ‖xPlus - Φ x‖ < ζ := by
    have hsplit : xPlus - Φ x = (x - Φ x) - η • gradient f x - η • v := by
      dsimp [xPlus]; rw [smul_add]; abel
    have h1 : ‖xPlus - Φ x‖ ≤ ‖x - Φ x‖ + ‖η • gradient f x‖ + ‖η • v‖ := by
      rw [hsplit]
      linarith [norm_sub_le (x - Φ x - η • gradient f x) (η • v),
        norm_sub_le (x - Φ x) (η • gradient f x)]
    have h2 : ‖η • gradient f x‖ ≤ η * (sb.beta * ‖x - Φ x‖) := by
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
      exact mul_le_mul_of_nonneg_left hgrad_dist hη_pos.le
    have h3 : ‖η • v‖ ≤ η * V := by
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
      exact mul_le_mul_of_nonneg_left hv_le hη_pos.le
    have h4 := mul_le_mul_of_nonneg_left hdist_le (by positivity : 0 ≤ 1 + sb.beta * η)
    linarith
  have hseg := segment_subset_thickening_of_ball_Phi hnb hx hx_lt_zeta hxPlus_lt_zeta
  have hv_sq : ‖v‖ ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv_le 2
  have hdesc : f xPlus ≤
      f x - (1 / 2) * η * ‖gradient f x‖ ^ 2 + (sb.beta * η ^ 2 / 2) * V ^ 2 := by
    linarith [perturbed_descent_step hnb sb hη_pos hη_beta horth hseg,
      mul_le_mul_of_nonneg_left hv_sq (by positivity : 0 ≤ sb.beta * η ^ 2 / 2)]
  refine ⟨hseg (right_mem_segment ℝ x xPlus), ?_⟩
  rw [f_Phi_eq_of_segment_mem hnb hseg]
  by_cases hcase : ‖gradient f x‖ ^ 2 ≤ 2 * sb.beta * η * V ^ 2
  · have hpl_x : f x - f (Φ x) ≤ (sb.beta / α) * η * V ^ 2 := by
      calc
        f x - f (Φ x) ≤ (1 / (2 * α)) * ‖gradient f x‖ ^ 2 := hnb.local_pl x hx
        _ ≤ (1 / (2 * α)) * (2 * sb.beta * η * V ^ 2) :=
            mul_le_mul_of_nonneg_left hcase (by positivity)
        _ = (sb.beta / α) * η * V ^ 2 := by field_simp [hα_pos.ne']
    have hη_mul : η * α ≤ 2 := (le_div_iff₀ hα_pos).mp hη_alpha
    have hextra : (sb.beta * η ^ 2 / 2) * V ^ 2 ≤ (sb.beta / α) * η * V ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg V)
      rw [div_le_iff₀ two_pos]
      have hrew : (sb.beta / α) * η * 2 = (sb.beta * η * 2) / α := by ring
      rw [hrew, le_div_iff₀ hα_pos]
      nlinarith [mul_pos hβ_pos hη_pos]
    have hnn_grad : 0 ≤ (1 / 2) * η * ‖gradient f x‖ ^ 2 := by positivity
    have htwo : 2 * (sb.beta / α * η * V ^ 2) = (2 * sb.beta / α) * η * V ^ 2 := by ring
    linarith
  · push Not at hcase
    have hdrop : (sb.beta * η ^ 2 / 2) * V ^ 2 - (1 / 2) * η * ‖gradient f x‖ ^ 2 ≤ 0 := by
      nlinarith [hη_pos, hcase]
    linarith

/-- Inside `Metric.thickening ζ XStar`, the invariant basin bound
`f x - f (Φ x) ≤ (2 * β ^ 3 / α) * η * ρ ^ 2` implies `‖∇f(x)‖ ≤ eps0` and
`‖x - Φ x‖ ≤ (1 / α) * eps0` when `eps0 = (2 * β ^ (5 / 2) / α) * √η * ρ`. -/
theorem norm_gradient_and_dist_le_of_sublevel
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {η ρ eps0 : ℝ} {x : E}
    (hη_pos : 0 < η) (hρ_nn : 0 ≤ ρ)
    (heps0 : eps0 = (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ)
    (hx : x ∈ Metric.thickening ζ XStar)
    (hsub : f x - f (Φ x) ≤ (2 * sb.beta ^ 3 / α) * η * ρ ^ 2) :
    ‖gradient f x‖ ≤ eps0 ∧ ‖x - Φ x‖ ≤ (1 / α) * eps0 := by
  have hα_pos : 0 < α := hnb.alpha_pos
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  obtain ⟨_, _, hdist_grad, _, _, hgrad_sqrt⟩ := local_pl_and_lipschitz_bounds hnb sb hx
  have heps0_alt : eps0 = (2 * (sb.beta ^ 2 * Real.sqrt sb.beta) / α) * Real.sqrt η * ρ := by
    rw [heps0, rpow_five_halves_of_pos hβ_pos]
  have heps0_nn : 0 ≤ eps0 := by rw [heps0_alt]; positivity
  have heps0_sq :
      eps0 ^ 2 = (2 * sb.beta ^ 2 / α) * ((2 * sb.beta ^ 3 / α) * η * ρ ^ 2) := by
    rw [heps0_alt]
    have hsq_β : Real.sqrt sb.beta * Real.sqrt sb.beta = sb.beta := Real.mul_self_sqrt hβ_pos.le
    have hsq_η : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη_pos.le
    calc
      ((2 * (sb.beta ^ 2 * Real.sqrt sb.beta) / α) * Real.sqrt η * ρ) ^ 2
          = (4 * sb.beta ^ 4 / α ^ 2) * (Real.sqrt sb.beta * Real.sqrt sb.beta) *
              (Real.sqrt η * Real.sqrt η) * ρ ^ 2 := by ring
      _ = (4 * sb.beta ^ 4 / α ^ 2) * sb.beta * η * ρ ^ 2 := by rw [hsq_β, hsq_η]
      _ = (2 * sb.beta ^ 2 / α) * ((2 * sb.beta ^ 3 / α) * η * ρ ^ 2) := by ring
  have hgrad : ‖gradient f x‖ ≤ eps0 := by
    calc
      ‖gradient f x‖
          ≤ Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x - f (Φ x)) := hgrad_sqrt
      _ ≤ Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt ((2 * sb.beta ^ 3 / α) * η * ρ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((2 * sb.beta ^ 2 / α) * ((2 * sb.beta ^ 3 / α) * η * ρ ^ 2)) :=
          (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (eps0 ^ 2) := by rw [← heps0_sq]
      _ = eps0 := Real.sqrt_sq heps0_nn
  exact ⟨hgrad, hdist_grad.trans (mul_le_mul_of_nonneg_left hgrad (by positivity))⟩

/-- One-step basin preservation for `rsStep` starting from a point `x ∈ Metric.thickening ζ XStar`
in the invariant sublevel set `f x - f (Φ x) ≤ (2 * β ^ 3 / α) * η * ρ ^ 2`. -/
theorem rsStep_stay_near_of_basin
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {η η' ρ eps0 : ℝ} {x : E}
    (hη_pos : 0 < η) (hη_beta : η ≤ 1 / sb.beta) (hη_alpha : η ≤ 2 / α)
    (hρ_nn : 0 ≤ ρ)
    (heps0 : eps0 = (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ)
    (hrad :
      (2 / α) * (1 + sb.beta * η) * Real.sqrt (sb.beta * η) * (sb.beta * ρ) +
        η * (sb.beta * ρ) + ρ < ζ)
    (hx : x ∈ Metric.thickening ζ XStar)
    (hbasin : f x - f (Φ x) ≤ (2 * sb.beta ^ 3 / α) * η * ρ ^ 2)
    (g : Metric.sphere (0 : E) 1) :
    let xPlus := rsStep f η η' ρ eps0 x g
    xPlus ∈ Metric.thickening ζ XStar ∧
    f xPlus - f (Φ xPlus) ≤ (2 * sb.beta ^ 3 / α) * η * ρ ^ 2 ∧
    ‖gradient f xPlus‖ ≤ eps0 ∧
    ‖xPlus - Φ xPlus‖ ≤ (1 / α) * eps0 := by
  intro xPlus
  have hα_pos : 0 < α := hnb.alpha_pos
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  obtain ⟨hgrad, _⟩ :=
    norm_gradient_and_dist_le_of_sublevel hnb sb hη_pos hρ_nn heps0 hx hbasin
  have hV_nn : 0 ≤ sb.beta * ρ := mul_nonneg hβ_pos.le hρ_nn
  have hsub_V : f x - f (Φ x) ≤ (2 * sb.beta / α) * η * (sb.beta * ρ) ^ 2 := by
    linarith [hbasin, (by ring : (2 * sb.beta ^ 3 / α) * η * ρ ^ 2 =
      (2 * sb.beta / α) * η * (sb.beta * ρ) ^ 2)]
  have hx_dist : ‖x - Φ x‖ ≤ (2 / α) * Real.sqrt (sb.beta * η) * (sb.beta * ρ) := by
    have hd1 := (local_pl_and_lipschitz_bounds hnb sb hx).1
    have hrew : (2 * sb.beta / α) * η * (sb.beta * ρ) ^ 2 =
        (2 / α) * ((sb.beta * η) * (sb.beta * ρ) ^ 2) := by ring
    have hsq : Real.sqrt (2 / α) * Real.sqrt (2 / α) = 2 / α :=
      Real.mul_self_sqrt (by positivity)
    calc
      ‖x - Φ x‖ ≤ Real.sqrt (2 / α) * Real.sqrt (f x - f (Φ x)) := hd1
      _ ≤ Real.sqrt (2 / α) * Real.sqrt ((2 * sb.beta / α) * η * (sb.beta * ρ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub_V) (Real.sqrt_nonneg _)
      _ = (2 / α) * Real.sqrt (sb.beta * η) * (sb.beta * ρ) := by
          rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq hV_nn]
          linear_combination Real.sqrt (sb.beta * η) * (sb.beta * ρ) * hsq
  have hxρ_mem : x + ρ • (g : E) ∈ Metric.thickening ζ XStar := by
    apply Metric.ball_subset_thickening (hnb.Phi_mem_xStar x hx) ζ
    rw [mem_ball, dist_eq_norm]
    have hsplit : x + ρ • (g : E) - Φ x = (x - Φ x) + ρ • (g : E) := by abel
    have hnorm_ρg : ‖ρ • (g : E)‖ = ρ := by
      rw [norm_smul, norm_eq_of_mem_sphere g, mul_one, Real.norm_of_nonneg hρ_nn]
    have hextra : 0 ≤ (2 / α) * (sb.beta * η) * Real.sqrt (sb.beta * η) * (sb.beta * ρ) +
        η * (sb.beta * ρ) := by positivity
    linarith [hsplit ▸ norm_add_le (x - Φ x) (ρ • (g : E)), hnorm_ρg]
  have hv_norm := norm_rsPerturbDir_le sb hρ_nn hx g hxρ_mem
  have hstay := stay_near_step_of_norm_le hnb sb hx hη_pos hη_beta hη_alpha hV_nn
    hv_norm (inner_rsPerturbDir_gradient_eq_zero f ρ x g) hsub_V (by linarith)
  have hxPlus_eq : xPlus = x - η • (gradient f x + rsPerturbDir f ρ x g) := by
    dsimp [xPlus]; rw [rsStep_of_le hgrad, rsPerturbDir_def]
  dsimp only at hstay
  rw [← hxPlus_eq] at hstay
  have hsub_next : f xPlus - f (Φ xPlus) ≤ (2 * sb.beta ^ 3 / α) * η * ρ ^ 2 := by
    linarith [hstay.2, (by ring : (2 * sb.beta / α) * η * (sb.beta * ρ) ^ 2 =
      (2 * sb.beta ^ 3 / α) * η * ρ ^ 2)]
  obtain ⟨hg_next, hd_next⟩ :=
    norm_gradient_and_dist_le_of_sublevel hnb sb hη_pos hρ_nn heps0 hstay.1 hsub_next
  exact ⟨hstay.1, hsub_next, hg_next, hd_next⟩

/-- Sublevel-set and proximity invariance across all iterates of Randomly Smoothed Perturbation:
when `0 < η ≤ min(1 / β, 2 / α)` and `0 ≤ ρ` are small enough relative to `ζ`, `eps0` is set to
`(2 * β ^ (5 / 2) / α) * √η * ρ`, and `x₀ ∈ Metric.thickening ζ XStar` starts in the invariant
sublevel basin `f(x₀) - f(Φ(x₀)) ≤ (2 * β ^ 3 / α) * η * ρ ^ 2`, every iterate `x_t` (`t ≤ T`)
remains in `Metric.thickening ζ XStar` and satisfies
`f(x_t) - f(Φ(x_t)) ≤ (2 * β ^ 3 / α) * η * ρ ^ 2`, `‖∇f(x_t)‖ ≤ eps0`, and
`‖x_t - Φ(x_t)‖ ≤ (1 / α) * eps0`. -/
theorem rsIterate_stay_near
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {η η' ρ eps0 : ℝ} {x0 : E} {T : ℕ}
    (hη_pos : 0 < η) (hη_beta : η ≤ 1 / sb.beta) (hη_alpha : η ≤ 2 / α)
    (hρ_nn : 0 ≤ ρ)
    (heps0 : eps0 = (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ)
    (hrad :
      (2 / α) * (1 + sb.beta * η) * Real.sqrt (sb.beta * η) * (sb.beta * ρ) +
        η * (sb.beta * ρ) + ρ < ζ)
    (hx0 : x0 ∈ Metric.thickening ζ XStar)
    (hbasin : f x0 - f (Φ x0) ≤ (2 * sb.beta ^ 3 / α) * η * ρ ^ 2)
    (gs : Fin T → Metric.sphere (0 : E) 1)
    (t : ℕ) (ht : t ≤ T) :
    let xt := rsIterate f η η' ρ eps0 x0 gs t ht
    xt ∈ Metric.thickening ζ XStar ∧
    f xt - f (Φ xt) ≤ (2 * sb.beta ^ 3 / α) * η * ρ ^ 2 ∧
    ‖gradient f xt‖ ≤ eps0 ∧
    ‖xt - Φ xt‖ ≤ (1 / α) * eps0 := by
  induction t with
  | zero =>
    dsimp only; rw [rsIterate_zero]
    obtain ⟨hg0, hd0⟩ :=
      norm_gradient_and_dist_le_of_sublevel hnb sb hη_pos hρ_nn heps0 hx0 hbasin
    exact ⟨hx0, hbasin, hg0, hd0⟩
  | succ t ih =>
    have ht_le : t ≤ T := Nat.le_of_succ_le ht
    obtain ⟨hmem_t, hsub_t, _, _⟩ := ih ht_le
    dsimp only
    rw [rsIterate_succ]
    exact rsStep_stay_near_of_basin hnb sb hη_pos hη_beta hη_alpha hρ_nn heps0 hrad
      hmem_t hsub_t (gs ⟨t, Nat.lt_of_succ_le ht⟩)

end StayNearIterates

section TraceSmoothnessHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma norm_fderiv_Phi_gradient_trace_sub_le
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (hf : ContDiffOn ℝ 4 f (Metric.thickening ζ XStar))
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x y : E} (hx : x ∈ Metric.thickening ζ XStar) (hy : y ∈ Metric.thickening ζ XStar) :
    ‖fderiv ℝ Φ x (gradient (normalizedHessianTrace f) x) -
        fderiv ℝ Φ y (gradient (normalizedHessianTrace f) y)‖ ≤
      (sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f) * ‖x - y‖ := by
  let u₁ := gradient (normalizedHessianTrace f) x
  let u₂ := gradient (normalizedHessianTrace f) y
  have hdecomp : fderiv ℝ Φ x u₁ - fderiv ℝ Φ y u₂ =
      (fderiv ℝ Φ x - fderiv ℝ Φ y) u₁ + fderiv ℝ Φ y (u₁ - u₂) := by simp [map_sub]
  rw [hdecomp]
  calc
    ‖(fderiv ℝ Φ x - fderiv ℝ Φ y) u₁ + fderiv ℝ Φ y (u₁ - u₂)‖
        ≤ ‖(fderiv ℝ Φ x - fderiv ℝ Φ y) u₁‖ + ‖fderiv ℝ Φ y (u₁ - u₂)‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ * ‖u₁‖ + ‖fderiv ℝ Φ y‖ * ‖u₁ - u₂‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ (sb.bound_d2Phi * ‖x - y‖) * sb.bound_d3f + sb.bound_dPhi * (sb.bound_d4f * ‖x - y‖) :=
        add_le_add
          (mul_le_mul (sb.lipschitz_fderiv_Phi x hx y hy)
            (norm_gradient_normalizedHessianTrace_le hf sb hx) (norm_nonneg _)
            (mul_nonneg sb.bound_d2Phi_pos.le (norm_nonneg _)))
          (mul_le_mul (sb.norm_fderiv_Phi_le y hy)
            (lipschitz_gradient_normalizedHessianTrace hf sb hx hy) (norm_nonneg _)
            sb.bound_dPhi_pos.le)
    _ = (sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f) * ‖x - y‖ := by ring

private lemma fderiv_Phi_idem_of_mem_xStar
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    {xStar : E} (hxStar : xStar ∈ XStar) :
    (fderiv ℝ Φ xStar).comp (fderiv ℝ Φ xStar) = fderiv ℝ Φ xStar := by
  have hx_mem : xStar ∈ Metric.thickening ζ XStar :=
    Metric.self_subset_thickening hnb.zeta_pos XStar hxStar
  have hPhi_diff : DifferentiableAt ℝ Φ xStar :=
    (hnb.contDiffOn_Phi.contDiffAt (Metric.isOpen_thickening.mem_nhds hx_mem)).differentiableAt
      (by norm_num)
  have hPhi_at : HasFDerivAt Φ (fderiv ℝ Φ xStar) (Φ xStar) := by
    rw [hnb.Phi_eq_self_of_mem xStar hxStar]; exact hPhi_diff.hasFDerivAt
  have hcomp : HasFDerivAt (Φ ∘ Φ) ((fderiv ℝ Φ xStar).comp (fderiv ℝ Φ xStar)) xStar :=
    hPhi_at.comp xStar hPhi_diff.hasFDerivAt
  have heq : Φ ∘ Φ =ᶠ[𝓝 xStar] Φ := by
    filter_upwards [Metric.isOpen_thickening.mem_nhds hx_mem] with z hz
    exact hnb.Phi_idem z hz
  exact (heq.hasFDerivAt_iff.mp hcomp).unique hPhi_diff.hasFDerivAt

/-- At every `xStar ∈ XStar`, `fderiv ℝ Φ xStar` is an orthogonal projection and hence has operator
norm at most `1`. -/
theorem norm_fderiv_Phi_le_one_of_mem_xStar
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {xStar : E} (hxStar : xStar ∈ XStar) :
    ‖fderiv ℝ Φ xStar‖ ≤ 1 := by
  let P := fderiv ℝ Φ xStar
  have hP_idem : P.comp P = P := fderiv_Phi_idem_of_mem_xStar hnb hxStar
  have hP_sa : P.adjoint = P :=
    (isSelfAdjoint_fderiv_Phi_of_mem_xStar hnb sb hxStar).adjoint_eq
  refine P.opNorm_le_bound zero_le_one fun v ↦ ?_
  rcases eq_or_lt_of_le (norm_nonneg (P v)) with h0 | hpos
  · linarith [norm_nonneg v]
  · have hsq : ‖P v‖ ^ 2 = ⟪P v, v⟫ := by
      calc
        ‖P v‖ ^ 2 = ⟪P v, P v⟫ := (real_inner_self_eq_norm_sq (P v)).symm
        _ = ⟪P.adjoint (P v), v⟫ := (P.adjoint_inner_left v (P v)).symm
        _ = ⟪(P.comp P) v, v⟫ := by rw [hP_sa]; rfl
        _ = ⟪P v, v⟫ := by rw [hP_idem]
    nlinarith [real_inner_le_norm (P v) v]

/-- Whenever `fderiv ℝ Φ xStar ≠ 0` at `xStar ∈ XStar`, idempotency forces `1 ≤ sb.bound_dPhi`. -/
theorem one_le_bound_dPhi_of_fderiv_Phi_ne_zero
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {xStar : E} (hxStar : xStar ∈ XStar) (hne : fderiv ℝ Φ xStar ≠ 0) :
    1 ≤ sb.bound_dPhi := by
  have hx_mem : xStar ∈ Metric.thickening ζ XStar :=
    Metric.self_subset_thickening hnb.zeta_pos XStar hxStar
  have hex : ∃ v : E, fderiv ℝ Φ xStar v ≠ 0 := by
    by_contra! h; apply hne; ext v; simp [h v]
  obtain ⟨v, hv⟩ := hex
  let w := fderiv ℝ Φ xStar v
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hv
  have hPw : fderiv ℝ Φ xStar w = w :=
    DFunLike.congr_fun (fderiv_Phi_idem_of_mem_xStar hnb hxStar) v
  have hle : ‖w‖ ≤ sb.bound_dPhi * ‖w‖ := by
    calc
      ‖w‖ = ‖fderiv ℝ Φ xStar w‖ := by rw [hPw]
      _ ≤ ‖fderiv ℝ Φ xStar‖ * ‖w‖ := (fderiv ℝ Φ xStar).le_opNorm w
      _ ≤ sb.bound_dPhi * ‖w‖ :=
          mul_le_mul_of_nonneg_right (sb.norm_fderiv_Phi_le xStar hx_mem) hw_pos.le
  nlinarith

/-- Mean-value Lipschitz bound for `Φ` along any line segment contained in
`Metric.thickening ζ XStar`. -/
theorem norm_Phi_sub_le_of_segment
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x y : E} (hseg : segment ℝ x y ⊆ Metric.thickening ζ XStar) :
    ‖Φ y - Φ x‖ ≤ sb.bound_dPhi * ‖y - x‖ := by
  let d := y - x
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Φ (x + s • d) - Φ x) (fderiv ℝ Φ (x + t • d) d) t := by
    intro t ht
    have hxt : x + t • d ∈ Metric.thickening ζ XStar := by
      apply hseg; rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
    have hPhi_d : DifferentiableAt ℝ Φ (x + t • d) :=
      (hnb.contDiffOn_Phi.contDiffAt (Metric.isOpen_thickening.mem_nhds hxt)).differentiableAt
        (by norm_num)
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    exact (hPhi_d.hasFDerivAt.comp_hasDerivAt t hline).sub_const (Φ x)
  have hB : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ sb.bound_dPhi * ‖d‖ * s) (sb.bound_dPhi * ‖d‖) t :=
    fun t ↦ by simpa using (hasDerivAt_id t).const_mul (sb.bound_dPhi * ‖d‖)
  have hfence := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp) hB
    (fun t ht ↦ by
      have hxt : x + t • d ∈ Metric.thickening ζ XStar := by
        apply hseg; rw [segment_eq_image']; exact ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
      exact ((fderiv ℝ Φ (x + t • d)).le_opNorm d).trans
        (mul_le_mul_of_nonneg_right (sb.norm_fderiv_Phi_le _ hxt) (norm_nonneg d)))
    (right_mem_Icc.mpr zero_le_one)
  have hy : x + (1 : ℝ) • d = y := by simp [d]
  simpa only [hy, mul_one] using hfence

/-- Second-order smoothness upper bound for `normalizedHessianTrace f` between two points
`y₀, y₁ ∈ XStar` joined by a line segment in `Metric.thickening ζ XStar`, with constant
`L0 = L_{∂²Φ} L_{∇³f} + L_{∂Φ} L_{∇⁴f}`. -/
theorem trace_comp_Phi_smooth_upper_bound
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {y₀ y₁ : E} (hy₀ : y₀ ∈ XStar) (hy₁ : y₁ ∈ XStar)
    (hseg : segment ℝ y₀ y₁ ⊆ Metric.thickening ζ XStar) :
    let L0 := sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f
    normalizedHessianTrace f y₁ - normalizedHessianTrace f y₀ ≤
      ⟪gradient (normalizedHessianTrace f ∘ Φ) y₀, y₁ - y₀⟫ +
        (1 / 2) * L0 * ‖y₁ - y₀‖ ^ 2 := by
  intro L0
  let ψ : E → ℝ := normalizedHessianTrace f ∘ Φ
  let d : E := y₁ - y₀
  have hy₀_mem : y₀ ∈ Metric.thickening ζ XStar := hseg (left_mem_segment ℝ y₀ y₁)
  have hψ_diff : ∀ z ∈ Metric.thickening ζ XStar, DifferentiableAt ℝ ψ z := fun z hz ↦ by
    have hPhi_z : Φ z ∈ Metric.thickening ζ XStar :=
      Metric.self_subset_thickening hnb.zeta_pos XStar (hnb.Phi_mem_xStar z hz)
    have hc3 : ContDiffAt ℝ 3 f (Φ z) :=
      (hnb.contDiffOn_f.contDiffAt (Metric.isOpen_thickening.mem_nhds hPhi_z)).of_le (by norm_num)
    exact (differentiableAt_normalizedHessianTrace hc3).comp z
      ((hnb.contDiffOn_Phi.contDiffAt (Metric.isOpen_thickening.mem_nhds hz)).differentiableAt
        (by norm_num))
  have hψ_grad : ∀ z ∈ Metric.thickening ζ XStar,
      gradient ψ z = (fderiv ℝ Φ z).adjoint (gradient (normalizedHessianTrace f) (Φ z)) := by
    intro z hz
    have hPhi_z : Φ z ∈ Metric.thickening ζ XStar :=
      Metric.self_subset_thickening hnb.zeta_pos XStar (hnb.Phi_mem_xStar z hz)
    have hc3 : ContDiffAt ℝ 3 f (Φ z) :=
      (hnb.contDiffOn_f.contDiffAt (Metric.isOpen_thickening.mem_nhds hPhi_z)).of_le (by norm_num)
    exact gradient_normalizedHessianTrace_comp_eq_adjoint
      (differentiableAt_normalizedHessianTrace hc3)
      ((hnb.contDiffOn_Phi.contDiffAt (Metric.isOpen_thickening.mem_nhds hz)).differentiableAt
        (by norm_num))
  let φ : ℝ → ℝ := fun t ↦ ψ (y₀ + t • d) - ψ y₀ - t * ⟪gradient ψ y₀, d⟫
  let B : ℝ → ℝ := fun t ↦ (1 / 2) * L0 * t ^ 2 * ‖d‖ ^ 2
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (⟪gradient ψ (y₀ + t • d), d⟫ - ⟪gradient ψ y₀, d⟫) t := by
    intro t ht
    have hzt : y₀ + t • d ∈ Metric.thickening ζ XStar := by
      apply hseg; rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
    have hline : HasDerivAt (fun s : ℝ ↦ y₀ + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add y₀
    have hc := (hψ_diff _ hzt).hasFDerivAt.comp_hasDerivAt t hline
    rw [← inner_gradient_left] at hc
    exact (hc.sub_const (ψ y₀)).sub
      (by simpa using (hasDerivAt_id t).mul_const ⟪gradient ψ y₀, d⟫)
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (L0 * t * ‖d‖ ^ 2) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact (by ring : (1 / 2) * L0 * (2 * t) * ‖d‖ ^ 2 = L0 * t * ‖d‖ ^ 2) ▸
      (hsq.const_mul ((1 / 2) * L0)).mul_const (‖d‖ ^ 2)
  have hmono : MonotoneOn (fun t ↦ B t - φ t) (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ ((hB_deriv t).fun_sub (hφ_deriv t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hB_deriv t).fun_sub
        (hφ_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have hti : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [((hB_deriv t).fun_sub (hφ_deriv t hti)).deriv]
    let z := y₀ + t • d
    have hz_seg : z ∈ segment ℝ y₀ y₁ := by rw [segment_eq_image']; exact ⟨t, hti, rfl⟩
    have hz : z ∈ Metric.thickening ζ XStar := hseg hz_seg
    have hsub_seg : segment ℝ y₀ z ⊆ Metric.thickening ζ XStar :=
      ((convex_segment y₀ y₁).segment_subset (left_mem_segment ℝ y₀ y₁) hz_seg).trans hseg
    have hPhi_z : Φ z ∈ Metric.thickening ζ XStar :=
      Metric.self_subset_thickening hnb.zeta_pos XStar (hnb.Phi_mem_xStar z hz)
    have hPhi_y0 : Φ y₀ ∈ Metric.thickening ζ XStar :=
      Metric.self_subset_thickening hnb.zeta_pos XStar (hnb.Phi_mem_xStar y₀ hy₀_mem)
    have hgrad_lip : ‖gradient ψ z - gradient ψ y₀‖ ≤ L0 * ‖z - y₀‖ := by
      rw [hψ_grad z hz, hψ_grad y₀ hy₀_mem]
      let A₁ := fderiv ℝ Φ z
      let A₂ := fderiv ℝ Φ y₀
      let u₁ := gradient (normalizedHessianTrace f) (Φ z)
      let u₂ := gradient (normalizedHessianTrace f) (Φ y₀)
      have hsplit : A₁.adjoint u₁ - A₂.adjoint u₂ =
          (A₁.adjoint - A₂.adjoint) u₁ + A₂.adjoint (u₁ - u₂) := by simp [map_sub]
      have hadj_sub : ‖A₁.adjoint - A₂.adjoint‖ = ‖A₁ - A₂‖ := by
        rw [← map_sub]; exact ContinuousLinearMap.adjoint.norm_map (A₁ - A₂)
      have hadj_norm : ‖A₂.adjoint‖ = ‖A₂‖ := ContinuousLinearMap.adjoint.norm_map A₂
      have hA2_le : ‖A₂‖ ≤ 1 := norm_fderiv_Phi_le_one_of_mem_xStar hnb sb hy₀
      have hu_lip : ‖u₁ - u₂‖ ≤ sb.bound_d4f * (sb.bound_dPhi * ‖z - y₀‖) :=
        (lipschitz_gradient_normalizedHessianTrace hnb.contDiffOn_f sb hPhi_z hPhi_y0).trans
          (mul_le_mul_of_nonneg_left (norm_Phi_sub_le_of_segment hnb sb hsub_seg)
            sb.bound_d4f_pos.le)
      rw [hsplit]
      calc
        ‖(A₁.adjoint - A₂.adjoint) u₁ + A₂.adjoint (u₁ - u₂)‖
            ≤ ‖(A₁.adjoint - A₂.adjoint) u₁‖ + ‖A₂.adjoint (u₁ - u₂)‖ := norm_add_le _ _
        _ ≤ ‖A₁ - A₂‖ * ‖u₁‖ + ‖A₂‖ * ‖u₁ - u₂‖ := by
            rw [← hadj_sub, ← hadj_norm]
            exact add_le_add (ContinuousLinearMap.le_opNorm _ _)
              (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ (sb.bound_d2Phi * ‖z - y₀‖) * sb.bound_d3f +
              1 * (sb.bound_d4f * (sb.bound_dPhi * ‖z - y₀‖)) :=
            add_le_add
              (mul_le_mul (sb.lipschitz_fderiv_Phi z hz y₀ hy₀_mem)
                (norm_gradient_normalizedHessianTrace_le hnb.contDiffOn_f sb hPhi_z)
                (norm_nonneg _) (mul_nonneg sb.bound_d2Phi_pos.le (norm_nonneg _)))
              (mul_le_mul hA2_le hu_lip (norm_nonneg _) zero_le_one)
        _ = L0 * ‖z - y₀‖ := by dsimp [L0]; ring
    have hcs : ⟪gradient ψ z, d⟫ - ⟪gradient ψ y₀, d⟫ ≤ L0 * t * ‖d‖ ^ 2 := by
      calc
        ⟪gradient ψ z, d⟫ - ⟪gradient ψ y₀, d⟫
            = ⟪gradient ψ z - gradient ψ y₀, d⟫ := (inner_sub_left _ _ _).symm
        _ ≤ ‖gradient ψ z - gradient ψ y₀‖ * ‖d‖ := real_inner_le_norm _ _
        _ ≤ (L0 * ‖z - y₀‖) * ‖d‖ := mul_le_mul_of_nonneg_right hgrad_lip (norm_nonneg d)
        _ = (L0 * (t * ‖d‖)) * ‖d‖ := by
            dsimp [z]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hti.1]
        _ = L0 * t * ‖d‖ ^ 2 := by ring
    linarith
  have h01 := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hy1_eq : y₀ + (1 : ℝ) • d = y₁ := by simp [d]
  have hψ0 : ψ y₀ = normalizedHessianTrace f y₀ := by simp [ψ, hnb.Phi_eq_self_of_mem y₀ hy₀]
  have hψ1 : ψ y₁ = normalizedHessianTrace f y₁ := by simp [ψ, hnb.Phi_eq_self_of_mem y₁ hy₁]
  simp only [B, φ, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_smul, add_zero, sub_self,
    zero_mul, one_pow, mul_one, one_mul, hy1_eq, hψ0, hψ1] at h01
  linarith

end TraceSmoothnessHelpers

section TraceGradientExpectation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Any continuous function on `Metric.sphere (0 : E) 1` into a normed group is Bochner
integrable with respect to `TauCeti.Probability.uniformSphereMeasure E`. -/
theorem integrable_uniformSphereMeasure_of_continuous
    {F : Type*} [NormedAddCommGroup F]
    {φ : Metric.sphere (0 : E) 1 → F} (hφ : Continuous φ) :
    Integrable φ (TauCeti.Probability.uniformSphereMeasure E) := by
  have _ : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  exact Integrable.of_bound hφ.aestronglyMeasurable C
    (Eventually.of_forall fun g ↦ hC g (mem_univ g))

/-- Uniform-sphere expectation estimate for the projected perturbation direction mapped through
`DΦ(x)`: when `0 ≤ ρ`, `x ∈ Metric.thickening ζ XStar`, and
`closedBall x ρ ⊆ Metric.thickening ζ XStar`, with `L₀ = L_{∂²Φ} L_{∇³f} + L_{∂Φ} L_{∇⁴f}`, the
sphere expectation of `g ↦ DΦ(x) (rsPerturbDir f ρ x g)` approximates
`(1 / 2) ρ² • DΦ(Φ(x)) (∇ tr̄(Φ(x)))` within error
`(1 / 2) * L₀ * ρ ^ 2 * ‖x - Φ(x)‖ + (1 / 6) * L₀ * ρ ^ 3`. -/
theorem rs_trace_gradient_expectation
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {ρ : ℝ} {x : E}
    (hρ : 0 ≤ ρ)
    (hx : x ∈ Metric.thickening ζ XStar)
    (hball : Metric.closedBall x ρ ⊆ Metric.thickening ζ XStar) :
    let L0 := sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f
    ‖∫ g : Metric.sphere (0 : E) 1, fderiv ℝ Φ x (rsPerturbDir f ρ x g)
          ∂TauCeti.Probability.uniformSphereMeasure E -
        ((1 / 2) * ρ ^ 2) • fderiv ℝ Φ (Φ x) (gradient (normalizedHessianTrace f) (Φ x))‖ ≤
      (1 / 2) * L0 * ρ ^ 2 * ‖x - Φ x‖ + (1 / 6) * L0 * ρ ^ 3 := by
  intro L0
  have hL0_pos : 0 < L0 :=
    add_pos (mul_pos sb.bound_d2Phi_pos sb.bound_d3f_pos)
      (mul_pos sb.bound_dPhi_pos sb.bound_d4f_pos)
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : (∫ g : Metric.sphere (0 : E) 1, fderiv ℝ Φ x (rsPerturbDir f ρ x g)
          ∂TauCeti.Probability.uniformSphereMeasure E -
        ((1 / 2) * ρ ^ 2) •
          fderiv ℝ Φ (Φ x) (gradient (normalizedHessianTrace f) (Φ x))) = 0 :=
      Subsingleton.elim _ 0
    rw [hzero, norm_zero]; positivity
  · let μ := TauCeti.Probability.uniformSphereMeasure E
    let P := fderiv ℝ Φ x
    let A₁ := fderiv ℝ (gradient f) x
    let A₂ := fderiv ℝ (fderiv ℝ (gradient f)) x
    let rem : Metric.sphere (0 : E) 1 → E := fun g ↦
      gradient f (x + ρ • (g : E)) - gradient f x - A₁ (ρ • (g : E)) -
        (1 / 2 : ℝ) • A₂ (ρ • (g : E)) (ρ • (g : E))
    have hray_mem : ∀ g : Metric.sphere (0 : E) 1, x + ρ • (g : E) ∈ Metric.closedBall x ρ := by
      intro g
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        norm_eq_of_mem_sphere g, mul_one, Real.norm_of_nonneg hρ]
    have hseg_mem : ∀ g : Metric.sphere (0 : E) 1,
        segment ℝ x (x + ρ • (g : E)) ⊆ Metric.thickening ζ XStar := fun g ↦
      ((convex_closedBall x ρ).segment_subset (mem_closedBall_self hρ) (hray_mem g)).trans hball
    have hgrad_contOn : ContinuousOn (gradient f) (Metric.thickening ζ XStar) := fun z hz ↦ by
      have hc4 : ContDiffAt ℝ 4 f z :=
        hnb.contDiffOn_f.contDiffAt (Metric.isOpen_thickening.mem_nhds hz)
      have hc1 : ContDiffAt ℝ 1 (gradient f) z := by
        simpa using TauCeti.contDiffAt_iteratedGradientChain hc4 0 (m := 1) (by norm_num)
      exact hc1.continuousAt.continuousWithinAt
    have hshift_cont : Continuous fun g : Metric.sphere (0 : E) 1 ↦
        gradient f (x + ρ • (g : E)) :=
      hgrad_contOn.comp_continuous
        (continuous_const.add (continuous_const.smul continuous_subtype_val))
        fun g ↦ hball (hray_mem g)
    let f_lin : Metric.sphere (0 : E) 1 → E := fun g ↦ ρ • P (A₁ (g : E))
    let f_quad : Metric.sphere (0 : E) 1 → E :=
      fun g ↦ ((1 / 2) * ρ ^ 2) • P (A₂ (g : E) (g : E))
    let f_rem : Metric.sphere (0 : E) 1 → E := fun g ↦ P (rem g)
    have hcont_lin : Continuous f_lin :=
      continuous_const.smul (P.continuous.comp (A₁.continuous.comp continuous_subtype_val))
    have hcont_quad : Continuous f_quad :=
      continuous_const.smul (P.continuous.comp
        ((A₂.continuous.comp continuous_subtype_val).clm_apply continuous_subtype_val))
    have hcont_rem : Continuous f_rem := by
      refine P.continuous.comp (((hshift_cont.sub continuous_const).sub ?_).sub ?_)
      · exact A₁.continuous.comp (continuous_const.smul continuous_subtype_val)
      · exact continuous_const.smul
          (((A₂.continuous.comp (continuous_const.smul continuous_subtype_val)).clm_apply
            (continuous_const.smul continuous_subtype_val)))
    have hint_lin : Integrable f_lin μ := integrable_uniformSphereMeasure_of_continuous hcont_lin
    have hint_quad : Integrable f_quad μ := integrable_uniformSphereMeasure_of_continuous hcont_quad
    have hint_rem : Integrable f_rem μ := integrable_uniformSphereMeasure_of_continuous hcont_rem
    have hpointwise : ∀ g : Metric.sphere (0 : E) 1,
        P (rsPerturbDir f ρ x g) = f_lin g + f_quad g + f_rem g := by
      intro g
      have hproj :
          P (rsPerturbDir f ρ x g) = P (gradient f (x + ρ • (g : E)) - gradient f x) := by
        rw [rsPerturbDir_def, fderiv_Phi_apply_projPerp_gradient hnb hx, map_sub,
          fderiv_Phi_apply_gradient_eq_zero hnb hx, sub_zero]
      have hsplit : gradient f (x + ρ • (g : E)) - gradient f x =
          A₁ (ρ • (g : E)) + (1 / 2 : ℝ) • A₂ (ρ • (g : E)) (ρ • (g : E)) + rem g := by
        dsimp [rem]; abel
      rw [hproj, hsplit, map_add, map_add]
      dsimp only [f_lin, f_quad, f_rem]
      congr 2
      · rw [map_smul, map_smul]
      · simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul]; congr 1; ring
    have hint_eq :
        ∫ g : Metric.sphere (0 : E) 1, P (rsPerturbDir f ρ x g) ∂μ =
          ((1 / 2) * ρ ^ 2) • P (gradient (normalizedHessianTrace f) x) +
            ∫ g : Metric.sphere (0 : E) 1, f_rem g ∂μ := by
      have hfun_eq : (fun g : Metric.sphere (0 : E) 1 ↦ P (rsPerturbDir f ρ x g)) =
          fun g ↦ f_lin g + f_quad g + f_rem g := funext hpointwise
      have hadd1 : ∫ g : Metric.sphere (0 : E) 1, (f_lin g + f_quad g + f_rem g) ∂μ =
          (∫ g : Metric.sphere (0 : E) 1, (f_lin g + f_quad g) ∂μ) +
            ∫ g : Metric.sphere (0 : E) 1, f_rem g ∂μ :=
        integral_add (hint_lin.add hint_quad) hint_rem
      rw [hfun_eq, hadd1, integral_add hint_lin hint_quad]
      have hlin0 : ∫ g : Metric.sphere (0 : E) 1, f_lin g ∂μ = 0 := by
        have hA1_int : Integrable (fun g : Metric.sphere (0 : E) 1 ↦ A₁ (g : E)) μ :=
          integrable_uniformSphereMeasure_of_continuous (A₁.continuous.comp continuous_subtype_val)
        dsimp only [f_lin]
        rw [integral_smul, P.integral_comp_comm hA1_int,
          integral_fderiv_gradient_uniformSphereMeasure, map_zero, smul_zero]
      have hquad_eq :
          ∫ g : Metric.sphere (0 : E) 1, f_quad g ∂μ =
            ((1 / 2) * ρ ^ 2) • P (gradient (normalizedHessianTrace f) x) := by
        have hA2_int : Integrable (fun g : Metric.sphere (0 : E) 1 ↦ A₂ (g : E) (g : E)) μ :=
          integrable_uniformSphereMeasure_of_continuous
            ((A₂.continuous.comp continuous_subtype_val).clm_apply continuous_subtype_val)
        have hc3 : ContDiffAt ℝ 3 f x :=
          (hnb.contDiffOn_f.contDiffAt (Metric.isOpen_thickening.mem_nhds hx)).of_le (by norm_num)
        dsimp only [f_quad]
        rw [integral_smul, P.integral_comp_comm hA2_int,
          integral_fderiv2_gradient_uniformSphereMeasure hc3]
      rw [hlin0, zero_add, hquad_eq]
    have hrem_bound :
        ‖∫ g : Metric.sphere (0 : E) 1, f_rem g ∂μ‖ ≤ (1 / 6) * L0 * ρ ^ 3 := by
      have hprem : ∀ g : Metric.sphere (0 : E) 1, ‖f_rem g‖ ≤ (1 / 6) * L0 * ρ ^ 3 := fun g ↦ by
        have htay := gradient_taylor_second_order_bound hnb.contDiffOn_f sb (hseg_mem g)
        have hnorm_h : ‖ρ • (g : E)‖ = ρ := by
          rw [norm_smul, norm_eq_of_mem_sphere g, mul_one, Real.norm_of_nonneg hρ]
        have hrem_g : ‖rem g‖ ≤ (1 / 6) * sb.bound_d4f * ρ ^ 3 := by
          simpa only [rem, A₁, A₂, hnorm_h] using htay
        calc
          ‖f_rem g‖ ≤ ‖P‖ * ‖rem g‖ := P.le_opNorm _
          _ ≤ sb.bound_dPhi * ((1 / 6) * sb.bound_d4f * ρ ^ 3) :=
              mul_le_mul (sb.norm_fderiv_Phi_le x hx) hrem_g (norm_nonneg _) sb.bound_dPhi_pos.le
          _ ≤ (1 / 6) * L0 * ρ ^ 3 := by
              dsimp [L0]
              have : 0 ≤ (1 / 6) * (sb.bound_d2Phi * sb.bound_d3f) * ρ ^ 3 := by
                positivity [sb.bound_d2Phi_pos, sb.bound_d3f_pos]
              linarith
      simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := μ)
        (C := (1 / 6) * L0 * ρ ^ 3) (Eventually.of_forall hprem)
    have hPhi_mem : Φ x ∈ Metric.thickening ζ XStar :=
      Metric.self_subset_thickening hnb.zeta_pos XStar (hnb.Phi_mem_xStar x hx)
    have hshift_bound :
        ‖((1 / 2) * ρ ^ 2) • P (gradient (normalizedHessianTrace f) x) -
            ((1 / 2) * ρ ^ 2) •
              fderiv ℝ Φ (Φ x) (gradient (normalizedHessianTrace f) (Φ x))‖ ≤
          (1 / 2) * L0 * ρ ^ 2 * ‖x - Φ x‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc
        ((1 / 2) * ρ ^ 2) * ‖P (gradient (normalizedHessianTrace f) x) -
            fderiv ℝ Φ (Φ x) (gradient (normalizedHessianTrace f) (Φ x))‖
            ≤ ((1 / 2) * ρ ^ 2) * (L0 * ‖x - Φ x‖) :=
              mul_le_mul_of_nonneg_left
                (norm_fderiv_Phi_gradient_trace_sub_le hnb.contDiffOn_f sb hx hPhi_mem)
                (by positivity)
        _ = (1 / 2) * L0 * ρ ^ 2 * ‖x - Φ x‖ := by ring
    rw [hint_eq, add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add hshift_bound hrem_bound)

end TraceGradientExpectation

section ParameterRegimes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Upper bound on `√ε` ensuring that the Randomly Smoothed Perturbation parameters
`η = (1 / (c_η L₀ L_{∂Φ}² β²)) δ ε`, `ρ = (1 / (32 L₀)) δ √ε`, and
`eps0 = (2 β^{5/2} / α) √η ρ` satisfy all step-size, basin-radius, and Taylor-remainder regimes
for `δ ∈ (0, 1)`. -/
def rsSmallSqrtBound
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (α : ℝ) (sb : SmoothnessBounds f Φ XStar ζ) (c_η : ℝ) : ℝ :=
  let L0 := sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f
  let C_η := 1 / (c_η * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2)
  let C_ρ := 1 / (32 * L0)
  let C_eps0 := (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt C_η * C_ρ
  min 1
    (min (1 / (C_η * sb.beta))
      (min (2 / (C_η * α))
        (min ((ζ / 2) / ((4 * sb.beta / α + 2) * C_ρ))
          (min ((sb.beta * C_ρ) / C_eps0)
            (min ((α * C_ρ) / (3 * C_eps0))
              (min (sb.bound_dPhi / (sb.bound_d2Phi * sb.beta * C_η * C_ρ))
                (min (sb.bound_dPhi / (2 * sb.bound_d2Phi * C_η * C_eps0))
                  ((ζ / 2) / (3 * sb.bound_dPhi * sb.beta * C_η * C_ρ)))))))))

/-- Positivity of `rsSmallSqrtBound α sb c_η` for `c_η ≥ 32`. -/
theorem rsSmallSqrtBound_pos
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {c_η : ℝ} (hc_η : 32 ≤ c_η) :
    0 < rsSmallSqrtBound α sb c_η := by
  have hα_pos : 0 < α := hnb.alpha_pos
  have hζ_pos : 0 < ζ := hnb.zeta_pos
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  have hdPhi_pos : 0 < sb.bound_dPhi := sb.bound_dPhi_pos
  have hd2Phi_pos : 0 < sb.bound_d2Phi := sb.bound_d2Phi_pos
  have hd3f_pos : 0 < sb.bound_d3f := sb.bound_d3f_pos
  have hd4f_pos : 0 < sb.bound_d4f := sb.bound_d4f_pos
  have hc_pos : 0 < c_η := by linarith
  have hβ52_pos : 0 < sb.beta ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hβ_pos _
  unfold rsSmallSqrtBound
  dsimp only
  positivity

/-- Parameter-regime consequences when `0 < ε ≤ (rsSmallSqrtBound α sb c_η) ^ 2` and
`0 < δ < 1`. -/
theorem rs_params_regimes_of_le_sqrtBound
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {c_η ε δ : ℝ} (hc_η : 32 ≤ c_η)
    (hε_pos : 0 < ε) (hε_le : ε ≤ (rsSmallSqrtBound α sb c_η) ^ 2)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1) :
    let L0 := sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f
    let η := (1 / (c_η * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2)) * δ * ε
    let ρ := (1 / (32 * L0)) * δ * Real.sqrt ε
    let eps0 := (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ
    0 < η ∧ η ≤ 1 / sb.beta ∧ η ≤ 2 / α ∧ 0 < ρ ∧ 0 < eps0 ∧
    (2 / α) * (1 + sb.beta * η) * Real.sqrt (sb.beta * η) * (sb.beta * ρ) +
      η * (sb.beta * ρ) + ρ < ζ ∧
    4 * ρ < ζ ∧ eps0 ≤ sb.beta * ρ ∧ (1 / α) * eps0 ≤ (1 / 3) * ρ ∧
    sb.bound_d2Phi * sb.beta * η * ρ ≤ sb.bound_dPhi ∧
    sb.bound_d2Phi * η * eps0 ≤ (1 / 2) * sb.bound_dPhi ∧
    3 * sb.bound_dPhi * sb.beta * η * ρ < ζ := by
  intro L0 η ρ eps0
  have hα_pos : 0 < α := hnb.alpha_pos
  have hζ_pos : 0 < ζ := hnb.zeta_pos
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  have hdPhi_pos : 0 < sb.bound_dPhi := sb.bound_dPhi_pos
  have hd2Phi_pos : 0 < sb.bound_d2Phi := sb.bound_d2Phi_pos
  have hc_pos : 0 < c_η := by linarith
  have hL0_pos : 0 < L0 := add_pos (mul_pos hd2Phi_pos sb.bound_d3f_pos)
    (mul_pos hdPhi_pos sb.bound_d4f_pos)
  set C_η : ℝ := 1 / (c_η * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2)
  set C_ρ : ℝ := 1 / (32 * L0)
  set C_eps0 : ℝ := (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt C_η * C_ρ
  have hCη_pos : 0 < C_η := one_div_pos.mpr (by positivity)
  have hCρ_pos : 0 < C_ρ := one_div_pos.mpr (by positivity)
  have hβ52_pos : 0 < sb.beta ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hβ_pos _
  have hCeps0_pos : 0 < C_eps0 := mul_pos (mul_pos (div_pos (by positivity) hα_pos)
    (Real.sqrt_pos.mpr hCη_pos)) hCρ_pos
  set s : ℝ := Real.sqrt ε
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hε_pos
  have hs_le_B : s ≤ rsSmallSqrtBound α sb c_η :=
    (Real.sqrt_le_sqrt hε_le).trans_eq (Real.sqrt_sq (rsSmallSqrtBound_pos hnb sb hc_η).le)
  have hs_unfold :
      s ≤ min 1
        (min (1 / (C_η * sb.beta))
          (min (2 / (C_η * α))
            (min ((ζ / 2) / ((4 * sb.beta / α + 2) * C_ρ))
              (min ((sb.beta * C_ρ) / C_eps0)
                (min ((α * C_ρ) / (3 * C_eps0))
                  (min (sb.bound_dPhi / (sb.bound_d2Phi * sb.beta * C_η * C_ρ))
                    (min (sb.bound_dPhi / (2 * sb.bound_d2Phi * C_η * C_eps0))
                      ((ζ / 2) / (3 * sb.bound_dPhi * sb.beta * C_η * C_ρ))))))))) := hs_le_B
  have hB1 : s ≤ 1 := hs_unfold.trans (min_le_left _ _)
  have hs1 := hs_unfold.trans (min_le_right _ _)
  have hB2 : s ≤ 1 / (C_η * sb.beta) := hs1.trans (min_le_left _ _)
  have hs2 := hs1.trans (min_le_right _ _)
  have hB3 : s ≤ 2 / (C_η * α) := hs2.trans (min_le_left _ _)
  have hs3 := hs2.trans (min_le_right _ _)
  have hB4 : s ≤ (ζ / 2) / ((4 * sb.beta / α + 2) * C_ρ) := hs3.trans (min_le_left _ _)
  have hs4 := hs3.trans (min_le_right _ _)
  have hB5 : s ≤ (sb.beta * C_ρ) / C_eps0 := hs4.trans (min_le_left _ _)
  have hs5 := hs4.trans (min_le_right _ _)
  have hB6 : s ≤ (α * C_ρ) / (3 * C_eps0) := hs5.trans (min_le_left _ _)
  have hs6 := hs5.trans (min_le_right _ _)
  have hB7 : s ≤ sb.bound_dPhi / (sb.bound_d2Phi * sb.beta * C_η * C_ρ) :=
    hs6.trans (min_le_left _ _)
  have hs7 := hs6.trans (min_le_right _ _)
  have hB8 : s ≤ sb.bound_dPhi / (2 * sb.bound_d2Phi * C_η * C_eps0) :=
    hs7.trans (min_le_left _ _)
  have hB9 : s ≤ (ζ / 2) / (3 * sb.bound_dPhi * sb.beta * C_η * C_ρ) :=
    hs7.trans (min_le_right _ _)
  have hε_eq_sq : ε = s ^ 2 := (Real.sq_sqrt hε_pos.le).symm
  have hε_le_s : ε ≤ s := by rw [hε_eq_sq]; nlinarith [hs_pos, hB1]
  have hη_eq : η = C_η * δ * ε := rfl
  have hρ_eq : ρ = C_ρ * δ * s := rfl
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hρ_pos : 0 < ρ := by rw [hρ_eq]; positivity
  have heps0_pos : 0 < eps0 := by dsimp [eps0]; positivity
  have hη_le_Cs : η ≤ C_η * s := by
    rw [hη_eq]
    have h1 : δ * ε ≤ 1 * s := mul_le_mul hδ_lt.le hε_le_s hε_pos.le zero_le_one
    linarith [mul_le_mul_of_nonneg_left h1 hCη_pos.le]
  have hρ_lt_Cs : ρ < C_ρ * s := by
    rw [hρ_eq]
    calc
      C_ρ * δ * s < C_ρ * 1 * s :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hδ_lt hCρ_pos) hs_pos
      _ = C_ρ * s := by ring
  have heps0_eq : eps0 = C_eps0 * (δ * Real.sqrt δ) * s ^ 2 := by
    dsimp [eps0]; rw [hη_eq, hρ_eq, ← hε_eq_sq]
    have hsqrt_η : Real.sqrt (C_η * δ * ε) = Real.sqrt C_η * Real.sqrt δ * Real.sqrt ε := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hsq_ε : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
    rw [hsqrt_η]
    calc
      2 * sb.beta ^ (5 / 2 : ℝ) / α *
            (Real.sqrt C_η * Real.sqrt δ * Real.sqrt ε) * (C_ρ * δ * s)
          = 2 * sb.beta ^ (5 / 2 : ℝ) / α * Real.sqrt C_η * C_ρ *
              (δ * Real.sqrt δ) * (Real.sqrt ε * Real.sqrt ε) := by dsimp [s]; ring
      _ = C_eps0 * (δ * Real.sqrt δ) * ε := by rw [hsq_ε]
  have hsqrt_δ_le_one : Real.sqrt δ ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ_lt.le
  have heps0_le_δs2 : eps0 ≤ C_eps0 * δ * s ^ 2 := by
    rw [heps0_eq]
    have h1 : δ * Real.sqrt δ ≤ δ * 1 := mul_le_mul_of_nonneg_left hsqrt_δ_le_one hδ_pos.le
    linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 hCeps0_pos.le) (sq_nonneg s)]
  have heps0_le_Cs : eps0 ≤ C_eps0 * s := by
    have h1 : δ * s ^ 2 ≤ 1 * s := by
      rw [← hε_eq_sq]; exact mul_le_mul hδ_lt.le hε_le_s hε_pos.le zero_le_one
    linarith [mul_le_mul_of_nonneg_left h1 hCeps0_pos.le]
  have hη_beta : η ≤ 1 / sb.beta := by
    have hmul := (le_div_iff₀ (mul_pos hCη_pos hβ_pos)).mp hB2
    exact (le_div_iff₀' hβ_pos).mpr (by linarith [mul_le_mul_of_nonneg_left hη_le_Cs hβ_pos.le])
  have hη_alpha : η ≤ 2 / α := by
    have hmul := (le_div_iff₀ (mul_pos hCη_pos hα_pos)).mp hB3
    exact (le_div_iff₀' hα_pos).mpr (by linarith [mul_le_mul_of_nonneg_left hη_le_Cs hα_pos.le])
  have h42ρ_lt_half : (4 * sb.beta / α + 2) * ρ < ζ / 2 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < (4 * sb.beta / α + 2) * C_ρ)).mp hB4
    have hρ_mul := mul_lt_mul_of_pos_left hρ_lt_Cs (by positivity : 0 < 4 * sb.beta / α + 2)
    linarith
  have h4ρ_lt : 4 * ρ < ζ := by
    have : 0 ≤ (4 * sb.beta / α) * ρ := by positivity
    linarith
  have hrad :
      (2 / α) * (1 + sb.beta * η) * Real.sqrt (sb.beta * η) * (sb.beta * ρ) +
        η * (sb.beta * ρ) + ρ < ζ := by
    have hβη : sb.beta * η ≤ 1 := (le_div_iff₀' hβ_pos).mp hη_beta
    have hsqrt_βη : Real.sqrt (sb.beta * η) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβη
    have hterm1 : (1 + sb.beta * η) * Real.sqrt (sb.beta * η) ≤ 2 := by
      calc
        (1 + sb.beta * η) * Real.sqrt (sb.beta * η) ≤ 2 * 1 :=
          mul_le_mul (by linarith) hsqrt_βη (Real.sqrt_nonneg _) zero_le_two
        _ = 2 := mul_one 2
    have hm1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hterm1 (div_nonneg zero_le_two hα_pos.le))
      (mul_nonneg hβ_pos.le hρ_pos.le)
    have hm2 : η * (sb.beta * ρ) ≤ ρ := by
      linarith [mul_le_mul_of_nonneg_right hβη hρ_pos.le]
    have hm1' : (2 / α) * ((1 + sb.beta * η) * Real.sqrt (sb.beta * η)) * (sb.beta * ρ) ≤
        (4 * sb.beta / α) * ρ :=
      hm1.trans_eq (by ring)
    linarith
  have heps0_βρ : eps0 ≤ sb.beta * ρ := by
    have hmul_B5 := (le_div_iff₀ hCeps0_pos).mp hB5
    calc
      eps0 ≤ (s * C_eps0) * (δ * s) := by linarith [heps0_le_δs2]
      _ ≤ (sb.beta * C_ρ) * (δ * s) := mul_le_mul_of_nonneg_right hmul_B5 (by positivity)
      _ = sb.beta * ρ := by rw [hρ_eq]; ring
  have heps0_ρ3 : (1 / α) * eps0 ≤ (1 / 3) * ρ := by
    have hmul_B6 := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hCeps0_pos)).mp hB6
    have h3α : 3 * eps0 ≤ α * ρ := by
      calc
        3 * eps0 ≤ (s * (3 * C_eps0)) * (δ * s) := by linarith [heps0_le_δs2]
        _ ≤ (α * C_ρ) * (δ * s) := mul_le_mul_of_nonneg_right hmul_B6 (by positivity)
        _ = α * ρ := by rw [hρ_eq]; ring
    rw [one_div_mul_eq_div, div_le_iff₀ hα_pos]; linarith
  have hηρ_le : η * ρ ≤ C_η * C_ρ * s := by
    have hm := mul_le_mul hη_le_Cs hρ_lt_Cs.le hρ_pos.le (by positivity)
    calc
      η * ρ ≤ C_η * C_ρ * (s * s) := by linarith
      _ ≤ C_η * C_ρ * (1 * s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB1 hs_pos.le) (by positivity)
      _ = C_η * C_ρ * s := by ring
  have hηρ_dPhi : sb.bound_d2Phi * sb.beta * η * ρ ≤ sb.bound_dPhi := by
    have hmul_B7 :=
      (le_div_iff₀ (by positivity : 0 < sb.bound_d2Phi * sb.beta * C_η * C_ρ)).mp hB7
    linarith [mul_le_mul_of_nonneg_left hηρ_le (by positivity : 0 ≤ sb.bound_d2Phi * sb.beta)]
  have hηeps0_dPhi : sb.bound_d2Phi * η * eps0 ≤ (1 / 2) * sb.bound_dPhi := by
    have hmul_B8 :=
      (le_div_iff₀ (by positivity : 0 < 2 * sb.bound_d2Phi * C_η * C_eps0)).mp hB8
    have hm := mul_le_mul hη_le_Cs heps0_le_Cs heps0_pos.le (by positivity)
    have h1 : η * eps0 ≤ C_η * C_eps0 * s := by
      calc
        η * eps0 ≤ C_η * C_eps0 * (s * s) := by linarith
        _ ≤ C_η * C_eps0 * (1 * s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB1 hs_pos.le) (by positivity)
        _ = C_η * C_eps0 * s := by ring
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * sb.bound_d2Phi)]
  have hPhi_step_lt : 3 * sb.bound_dPhi * sb.beta * η * ρ < ζ := by
    have hmul_B9 :=
      (le_div_iff₀ (by positivity : 0 < 3 * sb.bound_dPhi * sb.beta * C_η * C_ρ)).mp hB9
    linarith [mul_le_mul_of_nonneg_left hηρ_le (by positivity : 0 ≤ 3 * sb.bound_dPhi * sb.beta)]
  exact ⟨hη_pos, hη_beta, hη_alpha, hρ_pos, heps0_pos, hrad, h4ρ_lt, heps0_βρ, heps0_ρ3,
    hηρ_dPhi, hηeps0_dPhi, hPhi_step_lt⟩

/-- For the `rs_escape_sharp_minima` parameter choice, `(1 / α) * eps0 ≤ ε` holds unconditionally
for all `0 < ε` and `δ < 1`. -/
theorem rs_c_eta_inv_dist_le_eps
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {ε δ : ℝ} (hε_pos : 0 < ε) (hδ_pos : 0 < δ) (hδ_lt : δ < 1) :
    let L0 := sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f
    let c_η := max (32 : ℝ)
      ((2 * sb.beta ^ (5 / 2 : ℝ) / (32 * L0 * α ^ 2)) ^ 2 /
        (L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2))
    let η := (1 / (c_η * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2)) * δ * ε
    let ρ := (1 / (32 * L0)) * δ * Real.sqrt ε
    let eps0 := (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ
    (1 / α) * eps0 ≤ ε := by
  intro L0 c_η η ρ eps0
  have hα_pos : 0 < α := hnb.alpha_pos
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  have hdPhi_pos : 0 < sb.bound_dPhi := sb.bound_dPhi_pos
  have hL0_pos : 0 < L0 := add_pos (mul_pos sb.bound_d2Phi_pos sb.bound_d3f_pos)
    (mul_pos hdPhi_pos sb.bound_d4f_pos)
  have hβ52_pos : 0 < sb.beta ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hβ_pos _
  have hc_η_ge : 32 ≤ c_η := le_max_left _ _
  let C_η := 1 / (c_η * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2)
  have hc_η_pos : 0 < c_η := by linarith
  have hCη_le : C_η ≤ (32 * L0 * α ^ 2 / (2 * sb.beta ^ (5 / 2 : ℝ))) ^ 2 := by
    have hc2 : (2 * sb.beta ^ (5 / 2 : ℝ) / (32 * L0 * α ^ 2)) ^ 2 /
        (L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2) ≤ c_η := le_max_right _ _
    have hmul := (div_le_iff₀ (by positivity : 0 < L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2)).mp hc2
    dsimp only [C_η]
    rw [div_le_iff₀ (by positivity)]
    calc
      1 = ((32 * L0 * α ^ 2 / (2 * sb.beta ^ (5 / 2 : ℝ))) ^ 2) *
          ((2 * sb.beta ^ (5 / 2 : ℝ) / (32 * L0 * α ^ 2)) ^ 2) := by
            field_simp [hL0_pos.ne', hα_pos.ne', hβ52_pos.ne']
      _ ≤ ((32 * L0 * α ^ 2 / (2 * sb.beta ^ (5 / 2 : ℝ))) ^ 2) *
          (c_η * (L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2)) :=
            mul_le_mul_of_nonneg_left hmul (sq_nonneg _)
      _ = (32 * L0 * α ^ 2 / (2 * sb.beta ^ (5 / 2 : ℝ))) ^ 2 *
          (c_η * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2) := by ring
  have hsqrt_Cη : Real.sqrt C_η ≤ 32 * L0 * α ^ 2 / (2 * sb.beta ^ (5 / 2 : ℝ)) :=
    (Real.sqrt_le_sqrt hCη_le).trans_eq (Real.sqrt_sq (by positivity))
  have hsqrt_η : Real.sqrt η ≤ Real.sqrt C_η * Real.sqrt ε := by
    have hη_le : η ≤ C_η * ε := by
      dsimp only [η, C_η]
      have hd1 : δ * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hδ_lt.le hε_pos.le
      linarith [mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ C_η)]
    exact (Real.sqrt_le_sqrt hη_le).trans_eq (Real.sqrt_mul (by positivity) ε)
  have hρ_le : ρ ≤ (1 / (32 * L0)) * Real.sqrt ε := by
    dsimp only [ρ]
    have hd1 : δ * Real.sqrt ε ≤ 1 * Real.sqrt ε :=
      mul_le_mul_of_nonneg_right hδ_lt.le (Real.sqrt_nonneg ε)
    linarith [mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ 1 / (32 * L0))]
  have hsq_ε : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hm := mul_le_mul hsqrt_η hρ_le hρ_nn (by positivity)
  have hprod : Real.sqrt η * ρ ≤ (Real.sqrt C_η * (1 / (32 * L0))) * ε := by
    calc
      Real.sqrt η * ρ ≤ (Real.sqrt C_η * Real.sqrt ε) * ((1 / (32 * L0)) * Real.sqrt ε) := hm
      _ = (Real.sqrt C_η * (1 / (32 * L0))) * (Real.sqrt ε * Real.sqrt ε) := by ring
      _ = (Real.sqrt C_η * (1 / (32 * L0))) * ε := by rw [hsq_ε]
  calc
    (1 / α) * eps0
        = (2 * sb.beta ^ (5 / 2 : ℝ) / α ^ 2) * (Real.sqrt η * ρ) := by dsimp only [eps0]; ring
    _ ≤ (2 * sb.beta ^ (5 / 2 : ℝ) / α ^ 2) * ((Real.sqrt C_η * (1 / (32 * L0))) * ε) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = ((2 * sb.beta ^ (5 / 2 : ℝ) / (32 * L0 * α ^ 2)) * Real.sqrt C_η) * ε := by ring
    _ ≤ ((2 * sb.beta ^ (5 / 2 : ℝ) / (32 * L0 * α ^ 2)) *
          (32 * L0 * α ^ 2 / (2 * sb.beta ^ (5 / 2 : ℝ)))) * ε :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt_Cη (by positivity)) hε_pos.le
    _ = ε := by field_simp [hL0_pos.ne', hα_pos.ne', hβ52_pos.ne']

end ParameterRegimes

end Papers.arxiv_2305_15659
