module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Cyranka, Piotr B. Mucha, "A
   Polarization Opinion Model Inspired by Bounded Confidence Communications", arXiv:2312.14599
   (v1), https://arxiv.org/abs/2312.14599. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14599.DeterministicDynamics
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Deterministic Equilibrium Saddle Counterexamples

Counterexamples to the local-maximum equilibrium claim of Theorem 1 (Section 3) in the
deterministic polarization opinion model of Jacek Cyranka and Piotr B. Mucha (*A Polarization
Opinion Model Inspired by Bounded Confidence Communications*, `arXiv:2312.14599v1`). Limit
stationarity counterexamples and the 1D cluster witness live in
`Papers.arxiv_2312_14599.DeterministicLimitCounterexamples`.

## Main declarations

* `Papers.arxiv_2312_14599.erratum_thm1_interior_saddle`: counterexample (`N = 3, D = 1`,
  `g(w) = \|w\|^2`, `\Delta t = 1/2`, `z_0 = (0, -1, 1)`) showing that under `friendFull`
  (Section 3, Eq. (15)), an interior agent can remain fixed at a non-extreme saddle point.
* `Papers.arxiv_2312_14599.erratum_thm1_friendVCH_not_local_max`: counterexample
  (`N = 3, D = 2`, `g(x, y) = x^2`, `\Delta t = 1/2`, `z_0 = ((0, 1), (-1, 0), (1, 0))`) showing
  that even under `friendVCH` with `g \in C^\infty` convex, even, and nonnegative, a stationary
  trajectory need not tend to a local maximum of `L`, even restricted to `CH(\bar{z}_0)^3`.

## Source correspondence

* Section 3 (Eq. (15) and Theorem 1) of `arXiv:2312.14599v1`; see
  `Papers/arxiv_2312_14599/README.md` (Formalization Notes, item 1).
-/

public section

namespace Papers.arxiv_2312_14599

noncomputable section

open Filter Topology
open scoped BigOperators RealInnerProductSpace

/-- Counterexample for item 1a (`N = 3, D = 1`, `g(w) = \|w\|^2`, `\Delta t = 1/2`,
`z_0 = (0, -1, 1)`): under the full-index rule `friendFull` (Section 3, Eq. (15)), the interior
agent
`z_0(0) = 0` chooses itself as leader, producing a stationary trajectory `\bar{z}(n) = z_0` whose
center point `z_0(0)` is not an extreme point of `CH(z_0)` and at which `L` fails even to be a
local maximum restricted to configurations inside `CH(z_0)`. -/
theorem erratum_thm1_interior_saddle :
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ ‖w‖ ^ 2
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let z₀ : Config 3 1 := ![0, -e₀, e₀]
    (∀ n : ℕ, detTrajectoryFull g (1 / 2) z₀ n = z₀) ∧
      z₀ 0 ∉ (configConvexHull z₀).extremePoints ℝ ∧
      ∀ r : ℝ, 0 < r → ∃ z' : Config 3 1,
        (∀ k : Fin 3, z' k ∈ configConvexHull z₀) ∧
        dist z' z₀ < r ∧
        polarization g z₀ < polarization g z' := by
  intro g e₀ z₀
  have hz0 : z₀ 0 = 0 := rfl
  have hz1 : z₀ 1 = -e₀ := rfl
  have hz2 : z₀ 2 = e₀ := rfl
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : inner ℝ e₀ e₀ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm]
    norm_num
  have hcom : centerOfMass z₀ = 0 := by
    rw [centerOfMass_apply, Fin.sum_univ_three, hz0, hz1, hz2]
    module
  have htheta : ∀ k : Fin 3, thetaVec g z₀ k = (2 : ℝ) • z₀ k := by
    intro k
    dsimp [g]
    rw [thetaVec_normSq, hcom, sub_zero]
  have hfriend0 : friendFull g z₀ 0 = 0 := by
    rw [friendFull_def]
    have hle : argStarMax Finset.univ Finset.univ_nonempty
        (fun j ↦ inner ℝ (thetaVec g z₀ 0) (z₀ j - z₀ 0)) ≤ 0 := by
      refine argStarMax_le_of_max _ _ _ (Finset.mem_univ 0) fun i _ ↦ ?_
      simp [htheta, hz0]
    exact Fin.le_zero_iff.mp hle
  have hfriend1 : friendFull g z₀ 1 = 1 := by
    rw [friendFull_def]
    refine argStarMax_eq_of_strict _ _ _ (Finset.mem_univ 1) fun i _ hi ↦ ?_
    fin_cases i <;> dsimp
    · rw [htheta, hz0, hz1, zero_sub, neg_neg, smul_neg, inner_neg_left, inner_smul_left,
        RCLike.conj_to_real, he₀_inner]
      norm_num
    · exact False.elim (hi rfl)
    · have hvec : e₀ - -e₀ = (2 : ℝ) • e₀ := by module
      rw [htheta, hz2, hz1, hvec, smul_neg, inner_neg_left, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, he₀_inner]
      norm_num
  have hfriend2 : friendFull g z₀ 2 = 2 := by
    rw [friendFull_def]
    refine argStarMax_eq_of_strict _ _ _ (Finset.mem_univ 2) fun i _ hi ↦ ?_
    fin_cases i <;> dsimp
    · rw [htheta, hz0, hz2, zero_sub, inner_neg_right, inner_smul_left,
        RCLike.conj_to_real, he₀_inner]
      norm_num
    · have hvec : -e₀ - e₀ = (-2 : ℝ) • e₀ := by module
      rw [htheta, hz1, hz2, hvec, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, he₀_inner]
      norm_num
    · exact False.elim (hi rfl)
  have hstep : detStepFull g (1 / 2) z₀ = z₀ := by
    funext k
    rw [detStepFull_apply]
    fin_cases k <;> dsimp
    · rw [hfriend0]; module
    · rw [hfriend1]; module
    · rw [hfriend2]; module
  refine ⟨?_, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact detTrajectoryFull_zero g (1 / 2) z₀
    | succ n ih => rw [detTrajectoryFull_succ, ih, hstep]
  · intro hext
    rw [mem_extremePoints] at hext
    have h1 : z₀ 1 ∈ configConvexHull z₀ := by
      rw [configConvexHull_def]
      exact subset_convexHull ℝ (Set.range z₀) ⟨1, rfl⟩
    have h2 : z₀ 2 ∈ configConvexHull z₀ := by
      rw [configConvexHull_def]
      exact subset_convexHull ℝ (Set.range z₀) ⟨2, rfl⟩
    have hseg : z₀ 0 ∈ openSegment ℝ (z₀ 1) (z₀ 2) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [hz0, hz1, hz2]
      module
    have heq := (hext.2 (z₀ 1) h1 (z₀ 2) h2 hseg).2
    rw [hz2, hz0] at heq
    rw [heq, norm_zero] at he₀_norm
    norm_num at he₀_norm
  · intro r hr
    set ε : ℝ := min (1 / 2) (r / 2)
    have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hr)
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
    let z' : Config 3 1 := ![ε • e₀, -e₀, e₀]
    have hz'0 : z' 0 = ε • e₀ := rfl
    have hz'1 : z' 1 = -e₀ := rfl
    have hz'2 : z' 2 = e₀ := rfl
    refine ⟨z', ?_, ?_, ?_⟩
    · intro k
      fin_cases k <;> dsimp
      · have h1 : -e₀ ∈ configConvexHull z₀ := by
          rw [configConvexHull_def]
          exact subset_convexHull ℝ (Set.range z₀) ⟨1, rfl⟩
        have h2 : e₀ ∈ configConvexHull z₀ := by
          rw [configConvexHull_def]
          exact subset_convexHull ℝ (Set.range z₀) ⟨2, rfl⟩
        have hcomb : z' 0 = ((1 - ε) / 2) • (-e₀) + ((1 + ε) / 2) • e₀ := by
          rw [hz'0]
          module
        rw [configConvexHull_def] at h1 h2
        rw [hcomb, configConvexHull_def]
        exact (convex_convexHull ℝ (Set.range z₀)) h1 h2
          (by linarith) (by linarith) (by linarith)
      · rw [hz'1, configConvexHull_def]
        exact subset_convexHull ℝ (Set.range z₀) ⟨1, rfl⟩
      · rw [hz'2, configConvexHull_def]
        exact subset_convexHull ℝ (Set.range z₀) ⟨2, rfl⟩
    · rw [dist_pi_lt_iff hr]
      intro k
      fin_cases k <;> dsimp
      · rw [hz'0, hz0, dist_zero_right, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
          abs_of_pos hε_pos]
        exact hε_lt_r
      · rw [hz'1, hz1, dist_self]
        exact hr
      · rw [hz'2, hz2, dist_self]
        exact hr
    · have hg_val : ∀ a : ℝ, g (a • e₀) = a ^ 2 := by
        intro a
        dsimp [g]
        rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
      have hpol0 : polarization g z₀ = 4 / 3 := by
        rw [polarization_apply, Fin.sum_univ_three]
        simp only [Fin.sum_univ_three, hz0, hz1, hz2]
        have h00 : g (0 - 0) = 0 := by simp [g]
        have h01 : g (0 - -e₀) = 1 := by
          rw [zero_sub, neg_neg, show e₀ = (1 : ℝ) • e₀ by module, hg_val]; norm_num
        have h02 : g (0 - e₀) = 1 := by
          rw [zero_sub, show -e₀ = (-1 : ℝ) • e₀ by module, hg_val]; norm_num
        have h10 : g (-e₀ - 0) = 1 := by
          rw [sub_zero, show -e₀ = (-1 : ℝ) • e₀ by module, hg_val]; norm_num
        have h11 : g (-e₀ - -e₀) = 0 := by simp [g]
        have h12 : g (-e₀ - e₀) = 4 := by
          rw [show -e₀ - e₀ = (-2 : ℝ) • e₀ by module, hg_val]; norm_num
        have h20 : g (e₀ - 0) = 1 := by
          rw [sub_zero, show e₀ = (1 : ℝ) • e₀ by module, hg_val]; norm_num
        have h21 : g (e₀ - -e₀) = 4 := by
          rw [show e₀ - -e₀ = (2 : ℝ) • e₀ by module, hg_val]; norm_num
        have h22 : g (e₀ - e₀) = 0 := by simp [g]
        rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
        norm_num
      have hpol' : polarization g z' = 4 / 3 + (4 / 9) * ε ^ 2 := by
        rw [polarization_apply, Fin.sum_univ_three]
        simp only [Fin.sum_univ_three, hz'0, hz'1, hz'2]
        have h00 : g (ε • e₀ - ε • e₀) = 0 := by simp [g]
        have h01 : g (ε • e₀ - -e₀) = (ε + 1) ^ 2 := by
          rw [show ε • e₀ - -e₀ = (ε + 1) • e₀ by module, hg_val]
        have h02 : g (ε • e₀ - e₀) = (ε - 1) ^ 2 := by
          rw [show ε • e₀ - e₀ = (ε - 1) • e₀ by module, hg_val]
        have h10 : g (-e₀ - ε • e₀) = (-1 - ε) ^ 2 := by
          rw [show -e₀ - ε • e₀ = (-1 - ε) • e₀ by module, hg_val]
        have h11 : g (-e₀ - -e₀) = 0 := by simp [g]
        have h12 : g (-e₀ - e₀) = 4 := by
          rw [show -e₀ - e₀ = (-2 : ℝ) • e₀ by module, hg_val]; norm_num
        have h20 : g (e₀ - ε • e₀) = (1 - ε) ^ 2 := by
          rw [show e₀ - ε • e₀ = (1 - ε) • e₀ by module, hg_val]
        have h21 : g (e₀ - -e₀) = 4 := by
          rw [show e₀ - -e₀ = (2 : ℝ) • e₀ by module, hg_val]; norm_num
        have h22 : g (e₀ - e₀) = 0 := by simp [g]
        rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
        ring
      rw [hpol0, hpol']
      nlinarith [sq_pos_of_pos hε_pos]

/-- Erratum 1b counterexample (`N = 3, D = 2`, `g(x, y) = x^2`, `\Delta t = 1/2`,
`z_0 = ((0, 1), (-1, 0), (1, 0))`): `g` is smooth (`C^\infty`), convex, even, and nonnegative,
all three agents are extreme points of `CH(z_0)` (so `friendVCH = friendFull`), and the trajectory
under `friendVCH` is stationary at `z_0`, yet `L` is not a local maximum at `z_0` even when
restricted to configurations inside `CH(z_0)`. -/
theorem erratum_thm1_friendVCH_not_local_max :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (w 0) ^ 2
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let z₀ : Config 3 2 := ![e₁, -e₀, e₀]
    ConvexOn ℝ Set.univ g ∧
      (∀ w, g (-w) = g w) ∧
      ContDiff ℝ ⊤ g ∧
      (∀ w, 0 ≤ g w) ∧
      vchIndices z₀ = Finset.univ ∧
      (∀ n : ℕ, detTrajectory g (1 / 2) z₀ n = z₀) ∧
      ∀ r : ℝ, 0 < r → ∃ z' : Config 3 2,
        (∀ k : Fin 3, z' k ∈ configConvexHull z₀) ∧
        dist z' z₀ < r ∧
        polarization g z₀ < polarization g z' := by
  intro g e₀ e₁ z₀
  have hz0 : z₀ 0 = e₁ := rfl
  have hz1 : z₀ 1 = -e₀ := rfl
  have hz2 : z₀ 2 = e₀ := rfl
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have he₀1 : e₀ 1 = 0 := by simp [e₀]
  have he₁0 : e₁ 0 = 0 := by simp [e₁]
  have he₁1 : e₁ 1 = 1 := by simp [e₁]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₀_inner : inner ℝ e₀ e₀ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm]
    norm_num
  have he₁_inner_e₀ : inner ℝ e₀ e₁ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hL_apply : ∀ w : EuclideanSpace ℝ (Fin 2), inner ℝ e₀ w = w 0 := by
    intro w
    simp [e₀, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff : a * x 0 ^ 2 + b * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2 =
        a * b * (x 0 - y 0) ^ 2 := by
      have ha1 : a * (1 - a) = a * b := by rw [← hab]; ring
      have hb1 : b * (1 - b) = a * b := by rw [← hab]; ring
      nlinarith [ha1, hb1]
    have hnonneg : 0 ≤ a * b * (x 0 - y 0) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  have hg_even : ∀ w, g (-w) = g w := fun w ↦ by simp [g]
  have hg_smooth : ContDiff ℝ ⊤ g := by
    have hfun : g = fun w ↦ (innerSL ℝ e₀ w) ^ 2 := by
      funext w
      dsimp [g]
      rw [← hL_apply w]
    rw [hfun]
    exact (innerSL ℝ e₀).contDiff.pow 2
  have hg_nonneg : ∀ w, 0 ≤ g w := fun w ↦ sq_nonneg _
  have hgrad : ∀ w : EuclideanSpace ℝ (Fin 2), gradient g w = (2 * w 0) • e₀ := by
    intro w
    have hfun : g = fun x ↦ (innerSL ℝ e₀ x) ^ 2 := by
      funext x
      dsimp [g]
      rw [← hL_apply x]
    have hfd : HasFDerivAt g ((2 * w 0) • innerSL ℝ e₀) w := by
      rw [hfun]
      have h1 := ((innerSL ℝ e₀).hasFDerivAt (x := w)).pow 2
      simpa [innerSL_apply_apply, hL_apply, mul_assoc] using h1
    have hgr : HasGradientAt g ((2 * w 0) • e₀) w := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfd using 1
      ext y
      simp [InnerProductSpace.toDual_apply_apply]
    exact hgr.gradient
  have htri : convexHull ℝ (Set.range z₀) ⊆
      {w : EuclideanSpace ℝ (Fin 2) |
        0 ≤ w 1 ∧ w 1 ≤ 1 ∧ w 1 + w 0 ≤ 1 ∧ w 1 - w 0 ≤ 1 ∧ -1 ≤ w 0 ∧ w 0 ≤ 1} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;>
        simp [z₀, he₀0, he₀1, he₁0, he₁1]
    · intro x hx y hy a b ha hb _
      rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩
      rcases hy with ⟨hy0, hy1, hy2, hy3, hy4, hy5⟩
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hvch0 : (0 : Fin 3) ∈ vchIndices z₀ := by
    rw [mem_vchIndices_iff, configConvexHull_def, mem_extremePoints_iff_left]
    refine ⟨subset_convexHull ℝ _ ⟨0, rfl⟩, fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨u, v, hu, hv, huv, hcomb⟩ := hxy
    have hxc1 : x 1 = 1 := by
      have hx_le := (htri hx).2.1
      have hy_le := (htri hy).2.1
      have hcoord : u * x 1 + v * y 1 = 1 := by
        have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hcomb
        simpa [hz0, he₁1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
      have h1 := mul_le_mul_of_nonneg_left hx_le hu.le
      have h2 := mul_le_mul_of_nonneg_left hy_le hv.le
      exact mul_left_cancel₀ hu.ne' (by linarith)
    have hxc0 : x 0 = 0 := by
      have h2 := (htri hx).2.2.1
      have h3 := (htri hx).2.2.2.1
      linarith
    ext i
    fin_cases i
    · dsimp; rw [hz0, he₁0, hxc0]
    · dsimp; rw [hz0, he₁1, hxc1]
  have hvch1 : (1 : Fin 3) ∈ vchIndices z₀ := by
    rw [mem_vchIndices_iff, configConvexHull_def, mem_extremePoints_iff_left]
    refine ⟨subset_convexHull ℝ _ ⟨1, rfl⟩, fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨u, v, hu, hv, huv, hcomb⟩ := hxy
    have hxc0 : x 0 = -1 := by
      have hx_ge := (htri hx).2.2.2.2.1
      have hy_ge := (htri hy).2.2.2.2.1
      have hcoord : u * x 0 + v * y 0 = -1 := by
        have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hcomb
        simpa [hz1, he₀0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
      have h1 := mul_le_mul_of_nonneg_left hx_ge hu.le
      have h2 := mul_le_mul_of_nonneg_left hy_ge hv.le
      exact mul_left_cancel₀ hu.ne' (by linarith)
    have hxc1 : x 1 = 0 := by
      have h0 := (htri hx).1
      have h3 := (htri hx).2.2.2.1
      linarith
    ext i
    fin_cases i
    · dsimp; rw [hz1, PiLp.neg_apply, he₀0, hxc0]
    · dsimp; rw [hz1, PiLp.neg_apply, he₀1, neg_zero, hxc1]
  have hvch2 : (2 : Fin 3) ∈ vchIndices z₀ := by
    rw [mem_vchIndices_iff, configConvexHull_def, mem_extremePoints_iff_left]
    refine ⟨subset_convexHull ℝ _ ⟨2, rfl⟩, fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨u, v, hu, hv, huv, hcomb⟩ := hxy
    have hxc0 : x 0 = 1 := by
      have hx_le := (htri hx).2.2.2.2.2
      have hy_le := (htri hy).2.2.2.2.2
      have hcoord : u * x 0 + v * y 0 = 1 := by
        have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hcomb
        simpa [hz2, he₀0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
      have h1 := mul_le_mul_of_nonneg_left hx_le hu.le
      have h2 := mul_le_mul_of_nonneg_left hy_le hv.le
      exact mul_left_cancel₀ hu.ne' (by linarith)
    have hxc1 : x 1 = 0 := by
      have h0 := (htri hx).1
      have h2 := (htri hx).2.2.1
      linarith
    ext i
    fin_cases i
    · dsimp; rw [hz2, he₀0, hxc0]
    · dsimp; rw [hz2, he₀1, hxc1]
  have hvch_eq : vchIndices z₀ = Finset.univ := by
    ext j
    fin_cases j <;> simp [hvch0, hvch1, hvch2]
  have htheta0 : thetaVec g z₀ 0 = 0 := by
    rw [thetaVec_def, Fin.sum_univ_three]
    ext i
    fin_cases i <;>
      simp [hz0, hz1, hz2, hgrad, he₀0, he₁0]
  have htheta1 : thetaVec g z₀ 1 = (-2 : ℝ) • e₀ := by
    rw [thetaVec_def, Fin.sum_univ_three]
    ext i
    fin_cases i <;>
      simp [hz0, hz1, hz2, hgrad, he₀0, he₀1, he₁0]; norm_num
  have htheta2 : thetaVec g z₀ 2 = (2 : ℝ) • e₀ := by
    rw [thetaVec_def, Fin.sum_univ_three]
    ext i
    fin_cases i <;>
      simp [hz0, hz1, hz2, hgrad, he₀0, he₀1, he₁0]; norm_num
  have hfriend0 : friendVCH g z₀ 0 = 0 := by
    rw [friendVCH_def]
    refine Fin.le_zero_iff.mp (argStarMax_le_of_max _ _ _ hvch0 fun i _ ↦ ?_)
    simp [htheta0]
  have hfriend1 : friendVCH g z₀ 1 = 1 := by
    rw [friendVCH_def]
    refine argStarMax_eq_of_strict _ _ _ hvch1 fun i _ hi ↦ ?_
    fin_cases i <;> dsimp
    · rw [htheta1, hz0, hz1, inner_smul_left, RCLike.conj_to_real, inner_sub_right,
        inner_neg_right, he₀_inner, he₁_inner_e₀]
      norm_num
    · exact False.elim (hi rfl)
    · rw [htheta1, hz2, hz1, show e₀ - -e₀ = (2 : ℝ) • e₀ by module, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, he₀_inner]
      norm_num
  have hfriend2 : friendVCH g z₀ 2 = 2 := by
    rw [friendVCH_def]
    refine argStarMax_eq_of_strict _ _ _ hvch2 fun i _ hi ↦ ?_
    fin_cases i <;> dsimp
    · rw [htheta2, hz0, hz2, inner_smul_left, RCLike.conj_to_real, inner_sub_right,
        he₀_inner, he₁_inner_e₀]
      norm_num
    · rw [htheta2, hz1, hz2, show -e₀ - e₀ = (-2 : ℝ) • e₀ by module, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, he₀_inner]
      norm_num
    · exact False.elim (hi rfl)
  have hstep : detStep g (1 / 2) z₀ = z₀ := by
    funext k
    rw [detStep_apply]
    fin_cases k <;> dsimp
    · rw [hfriend0]; module
    · rw [hfriend1]; module
    · rw [hfriend2]; module
  refine ⟨hg_conv, hg_even, hg_smooth, hg_nonneg, hvch_eq, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact detTrajectory_zero g (1 / 2) z₀
    | succ n ih => rw [detTrajectory_succ, ih, hstep]
  · intro r hr
    set ε : ℝ := min (1 / 2) (r / 3)
    have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_lt_r : 2 * ε < r := by
      have h1 : ε ≤ r / 3 := min_le_right _ _
      linarith
    let z' : Config 3 2 := ![(1 - ε) • e₁ + ε • e₀, -e₀, e₀]
    have hz'0 : z' 0 = (1 - ε) • e₁ + ε • e₀ := rfl
    have hz'1 : z' 1 = -e₀ := rfl
    have hz'2 : z' 2 = e₀ := rfl
    refine ⟨z', ?_, ?_, ?_⟩
    · intro k
      fin_cases k <;> dsimp
      · rw [hz'0, configConvexHull_def]
        exact (convex_convexHull ℝ (Set.range z₀))
          (subset_convexHull ℝ (Set.range z₀) ⟨0, rfl⟩)
          (subset_convexHull ℝ (Set.range z₀) ⟨2, rfl⟩)
          (by linarith) hε_pos.le (by ring)
      · rw [hz'1, configConvexHull_def]
        exact subset_convexHull ℝ (Set.range z₀) ⟨1, rfl⟩
      · rw [hz'2, configConvexHull_def]
        exact subset_convexHull ℝ (Set.range z₀) ⟨2, rfl⟩
    · rw [dist_pi_lt_iff hr]
      intro k
      fin_cases k <;> dsimp
      · rw [hz'0, hz0, dist_eq_norm]
        have hdiff : ((1 - ε) • e₁ + ε • e₀) - e₁ = ε • (e₀ - e₁) := by module
        have hnorm_le : ‖e₀ - e₁‖ ≤ 2 := by
          calc
            ‖e₀ - e₁‖ ≤ ‖e₀‖ + ‖e₁‖ := norm_sub_le e₀ e₁
            _ = 2 := by rw [he₀_norm, he₁_norm]; norm_num
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
        nlinarith
      · rw [hz'1, hz1, dist_self]
        exact hr
      · rw [hz'2, hz2, dist_self]
        exact hr
    · have hpol0 : polarization g z₀ = 4 / 3 := by
        rw [polarization_apply, Fin.sum_univ_three]
        simp only [Fin.sum_univ_three, hz0, hz1, hz2, g, PiLp.sub_apply, PiLp.neg_apply, he₀0,
          he₁0]
        norm_num
      have hpol' : polarization g z' = 4 / 3 + (4 / 9) * ε ^ 2 := by
        rw [polarization_apply, Fin.sum_univ_three]
        simp only [Fin.sum_univ_three, hz'0, hz'1, hz'2, g, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, he₀0, he₁0]
        ring
      rw [hpol0, hpol']
      have hsq : 0 < (4 / 9 : ℝ) * ε ^ 2 := by positivity
      linarith

end

end Papers.arxiv_2312_14599
