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

public import Papers.arxiv_2312_14599.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convex Hull Geometry and Polarization Gradient Identities

Analytical and convex-geometric lemmas for the polarization opinion model of Jacek Cyranka and
Piotr B. Mucha (*A Polarization Opinion Model Inspired by Bounded Confidence Communications*,
`arXiv:2312.14599v1`).

## Main declarations

* `Papers.arxiv_2312_14599.gradient_neg_of_even`: odd symmetry `\nabla g(-w) = -\nabla g(w)` for
  differentiable even potentials `g`.
* `Papers.arxiv_2312_14599.hasDerivAt_polarization_double_sum` and
  `Papers.arxiv_2312_14599.hasDerivAt_polarization`: time derivative of `L(\bar{z}(t))` along
  continuous-time trajectories `\dot{z}_k = z_{l(k)} - z_k`.
* `Papers.arxiv_2312_14599.gradient_normSq` and `Papers.arxiv_2312_14599.thetaVec_normSq`:
  explicit gradient `\theta[k] = 2(z_k - \{z\})` for the quadratic potential `g(w) = \|w\|^2`.
* `Papers.arxiv_2312_14599.sup_linear_eq_sup_vchIndices`,
  `Papers.arxiv_2312_14599.inner_thetaVec_friendVCH_eq_max`, and
  `Papers.arxiv_2312_14599.inner_thetaVec_friendVCH_nonneg`: linear maximization over
  `CH(\bar{z})` is attained on `VCH(\bar{z})`.
* `Papers.arxiv_2312_14599.configConvexHull_detStep_subset`,
  `Papers.arxiv_2312_14599.configConvexHull_detTrajectory_antitone`, and
  `Papers.arxiv_2312_14599.configConvexHull_stochStep_subset`: invariance and nesting of
  `CH(\bar{z}(t))` under discrete convex-combination updates with `0 ≤ \Delta t ≤ 1`.

## Source correspondence

* Section 3 (Eqs. (12)–(13), (15)–(18), quadratic specialization and convex-hull reduction) and
  Section 5 (Remark) of `arXiv:2312.14599v1`.
-/

public section

namespace Papers.arxiv_2312_14599

noncomputable section

open scoped BigOperators RealInnerProductSpace

/-- For a differentiable even function `g : ℝ^D → ℝ`, the gradient is odd:
`\nabla g(-w) = -\nabla g(w)`. -/
theorem gradient_neg_of_even {D : ℕ} {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hg : Differentiable ℝ g) (heven : ∀ w, g (-w) = g w) (w : EuclideanSpace ℝ (Fin D)) :
    gradient g (-w) = -gradient g w := by
  have h1 : HasFDerivAt g (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))
      (gradient g (-w))) (-w) := (hg (-w)).hasGradientAt.hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin D) ↦ -x)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))) w := (hasFDerivAt_id w).neg
  have hcomp : HasFDerivAt (fun x ↦ g (-x))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D)) (gradient g (-w))).comp
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D)))) w := h1.comp w h2
  have hfun : (fun x ↦ g (-x)) = g := funext heven
  rw [hfun] at hcomp
  have hgrad : HasGradientAt g (-gradient g (-w)) w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hcomp using 1
    ext y
    simp
  have heq : gradient g w = -gradient g (-w) := hgrad.gradient
  exact neg_eq_iff_eq_neg.mp heq.symm

/-- Double-sum time derivative of `L(\bar{z}(t))` along the continuous evolution
`\dot{z}_k(t) = z_{l(k)}(t) - z_k(t)` for a differentiable even potential `g`. -/
theorem hasDerivAt_polarization_double_sum {N D : ℕ} {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hg : Differentiable ℝ g) (heven : ∀ w, g (-w) = g w)
    (l : Fin N → Fin N) (z : ℝ → Config N D) (t : ℝ)
    (hz : ∀ k : Fin N, HasDerivAt (fun s ↦ z s k) (z t (l k) - z t k) t) :
    HasDerivAt (fun s ↦ polarization g (z s))
      ((2 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ m : Fin N,
        inner ℝ (gradient g (z t k - z t m)) (z t (l k) - z t k)) t := by
  have hterm : ∀ k m : Fin N, HasDerivAt (fun s ↦ g (z s k - z s m))
      (inner ℝ (gradient g (z t k - z t m)) ((z t (l k) - z t k) - (z t (l m) - z t m))) t := by
    intro k m
    have hg' : HasFDerivAt g (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))
        (gradient g (z t k - z t m))) (z t k - z t m) :=
      (hg (z t k - z t m)).hasGradientAt.hasFDerivAt
    have hdiff : HasDerivAt (fun s ↦ z s k - z s m)
        ((z t (l k) - z t k) - (z t (l m) - z t m)) t := (hz k).sub (hz m)
    exact hg'.comp_hasDerivAt t hdiff
  have hsum : HasDerivAt
      (fun s ↦ (1 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ m : Fin N, g (z s k - z s m))
      ((1 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ m : Fin N,
        inner ℝ (gradient g (z t k - z t m)) ((z t (l k) - z t k) - (z t (l m) - z t m))) t := by
    refine (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun m _ ↦ hterm k m).const_mul _
  have hfn : (fun s ↦ polarization g (z s)) =
      (fun s ↦ (1 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ m : Fin N, g (z s k - z s m)) := by
    funext s
    exact polarization_apply g (z s)
  rw [hfn]
  convert hsum using 1
  have hsplit : ∑ k : Fin N, ∑ m : Fin N,
      inner ℝ (gradient g (z t k - z t m)) ((z t (l k) - z t k) - (z t (l m) - z t m)) =
      (∑ k : Fin N, ∑ m : Fin N, inner ℝ (gradient g (z t k - z t m)) (z t (l k) - z t k)) -
      (∑ k : Fin N, ∑ m : Fin N, inner ℝ (gradient g (z t k - z t m)) (z t (l m) - z t m)) := by
    simp only [inner_sub_right, Finset.sum_sub_distrib]
  have hswap :
      (∑ k : Fin N, ∑ m : Fin N, inner ℝ (gradient g (z t k - z t m)) (z t (l m) - z t m)) =
      -(∑ k : Fin N, ∑ m : Fin N, inner ℝ (gradient g (z t k - z t m)) (z t (l k) - z t k)) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg : z t k - z t m = -(z t m - z t k) := (neg_sub (z t m) (z t k)).symm
    rw [hneg, gradient_neg_of_even hg heven, inner_neg_left]
  rw [hsplit, hswap]
  ring

/-- Single-sum time derivative of `L(\bar{z}(t))` in terms of `\theta[k, t]`:
`\frac{d}{dt} L(\bar{z}(t)) = \frac{2}{N} \sum_{k=1}^N \theta[k, t] \cdot
(z_{l(k)}(t) - z_k(t))`. -/
theorem hasDerivAt_polarization {N D : ℕ} [NeZero N] {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hg : Differentiable ℝ g) (heven : ∀ w, g (-w) = g w)
    (l : Fin N → Fin N) (z : ℝ → Config N D) (t : ℝ)
    (hz : ∀ k : Fin N, HasDerivAt (fun s ↦ z s k) (z t (l k) - z t k) t) :
    HasDerivAt (fun s ↦ polarization g (z s))
      ((2 / (N : ℝ)) * ∑ k : Fin N, inner ℝ (thetaVec g (z t) k) (z t (l k) - z t k)) t := by
  convert hasDerivAt_polarization_double_sum hg heven l z t hz using 1
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hinner : ∀ k : Fin N, inner ℝ (thetaVec g (z t) k) (z t (l k) - z t k) =
      (1 / (N : ℝ)) * ∑ m : Fin N, inner ℝ (gradient g (z t k - z t m)) (z t (l k) - z t k) := by
    intro k
    rw [thetaVec_def, inner_smul_left, sum_inner, RCLike.conj_to_real]
  have hsum_eq : ∑ k : Fin N, inner ℝ (thetaVec g (z t) k) (z t (l k) - z t k) =
      (1 / (N : ℝ)) * ∑ k : Fin N, ∑ m : Fin N,
        inner ℝ (gradient g (z t k - z t m)) (z t (l k) - z t k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hinner k
  rw [hsum_eq]
  field_simp

/-- Gradient of the quadratic potential `g(w) = \|w\|^2` on `ℝ^D` is `\nabla g(w) = 2 w`. -/
theorem gradient_normSq {D : ℕ} (w : EuclideanSpace ℝ (Fin D)) :
    gradient (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 2) w = (2 : ℝ) • w := by
  have hgrad : HasGradientAt (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 2) ((2 : ℝ) • w) w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasFDerivAt_id w).norm_sq.congr_fderiv ?_
    ext y
    simp [two_smul]
  exact hgrad.gradient

/-- For `g(w) = \|w\|^2`, `\theta[k] = 2 (z_k - \{z\})`. -/
theorem thetaVec_normSq {N D : ℕ} (z : Config N D) (k : Fin N) :
    thetaVec (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 2) z k =
      (2 : ℝ) • (z k - centerOfMass z) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Fin.pos k))
  have hsc : (1 / (N : ℝ)) * (2 * (N : ℝ)) = 2 := by field_simp
  rw [thetaVec_def, centerOfMass_apply]
  simp_rw [gradient_normSq, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [smul_sub, smul_smul, hsc]
  module

/-- Any real linear functional `φ : ℝ^D →ₗ[ℝ] ℝ` attains the same maximum over all agent
positions `\{z_1, \dots, z_N\}` as over the extreme-point vertex subset `VCH(\bar{z})`. -/
theorem sup_linear_eq_sup_vchIndices {N D : ℕ} [NeZero N] (z : Config N D)
    (φ : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ φ (z j)) =
      (vchIndices z).sup' (vchIndices_nonempty z) (fun j ↦ φ (z j)) := by
  refine le_antisymm ?_ (Finset.sup'_mono _ (Finset.subset_univ _) _)
  set M := (vchIndices z).sup' (vchIndices_nonempty z) (fun j ↦ φ (z j))
  set S : Set (EuclideanSpace ℝ (Fin D)) := configConvexHull z ∩ {w | φ w ≤ M}
  have hcomp : IsCompact (configConvexHull z) := by
    rw [configConvexHull_def]
    exact (Set.finite_range z).isCompact_convexHull ℝ
  have hconv : Convex ℝ (configConvexHull z) := by
    rw [configConvexHull_def]
    exact convex_convexHull ℝ (Set.range z)
  have hS_conv : Convex ℝ S :=
    hconv.inter (convex_halfSpace_le φ.isLinear M)
  have hS_closed : IsClosed S :=
    hcomp.isClosed.inter (isClosed_le φ.continuous_of_finiteDimensional continuous_const)
  have hext_sub : (configConvexHull z).extremePoints ℝ ⊆ S := by
    intro v hv
    have hv_range : v ∈ Set.range z := by
      rw [configConvexHull_def] at hv
      exact extremePoints_convexHull_subset hv
    obtain ⟨j, rfl⟩ := hv_range
    refine ⟨?_, Finset.le_sup' (fun i ↦ φ (z i)) ((mem_vchIndices_iff z j).mpr hv)⟩
    rw [configConvexHull_def]
    exact subset_convexHull ℝ (Set.range z) ⟨j, rfl⟩
  have hKM : configConvexHull z ⊆ S := by
    rw [← closure_convexHull_extremePoints hcomp hconv]
    exact hS_closed.closure_subset_iff.mpr (convexHull_min hext_sub hS_conv)
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  have hzj : z j ∈ configConvexHull z := by
    rw [configConvexHull_def]
    exact subset_convexHull ℝ (Set.range z) ⟨j, rfl⟩
  exact (hKM hzj).2

/-- Maximizing `\theta[k] \cdot (z_j - z_k)` over `j \in VCH(\bar{z})` attains the global maximum
over all agents `j \in \{1, \dots, N\}`. -/
theorem inner_thetaVec_friendVCH_eq_max {N D : ℕ} [NeZero N]
    (g : EuclideanSpace ℝ (Fin D) → ℝ) (z : Config N D) (k : Fin N) :
    inner ℝ (thetaVec g z k) (z (friendVCH g z k) - z k) =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ inner ℝ (thetaVec g z k) (z j - z k)) := by
  let φ : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] ℝ := (innerSL ℝ (thetaVec g z k)).toLinearMap
  have hlin : ∀ j : Fin N, inner ℝ (thetaVec g z k) (z j - z k) = φ (z j) - φ (z k) := by
    intro j
    simp [φ, inner_sub_right]
  have hvch_eq : inner ℝ (thetaVec g z k) (z (friendVCH g z k) - z k) =
      (vchIndices z).sup' (vchIndices_nonempty z)
        (fun j ↦ inner ℝ (thetaVec g z k) (z j - z k)) := by
    rw [friendVCH_def]
    refine le_antisymm ?_ ?_
    · exact Finset.le_sup' (fun j ↦ inner ℝ (thetaVec g z k) (z j - z k))
        (argStarMax_mem (vchIndices z) (vchIndices_nonempty z) _)
    · refine Finset.sup'_le _ _ fun j hj ↦ ?_
      exact le_argStarMax (vchIndices z) (vchIndices_nonempty z)
        (fun i ↦ inner ℝ (thetaVec g z k) (z i - z k)) hj
  rw [hvch_eq]
  simp_rw [hlin]
  have hsub1 : (vchIndices z).sup' (vchIndices_nonempty z) (fun j ↦ φ (z j) - φ (z k)) =
      (vchIndices z).sup' (vchIndices_nonempty z) (fun j ↦ φ (z j)) - φ (z k) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j hj ↦ sub_le_sub_right
        (Finset.le_sup' (fun i ↦ φ (z i)) hj) _
    · rw [sub_le_iff_le_add]
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      linarith [Finset.le_sup' (fun i ↦ φ (z i) - φ (z k)) hj]
  have hsub2 : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ φ (z j) - φ (z k)) =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ φ (z j)) - φ (z k) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j hj ↦ sub_le_sub_right
        (Finset.le_sup' (fun i ↦ φ (z i)) hj) _
    · rw [sub_le_iff_le_add]
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      linarith [Finset.le_sup' (fun i ↦ φ (z i) - φ (z k)) hj]
  rw [hsub1, hsub2, sup_linear_eq_sup_vchIndices z φ]

/-- The leader direction `z_{l(k)} - z_k` has nonnegative inner product with `\theta[k]`. -/
theorem inner_thetaVec_friendVCH_nonneg {N D : ℕ} [NeZero N]
    (g : EuclideanSpace ℝ (Fin D) → ℝ) (z : Config N D) (k : Fin N) :
    0 ≤ inner ℝ (thetaVec g z k) (z (friendVCH g z k) - z k) := by
  rw [inner_thetaVec_friendVCH_eq_max]
  have hk : inner ℝ (thetaVec g z k) (z k - z k) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ inner ℝ (thetaVec g z k) (z j - z k)) :=
    Finset.le_sup' (fun j ↦ inner ℝ (thetaVec g z k) (z j - z k)) (Finset.mem_univ k)
  simpa using hk

/-- Any convex-combination update `z'_k = (1 - \Delta t) z_k + \Delta t z_{l(k)}` with
`0 ≤ \Delta t ≤ 1` preserves containment in the convex hull `CH(\bar{z})`. -/
theorem configConvexHull_convexComb_subset {N D : ℕ} (l : Fin N → Fin N)
    {Δt : ℝ} (h0 : 0 ≤ Δt) (h1 : Δt ≤ 1) (z : Config N D) :
    configConvexHull (fun k ↦ (1 - Δt) • z k + Δt • z (l k)) ⊆ configConvexHull z := by
  rw [configConvexHull_def, configConvexHull_def]
  refine convexHull_min ?_ (convex_convexHull ℝ (Set.range z))
  rintro _ ⟨k, rfl⟩
  exact (convex_convexHull ℝ (Set.range z))
    (subset_convexHull ℝ (Set.range z) ⟨k, rfl⟩)
    (subset_convexHull ℝ (Set.range z) ⟨l k, rfl⟩)
    (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 Δt)

/-- One deterministic step preserves containment in `CH(\bar{z})`:
`CH(\bar{z}(t + \Delta t)) \subseteq CH(\bar{z}(t))` for `0 ≤ \Delta t ≤ 1`. -/
theorem configConvexHull_detStep_subset {N D : ℕ} [NeZero N]
    (g : EuclideanSpace ℝ (Fin D) → ℝ) {Δt : ℝ} (h0 : 0 ≤ Δt) (h1 : Δt ≤ 1)
    (z : Config N D) :
    configConvexHull (detStep g Δt z) ⊆ configConvexHull z := by
  have hfun : detStep g Δt z = fun k ↦ (1 - Δt) • z k + Δt • z (friendVCH g z k) := by
    funext k
    exact detStep_apply g Δt z k
  rw [hfun]
  exact configConvexHull_convexComb_subset (friendVCH g z) h0 h1 z

/-- Nested convex hulls along deterministic trajectories:
`CH(\bar{z}(n \Delta t)) \subseteq CH(\bar{z}(m \Delta t))` for `m ≤ n` and `0 ≤ \Delta t ≤ 1`. -/
theorem configConvexHull_detTrajectory_antitone {N D : ℕ} [NeZero N]
    (g : EuclideanSpace ℝ (Fin D) → ℝ) {Δt : ℝ} (h0 : 0 ≤ Δt) (h1 : Δt ≤ 1)
    (z₀ : Config N D) {m n : ℕ} (hmn : m ≤ n) :
    configConvexHull (detTrajectory g Δt z₀ n) ⊆ configConvexHull (detTrajectory g Δt z₀ m) := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    rw [detTrajectory_succ]
    exact (configConvexHull_detStep_subset g h0 h1 _).trans ih

/-- One stochastic subsampled step preserves containment in `CH(\bar{z})` for `0 ≤ \Delta t ≤ 1`. -/
theorem configConvexHull_stochStep_subset {N D S : ℕ} [NeZero N]
    (g : EuclideanSpace ℝ (Fin D) → ℝ) {Δt : ℝ} (h0 : 0 ≤ Δt) (h1 : Δt ≤ 1)
    (samples : Fin N → Fin S → Fin N) (z : Config N D) :
    configConvexHull (stochStep g Δt samples z) ⊆ configConvexHull z := by
  have hfun : stochStep g Δt samples z =
      fun k ↦ (1 - Δt) • z k + Δt • z (friendSubsample g z (samples k) k) := by
    funext k
    exact stochStep_apply g Δt samples z k
  rw [hfun]
  exact configConvexHull_convexComb_subset (fun k ↦ friendSubsample g z (samples k) k) h0 h1 z

/-- One epoch of Algorithm 1 (`stochSimEpoch`) preserves containment in `CH(\bar{z})` for
`0 ≤ \Delta t ≤ 1`. -/
theorem configConvexHull_stochSimEpoch_subset {N D S : ℕ} [NeZero N]
    (g : EuclideanSpace ℝ (Fin D) → ℝ) {Δt : ℝ} (h0 : 0 ≤ Δt) (h1 : Δt ≤ 1)
    (batches : List (Finset (Fin N) × (Fin N → Fin S → Fin N))) (z : Config N D) :
    configConvexHull (stochSimEpoch g Δt batches z) ⊆ configConvexHull z := by
  have hfun : stochSimEpoch g Δt batches z =
      fun k ↦ (1 - Δt) • z k + Δt • z (stochSimLeader g batches z k) := by
    funext k
    exact stochSimEpoch_apply g Δt batches z k
  rw [hfun]
  exact configConvexHull_convexComb_subset (stochSimLeader g batches z) h0 h1 z

end

end Papers.arxiv_2312_14599
