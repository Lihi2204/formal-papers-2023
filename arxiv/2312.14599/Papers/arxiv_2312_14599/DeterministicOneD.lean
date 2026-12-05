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

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Finset.Sort

/-!
# Unconditional 1D Quadratic Convergence and Edge Stabilization

Unconditional Theorem 1 (Section 3) convergence and eventual communication-edge stabilization for
the one-dimensional quadratic polarization model (`D = 1`, `g(w) = \|w\|^2`, `0 < \Delta t < 1`) of
Jacek Cyranka and Piotr B. Mucha (*A Polarization Opinion Model Inspired by Bounded Confidence
Communications*, `arXiv:2312.14599v1`).

## Main declarations

* `Papers.arxiv_2312_14599.polarization_normSq_detStep_sub_ge`: quadratic step-increment lower
  bound `L(\mathrm{detStep}(\Delta t, \bar{z})) - L(\bar{z}) \ge (\Delta t^2 / N^2) \sum_{k,m}
  \|(z_{l(k)} - z_k) - (z_{l(m)} - z_m)\|^2` in arbitrary dimension `D`.
* `Papers.arxiv_2312_14599.detTrajectory_quadratic_oneD_converges`: unconditional trajectory
  convergence, extreme-point cluster limits, and eventual constancy of `friendVCH` (hence exact
  preservation of directed communication edges `E(t)` for `t \ge t^*`) in `1D` quadratic dynamics.

## Source correspondence

* Section 3 (quadratic specialization, Theorem 1, and Eq. (19)) of `arXiv:2312.14599v1`.
-/

public section

namespace Papers.arxiv_2312_14599

noncomputable section

open Filter Topology
open scoped BigOperators RealInnerProductSpace

/-- Quadratic one-step polarization increment lower bound in arbitrary dimension `D`:
for `g(w) = \|w\|^2` and `\Delta t \ge 0`, `L(\mathrm{detStep}(g, \Delta t, \bar{z})) -
L(\bar{z})` is bounded below by `(\Delta t^2 / N^2) \sum_{k,m} \|(z_{l(k)} - z_k) -
(z_{l(m)} - z_m)\|^2`. -/
theorem polarization_normSq_detStep_sub_ge {N D : ℕ} [NeZero N] {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (z : Config N D) :
    (Δt ^ 2 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ m : Fin N,
        ‖(z (friendVCH (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖w‖ ^ 2) z k) - z k) -
          (z (friendVCH (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖w‖ ^ 2) z m) - z m)‖ ^ 2 ≤
      polarization (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖w‖ ^ 2)
          (detStep (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖w‖ ^ 2) Δt z) -
        polarization (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖w‖ ^ 2) z := by
  let g : EuclideanSpace ℝ (Fin D) → ℝ := fun w ↦ ‖w‖ ^ 2
  let l := friendVCH g z
  let z' := detStep g Δt z
  let v : Fin N → EuclideanSpace ℝ (Fin D) := fun k ↦ z' k - z k
  have hg : Differentiable ℝ g := fun w ↦ (hasStrictFDerivAt_norm_sq w).differentiableAt
  have heven : ∀ w, g (-w) = g w := fun w ↦ by simp [g]
  have hv : ∀ k : Fin N, v k = Δt • (z (l k) - z k) := by
    intro k
    dsimp [v, z', l]
    rw [detStep_apply]
    module
  have hdiff : ∀ k m : Fin N,
      g (z' k - z' m) - g (z k - z m) =
        inner ℝ (gradient g (z k - z m)) (v k - v m) + ‖v k - v m‖ ^ 2 := by
    intro k m
    have hvec : z' k - z' m = (z k - z m) + (v k - v m) := by
      dsimp [v]
      abel
    have hgrad : inner ℝ (gradient g (z k - z m)) (v k - v m) =
        2 * inner ℝ (z k - z m) (v k - v m) := by
      dsimp [g]
      rw [gradient_normSq, inner_smul_left, RCLike.conj_to_real]
    dsimp [g]
    rw [hvec, norm_add_sq_real, hgrad]
    ring
  have hsum :
      polarization g z' - polarization g z =
        (1 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ m : Fin N,
            inner ℝ (gradient g (z k - z m)) (v k - v m) +
          (1 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ m : Fin N, ‖v k - v m‖ ^ 2 := by
    rw [polarization_apply, polarization_apply, ← mul_sub, ← mul_add]
    congr 1
    simp_rw [← Finset.sum_sub_distrib, hdiff, Finset.sum_add_distrib]
  have hlin :
      (1 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ m : Fin N,
          inner ℝ (gradient g (z k - z m)) (v k - v m) =
        (2 * Δt / (N : ℝ)) * ∑ k : Fin N, inner ℝ (thetaVec g z k) (z (l k) - z k) := by
    have hsplit : ∑ k : Fin N, ∑ m : Fin N,
        inner ℝ (gradient g (z k - z m)) (v k - v m) =
        (∑ k : Fin N, ∑ m : Fin N, inner ℝ (gradient g (z k - z m)) (v k)) -
        (∑ k : Fin N, ∑ m : Fin N, inner ℝ (gradient g (z k - z m)) (v m)) := by
      simp only [inner_sub_right, Finset.sum_sub_distrib]
    have hswap :
        (∑ k : Fin N, ∑ m : Fin N, inner ℝ (gradient g (z k - z m)) (v m)) =
        -(∑ k : Fin N, ∑ m : Fin N, inner ℝ (gradient g (z k - z m)) (v k)) := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hneg : z k - z m = -(z m - z k) := (neg_sub (z m) (z k)).symm
      rw [hneg, gradient_neg_of_even hg heven, inner_neg_left]
    have hinner : ∀ k : Fin N, inner ℝ (thetaVec g z k) (v k) =
        (1 / (N : ℝ)) * ∑ m : Fin N, inner ℝ (gradient g (z k - z m)) (v k) := by
      intro k
      rw [thetaVec_def, inner_smul_left, sum_inner, RCLike.conj_to_real]
    have hsum_eq : ∑ k : Fin N, inner ℝ (thetaVec g z k) (v k) =
        (1 / (N : ℝ)) * ∑ k : Fin N, ∑ m : Fin N,
          inner ℝ (gradient g (z k - z m)) (v k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hinner k
    have hv_inner : ∑ k : Fin N, inner ℝ (thetaVec g z k) (v k) =
        Δt * ∑ k : Fin N, inner ℝ (thetaVec g z k) (z (l k) - z k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hv k, inner_smul_right]
    rw [hsplit, hswap, sub_neg_eq_add, ← two_mul]
    calc
      (1 / (N : ℝ) ^ 2) *
          (2 * ∑ k : Fin N, ∑ m : Fin N, inner ℝ (gradient g (z k - z m)) (v k))
        = (2 / (N : ℝ)) *
            ((1 / (N : ℝ)) * ∑ k : Fin N, ∑ m : Fin N,
              inner ℝ (gradient g (z k - z m)) (v k)) := by ring
      _ = (2 / (N : ℝ)) * ∑ k : Fin N, inner ℝ (thetaVec g z k) (v k) := by rw [hsum_eq]
      _ = (2 / (N : ℝ)) * (Δt * ∑ k : Fin N, inner ℝ (thetaVec g z k) (z (l k) - z k)) := by
          rw [hv_inner]
      _ = (2 * Δt / (N : ℝ)) * ∑ k : Fin N, inner ℝ (thetaVec g z k) (z (l k) - z k) := by ring
  have hquad :
      (1 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ m : Fin N, ‖v k - v m‖ ^ 2 =
        (Δt ^ 2 / (N : ℝ) ^ 2) *
          ∑ k : Fin N, ∑ m : Fin N, ‖(z (l k) - z k) - (z (l m) - z m)‖ ^ 2 := by
    have hterm : ∀ k m : Fin N,
        ‖v k - v m‖ ^ 2 = Δt ^ 2 * ‖(z (l k) - z k) - (z (l m) - z m)‖ ^ 2 := by
      intro k m
      have hsub : v k - v m = Δt • ((z (l k) - z k) - (z (l m) - z m)) := by
        rw [hv k, hv m]
        module
      rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  have hlin_nonneg :
      0 ≤ (2 * Δt / (N : ℝ)) * ∑ k : Fin N, inner ℝ (thetaVec g z k) (z (l k) - z k) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact inner_thetaVec_friendVCH_nonneg g z k
  rw [hsum, hlin, hquad]
  linarith

private lemma oneD_ext_of_le_all {N : ℕ} (z : Config N 1) {j₀ : Fin N}
    (hle : ∀ j : Fin N, z j₀ 0 ≤ z j 0) :
    j₀ ∈ vchIndices z := by
  rw [mem_vchIndices_iff, configConvexHull_def, mem_extremePoints_iff_left]
  have hbox : convexHull ℝ (Set.range z) ⊆
      {w : EuclideanSpace ℝ (Fin 1) | z j₀ 0 ≤ w 0} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨j, rfl⟩
      exact hle j
    · intro x hx y hy u v hu hv huv
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      have h1 : u * z j₀ 0 ≤ u * x 0 := mul_le_mul_of_nonneg_left hx hu
      have h2 : v * z j₀ 0 ≤ v * y 0 := mul_le_mul_of_nonneg_left hy hv
      have htot : u * z j₀ 0 + v * z j₀ 0 = z j₀ 0 := by rw [← add_mul, huv, one_mul]
      linarith
  refine ⟨subset_convexHull ℝ _ ⟨j₀, rfl⟩, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨u, v, hu, hv, huv, hcomb⟩ := hxy
  have hx_ge : z j₀ 0 ≤ x 0 := hbox hx
  have hy_ge : z j₀ 0 ≤ y 0 := hbox hy
  have hcoord : u * x 0 + v * y 0 = z j₀ 0 := by
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hcomb
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hux : u * z j₀ 0 ≤ u * x 0 := mul_le_mul_of_nonneg_left hx_ge hu.le
  have hvy : v * z j₀ 0 ≤ v * y 0 := mul_le_mul_of_nonneg_left hy_ge hv.le
  have htot : u * z j₀ 0 + v * z j₀ 0 = z j₀ 0 := by rw [← add_mul, huv, one_mul]
  have hux_eq : u * x 0 = u * z j₀ 0 := by linarith
  have hx0 : x 0 = z j₀ 0 := mul_left_cancel₀ hu.ne' hux_eq
  ext i
  fin_cases i
  exact hx0

private lemma oneD_ext_of_all_le {N : ℕ} (z : Config N 1) {j₁ : Fin N}
    (hle : ∀ j : Fin N, z j 0 ≤ z j₁ 0) :
    j₁ ∈ vchIndices z := by
  rw [mem_vchIndices_iff, configConvexHull_def, mem_extremePoints_iff_left]
  have hbox : convexHull ℝ (Set.range z) ⊆
      {w : EuclideanSpace ℝ (Fin 1) | w 0 ≤ z j₁ 0} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨j, rfl⟩
      exact hle j
    · intro x hx y hy u v hu hv huv
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      have h1 : u * x 0 ≤ u * z j₁ 0 := mul_le_mul_of_nonneg_left hx hu
      have h2 : v * y 0 ≤ v * z j₁ 0 := mul_le_mul_of_nonneg_left hy hv
      have htot : u * z j₁ 0 + v * z j₁ 0 = z j₁ 0 := by rw [← add_mul, huv, one_mul]
      linarith
  refine ⟨subset_convexHull ℝ _ ⟨j₁, rfl⟩, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨u, v, hu, hv, huv, hcomb⟩ := hxy
  have hx_le : x 0 ≤ z j₁ 0 := hbox hx
  have hy_le : y 0 ≤ z j₁ 0 := hbox hy
  have hcoord : u * x 0 + v * y 0 = z j₁ 0 := by
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hcomb
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hux : u * x 0 ≤ u * z j₁ 0 := mul_le_mul_of_nonneg_left hx_le hu.le
  have hvy : v * y 0 ≤ v * z j₁ 0 := mul_le_mul_of_nonneg_left hy_le hv.le
  have htot : u * z j₁ 0 + v * z j₁ 0 = z j₁ 0 := by rw [← add_mul, huv, one_mul]
  have hux_eq : u * x 0 = u * z j₁ 0 := by linarith
  have hx0 : x 0 = z j₁ 0 := mul_left_cancel₀ hu.ne' hux_eq
  ext i
  fin_cases i
  exact hx0

private lemma oneD_val_eq_min_or_max_of_mem_vchIndices {N : ℕ} (z : Config N 1)
    {i_min i_max : Fin N} (hmin : ∀ j : Fin N, z i_min 0 ≤ z j 0)
    (hmax : ∀ j : Fin N, z j 0 ≤ z i_max 0)
    {j : Fin N} (hj : j ∈ vchIndices z) :
    z j 0 = z i_min 0 ∨ z j 0 = z i_max 0 := by
  by_contra hneither
  push Not at hneither
  have hj_gt : z i_min 0 < z j 0 := lt_of_le_of_ne (hmin j) (Ne.symm hneither.1)
  have hj_lt : z j 0 < z i_max 0 := lt_of_le_of_ne (hmax j) hneither.2
  have hspan : 0 < z i_max 0 - z i_min 0 := by linarith
  let t₁ : ℝ := (z i_max 0 - z j 0) / (z i_max 0 - z i_min 0)
  let t₂ : ℝ := (z j 0 - z i_min 0) / (z i_max 0 - z i_min 0)
  have ht₁ : 0 < t₁ := div_pos (by linarith) hspan
  have ht₂ : 0 < t₂ := div_pos (by linarith) hspan
  have ht₁₂ : t₁ + t₂ = 1 := by
    dsimp [t₁, t₂]
    field_simp [hspan.ne']
    ring
  have hseg : z j ∈ openSegment ℝ (z i_min) (z i_max) := by
    refine ⟨t₁, t₂, ht₁, ht₂, ht₁₂, ?_⟩
    ext i
    fin_cases i
    simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t₁, t₂]
    field_simp [hspan.ne']
    ring
  rw [mem_vchIndices_iff, configConvexHull_def, mem_extremePoints_iff_left] at hj
  have h0_in : z i_min ∈ convexHull ℝ (Set.range z) := subset_convexHull ℝ _ ⟨i_min, rfl⟩
  have h1_in : z i_max ∈ convexHull ℝ (Set.range z) := subset_convexHull ℝ _ ⟨i_max, rfl⟩
  have heq := hj.2 (z i_min) h0_in (z i_max) h1_in hseg
  have hcoord := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) heq
  linarith

private lemma oneD_eq_of_coord_eq {u v : EuclideanSpace ℝ (Fin 1)} (h : u 0 = v 0) : u = v := by
  ext i
  fin_cases i
  exact h

private lemma oneD_inner_eq {u v : EuclideanSpace ℝ (Fin 1)} :
    inner ℝ u v = u 0 * v 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma oneD_norm_eq {u : EuclideanSpace ℝ (Fin 1)} : ‖u‖ = |u 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma oneD_thetaVec_normSq_coord {N : ℕ} (z : Config N 1) (k : Fin N) :
    thetaVec (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) z k 0 =
      2 * (z k 0 - centerOfMass z 0) := by
  rw [thetaVec_normSq, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

private lemma oneD_centerOfMass_bounds {N : ℕ} [NeZero N] (z : Config N 1)
    {m₀ M₀ : ℝ} {j_min j_max : Fin N}
    (hlo : ∀ j : Fin N, m₀ ≤ z j 0) (hhi : ∀ j : Fin N, z j 0 ≤ M₀)
    (hjmin : z j_min 0 = m₀) (hjmax : z j_max 0 = M₀) :
    m₀ + (M₀ - m₀) / (N : ℝ) ≤ centerOfMass z 0 ∧
      centerOfMass z 0 ≤ M₀ - (M₀ - m₀) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ge1 : 1 ≤ N := NeZero.pos N
  have hcom_eq : centerOfMass z 0 = (1 / (N : ℝ)) * ∑ j : Fin N, z j 0 := by
    rw [centerOfMass_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  have hcard_erase : ∀ i : Fin N, ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    intro i
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hN_ge1, Nat.cast_one]
  constructor
  · have hsum_ge : (N : ℝ) * m₀ + (M₀ - m₀) ≤ ∑ j : Fin N, z j 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j : Fin N ↦ z j 0) (Finset.mem_univ j_max)
      have herase_ge :
          ∑ _j ∈ Finset.univ.erase j_max, m₀ ≤ ∑ j ∈ Finset.univ.erase j_max, z j 0 :=
        Finset.sum_le_sum fun j _ ↦ hlo j
      rw [Finset.sum_const, nsmul_eq_mul, hcard_erase j_max] at herase_ge
      linarith
    rw [hcom_eq]
    calc
      m₀ + (M₀ - m₀) / (N : ℝ) = (1 / (N : ℝ)) * ((N : ℝ) * m₀ + (M₀ - m₀)) := by
        field_simp [hN_pos.ne']
      _ ≤ (1 / (N : ℝ)) * ∑ j : Fin N, z j 0 :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  · have hsum_le : ∑ j : Fin N, z j 0 ≤ (N : ℝ) * M₀ - (M₀ - m₀) := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j : Fin N ↦ z j 0) (Finset.mem_univ j_min)
      have herase_le :
          ∑ j ∈ Finset.univ.erase j_min, z j 0 ≤ ∑ _j ∈ Finset.univ.erase j_min, M₀ :=
        Finset.sum_le_sum fun j _ ↦ hhi j
      rw [Finset.sum_const, nsmul_eq_mul, hcard_erase j_min] at herase_le
      linarith
    rw [hcom_eq]
    calc
      (1 / (N : ℝ)) * ∑ j : Fin N, z j 0 ≤ (1 / (N : ℝ)) * ((N : ℝ) * M₀ - (M₀ - m₀)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = M₀ - (M₀ - m₀) / (N : ℝ) := by
        field_simp [hN_pos.ne']

private lemma normSq_convexOn (D : ℕ) :
    ConvexOn ℝ Set.univ (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖w‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * inner ℝ x y + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have h2 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 -
      (a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * inner ℝ x y + b ^ 2 * ‖y‖ ^ 2) =
      a * b * ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real]
    have ha1 : a * (1 - a) = a * b := by rw [← hab]; ring
    have hb1 : b * (1 - b) = a * b := by rw [← hab]; ring
    nlinarith [ha1, hb1]
  have hnonneg : 0 ≤ a * b * ‖x - y‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  dsimp only [smul_eq_mul]
  linarith

private lemma oneD_quad_bounds {N : ℕ} [NeZero N] {Δt m₀ M₀ : ℝ}
    (h0 : 0 < Δt) (h1 : Δt < 1) (hmM : m₀ < M₀) (z₀ : Config N 1)
    (hmin_all : ∀ j : Fin N, m₀ ≤ z₀ j 0) (hmax_all : ∀ j : Fin N, z₀ j 0 ≤ M₀)
    {j_min j_max : Fin N} (hjmin₀ : z₀ j_min 0 = m₀) (hjmax₀ : z₀ j_max 0 = M₀) :
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ ‖w‖ ^ 2
    ∀ n : ℕ,
      (∀ j : Fin N, m₀ ≤ detTrajectory g Δt z₀ n j 0 ∧ detTrajectory g Δt z₀ n j 0 ≤ M₀) ∧
      (∀ j : Fin N, detTrajectory g Δt z₀ n j 0 = m₀ ↔ z₀ j 0 = m₀) ∧
      (∀ j : Fin N, detTrajectory g Δt z₀ n j 0 = M₀ ↔ z₀ j 0 = M₀) := by
  intro g n
  induction n with
  | zero =>
    refine ⟨fun j ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [detTrajectory_zero]; exact ⟨hmin_all j, hmax_all j⟩
    · rw [detTrajectory_zero]
    · rw [detTrajectory_zero]
  | succ n ih =>
    rcases ih with ⟨ih1, ih2, ih3⟩
    let z := detTrajectory g Δt z₀ n
    have hjmin_val : z j_min 0 = m₀ := (ih2 j_min).mpr hjmin₀
    have hjmax_val : z j_max 0 = M₀ := (ih3 j_max).mpr hjmax₀
    have hmin_z : ∀ j : Fin N, z j_min 0 ≤ z j 0 := fun j ↦ by rw [hjmin_val]; exact (ih1 j).1
    have hmax_z : ∀ j : Fin N, z j 0 ≤ z j_max 0 := fun j ↦ by rw [hjmax_val]; exact (ih1 j).2
    have hvch_vals : ∀ j : Fin N, z (friendVCH g z j) 0 = m₀ ∨ z (friendVCH g z j) 0 = M₀ := by
      intro j
      have hmem : friendVCH g z j ∈ vchIndices z := by
        rw [friendVCH_def]
        exact argStarMax_mem (vchIndices z) (vchIndices_nonempty z) _
      have hdisj := oneD_val_eq_min_or_max_of_mem_vchIndices z hmin_z hmax_z hmem
      rwa [hjmin_val, hjmax_val] at hdisj
    have hcom := oneD_centerOfMass_bounds z (fun j ↦ (ih1 j).1) (fun j ↦ (ih1 j).2)
      hjmin_val hjmax_val
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hcom_gt : m₀ < centerOfMass z 0 := by
      have : 0 < (M₀ - m₀) / (N : ℝ) := div_pos (sub_pos.mpr hmM) hN_pos
      linarith [hcom.1]
    have hcom_lt : centerOfMass z 0 < M₀ := by
      have : 0 < (M₀ - m₀) / (N : ℝ) := div_pos (sub_pos.mpr hmM) hN_pos
      linarith [hcom.2]
    have hstep_coord : ∀ j : Fin N,
        detTrajectory g Δt z₀ (n + 1) j 0 = (1 - Δt) * z j 0 + Δt * z (friendVCH g z j) 0 := by
      intro j
      rw [detTrajectory_succ, detStep_apply]
      simp [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [hstep_coord j]
      have hlead_lo : m₀ ≤ z (friendVCH g z j) 0 := by
        rcases hvch_vals j with h | h <;> linarith
      have hlead_hi : z (friendVCH g z j) 0 ≤ M₀ := by
        rcases hvch_vals j with h | h <;> linarith
      constructor <;> nlinarith [(ih1 j).1, (ih1 j).2]
    · intro j
      rw [hstep_coord j]
      constructor
      · intro heq
        have hlead_lo : m₀ ≤ z (friendVCH g z j) 0 := by
          rcases hvch_vals j with h | h <;> linarith
        have hzj : z j 0 = m₀ := by nlinarith [(ih1 j).1]
        exact (ih2 j).mp hzj
      · intro hj0
        have hzj : z j 0 = m₀ := (ih2 j).mpr hj0
        have hge := inner_thetaVec_friendVCH_nonneg g z j
        rw [oneD_inner_eq, PiLp.sub_apply, oneD_thetaVec_normSq_coord, hzj] at hge
        have hlead_lo : 0 ≤ z (friendVCH g z j) 0 - m₀ := by
          rcases hvch_vals j with h | h <;> linarith
        have hlead_eq : z (friendVCH g z j) 0 = m₀ := by nlinarith
        rw [hzj, hlead_eq]
        ring
    · intro j
      rw [hstep_coord j]
      constructor
      · intro heq
        have hlead_hi : z (friendVCH g z j) 0 ≤ M₀ := by
          rcases hvch_vals j with h | h <;> linarith
        have hzj : z j 0 = M₀ := by nlinarith [(ih1 j).2]
        exact (ih3 j).mp hzj
      · intro hj0
        have hzj : z j 0 = M₀ := (ih3 j).mpr hj0
        have hge := inner_thetaVec_friendVCH_nonneg g z j
        rw [oneD_inner_eq, PiLp.sub_apply, oneD_thetaVec_normSq_coord, hzj] at hge
        have hlead_hi : z (friendVCH g z j) 0 - M₀ ≤ 0 := by
          rcases hvch_vals j with h | h <;> linarith
        have hlead_eq : z (friendVCH g z j) 0 = M₀ := by nlinarith
        rw [hzj, hlead_eq]
        ring

private lemma oneD_quad_step_tendsto_zero {N : ℕ} [NeZero N] {Δt m₀ : ℝ}
    (h0 : 0 < Δt) (h1 : Δt < 1) (z₀ : Config N 1) {j_min : Fin N}
    (hmin_const : ∀ n : ℕ, detTrajectory (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) Δt z₀ n
      j_min 0 = m₀) (k : Fin N) :
    Tendsto (fun n ↦
      ‖detTrajectory (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) Δt z₀ n
          (friendVCH (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2)
            (detTrajectory (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) Δt z₀ n) k) -
        detTrajectory (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) Δt z₀ n k‖)
      atTop (nhds 0) := by
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ ‖w‖ ^ 2
  have hk_min_step : ∀ n : ℕ,
      detTrajectory g Δt z₀ n (friendVCH g (detTrajectory g Δt z₀ n) j_min) -
        detTrajectory g Δt z₀ n j_min = 0 := by
    intro n
    have hsucc : detTrajectory g Δt z₀ (n + 1) j_min 0 = m₀ := hmin_const (n + 1)
    have hcurr : detTrajectory g Δt z₀ n j_min 0 = m₀ := hmin_const n
    rw [detTrajectory_succ, detStep_apply] at hsucc
    have hcoord :
        (1 - Δt) * detTrajectory g Δt z₀ n j_min 0 +
          Δt * detTrajectory g Δt z₀ n (friendVCH g (detTrajectory g Δt z₀ n) j_min) 0 = m₀ := by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hsucc
    have hlead : detTrajectory g Δt z₀ n (friendVCH g (detTrajectory g Δt z₀ n) j_min) 0 = m₀ := by
      nlinarith [h0.ne']
    ext i
    fin_cases i
    simp [hcurr, hlead]
  have hg_diff : Differentiable ℝ g := fun w ↦ (hasStrictFDerivAt_norm_sq w).differentiableAt
  have hg_heven : ∀ w, g (-w) = g w := fun w ↦ by simp [g]
  have hg_conv : ConvexOn ℝ Set.univ g := normSq_convexOn 1
  obtain ⟨L_lim, hL_lim⟩ := (tendsto_polarization_detTrajectory hg_conv hg_heven hg_diff h0 h1 z₀).1
  have hpol_diff : Tendsto (fun n ↦
      polarization g (detTrajectory g Δt z₀ (n + 1)) -
        polarization g (detTrajectory g Δt z₀ n)) atTop (nhds 0) := by
    have h := (hL_lim.comp (tendsto_add_atTop_nat 1)).sub hL_lim
    simpa using h
  have hstep_sq : Tendsto (fun n ↦
      ‖detTrajectory g Δt z₀ n (friendVCH g (detTrajectory g Δt z₀ n) k) -
        detTrajectory g Δt z₀ n k‖ ^ 2) atTop (nhds 0) := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hc_pos : 0 < (N : ℝ) ^ 2 / Δt ^ 2 := by positivity
    have hscaled : Tendsto (fun n ↦
        ((N : ℝ) ^ 2 / Δt ^ 2) * (polarization g (detTrajectory g Δt z₀ (n + 1)) -
          polarization g (detTrajectory g Δt z₀ n))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (N : ℝ) ^ 2 / Δt ^ 2)).mul hpol_diff
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscaled
      (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    let v : Fin N → EuclideanSpace ℝ (Fin 1) := fun i ↦
      detTrajectory g Δt z₀ n (friendVCH g (detTrajectory g Δt z₀ n) i) - detTrajectory g Δt z₀ n i
    have hge := polarization_normSq_detStep_sub_ge h0.le (detTrajectory g Δt z₀ n)
    rw [← detTrajectory_succ] at hge
    have hsingle1 : ‖v k - v j_min‖ ^ 2 ≤ ∑ m' : Fin N, ‖v k - v m'‖ ^ 2 :=
      Finset.single_le_sum (f := fun m' : Fin N ↦ ‖v k - v m'‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j_min)
    have hsingle2 :
        (∑ m' : Fin N, ‖v k - v m'‖ ^ 2) ≤ ∑ k' : Fin N, ∑ m' : Fin N, ‖v k' - v m'‖ ^ 2 :=
      Finset.single_le_sum (f := fun k' : Fin N ↦ ∑ m' : Fin N, ‖v k' - v m'‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have hsingle : ‖v k‖ ^ 2 ≤ ∑ k' : Fin N, ∑ m' : Fin N, ‖v k' - v m'‖ ^ 2 := by
      have hvmin : v j_min = 0 := hk_min_step n
      calc
        ‖v k‖ ^ 2 = ‖v k - v j_min‖ ^ 2 := by rw [hvmin, sub_zero]
        _ ≤ ∑ m' : Fin N, ‖v k - v m'‖ ^ 2 := hsingle1
        _ ≤ ∑ k' : Fin N, ∑ m' : Fin N, ‖v k' - v m'‖ ^ 2 := hsingle2
    have hmul := mul_le_mul_of_nonneg_left hge hc_pos.le
    have hcancel :
        ((N : ℝ) ^ 2 / Δt ^ 2) *
            ((Δt ^ 2 / (N : ℝ) ^ 2) * ∑ k' : Fin N, ∑ m' : Fin N, ‖v k' - v m'‖ ^ 2) =
          ∑ k' : Fin N, ∑ m' : Fin N, ‖v k' - v m'‖ ^ 2 := by
      field_simp [hN_pos.ne', h0.ne']
    calc
      ‖v k‖ ^ 2 ≤ ∑ k' : Fin N, ∑ m' : Fin N, ‖v k' - v m'‖ ^ 2 := hsingle
      _ = ((N : ℝ) ^ 2 / Δt ^ 2) *
            ((Δt ^ 2 / (N : ℝ) ^ 2) * ∑ k' : Fin N, ∑ m' : Fin N, ‖v k' - v m'‖ ^ 2) :=
          hcancel.symm
      _ ≤ ((N : ℝ) ^ 2 / Δt ^ 2) *
            (polarization g (detTrajectory g Δt z₀ (n + 1)) -
              polarization g (detTrajectory g Δt z₀ n)) := hmul
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hstep_sq).congr
    (fun n ↦ Real.sqrt_sq (norm_nonneg _))
  simpa using hsqrt

private lemma oneD_quad_lead_of_lt {N : ℕ} [NeZero N] {m₀ M₀ : ℝ}
    (hmM : m₀ < M₀) (z : Config N 1) {j_min : Fin N}
    (hlo : ∀ j : Fin N, m₀ ≤ z j 0) (hhi : ∀ j : Fin N, z j 0 ≤ M₀)
    (hjmin_val : z j_min 0 = m₀)
    (hj_min_le : ∀ j : Fin N, z j 0 = m₀ → j_min ≤ j)
    (hvch : ∀ j ∈ vchIndices z, z j 0 = m₀ ∨ z j 0 = M₀)
    {j_max : Fin N} (hjmax_val : z j_max 0 = M₀)
    (k : Fin N) (hk_lt : z k 0 < m₀ + (M₀ - m₀) / (2 * (N : ℝ))) :
    friendVCH (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) z k = j_min := by
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ ‖w‖ ^ 2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hη_lt : (M₀ - m₀) / (2 * (N : ℝ)) < (M₀ - m₀) / (N : ℝ) :=
    div_lt_div_of_pos_left (sub_pos.mpr hmM) hN_pos (by linarith)
  have hcom := oneD_centerOfMass_bounds z hlo hhi hjmin_val hjmax_val
  have htheta_neg : thetaVec g z k 0 < 0 := by
    rw [oneD_thetaVec_normSq_coord]
    linarith [hcom.1, hη_lt]
  have hjmin_vch : j_min ∈ vchIndices z :=
    oneD_ext_of_le_all z fun i ↦ by rw [hjmin_val]; exact hlo i
  have hmax_jmin : ∀ i ∈ vchIndices z,
      inner ℝ (thetaVec g z k) (z i - z k) ≤ inner ℝ (thetaVec g z k) (z j_min - z k) := by
    intro i hi
    rw [oneD_inner_eq, oneD_inner_eq, PiLp.sub_apply, PiLp.sub_apply, hjmin_val]
    rcases hvch i hi with h | h <;> rw [h]
    nlinarith [hmM, htheta_neg]
  have hle_jmin : friendVCH g z k ≤ j_min := by
    rw [friendVCH_def]
    exact argStarMax_le_of_max _ _ _ hjmin_vch hmax_jmin
  have hge_jmin : j_min ≤ friendVCH g z k := by
    have hmem : friendVCH g z k ∈ vchIndices z := by
      rw [friendVCH_def]
      exact argStarMax_mem _ _ _
    rcases hvch _ hmem with h | h
    · exact hj_min_le _ h
    · exfalso
      have hle := le_argStarMax (vchIndices z) (vchIndices_nonempty z)
        (fun j ↦ inner ℝ (thetaVec g z k) (z j - z k)) hjmin_vch
      rw [← friendVCH_def, oneD_inner_eq, oneD_inner_eq, PiLp.sub_apply, PiLp.sub_apply,
        hjmin_val, h] at hle
      nlinarith [hmM, htheta_neg]
  exact le_antisymm hle_jmin hge_jmin

private lemma oneD_quad_lead_of_gt {N : ℕ} [NeZero N] {m₀ M₀ : ℝ}
    (hmM : m₀ < M₀) (z : Config N 1) {j_min j_max : Fin N}
    (hlo : ∀ j : Fin N, m₀ ≤ z j 0) (hhi : ∀ j : Fin N, z j 0 ≤ M₀)
    (hjmin_val : z j_min 0 = m₀) (hjmax_val : z j_max 0 = M₀)
    (hj_max_le : ∀ j : Fin N, z j 0 = M₀ → j_max ≤ j)
    (hvch : ∀ j ∈ vchIndices z, z j 0 = m₀ ∨ z j 0 = M₀)
    (k : Fin N) (hk_gt : M₀ - (M₀ - m₀) / (2 * (N : ℝ)) < z k 0) :
    friendVCH (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) z k = j_max := by
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ ‖w‖ ^ 2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hη_lt : (M₀ - m₀) / (2 * (N : ℝ)) < (M₀ - m₀) / (N : ℝ) :=
    div_lt_div_of_pos_left (sub_pos.mpr hmM) hN_pos (by linarith)
  have hcom := oneD_centerOfMass_bounds z hlo hhi hjmin_val hjmax_val
  have htheta_pos : 0 < thetaVec g z k 0 := by
    rw [oneD_thetaVec_normSq_coord]
    linarith [hcom.2, hη_lt]
  have hjmax_vch : j_max ∈ vchIndices z :=
    oneD_ext_of_all_le z fun i ↦ by rw [hjmax_val]; exact hhi i
  have hmax_jmax : ∀ i ∈ vchIndices z,
      inner ℝ (thetaVec g z k) (z i - z k) ≤ inner ℝ (thetaVec g z k) (z j_max - z k) := by
    intro i hi
    rw [oneD_inner_eq, oneD_inner_eq, PiLp.sub_apply, PiLp.sub_apply, hjmax_val]
    rcases hvch i hi with h | h <;> rw [h]
    nlinarith [hmM, htheta_pos]
  have hle_jmax : friendVCH g z k ≤ j_max := by
    rw [friendVCH_def]
    exact argStarMax_le_of_max _ _ _ hjmax_vch hmax_jmax
  have hge_jmax : j_max ≤ friendVCH g z k := by
    have hmem : friendVCH g z k ∈ vchIndices z := by
      rw [friendVCH_def]
      exact argStarMax_mem _ _ _
    rcases hvch _ hmem with h | h
    · exfalso
      have hle := le_argStarMax (vchIndices z) (vchIndices_nonempty z)
        (fun j ↦ inner ℝ (thetaVec g z k) (z j - z k)) hjmax_vch
      rw [← friendVCH_def, oneD_inner_eq, oneD_inner_eq, PiLp.sub_apply, PiLp.sub_apply,
        hjmax_val, h] at hle
      nlinarith [hmM, htheta_pos]
    · exact hj_max_le _ h
  exact le_antisymm hle_jmax hge_jmax

private lemma cluster_partition_and_block_matrix {N D : ℕ} [NeZero N]
    (g : EuclideanSpace ℝ (Fin D) → ℝ) {Δt : ℝ} (h0 : 0 < Δt) (z₀ : Config N D)
    (V : Fin N → EuclideanSpace ℝ (Fin D))
    (hconv_V : ∀ k : Fin N, Tendsto (fun n ↦ detTrajectory g Δt z₀ n k) atTop (nhds (V k))) :
    ∃ (N_inf : ℕ) (_ : NeZero N_inf)
      (I : Fin N_inf → Finset (Fin N))
      (W : Fin N_inf → EuclideanSpace ℝ (Fin D)),
      (∀ p, (I p).Nonempty) ∧
      (∀ p q, p ≠ q → Disjoint (I p) (I q)) ∧
      (∀ k, ∃! p, k ∈ I p) ∧
      Function.Injective W ∧
      (∀ p, ∀ k ∈ I p, Tendsto (fun n ↦ detTrajectory g Δt z₀ n k) atTop (nhds (W p))) ∧
      ((configConvexHull V).extremePoints ℝ ⊆ Set.range W) ∧
      ((∀ k, V (friendVCH g V k) = V k) → ∀ p, W p ∈ (configConvexHull V).extremePoints ℝ) ∧
      ∃ n_star : ℕ, 0 < n_star ∧
        (∀ n ≥ n_star, ∀ k m : Fin N,
          commEdge (friendVCH g (detTrajectory g Δt z₀ n)) k m → ∃ p, k ∈ I p ∧ m ∈ I p) ∧
        (∀ n ≥ n_star, ∀ p q, p ≠ q → ∀ k ∈ I p, ∀ m ∈ I q,
          commMatrix (friendVCH g (detTrajectory g Δt z₀ n)) k m = 0) := by
  classical
  let S_val : Finset (EuclideanSpace ℝ (Fin D)) := Finset.univ.image V
  have hS_ne : S_val.Nonempty := Finset.univ_nonempty.image V
  let N_inf := S_val.card
  have hN_inf_pos : 0 < N_inf := Finset.card_pos.mpr hS_ne
  let instN : NeZero N_inf := ⟨Nat.ne_of_gt hN_inf_pos⟩
  let e : Fin N_inf ≃ S_val := (S_val.equivFin).symm
  let W : Fin N_inf → EuclideanSpace ℝ (Fin D) := fun p ↦ (e p).1
  let I : Fin N_inf → Finset (Fin N) := fun p ↦ Finset.univ.filter fun k ↦ V k = W p
  have hW_inj : Function.Injective W := by
    intro p q hpq
    exact e.injective (Subtype.ext hpq)
  have hI_ne : ∀ p, (I p).Nonempty := by
    intro p
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e p).2
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  have hI_disj : ∀ p q, p ≠ q → Disjoint (I p) (I q) := by
    intro p q hpq
    rw [Finset.disjoint_left]
    intro k hkp hkq
    have h1 := (Finset.mem_filter.mp hkp).2
    have h2 := (Finset.mem_filter.mp hkq).2
    exact hpq (hW_inj (h1.symm.trans h2))
  have hI_part : ∀ k, ∃! p, k ∈ I p := by
    intro k
    have hk_mem : V k ∈ S_val := Finset.mem_image_of_mem V (Finset.mem_univ k)
    refine ⟨e.symm ⟨V k, hk_mem⟩, ?_, ?_⟩
    · simp [I, W]
    · intro q hq
      have hWq : V k = W q := (Finset.mem_filter.mp hq).2
      apply hW_inj
      simp [W, hWq]
  have hlim_W : ∀ p, ∀ k ∈ I p, Tendsto (fun n ↦ detTrajectory g Δt z₀ n k) atTop (nhds (W p)) := by
    intro p k hk
    have hVk : V k = W p := (Finset.mem_filter.mp hk).2
    rw [← hVk]
    exact hconv_V k
  have hext_sub : (configConvexHull V).extremePoints ℝ ⊆ Set.range W := by
    intro v hv
    have hv_range : v ∈ Set.range V := by
      rw [configConvexHull_def] at hv
      exact extremePoints_convexHull_subset hv
    obtain ⟨k, rfl⟩ := hv_range
    obtain ⟨p, hp, _⟩ := hI_part k
    exact ⟨p, (Finset.mem_filter.mp hp).2.symm⟩
  have hext_stat : (∀ k, V (friendVCH g V k) = V k) →
      ∀ p, W p ∈ (configConvexHull V).extremePoints ℝ := by
    intro hstat p
    obtain ⟨k, hk⟩ := hI_ne p
    have hVk : V k = W p := (Finset.mem_filter.mp hk).2
    rw [← hVk, ← hstat k, ← mem_vchIndices_iff, friendVCH_def]
    exact argStarMax_mem (vchIndices V) (vchIndices_nonempty V) _
  have hstep_zero : ∀ k : Fin N,
      Tendsto (fun n ↦ dist (detTrajectory g Δt z₀ n (friendVCH g (detTrajectory g Δt z₀ n) k))
        (detTrajectory g Δt z₀ n k)) atTop (nhds 0) := by
    intro k
    have hdiff_tendsto : Tendsto (fun n ↦
        detTrajectory g Δt z₀ (n + 1) k - detTrajectory g Δt z₀ n k) atTop (nhds 0) := by
      simpa using ((hconv_V k).comp (tendsto_add_atTop_nat 1)).sub (hconv_V k)
    have hnorm_tendsto : Tendsto (fun n ↦
        ‖detTrajectory g Δt z₀ (n + 1) k - detTrajectory g Δt z₀ n k‖) atTop (nhds 0) := by
      simpa using hdiff_tendsto.norm
    have hrel : ∀ n : ℕ,
        ‖detTrajectory g Δt z₀ (n + 1) k - detTrajectory g Δt z₀ n k‖ =
          Δt * dist (detTrajectory g Δt z₀ n (friendVCH g (detTrajectory g Δt z₀ n) k))
            (detTrajectory g Δt z₀ n k) := by
      intro n
      have hvec : detTrajectory g Δt z₀ (n + 1) k - detTrajectory g Δt z₀ n k =
          Δt • (detTrajectory g Δt z₀ n (friendVCH g (detTrajectory g Δt z₀ n) k) -
            detTrajectory g Δt z₀ n k) := by
        rw [detTrajectory_succ, detStep_apply]
        module
      rw [hvec, norm_smul, Real.norm_of_nonneg h0.le, dist_eq_norm]
    simp_rw [hrel] at hnorm_tendsto
    simpa [h0.ne'] using (tendsto_const_nhds (x := Δt⁻¹)).mul hnorm_tendsto
  have hpair_ev : ∀ k m : Fin N, V k ≠ V m →
      ∀ᶠ n in atTop, friendVCH g (detTrajectory g Δt z₀ n) k ≠ m := by
    intro k m hne
    set δ := dist (V k) (V m)
    have hδ : 0 < δ := dist_pos.mpr hne
    have hdist_km : Tendsto (fun n ↦
        dist (detTrajectory g Δt z₀ n k) (detTrajectory g Δt z₀ n m)) atTop (nhds δ) :=
      (hconv_V k).dist (hconv_V m)
    have hev1 : ∀ᶠ n in atTop,
        δ / 2 < dist (detTrajectory g Δt z₀ n k) (detTrajectory g Δt z₀ n m) :=
      hdist_km.eventually (Ioi_mem_nhds (half_lt_self hδ))
    have hev2 : ∀ᶠ n in atTop,
        dist (detTrajectory g Δt z₀ n (friendVCH g (detTrajectory g Δt z₀ n) k))
          (detTrajectory g Δt z₀ n k) < δ / 2 :=
      (hstep_zero k).eventually (Iio_mem_nhds (half_pos hδ))
    filter_upwards [hev1, hev2] with n hn1 hn2 hEq
    rw [hEq, dist_comm] at hn2
    linarith
  have hall_ev : ∀ᶠ n in atTop, ∀ k m : Fin N, V k ≠ V m →
      friendVCH g (detTrajectory g Δt z₀ n) k ≠ m := by
    rw [eventually_all]
    intro k
    rw [eventually_all]
    intro m
    by_cases hne : V k ≠ V m
    · filter_upwards [hpair_ev k m hne] with n hn _ using hn
    · exact Eventually.of_forall fun _ h ↦ False.elim (hne h)
  rw [eventually_atTop] at hall_ev
  obtain ⟨n₀, hn₀⟩ := hall_ev
  refine ⟨N_inf, instN, I, W, hI_ne, hI_disj, hI_part, hW_inj, hlim_W, hext_sub, hext_stat,
    n₀ + 1, Nat.succ_pos n₀, ?_, ?_⟩
  · intro n hn k m hedge
    rw [commEdge_iff] at hedge
    obtain ⟨p, hp, _⟩ := hI_part k
    refine ⟨p, hp, ?_⟩
    by_contra hm_not
    obtain ⟨q, hq, _⟩ := hI_part m
    have hpq : p ≠ q := fun h ↦ hm_not (h ▸ hq)
    have hV_ne : V k ≠ V m := by
      have h1 := (Finset.mem_filter.mp hp).2
      have h2 := (Finset.mem_filter.mp hq).2
      exact fun h ↦ hpq (hW_inj (h1.symm.trans (h.trans h2)))
    exact hn₀ n (Nat.le_of_succ_le hn) k m hV_ne hedge.symm
  · intro n hn p q hpq k hk m hm
    rw [commMatrix_apply, ite_eq_right_iff]
    intro hedge
    exfalso
    have hV_ne : V k ≠ V m := by
      have h1 := (Finset.mem_filter.mp hk).2
      have h2 := (Finset.mem_filter.mp hm).2
      exact fun h ↦ hpq (hW_inj (h1.symm.trans (h.trans h2)))
    exact hn₀ n (Nat.le_of_succ_le hn) k m hV_ne hedge.symm

/-- Theorem 1 (Section 3) in one dimension (`D = 1`) for the quadratic potential
`g(w) = \|w\|^2` and `0 < \Delta t < 1`: unconditionally, every agent trajectory converges to an
extreme point of the constant convex hull `CH(\bar{z}_0)` (whose extreme points are `W_p`), all
communication leaders `friendVCH` become constant after a finite time `n^* > 0` (so directed edges
`E(n)` are preserved for all `n \ge n^*`), and the cluster partition and eventual block-diagonal
structure of `C(G(n))` hold. -/
theorem detTrajectory_quadratic_oneD_converges {N : ℕ} [NeZero N]
    {Δt : ℝ} (h0 : 0 < Δt) (h1 : Δt < 1) (z₀ : Config N 1) :
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ ‖w‖ ^ 2
    ∃ V : Config N 1,
      (∀ k : Fin N, Tendsto (fun n ↦ detTrajectory g Δt z₀ n k) atTop (nhds (V k))) ∧
      (∀ k : Fin N, V (friendVCH g V k) = V k) ∧
      ∃ n_star : ℕ, 0 < n_star ∧
        (∀ n ≥ n_star, ∀ k : Fin N,
          friendVCH g (detTrajectory g Δt z₀ n) k =
            friendVCH g (detTrajectory g Δt z₀ n_star) k) ∧
        (∀ n ≥ n_star, ∀ k m : Fin N,
          commEdge (friendVCH g (detTrajectory g Δt z₀ n_star)) k m →
            commEdge (friendVCH g (detTrajectory g Δt z₀ n)) k m) ∧
      ∃ (N_inf : ℕ) (_ : NeZero N_inf)
        (I : Fin N_inf → Finset (Fin N))
        (W : Fin N_inf → EuclideanSpace ℝ (Fin 1)),
        (∀ p, (I p).Nonempty) ∧
        (∀ p q, p ≠ q → Disjoint (I p) (I q)) ∧
        (∀ k, ∃! p, k ∈ I p) ∧
        Function.Injective W ∧
        (∀ p, ∀ k ∈ I p, Tendsto (fun n ↦ detTrajectory g Δt z₀ n k) atTop (nhds (W p))) ∧
        (∀ p, W p ∈ (configConvexHull V).extremePoints ℝ) ∧
        (∀ n ≥ n_star, ∀ k m : Fin N,
          commEdge (friendVCH g (detTrajectory g Δt z₀ n)) k m → ∃ p, k ∈ I p ∧ m ∈ I p) ∧
        (∀ n ≥ n_star, ∀ p q, p ≠ q → ∀ k ∈ I p, ∀ m ∈ I q,
          commMatrix (friendVCH g (detTrajectory g Δt z₀ n)) k m = 0) := by
  intro g
  classical
  obtain ⟨k_min, _, hk_min_le⟩ := Finset.univ.exists_min_image (fun j : Fin N ↦ z₀ j 0)
    Finset.univ_nonempty
  obtain ⟨k_max, _, hk_max_ge⟩ := Finset.univ.exists_max_image (fun j : Fin N ↦ z₀ j 0)
    Finset.univ_nonempty
  let m₀ : ℝ := z₀ k_min 0
  let M₀ : ℝ := z₀ k_max 0
  have hmM : m₀ ≤ M₀ := hk_min_le k_max (Finset.mem_univ k_max)
  by_cases hflat : m₀ = M₀
  · have hconst_z₀ : ∀ j k : Fin N, z₀ j = z₀ k := by
      intro j k
      apply oneD_eq_of_coord_eq
      have hj1 : m₀ ≤ z₀ j 0 := hk_min_le j (Finset.mem_univ j)
      have hj2 : z₀ j 0 ≤ M₀ := hk_max_ge j (Finset.mem_univ j)
      have hk1 : m₀ ≤ z₀ k 0 := hk_min_le k (Finset.mem_univ k)
      have hk2 : z₀ k 0 ≤ M₀ := hk_max_ge k (Finset.mem_univ k)
      linarith
    have hstep_z₀ : detStep g Δt z₀ = z₀ := by
      funext k
      rw [detStep_apply, hconst_z₀ (friendVCH g z₀ k) k]
      module
    have htraj_const : ∀ n : ℕ, detTrajectory g Δt z₀ n = z₀ := by
      intro n
      induction n with
      | zero => exact detTrajectory_zero g Δt z₀
      | succ n ih => rw [detTrajectory_succ, ih, hstep_z₀]
    have hconv_V : ∀ k : Fin N, Tendsto (fun n ↦ detTrajectory g Δt z₀ n k) atTop (nhds (z₀ k)) :=
      fun k ↦ by simp [htraj_const]
    have hstat : ∀ k : Fin N, z₀ (friendVCH g z₀ k) = z₀ k := fun k ↦ hconst_z₀ _ k
    obtain ⟨N_inf, instN, I, W, hI_ne, hI_disj, hI_part, hW_inj, hlim_W, _, hext_stat,
      n_c, hn_c, hclust_edge, hclust_mat⟩ :=
      cluster_partition_and_block_matrix g h0 z₀ z₀ hconv_V
    refine ⟨z₀, hconv_V, hstat, n_c, hn_c, ?_, ?_, N_inf, instN, I, W, hI_ne, hI_disj,
      hI_part, hW_inj, hlim_W, hext_stat hstat, hclust_edge, hclust_mat⟩
    · intro n _ k
      rw [htraj_const n, htraj_const n_c]
    · intro n _ k m hedge
      rw [htraj_const n]
      rwa [htraj_const n_c] at hedge
  · have hmM_lt : m₀ < M₀ := lt_of_le_of_ne hmM hflat
    let S_min : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ z₀ j 0 = m₀
    let S_max : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ z₀ j 0 = M₀
    have hS_min_ne : S_min.Nonempty := ⟨k_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hS_max_ne : S_max.Nonempty := ⟨k_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let j_min : Fin N := S_min.min' hS_min_ne
    let j_max : Fin N := S_max.min' hS_max_ne
    have hj_min_val₀ : z₀ j_min 0 = m₀ := (Finset.mem_filter.mp (S_min.min'_mem hS_min_ne)).2
    have hj_max_val₀ : z₀ j_max 0 = M₀ := (Finset.mem_filter.mp (S_max.min'_mem hS_max_ne)).2
    have hj_min_le : ∀ j : Fin N, z₀ j 0 = m₀ → j_min ≤ j := fun j hj ↦
      S_min.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    have hj_max_le : ∀ j : Fin N, z₀ j 0 = M₀ → j_max ≤ j := fun j hj ↦
      S_max.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    have hbounds := oneD_quad_bounds h0 h1 hmM_lt z₀
      (fun j ↦ hk_min_le j (Finset.mem_univ j)) (fun j ↦ hk_max_ge j (Finset.mem_univ j))
      hj_min_val₀ hj_max_val₀
    have hstep_zero : ∀ k : Fin N, Tendsto (fun n ↦
        ‖detTrajectory g Δt z₀ n (friendVCH g (detTrajectory g Δt z₀ n) k) -
          detTrajectory g Δt z₀ n k‖) atTop (nhds 0) := fun k ↦
      oneD_quad_step_tendsto_zero h0 h1 z₀
        (fun n ↦ ((hbounds n).2.1 j_min).mpr hj_min_val₀) k
    let η : ℝ := (M₀ - m₀) / (2 * (N : ℝ))
    have hN_pos' : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hη_pos : 0 < η := div_pos (sub_pos.mpr hmM_lt) (mul_pos two_pos hN_pos')
    have hall_ev : ∀ᶠ n in atTop, ∀ k : Fin N,
        ‖detTrajectory g Δt z₀ n (friendVCH g (detTrajectory g Δt z₀ n) k) -
          detTrajectory g Δt z₀ n k‖ < η := by
      rw [eventually_all]
      exact fun k ↦ (hstep_zero k).eventually (Iio_mem_nhds hη_pos)
    rw [eventually_atTop] at hall_ev
    obtain ⟨n₀, hn₀⟩ := hall_ev
    let n_edge : ℕ := n₀ + 1
    have hn_edge_pos : 0 < n_edge := Nat.succ_pos n₀
    have hn_edge_small : ∀ k : Fin N,
        ‖detTrajectory g Δt z₀ n_edge (friendVCH g (detTrajectory g Δt z₀ n_edge) k) -
          detTrajectory g Δt z₀ n_edge k‖ < η :=
      hn₀ n_edge (Nat.le_succ n₀)
    have hvch_vals_all : ∀ n : ℕ, ∀ j ∈ vchIndices (detTrajectory g Δt z₀ n),
        detTrajectory g Δt z₀ n j 0 = m₀ ∨ detTrajectory g Δt z₀ n j 0 = M₀ := by
      intro n j hj
      have hjmin : detTrajectory g Δt z₀ n j_min 0 = m₀ :=
        ((hbounds n).2.1 j_min).mpr hj_min_val₀
      have hjmax : detTrajectory g Δt z₀ n j_max 0 = M₀ :=
        ((hbounds n).2.2 j_max).mpr hj_max_val₀
      have hdisj := oneD_val_eq_min_or_max_of_mem_vchIndices (detTrajectory g Δt z₀ n)
        (fun i ↦ by rw [hjmin]; exact ((hbounds n).1 i).1)
        (fun i ↦ by rw [hjmax]; exact ((hbounds n).1 i).2) hj
      rwa [hjmin, hjmax] at hdisj
    let pt : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ x
    have hpt0 : ∀ x : ℝ, pt x 0 = x := fun _ ↦ rfl
    have hcont_pt : Continuous pt :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)
    have hleft_stab : ∀ k : Fin N,
        detTrajectory g Δt z₀ n_edge k 0 < m₀ + η →
          (∀ n ≥ n_edge, friendVCH g (detTrajectory g Δt z₀ n) k = j_min) ∧
          Tendsto (fun n ↦ detTrajectory g Δt z₀ n k) atTop (nhds (pt m₀)) := by
      intro k hk_lt
      have hlead_n : ∀ n : ℕ, detTrajectory g Δt z₀ n k 0 < m₀ + η →
          friendVCH g (detTrajectory g Δt z₀ n) k = j_min := fun n hlt ↦
        oneD_quad_lead_of_lt hmM_lt _ (fun j ↦ ((hbounds n).1 j).1) (fun j ↦ ((hbounds n).1 j).2)
          (((hbounds n).2.1 j_min).mpr hj_min_val₀)
          (fun j hj ↦ hj_min_le j (((hbounds n).2.1 j).mp hj))
          (hvch_vals_all n) (((hbounds n).2.2 j_max).mpr hj_max_val₀) k hlt
      have hinv : ∀ d : ℕ,
          detTrajectory g Δt z₀ (n_edge + d) k 0 < m₀ + η ∧
          friendVCH g (detTrajectory g Δt z₀ (n_edge + d)) k = j_min ∧
          detTrajectory g Δt z₀ (n_edge + d) k 0 - m₀ =
            (1 - Δt) ^ d * (detTrajectory g Δt z₀ n_edge k 0 - m₀) := by
        intro d
        induction d with
        | zero => exact ⟨hk_lt, hlead_n n_edge hk_lt, by simp⟩
        | succ d ih =>
          rcases ih with ⟨ih_lt, ih_lead, ih_geom⟩
          have hstep : detTrajectory g Δt z₀ (n_edge + (d + 1)) k 0 =
              (1 - Δt) * detTrajectory g Δt z₀ (n_edge + d) k 0 + Δt * m₀ := by
            rw [← Nat.add_assoc, detTrajectory_succ, detStep_apply, ih_lead]
            have hjmin_val : detTrajectory g Δt z₀ (n_edge + d) j_min 0 = m₀ :=
              ((hbounds (n_edge + d)).2.1 j_min).mpr hj_min_val₀
            simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hjmin_val]
          have hlt_succ : detTrajectory g Δt z₀ (n_edge + (d + 1)) k 0 < m₀ + η := by
            rw [hstep]
            nlinarith
          have hgeom_succ : detTrajectory g Δt z₀ (n_edge + (d + 1)) k 0 - m₀ =
              (1 - Δt) ^ (d + 1) * (detTrajectory g Δt z₀ n_edge k 0 - m₀) := by
            rw [hstep, pow_succ']
            nlinarith [ih_geom]
          exact ⟨hlt_succ, hlead_n (n_edge + (d + 1)) hlt_succ, hgeom_succ⟩
      refine ⟨fun n hn ↦ ?_, ?_⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        exact (hinv d).2.1
      · have hpow : Tendsto (fun d : ℕ ↦ (1 - Δt) ^ d) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
        have hcoord_d : Tendsto (fun d : ℕ ↦ detTrajectory g Δt z₀ (n_edge + d) k 0)
            atTop (nhds m₀) := by
          have hdiff : Tendsto (fun d : ℕ ↦
              (1 - Δt) ^ d * (detTrajectory g Δt z₀ n_edge k 0 - m₀) + m₀)
              atTop (nhds (0 * (detTrajectory g Δt z₀ n_edge k 0 - m₀) + m₀)) :=
            (hpow.mul_const _).add_const m₀
          rw [zero_mul, zero_add] at hdiff
          exact hdiff.congr fun d ↦ by linarith [(hinv d).2.2]
        have hcoord : Tendsto (fun n ↦ detTrajectory g Δt z₀ n k 0) atTop (nhds m₀) := by
          rw [← tendsto_add_atTop_iff_nat n_edge]
          simpa [Nat.add_comm] using hcoord_d
        have heq_vec : (fun n ↦ detTrajectory g Δt z₀ n k) =
            fun n ↦ pt (detTrajectory g Δt z₀ n k 0) :=
          funext fun n ↦ oneD_eq_of_coord_eq (hpt0 _).symm
        rw [heq_vec]
        exact (hcont_pt.continuousAt.tendsto).comp hcoord
    have hright_stab : ∀ k : Fin N,
        M₀ - η < detTrajectory g Δt z₀ n_edge k 0 →
          (∀ n ≥ n_edge, friendVCH g (detTrajectory g Δt z₀ n) k = j_max) ∧
          Tendsto (fun n ↦ detTrajectory g Δt z₀ n k) atTop (nhds (pt M₀)) := by
      intro k hk_gt
      have hlead_n : ∀ n : ℕ, M₀ - η < detTrajectory g Δt z₀ n k 0 →
          friendVCH g (detTrajectory g Δt z₀ n) k = j_max := fun n hgt ↦
        oneD_quad_lead_of_gt hmM_lt _ (fun j ↦ ((hbounds n).1 j).1) (fun j ↦ ((hbounds n).1 j).2)
          (((hbounds n).2.1 j_min).mpr hj_min_val₀)
          (((hbounds n).2.2 j_max).mpr hj_max_val₀)
          (fun j hj ↦ hj_max_le j (((hbounds n).2.2 j).mp hj))
          (hvch_vals_all n) k hgt
      have hinv : ∀ d : ℕ,
          M₀ - η < detTrajectory g Δt z₀ (n_edge + d) k 0 ∧
          friendVCH g (detTrajectory g Δt z₀ (n_edge + d)) k = j_max ∧
          M₀ - detTrajectory g Δt z₀ (n_edge + d) k 0 =
            (1 - Δt) ^ d * (M₀ - detTrajectory g Δt z₀ n_edge k 0) := by
        intro d
        induction d with
        | zero => exact ⟨hk_gt, hlead_n n_edge hk_gt, by simp⟩
        | succ d ih =>
          rcases ih with ⟨ih_gt, ih_lead, ih_geom⟩
          have hstep : detTrajectory g Δt z₀ (n_edge + (d + 1)) k 0 =
              (1 - Δt) * detTrajectory g Δt z₀ (n_edge + d) k 0 + Δt * M₀ := by
            rw [← Nat.add_assoc, detTrajectory_succ, detStep_apply, ih_lead]
            have hjmax_val : detTrajectory g Δt z₀ (n_edge + d) j_max 0 = M₀ :=
              ((hbounds (n_edge + d)).2.2 j_max).mpr hj_max_val₀
            simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hjmax_val]
          have hgt_succ : M₀ - η < detTrajectory g Δt z₀ (n_edge + (d + 1)) k 0 := by
            rw [hstep]
            nlinarith
          have hgeom_succ : M₀ - detTrajectory g Δt z₀ (n_edge + (d + 1)) k 0 =
              (1 - Δt) ^ (d + 1) * (M₀ - detTrajectory g Δt z₀ n_edge k 0) := by
            rw [hstep, pow_succ']
            nlinarith [ih_geom]
          exact ⟨hgt_succ, hlead_n (n_edge + (d + 1)) hgt_succ, hgeom_succ⟩
      refine ⟨fun n hn ↦ ?_, ?_⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        exact (hinv d).2.1
      · have hpow : Tendsto (fun d : ℕ ↦ (1 - Δt) ^ d) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
        have hcoord_d : Tendsto (fun d : ℕ ↦ detTrajectory g Δt z₀ (n_edge + d) k 0)
            atTop (nhds M₀) := by
          have hdiff : Tendsto (fun d : ℕ ↦
              M₀ - (1 - Δt) ^ d * (M₀ - detTrajectory g Δt z₀ n_edge k 0))
              atTop (nhds (M₀ - 0 * (M₀ - detTrajectory g Δt z₀ n_edge k 0))) :=
            tendsto_const_nhds.sub (hpow.mul_const _)
          rw [zero_mul, sub_zero] at hdiff
          exact hdiff.congr fun d ↦ by linarith [(hinv d).2.2]
        have hcoord : Tendsto (fun n ↦ detTrajectory g Δt z₀ n k 0) atTop (nhds M₀) := by
          rw [← tendsto_add_atTop_iff_nat n_edge]
          simpa [Nat.add_comm] using hcoord_d
        have heq_vec : (fun n ↦ detTrajectory g Δt z₀ n k) =
            fun n ↦ pt (detTrajectory g Δt z₀ n k 0) :=
          funext fun n ↦ oneD_eq_of_coord_eq (hpt0 _).symm
        rw [heq_vec]
        exact (hcont_pt.continuousAt.tendsto).comp hcoord
    let V : Config N 1 := fun k ↦
      if detTrajectory g Δt z₀ n_edge (friendVCH g (detTrajectory g Δt z₀ n_edge) k) 0 = m₀
      then pt m₀ else pt M₀
    have hstab_dichot : ∀ k : Fin N,
        ((∀ n ≥ n_edge, friendVCH g (detTrajectory g Δt z₀ n) k = j_min) ∧ V k = pt m₀) ∨
        ((∀ n ≥ n_edge, friendVCH g (detTrajectory g Δt z₀ n) k = j_max) ∧ V k = pt M₀) := by
      intro k
      have hmem : friendVCH g (detTrajectory g Δt z₀ n_edge) k ∈
          vchIndices (detTrajectory g Δt z₀ n_edge) := by
        rw [friendVCH_def]
        exact argStarMax_mem _ _ _
      have hsmall := hn_edge_small k
      rw [oneD_norm_eq, PiLp.sub_apply, abs_lt] at hsmall
      rcases hvch_vals_all n_edge _ hmem with h | h
      · left
        refine ⟨(hleft_stab k (by linarith [hsmall.1])).1, ?_⟩
        simp [V, h]
      · right
        refine ⟨(hright_stab k (by linarith [hsmall.2])).1, ?_⟩
        simp [V, h, hmM_lt.ne']
    have hconv_V : ∀ k : Fin N, Tendsto (fun n ↦ detTrajectory g Δt z₀ n k) atTop (nhds (V k)) := by
      intro k
      have hmem : friendVCH g (detTrajectory g Δt z₀ n_edge) k ∈
          vchIndices (detTrajectory g Δt z₀ n_edge) := by
        rw [friendVCH_def]
        exact argStarMax_mem _ _ _
      have hsmall := hn_edge_small k
      rw [oneD_norm_eq, PiLp.sub_apply, abs_lt] at hsmall
      rcases hvch_vals_all n_edge _ hmem with h | h
      · have hlim := (hleft_stab k (by linarith [hsmall.1])).2
        have hV : V k = pt m₀ := by simp [V, h]
        rwa [hV]
      · have hlim := (hright_stab k (by linarith [hsmall.2])).2
        have hV : V k = pt M₀ := by simp [V, h, hmM_lt.ne']
        rwa [hV]
    have hV_jmin : V j_min = pt m₀ := by
      have hlim_jmin : Tendsto (fun n ↦ detTrajectory g Δt z₀ n j_min) atTop (nhds (pt m₀)) := by
        have hconst : (fun n ↦ detTrajectory g Δt z₀ n j_min) = fun _ ↦ pt m₀ := by
          funext n
          exact oneD_eq_of_coord_eq ((((hbounds n).2.1 j_min).mpr hj_min_val₀).trans (hpt0 m₀).symm)
        rw [hconst]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique (hconv_V j_min) hlim_jmin
    have hV_jmax : V j_max = pt M₀ := by
      have hlim_jmax : Tendsto (fun n ↦ detTrajectory g Δt z₀ n j_max) atTop (nhds (pt M₀)) := by
        have hconst : (fun n ↦ detTrajectory g Δt z₀ n j_max) = fun _ ↦ pt M₀ := by
          funext n
          exact oneD_eq_of_coord_eq ((((hbounds n).2.2 j_max).mpr hj_max_val₀).trans (hpt0 M₀).symm)
        rw [hconst]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique (hconv_V j_max) hlim_jmax
    have hV_vals : ∀ k : Fin N, V k = pt m₀ ∨ V k = pt M₀ := fun k ↦ by
      rcases hstab_dichot k with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
    have hV_bounds : ∀ k : Fin N, m₀ ≤ V k 0 ∧ V k 0 ≤ M₀ := fun k ↦ by
      rcases hV_vals k with h | h <;> rw [h, hpt0] <;> constructor <;> linarith
    have hV_com := oneD_centerOfMass_bounds V (fun k ↦ (hV_bounds k).1) (fun k ↦ (hV_bounds k).2)
      (by rw [hV_jmin, hpt0]) (by rw [hV_jmax, hpt0])
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hV_com_gt : m₀ < centerOfMass V 0 := by
      have : 0 < (M₀ - m₀) / (N : ℝ) := div_pos (sub_pos.mpr hmM_lt) hN_pos
      linarith [hV_com.1]
    have hV_com_lt : centerOfMass V 0 < M₀ := by
      have : 0 < (M₀ - m₀) / (N : ℝ) := div_pos (sub_pos.mpr hmM_lt) hN_pos
      linarith [hV_com.2]
    have hstat : ∀ k : Fin N, V (friendVCH g V k) = V k := by
      intro k
      have hge := inner_thetaVec_friendVCH_nonneg g V k
      rw [oneD_inner_eq, PiLp.sub_apply, oneD_thetaVec_normSq_coord] at hge
      rcases hV_vals k with hk_eq | hk_eq
      · have hk0 : V k 0 = m₀ := by rw [hk_eq, hpt0]
        have hlead_ge : 0 ≤ V (friendVCH g V k) 0 - m₀ := by
          linarith [(hV_bounds (friendVCH g V k)).1]
        rw [hk0] at hge
        have hlead0 : V (friendVCH g V k) 0 = m₀ := by nlinarith [hV_com_gt]
        exact (oneD_eq_of_coord_eq (hlead0.trans (hpt0 m₀).symm)).trans hk_eq.symm
      · have hk0 : V k 0 = M₀ := by rw [hk_eq, hpt0]
        have hlead_le : V (friendVCH g V k) 0 - M₀ ≤ 0 := by
          linarith [(hV_bounds (friendVCH g V k)).2]
        rw [hk0] at hge
        have hlead0 : V (friendVCH g V k) 0 = M₀ := by nlinarith [hV_com_lt]
        exact (oneD_eq_of_coord_eq (hlead0.trans (hpt0 M₀).symm)).trans hk_eq.symm
    obtain ⟨N_inf, instN, I, W, hI_ne, hI_disj, hI_part, hW_inj, hlim_W, _, hext_stat,
      n_c, hn_c, hclust_edge, hclust_mat⟩ :=
      cluster_partition_and_block_matrix g h0 z₀ V hconv_V
    let n_star : ℕ := max n_edge n_c
    have hn_star_pos : 0 < n_star := lt_of_lt_of_le hn_edge_pos (le_max_left _ _)
    have hfriend_const : ∀ n ≥ n_star, ∀ k : Fin N,
        friendVCH g (detTrajectory g Δt z₀ n) k =
          friendVCH g (detTrajectory g Δt z₀ n_star) k := by
      intro n hn k
      have hn1 : n_edge ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : n_edge ≤ n_star := le_max_left _ _
      rcases hstab_dichot k with ⟨hconst, _⟩ | ⟨hconst, _⟩ <;>
        rw [hconst n hn1, hconst n_star hn2]
    refine ⟨V, hconv_V, hstat, n_star, hn_star_pos, hfriend_const, ?_,
      N_inf, instN, I, W, hI_ne, hI_disj, hI_part, hW_inj, hlim_W, hext_stat hstat,
      fun n hn ↦ hclust_edge n (le_trans (le_max_right _ _) hn),
      fun n hn ↦ hclust_mat n (le_trans (le_max_right _ _) hn)⟩
    intro n hn k m hedge
    rw [commEdge_iff] at hedge ⊢
    rwa [hfriend_const n hn k]

end

end Papers.arxiv_2312_14599
