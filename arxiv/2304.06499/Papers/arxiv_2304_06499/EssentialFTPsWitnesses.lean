module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Segal, Aharon Bar-Gill, Nahum
   Shimkin, "Altitude-Loss Optimal Glides in Engine Failure Emergencies -- Accounting for Ground
   Obstacles and Wind", arXiv:2304.06499 (v1), https://arxiv.org/abs/2304.06499v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06499.EssentialFTPs
public import Papers.arxiv_2304_06499.SafeSquaresRegularity
public import Papers.arxiv_2304_06499.TurnAnalysis

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Connected.Basic

/-!
# Boundary FTP Witnesses and Shared Witness Helpers (`arXiv:2304.06499v1`)

Boundary free-tangent-point (FTP) witnesses and shared planar/Cessna 172S helpers for
Definitions 5–6 and Theorem 3 of Segal, Bar-Gill, and Shimkin (`arXiv:2304.06499v1`), proved
under standard Lean axioms:

* **Planar point and box-topology helpers**: `witnessPt` constructor, coordinate continuity,
  open/closed box connectedness and interior lemmas, and collinearity/frontier helpers.
* **Boundary FTP witnesses (`IsBoundaryPosFTP`, `IsBoundaryNegFTP`)**: flat-edge
  `(-1, 1) × (0, 2)` and curved unit-disk `Metric.ball 0 1` positive witnesses, plus a flat-edge
  overshoot counterexample (`flatRect_isBoundaryPosFTP_overshoot_impossible`).
* **Shared Cessna 172S, DTM, ALO, and path-connectivity helpers**: zero-wind glide slope bounds,
  continuous/discrete DTM free-space and safe-squares bridges (`mkContDTM_freeSpace_eq`,
  `discreteLO_sign_of_box`, `safeSquares_ftp_witness`), two-segment bypass trajectories and ALO
  optimality (`twoSegBypass`, `twoSegBypass_witnessPt`, `alo_two_seg_hit_box`), barrier/ray helpers,
  and Theorem 3 / path-clopenness helpers (`witness_nonEssential_pair`, `witness_theorem3_full`,
  `not_clopen_twoSegPath`, `not_clopen_threeSegPath`).

The polygonal Theorem 3 witnesses (`twoRect_*`, `cShape_*`) and multi-obstacle counterexample
(`twoObs_*`) live in `EssentialFTPsPolygonal` and `EssentialFTPsCounterexamples`, respectively.
-/

public section

namespace Papers.arxiv_2304_06499

open Real MeasureTheory
open scoped Topology RealInnerProductSpace

/-! ### 0. Shared Planar Point Constructor & Topology/Geometry Helpers -/

/-- Planar point `(x, y) ∈ ℝ²` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

/-- Definitional unfolding of `witnessPt`. -/
theorem witnessPt_def (x y : ℝ) :
    witnessPt x y = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] := by rfl

/-- First coordinate of `witnessPt x y`. -/
@[simp] theorem witnessPt_zero (x y : ℝ) : witnessPt x y 0 = x := by rw [witnessPt_def]; rfl

/-- Second coordinate of `witnessPt x y`. -/
@[simp] theorem witnessPt_one (x y : ℝ) : witnessPt x y 1 = y := by rw [witnessPt_def]; rfl

private lemma fin2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext k; fin_cases k <;> [exact h0; exact h1]

private lemma witnessPt_ne_zero_of_fst {x y : ℝ} (hx : x ≠ 0) : witnessPt x y ≠ 0 :=
  fun h => hx (by simpa using congrArg (· 0) h)

/-- Two planar witness points with distinct first coordinates are distinct. -/
lemma witnessPt_ne_of_zero {x₁ y₁ x₂ y₂ : ℝ} (hx : x₁ ≠ x₂) :
    witnessPt x₁ y₁ ≠ witnessPt x₂ y₂ := fun h => hx (by simpa using congrArg (· 0) h)

/-- Two planar witness points with distinct second coordinates are distinct. -/
lemma witnessPt_ne_of_one {x₁ y₁ x₂ y₂ : ℝ} (hy : y₁ ≠ y₂) :
    witnessPt x₁ y₁ ≠ witnessPt x₂ y₂ := fun h => hy (by simpa using congrArg (· 1) h)

private lemma norm_sq_witnessPt (x y : ℝ) : ‖witnessPt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean distance between two points in `ℝ²` written in coordinates. -/
lemma norm_sub_eq_sqrt (P Q : EuclideanSpace ℝ (Fin 2)) :
    ‖P - Q‖ = Real.sqrt ((P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Linear combination of two `witnessPt` points in coordinates. -/
lemma linear_comb_witnessPt (a b x₁ y₁ x₂ y₂ : ℝ) :
    a • witnessPt x₁ y₁ + b • witnessPt x₂ y₂ =
      witnessPt (a * x₁ + b * x₂) (a * y₁ + b * y₂) := fin2_ext (by simp) (by simp)

/-- Convex combination from the origin `(0, 0)` to `(x, y)` at parameter `t`. -/
lemma convexCombFrom_zero_witnessPt (x y t : ℝ) :
    convexCombFrom (witnessPt 0 0) (witnessPt x y) t = witnessPt (t * x) (t * y) := by
  rw [convexCombFrom_def, linear_comb_witnessPt]; simp only [mul_zero, zero_add]

/-- Coordinate projection `Q ↦ Q k` on `EuclideanSpace ℝ (Fin 2)` is continuous. -/
lemma coord_continuous (k : Fin 2) : Continuous (fun Q : EuclideanSpace ℝ (Fin 2) => Q k) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) k

/-- Open half-plane `{Q | a < Q 0}` is open. -/
lemma isOpen_gt0 (a : ℝ) : IsOpen {Q : EuclideanSpace ℝ (Fin 2) | a < Q 0} :=
  isOpen_lt continuous_const (coord_continuous 0)

/-- Open half-plane `{Q | Q 0 < a}` is open. -/
lemma isOpen_lt0 (a : ℝ) : IsOpen {Q : EuclideanSpace ℝ (Fin 2) | Q 0 < a} :=
  isOpen_lt (coord_continuous 0) continuous_const

/-- Open half-plane `{Q | a < Q 1}` is open. -/
lemma isOpen_gt1 (a : ℝ) : IsOpen {Q : EuclideanSpace ℝ (Fin 2) | a < Q 1} :=
  isOpen_lt continuous_const (coord_continuous 1)

/-- Open half-plane `{Q | Q 1 < a}` is open. -/
lemma isOpen_lt1 (a : ℝ) : IsOpen {Q : EuclideanSpace ℝ (Fin 2) | Q 1 < a} :=
  isOpen_lt (coord_continuous 1) continuous_const

/-- Open axis-aligned box `(x₁, x₂) × (y₁, y₂)` in `ℝ²` is open. -/
lemma isOpen_openBox (x₁ x₂ y₁ y₂ : ℝ) :
    IsOpen {Q : EuclideanSpace ℝ (Fin 2) | x₁ < Q 0 ∧ Q 0 < x₂ ∧ y₁ < Q 1 ∧ Q 1 < y₂} :=
  (isOpen_gt0 x₁).inter ((isOpen_lt0 x₂).inter ((isOpen_gt1 y₁).inter (isOpen_lt1 y₂)))

private lemma isClosed_closedBox (x₁ x₂ y₁ y₂ : ℝ) :
    IsClosed {Q : EuclideanSpace ℝ (Fin 2) | x₁ ≤ Q 0 ∧ Q 0 ≤ x₂ ∧ y₁ ≤ Q 1 ∧ Q 1 ≤ y₂} :=
  (isClosed_le continuous_const (coord_continuous 0)).inter
    ((isClosed_le (coord_continuous 0) continuous_const).inter
    ((isClosed_le continuous_const (coord_continuous 1)).inter
      (isClosed_le (coord_continuous 1) continuous_const)))

/-- Nonempty open axis-aligned box `(x₁, x₂) × (y₁, y₂)` in `ℝ²` is connected. -/
lemma isConnected_openBox {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂) :
    IsConnected {Q : EuclideanSpace ℝ (Fin 2) | x₁ < Q 0 ∧ Q 0 < x₂ ∧ y₁ < Q 1 ∧ Q 1 < y₂} := by
  have heq : {Q : EuclideanSpace ℝ (Fin 2) | x₁ < Q 0 ∧ Q 0 < x₂ ∧ y₁ < Q 1 ∧ Q 1 < y₂} =
      (EuclideanSpace.proj (𝕜 := ℝ) 0 ⁻¹' Set.Ioo x₁ x₂) ∩
        (EuclideanSpace.proj (𝕜 := ℝ) 1 ⁻¹' Set.Ioo y₁ y₂) := by ext Q; simp [and_assoc]
  exact ((heq ▸ ((convex_Ioo x₁ x₂).linear_preimage _).inter
    ((convex_Ioo y₁ y₂).linear_preimage _)).isPathConnected ⟨witnessPt ((x₁ + x₂) / 2)
      ((y₁ + y₂) / 2), by simp only [Set.mem_ofPred_eq, witnessPt_zero, witnessPt_one]
                          exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩).isConnected

/-- The interior of the closed box `[x₁, x₂] × [y₁, y₂]` is the open box `(x₁, x₂) × (y₁, y₂)`. -/
lemma interior_closedBox (x₁ x₂ y₁ y₂ : ℝ) :
    interior {Q : EuclideanSpace ℝ (Fin 2) | x₁ ≤ Q 0 ∧ Q 0 ≤ x₂ ∧ y₁ ≤ Q 1 ∧ Q 1 ≤ y₂} =
      {Q : EuclideanSpace ℝ (Fin 2) | x₁ < Q 0 ∧ Q 0 < x₂ ∧ y₁ < Q 1 ∧ Q 1 < y₂} := by
  refine Set.Subset.antisymm (fun P hP => ?_) (interior_maximal
    (fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩) (isOpen_openBox x₁ x₂ y₁ y₂))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hP)
  have hpt : ∀ dx dy : ℝ, dx ^ 2 + dy ^ 2 = (r / 2) ^ 2 → witnessPt (P 0 + dx) (P 1 + dy) ∈
      {Q : EuclideanSpace ℝ (Fin 2) | x₁ ≤ Q 0 ∧ Q 0 ≤ x₂ ∧ y₁ ≤ Q 1 ∧ Q 1 ≤ y₂} := fun dx dy h =>
    hball (by rw [Metric.mem_ball, dist_eq_norm, norm_sub_eq_sqrt, witnessPt_zero, witnessPt_one,
      show (P 0 + dx - P 0) ^ 2 + (P 1 + dy - P 1) ^ 2 = (r / 2) ^ 2 by linear_combination h,
      Real.sqrt_sq (by linarith)]; linarith)
  have h1 := (hpt (-r / 2) 0 (by ring)).1; have h2 := (hpt (r / 2) 0 (by ring)).2.1
  have h3 := (hpt 0 (-r / 2) (by ring)).2.2.1; have h4 := (hpt 0 (r / 2) (by ring)).2.2.2
  simp only [witnessPt_zero, witnessPt_one, add_zero] at h1 h2 h3 h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma closure_openBox {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂) :
    closure {Q : EuclideanSpace ℝ (Fin 2) | x₁ < Q 0 ∧ Q 0 < x₂ ∧ y₁ < Q 1 ∧ Q 1 < y₂} =
      {Q : EuclideanSpace ℝ (Fin 2) | x₁ ≤ Q 0 ∧ Q 0 ≤ x₂ ∧ y₁ ≤ Q 1 ∧ Q 1 ≤ y₂} := by
  refine Set.Subset.antisymm ((isClosed_closedBox x₁ x₂ y₁ y₂).closure_subset_iff.mpr fun _ h =>
    ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩) fun Q hQ => ?_
  rw [Metric.mem_closure_iff]; intro ε hε
  let m := witnessPt ((x₁ + x₂) / 2) ((y₁ + y₂) / 2)
  let t := min (1 / 2 : ℝ) (ε / (2 * (‖m - Q‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hQ' : x₁ ≤ Q 0 ∧ Q 0 ≤ x₂ ∧ y₁ ≤ Q 1 ∧ Q 1 ≤ y₂ := hQ
  refine ⟨(1 - t) • Q + t • m, ⟨by change x₁ < (1 - t) * Q 0 + t * ((x₁ + x₂) / 2); nlinarith,
      by change (1 - t) * Q 0 + t * ((x₁ + x₂) / 2) < x₂; nlinarith,
      by change y₁ < (1 - t) * Q 1 + t * ((y₁ + y₂) / 2); nlinarith,
      by change (1 - t) * Q 1 + t * ((y₁ + y₂) / 2) < y₂; nlinarith⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, show (1 - t) • Q + t • m - Q = t • (m - Q) by module, norm_smul,
    Real.norm_of_nonneg ht_pos.le]
  have hden : 0 < 2 * (‖m - Q‖ + 1) := by positivity
  calc t * ‖m - Q‖ ≤ (ε / (2 * (‖m - Q‖ + 1))) * ‖m - Q‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    _ < (ε / (2 * (‖m - Q‖ + 1))) * (2 * (‖m - Q‖ + 1)) :=
        mul_lt_mul_of_pos_left (by linarith [norm_nonneg (m - Q)]) (div_pos hε hden)
    _ = ε := div_mul_cancel₀ ε hden.ne'

/-! ### 1. Boundary FTP Positive & Negative Witnesses (`IsBoundaryPosFTP`, `IsBoundaryNegFTP`) -/

/-- Open flat-edge rectangular obstacle `(-1, 1) × (0, 2)` for boundary FTP witnesses. -/
def flatRectObst : Set (EuclideanSpace ℝ (Fin 2)) :=
  {Q | -1 < Q 0 ∧ Q 0 < 1 ∧ 0 < Q 1 ∧ Q 1 < 2}

/-- Definitional unfolding of `flatRectObst`. -/
theorem flatRectObst_def :
    flatRectObst =
      {Q : EuclideanSpace ℝ (Fin 2) | -1 < Q 0 ∧ Q 0 < 1 ∧ 0 < Q 1 ∧ Q 1 < 2} := by rfl

/-- Free space exterior to the flat-edge rectangular obstacle `flatRectObst`. -/
def flatRectFree : Set (EuclideanSpace ℝ (Fin 2)) := flatRectObstᶜ

/-- Definitional unfolding of `flatRectFree`. -/
theorem flatRectFree_def : flatRectFree = flatRectObstᶜ := by rfl

private lemma mem_frontier_flatRectFree_iff (Q : EuclideanSpace ℝ (Fin 2)) :
    Q ∈ frontier flatRectFree ↔ (-1 ≤ Q 0 ∧ Q 0 ≤ 1 ∧ 0 ≤ Q 1 ∧ Q 1 ≤ 2) ∧
      ¬ (-1 < Q 0 ∧ Q 0 < 1 ∧ 0 < Q 1 ∧ Q 1 < 2) := by
  rw [flatRectFree_def, frontier_compl, frontier, flatRectObst_def,
    closure_openBox (by norm_num) (by norm_num), (isOpen_openBox (-1) 1 0 2).interior_eq]; rfl

private lemma flatRect_ray_pt (t : ℝ) : witnessPt 0 0 + t • witnessPt 1 0 = witnessPt t 0 :=
  fin2_ext (by simp) (by simp)

private lemma flatRect_line_free (x : ℝ) : witnessPt x 0 ∈ flatRectFree := fun h => by
  rw [flatRectObst_def] at h; exact lt_irrefl (0 : ℝ) h.2.2.1

private lemma flatRect_tangents :
    HasObstacleBoundaryTangents flatRectObst (witnessPt 0 0) (witnessPt 1 0) (witnessPt 1 0) := by
  have hd : HasDerivAt (fun s : ℝ => witnessPt 0 0 + s • witnessPt 1 0) (witnessPt 1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (witnessPt 1 0)).const_add (witnessPt 0 0)
  rw [hasObstacleBoundaryTangents_def]
  refine ⟨by rw [← frontier_compl, ← flatRectFree_def, mem_frontier_flatRectFree_iff]; norm_num,
    witnessPt_ne_zero_of_fst one_ne_zero, witnessPt_ne_zero_of_fst one_ne_zero,
    fun s => witnessPt 0 0 + s • witnessPt 1 0, by simp,
    ⟨1, zero_lt_one, fun s hs => ?_, fun s _ hs0 hEq => hs0 (by simpa using congrArg (· 0) hEq)⟩,
    hd.hasDerivWithinAt, hd.hasDerivWithinAt⟩
  dsimp only
  rw [← frontier_compl, ← flatRectFree_def, flatRect_ray_pt, mem_frontier_flatRectFree_iff]
  simp only [witnessPt_zero, witnessPt_one]
  exact ⟨⟨by linarith [hs.1], by linarith [hs.2], le_rfl, by norm_num⟩,
    fun h => lt_irrefl (0 : ℝ) h.2.2.1⟩

/-- Positive witness for `IsBoundaryPosFTP` along the bottom flat edge of `(-1, 1) × (0, 2)`
from `P_A = (0, 0)` to `P_T = (1, 0)` whenever `0 < ε₂ ≤ 1`. -/
theorem flatRect_isBoundaryPosFTP {ε₂ : ℝ} (hε₂ : 0 < ε₂) (hε₂_le : ε₂ ≤ 1) :
    IsBoundaryPosFTP flatRectFree ε₂ (witnessPt 0 0) (witnessPt 1 0) := by
  have hS : {t : ℝ | 0 < t ∧ boundaryTangentPos (witnessPt 0 0) (witnessPt 1 0) t ∉
      frontier flatRectFree} = Set.Ioi 1 := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, boundaryTangentPos_def, flatRect_ray_pt,
      mem_frontier_flatRectFree_iff, witnessPt_zero, witnessPt_one]
    exact ⟨fun ⟨_, hn⟩ => by_contra fun hle => hn ⟨⟨by linarith, by linarith, le_rfl,
        by norm_num⟩, fun h => lt_irrefl (0 : ℝ) h.2.2.1⟩,
      fun ht => ⟨by linarith, fun h => by linarith [h.1.2.1]⟩⟩
  rw [isBoundaryPosFTP_def]
  refine ⟨hε₂, flatRectObst, witnessPt 1 0, witnessPt 1 0, by rw [flatRectFree_def, compl_compl],
    isConnected_openBox (by norm_num) (by norm_num), flatRect_tangents,
    ⟨1, zero_lt_one, fun t _ => by
      rw [boundaryTangentPos_def, flatRect_ray_pt]; exact flatRect_line_free t⟩,
    by rw [directlyReachable_def]; intro t _; rw [convexCombFrom_zero_witnessPt, mul_one,
      mul_zero]; exact flatRect_line_free t,
    by rw [hS]; exact Set.nonempty_Ioi, by rw [hS, csInf_Ioi]; exact fun _ => hε₂_le,
    by rw [hS, csInf_Ioi, max_eq_left hε₂_le, boundaryTangentPos_def, flatRect_ray_pt]⟩

/-- Positive witness for `IsBoundaryNegFTP` along the bottom flat edge of `(-1, 1) × (0, 2)`
from `P_A = (0, 0)` to `P_T = (-1, 0)` whenever `0 < ε₂ ≤ 1`. -/
theorem flatRect_isBoundaryNegFTP {ε₂ : ℝ} (hε₂ : 0 < ε₂) (hε₂_le : ε₂ ≤ 1) :
    IsBoundaryNegFTP flatRectFree ε₂ (witnessPt 0 0) (witnessPt (-1) 0) := by
  have hS : {t : ℝ | t < 0 ∧ boundaryTangentNeg (witnessPt 0 0) (witnessPt 1 0) t ∉
      frontier flatRectFree} = Set.Iio (-1) := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Iio, boundaryTangentNeg_def, flatRect_ray_pt,
      mem_frontier_flatRectFree_iff, witnessPt_zero, witnessPt_one]
    exact ⟨fun ⟨_, hn⟩ => by_contra fun hge => hn ⟨⟨by linarith, by linarith, le_rfl,
        by norm_num⟩, fun h => lt_irrefl (0 : ℝ) h.2.2.1⟩,
      fun ht => ⟨by linarith, fun h => by linarith [h.1.1]⟩⟩
  rw [isBoundaryNegFTP_def]
  refine ⟨hε₂, flatRectObst, witnessPt 1 0, witnessPt 1 0, by rw [flatRectFree_def, compl_compl],
    isConnected_openBox (by norm_num) (by norm_num), flatRect_tangents,
    ⟨1, zero_lt_one, fun t _ => by
      rw [boundaryTangentNeg_def, flatRect_ray_pt]; exact flatRect_line_free t⟩,
    by rw [directlyReachable_def]; intro t _; rw [convexCombFrom_zero_witnessPt, mul_neg_one,
      mul_zero]; exact flatRect_line_free (-t),
    by rw [hS]; exact Set.nonempty_Iio, by rw [hS, csSup_Iio]; intro _; linarith,
    by rw [hS, csSup_Iio, min_eq_left (by linarith : (-1 : ℝ) ≤ -ε₂), boundaryTangentNeg_def,
      flatRect_ray_pt]⟩

/-- Negative overshoot counterexample for `IsBoundaryPosFTP`: overshooting past `(1, 0)` to
`(2, 0)` fails `IsBoundaryPosFTP` for every scale `ε₂` (and in particular `ε₂ = 2`). -/
theorem flatRect_isBoundaryPosFTP_overshoot_impossible (ε₂ : ℝ) :
    ¬ IsBoundaryPosFTP flatRectFree ε₂ (witnessPt 0 0) (witnessPt 2 0) := by
  intro hFTP; rw [isBoundaryPosFTP_def] at hFTP
  obtain ⟨hε₂, _, v_pos, _, _, _, _, _, _, _, hε₂_bd, hEq⟩ := hFTP
  set S := {t : ℝ | 0 < t ∧ boundaryTangentPos (witnessPt 0 0) v_pos t ∉ frontier flatRectFree}
  have hm_pos : 0 < max (sInf S) ε₂ := lt_of_lt_of_le hε₂ (le_max_right _ _)
  have h0 : 2 = max (sInf S) ε₂ * v_pos 0 := by
    simpa [boundaryTangentPos_def] using congrArg (· 0) hEq
  have h1 : 0 = max (sInf S) ε₂ * v_pos 1 := by
    simpa [boundaryTangentPos_def] using congrArg (· 1) hEq
  have hv1 : v_pos 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_left hm_pos.ne'
  have hv0_pos : 0 < v_pos 0 := by_contra fun hle => by
    push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hm_pos.le hle]
  have hS_eq : S = Set.Ioi (1 / v_pos 0) := by
    ext t; simp only [S, Set.mem_ofPred_eq, Set.mem_Ioi, boundaryTangentPos_def,
      mem_frontier_flatRectFree_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      witnessPt_zero, witnessPt_one, zero_add, hv1, mul_zero]
    refine ⟨fun ⟨_, hn⟩ => by_contra fun hle => hn ⟨⟨by nlinarith, by
        have := mul_le_mul_of_nonneg_right (not_lt.mp hle) hv0_pos.le
        rwa [one_div_mul_cancel hv0_pos.ne'] at this, le_rfl, by norm_num⟩,
        fun h => lt_irrefl (0 : ℝ) h.2.2.1⟩,
      fun hlt => ⟨lt_trans (div_pos one_pos hv0_pos) hlt, fun h => by
        have := mul_lt_mul_of_pos_right hlt hv0_pos
        rw [one_div_mul_cancel hv0_pos.ne'] at this; linarith [h.1.2.1]⟩⟩
  have hsInf : sInf S = 1 / v_pos 0 := by rw [hS_eq, csInf_Ioi]
  rw [max_eq_left (hε₂_bd (by rw [hsInf]; exact div_pos one_pos hv0_pos)), hsInf] at h0
  linarith [one_div_mul_cancel hv0_pos.ne']

/-- Free space exterior to the open unit disk `Metric.ball 0 1`. -/
noncomputable def unitDiskFree : Set (EuclideanSpace ℝ (Fin 2)) :=
  (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ

/-- Definitional unfolding of `unitDiskFree`. -/
theorem unitDiskFree_def :
    unitDiskFree = (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by rfl

private lemma unitDisk_frontier_iff (Q : EuclideanSpace ℝ (Fin 2)) :
    Q ∈ frontier unitDiskFree ↔ ‖Q‖ = 1 := by
  rw [unitDiskFree_def, frontier_compl, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
    Metric.mem_sphere, dist_zero_right]

private lemma unitDisk_ray_pt (t : ℝ) : witnessPt 0 (-1) + t • witnessPt 1 0 = witnessPt t (-1) :=
  fin2_ext (by simp) (by simp)

private lemma unitDisk_ray_norm {t : ℝ} (ht : t ≠ 0) : 1 < ‖witnessPt t (-1)‖ := by
  have hsq : 1 < ‖witnessPt t (-1)‖ ^ 2 := by
    rw [norm_sq_witnessPt]; nlinarith [sq_pos_of_ne_zero ht]
  nlinarith [norm_nonneg (witnessPt t (-1))]

private lemma unitDisk_seg_free (x t : ℝ) :
    (1 - t) • witnessPt 0 (-1) + t • witnessPt x (-1) ∈ unitDiskFree := by
  rw [unitDiskFree_def, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right]
  have hsq : 1 ≤ ‖(1 - t) • witnessPt 0 (-1) + t • witnessPt x (-1)‖ ^ 2 := by
    rw [linear_comb_witnessPt, norm_sq_witnessPt]; nlinarith [sq_nonneg (t * x)]
  nlinarith [norm_nonneg ((1 - t) • witnessPt 0 (-1) + t • witnessPt x (-1))]

private lemma unitDisk_isConnected :
    IsConnected (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
    ⟨0, Metric.mem_ball_self zero_lt_one⟩).isConnected

private lemma unitDisk_tangents :
    HasObstacleBoundaryTangents (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (witnessPt 0 (-1)) (witnessPt 1 0) (witnessPt 1 0) := by
  let c : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s => Real.sin s • witnessPt 1 0 + (-Real.cos s) • witnessPt 0 1
  have hc_val : ∀ s, c s = witnessPt (Real.sin s) (-Real.cos s) := fun s => by
    dsimp [c]; rw [linear_comb_witnessPt]; congr 1 <;> ring
  have hc_norm : ∀ s, ‖c s‖ = 1 := fun s => by
    rw [hc_val s]; have hsq : ‖witnessPt (Real.sin s) (-Real.cos s)‖ ^ 2 = 1 := by
      rw [norm_sq_witnessPt, neg_sq, Real.sin_sq_add_cos_sq]
    nlinarith [norm_nonneg (witnessPt (Real.sin s) (-Real.cos s))]
  have hc_deriv : HasDerivAt c (witnessPt 1 0) 0 :=
    (((Real.hasDerivAt_sin 0).smul_const (witnessPt 1 0)).add
      ((Real.hasDerivAt_cos 0).neg.smul_const (witnessPt 0 1))).congr_deriv
      (by simp [Real.cos_zero, Real.sin_zero])
  rw [hasObstacleBoundaryTangents_def]
  refine ⟨?_, witnessPt_ne_zero_of_fst one_ne_zero, witnessPt_ne_zero_of_fst one_ne_zero,
    c, by rw [hc_val, Real.sin_zero, Real.cos_zero],
    ⟨1, zero_lt_one, fun s _ => ?_, fun s hs hs0 hEq => ?_⟩, hc_deriv.hasDerivWithinAt,
      hc_deriv.hasDerivWithinAt⟩
  · rw [← frontier_compl, ← unitDiskFree_def, unitDisk_frontier_iff]
    simpa [hc_val, Real.sin_zero, Real.cos_zero] using hc_norm 0
  · rw [← frontier_compl, ← unitDiskFree_def, unitDisk_frontier_iff]; exact hc_norm s
  · have h0 := congrArg (· 0) hEq; rw [hc_val, witnessPt_zero, witnessPt_zero] at h0
    rcases lt_or_gt_of_ne hs0 with hlt | hgt
    · have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith [hs.1, Real.two_le_pi])
      rw [Real.sin_neg] at this; linarith
    · linarith [Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [hs.2, Real.two_le_pi])]

/-- Positive witness for `IsBoundaryPosFTP` at `(0, -1)` on the curved unit-disk obstacle
`Metric.ball 0 1` for every `ε₂ > 0`. -/
theorem unitDisk_isBoundaryPosFTP {ε₂ : ℝ} (hε₂ : 0 < ε₂) :
    IsBoundaryPosFTP unitDiskFree ε₂ (witnessPt 0 (-1)) (witnessPt ε₂ (-1)) := by
  have hS : {t : ℝ | 0 < t ∧
    boundaryTangentPos (witnessPt 0 (-1)) (witnessPt 1 0) t ∉ frontier unitDiskFree} =
      Set.Ioi 0 := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, boundaryTangentPos_def, unitDisk_ray_pt,
      unitDisk_frontier_iff]
    exact ⟨fun h => h.1, fun ht => ⟨ht, (unitDisk_ray_norm ht.ne').ne'⟩⟩
  rw [isBoundaryPosFTP_def]
  refine ⟨hε₂, Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, witnessPt 1 0, witnessPt 1 0,
    by rw [unitDiskFree_def, compl_compl], unitDisk_isConnected, unitDisk_tangents,
    ⟨1, zero_lt_one, fun t ht => by
      rw [boundaryTangentPos_def, unitDisk_ray_pt, unitDiskFree_def, Set.mem_compl_iff,
        Metric.mem_ball, dist_zero_right]; linarith [unitDisk_ray_norm ht.1.ne']⟩,
    by rw [directlyReachable_def]; intro t _; rw [convexCombFrom_def]; exact unitDisk_seg_free ε₂ t,
    by rw [hS]; exact Set.nonempty_Ioi,
    by rw [hS, csInf_Ioi]; exact fun h0 => (lt_irrefl (0 : ℝ) h0).elim,
    by rw [hS, csInf_Ioi, max_eq_right hε₂.le, boundaryTangentPos_def, unitDisk_ray_pt]⟩

/-- Positive witness for `IsBoundaryNegFTP` at `(0, -1)` on the curved unit-disk obstacle
`Metric.ball 0 1` for every `ε₂ > 0`. -/
theorem unitDisk_isBoundaryNegFTP {ε₂ : ℝ} (hε₂ : 0 < ε₂) :
    IsBoundaryNegFTP unitDiskFree ε₂ (witnessPt 0 (-1)) (witnessPt (-ε₂) (-1)) := by
  have hS : {t : ℝ | t < 0 ∧
    boundaryTangentNeg (witnessPt 0 (-1)) (witnessPt 1 0) t ∉ frontier unitDiskFree} =
      Set.Iio 0 := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Iio, boundaryTangentNeg_def, unitDisk_ray_pt,
      unitDisk_frontier_iff]
    exact ⟨fun h => h.1, fun ht => ⟨ht, (unitDisk_ray_norm ht.ne).ne'⟩⟩
  rw [isBoundaryNegFTP_def]
  refine ⟨hε₂, Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, witnessPt 1 0, witnessPt 1 0,
    by rw [unitDiskFree_def, compl_compl], unitDisk_isConnected, unitDisk_tangents,
    ⟨1, zero_lt_one, fun t ht => by
      rw [boundaryTangentNeg_def, unitDisk_ray_pt, unitDiskFree_def, Set.mem_compl_iff,
        Metric.mem_ball, dist_zero_right]; linarith [unitDisk_ray_norm ht.2.ne]⟩,
    by rw [directlyReachable_def]; intro t _; rw [convexCombFrom_def]
       exact unitDisk_seg_free (-ε₂) t,
    by rw [hS]; exact Set.nonempty_Iio,
    by rw [hS, csSup_Iio]; exact fun h0 => (lt_irrefl (0 : ℝ) h0).elim,
    by rw [hS, csSup_Iio, min_eq_right (by linarith : -ε₂ ≤ 0), boundaryTangentNeg_def,
      unitDisk_ray_pt]⟩

/-! ### 2. Shared Cessna 172S, Continuous-DTM, ALO, and Path-Connectivity Helpers -/

/-- Zero wind lies strictly inside the Cessna 172S maximum airspeed envelope. -/
lemma cessnaZeroWind_lt : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < cessna172Params.V_max := by
  rw [norm_zero, cessna172Params_V_max]; norm_num

/-- Zero-wind Cessna 172S optimal glide slope. -/
noncomputable def witnessZeroWindSlope : ℝ :=
  cessna172Params.glideSlope 0 0 (cessna172Params.vOpt 0 0)

/-- Definitional unfolding of `witnessZeroWindSlope`. -/
theorem witnessZeroWindSlope_def :
    witnessZeroWindSlope = cessna172Params.glideSlope 0 0 (cessna172Params.vOpt 0 0) := by rfl

private lemma aloManifold_zero_eq (dp : EuclideanSpace ℝ (Fin 2)) :
    cessna172Params.aloManifold 0 dp = witnessZeroWindSlope * ‖dp‖ := by
  rw [AircraftParams.aloManifold_def, witnessZeroWindSlope_def]
  have h1 : inPlaneWind 0 (groundHeading dp) = 0 := by rw [inPlaneWind_def]; simp
  have h2 : crosswind 0 (groundHeading dp) = 0 := by rw [crosswind_def]; simp
  rw [h1, h2, mul_comm]

private lemma witnessZeroWindSlope_pos : 0 < witnessZeroWindSlope :=
  cessna172Params.glideSlope_pos (cessna172Params.vOpt_gt_minFeasibleSpeed
    (by rw [minFeasibleSpeed_def, cessna172Params_V_max]; norm_num))

private lemma witnessZeroWindSlope_le_one : witnessZeroWindSlope ≤ 1 := by
  rw [witnessZeroWindSlope_def]
  have hle := cessna172Params.glideSlope_vOpt_le (W_par := 0) (W_perp := 0)
    cessna172Params.vStall_one_le_vMax le_rfl
    (by rw [minFeasibleSpeed_def, cessna172Params_V_max]; norm_num)
  have hgs : cessna172Params.glideSlope 0 0 cessna172Params.V_max ≤ 1 := by
    rw [AircraftParams.glideSlope_def, groundSpeed_def,
      cessna172Params.sinkRate_eq_basicSinkRate (ne_of_gt cessna172Params.hV_max) 0,
      loadFactor_def, Real.cos_zero, cessna172Params_ρ, cessna172Params_S, cessna172Params_C_D0,
      cessna172Params_K, cessna172Params_m, cessna172Params_g, cessna172Params_V_max,
      show (65 : ℝ) ^ 2 - 0 ^ 2 = 65 ^ 2 by ring, Real.sqrt_sq (by norm_num)]; norm_num
  exact le_trans hle hgs

private lemma aloManifold_zero_le (dp : EuclideanSpace ℝ (Fin 2)) :
    cessna172Params.aloManifold 0 dp ≤ ‖dp‖ := by
  rw [aloManifold_zero_eq]; nlinarith [witnessZeroWindSlope_le_one, norm_nonneg dp]

/-- For a continuous DTM equal to `3000` on `Obst` and `-10000 - 10 * ‖P‖` off `Obst`, the
Cessna 172S free space at `P` with altitude `-2000 + d` (`d ∈ [0, 300]`, `‖P‖ ≤ 300`) equals
`Obstᶜ`. -/
lemma mkContDTM_freeSpace_eq (Obst : Set (EuclideanSpace ℝ (Fin 2)))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hDTM : ∀ P, DTM P = @ite _ (P ∈ Obst) (Classical.propDecidable _) 3000 (-10000 - 10 * ‖P‖))
    {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hP : ‖P‖ ≤ 300) (hd : d ∈ Set.Icc (0 : ℝ) 300) :
    cessna172Params.freeSpace 0 DTM P (-2000 + d) = Obstᶜ := by
  ext Q; rw [AircraftParams.mem_freeSpace_iff, AircraftParams.localObstacleFn_def, hDTM Q,
    Set.mem_compl_iff]
  split_ifs with hQ
  · exact ⟨fun _ => (by linarith [cessna172Params.aloManifold_nonneg cessnaZeroWind_lt (Q - P),
      hd.1] : False).elim, fun h => (h hQ).elim⟩
  · exact ⟨fun _ => hQ, fun _ => by
      linarith [le_trans (aloManifold_zero_le (Q - P)) (norm_sub_le Q P), hd.2, norm_nonneg Q, hP]⟩

/-- Two-segment straight-line feasible Cessna 172S trajectory `P_A → P_T → P_B` avoiding `Obst`
over a continuous mountain/valley DTM. -/
noncomputable def twoSegBypass (Obst : Set (EuclideanSpace ℝ (Fin 2)))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hDTM : ∀ P, DTM P = @ite _ (P ∈ Obst) (Classical.propDecidable _) 3000 (-10000 - 10 * ‖P‖))
    {P_A P_T P_B : EuclideanSpace ℝ (Fin 2)} (hPA : ‖P_A‖ ≤ 300) (hPT : ‖P_T‖ ≤ 300)
    (hr1 : DirectlyReachable Obstᶜ P_A P_T) (hr2 : DirectlyReachable Obstᶜ P_T P_B)
    (hlen : ‖P_T - P_A‖ + ‖P_B - P_T‖ ≤ 300) :
    FeasibleTrajectory cessna172Params 0 DTM P_A (-2000) P_B :=
  let hreach1 : DirectlyReachable (cessna172Params.freeSpace 0 DTM P_A (-2000)) P_A P_T := by
    have heq := mkContDTM_freeSpace_eq Obst DTM hDTM hPA ⟨le_rfl, by norm_num⟩
    rw [add_zero] at heq; rwa [heq]
  let γ₁ := straightFeasibleTrajectory cessnaZeroWind_lt hreach1
  γ₁.append (straightFeasibleTrajectory cessnaZeroWind_lt (by
    have hM1_nn := cessna172Params.aloManifold_nonneg cessnaZeroWind_lt (P_T - P_A)
    have hM1_le : cessna172Params.aloManifold 0 (P_T - P_A) ≤ 300 :=
      le_trans (aloManifold_zero_le (P_T - P_A)) (by linarith [norm_nonneg (P_B - P_T)])
    have hc1 := straightFeasibleTrajectory_cost cessnaZeroWind_lt hreach1
    rw [mkContDTM_freeSpace_eq Obst DTM hDTM hPT ⟨by linarith, by linarith⟩]; exact hr2))

/-- Exact altitude-loss cost of `twoSegBypass`. -/
lemma twoSegBypass_cost (Obst : Set (EuclideanSpace ℝ (Fin 2)))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hDTM : ∀ P, DTM P = @ite _ (P ∈ Obst) (Classical.propDecidable _) 3000 (-10000 - 10 * ‖P‖))
    {P_A P_T P_B : EuclideanSpace ℝ (Fin 2)} (hPA : ‖P_A‖ ≤ 300) (hPT : ‖P_T‖ ≤ 300)
    (hr1 : DirectlyReachable Obstᶜ P_A P_T) (hr2 : DirectlyReachable Obstᶜ P_T P_B)
    (hlen : ‖P_T - P_A‖ + ‖P_B - P_T‖ ≤ 300) :
    (twoSegBypass Obst DTM hDTM hPA hPT hr1 hr2 hlen).cost =
      witnessZeroWindSlope * (‖P_T - P_A‖ + ‖P_B - P_T‖) := by
  dsimp only [twoSegBypass]; rw [FeasibleTrajectory.append_cost]
  conv_lhs => rhs; rw [straightFeasibleTrajectory_cost]
  rw [straightFeasibleTrajectory_cost, aloManifold_zero_eq, aloManifold_zero_eq]; ring

/-- Norm bound `‖witnessPt x y‖ ≤ 300` for points inside `[-250, 250] × [-50, 50]`. -/
lemma witnessPt_norm_le_300 {x y : ℝ} (hx : |x| ≤ 250) (hy : |y| ≤ 50) :
    ‖witnessPt x y‖ ≤ 300 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [witnessPt_zero, witnessPt_one, Real.norm_eq_abs, sq_abs]
  have hx2 := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have hy2 := sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2
  exact (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith)

/-- Specialization of `twoSegBypass` from `P_A = (0, 0)` through `witnessPt xT yT` to
`P_B = witnessPt xB yB` with quadratic segment-length bounds. -/
@[expose] noncomputable def twoSegBypass_witnessPt (Obst : Set (EuclideanSpace ℝ (Fin 2)))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hDTM : ∀ P, DTM P = @ite _ (P ∈ Obst) (Classical.propDecidable _) 3000 (-10000 - 10 * ‖P‖))
    {P_A P_B : EuclideanSpace ℝ (Fin 2)} (hPA : P_A = witnessPt 0 0) {xT yT xB yB : ℝ}
    (hPB : P_B = witnessPt xB yB) (hPT : ‖witnessPt xT yT‖ ≤ 300)
    (hr1 : DirectlyReachable Obstᶜ P_A (witnessPt xT yT))
    (hr2 : DirectlyReachable Obstᶜ (witnessPt xT yT) P_B)
    (hb1 : xT ^ 2 + yT ^ 2 ≤ 160 ^ 2) (hb2 : (xB - xT) ^ 2 + (yB - yT) ^ 2 ≤ 30 ^ 2) :
    FeasibleTrajectory cessna172Params 0 DTM P_A (-2000) P_B :=
  twoSegBypass Obst DTM hDTM (hPA ▸ witnessPt_norm_le_300 (by norm_num) (by norm_num)) hPT hr1 hr2
    (by rw [hPA, hPB, norm_sub_eq_sqrt, norm_sub_eq_sqrt]
        simp only [witnessPt_zero, witnessPt_one, sub_zero]
        have h1 := (Real.sqrt_le_left (by norm_num)).mpr hb1
        have h2 := (Real.sqrt_le_left (by norm_num)).mpr hb2; linarith)

/-- Sign classification of `G.discreteLO` at grid points inside `[-250, 250] × [-50, 50]` for
obstacles at height `3000` and valley floor at `-10000`. -/
lemma discreteLO_sign_of_box (G : DiscreteDTM) {x0 y0 dx dy : ℝ}
    (hox : G.origin 0 = x0) (hoy : G.origin 1 = y0) (hdx : G.ΔX = dx) (hdy : G.ΔY = dy)
    (hx : -250 ≤ x0 ∧ x0 + ((G.M : ℝ) - 1) * dx ≤ 250)
    (hy : -50 ≤ y0 ∧ y0 + ((G.N : ℝ) - 1) * dy ≤ 50)
    (hd0 : 0 ≤ dx ∧ 0 ≤ dy) {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hP : ‖P‖ ≤ 300) (hd : d ∈ Set.Icc (0 : ℝ) 300) (m : Fin G.M) (n : Fin G.N) :
    (G.dtm m n = 3000 → G.discreteLO cessna172Params 0 P (-2000 + d) m n < 0) ∧
    (G.dtm m n = -10000 → 0 ≤ G.discreteLO cessna172Params 0 P (-2000 + d) m n) := by
  have hm_le : (m.1 : ℝ) ≤ (G.M : ℝ) - 1 := by
    have : (m.1 : ℝ) + 1 ≤ G.M := by exact_mod_cast m.2
    linarith
  have hn_le : (n.1 : ℝ) ≤ (G.N : ℝ) - 1 := by
    have : (n.1 : ℝ) + 1 ≤ G.N := by exact_mod_cast n.2
    linarith
  have hgnorm : ‖G.gridPoint m n‖ ≤ 300 := by
    rw [show G.gridPoint m n = witnessPt (x0 + (m.1 : ℝ) * dx) (y0 + (n.1 : ℝ) * dy) from
      fin2_ext (by simp [DiscreteDTM.gridPoint_zero, hox, hdx])
        (by simp [DiscreteDTM.gridPoint_one, hoy, hdy])]
    exact witnessPt_norm_le_300
      (abs_le.mpr ⟨by linarith [hx.1, mul_nonneg (Nat.cast_nonneg (α := ℝ) m.1) hd0.1],
        by linarith [hx.2, mul_le_mul_of_nonneg_right hm_le hd0.1]⟩)
      (abs_le.mpr ⟨by linarith [hy.1, mul_nonneg (Nat.cast_nonneg (α := ℝ) n.1) hd0.2],
        by linarith [hy.2, mul_le_mul_of_nonneg_right hn_le hd0.2]⟩)
  rw [DiscreteDTM.discreteLO_def]
  have halo_nn := cessna172Params.aloManifold_nonneg cessnaZeroWind_lt (G.gridPoint m n - P)
  have halo_le := le_trans (aloManifold_zero_le _) (norm_sub_le (G.gridPoint m n) P)
  exact ⟨fun h3 => by rw [h3]; linarith [hd.1], fun hm => by rw [hm]; linarith [hd.2]⟩

/-- Membership criterion for `G.unsafeUnion L` from an unsafe cell `(i, j)`. -/
lemma mem_unsafeUnion_of_cell_lt (G : DiscreteDTM) {L} {Q : EuclideanSpace ℝ (Fin 2)}
    {i j : ℕ} (hi : i + 1 < G.M) (hj : j + 1 < G.N)
    (huns : ¬ G.IsSafeCell L ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), ⟨hi, hj⟩⟩)
    (hQ : G.origin 0 + i * G.ΔX ≤ Q 0 ∧ Q 0 ≤ G.origin 0 + (i + 1) * G.ΔX ∧
      G.origin 1 + j * G.ΔY ≤ Q 1 ∧ Q 1 ≤ G.origin 1 + (j + 1) * G.ΔY) :
    Q ∈ G.unsafeUnion L :=
  (DiscreteDTM.mem_unsafeUnion_iff G L Q).mpr
    ⟨_, huns, (DiscreteDTM.mem_cellSquare_iff _ _ _).mpr hQ⟩

private lemma cs_dot_le {a b y : ℝ} (ha : a ^ 2 + b ^ 2 > 0) :
    a ^ 2 + b * y ≤ Real.sqrt (a ^ 2 + y ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) := by
  have hnn : 0 ≤ Real.sqrt (a ^ 2 + y ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) := by positivity
  by_cases hneg : a ^ 2 + b * y ≤ 0
  · linarith
  · exact le_of_pow_le_pow_left₀ two_ne_zero hnn (by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (a * y - b * a)])

private lemma cs_two_seg_min {a b c d y : ℝ} (hb : 0 < b) (hd : 0 < d) (hy : y ≤ b)
    (hslope : b ^ 2 * (c ^ 2 + d ^ 2) ≤ d ^ 2 * (a ^ 2 + b ^ 2)) :
    Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) ≤
      Real.sqrt (a ^ 2 + y ^ 2) + Real.sqrt (c ^ 2 + (b + d - y) ^ 2) := by
  set r₁ := Real.sqrt (a ^ 2 + b ^ 2); set r₂ := Real.sqrt (c ^ 2 + d ^ 2)
  have hr1 : 0 < r₁ := Real.sqrt_pos.mpr (by positivity)
  have hr2 : 0 < r₂ := Real.sqrt_pos.mpr (by positivity)
  have h1 := (div_le_iff₀ hr1).mpr (cs_dot_le (a := a) (b := b) (y := y) (by positivity))
  have h2 := (div_le_iff₀ hr2).mpr (cs_dot_le (a := c) (b := d) (y := b + d - y) (by positivity))
  have hslope' : b / r₁ ≤ d / r₂ :=
    (div_le_div_iff₀ hr1 hr2).mpr (le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hd.le hr1.le)
      (by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          exact hslope))
  have hr1_eq : (a ^ 2 + b * b) / r₁ = r₁ := by
    rw [div_eq_iff hr1.ne', show r₁ * r₁ = r₁ ^ 2 by ring, Real.sq_sqrt (by positivity)]; ring
  have hr2_eq : (c ^ 2 + d * d) / r₂ = r₂ := by
    rw [div_eq_iff hr2.ne', show r₂ * r₂ = r₂ ^ 2 by ring, Real.sq_sqrt (by positivity)]; ring
  have hdiff : (a ^ 2 + b * y) / r₁ + (c ^ 2 + d * (b + d - y)) / r₂ -
      ((a ^ 2 + b * b) / r₁ + (c ^ 2 + d * d) / r₂) = (b - y) * (d / r₂ - b / r₁) := by
    field_simp [hr1.ne', hr2.ne']; ring
  rw [hr1_eq, hr2_eq] at hdiff
  linarith [mul_nonneg (by linarith : 0 ≤ b - y) (by linarith : 0 ≤ d / r₂ - b / r₁)]

private lemma firstHit_x_not_mem_openBox {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P_A P_B : EuclideanSpace ℝ (Fin 2)}
    (γ' : FeasibleTrajectory cessna172Params 0 DTM P_A (-2000) P_B)
    {x₁ x₀ y₁ y₂ : ℝ} (hPA0 : P_A 0 < x₀) (hPB0 : x₀ ≤ P_B 0) (hx1 : x₁ < x₀)
    (hDTM : ∀ R, x₁ < R 0 → R 0 < x₀ → y₁ < R 1 → R 1 < y₂ → DTM R = 3000) :
    ∃ t₁ ∈ Set.Icc 0 γ'.t_f, γ'.pos t₁ 0 = x₀ ∧ (γ'.pos t₁ 1 ≤ y₁ ∨ y₂ ≤ γ'.pos t₁ 1) := by
  have hcont := γ'.toFreeSpaceTrajectory.continuousOn_pos
  have hcont0 : ContinuousOn (fun t => γ'.pos t 0) (Set.Icc 0 γ'.t_f) :=
    (coord_continuous 0).comp_continuousOn hcont
  let S₁ : Set ℝ := {t ∈ Set.Icc 0 γ'.t_f | x₀ ≤ γ'.pos t 0}
  have hS₁_ne : S₁.Nonempty := ⟨γ'.t_f, ⟨γ'.ht_f, le_rfl⟩, by rw [γ'.hpos_end]; exact hPB0⟩
  have hS₁_bdd : BddBelow S₁ := ⟨0, fun _ ht => ht.1.1⟩; set t₁ := sInf S₁
  have ht₁_mem : t₁ ∈ S₁ :=
    ((show S₁ = Set.Icc 0 γ'.t_f ∩ (fun t => x₀ - γ'.pos t 0) ⁻¹' Set.Iic 0 by ext; simp [S₁]) ▸
      (continuousOn_const.sub hcont0).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Iic).csInf_mem hS₁_ne hS₁_bdd
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h => by
    have := ht₁_mem.2; rw [← h, γ'.pos_zero] at this; linarith
  have ht₁_lt : ∀ t ∈ Set.Ico 0 t₁, γ'.pos t 0 < x₀ := fun t ht => by_contra fun hge => by
    push Not at hge; linarith [csInf_le hS₁_bdd ⟨⟨ht.1, le_trans ht.2.le ht₁_mem.1.2⟩, hge⟩, ht.2]
  have ht₁_x : γ'.pos t₁ 0 = x₀ := le_antisymm (by_contra fun hgt => by
    push Not at hgt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hcont0 t₁ ht₁_mem.1 (Ioi_mem_nhds hgt))
    set s := max 0 (t₁ - δ / 2); have hs_lt : s < t₁ := max_lt ht₁_pos (by linarith)
    have hs_ball : s ∈ Metric.ball t₁ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
      have hs_ge : t₁ - δ / 2 ≤ s := le_max_right 0 (t₁ - δ / 2)
      linarith
    have hs_gt : x₀ < γ'.pos s 0 :=
      hball ⟨hs_ball, ⟨le_max_left _ _, le_trans hs_lt.le ht₁_mem.1.2⟩⟩
    linarith [ht₁_lt s ⟨le_max_left _ _, hs_lt⟩, hs_gt]) ht₁_mem.2
  refine ⟨t₁, ht₁_mem.1, ht₁_x, ?_⟩; by_contra hmid; push Not at hmid
  let ε := min (x₀ - x₁) (min (γ'.pos t₁ 1 - y₁) (y₂ - γ'.pos t₁ 1))
  obtain ⟨δ, hδ, hball⟩ := (Metric.continuousWithinAt_iff.mp (hcont t₁ ht₁_mem.1)) ε
    (lt_min (by linarith) (lt_min (by linarith [hmid.1]) (by linarith [hmid.2])))
  set s := max 0 (t₁ - δ / 2); have hs_lt : s < t₁ := max_lt ht₁_pos (by linarith)
  have hs_Icc : s ∈ Set.Icc 0 γ'.t_f := ⟨le_max_left _ _, le_trans hs_lt.le ht₁_mem.1.2⟩
  have hbd := hball hs_Icc (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
    have hs_ge : t₁ - δ / 2 ≤ s := le_max_right 0 (t₁ - δ / 2)
    linarith)
  rw [dist_eq_norm] at hbd
  have h0_lt := abs_lt.mp (lt_of_le_of_lt
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ'.pos s - γ'.pos t₁) 0) hbd)
  have h1_lt := abs_lt.mp (lt_of_le_of_lt
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ'.pos s - γ'.pos t₁) 1) hbd)
  have hε_x : ε ≤ x₀ - x₁ := min_le_left _ _
  have hε_y1 : ε ≤ γ'.pos t₁ 1 - y₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_y2 : ε ≤ y₂ - γ'.pos t₁ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hs_dtm := hDTM (γ'.pos s) (by linarith [h0_lt.1, ht₁_x])
    (ht₁_lt s ⟨le_max_left _ _, hs_lt⟩) (by linarith [h1_lt.1]) (by linarith [h1_lt.2])
  have halt_nn : 0 ≤ γ'.altLossAt s := γ'.toFreeSpaceTrajectory.prefix_cost hs_Icc ▸ le_trans
    (cessna172Params.aloManifold_nonneg cessnaZeroWind_lt _)
    (theorem1_freeSpace_lower_bound cessnaZeroWind_lt (γ'.toFreeSpaceTrajectory.prefix hs_Icc))
  linarith [γ'.hclear s hs_Icc]

/-- Global ALO optimality criterion for a two-segment Cessna 172S trajectory bypassing a
rectangular obstacle `(100, a) × (b, y₂)`. -/
lemma alo_two_seg_hit_box {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P_A P_B : EuclideanSpace ℝ (Fin 2)} {a b c d y₂ : ℝ}
    (γ₀ : FeasibleTrajectory cessna172Params 0 DTM P_A (-2000) P_B)
    (hPA : P_A = witnessPt 0 0) (hPB : P_B = witnessPt (a + c) (b + d))
    (hcost₀ : γ₀.cost =
      witnessZeroWindSlope * (Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2)))
    (ha : 100 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hy₂ : b + d ≤ y₂)
    (hslope : b ^ 2 * (c ^ 2 + d ^ 2) ≤ d ^ 2 * (a ^ 2 + b ^ 2))
    (hhi : Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) ≤
      Real.sqrt (a ^ 2 + y₂ ^ 2) + Real.sqrt (c ^ 2 + (y₂ - (b + d)) ^ 2))
    (hDTM : ∀ R, 100 < R 0 → R 0 < a → b < R 1 → R 1 < y₂ → DTM R = 3000) :
    IsALOTrajectory γ₀ := by
  rw [isALOTrajectory_def]; intro γ'
  have hPA0 : P_A 0 = 0 := by rw [hPA, witnessPt_zero]
  have hPA1 : P_A 1 = 0 := by rw [hPA, witnessPt_one]
  have hPB0 : P_B 0 = a + c := by rw [hPB, witnessPt_zero]
  have hPB1 : P_B 1 = b + d := by rw [hPB, witnessPt_one]
  obtain ⟨t₁, ht₁, ht₁_x, hside⟩ := firstHit_x_not_mem_openBox γ' (x₁ := 100) (x₀ := a)
    (y₁ := b) (y₂ := y₂) (by linarith) (by linarith) ha hDTM
  have hsum : Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) ≤
      ‖γ'.pos t₁ - P_A‖ + ‖P_B - γ'.pos t₁‖ := by
    rw [norm_sub_eq_sqrt, norm_sub_eq_sqrt, ht₁_x, hPA0, hPA1, hPB0, hPB1, sub_zero, sub_zero,
      show a + c - a = c by ring]
    rcases hside with hlo | hhi'
    · exact cs_two_seg_min hb hd hlo hslope
    · have h1 := Real.sqrt_le_sqrt (show a ^ 2 + y₂ ^ 2 ≤ a ^ 2 + γ'.pos t₁ 1 ^ 2 by nlinarith)
      have h2 := Real.sqrt_le_sqrt
        (show c ^ 2 + (y₂ - (b + d)) ^ 2 ≤ c ^ 2 + (b + d - γ'.pos t₁ 1) ^ 2 by nlinarith)
      linarith
  let σ₁ := γ'.toFreeSpaceTrajectory.prefix ht₁; let σ₂ := γ'.toFreeSpaceTrajectory.suffix ht₁
  have h1 : witnessZeroWindSlope * ‖γ'.pos t₁ - P_A‖ ≤ σ₁.cost := by
    simpa [aloManifold_zero_eq] using theorem1_freeSpace_lower_bound cessnaZeroWind_lt σ₁
  have h2 : witnessZeroWindSlope * ‖P_B - γ'.pos t₁‖ ≤ σ₂.cost := by
    simpa [aloManifold_zero_eq] using theorem1_freeSpace_lower_bound cessnaZeroWind_lt σ₂
  have hcost_sum : γ'.cost = σ₁.cost + σ₂.cost := by
    linarith [FreeSpaceTrajectory.prefix_cost γ'.toFreeSpaceTrajectory ht₁,
      FreeSpaceTrajectory.suffix_cost γ'.toFreeSpaceTrajectory ht₁]
  rw [hcost₀, hcost_sum]; nlinarith [witnessZeroWindSlope_pos]

/-- Ray membership criterion for `ftpBarrier Obstᶜ P_A (witnessPt x y)` when `P_A = (0, 0)` and
the open extension ray up to parameter `b` stays in the interior of `Obstᶜ`. -/
lemma mem_ftpBarrier_of_ray {Obst : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A : EuclideanSpace ℝ (Fin 2)} (hPA : P_A = witnessPt 0 0) {x y b : ℝ} (hx : 0 < x)
    (hreach_ray : ∀ t : ℝ, 1 < t → t ≤ b →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, witnessPt (s * (t * x)) (s * (t * y)) ∉ Obst)
    (hfr_ray : ∀ t : ℝ, 1 < t → t < b → witnessPt (t * x) (t * y) ∉ frontier Obstᶜ)
    {q : EuclideanSpace ℝ (Fin 2)} (hq0 : 0 ≤ q 0) (hqb : q 0 ≤ b * x) (hcol : q 1 * x = q 0 * y) :
    q ∈ ftpBarrier Obstᶜ P_A (witnessPt x y) := by
  set t := q 0 / x
  have hq_eq : q = convexCombFrom P_A (witnessPt x y) t := by
    rw [hPA, convexCombFrom_zero_witnessPt]
    exact fin2_ext (by simp [t, hx.ne'])
      (by rw [witnessPt_one, div_mul_eq_mul_div, ← hcol]; field_simp [hx.ne'])
  by_cases hle : q 0 ≤ x
  · exact subset_ftpBarrier_segment _ _ _ (mem_segment_iff_convexCombFrom.mpr
      ⟨t, ⟨div_nonneg hq0 hx.le, (div_le_one hx).mpr hle⟩, hq_eq.symm⟩)
  · push Not at hle; apply ftpExtension_subset_ftpBarrier; rw [ftpExtension_def, Set.mem_ofPred_eq]
    have ht_gt : 1 < t := (one_lt_div hx).mpr hle; have ht_le : t ≤ b := (div_le_iff₀ hx).mpr hqb
    refine ⟨t, ht_gt.le, hq_eq, ?_, fun s hs => ?_⟩
    · rw [directlyReachable_def]; intro s hs
      rw [Set.mem_compl_iff, hq_eq, convexCombFrom_comp, hPA, convexCombFrom_zero_witnessPt]
      simpa only [mul_assoc] using hreach_ray t ht_gt ht_le s hs
    · rw [hPA, convexCombFrom_zero_witnessPt]; exact hfr_ray s hs.1 (lt_of_lt_of_le hs.2 ht_le)

/-- Every point on `ftpBarrier Obstᶜ P_A (witnessPt x y)` with `P_A = (0, 0)` lies on the
positive ray through `(x, y)`. -/
lemma ftpBarrier_collinear_zero {Obst : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A : EuclideanSpace ℝ (Fin 2)} (hPA : P_A = witnessPt 0 0) {x y : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ ftpBarrier Obstᶜ P_A (witnessPt x y)) :
    (0 ≤ q 0 * x ∧ 0 ≤ q 1 * y) ∧ x * q 1 = y * q 0 := by
  rw [ftpBarrier_def, Set.mem_union] at hq; rcases hq with hseg | hext
  · obtain ⟨t, ht, rfl⟩ := mem_segment_iff_convexCombFrom.mp hseg
    rw [hPA, convexCombFrom_zero_witnessPt, witnessPt_zero, witnessPt_one]
    exact ⟨⟨by nlinarith [ht.1, sq_nonneg x], by nlinarith [ht.1, sq_nonneg y]⟩, by ring⟩
  · rw [ftpExtension_def, Set.mem_ofPred_eq] at hext; obtain ⟨t, ht, rfl, _⟩ := hext
    rw [hPA, convexCombFrom_zero_witnessPt, witnessPt_zero, witnessPt_one]
    exact ⟨⟨by nlinarith [ht, sq_nonneg x], by nlinarith [ht, sq_nonneg y]⟩, by ring⟩

/-- A closed box whose open interior is disjoint from `S` contains no points of `interior S`. -/
lemma not_mem_interior_of_disjoint_openBox {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂)
    (hdisj : ∀ R, x₁ < R 0 → R 0 < x₂ → y₁ < R 1 → R 1 < y₂ → R ∉ S)
    {Q : EuclideanSpace ℝ (Fin 2)} (hQ_in : Q ∈ interior S) :
    ¬ (x₁ ≤ Q 0 ∧ Q 0 ≤ x₂ ∧ y₁ ≤ Q 1 ∧ Q 1 ≤ y₂) := fun hQ_box => by
  have hQ_cl : Q ∈ closure
      {R : EuclideanSpace ℝ (Fin 2) | x₁ < R 0 ∧ R 0 < x₂ ∧ y₁ < R 1 ∧ R 1 < y₂} :=
    (closure_openBox hx hy).symm ▸ hQ_box
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hQ_in)
  obtain ⟨R, hR, hRd⟩ := Metric.mem_closure_iff.mp hQ_cl r hr
  exact hdisj R hR.1 hR.2.1 hR.2.2.1 hR.2.2.2 (hball (by rwa [Metric.mem_ball, dist_comm]))

/-- Any point inside an open set `U` disjoint from `Obst` cannot lie on `frontier Obstᶜ`. -/
lemma not_mem_frontier_compl_of {Obst U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hsub : ∀ R ∈ U, R ∉ Obst) {Q : EuclideanSpace ℝ (Fin 2)} (hQ : Q ∈ U) :
    Q ∉ frontier Obstᶜ := fun hfr => hfr.2 (interior_maximal (fun R h => hsub R h) hU hQ)

private lemma not_clopen_of_path {F C : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {b : ℝ} (hb : 0 ≤ b)
    (hcont : ContinuousOn γ (Set.Icc 0 b)) (hmem : ∀ t ∈ Set.Icc 0 b, γ t ∈ F)
    (h0 : γ 0 ∈ C) (hbC : γ b ∉ C) : ¬ IsClopen {x : ↑F | x.1 ∈ C} := by
  intro hcl; let g : ↑(Set.Icc 0 b) → ↑F := fun t => ⟨γ t.1, hmem t.1 t.2⟩
  have hg : Continuous g := Continuous.subtype_mk hcont.domRestrict _
  have : ConnectedSpace ↑(Set.Icc 0 b) := Subtype.connectedSpace (isConnected_Icc hb)
  rcases isClopen_iff.mp (hcl.preimage hg) with hE | hU
  · exact (show (⟨0, ⟨le_rfl, hb⟩⟩ : ↑(Set.Icc 0 b)) ∈ g ⁻¹' {x : ↑F | x.1 ∈ C} from h0) |>
      fun h => by rw [hE] at h; exact h
  · exact hbC (hU ▸ Set.mem_univ _ :
      (⟨b, ⟨hb, le_rfl⟩⟩ : ↑(Set.Icc 0 b)) ∈ g ⁻¹' {x : ↑F | x.1 ∈ C})

/-- A three-segment continuous path in `F` from `A ∈ C` to `D ∉ C` refutes clopenness of
`C ∩ F` in `F`. -/
lemma not_clopen_threeSegPath {F C : Set (EuclideanSpace ℝ (Fin 2))}
    (A B E D : EuclideanSpace ℝ (Fin 2)) (h0 : A ∈ C) (h3 : D ∉ C)
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • A + t • B ∈ F)
    (h2 : ∀ t ∈ Set.Icc (1 : ℝ) 2, (2 - t) • B + (t - 1) • E ∈ F)
    (h3' : ∀ t ∈ Set.Icc (2 : ℝ) 3, (3 - t) • E + (t - 2) • D ∈ F) :
    ¬ IsClopen {x : ↑F | x.1 ∈ C} := by
  let f₁ : ℝ → ℝ := fun t => min t 1; let f₂ : ℝ → ℝ := fun t => min (max (t - 1) 0) 1
  let f₃ : ℝ → ℝ := fun t => max (t - 2) 0
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    (1 - f₁ t) • A + (f₁ t - f₂ t) • B + (f₂ t - f₃ t) • E + f₃ t • D
  refine not_clopen_of_path (by norm_num : (0 : ℝ) ≤ 3) (by continuity : Continuous γ).continuousOn
    (fun t ht => ?_) (by simp only [γ, f₁, f₂, f₃]; norm_num; exact h0)
    (by simp only [γ, f₁, f₂, f₃]; norm_num; exact h3)
  rcases le_or_gt t 1 with h1t | h1t
  · have hq : γ t = (1 - t) • A + t • B := by
      dsimp only [γ, f₁, f₂, f₃]; rw [min_eq_left h1t, max_eq_right (by linarith),
        min_eq_left zero_le_one, max_eq_right (by linarith)]; simp [sub_zero, zero_smul, add_zero]
    exact hq ▸ h1 t ⟨ht.1, h1t⟩
  · rcases le_or_gt t 2 with h2t | h2t
    · have hq : γ t = (2 - t) • B + (t - 1) • E := by
        dsimp only [γ, f₁, f₂, f₃]; rw [min_eq_right h1t.le, max_eq_left (by linarith),
          min_eq_left (by linarith), max_eq_right (by linarith)]
        simp only [sub_self, zero_smul, zero_add, sub_zero, add_zero]
        rw [show 1 - (t - 1) = 2 - t by ring]
      exact hq ▸ h2 t ⟨h1t.le, h2t⟩
    · have hq : γ t = (3 - t) • E + (t - 2) • D := by
        dsimp only [γ, f₁, f₂, f₃]; rw [min_eq_right (by linarith), max_eq_left (by linarith),
          min_eq_right (by linarith), max_eq_left (by linarith)]
        simp only [sub_self, zero_smul, zero_add]; congr 2; ring
      exact hq ▸ h3' t ⟨h2t.le, ht.2⟩

/-- A two-segment continuous path in `F` from `A ∈ C` to `D ∉ C` refutes clopenness of
`C ∩ F` in `F`. -/
lemma not_clopen_twoSegPath {F C : Set (EuclideanSpace ℝ (Fin 2))}
    (A B D : EuclideanSpace ℝ (Fin 2)) (h0 : A ∈ C) (h2 : D ∉ C)
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • A + t • B ∈ F)
    (h2' : ∀ t ∈ Set.Icc (1 : ℝ) 2, (2 - t) • B + (t - 1) • D ∈ F) :
    ¬ IsClopen {x : ↑F | x.1 ∈ C} :=
  not_clopen_threeSegPath A B D D h0 h2 h1 h2' fun t _ => by
    rw [← add_smul, show (3 - t) + (t - 2) = 1 by ring, one_smul]
    have h2D := h2' 2 ⟨by norm_num, le_rfl⟩; norm_num at h2D; exact h2D

/-- A point outside `Obst` with a diagonal ray `(x + r dx, y + r dy)` entering `Obst` for
`0 < r ≤ 1` lies on `frontier Obstᶜ`. -/
lemma mem_frontier_compl_of_corner (Obst : Set (EuclideanSpace ℝ (Fin 2)))
    {x y dx dy : ℝ} (hdx : |dx| = 1) (hdy : |dy| = 1) (hnot : witnessPt x y ∉ Obst)
    (hin : ∀ r : ℝ, 0 < r → r ≤ 1 → witnessPt (x + r * dx) (y + r * dy) ∈ Obst) :
    witnessPt x y ∈ frontier Obstᶜ := by
  rw [frontier_compl, frontier_eq_closure_inter_closure]; refine ⟨?_, subset_closure hnot⟩
  rw [Metric.mem_closure_iff]; intro ε hε; let r := min (ε / 2) 1
  have hr_pos : 0 < r := lt_min (by linarith) zero_lt_one
  refine ⟨witnessPt (x + r * dx) (y + r * dy), hin r hr_pos (min_le_right _ _), ?_⟩
  rw [dist_eq_norm, norm_sub_eq_sqrt, witnessPt_zero, witnessPt_one, witnessPt_zero, witnessPt_one]
  have hdx2 : dx ^ 2 = 1 := by rw [← sq_abs dx, hdx]; norm_num
  have hdy2 : dy ^ 2 = 1 := by rw [← sq_abs dy, hdy]; norm_num
  rw [show (x - (x + r * dx)) ^ 2 + (y - (y + r * dy)) ^ 2 = 2 * r ^ 2 by
    linear_combination r ^ 2 * hdx2 + r ^ 2 * hdy2]
  exact (Real.sqrt_lt' hε).mpr (by nlinarith [hr_pos.le, min_le_left (ε / 2) 1])

/-- Standard FTP certification for a corner `witnessPt x y` from `P_A = (0, 0)` along an open
extension ray of length `ε > 0`. -/
lemma ray_ftp_of {Obst : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A : EuclideanSpace ℝ (Fin 2)} (hPA : P_A = witnessPt 0 0)
    {x y dx dy ε : ℝ} (hε : 0 < ε) (hdx : |dx| = 1) (hdy : |dy| = 1) (hnot : witnessPt x y ∉ Obst)
    (hin : ∀ r : ℝ, 0 < r → r ≤ 1 → witnessPt (x + r * dx) (y + r * dy) ∈ Obst)
    (hray : ∀ u : ℝ, 0 ≤ u → u < 1 + ε → witnessPt (u * x) (u * y) ∉ Obst)
    (hfr : ∀ t ∈ Set.Ioo (1 : ℝ) (1 + ε), witnessPt (t * x) (t * y) ∉ frontier Obstᶜ) :
    IsStandardFTP Obstᶜ P_A (witnessPt x y) := by
  rw [isStandardFTP_def, directlyReachable_def]
  refine ⟨fun t ht => ?_, mem_frontier_compl_of_corner Obst hdx hdy hnot hin, ε, hε, fun t ht => ?_⟩
  · rw [hPA, convexCombFrom_zero_witnessPt]; exact hray t ht.1 (by linarith [ht.2])
  rw [directlyReachable_def, hPA, convexCombFrom_zero_witnessPt]
  refine ⟨fun s hs => ?_, hfr t ht⟩
  rw [convexCombFrom_zero_witnessPt, show s * (t * x) = (s * t) * x by ring,
    show s * (t * y) = (s * t) * y by ring]
  exact hray (s * t) (mul_nonneg hs.1 (by linarith [ht.1])) (by nlinarith [hs.2, ht.1, ht.2])

/-- Grid-vertex and extension-ray extraction for any `IsStandardFTP` on a safe-squares free
space `Obstᶜ`. -/
lemma safeSquares_ftp_witness (G : DiscreteDTM)
    {Obst : Set (EuclideanSpace ℝ (Fin 2))} {P_A Q : EuclideanSpace ℝ (Fin 2)}
    (hPA : P_A = witnessPt 0 0)
    (hFree : G.safeSquaresFree (G.discreteLO cessna172Params 0 P_A (-2000 + 0)) = Obstᶜ)
    (hFTP : IsStandardFTP Obstᶜ P_A Q) :
    ∃ m : Fin G.M, ∃ n : Fin G.N,
      Q = witnessPt (G.origin 0 + (m.1 : ℝ) * G.ΔX) (G.origin 1 + (n.1 : ℝ) * G.ΔY) ∧
      witnessPt (G.origin 0 + (m.1 : ℝ) * G.ΔX) (G.origin 1 + (n.1 : ℝ) * G.ΔY) ∈
        frontier Obstᶜ ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, witnessPt (r * (G.origin 0 + (m.1 : ℝ) * G.ΔX))
        (r * (G.origin 1 + (n.1 : ℝ) * G.ΔY)) ∉ Obst) ∧
      ∃ t : ℝ, 1 < t ∧ t < 7 / 6 ∧ witnessPt (t * (G.origin 0 + (m.1 : ℝ) * G.ΔX))
        (t * (G.origin 1 + (n.1 : ℝ) * G.ΔY)) ∉ Obst := by
  rw [← hFree] at hFTP; have hgrid := G.safeSquares_ftp_subset_grid _ P_A Q hFTP
  rw [DiscreteDTM.mem_gridPointsFinset_iff] at hgrid; obtain ⟨m, n, rfl⟩ := hgrid
  rw [hFree, isStandardFTP_def] at hFTP; obtain ⟨hreach, hfr, ε, hε, hray⟩ := hFTP
  have hpt : G.gridPoint m n =
      witnessPt (G.origin 0 + (m.1 : ℝ) * G.ΔX) (G.origin 1 + (n.1 : ℝ) * G.ΔY) :=
    fin2_ext (by rw [DiscreteDTM.gridPoint_zero, witnessPt_zero])
      (by rw [DiscreteDTM.gridPoint_one, witnessPt_one])
  set t := 1 + min (ε / 2) (1 / 12)
  have ht : t ∈ Set.Ioo (1 : ℝ) (1 + ε) :=
    ⟨by linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 12)],
      by linarith [min_le_left (ε / 2) (1 / 12)]⟩
  refine ⟨m, n, hpt, hpt ▸ hfr, fun r hr => ?_, t, ht.1,
    by linarith [min_le_right (ε / 2) (1 / 12)], ?_⟩
  · simpa [hpt, hPA, convexCombFrom_zero_witnessPt] using directlyReachable_apply hreach hr
  · simpa [hpt, convexCombFrom_one, hPA, convexCombFrom_zero_witnessPt] using
      directlyReachable_apply (hray t ht).1 ⟨zero_le_one, le_rfl⟩

/-- Impossibility of an ALO trajectory starting with a fixed-heading segment to either of two
non-essential standard FTPs `Q1`, `Q2`. -/
lemma witness_nonEssential_pair {Obst : Set (EuclideanSpace ℝ (Fin 2))}
    {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {PA PB P1 P2 Q1 Q2 : EuclideanSpace ℝ (Fin 2)}
    (hFree : cessna172Params.freeSpace 0 DTM PA (-2000) = Obstᶜ)
    (hEss : IsEssentialFTPPair Obstᶜ PA PB P1 P2 {P | IsStandardFTP Obstᶜ PA P})
    (hQ1 : IsStandardFTP Obstᶜ PA Q1) (hQ2 : IsStandardFTP Obstᶜ PA Q2)
    (hne11 : Q1 ≠ P1) (hne12 : Q1 ≠ P2) (hne21 : Q2 ≠ P1) (hne22 : Q2 ≠ P2)
    (γ : FeasibleTrajectory cessna172Params 0 DTM PA (-2000) PB) (hALO : IsALOTrajectory γ) :
    ¬ HasFixedHeadingSegmentTo cessna172Params 0 γ Q1 ∧
    ¬ HasFixedHeadingSegmentTo cessna172Params 0 γ Q2 := by
  rw [← hFree] at hEss hQ1 hQ2
  exact ⟨theorem3_nonEssential_impossible cessnaZeroWind_lt γ hALO hEss hQ1 hne11 hne12,
    theorem3_nonEssential_impossible cessnaZeroWind_lt γ hALO hEss hQ2 hne21 hne22⟩

/-- Bundled Theorem 3 witness verification for zero-wind Cessna 172S trajectories over a
continuous DTM whose initial free space is `Obstᶜ`. -/
lemma witness_theorem3_full {Obst : Set (EuclideanSpace ℝ (Fin 2))}
    {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {PA PB P1 P2 : EuclideanSpace ℝ (Fin 2)}
    {γ₀ : FeasibleTrajectory cessna172Params 0 DTM PA (-2000) PB}
    (hFree : cessna172Params.freeSpace 0 DTM PA (-2000) = Obstᶜ)
    (hPoly : IsNonPinchedPolygonal Obstᶜ) (hNot : ¬ DirectlyReachable Obstᶜ PA PB)
    (hALO₀ : IsALOTrajectory γ₀)
    (hEss : IsEssentialFTPPair Obstᶜ PA PB P1 P2 {P | IsStandardFTP Obstᶜ PA P}) :
    let FREE := cessna172Params.freeSpace 0 DTM PA (-2000)
    IsNonPinchedPolygonal FREE ∧ ¬ DirectlyReachable FREE PA PB ∧ IsALOTrajectory γ₀ ∧
    IsEssentialFTPPair FREE PA PB P1 P2 {P | IsStandardFTP FREE PA P} ∧
    ∀ γ : FeasibleTrajectory cessna172Params 0 DTM PA (-2000) PB, IsALOTrajectory γ →
      HasFixedHeadingSegmentTo cessna172Params 0 γ P1 ∨
      HasFixedHeadingSegmentTo cessna172Params 0 γ P2 := by
  rw [← hFree] at hPoly hNot hEss
  exact ⟨hPoly, hNot, hALO₀, hEss, fun γ hALO =>
    theorem3_tangentCountToObstacle cessnaZeroWind_lt hPoly hNot γ hALO hEss⟩

end Papers.arxiv_2304_06499
