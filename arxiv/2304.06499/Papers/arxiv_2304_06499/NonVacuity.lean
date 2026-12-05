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
public import Papers.arxiv_2304_06499.SafeSquaresSearch
public import Papers.arxiv_2304_06499.TurnAnalysis

import Mathlib.Topology.Order.IntermediateValue

/-!
# Concrete Obstacle-Blocking Non-Vacuity Witnesses (`arXiv:2304.06499v1`)

This module constructs concrete, genuinely obstacle-blocking Cessna 172S test scenarios proving
joint non-vacuity of the main theorems of Segal, Bar-Gill, and Shimkin (`arXiv:2304.06499v1`)
under standard Lean axioms:

* **Still-air Cessna 172S ALO manifold bound (`cessna172_aloManifold_zero_wind_le`)**: exact
  radial linearity `M(dp) = c_0 * ‖dp‖` with `0 < c_0 ≤ 1` in zero wind.
* **Rectangular mountain scenario (`rectMountainDTM`)**: a 3,000 m rectangular mountain
  `openRect = (100, 200) × (-50, 50)` blocking the direct glide from `(0, 0)` at altitude 2,000 m
  to `(300, 0)`, proving `rectMountain_freeSpace_eq`, `not_directlyReachable_rectMountain`,
  `isNonPinchedPolygonal_openRectCompl`, `standardFTP_openRectCompl_subset`,
  `exists_feasible_around_rectMountain`, global ALO optimality of the 3-segment corner bypass,
  and joint inhabitation of Theorems 2–5 (`nonvacuity_rectMountain_theorems4_and_5`,
  `nonvacuity_rectMountain_theorem3`).
* **Discrete `4 × 4` safe-squares witness (`nonvacuity_safeSquares_cessna172`)**: a concrete
  `4 × 4` `DiscreteDTM` with a blocking unsafe obstacle block satisfying `NoCheckerboardPinch`
  and `IsNonPinchedPolygonal`, instantiating `proposition2_safeSquares_graph_finite` and
  `theorem5_safeSquares_aStar` with a verified `.success` result.
-/

public section

namespace Papers.arxiv_2304_06499

open Real
open scoped RealInnerProductSpace Papers.arxiv_2304_06499

/-! ### 1. Planar Point Constructor and Still-Air Cessna 172S ALO Manifold Bounds -/

/-- Planar point `(x, y) ∈ ℝ²` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

/-- Definitional unfolding of `planarPt`. -/
theorem planarPt_def (x y : ℝ) :
    planarPt x y = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] := by rfl

/-- First coordinate of `planarPt x y`. -/
@[simp] theorem planarPt_zero (x y : ℝ) : planarPt x y 0 = x := by rw [planarPt_def]; rfl

/-- Second coordinate of `planarPt x y`. -/
@[simp] theorem planarPt_one (x y : ℝ) : planarPt x y 1 = y := by rw [planarPt_def]; rfl

private lemma norm_planarPt_sub (x₁ y₁ x₂ y₂ : ℝ) :
    ‖planarPt x₁ y₁ - planarPt x₂ y₂‖ = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, planarPt_zero, planarPt_one,
    Real.norm_eq_abs, sq_abs]

private lemma norm_planarPt (x y : ℝ) : ‖planarPt x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, planarPt_zero, planarPt_one, Real.norm_eq_abs, sq_abs]

private lemma norm_eq_sqrt_coords (P Q : EuclideanSpace ℝ (Fin 2)) :
    ‖P - Q‖ = Real.sqrt ((P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Zero wind lies strictly inside the Cessna 172S airspeed envelope `‖0‖ < V_{max}`. -/
theorem cessna172_zero_wind_lt :
    ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < cessna172Params.V_max := by
  rw [norm_zero, cessna172Params_V_max]; norm_num

/-- Still-air optimal glide slope constant for the Cessna 172S (`W = 0`). -/
noncomputable def cessna172ZeroWindSlope : ℝ :=
  cessna172Params.glideSlope 0 0 (cessna172Params.vOpt 0 0)

/-- Definitional unfolding of `cessna172ZeroWindSlope`. -/
theorem cessna172ZeroWindSlope_def :
    cessna172ZeroWindSlope = cessna172Params.glideSlope 0 0 (cessna172Params.vOpt 0 0) := by rfl

/-- In still air (`W = 0`), the Cessna 172S ALO manifold is isotropic and linear in `‖dp‖`. -/
theorem cessna172_aloManifold_zero_eq (dp : EuclideanSpace ℝ (Fin 2)) :
    cessna172Params.aloManifold 0 dp = cessna172ZeroWindSlope * ‖dp‖ := by
  rw [AircraftParams.aloManifold_def, cessna172ZeroWindSlope_def]
  have hpar : inPlaneWind 0 (groundHeading dp) = 0 := by rw [inPlaneWind_def]; simp
  have hperp : crosswind 0 (groundHeading dp) = 0 := by rw [crosswind_def]; simp
  rw [hpar, hperp, mul_comm]

/-- Positivity of the Cessna 172S still-air optimal glide slope. -/
theorem cessna172ZeroWindSlope_pos : 0 < cessna172ZeroWindSlope := by
  rw [cessna172ZeroWindSlope_def]
  have hVb : minFeasibleSpeed 0 0 < cessna172Params.V_max := by
    rw [minFeasibleSpeed_def, cessna172Params_V_max]; norm_num
  exact cessna172Params.glideSlope_pos (cessna172Params.vOpt_gt_minFeasibleSpeed hVb)

/-- Upper bound `cessna172ZeroWindSlope ≤ 1` (in fact `< 0.2`) from evaluating `glideSlope` at
`V_{max} = 65 m/s`. -/
theorem cessna172ZeroWindSlope_le_one : cessna172ZeroWindSlope ≤ 1 := by
  rw [cessna172ZeroWindSlope_def]
  have hVb : minFeasibleSpeed 0 0 < cessna172Params.V_max := by
    rw [minFeasibleSpeed_def, cessna172Params_V_max]; norm_num
  have hle := cessna172Params.glideSlope_vOpt_le cessna172Params.vStall_one_le_vMax le_rfl hVb
  have hgs : cessna172Params.glideSlope 0 0 cessna172Params.V_max ≤ 1 := by
    rw [AircraftParams.glideSlope_def, groundSpeed_def,
      cessna172Params.sinkRate_eq_basicSinkRate (ne_of_gt cessna172Params.hV_max) 0,
      loadFactor_def, Real.cos_zero, cessna172Params_ρ, cessna172Params_S, cessna172Params_C_D0,
      cessna172Params_K, cessna172Params_m, cessna172Params_g, cessna172Params_V_max]
    have hsq : Real.sqrt ((65 : ℝ) ^ 2 - 0 ^ 2) = 65 := by
      rw [show (65 : ℝ) ^ 2 - 0 ^ 2 = 65 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  exact le_trans hle hgs

/-- Still-air upper bound on the Cessna 172S ALO manifold: `M(dp) ≤ ‖dp‖` for all `dp ∈ ℝ²`. -/
theorem cessna172_aloManifold_zero_wind_le (dp : EuclideanSpace ℝ (Fin 2)) :
    cessna172Params.aloManifold 0 dp ≤ ‖dp‖ := by
  rw [cessna172_aloManifold_zero_eq]
  nlinarith [cessna172ZeroWindSlope_le_one, norm_nonneg dp]

/-! ### 2. Concrete Rectangular Mountain Scenario (`rectMountainDTM`) -/

/-- Starting horizontal point `P_A = (0, 0)` of the rectangular-mountain obstacle witness. -/
noncomputable def rectPA : EuclideanSpace ℝ (Fin 2) := planarPt 0 0

/-- Definitional unfolding of `rectPA`. -/
theorem rectPA_def : rectPA = planarPt 0 0 := by rfl

/-- Landing horizontal point `P_B = (300, 0)` of the rectangular-mountain obstacle witness. -/
noncomputable def rectPB : EuclideanSpace ℝ (Fin 2) := planarPt 300 0

/-- Definitional unfolding of `rectPB`. -/
theorem rectPB_def : rectPB = planarPt 300 0 := by rfl

/-- Open rectangular obstacle footprint `(100, 200) × (-50, 50)`. -/
def openRect : Set (EuclideanSpace ℝ (Fin 2)) :=
  {P : EuclideanSpace ℝ (Fin 2) | 100 < P 0 ∧ P 0 < 200 ∧ -50 < P 1 ∧ P 1 < 50}

/-- Definitional unfolding of `openRect`. -/
theorem openRect_def :
    openRect = {P : EuclideanSpace ℝ (Fin 2) | 100 < P 0 ∧ P 0 < 200 ∧ -50 < P 1 ∧ P 1 < 50} := by
  rfl

/-- Concrete DTM with a 3,000 m rectangular mountain over `openRect` rising above a gently
sloping valley floor `-10000 - 10 * ‖P‖`. -/
noncomputable def rectMountainDTM (P : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  @ite _ (100 < P 0 ∧ P 0 < 200 ∧ -50 < P 1 ∧ P 1 < 50) (Classical.propDecidable _)
    3000 (-10000 - 10 * ‖P‖)

/-- Definitional unfolding of `rectMountainDTM`. -/
theorem rectMountainDTM_def (P : EuclideanSpace ℝ (Fin 2)) :
    rectMountainDTM P =
      @ite _ (100 < P 0 ∧ P 0 < 200 ∧ -50 < P 1 ∧ P 1 < 50) (Classical.propDecidable _)
        3000 (-10000 - 10 * ‖P‖) := by rfl

/-- The four corner vertices of the rectangular mountain obstacle `[100, 200] × [-50, 50]`. -/
noncomputable def rectCorners : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
  {planarPt 100 (-50), planarPt 100 50, planarPt 200 (-50), planarPt 200 50}

/-- Definitional unfolding of `rectCorners`. -/
theorem rectCorners_def :
    rectCorners =
      (let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
       {planarPt 100 (-50), planarPt 100 50, planarPt 200 (-50), planarPt 200 50}) := by rfl

/-- Finite horizontal support set `{P_A, P_B} ∪ rectCorners` for the rectangular-mountain test. -/
noncomputable def rectSupport : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
  insert rectPA (insert rectPB rectCorners)

/-- Definitional unfolding of `rectSupport`. -/
theorem rectSupport_def :
    rectSupport =
      (let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
       insert rectPA (insert rectPB rectCorners)) := by rfl

private lemma norm_le_of_mem_rectSupport {P : EuclideanSpace ℝ (Fin 2)} (hP : P ∈ rectSupport) :
    ‖P‖ ≤ 300 := by
  rw [rectSupport_def, rectCorners_def] at hP
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [rectPA_def, norm_planarPt]; norm_num
  · rw [rectPB_def, norm_planarPt]
    rw [show (300 : ℝ) ^ 2 + 0 ^ 2 = 300 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  · rw [norm_planarPt]; exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  · rw [norm_planarPt]; exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  · rw [norm_planarPt]; exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  · rw [norm_planarPt]; exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)

/-- For every support point `P ∈ rectSupport` and cumulative altitude loss `d ∈ [0, 500]`, the
Cessna 172S local free space over `rectMountainDTM` equals `openRectᶜ`. -/
theorem rectMountain_freeSpace_eq :
    ∀ P ∈ rectSupport, ∀ d ∈ Set.Icc (0 : ℝ) 500,
      cessna172Params.freeSpace 0 rectMountainDTM P (-2000 + d) = openRectᶜ := by
  intro P hP d hd
  have hPnorm : ‖P‖ ≤ 300 := norm_le_of_mem_rectSupport hP
  ext Q
  rw [AircraftParams.mem_freeSpace_iff, AircraftParams.localObstacleFn_def,
    rectMountainDTM_def, Set.mem_compl_iff, openRect_def, Set.mem_ofPred_eq]
  split_ifs with hQ
  · constructor
    · intro hle; exfalso
      have hM0 := cessna172Params.aloManifold_nonneg cessna172_zero_wind_lt (Q - P)
      linarith [hd.1]
    · intro hnot; exact (hnot hQ).elim
  · constructor
    · intro _; exact hQ
    · intro _
      have hMle : cessna172Params.aloManifold 0 (Q - P) ≤ ‖Q‖ + ‖P‖ :=
        le_trans (cessna172_aloManifold_zero_wind_le (Q - P)) (norm_sub_le Q P)
      linarith [hd.2, norm_nonneg Q]

/-- The rectangular mountain blocks the straight line from `P_A = (0, 0)` to `P_B = (300, 0)`. -/
theorem not_directlyReachable_rectMountain : ¬ DirectlyReachable openRectᶜ rectPA rectPB := by
  intro hreach
  rw [directlyReachable_def] at hreach
  have hmid := hreach (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [Set.mem_compl_iff, openRect_def, Set.mem_ofPred_eq] at hmid
  apply hmid
  rw [convexCombFrom_def, rectPA_def, rectPB_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_zero, planarPt_one]
  norm_num

/-! ### 3. Polygonal Regularity & FTP Containment via a `2 × 2` Safe-Squares Realization -/

private noncomputable def rectCellDTM : DiscreteDTM where
  M := 2
  N := 2
  hM := by omega
  hN := by omega
  origin := planarPt 100 (-50)
  ΔX := 100
  ΔY := 100
  hΔX := by norm_num
  hΔY := by norm_num
  dtm := fun _ _ => 3000

private def rectCellL : Fin rectCellDTM.M → Fin rectCellDTM.N → ℝ := fun _ _ => -1

private lemma rectCell_safeSquaresFree_eq :
    rectCellDTM.safeSquaresFree rectCellL = openRectᶜ := by
  let c0 : rectCellDTM.Cell := ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), ⟨by decide, by decide⟩⟩
  have hunique : ∀ c : rectCellDTM.Cell, c = c0 := fun c => by
    apply Subtype.ext; apply Prod.ext
    · apply Fin.ext; have h := c.2.1; change c.1.1.1 + 1 < 2 at h; change c.1.1.1 = 0; omega
    · apply Fin.ext; have h := c.2.2; change c.1.2.1 + 1 < 2 at h; change c.1.2.1 = 0; omega
  have hunsafe : ¬ rectCellDTM.IsSafeCell rectCellL c0 := by
    rw [DiscreteDTM.isSafeCell_def]; intro h
    have h0 := h.1; dsimp only [rectCellL] at h0; linarith
  have hunion : rectCellDTM.unsafeUnion rectCellL = rectCellDTM.cellSquare c0 := by
    ext P; rw [DiscreteDTM.mem_unsafeUnion_iff]
    constructor
    · rintro ⟨c, _, hPc⟩; rwa [hunique c] at hPc
    · intro hP; exact ⟨c0, hunsafe, hP⟩
  rw [DiscreteDTM.safeSquaresFree_def, DiscreteDTM.safeSquaresObst_def, hunion,
    DiscreteDTM.interior_cellSquare]
  congr 1; ext P
  rw [openRect_def]; simp only [Set.mem_ofPred_eq]
  change (planarPt 100 (-50) 0 + ((0 : ℕ) : ℝ) * 100 < P 0 ∧
      P 0 < planarPt 100 (-50) 0 + (((0 : ℕ) : ℝ) + 1) * 100 ∧
      planarPt 100 (-50) 1 + ((0 : ℕ) : ℝ) * 100 < P 1 ∧
      P 1 < planarPt 100 (-50) 1 + (((0 : ℕ) : ℝ) + 1) * 100) ↔ _
  simp only [planarPt_zero, planarPt_one, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma rectCell_noCheckerboardPinch : rectCellDTM.NoCheckerboardPinch rectCellL := by
  rw [DiscreteDTM.noCheckerboardPinch_def]
  intro m n
  have hcell_eq : ∀ i j : ℤ, rectCellDTM.cellIsUnsafe rectCellL i j → i = 0 ∧ j = 0 := by
    intro i j h; rw [DiscreteDTM.cellIsUnsafe_def] at h
    obtain ⟨c, hi, hj, _⟩ := h
    have h1 : c.1.1.1 + 1 < 2 := c.2.1
    have h2 : c.1.2.1 + 1 < 2 := c.2.2
    omega
  constructor
  · rintro ⟨h1, h2, _, _⟩
    have := hcell_eq _ _ h1; have := hcell_eq _ _ h2; omega
  · rintro ⟨h1, h2, _, _⟩
    have := hcell_eq _ _ h1; have := hcell_eq _ _ h2; omega

/-- The exterior `openRectᶜ` of the rectangular mountain satisfies `IsNonPinchedPolygonal`. -/
theorem isNonPinchedPolygonal_openRectCompl : IsNonPinchedPolygonal openRectᶜ := by
  rw [← rectCell_safeSquaresFree_eq]
  exact rectCellDTM.safeSquares_isNonPinchedPolygonal rectCellL rectCell_noCheckerboardPinch

/-- Every standard FTP of `openRectᶜ` from any point lies in `rectCorners ⊆ rectSupport`. -/
theorem standardFTP_openRectCompl_subset :
    ∀ P ∈ rectSupport, ∀ Q, IsStandardFTP openRectᶜ P Q → Q ∈ rectSupport := by
  intro P _ Q hFTP
  rw [← rectCell_safeSquaresFree_eq] at hFTP
  have hgrid : Q ∈ rectCellDTM.gridPointsFinset :=
    rectCellDTM.safeSquares_ftp_subset_grid rectCellL P Q hFTP
  rw [DiscreteDTM.mem_gridPointsFinset_iff] at hgrid
  obtain ⟨m, n, rfl⟩ := hgrid
  rw [rectSupport_def, rectCorners_def]
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hpt : rectCellDTM.gridPoint m n =
      planarPt (100 + (m.1 : ℝ) * 100) (-50 + (n.1 : ℝ) * 100) := by
    ext k; fin_cases k
    · change rectCellDTM.gridPoint m n 0 = _; rw [DiscreteDTM.gridPoint_zero]; rfl
    · change rectCellDTM.gridPoint m n 1 = _; rw [DiscreteDTM.gridPoint_one]; rfl
  rw [hpt]
  have hm2 : m.1 < 2 := m.2
  have hn2 : n.1 < 2 := n.2
  rcases (by omega : m.1 = 0 ∨ m.1 = 1) with hm | hm <;>
  rcases (by omega : n.1 = 0 ∨ n.1 = 1) with hn | hn <;> rw [hm, hn]
  · right; right; left; norm_num
  · right; right; right; left; norm_num
  · right; right; right; right; left; norm_num
  · right; right; right; right; right; norm_num

/-! ### 4. Explicit 3-Segment Optimal Bypass Trajectory and Proof of `IsALOTrajectory` -/

private lemma directlyReachable_openRectCompl_seg1 :
    DirectlyReachable openRectᶜ rectPA (planarPt 100 50) := by
  rw [directlyReachable_def]; intro t ht
  rw [Set.mem_compl_iff, openRect_def, Set.mem_ofPred_eq, convexCombFrom_def, rectPA_def]
  intro h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_zero] at h
  linarith [h.1, ht.2]

private lemma directlyReachable_openRectCompl_seg2 :
    DirectlyReachable openRectᶜ (planarPt 100 50) (planarPt 200 50) := by
  rw [directlyReachable_def]; intro t _
  rw [Set.mem_compl_iff, openRect_def, Set.mem_ofPred_eq, convexCombFrom_def]
  intro h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_one] at h
  linarith [h.2.2.2]

private lemma directlyReachable_openRectCompl_seg3 :
    DirectlyReachable openRectᶜ (planarPt 200 50) rectPB := by
  rw [directlyReachable_def]; intro t ht
  rw [Set.mem_compl_iff, openRect_def, Set.mem_ofPred_eq, convexCombFrom_def, rectPB_def]
  intro h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_zero] at h
  linarith [h.2.1, ht.1]

private lemma mem_rectSupport_corners :
    rectPA ∈ rectSupport ∧ rectPB ∈ rectSupport ∧
    planarPt 100 50 ∈ rectSupport ∧ planarPt 200 50 ∈ rectSupport := by
  rw [rectSupport_def, rectCorners_def]
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
  simp

private lemma bypass_total_cost_le :
    cessna172Params.aloManifold 0 (planarPt 100 50 - rectPA) +
    cessna172Params.aloManifold 0 (planarPt 200 50 - planarPt 100 50) +
    cessna172Params.aloManifold 0 (rectPB - planarPt 200 50) ≤ 500 := by
  have h1 : ‖planarPt 100 50 - rectPA‖ ≤ 120 := by
    rw [rectPA_def, norm_planarPt_sub]; exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h2 : ‖planarPt 200 50 - planarPt 100 50‖ ≤ 100 := by
    rw [norm_planarPt_sub]; exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h3 : ‖rectPB - planarPt 200 50‖ ≤ 120 := by
    rw [rectPB_def, norm_planarPt_sub]; exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  linarith [cessna172_aloManifold_zero_wind_le (planarPt 100 50 - rectPA),
    cessna172_aloManifold_zero_wind_le (planarPt 200 50 - planarPt 100 50),
    cessna172_aloManifold_zero_wind_le (rectPB - planarPt 200 50)]

/-- Concrete 3-segment piecewise straight bypass trajectory `P_A → (100, 50) → (200, 50) → P_B`
around the rectangular mountain `rectMountainDTM`. -/
noncomputable def rectBypassTrajectory :
    FeasibleTrajectory cessna172Params 0 rectMountainDTM rectPA (-2000) rectPB := by
  have hmem := mem_rectSupport_corners
  have hM1_nn :=
    cessna172Params.aloManifold_nonneg cessna172_zero_wind_lt (planarPt 100 50 - rectPA)
  have hM2_nn :=
    cessna172Params.aloManifold_nonneg cessna172_zero_wind_lt (planarPt 200 50 - planarPt 100 50)
  have hM3_nn :=
    cessna172Params.aloManifold_nonneg cessna172_zero_wind_lt (rectPB - planarPt 200 50)
  have htot := bypass_total_cost_le
  have hreach1 : DirectlyReachable
      (cessna172Params.freeSpace 0 rectMountainDTM rectPA (-2000)) rectPA (planarPt 100 50) := by
    have heq := rectMountain_freeSpace_eq rectPA hmem.1 0 ⟨le_rfl, by norm_num⟩
    rw [add_zero] at heq; rw [heq]; exact directlyReachable_openRectCompl_seg1
  let γ₁ := straightFeasibleTrajectory cessna172_zero_wind_lt hreach1
  have hc1 : γ₁.cost = cessna172Params.aloManifold 0 (planarPt 100 50 - rectPA) :=
    straightFeasibleTrajectory_cost cessna172_zero_wind_lt hreach1
  have hreach2 : DirectlyReachable
      (cessna172Params.freeSpace 0 rectMountainDTM (planarPt 100 50) (-2000 + γ₁.cost))
      (planarPt 100 50) (planarPt 200 50) := by
    rw [rectMountain_freeSpace_eq (planarPt 100 50) hmem.2.2.1 γ₁.cost ⟨by linarith, by linarith⟩]
    exact directlyReachable_openRectCompl_seg2
  let γ₂ := straightFeasibleTrajectory cessna172_zero_wind_lt hreach2
  have hc2 : γ₂.cost = cessna172Params.aloManifold 0 (planarPt 200 50 - planarPt 100 50) :=
    straightFeasibleTrajectory_cost cessna172_zero_wind_lt hreach2
  let γ₁₂ := γ₁.append γ₂
  have hc12 : γ₁₂.cost = cessna172Params.aloManifold 0 (planarPt 100 50 - rectPA) +
      cessna172Params.aloManifold 0 (planarPt 200 50 - planarPt 100 50) := by
    rw [FeasibleTrajectory.append_cost, hc2, hc1]
  have hreach3 : DirectlyReachable
      (cessna172Params.freeSpace 0 rectMountainDTM (planarPt 200 50) (-2000 + γ₁₂.cost))
      (planarPt 200 50) rectPB := by
    rw [rectMountain_freeSpace_eq (planarPt 200 50) hmem.2.2.2 γ₁₂.cost ⟨by linarith, by linarith⟩]
    exact directlyReachable_openRectCompl_seg3
  exact γ₁₂.append (straightFeasibleTrajectory cessna172_zero_wind_lt hreach3)

/-- Exact altitude-loss cost of `rectBypassTrajectory`. -/
theorem rectBypassTrajectory_cost :
    rectBypassTrajectory.cost =
      cessna172ZeroWindSlope * (Real.sqrt 12500 + 100 + Real.sqrt 12500) := by
  dsimp only [rectBypassTrajectory]
  simp only [FeasibleTrajectory.append_cost, straightFeasibleTrajectory_cost,
    cessna172_aloManifold_zero_eq]
  have h1 : ‖planarPt 100 50 - rectPA‖ = Real.sqrt 12500 := by
    rw [rectPA_def, norm_planarPt_sub]; norm_num
  have h2 : ‖planarPt 200 50 - planarPt 100 50‖ = 100 := by
    rw [norm_planarPt_sub, show (200 - 100 : ℝ) ^ 2 + (50 - 50) ^ 2 = 100 ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have h3 : ‖rectPB - planarPt 200 50‖ = Real.sqrt 12500 := by
    rw [rectPB_def, norm_planarPt_sub]; norm_num
  rw [h1, h2, h3]; ring

/-- Existence of a concrete feasible glide trajectory around `rectMountainDTM` with cost `≤ 500`. -/
theorem exists_feasible_around_rectMountain :
    ∃ γ : FeasibleTrajectory cessna172Params 0 rectMountainDTM rectPA (-2000) rectPB,
      γ.cost ≤ 500 := by
  refine ⟨rectBypassTrajectory, ?_⟩
  rw [rectBypassTrajectory_cost]
  have hsq : Real.sqrt 12500 ≤ 120 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  nlinarith [cessna172ZeroWindSlope_pos, cessna172ZeroWindSlope_le_one, Real.sqrt_nonneg 12500]

/-- `rectBypassTrajectory` is globally Altitude-Loss Optimal (`IsALOTrajectory`) over all
continuous obstacle-avoiding trajectories around `rectMountainDTM`. -/
theorem rectBypassTrajectory_isALO : IsALOTrajectory rectBypassTrajectory := by
  rw [isALOTrajectory_def]; intro γ'
  have hcont : ContinuousOn γ'.pos (Set.Icc 0 γ'.t_f) := γ'.toFreeSpaceTrajectory.continuousOn_pos
  have hcont0 : ContinuousOn (fun t => γ'.pos t 0) (Set.Icc 0 γ'.t_f) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp_continuousOn hcont
  have hcont1 : ContinuousOn (fun t => γ'.pos t 1) (Set.Icc 0 γ'.t_f) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp_continuousOn hcont
  have hx0 : γ'.pos 0 0 = 0 := by rw [γ'.pos_zero, rectPA_def, planarPt_zero]
  have hxf : γ'.pos γ'.t_f 0 = 300 := by rw [γ'.hpos_end, rectPB_def, planarPt_zero]
  let S₂ : Set ℝ := {t ∈ Set.Icc 0 γ'.t_f | 200 ≤ γ'.pos t 0}
  have hS₂_ne : S₂.Nonempty := ⟨γ'.t_f, ⟨γ'.ht_f, le_rfl⟩, by linarith⟩
  have hS₂_bdd : BddBelow S₂ := ⟨0, fun t ht => ht.1.1⟩
  set t₂ := sInf S₂
  have ht₂_mem : t₂ ∈ S₂ := by
    have hsub : ContinuousOn (fun t => (200 : ℝ) - γ'.pos t 0) (Set.Icc 0 γ'.t_f) :=
      continuousOn_const.sub hcont0
    have hEq : S₂ = Set.Icc 0 γ'.t_f ∩ (fun t => (200 : ℝ) - γ'.pos t 0) ⁻¹' Set.Iic 0 := by
      ext t; simp only [S₂, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
        sub_nonpos]
    have hclosed : IsClosed S₂ := hEq ▸ hsub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    exact hclosed.csInf_mem hS₂_ne hS₂_bdd
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂_mem.1.1 fun h => by
    have := ht₂_mem.2; rw [← h, hx0] at this; linarith
  have ht₂_lt : ∀ t ∈ Set.Ico 0 t₂, γ'.pos t 0 < 200 := fun t ht => by
    by_contra hge; push Not at hge
    have hle : t₂ ≤ t := csInf_le hS₂_bdd ⟨⟨ht.1, le_trans (le_of_lt ht.2) ht₂_mem.1.2⟩, hge⟩
    linarith [ht.2]
  have ht₂_x : γ'.pos t₂ 0 = 200 := by
    apply le_antisymm _ ht₂_mem.2
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hcont0 t₂ ht₂_mem.1 (Ioi_mem_nhds hgt))
    set s := max 0 (t₂ - δ / 2)
    have hs_lt : s < t₂ := max_lt ht₂_pos (by linarith)
    have hs_Icc : s ∈ Set.Icc 0 γ'.t_f := ⟨le_max_left _ _, le_trans (le_of_lt hs_lt) ht₂_mem.1.2⟩
    have hs_ball : s ∈ Metric.ball t₂ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
      linarith [le_max_right (0 : ℝ) (t₂ - δ / 2)]
    have h200 : (200 : ℝ) < γ'.pos s 0 := hball ⟨hs_ball, hs_Icc⟩
    linarith [ht₂_lt s ⟨le_max_left _ _, hs_lt⟩]
  let S₁ : Set ℝ := {t ∈ Set.Icc 0 t₂ | γ'.pos t 0 ≤ 100}
  have hS₁_ne : S₁.Nonempty := ⟨0, ⟨le_rfl, le_of_lt ht₂_pos⟩, by linarith⟩
  have hS₁_bdd : BddAbove S₁ := ⟨t₂, fun t ht => ht.1.2⟩
  set t₁ := sSup S₁
  have ht₁_mem : t₁ ∈ S₁ := by
    have hcont0' := hcont0.mono (Set.Icc_subset_Icc_right ht₂_mem.1.2)
    have hclosed : IsClosed S₁ := hcont0'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    exact hclosed.csSup_mem hS₁_ne hS₁_bdd
  have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₁_mem.1.2 fun h => by
    have := ht₁_mem.2; rw [h, ht₂_x] at this; linarith
  have ht₁_gt : ∀ t ∈ Set.Ioc t₁ t₂, 100 < γ'.pos t 0 := fun t ht => by
    by_contra hle; push Not at hle
    have hge : t ≤ t₁ := le_csSup hS₁_bdd ⟨⟨le_trans ht₁_mem.1.1 (le_of_lt ht.1), ht.2⟩, hle⟩
    linarith [ht.1]
  have ht₁_x : γ'.pos t₁ 0 = 100 := by
    apply le_antisymm ht₁_mem.2
    by_contra hlt; push Not at hlt
    have ht₁_Icc : t₁ ∈ Set.Icc 0 γ'.t_f := ⟨ht₁_mem.1.1, le_trans ht₁_mem.1.2 ht₂_mem.1.2⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hcont0 t₁ ht₁_Icc (Iio_mem_nhds hlt))
    set s := min t₂ (t₁ + δ / 2)
    have hs_gt : t₁ < s := lt_min ht₁_lt_t₂ (by linarith)
    have hs_Icc : s ∈ Set.Icc 0 γ'.t_f :=
      ⟨le_trans ht₁_mem.1.1 (le_of_lt hs_gt), le_trans (min_le_left _ _) ht₂_mem.1.2⟩
    have hs_ball : s ∈ Metric.ball t₁ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
      linarith [min_le_right t₂ (t₁ + δ / 2)]
    have h100 : γ'.pos s 0 < 100 := hball ⟨hs_ball, hs_Icc⟩
    linarith [ht₁_gt s ⟨hs_gt, min_le_left _ _⟩]
  have hy_open : ∀ t ∈ Set.Ioo t₁ t₂, 50 ≤ |γ'.pos t 1| := fun t ht => by
    have ht_Icc : t ∈ Set.Icc 0 γ'.t_f :=
      ⟨le_trans ht₁_mem.1.1 (le_of_lt ht.1), le_trans (le_of_lt ht.2) ht₂_mem.1.2⟩
    have halt_nn : 0 ≤ γ'.altLossAt t := by
      rw [← γ'.toFreeSpaceTrajectory.prefix_cost ht_Icc]
      exact le_trans (cessna172Params.aloManifold_nonneg cessna172_zero_wind_lt _)
        (theorem1_freeSpace_lower_bound cessna172_zero_wind_lt
          (γ'.toFreeSpaceTrajectory.prefix ht_Icc))
    have hclr := γ'.hclear t ht_Icc
    have hnotRect : ¬ (100 < γ'.pos t 0 ∧ γ'.pos t 0 < 200 ∧
        -50 < γ'.pos t 1 ∧ γ'.pos t 1 < 50) := fun hrect => by
      rw [rectMountainDTM_def,
        (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h => (h hrect).elim] at hclr
      linarith
    have hx1 := ht₁_gt t ⟨ht.1, le_of_lt ht.2⟩
    have hx2 := ht₂_lt t ⟨le_trans ht₁_mem.1.1 (le_of_lt ht.1), ht.2⟩
    by_contra habs; push Not at habs
    exact hnotRect ⟨hx1, hx2, (abs_lt.mp habs).1, (abs_lt.mp habs).2⟩
  have hcont_abs : ContinuousOn (fun t => |γ'.pos t 1|) (Set.Icc 0 γ'.t_f) :=
    continuous_abs.comp_continuousOn hcont1
  have ht₁_Icc : t₁ ∈ Set.Icc 0 γ'.t_f := ⟨ht₁_mem.1.1, le_trans ht₁_mem.1.2 ht₂_mem.1.2⟩
  have hy1 : 50 ≤ |γ'.pos t₁ 1| := by
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hcont_abs t₁ ht₁_Icc (Iio_mem_nhds hlt))
    set s := t₁ + min (δ / 2) ((t₂ - t₁) / 2)
    have hpos : 0 < min (δ / 2) ((t₂ - t₁) / 2) := lt_min (by linarith) (by linarith)
    have hs_Ioo : s ∈ Set.Ioo t₁ t₂ :=
      ⟨by linarith, by linarith [min_le_right (δ / 2) ((t₂ - t₁) / 2)]⟩
    have hs_Icc : s ∈ Set.Icc 0 γ'.t_f :=
      ⟨le_trans ht₁_mem.1.1 (le_of_lt hs_Ioo.1), le_trans (le_of_lt hs_Ioo.2) ht₂_mem.1.2⟩
    have hs_ball : s ∈ Metric.ball t₁ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_Ioo.1)]
      linarith [min_le_left (δ / 2) ((t₂ - t₁) / 2)]
    have hlt50 : |γ'.pos s 1| < 50 := hball ⟨hs_ball, hs_Icc⟩
    linarith [hy_open s hs_Ioo]
  have hy2 : 50 ≤ |γ'.pos t₂ 1| := by
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhdsWithin_iff.mp (hcont_abs t₂ ht₂_mem.1 (Iio_mem_nhds hlt))
    set s := t₂ - min (δ / 2) ((t₂ - t₁) / 2)
    have hpos : 0 < min (δ / 2) ((t₂ - t₁) / 2) := lt_min (by linarith) (by linarith)
    have hs_Ioo : s ∈ Set.Ioo t₁ t₂ :=
      ⟨by linarith [min_le_right (δ / 2) ((t₂ - t₁) / 2)], by linarith⟩
    have hs_Icc : s ∈ Set.Icc 0 γ'.t_f :=
      ⟨le_trans ht₁_mem.1.1 (le_of_lt hs_Ioo.1), le_trans (le_of_lt hs_Ioo.2) ht₂_mem.1.2⟩
    have hs_ball : s ∈ Metric.ball t₂ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_Ioo.2)]
      linarith [min_le_left (δ / 2) ((t₂ - t₁) / 2)]
    have hlt50 : |γ'.pos s 1| < 50 := hball ⟨hs_ball, hs_Icc⟩
    linarith [hy_open s hs_Ioo]
  let σ₁ := γ'.toFreeSpaceTrajectory.prefix ht₁_Icc
  let σ_tail := γ'.toFreeSpaceTrajectory.suffix ht₁_Icc
  have ht21_Icc : t₂ - t₁ ∈ Set.Icc 0 σ_tail.t_f := by
    rw [FreeSpaceTrajectory.suffix_t_f]; exact ⟨by linarith, by linarith [ht₂_mem.1.2]⟩
  let σ₂ := σ_tail.prefix ht21_Icc
  let σ₃ := σ_tail.suffix ht21_Icc
  have hcost_sum : γ'.cost = σ₁.cost + σ₂.cost + σ₃.cost := by
    have h1 := FreeSpaceTrajectory.prefix_cost γ'.toFreeSpaceTrajectory ht₁_Icc
    have h2 := FreeSpaceTrajectory.suffix_cost γ'.toFreeSpaceTrajectory ht₁_Icc
    have h3 := FreeSpaceTrajectory.prefix_cost σ_tail ht21_Icc
    have h4 := FreeSpaceTrajectory.suffix_cost σ_tail ht21_Icc
    linarith
  have hpos_t2 : σ_tail.pos (t₂ - t₁) = γ'.pos t₂ := by
    dsimp only [σ_tail]
    rw [FreeSpaceTrajectory.suffix_pos, add_sub_cancel]
  have hlb1 : cessna172ZeroWindSlope * ‖γ'.pos t₁ - rectPA‖ ≤ σ₁.cost := by
    simpa [cessna172_aloManifold_zero_eq] using
      theorem1_freeSpace_lower_bound cessna172_zero_wind_lt σ₁
  have hlb2 : cessna172ZeroWindSlope * ‖γ'.pos t₂ - γ'.pos t₁‖ ≤ σ₂.cost := by
    rw [← hpos_t2]
    simpa [cessna172_aloManifold_zero_eq] using
      theorem1_freeSpace_lower_bound cessna172_zero_wind_lt σ₂
  have hlb3 : cessna172ZeroWindSlope * ‖rectPB - γ'.pos t₂‖ ≤ σ₃.cost := by
    rw [← hpos_t2]
    simpa [cessna172_aloManifold_zero_eq] using
      theorem1_freeSpace_lower_bound cessna172_zero_wind_lt σ₃
  have hPA0 : rectPA 0 = 0 := by rw [rectPA_def, planarPt_zero]
  have hPA1 : rectPA 1 = 0 := by rw [rectPA_def, planarPt_one]
  have hPB0 : rectPB 0 = 300 := by rw [rectPB_def, planarPt_zero]
  have hPB1 : rectPB 1 = 0 := by rw [rectPB_def, planarPt_one]
  have hn1 : Real.sqrt 12500 ≤ ‖γ'.pos t₁ - rectPA‖ := by
    rw [norm_eq_sqrt_coords, ht₁_x, hPA0, hPA1]
    apply Real.sqrt_le_sqrt
    have hsq : (50 : ℝ) ^ 2 ≤ (γ'.pos t₁ 1) ^ 2 := by
      rw [← sq_abs (γ'.pos t₁ 1)]; exact pow_le_pow_left₀ (by norm_num) hy1 2
    nlinarith
  have hn2 : (100 : ℝ) ≤ ‖γ'.pos t₂ - γ'.pos t₁‖ := by
    rw [norm_eq_sqrt_coords, ht₁_x, ht₂_x]
    calc (100 : ℝ) = Real.sqrt (100 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt ((200 - 100) ^ 2 + (γ'.pos t₂ 1 - γ'.pos t₁ 1) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (γ'.pos t₂ 1 - γ'.pos t₁ 1)])
  have hn3 : Real.sqrt 12500 ≤ ‖rectPB - γ'.pos t₂‖ := by
    rw [norm_eq_sqrt_coords, ht₂_x, hPB0, hPB1]
    apply Real.sqrt_le_sqrt
    have hsq : (50 : ℝ) ^ 2 ≤ (γ'.pos t₂ 1) ^ 2 := by
      rw [← sq_abs (γ'.pos t₂ 1)]; exact pow_le_pow_left₀ (by norm_num) hy2 2
    nlinarith
  rw [rectBypassTrajectory_cost]
  nlinarith [cessna172ZeroWindSlope_pos]

/-- Joint non-vacuity witness for Theorems 2, 4, and 5 on `rectMountainDTM` with Cessna 172S:
all hypotheses of `theorem2_tangentToObstacle`, `theorem4_aloTrajectoryExistence`, and
`theorem5_algoObtainsALOTrajectory` hold simultaneously with `¬ DirectlyReachable`, yielding
an initial tangent point, a directed search-graph path, and an Algorithm 1 execution recovering
a globally ALO continuous trajectory realizing the returned path. -/
theorem nonvacuity_rectMountain_theorems4_and_5 :
    ¬ DirectlyReachable
        (cessna172Params.freeSpace 0 rectMountainDTM rectPA (-2000)) rectPA rectPB ∧
    (∃ P_T, IsStandardFTP (cessna172Params.freeSpace 0 rectMountainDTM rectPA (-2000)) rectPA P_T ∧
      HasFixedHeadingSegmentTo cessna172Params 0 rectBypassTrajectory P_T) ∧
    Nonempty (Quiver.Path
      (⟨rectPA, 0⟩ : SearchVertex cessna172Params 0 rectMountainDTM (-2000) rectPB)
      ⟨rectPB, rectBypassTrajectory.cost⟩) ∧
    ∃ (N : ℕ) (path : List (SearchVertex cessna172Params 0 rectMountainDTM (-2000) rectPB)),
      aStarRun (searchAStarInstance cessna172Params 0 rectMountainDTM rectPA (-2000) rectPB
          rectSupport) N
        (aStarInit (searchAStarInstance cessna172Params 0 rectMountainDTM rectPA (-2000) rectPB
          rectSupport)) = some (.success rectBypassTrajectory.cost path) ∧
      ValidAStarPath
        (searchAStarInstance cessna172Params 0 rectMountainDTM rectPA (-2000) rectPB rectSupport)
        ⟨rectPA, 0⟩ ⟨rectPB, rectBypassTrajectory.cost⟩ path ∧
      ∃ γ_alg : FeasibleTrajectory cessna172Params 0 rectMountainDTM rectPA (-2000) rectPB,
        RealizesSearchPath path γ_alg ∧ γ_alg.cost = rectBypassTrajectory.cost ∧
        IsALOTrajectory γ_alg := by
  have hmem := mem_rectSupport_corners
  have hcost_le : rectBypassTrajectory.cost ≤ 500 := by
    rw [rectBypassTrajectory_cost]
    have hsq : Real.sqrt 12500 ≤ 120 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    nlinarith [cessna172ZeroWindSlope_pos, cessna172ZeroWindSlope_le_one, Real.sqrt_nonneg 12500]
  have hS_step : ∀ P ∈ rectSupport, ∀ d ∈ Set.Icc (0 : ℝ) rectBypassTrajectory.cost,
      ¬ DirectlyReachable (cessna172Params.freeSpace 0 rectMountainDTM P (-2000 + d)) P rectPB →
        IsNonPinchedPolygonal (cessna172Params.freeSpace 0 rectMountainDTM P (-2000 + d)) ∧
        ∀ Q, IsStandardFTP (cessna172Params.freeSpace 0 rectMountainDTM P (-2000 + d)) P Q →
          Q ∈ rectSupport := by
    intro P hP d hd _
    rw [rectMountain_freeSpace_eq P hP d ⟨hd.1, le_trans hd.2 hcost_le⟩]
    exact ⟨isNonPinchedPolygonal_openRectCompl, standardFTP_openRectCompl_subset P hP⟩
  have hfree0 : cessna172Params.freeSpace 0 rectMountainDTM rectPA (-2000) = openRectᶜ := by
    simpa [add_zero] using rectMountain_freeSpace_eq rectPA hmem.1 0 ⟨le_rfl, by norm_num⟩
  have hnot_reach : ¬ DirectlyReachable
      (cessna172Params.freeSpace 0 rectMountainDTM rectPA (-2000)) rectPA rectPB := by
    rw [hfree0]; exact not_directlyReachable_rectMountain
  have hthm2 := theorem2_tangentToObstacle cessna172_zero_wind_lt
    (by rw [hfree0]; exact isNonPinchedPolygonal_openRectCompl)
    hnot_reach rectBypassTrajectory rectBypassTrajectory_isALO
  have hthm4 := theorem4_aloTrajectoryExistence cessna172_zero_wind_lt rectBypassTrajectory
    rectBypassTrajectory_isALO rectSupport hmem.1 hmem.2.1 hS_step
  obtain ⟨N, path, hrun, hvalid, _, γ_alg, hreal, hγ_cost, hγ_ALO⟩ :=
    theorem5_algoObtainsALOTrajectory cessna172_zero_wind_lt rectBypassTrajectory
      rectBypassTrajectory_isALO hmem.1 hmem.2.1 hS_step
  exact ⟨hnot_reach, hthm2, hthm4, N, path, hrun, hvalid, γ_alg, hreal, hγ_cost, hγ_ALO⟩

private lemma directlyReachable_openRectCompl_lower :
    DirectlyReachable openRectᶜ rectPA (planarPt 100 (-50)) := by
  rw [directlyReachable_def]; intro t ht
  rw [Set.mem_compl_iff, openRect_def, Set.mem_ofPred_eq, convexCombFrom_def, rectPA_def]
  intro h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_zero] at h
  linarith [h.1, ht.2]

private lemma frontier_openRectCompl_corner_pos : planarPt 100 50 ∈ frontier openRectᶜ := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure fun h => by
    rw [openRect_def, Set.mem_ofPred_eq, planarPt_one] at h; linarith [h.2.2.2], ?_⟩
  rw [compl_compl, Metric.mem_closure_iff]; intro ε hε
  let r := min (ε / 2) 1
  have hr : 0 < r := lt_min (by linarith) zero_lt_one
  refine ⟨planarPt (100 + r / 2) (50 - r / 2), ?_, ?_⟩
  · rw [openRect_def, Set.mem_ofPred_eq, planarPt_zero, planarPt_one]
    exact ⟨by linarith, by linarith [min_le_right (ε / 2) 1],
      by linarith [min_le_right (ε / 2) 1], by linarith⟩
  · rw [dist_eq_norm, norm_planarPt_sub]
    have hlt : (100 - (100 + r / 2)) ^ 2 + (50 - (50 - r / 2)) ^ 2 < ε ^ 2 := by
      nlinarith [min_le_left (ε / 2) 1]
    exact (Real.sqrt_lt' hε).mpr hlt

private lemma frontier_openRectCompl_corner_neg :
    planarPt 100 (-50) ∈ frontier openRectᶜ := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure fun h => by
    rw [openRect_def, Set.mem_ofPred_eq, planarPt_one] at h; linarith [h.2.2.1], ?_⟩
  rw [compl_compl, Metric.mem_closure_iff]; intro ε hε
  let r := min (ε / 2) 1
  have hr : 0 < r := lt_min (by linarith) zero_lt_one
  refine ⟨planarPt (100 + r / 2) (-50 + r / 2), ?_, ?_⟩
  · rw [openRect_def, Set.mem_ofPred_eq, planarPt_zero, planarPt_one]
    exact ⟨by linarith, by linarith [min_le_right (ε / 2) 1],
      by linarith, by linarith [min_le_right (ε / 2) 1]⟩
  · rw [dist_eq_norm, norm_planarPt_sub]
    have hlt : (100 - (100 + r / 2)) ^ 2 + (-50 - (-50 + r / 2)) ^ 2 < ε ^ 2 := by
      nlinarith [min_le_left (ε / 2) 1]
    exact (Real.sqrt_lt' hε).mpr hlt

private lemma not_mem_frontier_openRectCompl_of_gt_fifty {Q : EuclideanSpace ℝ (Fin 2)}
    (hQ : 50 < Q 1 ∨ Q 1 < -50) : Q ∉ frontier openRectᶜ := by
  intro hfr
  have hsub : {R : EuclideanSpace ℝ (Fin 2) | 50 < R 1 ∨ R 1 < -50} ⊆ openRectᶜ := by
    intro R hR hrect
    rw [openRect_def, Set.mem_ofPred_eq] at hrect
    rcases hR with h | h <;> linarith [hrect.2.2.1, hrect.2.2.2]
  have hopen : IsOpen {R : EuclideanSpace ℝ (Fin 2) | 50 < R 1 ∨ R 1 < -50} :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).union
      (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1) continuous_const)
  exact hfr.2 (interior_maximal hsub hopen hQ)

private lemma directlyReachable_openRectCompl_ray_pos (t : ℝ) :
    DirectlyReachable openRectᶜ rectPA (convexCombFrom rectPA (planarPt 100 50) t) := by
  rw [directlyReachable_def]; intro s _ hmem
  rw [openRect_def, Set.mem_ofPred_eq,
    convexCombFrom_comp, convexCombFrom_def, rectPA_def] at hmem
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_zero, planarPt_one] at hmem
  by_cases hst : s * t ≤ 1
  · linarith [hmem.1]
  · push Not at hst; linarith [hmem.2.2.2]

private lemma directlyReachable_openRectCompl_ray_neg (t : ℝ) :
    DirectlyReachable openRectᶜ rectPA (convexCombFrom rectPA (planarPt 100 (-50)) t) := by
  rw [directlyReachable_def]; intro s _ hmem
  rw [openRect_def, Set.mem_ofPred_eq,
    convexCombFrom_comp, convexCombFrom_def, rectPA_def] at hmem
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_zero, planarPt_one] at hmem
  by_cases hst : s * t ≤ 1
  · linarith [hmem.1]
  · push Not at hst; linarith [hmem.2.2.1]

private lemma isStandardFTP_openRectCompl_pos :
    IsStandardFTP openRectᶜ rectPA (planarPt 100 50) := by
  rw [isStandardFTP_def]
  refine ⟨directlyReachable_openRectCompl_seg1, frontier_openRectCompl_corner_pos,
    1, zero_lt_one, fun t ht =>
      ⟨directlyReachable_openRectCompl_ray_pos t, ?_⟩⟩
  apply not_mem_frontier_openRectCompl_of_gt_fifty; left
  rw [convexCombFrom_def, rectPA_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_one]
  linarith [ht.1]

private lemma isStandardFTP_openRectCompl_neg :
    IsStandardFTP openRectᶜ rectPA (planarPt 100 (-50)) := by
  rw [isStandardFTP_def]
  refine ⟨directlyReachable_openRectCompl_lower, frontier_openRectCompl_corner_neg,
    1, zero_lt_one, fun t ht =>
      ⟨directlyReachable_openRectCompl_ray_neg t, ?_⟩⟩
  apply not_mem_frontier_openRectCompl_of_gt_fifty; right
  rw [convexCombFrom_def, rectPA_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_one]
  linarith [ht.1]

private lemma standardFTP_openRectCompl_from_rectPA_eq {Q : EuclideanSpace ℝ (Fin 2)}
    (hFTP : IsStandardFTP openRectᶜ rectPA Q) :
    Q = planarPt 100 50 ∨ Q = planarPt 100 (-50) := by
  have hmem := standardFTP_openRectCompl_subset rectPA mem_rectSupport_corners.1 Q hFTP
  rw [rectSupport_def, rectCorners_def] at hmem
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hFTP.ne_source rfl).elim
  · exact (not_directlyReachable_rectMountain hFTP.directlyReachable).elim
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exfalso
    have hreach := hFTP.directlyReachable; rw [directlyReachable_def] at hreach
    have hmid := hreach (3 / 4) ⟨by norm_num, by norm_num⟩
    rw [Set.mem_compl_iff, openRect_def, Set.mem_ofPred_eq, convexCombFrom_def, rectPA_def] at hmid
    apply hmid
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_zero, planarPt_one]
    norm_num
  · exfalso
    have hreach := hFTP.directlyReachable; rw [directlyReachable_def] at hreach
    have hmid := hreach (3 / 4) ⟨by norm_num, by norm_num⟩
    rw [Set.mem_compl_iff, openRect_def, Set.mem_ofPred_eq, convexCombFrom_def, rectPA_def] at hmid
    apply hmid
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_zero, planarPt_one]
    norm_num

private lemma isEssentialFTPPair_openRectCompl :
    IsEssentialFTPPair openRectᶜ rectPA rectPB (planarPt 100 50) (planarPt 100 (-50))
      {P | IsStandardFTP openRectᶜ rectPA P} := by
  let c0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun P => P 0
  let c1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun P => P 1
  have hc0 : Continuous c0 := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hc1 : Continuous c1 := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {P | 100 < P 0 ∧ -(P 0 / 2) < P 1 ∧ P 1 < P 0 / 2}
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | 100 ≤ q 0 ∧ -(q 0 / 2) ≤ q 1 ∧ q 1 ≤ q 0 / 2 ∧
      (200 ≤ q 0 ∨ q 1 ≤ -50 ∨ 50 ≤ q 1)}
  have hU : IsOpen U := by
    refine (isOpen_lt continuous_const hc0).inter
      ((isOpen_lt (hc0.div_const 2).neg hc1).inter (isOpen_lt hc1 (hc0.div_const 2)))
  have hK : IsClosed K := by
    refine (isClosed_le continuous_const hc0).inter
      ((isClosed_le (hc0.div_const 2).neg hc1).inter
        ((isClosed_le hc1 (hc0.div_const 2)).inter
          ((isClosed_le continuous_const hc0).union
            ((isClosed_le hc1 continuous_const).union (isClosed_le continuous_const hc1)))))
  have hsubK : U ∩ openRectᶜ ⊆ K := by
    rintro q ⟨hqU, hqF⟩
    refine ⟨le_of_lt hqU.1, le_of_lt hqU.2.1, le_of_lt hqU.2.2, ?_⟩
    by_contra hnot; push Not at hnot
    exact hqF ⟨hqU.1, hnot.1, hnot.2.1, hnot.2.2⟩
  have hbd : closure (U ∩ openRectᶜ) ∩ (openRectᶜ \ U) ⊆
      ftpBarrier openRectᶜ rectPA (planarPt 100 50) ∪
        ftpBarrier openRectᶜ rectPA (planarPt 100 (-50)) := by
    rintro q ⟨hq_cl, _, hq_notU⟩
    have hqK : q ∈ K := hK.closure_subset_iff.mpr hsubK hq_cl
    rcases eq_or_lt_of_le hqK.1 with hq100 | hqgt100
    · rcases hqK.2.2.2 with h200 | hle50 | hge50
      · linarith
      · have hq1 : q 1 = -50 := by linarith [hqK.2.1]
        right; apply subset_ftpBarrier_segment
        have hqeq : q = planarPt 100 (-50) := by
          ext k; fin_cases k <;> simp [← hq100, hq1]
        rw [hqeq]; exact right_mem_segment ℝ rectPA (planarPt 100 (-50))
      · have hq1 : q 1 = 50 := by linarith [hqK.2.2.1]
        left; apply subset_ftpBarrier_segment
        have hqeq : q = planarPt 100 50 := by
          ext k; fin_cases k <;> simp [← hq100, hq1]
        rw [hqeq]; exact right_mem_segment ℝ rectPA (planarPt 100 50)
    · have hnot_in : ¬ (-(q 0 / 2) < q 1 ∧ q 1 < q 0 / 2) := fun h => hq_notU ⟨hqgt100, h⟩
      rcases lt_or_eq_of_le hqK.2.1 with hgt_lo | heq_lo
      · have hq1 : q 1 = q 0 / 2 := by
          by_contra hne
          exact hnot_in ⟨hgt_lo, lt_of_le_of_ne hqK.2.2.1 hne⟩
        left; apply ftpExtension_subset_ftpBarrier
        rw [ftpExtension_def, Set.mem_ofPred_eq]
        refine ⟨q 0 / 100, by linarith, ?_, ?_, ?_⟩
        · ext k; fin_cases k
          · change q 0 = convexCombFrom rectPA (planarPt 100 50) (q 0 / 100) 0
            rw [convexCombFrom_def, rectPA_def]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_zero]
            ring
          · change q 1 = convexCombFrom rectPA (planarPt 100 50) (q 0 / 100) 1
            rw [convexCombFrom_def, rectPA_def, hq1]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_one]
            ring
        · have hpt : q = convexCombFrom rectPA (planarPt 100 50) (q 0 / 100) := by
            ext k; fin_cases k
            · change q 0 = convexCombFrom rectPA (planarPt 100 50) (q 0 / 100) 0
              rw [convexCombFrom_def, rectPA_def]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_zero]
              ring
            · change q 1 = convexCombFrom rectPA (planarPt 100 50) (q 0 / 100) 1
              rw [convexCombFrom_def, rectPA_def, hq1]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_one]
              ring
          rw [hpt]; exact directlyReachable_openRectCompl_ray_pos (q 0 / 100)
        · intro s hs
          apply not_mem_frontier_openRectCompl_of_gt_fifty; left
          rw [convexCombFrom_def, rectPA_def]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_one]
          linarith [hs.1]
      · right; apply ftpExtension_subset_ftpBarrier
        rw [ftpExtension_def, Set.mem_ofPred_eq]
        refine ⟨q 0 / 100, by linarith, ?_, ?_, ?_⟩
        · ext k; fin_cases k
          · change q 0 = convexCombFrom rectPA (planarPt 100 (-50)) (q 0 / 100) 0
            rw [convexCombFrom_def, rectPA_def]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_zero]
            ring
          · change q 1 = convexCombFrom rectPA (planarPt 100 (-50)) (q 0 / 100) 1
            rw [convexCombFrom_def, rectPA_def, ← heq_lo]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_one]
            ring
        · have hpt : q = convexCombFrom rectPA (planarPt 100 (-50)) (q 0 / 100) := by
            ext k; fin_cases k
            · change q 0 = convexCombFrom rectPA (planarPt 100 (-50)) (q 0 / 100) 0
              rw [convexCombFrom_def, rectPA_def]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_zero]
              ring
            · change q 1 = convexCombFrom rectPA (planarPt 100 (-50)) (q 0 / 100) 1
              rw [convexCombFrom_def, rectPA_def, ← heq_lo]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_one]
              ring
          rw [hpt]; exact directlyReachable_openRectCompl_ray_neg (q 0 / 100)
        · intro s hs
          apply not_mem_frontier_openRectCompl_of_gt_fifty; right
          rw [convexCombFrom_def, rectPA_def]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_one]
          linarith [hs.1]
  refine isEssentialFTPPair_of_open_closure_subset isStandardFTP_openRectCompl_pos
    isStandardFTP_openRectCompl_neg directlyReachable_openRectCompl_seg1
    directlyReachable_openRectCompl_lower hU hbd ⟨⟨?_, ?_, ?_⟩, ?_⟩ ?_
  · rw [rectPB_def, planarPt_zero]; norm_num
  · rw [rectPB_def, planarPt_zero, planarPt_one]; norm_num
  · rw [rectPB_def, planarPt_zero, planarPt_one]; norm_num
  · rw [Set.mem_compl_iff, openRect_def, Set.mem_ofPred_eq, rectPB_def, planarPt_zero]
    norm_num
  · intro P_k hPk h1 h2
    rcases standardFTP_openRectCompl_from_rectPA_eq hPk with rfl | rfl
    · exact (h1 rfl).elim
    · exact (h2 rfl).elim

/-- Joint non-vacuity witness for Definition 6 and Theorem 3 (`thrm:TangentCountToObstacle`) on
`rectMountainDTM` with Cessna 172S: `(100, 50)` and `(100, -50)` are distinct standard FTPs
forming an essential FTP pair enclosing `rectPB` inside the non-pinched polygonal free space
where `rectPB` is not directly reachable, `rectBypassTrajectory` is globally ALO, and every ALO
trajectory starts with a fixed-heading segment to one of these two essential FTPs. -/
theorem nonvacuity_rectMountain_theorem3 :
    let FREE := cessna172Params.freeSpace 0 rectMountainDTM rectPA (-2000)
    IsNonPinchedPolygonal FREE ∧
    ¬ DirectlyReachable FREE rectPA rectPB ∧
    IsALOTrajectory rectBypassTrajectory ∧
    planarPt 100 50 ≠ planarPt 100 (-50) ∧
    IsEssentialFTPPair FREE rectPA rectPB (planarPt 100 50) (planarPt 100 (-50))
      {P | IsStandardFTP FREE rectPA P} ∧
    ∀ γ : FeasibleTrajectory cessna172Params 0 rectMountainDTM rectPA (-2000) rectPB,
      IsALOTrajectory γ →
        HasFixedHeadingSegmentTo cessna172Params 0 γ (planarPt 100 50) ∨
        HasFixedHeadingSegmentTo cessna172Params 0 γ (planarPt 100 (-50)) := by
  have hfree0 : cessna172Params.freeSpace 0 rectMountainDTM rectPA (-2000) = openRectᶜ := by
    simpa [add_zero] using
      rectMountain_freeSpace_eq rectPA mem_rectSupport_corners.1 0 ⟨le_rfl, by norm_num⟩
  have hpoly : IsNonPinchedPolygonal (cessna172Params.freeSpace 0 rectMountainDTM rectPA (-2000)) :=
    by rw [hfree0]; exact isNonPinchedPolygonal_openRectCompl
  have hnot : ¬ DirectlyReachable
      (cessna172Params.freeSpace 0 rectMountainDTM rectPA (-2000)) rectPA rectPB := by
    rw [hfree0]; exact not_directlyReachable_rectMountain
  have hess : IsEssentialFTPPair (cessna172Params.freeSpace 0 rectMountainDTM rectPA (-2000))
      rectPA rectPB (planarPt 100 50) (planarPt 100 (-50))
      {P | IsStandardFTP (cessna172Params.freeSpace 0 rectMountainDTM rectPA (-2000)) rectPA P}
        := by
    rw [hfree0]; exact isEssentialFTPPair_openRectCompl
  have hne : planarPt 100 50 ≠ planarPt 100 (-50) := fun h => by
    have := congrArg (fun P => P 1) h; simp only [planarPt_one] at this; norm_num at this
  exact ⟨hpoly, hnot, rectBypassTrajectory_isALO, hne, hess, fun γ hALO =>
    theorem3_tangentCountToObstacle cessna172_zero_wind_lt hpoly hnot γ hALO hess⟩

/-! ### 5. Concrete `4 × 4` Discrete Safe-Squares Non-Vacuity Witness -/

/-- Concrete `4 × 4` discrete DTM with grid points `{50, 150, 250, 350} × {-100, 0, 100, 200}`
and a single 3,000 m peak at `(1, 1) = (150, 0)` generating a `2 × 2` blocking unsafe obstacle
block `[50, 250] × [-100, 100]`. -/
noncomputable def safeSquaresDemoDTM : DiscreteDTM where
  M := 4
  N := 4
  hM := by omega
  hN := by omega
  origin := planarPt 50 (-100)
  ΔX := 100
  ΔY := 100
  hΔX := by norm_num
  hΔY := by norm_num
  dtm m n := if m.1 = 1 ∧ n.1 = 1 then 3000 else -10000

private lemma safeSquaresDemo_discreteLO_sign {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hPnorm : ‖P‖ ≤ 400) (hd : d ∈ Set.Icc (0 : ℝ) 1000)
    (m : Fin safeSquaresDemoDTM.M) (n : Fin safeSquaresDemoDTM.N) :
    (m.1 = 1 ∧ n.1 = 1 →
      safeSquaresDemoDTM.discreteLO cessna172Params 0 P (-2000 + d) m n < 0) ∧
    (¬ (m.1 = 1 ∧ n.1 = 1) →
      0 ≤ safeSquaresDemoDTM.discreteLO cessna172Params 0 P (-2000 + d) m n) := by
  have hgnorm : ‖safeSquaresDemoDTM.gridPoint m n‖ ≤ 450 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [DiscreteDTM.gridPoint_zero, DiscreteDTM.gridPoint_one]
    change Real.sqrt ((planarPt 50 (-100) 0 + (m : ℝ) * 100) ^ 2 +
      (planarPt 50 (-100) 1 + (n : ℝ) * 100) ^ 2) ≤ 450
    simp only [planarPt_zero, planarPt_one]
    apply (Real.sqrt_le_left (by norm_num)).mpr
    have hm4 : m.1 < 4 := m.2
    have hn4 : n.1 < 4 := n.2
    have hm : (m : ℝ) ≤ 3 := by exact_mod_cast (by omega : m.1 ≤ 3)
    have hn : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n.1 ≤ 3)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  rw [DiscreteDTM.discreteLO_def]
  have hdtm : safeSquaresDemoDTM.dtm m n = if m.1 = 1 ∧ n.1 = 1 then 3000 else -10000 := rfl
  rw [hdtm]
  constructor
  · intro h11
    rw [ite_eq_left_iff.mpr fun h => (h h11).elim]
    linarith [cessna172Params.aloManifold_nonneg cessna172_zero_wind_lt
      (safeSquaresDemoDTM.gridPoint m n - P), hd.1]
  · intro hnot
    rw [ite_eq_right_iff.mpr fun h => (hnot h).elim]
    have hM := le_trans (cessna172_aloManifold_zero_wind_le (safeSquaresDemoDTM.gridPoint m n - P))
      (norm_sub_le (safeSquaresDemoDTM.gridPoint m n) P)
    linarith [hd.2]

private lemma safeSquaresDemo_isSafeCell_iff {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hPnorm : ‖P‖ ≤ 400) (hd : d ∈ Set.Icc (0 : ℝ) 1000) (c : safeSquaresDemoDTM.Cell) :
    ¬ safeSquaresDemoDTM.IsSafeCell
        (safeSquaresDemoDTM.discreteLO cessna172Params 0 P (-2000 + d)) c ↔
      c.1.1.1 ≤ 1 ∧ c.1.2.1 ≤ 1 := by
  have hsign := safeSquaresDemo_discreteLO_sign hPnorm hd
  rw [DiscreteDTM.isSafeCell_def]
  constructor
  · intro hnot; by_contra hgt; push Not at hgt
    apply hnot; refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hsign _ _).2 fun h => by omega
    · exact (hsign _ _).2 fun h => by dsimp only at h; omega
    · exact (hsign _ _).2 fun h => by dsimp only at h; omega
    · exact (hsign _ _).2 fun h => by dsimp only at h; omega
  · rintro ⟨hm, hn⟩ hsafe
    have hc0 := hsafe.1; have hc1 := hsafe.2.1; have hc2 := hsafe.2.2.1; have hc3 := hsafe.2.2.2
    rcases (by omega : c.1.1.1 = 0 ∨ c.1.1.1 = 1) with hm0 | hm1 <;>
    rcases (by omega : c.1.2.1 = 0 ∨ c.1.2.1 = 1) with hn0 | hn1
    · linarith [(hsign ⟨c.1.1.1 + 1, c.2.1⟩ ⟨c.1.2.1 + 1, c.2.2⟩).1
        ⟨show c.1.1.1 + 1 = 1 by omega, show c.1.2.1 + 1 = 1 by omega⟩]
    · linarith [(hsign ⟨c.1.1.1 + 1, c.2.1⟩ c.1.2).1 ⟨show c.1.1.1 + 1 = 1 by omega, hn1⟩]
    · linarith [(hsign c.1.1 ⟨c.1.2.1 + 1, c.2.2⟩).1 ⟨hm1, show c.1.2.1 + 1 = 1 by omega⟩]
    · linarith [(hsign c.1.1 c.1.2).1 ⟨hm1, hn1⟩]

private lemma safeSquaresDemo_noCheckerboardPinch {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hPnorm : ‖P‖ ≤ 400) (hd : d ∈ Set.Icc (0 : ℝ) 1000) :
    safeSquaresDemoDTM.NoCheckerboardPinch
      (safeSquaresDemoDTM.discreteLO cessna172Params 0 P (-2000 + d)) := by
  set L := safeSquaresDemoDTM.discreteLO cessna172Params 0 P (-2000 + d)
  have hcell_iff : ∀ i j : ℤ,
      safeSquaresDemoDTM.cellIsUnsafe L i j ↔ (0 ≤ i ∧ i ≤ 1 ∧ 0 ≤ j ∧ j ≤ 1) := by
    intro i j; rw [DiscreteDTM.cellIsUnsafe_def]
    constructor
    · rintro ⟨c, hi, hj, huns⟩
      obtain ⟨hm, hn⟩ := (safeSquaresDemo_isSafeCell_iff hPnorm hd c).mp huns
      omega
    · rintro ⟨hi0, hi1, hj0, hj1⟩
      have hi4 : i.toNat < safeSquaresDemoDTM.M := by change i.toNat < 4; omega
      have hj4 : j.toNat < safeSquaresDemoDTM.N := by change j.toNat < 4; omega
      have hi4' : i.toNat + 1 < safeSquaresDemoDTM.M := by change i.toNat + 1 < 4; omega
      have hj4' : j.toNat + 1 < safeSquaresDemoDTM.N := by change j.toNat + 1 < 4; omega
      refine ⟨⟨(⟨i.toNat, hi4⟩, ⟨j.toNat, hj4⟩), ⟨hi4', hj4'⟩⟩,
        show (i.toNat : ℤ) = i by omega, show (j.toNat : ℤ) = j by omega,
        (safeSquaresDemo_isSafeCell_iff hPnorm hd _).mpr
          ⟨show i.toNat ≤ 1 by omega, show j.toNat ≤ 1 by omega⟩⟩
  rw [DiscreteDTM.noCheckerboardPinch_def]; intro m n
  simp only [hcell_iff]; omega

private lemma safeSquaresDemo_freeSpace_eq {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hPnorm : ‖P‖ ≤ 400) (hd : d ∈ Set.Icc (0 : ℝ) 1000) :
    safeSquaresDemoDTM.safeSquaresFree
        (safeSquaresDemoDTM.discreteLO cessna172Params 0 P (-2000 + d)) =
      {Q : EuclideanSpace ℝ (Fin 2) | 50 < Q 0 ∧ Q 0 < 250 ∧ -100 < Q 1 ∧ Q 1 < 100}ᶜ := by
  set L := safeSquaresDemoDTM.discreteLO cessna172Params 0 P (-2000 + d)
  let Gbig : DiscreteDTM :=
    { M := 2, N := 2, hM := by omega, hN := by omega, origin := planarPt 50 (-100),
      ΔX := 200, ΔY := 200, hΔX := by norm_num, hΔY := by norm_num, dtm := fun _ _ => 3000 }
  let cbig : Gbig.Cell := ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), ⟨by decide, by decide⟩⟩
  have hunion : safeSquaresDemoDTM.unsafeUnion L = Gbig.cellSquare cbig := by
    ext Q; rw [DiscreteDTM.mem_unsafeUnion_iff, DiscreteDTM.mem_cellSquare_iff]
    constructor
    · rintro ⟨c, huns, hQc⟩
      obtain ⟨hm, hn⟩ := (safeSquaresDemo_isSafeCell_iff hPnorm hd c).mp huns
      rw [DiscreteDTM.mem_cellSquare_iff] at hQc
      have hm0 : (0 : ℝ) ≤ (c.1.1 : ℝ) := Nat.cast_nonneg _
      have hm1 : (c.1.1 : ℝ) ≤ 1 := by exact_mod_cast hm
      have hn0 : (0 : ℝ) ≤ (c.1.2 : ℝ) := Nat.cast_nonneg _
      have hn1 : (c.1.2 : ℝ) ≤ 1 := by exact_mod_cast hn
      change (planarPt 50 (-100) 0 + ((0 : ℕ) : ℝ) * 200 ≤ Q 0 ∧
        Q 0 ≤ planarPt 50 (-100) 0 + (((0 : ℕ) : ℝ) + 1) * 200 ∧
        planarPt 50 (-100) 1 + ((0 : ℕ) : ℝ) * 200 ≤ Q 1 ∧
        Q 1 ≤ planarPt 50 (-100) 1 + (((0 : ℕ) : ℝ) + 1) * 200)
      change (planarPt 50 (-100) 0 + (c.1.1 : ℝ) * 100 ≤ Q 0 ∧
        Q 0 ≤ planarPt 50 (-100) 0 + ((c.1.1 : ℝ) + 1) * 100 ∧
        planarPt 50 (-100) 1 + (c.1.2 : ℝ) * 100 ≤ Q 1 ∧
        Q 1 ≤ planarPt 50 (-100) 1 + ((c.1.2 : ℝ) + 1) * 100) at hQc
      simp only [planarPt_zero, planarPt_one, Nat.cast_zero] at hQc ⊢
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro hQ
      change (planarPt 50 (-100) 0 + ((0 : ℕ) : ℝ) * 200 ≤ Q 0 ∧
        Q 0 ≤ planarPt 50 (-100) 0 + (((0 : ℕ) : ℝ) + 1) * 200 ∧
        planarPt 50 (-100) 1 + ((0 : ℕ) : ℝ) * 200 ≤ Q 1 ∧
        Q 1 ≤ planarPt 50 (-100) 1 + (((0 : ℕ) : ℝ) + 1) * 200) at hQ
      simp only [planarPt_zero, planarPt_one, Nat.cast_zero] at hQ
      let i : ℕ := if Q 0 ≤ 150 then 0 else 1
      let j : ℕ := if Q 1 ≤ 0 then 0 else 1
      have hi1 : i ≤ 1 := by dsimp [i]; split_ifs <;> omega
      have hj1 : j ≤ 1 := by dsimp [j]; split_ifs <;> omega
      have hi4 : i < safeSquaresDemoDTM.M := by change i < 4; omega
      have hj4 : j < safeSquaresDemoDTM.N := by change j < 4; omega
      have hi4' : i + 1 < safeSquaresDemoDTM.M := by change i + 1 < 4; omega
      have hj4' : j + 1 < safeSquaresDemoDTM.N := by change j + 1 < 4; omega
      let c : safeSquaresDemoDTM.Cell := ⟨(⟨i, hi4⟩, ⟨j, hj4⟩), ⟨hi4', hj4'⟩⟩
      refine ⟨c, (safeSquaresDemo_isSafeCell_iff hPnorm hd c).mpr ⟨hi1, hj1⟩, ?_⟩
      rw [DiscreteDTM.mem_cellSquare_iff]
      change (planarPt 50 (-100) 0 + (i : ℝ) * 100 ≤ Q 0 ∧
        Q 0 ≤ planarPt 50 (-100) 0 + ((i : ℝ) + 1) * 100 ∧
        planarPt 50 (-100) 1 + (j : ℝ) * 100 ≤ Q 1 ∧
        Q 1 ≤ planarPt 50 (-100) 1 + ((j : ℝ) + 1) * 100)
      simp only [planarPt_zero, planarPt_one]; dsimp only [i, j]
      split_ifs <;>
        simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero, zero_add] <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [DiscreteDTM.safeSquaresFree_def, DiscreteDTM.safeSquaresObst_def, hunion,
    DiscreteDTM.interior_cellSquare]
  congr 1; ext Q; simp only [Set.mem_ofPred_eq]
  change (planarPt 50 (-100) 0 + ((0 : ℕ) : ℝ) * 200 < Q 0 ∧
      Q 0 < planarPt 50 (-100) 0 + (((0 : ℕ) : ℝ) + 1) * 200 ∧
      planarPt 50 (-100) 1 + ((0 : ℕ) : ℝ) * 200 < Q 1 ∧
      Q 1 < planarPt 50 (-100) 1 + (((0 : ℕ) : ℝ) + 1) * 200) ↔ _
  simp only [planarPt_zero, planarPt_one, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Non-vacuity witness for the `4 × 4` discrete safe-squares pipeline (`safeSquaresDemoDTM`)
with Cessna 172S from `P_A = (0, 0)` to `P_B = (400, 0)` at `Z_A = -2000`, `cutoff = 1000`:
proves `NoCheckerboardPinch`, `IsNonPinchedPolygonal`, blocking (`¬ DirectlyReachable`),
Proposition 2 finiteness (`proposition2_safeSquares_graph_finite`), and Theorem 5 A* termination
with an optimal `.success d path` result. -/
theorem nonvacuity_safeSquares_cessna172 :
    let P_A := planarPt 0 0
    let P_B := planarPt 400 0
    let L0 := safeSquaresDemoDTM.discreteLO cessna172Params 0 P_A (-2000)
    safeSquaresDemoDTM.NoCheckerboardPinch L0 ∧
    IsNonPinchedPolygonal (safeSquaresDemoDTM.safeSquaresFree L0) ∧
    ¬ DirectlyReachable (safeSquaresDemoDTM.safeSquaresFree L0) P_A P_B ∧
    {v : SafeSearchVertex cessna172Params 0 safeSquaresDemoDTM (-2000) P_B |
      ∃ path, ValidAStarPath
        (safeSearchAStarInstance cessna172Params 0 safeSquaresDemoDTM P_A (-2000) P_B 1000)
        ⟨P_A, 0⟩ v path}.Finite ∧
    ∃ (N : ℕ) (d : ℝ)
      (path : List (SafeSearchVertex cessna172Params 0 safeSquaresDemoDTM (-2000) P_B)),
      aStarRun
        (safeSearchAStarInstance cessna172Params 0 safeSquaresDemoDTM P_A (-2000) P_B 1000) N
        (aStarInit
          (safeSearchAStarInstance cessna172Params 0 safeSquaresDemoDTM P_A (-2000) P_B 1000)) =
        some (.success d path) ∧
      d ≤ 1000 := by
  let P_A := planarPt 0 0
  let P_B := planarPt 400 0
  let Q₁ := planarPt 50 100
  let Q₂ := planarPt 250 100
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    {Q | 50 < Q 0 ∧ Q 0 < 250 ∧ -100 < Q 1 ∧ Q 1 < 100}ᶜ
  have hPA_n : ‖P_A‖ ≤ 400 := by rw [norm_planarPt]; norm_num
  have hQ1_n : ‖Q₁‖ ≤ 400 := by
    rw [norm_planarPt]; exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hQ2_n : ‖Q₂‖ ≤ 400 := by
    rw [norm_planarPt]; exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hno : safeSquaresDemoDTM.NoCheckerboardPinch
      (safeSquaresDemoDTM.discreteLO cessna172Params 0 P_A (-2000)) := by
    simpa [add_zero] using safeSquaresDemo_noCheckerboardPinch hPA_n ⟨le_rfl, by norm_num⟩
  have hpoly : IsNonPinchedPolygonal
      (safeSquaresDemoDTM.safeSquaresFree
        (safeSquaresDemoDTM.discreteLO cessna172Params 0 P_A (-2000))) :=
    safeSquaresDemoDTM.safeSquares_isNonPinchedPolygonal _ hno
  have hfree0 : safeSquaresDemoDTM.safeSquaresFree
      (safeSquaresDemoDTM.discreteLO cessna172Params 0 P_A (-2000)) = B := by
    simpa [add_zero] using safeSquaresDemo_freeSpace_eq hPA_n ⟨le_rfl, by norm_num⟩
  have hnot_reach : ¬ DirectlyReachable
      (safeSquaresDemoDTM.safeSquaresFree
        (safeSquaresDemoDTM.discreteLO cessna172Params 0 P_A (-2000))) P_A P_B := by
    rw [hfree0, directlyReachable_def]; intro h
    have hmid := h (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, convexCombFrom_def] at hmid
    apply hmid
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, P_A, P_B, planarPt_zero, planarPt_one]
    norm_num
  have hfin := proposition2_safeSquares_graph_finite (G := safeSquaresDemoDTM)
    (P_A := P_A) (Z_A := -2000) (P_B := P_B) (cutoff := 1000) cessna172_zero_wind_lt
  have hB_fr_out : ∀ Q : EuclideanSpace ℝ (Fin 2), 100 < Q 1 ∨ 250 < Q 0 → Q ∉ frontier B := by
    intro Q hQ hfr
    have hsub : {R : EuclideanSpace ℝ (Fin 2) | 100 < R 1 ∨ 250 < R 0} ⊆ B := by
      intro R hR hB; rcases hR with h | h <;> linarith [hB.2.1, hB.2.2.2]
    have hopen : IsOpen {R : EuclideanSpace ℝ (Fin 2) | 100 < R 1 ∨ 250 < R 0} :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).union
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))
    exact hfr.2 (interior_maximal hsub hopen hQ)
  have hQ1_fr : Q₁ ∈ frontier B := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure fun h => by linarith [h.1, planarPt_zero 50 100], ?_⟩
    rw [compl_compl, Metric.mem_closure_iff]; intro ε hε
    let r := min (ε / 2) 1
    have hr : 0 < r := lt_min (by linarith) zero_lt_one
    refine ⟨planarPt (50 + r / 2) (100 - r / 2), ⟨by simp; linarith,
      by simp; linarith [min_le_right (ε / 2) 1],
      by simp; linarith [min_le_right (ε / 2) 1], by simp; linarith⟩, ?_⟩
    rw [dist_eq_norm, norm_planarPt_sub]
    have : (50 - (50 + r / 2)) ^ 2 + (100 - (100 - r / 2)) ^ 2 < ε ^ 2 := by
      nlinarith [min_le_left (ε / 2) 1]
    exact (Real.sqrt_lt' hε).mpr this
  have hQ2_fr : Q₂ ∈ frontier B := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure fun h => by linarith [h.2.1, planarPt_zero 250 100], ?_⟩
    rw [compl_compl, Metric.mem_closure_iff]; intro ε hε
    let r := min (ε / 2) 1
    have hr : 0 < r := lt_min (by linarith) zero_lt_one
    refine ⟨planarPt (250 - r / 2) (100 - r / 2), ⟨by simp; linarith [min_le_right (ε / 2) 1],
      by simp; linarith, by simp; linarith [min_le_right (ε / 2) 1], by simp; linarith⟩, ?_⟩
    rw [dist_eq_norm, norm_planarPt_sub]
    have : (250 - (250 - r / 2)) ^ 2 + (100 - (100 - r / 2)) ^ 2 < ε ^ 2 := by
      nlinarith [min_le_left (ε / 2) 1]
    exact (Real.sqrt_lt' hε).mpr this
  have hQ1_ftp : IsStandardFTP B P_A Q₁ := by
    rw [isStandardFTP_def]
    refine ⟨?_, hQ1_fr, 1, zero_lt_one, fun t ht => ⟨?_, ?_⟩⟩
    · rw [directlyReachable_def]; intro s hs hB
      rw [Set.mem_ofPred_eq, convexCombFrom_def] at hB
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, P_A, Q₁, planarPt_zero] at hB
      linarith [hB.1, hs.2]
    · rw [directlyReachable_def]; intro s _ hB
      rw [Set.mem_ofPred_eq, convexCombFrom_comp, convexCombFrom_def] at hB
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, P_A, Q₁,
        planarPt_zero, planarPt_one] at hB
      by_cases hst : s * t ≤ 1
      · linarith [hB.1]
      · linarith [hB.2.2.2]
    · apply hB_fr_out; left; rw [convexCombFrom_def]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, P_A, Q₁, planarPt_one]
      linarith [ht.1]
  have hQ2_ftp : IsStandardFTP B Q₁ Q₂ := by
    rw [isStandardFTP_def]
    refine ⟨?_, hQ2_fr, 1, zero_lt_one, fun t ht => ⟨?_, ?_⟩⟩
    · rw [directlyReachable_def]; intro s _ hB
      rw [Set.mem_ofPred_eq, convexCombFrom_def] at hB
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Q₁, Q₂, planarPt_one] at hB
      linarith [hB.2.2.2]
    · rw [directlyReachable_def]; intro s _ hB
      rw [Set.mem_ofPred_eq, convexCombFrom_comp, convexCombFrom_def] at hB
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Q₁, Q₂, planarPt_one] at hB
      linarith [hB.2.2.2]
    · apply hB_fr_out; right; rw [convexCombFrom_def]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Q₁, Q₂, planarPt_zero]
      linarith [ht.1]
  have hQ1_notPB : ¬ DirectlyReachable B Q₁ P_B := by
    intro h; rw [directlyReachable_def] at h
    have hm := h (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, convexCombFrom_def] at hm
    apply hm
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Q₁, P_B, planarPt_zero, planarPt_one]
    norm_num
  have hQ2_PB : DirectlyReachable B Q₂ P_B := by
    rw [directlyReachable_def]; intro s hs hB
    rw [Set.mem_ofPred_eq, convexCombFrom_def] at hB
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Q₂, P_B, planarPt_zero] at hB
    linarith [hB.2.1, hs.1]
  set d₁ := cessna172Params.aloManifold 0 (Q₁ - P_A)
  set d₂ := d₁ + cessna172Params.aloManifold 0 (Q₂ - Q₁)
  set d₃ := d₂ + cessna172Params.aloManifold 0 (P_B - Q₂)
  have hd1_le : d₁ ≤ 120 := le_trans (cessna172_aloManifold_zero_wind_le _) (by
    rw [norm_planarPt_sub]; exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
  have hd2_le : d₂ ≤ 320 := by
    have h2 : cessna172Params.aloManifold 0 (Q₂ - Q₁) ≤ 200 :=
      le_trans (cessna172_aloManifold_zero_wind_le _) (by
        rw [norm_planarPt_sub]; exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
    linarith
  have hd3_le : d₃ ≤ 600 := by
    have h3 : cessna172Params.aloManifold 0 (P_B - Q₂) ≤ 200 :=
      le_trans (cessna172_aloManifold_zero_wind_le _) (by
        rw [norm_planarPt_sub]; exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
    linarith
  have hd1_nn : 0 ≤ d₁ := cessna172Params.aloManifold_nonneg cessna172_zero_wind_lt _
  have hd2_nn : 0 ≤ d₂ :=
    add_nonneg hd1_nn (cessna172Params.aloManifold_nonneg cessna172_zero_wind_lt _)
  let inst := safeSearchAStarInstance cessna172Params 0 safeSquaresDemoDTM P_A (-2000) P_B 1000
  have he1 : (⟨Q₁, d₁⟩ : SafeSearchVertex cessna172Params 0 safeSquaresDemoDTM (-2000) P_B) ∈
      inst.succs ⟨P_A, 0⟩ := by
    dsimp only [inst]; rw [safeSearchAStarInstance_def]; dsimp only
    rw [mem_safeSearchSuccs_iff]
    refine ⟨fun h => by have := congrArg (fun v => v 0) h; simp [P_A, P_B] at this,
      by norm_num, ?_, by simp [d₁]⟩
    rw [safeExpandSuccs_def, add_zero, hfree0,
      (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h =>
        (hnot_reach (by rwa [hfree0])).elim]
    exact hQ1_ftp
  have he2 : (⟨Q₂, d₂⟩ : SafeSearchVertex cessna172Params 0 safeSquaresDemoDTM (-2000) P_B) ∈
      inst.succs ⟨Q₁, d₁⟩ := by
    dsimp only [inst]; rw [safeSearchAStarInstance_def]; dsimp only
    rw [mem_safeSearchSuccs_iff]
    refine ⟨fun h => by have := congrArg (fun v => v 0) h; simp [Q₁, P_B] at this,
      by linarith, ?_, rfl⟩
    rw [safeExpandSuccs_def, safeSquaresDemo_freeSpace_eq hQ1_n ⟨hd1_nn, by linarith⟩,
      (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h => (hQ1_notPB h).elim]
    exact hQ2_ftp
  have he3 : (⟨P_B, d₃⟩ : SafeSearchVertex cessna172Params 0 safeSquaresDemoDTM (-2000) P_B) ∈
      inst.succs ⟨Q₂, d₂⟩ := by
    dsimp only [inst]; rw [safeSearchAStarInstance_def]; dsimp only
    rw [mem_safeSearchSuccs_iff]
    refine ⟨fun h => by have := congrArg (fun v => v 0) h; simp [Q₂, P_B] at this,
      by linarith, ?_, rfl⟩
    rw [safeExpandSuccs_def, safeSquaresDemo_freeSpace_eq hQ2_n ⟨hd2_nn, by linarith⟩,
      (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h => (h hQ2_PB).elim]
    exact Set.mem_singleton P_B
  have hpath : ValidAStarPath inst ⟨P_A, 0⟩ ⟨P_B, d₃⟩
      [⟨P_A, 0⟩, ⟨Q₁, d₁⟩, ⟨Q₂, d₂⟩, ⟨P_B, d₃⟩] :=
    ValidAStarPath.cons he1 (ValidAStarPath.cons he2 (ValidAStarPath.cons he3
      (ValidAStarPath.single _)))
  have hpath_cost : pathCost inst [⟨P_A, 0⟩, ⟨Q₁, d₁⟩, ⟨Q₂, d₂⟩, ⟨P_B, d₃⟩] = d₃ := by
    simp only [pathCost_cons_cons, pathCost_singleton, add_zero, inst, safeSearchAStarInstance_def]
    dsimp only [d₁, d₂, d₃]; ring
  obtain ⟨N, res, hrun, hspec⟩ := theorem5_safeSquares_aStar (G := safeSquaresDemoDTM)
    (P_A := P_A) (Z_A := -2000) (P_B := P_B) (cutoff := 1000) cessna172_zero_wind_lt
  cases res with
  | failure =>
    have hgt := hspec ⟨P_B, d₃⟩ _ rfl hpath
    rw [hpath_cost] at hgt; linarith
  | success d path =>
    exact ⟨hno, hpoly, hnot_reach, hfin, N, d, path, hrun, hspec.2.2.1⟩

end Papers.arxiv_2304_06499
