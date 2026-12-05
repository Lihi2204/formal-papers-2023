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

public import Papers.arxiv_2304_06499.EssentialFTPsWitnesses

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# Multi-Obstacle Theorem 3 Counterexample (`arXiv:2304.06499v1`)

Concrete multi-obstacle counterexample demonstrating why the essential-FTP reduction of Section
III.B (Definition 6 and Theorem 3, `thrm:TangentCountToObstacle`) in Segal, Bar-Gill, and Shimkin
(`arXiv:2304.06499v1`) requires a global enclosing pair rather than holding automatically across
multiple disjoint obstacles, proved under standard Lean axioms:

* **Multi-obstacle essential-pair counterexample (`twoObs_*`)**: two disjoint rectangles
  `(100, 150) × (-30, 10) ∪ (200, 220) × (5, 30)` yield a non-pinched polygonal free space
  (`twoObs_isNonPinchedPolygonal`) with exactly three standard FTPs `Q₁ = (100, -30)`,
  `Q₂ = (100, 10)`, `Q₃ = (200, 30)` from `P_A = (0, 0)` (`twoObs_standardFTPs`,
  `twoObs_standardFTP_subset`) separating `P_B = (300, 0)` (`twoObs_not_directlyReachable`), yet
  no pair `(P₁, P₂)` from `{P | IsStandardFTP twoObsFree twoObsPA P}` satisfies
  `IsEssentialFTPPair` (`twoObs_no_essential_pair`, `twoObs_no_essential_pair_standardFTPs`),
  realized by a continuous Cessna 172S DTM with a feasible bypass trajectory
  (`twoObsContDTM`, `twoObs_contDTM_freeSpace_eq`, `twoObs_contDTM_no_essential_pair`).
-/

public section

namespace Papers.arxiv_2304_06499

open Real MeasureTheory
open scoped Topology RealInnerProductSpace

/-! ### 0. Private Zero-Wind Slope & Trajectory Splitting Helpers -/

private lemma aloManifold_zero_eq (dp : EuclideanSpace ℝ (Fin 2)) :
    cessna172Params.aloManifold 0 dp = witnessZeroWindSlope * ‖dp‖ := by
  rw [AircraftParams.aloManifold_def, witnessZeroWindSlope_def]
  have h1 : inPlaneWind 0 (groundHeading dp) = 0 := by rw [inPlaneWind_def]; simp
  have h2 : crosswind 0 (groundHeading dp) = 0 := by rw [crosswind_def]; simp
  rw [h1, h2, mul_comm]

private lemma witnessZeroWindSlope_pos : 0 < witnessZeroWindSlope := by
  rw [witnessZeroWindSlope_def]
  exact cessna172Params.glideSlope_pos (cessna172Params.vOpt_gt_minFeasibleSpeed
    (by rw [minFeasibleSpeed_def, cessna172Params_V_max]; norm_num))

private lemma witnessZeroWindSlope_le_one_fifth : witnessZeroWindSlope ≤ 1 / 5 := by
  rw [witnessZeroWindSlope_def]
  have hle := cessna172Params.glideSlope_vOpt_le (W_par := 0) (W_perp := 0)
    cessna172Params.vStall_one_le_vMax le_rfl
    (by rw [minFeasibleSpeed_def, cessna172Params_V_max]; norm_num)
  have hgs : cessna172Params.glideSlope 0 0 cessna172Params.V_max ≤ 1 / 5 := by
    rw [AircraftParams.glideSlope_def, groundSpeed_def,
      cessna172Params.sinkRate_eq_basicSinkRate (ne_of_gt cessna172Params.hV_max) 0,
      loadFactor_def, Real.cos_zero, cessna172Params_ρ, cessna172Params_S, cessna172Params_C_D0,
      cessna172Params_K, cessna172Params_m, cessna172Params_g, cessna172Params_V_max,
      show (65 : ℝ) ^ 2 - 0 ^ 2 = 65 ^ 2 by ring, Real.sqrt_sq (by norm_num)]; norm_num
  exact le_trans hle hgs

private lemma witnessZeroWindSlope_le_one : witnessZeroWindSlope ≤ 1 :=
  le_trans witnessZeroWindSlope_le_one_fifth (by norm_num)

private lemma exists_gridIdx_interval {a b Δ x : ℝ} {k₀ len : ℕ} (hΔ : 0 < Δ)
    (hlen : 0 < len) (hb : b = a + (len : ℝ) * Δ) (hx1 : a ≤ x) (hx2 : x ≤ b) :
    ∃ idx : ℕ, k₀ ≤ idx ∧ idx ≤ k₀ + len - 1 ∧
      a - (k₀ : ℝ) * Δ + (idx : ℝ) * Δ ≤ x ∧
      x ≤ a - (k₀ : ℝ) * Δ + ((idx : ℝ) + 1) * Δ := by
  let f : ℕ := if x = b then len - 1 else ⌊(x - a) / Δ⌋₊
  have hf : f ≤ len - 1 ∧ (f : ℝ) * Δ ≤ x - a ∧ x - a ≤ ((f : ℝ) + 1) * Δ := by
    dsimp only [f]; split_ifs with htop
    · have hlen' : ((len - 1 : ℕ) : ℝ) = (len : ℝ) - 1 := by
        rw [Nat.cast_sub hlen, Nat.cast_one]
      refine ⟨le_rfl, ?_, ?_⟩ <;> rw [hlen'] <;> nlinarith
    · have hlt : x < b := lt_of_le_of_ne hx2 htop
      have hdiv_nn : 0 ≤ (x - a) / Δ := div_nonneg (sub_nonneg.mpr hx1) hΔ.le
      have hfl_le : (⌊(x - a) / Δ⌋₊ : ℝ) ≤ (x - a) / Δ := Nat.floor_le hdiv_nn
      have hfl_lt_r : (⌊(x - a) / Δ⌋₊ : ℝ) < len := by
        have : (x - a) / Δ < len := (div_lt_iff₀ hΔ).mpr (by linarith)
        linarith
      have hfl_lt : ⌊(x - a) / Δ⌋₊ < len := by exact_mod_cast hfl_lt_r
      have hfl_gt : (x - a) / Δ < (⌊(x - a) / Δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      exact ⟨by omega, (le_div_iff₀ hΔ).mp hfl_le, (div_lt_iff₀ hΔ).mp hfl_gt |>.le⟩
  refine ⟨k₀ + f, Nat.le_add_right _ _, by omega, ?_, ?_⟩
  · rw [Nat.cast_add, add_mul]; linarith
  · have h2 := hf.2.2; rw [add_mul] at h2; rw [Nat.cast_add, add_mul, add_mul]; linarith

private lemma interior_union_sep_boxes {x₁ x₂ y₁ y₂ x₃ x₄ y₃ y₄ sep : ℝ}
    (hx12 : x₂ < sep) (hx34 : sep < x₃) :
    interior ({Q : EuclideanSpace ℝ (Fin 2) | x₁ ≤ Q 0 ∧ Q 0 ≤ x₂ ∧ y₁ ≤ Q 1 ∧ Q 1 ≤ y₂} ∪
        {Q | x₃ ≤ Q 0 ∧ Q 0 ≤ x₄ ∧ y₃ ≤ Q 1 ∧ Q 1 ≤ y₄}) =
      {Q | x₁ < Q 0 ∧ Q 0 < x₂ ∧ y₁ < Q 1 ∧ Q 1 < y₂} ∪
      {Q | x₃ < Q 0 ∧ Q 0 < x₄ ∧ y₃ < Q 1 ∧ Q 1 < y₄} := by
  refine Set.Subset.antisymm (fun Q hQ => ?_) (by
    rw [← interior_closedBox x₁ x₂ y₁ y₂, ← interior_closedBox x₃ x₄ y₃ y₄]
    exact Set.union_subset (interior_mono Set.subset_union_left)
      (interior_mono Set.subset_union_right))
  rcases interior_subset hQ with h1 | h2
  · left; rw [← interior_closedBox x₁ x₂ y₁ y₂]
    refine interior_maximal ?_ (isOpen_interior.inter (isOpen_lt0 sep))
      ⟨hQ, by change Q 0 < sep; linarith [h1.2.1]⟩
    intro R hR
    exact (interior_subset hR.1).elim id fun r =>
      False.elim (by have : R 0 < sep := hR.2; linarith [r.1])
  · right; rw [← interior_closedBox x₃ x₄ y₃ y₄]
    refine interior_maximal ?_ (isOpen_interior.inter (isOpen_gt0 sep))
      ⟨hQ, by change sep < Q 0; linarith [h2.1]⟩
    intro R hR
    exact (interior_subset hR.1).elim (fun r =>
      False.elim (by have : sep < R 0 := hR.2; linarith [r.2.1])) id

private lemma fin2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext k; fin_cases k <;> [exact h0; exact h1]


/-- Starting horizontal point `P_A = (0, 0)` for the multi-obstacle counterexample. -/
noncomputable def twoObsPA : EuclideanSpace ℝ (Fin 2) := witnessPt 0 0

/-- Definitional unfolding of `twoObsPA`. -/
theorem twoObsPA_def : twoObsPA = witnessPt 0 0 := by rfl

/-- Target horizontal point `P_B = (300, 0)` for the multi-obstacle counterexample. -/
noncomputable def twoObsPB : EuclideanSpace ℝ (Fin 2) := witnessPt 300 0

/-- Definitional unfolding of `twoObsPB`. -/
theorem twoObsPB_def : twoObsPB = witnessPt 300 0 := by rfl

/-- First standard FTP `Q₁ = (100, -30)` in the two-obstacle counterexample. -/
noncomputable def twoObsQ1 : EuclideanSpace ℝ (Fin 2) := witnessPt 100 (-30)

/-- Second standard FTP `Q₂ = (100, 10)` in the two-obstacle counterexample. -/
noncomputable def twoObsQ2 : EuclideanSpace ℝ (Fin 2) := witnessPt 100 10

/-- Third standard FTP `Q₃ = (200, 30)` in the two-obstacle counterexample. -/
noncomputable def twoObsQ3 : EuclideanSpace ℝ (Fin 2) := witnessPt 200 30

/-- Definitional unfolding of `twoObsQ1`, `twoObsQ2`, and `twoObsQ3`. -/
theorem twoObsQ_def :
    twoObsQ1 = witnessPt 100 (-30) ∧ twoObsQ2 = witnessPt 100 10 ∧
      twoObsQ3 = witnessPt 200 30 := ⟨rfl, rfl, rfl⟩

/-- Two-obstacle union `(100, 150) × (-30, 10) ∪ (200, 220) × (5, 30)`. -/
def twoObsObst : Set (EuclideanSpace ℝ (Fin 2)) :=
  {Q | 100 < Q 0 ∧ Q 0 < 150 ∧ -30 < Q 1 ∧ Q 1 < 10} ∪
  {Q | 200 < Q 0 ∧ Q 0 < 220 ∧ 5 < Q 1 ∧ Q 1 < 30}

/-- Definitional unfolding of `twoObsObst`. -/
theorem twoObsObst_def :
    twoObsObst =
      ({Q : EuclideanSpace ℝ (Fin 2) | 100 < Q 0 ∧ Q 0 < 150 ∧ -30 < Q 1 ∧ Q 1 < 10} ∪
       {Q | 200 < Q 0 ∧ Q 0 < 220 ∧ 5 < Q 1 ∧ Q 1 < 30}) := by rfl

/-- Free space `twoObsObstᶜ` of the multi-obstacle counterexample. -/
def twoObsFree : Set (EuclideanSpace ℝ (Fin 2)) := twoObsObstᶜ

/-- Definitional unfolding of `twoObsFree`. -/
theorem twoObsFree_def : twoObsFree = twoObsObstᶜ := by rfl

private lemma twoObsObst_mem_witnessPt {x y : ℝ} :
    witnessPt x y ∈ twoObsObst ↔
      (100 < x ∧ x < 150 ∧ -30 < y ∧ y < 10) ∨ (200 < x ∧ x < 220 ∧ 5 < y ∧ y < 30) := by
  rw [twoObsObst_def]; simp only [Set.mem_union, Set.mem_ofPred_eq, witnessPt_zero, witnessPt_one]

private lemma not_mem_frontier_twoObsFree_of {Q : EuclideanSpace ℝ (Fin 2)}
    (h : Q 1 < -30 ∨ 30 < Q 1 ∨ (10 < Q 1 ∧ Q 0 < 200)) : Q ∉ frontier twoObsFree :=
  not_mem_frontier_compl_of
    ((isOpen_lt1 (-30)).union
      ((isOpen_gt1 30).union ((isOpen_gt1 10).inter (isOpen_lt0 200))))
    (fun _ hR hO => by
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq] at hR
      rw [twoObsObst_def] at hO
      rcases hR with h1 | h2 | ⟨h3, h4⟩ <;> rcases hO with hO | hO <;>
        linarith [hO.1, hO.2.1, hO.2.2.1, hO.2.2.2])
    h

/-- Target `P_B = (300, 0)` is not directly reachable from `P_A = (0, 0)` in `twoObsFree`. -/
theorem twoObs_not_directlyReachable : ¬ DirectlyReachable twoObsFree twoObsPA twoObsPB := by
  intro h; have hm := directlyReachable_apply h ⟨by norm_num, by norm_num⟩ (t := 5 / 12)
  rw [twoObsFree_def, Set.mem_compl_iff, convexCombFrom_def, twoObsPA_def, twoObsPB_def,
    linear_comb_witnessPt, twoObsObst_mem_witnessPt] at hm
  exact hm (Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)

/-- All three points `Q₁ = (100, -30)`, `Q₂ = (100, 10)`, and `Q₃ = (200, 30)` are standard
FTPs of `twoObsFree` from `P_A = (0, 0)`. -/
theorem twoObs_standardFTPs :
    IsStandardFTP twoObsFree twoObsPA twoObsQ1 ∧
    IsStandardFTP twoObsFree twoObsPA twoObsQ2 ∧
    IsStandardFTP twoObsFree twoObsPA twoObsQ3 := by
  rw [twoObsQ_def.1, twoObsQ_def.2.1, twoObsQ_def.2.2, twoObsFree_def]
  have mk : ∀ {x y dx dy : ℝ}, (x = 100 ∧ ((y = -30 ∧ dx = 1 ∧ dy = 1) ∨
      (y = 10 ∧ dx = 1 ∧ dy = -1))) ∨ (x = 200 ∧ y = 30 ∧ dx = 1 ∧ dy = -1) →
      IsStandardFTP twoObsObstᶜ twoObsPA (witnessPt x y) := fun {x y dx dy} h =>
    ray_ftp_of twoObsPA_def zero_lt_one (dx := dx) (dy := dy)
      (by rcases h with ⟨_, ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩⟩ | ⟨_, _, rfl, _⟩ <;> norm_num)
      (by rcases h with ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ | ⟨_, _, _, rfl⟩ <;> norm_num)
      (fun hm => by rw [twoObsObst_mem_witnessPt] at hm
                    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hm with hm | hm <;> linarith)
      (fun _ _ _ => twoObsObst_mem_witnessPt.mpr (by
        rcases h with ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩))
      (fun u _ _ hm => by
        rw [twoObsObst_mem_witnessPt] at hm
        rcases h with ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, rfl, _⟩ <;>
          rcases le_or_gt u 1 with _ | _ <;> rcases hm with hm | hm <;> linarith)
      (fun _ ht => not_mem_frontier_twoObsFree_of (by
        rcases h with ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, rfl, _⟩ <;>
          simp only [witnessPt_zero, witnessPt_one]
        · exact Or.inl (by linarith [ht.1])
        · exact Or.inr (Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        · exact Or.inr (Or.inl (by linarith [ht.1]))))
  exact ⟨mk (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩),
    mk (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩), mk (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩

private lemma twoObs_Q2_barrier_bd {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ ftpBarrier twoObsFree twoObsPA twoObsQ2) :
    0 ≤ q 1 ∧ q 0 = 10 * q 1 ∧ q 0 ≤ 200 := by
  have hcol := ftpBarrier_collinear_zero twoObsPA_def hq
  refine ⟨by nlinarith [hcol.1.2], by linarith [hcol.2], ?_⟩
  rw [ftpBarrier_def, Set.mem_union] at hq; rcases hq with hseg | hext
  · obtain ⟨_, ht, rfl⟩ := mem_segment_iff_convexCombFrom.mp hseg
    rw [twoObsPA_def, twoObsQ_def.2.1, convexCombFrom_zero_witnessPt, witnessPt_zero]
    linarith [ht.2]
  · rw [ftpExtension_def, Set.mem_ofPred_eq] at hext; obtain ⟨_, _, rfl, _, hfr⟩ := hext
    rw [twoObsPA_def, twoObsQ_def.2.1, convexCombFrom_zero_witnessPt, witnessPt_zero]
    by_contra hgt; push Not at hgt; apply hfr 2 ⟨by norm_num, by linarith⟩
    rw [twoObsPA_def, twoObsQ_def.2.1, convexCombFrom_zero_witnessPt, twoObsFree_def]
    simpa [show (2 : ℝ) * 100 = 200 by norm_num, show (2 : ℝ) * 10 = 20 by norm_num] using
      mem_frontier_compl_of_corner twoObsObst (x := 200) (y := 20) (dx := 1) (dy := 1)
        (by norm_num) (by norm_num)
        (fun h => by rw [twoObsObst_mem_witnessPt] at h; rcases h with h | h <;> linarith)
        (fun _ _ _ => twoObsObst_mem_witnessPt.mpr
          (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩))

private lemma twoObs_not_clopen_sdiff {P₁ P₂ B₁ B₂ : EuclideanSpace ℝ (Fin 2)}
    (h1' : P₁ = B₁ ∨ P₁ = B₂) (h2' : P₂ = B₁ ∨ P₂ = B₂) {C : Set (EuclideanSpace ℝ (Fin 2))}
    (h : ¬ IsClopen {x : ↑(twoObsFree \ (ftpBarrier twoObsFree twoObsPA B₁ ∪
      ftpBarrier twoObsFree twoObsPA B₂)) | x.1 ∈ C}) :
    ¬ IsClopen {x : ↑(twoObsFree \ (ftpBarrier twoObsFree twoObsPA P₁ ∪
      ftpBarrier twoObsFree twoObsPA P₂)) | x.1 ∈ C} := fun hcl => h <|
  hcl.preimage (f := fun x : ↑(twoObsFree \ (ftpBarrier twoObsFree twoObsPA B₁ ∪
      ftpBarrier twoObsFree twoObsPA B₂)) =>
    ⟨x.1, x.2.1, fun hx => x.2.2 (Set.union_subset
      (fun _ h' => h1'.elim (· ▸ Or.inl h') (· ▸ Or.inr h'))
      (fun _ h' => h2'.elim (· ▸ Or.inl h') (· ▸ Or.inr h')) hx)⟩)
    (Continuous.subtype_mk continuous_subtype_val _)

/-- Multi-obstacle counterexample: although `{Q₁, Q₂, Q₃}` are all standard FTPs separating
`P_A = (0, 0)` and `P_B = (300, 0)`, no pair `(P₁, P₂)` from `{Q₁, Q₂, Q₃}` satisfies
`IsEssentialFTPPair twoObsFree twoObsPA twoObsPB P₁ P₂ {twoObsQ1, twoObsQ2, twoObsQ3}`. -/
theorem twoObs_no_essential_pair :
    ¬ ∃ P₁ P₂ : EuclideanSpace ℝ (Fin 2),
      IsEssentialFTPPair twoObsFree twoObsPA twoObsPB P₁ P₂ {twoObsQ1, twoObsQ2, twoObsQ3} := by
  rintro ⟨P₁, P₂, hEss⟩
  rw [isEssentialFTPPair_def] at hEss
  obtain ⟨hP1, hP2, C, hEnc, hPB, hOther⟩ := hEss
  have hcl := (isEnclosedSector_def _ _ _ _ _).mp hEnc |>.2.2
  have hQ12 : twoObsQ1 ≠ twoObsQ2 := twoObsQ_def.1 ▸ twoObsQ_def.2.1 ▸ witnessPt_ne_of_one
    (by norm_num)
  have hQ13 : twoObsQ1 ≠ twoObsQ3 := twoObsQ_def.1 ▸ twoObsQ_def.2.2 ▸ witnessPt_ne_of_zero
    (by norm_num)
  have hQ23 : twoObsQ2 ≠ twoObsQ3 := twoObsQ_def.2.1 ▸ twoObsQ_def.2.2 ▸ witnessPt_ne_of_zero
    (by norm_num)
  by_cases h1 : twoObsQ1 = P₁ ∨ twoObsQ1 = P₂
  · by_cases h2 : twoObsQ2 = P₁ ∨ twoObsQ2 = P₂
    · have h31 : twoObsQ3 ≠ P₁ := fun h => by
        rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2' <;>
          first
          | exact hQ13 (h1'.trans h.symm)
          | exact hQ23 (h2'.trans h.symm)
          | exact hQ12 (h1'.trans h2'.symm)
      have h32 : twoObsQ3 ≠ P₂ := fun h => by
        rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2' <;>
          first
          | exact hQ13 (h1'.trans h.symm)
          | exact hQ23 (h2'.trans h.symm)
          | exact hQ12 (h1'.trans h2'.symm)
      have hp : ∀ {P}, P ∈ ({twoObsQ1, twoObsQ2, twoObsQ3} : Set _) → P ≠ twoObsQ3 →
          P = twoObsQ1 ∨ P = twoObsQ2 := fun hP _ => by rcases hP with rfl | rfl | h <;> tauto
      have hseg : ∀ {x y : ℝ}, 200 ≤ x → 0 ≤ y → (x ≤ 220 → 30 ≤ y) → (y ≤ 0 → 300 ≤ x) →
          witnessPt x y ∈ twoObsFree \ (ftpBarrier twoObsFree twoObsPA twoObsQ1 ∪
            ftpBarrier twoObsFree twoObsPA twoObsQ2) := fun hx hy h220 hy0 =>
        ⟨fun h => by rw [twoObsObst_mem_witnessPt] at h; rcases h with h | h
                     · linarith
                     · exact absurd (h220 h.2.1.le) (by linarith),
         fun h => by rcases h with h | h
                     · have := ftpBarrier_collinear_zero twoObsPA_def h
                       rw [witnessPt_zero, witnessPt_one] at this; linarith [this.1.2]
                     · have := twoObs_Q2_barrier_bd h
                       rw [witnessPt_zero, witnessPt_one] at this; linarith [h220 (by linarith)]⟩
      exact twoObs_not_clopen_sdiff (hp hP1 h31.symm) (hp hP2 h32.symm)
        (not_clopen_twoSegPath twoObsPB (witnessPt 230 35) twoObsQ3 hPB
          (hOther _ (Or.inr (Or.inr rfl)) h31 h32).1
          (fun t ht => by
            rw [twoObsPB_def, linear_comb_witnessPt]
            exact hseg (by linarith [ht.2]) (by linarith [ht.1])
              (fun _ => by linarith [ht.1, ht.2]) (fun _ => by linarith [ht.1, ht.2]))
          (fun t ht => by
            rw [twoObsQ_def.2.2, linear_comb_witnessPt]
            exact hseg (by linarith [ht.2]) (by linarith [ht.1, ht.2])
              (fun _ => by linarith [ht.1, ht.2]) (fun _ => by linarith [ht.2]))) hcl
    · push Not at h2
      have hp : ∀ {P}, P ∈ ({twoObsQ1, twoObsQ2, twoObsQ3} : Set _) → P ≠ twoObsQ2 →
          P = twoObsQ1 ∨ P = twoObsQ3 := fun hP _ => by rcases hP with rfl | h | rfl <;> tauto
      have hseg : ∀ {x y : ℝ}, 100 ≤ x → 0 ≤ y → y ≤ 12 →
          ¬ (100 < x ∧ x < 150 ∧ -30 < y ∧ y < 10) → ¬ (200 < x ∧ x < 220 ∧ 5 < y ∧ y < 30) →
          witnessPt x y ∈ twoObsFree \
            (ftpBarrier twoObsFree twoObsPA twoObsQ1 ∪ ftpBarrier twoObsFree twoObsPA twoObsQ3) :=
        fun _ _ _ _ _ => ⟨fun h => by rw [twoObsObst_mem_witnessPt] at h; tauto, fun h => by
          rcases h with h | h <;> have hb := (ftpBarrier_collinear_zero twoObsPA_def h).2 <;>
            rw [witnessPt_zero, witnessPt_one] at hb <;> linarith⟩
      exact twoObs_not_clopen_sdiff (hp hP1 h2.1.symm) (hp hP2 h2.2.symm)
        (not_clopen_threeSegPath twoObsPB (witnessPt 180 0) (witnessPt 160 12) twoObsQ2 hPB
          (hOther _ (Or.inr (Or.inl rfl)) h2.1 h2.2).1
          (fun t ht => by
            rw [twoObsPB_def, linear_comb_witnessPt]
            exact hseg (by linarith [ht.2]) (by linarith) (by linarith)
              (fun h => by linarith [ht.1, ht.2]) (fun h => by linarith [ht.1, ht.2]))
          (fun t ht => by
            rw [linear_comb_witnessPt]
            exact hseg (by linarith [ht.2]) (by linarith [ht.1]) (by linarith [ht.2])
              (fun h => by linarith [ht.1, ht.2]) (fun h => by linarith [ht.1, ht.2]))
          (fun t ht => by
            rw [twoObsQ_def.2.1, linear_comb_witnessPt]
            exact hseg (by linarith [ht.2]) (by linarith [ht.2]) (by linarith [ht.1])
              (fun h => by linarith [ht.1, ht.2]) (fun h => by linarith [ht.1, ht.2]))) hcl
  · push Not at h1
    have hp : ∀ {P}, P ∈ ({twoObsQ1, twoObsQ2, twoObsQ3} : Set _) → P ≠ twoObsQ1 →
        P = twoObsQ2 ∨ P = twoObsQ3 := fun hP _ => by rcases hP with h | rfl | rfl <;> tauto
    have hseg : ∀ {x y : ℝ}, 100 ≤ x → y ≤ 0 → (x ≤ 150 → y ≤ -30) → (0 ≤ y → 200 ≤ x) →
        witnessPt x y ∈ twoObsFree \ (ftpBarrier twoObsFree twoObsPA twoObsQ2 ∪
          ftpBarrier twoObsFree twoObsPA twoObsQ3) := fun hx hy h150 hy0 =>
      ⟨fun h => by rw [twoObsObst_mem_witnessPt] at h; rcases h with h | h
                   · exact absurd (h150 h.2.1.le) (by linarith)
                   · linarith,
       fun h => by rcases h with h | h
                   · have := twoObs_Q2_barrier_bd h; rw [witnessPt_zero, witnessPt_one] at this
                     linarith
                   · have := ftpBarrier_collinear_zero twoObsPA_def h
                     rw [witnessPt_zero, witnessPt_one] at this; linarith [this.1.2]⟩
    exact twoObs_not_clopen_sdiff (hp hP1 h1.1.symm) (hp hP2 h1.2.symm)
      (not_clopen_twoSegPath twoObsPB (witnessPt 150 (-35)) twoObsQ1 hPB
        (hOther _ (Or.inl rfl) h1.1 h1.2).1
        (fun t ht => by
          rw [twoObsPB_def, linear_comb_witnessPt]
          exact hseg (by linarith [ht.2]) (by linarith [ht.1])
            (fun _ => by linarith [ht.1, ht.2]) (fun _ => by linarith [ht.1, ht.2]))
        (fun t ht => by
          rw [twoObsQ_def.1, linear_comb_witnessPt]
          exact hseg (by linarith [ht.2]) (by linarith [ht.1, ht.2])
            (fun _ => by linarith [ht.1, ht.2]) (fun _ => by linarith [ht.2]))) hcl

private noncomputable def twoObsCellDTM : DiscreteDTM where
  M := 13
  N := 13
  hM := by omega
  hN := by omega
  origin := witnessPt 100 (-30)
  ΔX := 10
  ΔY := 5
  hΔX := by norm_num
  hΔY := by norm_num
  dtm _ _ := 3000

private def twoObsCellL : Fin twoObsCellDTM.M → Fin twoObsCellDTM.N → ℝ := fun m n =>
  if (1 ≤ m.1 ∧ m.1 ≤ 4 ∧ 1 ≤ n.1 ∧ n.1 ≤ 7) ∨ (m.1 = 11 ∧ 8 ≤ n.1 ∧ n.1 ≤ 11) then -1 else 1

private lemma twoObsCell_isSafeCell_iff (c : twoObsCellDTM.Cell) :
    ¬ twoObsCellDTM.IsSafeCell twoObsCellL c ↔
      (c.1.1.1 ≤ 4 ∧ c.1.2.1 ≤ 7) ∨
        (10 ≤ c.1.1.1 ∧ c.1.1.1 ≤ 11 ∧ 7 ≤ c.1.2.1 ∧ c.1.2.1 ≤ 11) := by
  rw [DiscreteDTM.isSafeCell_def]
  have hm12 : c.1.1.1 < 12 := by have : c.1.1.1 + 1 < 13 := c.2.1; omega
  have hn12 : c.1.2.1 < 12 := by have : c.1.2.1 + 1 < 13 := c.2.2; omega
  have hneg : ∀ (m : Fin twoObsCellDTM.M) (n : Fin twoObsCellDTM.N),
      (1 ≤ m.1 ∧ m.1 ≤ 4 ∧ 1 ≤ n.1 ∧ n.1 ≤ 7) ∨
      (m.1 = 11 ∧ 8 ≤ n.1 ∧ n.1 ≤ 11) → twoObsCellL m n < 0 := fun m n h => by
    dsimp [twoObsCellL]; rw [ite_eq_left_iff.mpr fun h' => (h' h).elim]; norm_num
  have hpos : ∀ (m : Fin twoObsCellDTM.M) (n : Fin twoObsCellDTM.N),
      ¬ ((1 ≤ m.1 ∧ m.1 ≤ 4 ∧ 1 ≤ n.1 ∧ n.1 ≤ 7) ∨
      (m.1 = 11 ∧ 8 ≤ n.1 ∧ n.1 ≤ 11)) → 0 ≤ twoObsCellL m n := fun m n h => by
    dsimp [twoObsCellL]; rw [ite_eq_right_iff.mpr fun h' => (h h').elim]; norm_num
  refine ⟨fun hnot => by_contra fun hbad => hnot ⟨hpos _ _ (by omega),
      hpos _ _ (by dsimp; omega), hpos _ _ (by dsimp; omega), hpos _ _ (by dsimp; omega)⟩,
    fun hbad hsafe => ?_⟩
  rcases hbad with ⟨hi, hj⟩ | ⟨hi0, hi1, hj7, hj11⟩
  · rcases (by omega : c.1.1.1 = 0 ∨ 1 ≤ c.1.1.1) with h0 | h1 <;>
      rcases (by omega : c.1.2.1 = 0 ∨ 1 ≤ c.1.2.1) with k0 | k1 <;>
      first
      | linarith [hneg ⟨c.1.1.1 + 1, c.2.1⟩ ⟨c.1.2.1 + 1, c.2.2⟩ (by dsimp; omega), hsafe.2.2.2]
      | linarith [hneg ⟨c.1.1.1 + 1, c.2.1⟩ c.1.2 (by dsimp; omega), hsafe.2.1]
      | linarith [hneg c.1.1 ⟨c.1.2.1 + 1, c.2.2⟩ (by dsimp; omega), hsafe.2.2.1]
      | linarith [hneg c.1.1 c.1.2 (by omega), hsafe.1]
  · rcases (by omega : c.1.1.1 = 10 ∨ c.1.1.1 = 11) with h10 | h11 <;>
      rcases (by omega : c.1.2.1 = 7 ∨ 8 ≤ c.1.2.1) with k7 | k8 <;>
      first
      | linarith [hneg ⟨c.1.1.1 + 1, c.2.1⟩ ⟨c.1.2.1 + 1, c.2.2⟩ (by dsimp; omega), hsafe.2.2.2]
      | linarith [hneg ⟨c.1.1.1 + 1, c.2.1⟩ c.1.2 (by dsimp; omega), hsafe.2.1]
      | linarith [hneg c.1.1 ⟨c.1.2.1 + 1, c.2.2⟩ (by dsimp; omega), hsafe.2.2.1]
      | linarith [hneg c.1.1 c.1.2 (by omega), hsafe.1]

private lemma twoObsCell_noCheckerboardPinch : twoObsCellDTM.NoCheckerboardPinch twoObsCellL := by
  rw [DiscreteDTM.noCheckerboardPinch_def]; intro m n
  have hcell : ∀ i j : ℤ, twoObsCellDTM.cellIsUnsafe twoObsCellL i j ↔
      (0 ≤ i ∧ i ≤ 4 ∧ 0 ≤ j ∧ j ≤ 7) ∨ (10 ≤ i ∧ i ≤ 11 ∧ 7 ≤ j ∧ j ≤ 11) := fun i j => by
    rw [DiscreteDTM.cellIsUnsafe_def]; constructor
    · rintro ⟨c, rfl, rfl, huns⟩; have := (twoObsCell_isSafeCell_iff c).mp huns; omega
    · rintro hbad
      let i' : Fin twoObsCellDTM.M := ⟨i.toNat, by change i.toNat < 13; omega⟩
      let j' : Fin twoObsCellDTM.N := ⟨j.toNat, by change j.toNat < 13; omega⟩
      refine ⟨⟨(i', j'), ⟨by change i.toNat + 1 < 13; omega, by change j.toNat + 1 < 13; omega⟩⟩,
        by change (i.toNat : ℤ) = i; omega, by change (j.toNat : ℤ) = j; omega,
        (twoObsCell_isSafeCell_iff _).mpr ?_⟩
      change (i.toNat ≤ 4 ∧ j.toNat ≤ 7) ∨
        (10 ≤ i.toNat ∧ i.toNat ≤ 11 ∧ 7 ≤ j.toNat ∧ j.toNat ≤ 11); omega
  simp only [hcell]; constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> omega

private lemma twoObsCell_safeSquaresFree_eq :
    twoObsCellDTM.safeSquaresFree twoObsCellL = twoObsFree := by
  let F1 : Set (EuclideanSpace ℝ (Fin 2)) := {Q | 100 ≤ Q 0 ∧ Q 0 ≤ 150 ∧ -30 ≤ Q 1 ∧ Q 1 ≤ 10}
  let F2 : Set (EuclideanSpace ℝ (Fin 2)) := {Q | 200 ≤ Q 0 ∧ Q 0 ≤ 220 ∧ 5 ≤ Q 1 ∧ Q 1 ≤ 30}
  have hunion : twoObsCellDTM.unsafeUnion twoObsCellL = F1 ∪ F2 := by
    ext Q; constructor
    · rw [DiscreteDTM.mem_unsafeUnion_iff]; rintro ⟨c, huns, hQc⟩
      rw [DiscreteDTM.mem_cellSquare_iff, show twoObsCellDTM.origin = witnessPt 100 (-30) from rfl,
        show twoObsCellDTM.ΔX = 10 from rfl, show twoObsCellDTM.ΔY = 5 from rfl,
        witnessPt_zero, witnessPt_one] at hQc
      have h0i : (0 : ℝ) ≤ c.1.1.1 := Nat.cast_nonneg _
      have h0j : (0 : ℝ) ≤ c.1.2.1 := Nat.cast_nonneg _
      rcases (twoObsCell_isSafeCell_iff c).mp huns with ⟨hi, hj⟩ | ⟨hi0, hi1, hj7, hj11⟩
      · have : (c.1.1.1 : ℝ) ≤ 4 := by exact_mod_cast hi
        have : (c.1.2.1 : ℝ) ≤ 7 := by exact_mod_cast hj
        exact Or.inl
          ⟨by linarith [hQc.1], by linarith [hQc.2.1], by linarith [hQc.2.2.1],
           by linarith [hQc.2.2.2]⟩
      · have : (10 : ℝ) ≤ c.1.1.1 := by exact_mod_cast hi0
        have : (c.1.1.1 : ℝ) ≤ 11 := by exact_mod_cast hi1
        have : (7 : ℝ) ≤ c.1.2.1 := by exact_mod_cast hj7
        have : (c.1.2.1 : ℝ) ≤ 11 := by exact_mod_cast hj11
        exact Or.inr
          ⟨by linarith [hQc.1], by linarith [hQc.2.1], by linarith [hQc.2.2.1],
           by linarith [hQc.2.2.2]⟩
    · rintro (⟨hx1, hx2, hy1, hy2⟩ | ⟨hx1, hx2, hy1, hy2⟩)
      · obtain ⟨i, _, hi, hix1, hix2⟩ := exists_gridIdx_interval (Δ := 10) (k₀ := 0) (len := 5)
          (by norm_num) (by omega) (by norm_num) hx1 hx2
        obtain ⟨j, _, hj, hjy1, hjy2⟩ := exists_gridIdx_interval (Δ := 5) (k₀ := 0) (len := 8)
          (by norm_num) (by omega) (by norm_num) hy1 hy2
        exact mem_unsafeUnion_of_cell_lt twoObsCellDTM (L := twoObsCellL) (Q := Q) (i := i)
          (j := j) (by change i + 1 < 13; omega) (by change j + 1 < 13; omega)
          ((twoObsCell_isSafeCell_iff _).mpr (Or.inl ⟨by omega, by omega⟩))
          (by rw [show twoObsCellDTM.origin = witnessPt 100 (-30) from rfl,
                show twoObsCellDTM.ΔX = 10 from rfl, show twoObsCellDTM.ΔY = 5 from rfl,
                witnessPt_zero, witnessPt_one]
              norm_num at hix1 hix2 hjy1 hjy2
              exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
      · obtain ⟨i, hi0, hi1, hix1, hix2⟩ :=
          exists_gridIdx_interval (Δ := 10) (k₀ := 10) (len := 2)
            (by norm_num) (by omega) (by norm_num) hx1 hx2
        obtain ⟨j, hj7, hj11, hjy1, hjy2⟩ :=
          exists_gridIdx_interval (Δ := 5) (k₀ := 7) (len := 5)
            (by norm_num) (by omega) (by norm_num) hy1 hy2
        exact mem_unsafeUnion_of_cell_lt twoObsCellDTM (L := twoObsCellL) (Q := Q) (i := i)
          (j := j) (by change i + 1 < 13; omega) (by change j + 1 < 13; omega)
          ((twoObsCell_isSafeCell_iff _).mpr (Or.inr ⟨hi0, by omega, hj7, by omega⟩))
          (by rw [show twoObsCellDTM.origin = witnessPt 100 (-30) from rfl,
                show twoObsCellDTM.ΔX = 10 from rfl, show twoObsCellDTM.ΔY = 5 from rfl,
                witnessPt_zero, witnessPt_one]
              norm_num at hix1 hix2 hjy1 hjy2
              exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  rw [DiscreteDTM.safeSquaresFree_def, DiscreteDTM.safeSquaresObst_def, hunion,
    interior_union_sep_boxes (sep := 175) (by norm_num) (by norm_num),
    ← twoObsObst_def, twoObsFree_def]

/-- `twoObsFree` satisfies `IsNonPinchedPolygonal`. -/
theorem twoObs_isNonPinchedPolygonal : IsNonPinchedPolygonal twoObsFree := by
  rw [← twoObsCell_safeSquaresFree_eq]
  exact twoObsCellDTM.safeSquares_isNonPinchedPolygonal twoObsCellL twoObsCell_noCheckerboardPinch

private lemma not_mem_frontier_twoObsFree_mid_of {Q : EuclideanSpace ℝ (Fin 2)}
    (h : (150 < Q 0 ∧ Q 0 < 200) ∨ (150 < Q 0 ∧ Q 1 < 5)) : Q ∉ frontier twoObsFree :=
  not_mem_frontier_compl_of
    (((isOpen_gt0 150).inter (isOpen_lt0 200)).union ((isOpen_gt0 150).inter (isOpen_lt1 5)))
    (fun _ hR hO => by
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq] at hR
      rw [twoObsObst_def] at hO
      rcases hR with ⟨h1, h2⟩ | ⟨h3, h4⟩ <;> rcases hO with hO | hO <;>
        linarith [hO.1, hO.2.1, hO.2.2.1, hO.2.2.2]) h

/-- Exact classification: `Q₁ = (100, -30)`, `Q₂ = (100, 10)`, and `Q₃ = (200, 30)` are the only
standard FTPs of `twoObsFree` from `P_A = (0, 0)`. -/
theorem twoObs_standardFTP_subset {Q : EuclideanSpace ℝ (Fin 2)}
    (hFTP : IsStandardFTP twoObsFree twoObsPA Q) :
    Q = twoObsQ1 ∨ Q = twoObsQ2 ∨ Q = twoObsQ3 := by
  rw [← twoObsCell_safeSquaresFree_eq] at hFTP
  have hgrid := twoObsCellDTM.safeSquares_ftp_subset_grid twoObsCellL twoObsPA Q hFTP
  rw [twoObsCell_safeSquaresFree_eq, isStandardFTP_def] at hFTP
  rw [DiscreteDTM.mem_gridPointsFinset_iff] at hgrid; obtain ⟨m, n, rfl⟩ := hgrid
  obtain ⟨hreach, hfr, ε, hε, hray⟩ := hFTP
  have hpt : twoObsCellDTM.gridPoint m n =
      witnessPt (100 + (m.1 : ℝ) * 10) (-30 + (n.1 : ℝ) * 5) :=
    fin2_ext (by rw [DiscreteDTM.gridPoint_zero, show twoObsCellDTM.origin = witnessPt 100 (-30)
        from rfl, show twoObsCellDTM.ΔX = 10 from rfl, witnessPt_zero, witnessPt_zero])
      (by rw [DiscreteDTM.gridPoint_one, show twoObsCellDTM.origin = witnessPt 100 (-30)
        from rfl, show twoObsCellDTM.ΔY = 5 from rfl, witnessPt_one, witnessPt_one])
  rw [hpt] at hreach hfr hray ⊢; rw [twoObsQ_def.1, twoObsQ_def.2.1, twoObsQ_def.2.2]
  have hseg : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      witnessPt (r * (100 + (m.1 : ℝ) * 10)) (r * (-30 + (n.1 : ℝ) * 5)) ∉ twoObsObst :=
    fun r hr => by simpa [twoObsFree_def, twoObsPA_def, convexCombFrom_zero_witnessPt] using
      directlyReachable_apply hreach hr
  set t := 1 + min (ε / 2) (1 / 100)
  have ht : t ∈ Set.Ioo (1 : ℝ) (1 + ε) :=
    ⟨by linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 100)],
     by linarith [min_le_left (ε / 2) (1 / 100)]⟩
  have ht1 : 1 < t := ht.1
  have ht_le : t ≤ 101 / 100 := by dsimp [t]; linarith [min_le_right (ε / 2) (1 / 100)]
  have hbad : witnessPt (t * (100 + (m.1 : ℝ) * 10)) (t * (-30 + (n.1 : ℝ) * 5)) ∉ twoObsObst := by
    simpa [twoObsFree_def, convexCombFrom_one, twoObsPA_def, convexCombFrom_zero_witnessPt] using
      directlyReachable_apply (hray t ht).1 ⟨zero_le_one, le_rfl⟩
  rw [twoObsObst_mem_witnessPt] at hbad; have hm13 : m.1 < 13 := m.2; have hn13 : n.1 < 13 := n.2
  rcases (by omega : m.1 = 0 ∨ (1 ≤ m.1 ∧ m.1 ≤ 4) ∨ m.1 = 5 ∨ (6 ≤ m.1 ∧ m.1 ≤ 9) ∨
      m.1 = 10 ∨ 11 ≤ m.1) with hm | ⟨hm1, hm4⟩ | hm | ⟨hm6, hm9⟩ | hm | hm11
  · simp only [hm, Nat.cast_zero, zero_mul, add_zero] at hfr hbad ⊢
    rcases (by omega : n.1 = 0 ∨ (1 ≤ n.1 ∧ n.1 ≤ 7) ∨ n.1 = 8 ∨ 9 ≤ n.1) with
      hn | ⟨h1, h7⟩ | hn | h9
    · left; simp [hn]
    · exfalso; have : (1 : ℝ) ≤ n.1 := by exact_mod_cast h1
      have : (n.1 : ℝ) ≤ 7 := by exact_mod_cast h7
      have hy1 : -25 ≤ -30 + (n.1 : ℝ) * 5 := by linarith
      have hy2 : -30 + (n.1 : ℝ) * 5 ≤ 5 := by linarith
      exact hbad (Or.inl ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩)
    · right; left; simp [hn]; norm_num
    · exfalso; apply not_mem_frontier_twoObsFree_of _ hfr; right; right
      have : (9 : ℝ) ≤ n.1 := by exact_mod_cast h9
      simp only [witnessPt_zero, witnessPt_one]; exact ⟨by linarith, by norm_num⟩
  · have : (1 : ℝ) ≤ m.1 := by exact_mod_cast hm1
    have : (m.1 : ℝ) ≤ 4 := by exact_mod_cast hm4
    rcases (by omega : n.1 ≤ 8 ∨ 9 ≤ n.1) with h8 | h9
    · exfalso
      have hs := twoObsObst_mem_witnessPt.not.mp (hseg (21 / 22) ⟨by norm_num, by norm_num⟩)
      have : (n.1 : ℝ) ≤ 8 := by exact_mod_cast h8
      exact hs (Or.inl ⟨by nlinarith, by nlinarith,
        by nlinarith [Nat.cast_nonneg (α := ℝ) n.1], by nlinarith⟩)
    · exfalso; apply not_mem_frontier_twoObsFree_of _ hfr; right; right
      have : (9 : ℝ) ≤ n.1 := by exact_mod_cast h9
      simp only [witnessPt_zero, witnessPt_one]; exact ⟨by linarith, by linarith⟩
  · simp only [hm, Nat.cast_ofNat] at hfr hseg
    rcases (by omega : n.1 ≤ 8 ∨ 9 ≤ n.1) with h8 | h9
    · exfalso; have hs := twoObsObst_mem_witnessPt.not.mp (hseg (5 / 6) ⟨by norm_num, by norm_num⟩)
      have : (n.1 : ℝ) ≤ 8 := by exact_mod_cast h8
      exact hs (Or.inl ⟨by norm_num, by norm_num,
        by nlinarith [Nat.cast_nonneg (α := ℝ) n.1], by nlinarith⟩)
    · exfalso; apply not_mem_frontier_twoObsFree_of _ hfr; right; right
      have : (9 : ℝ) ≤ n.1 := by exact_mod_cast h9
      simp only [witnessPt_zero, witnessPt_one]; exact ⟨by linarith, by norm_num⟩
  · exfalso; apply not_mem_frontier_twoObsFree_mid_of _ hfr; left
    have : (6 : ℝ) ≤ m.1 := by exact_mod_cast hm6
    have : (m.1 : ℝ) ≤ 9 := by exact_mod_cast hm9
    simp only [witnessPt_zero]; exact ⟨by linarith, by linarith⟩
  · simp only [hm, Nat.cast_ofNat] at hfr hseg hbad ⊢
    rcases (by omega : n.1 ≤ 6 ∨ n.1 = 7 ∨ (8 ≤ n.1 ∧ n.1 ≤ 11) ∨ n.1 = 12) with
      h6 | hn | ⟨h8, h11⟩ | hn
    · exfalso; apply not_mem_frontier_twoObsFree_mid_of _ hfr; right
      have : (n.1 : ℝ) ≤ 6 := by exact_mod_cast h6
      simp only [witnessPt_zero, witnessPt_one]; exact ⟨by norm_num, by linarith⟩
    · exfalso; have hs := twoObsObst_mem_witnessPt.not.mp (hseg (5 / 8) ⟨by norm_num, by norm_num⟩)
      simp only [hn, Nat.cast_ofNat] at hs
      exact hs (Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    · exfalso; have : (8 : ℝ) ≤ n.1 := by exact_mod_cast h8
      have : (n.1 : ℝ) ≤ 11 := by exact_mod_cast h11
      exact hbad (Or.inr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩)
    · right; right; simp [hn]; norm_num
  · exfalso; have : (11 : ℝ) ≤ m.1 := by exact_mod_cast hm11
    have : (m.1 : ℝ) ≤ 12 := by exact_mod_cast (by omega : m.1 ≤ 12)
    rcases (by omega : n.1 ≤ 6 ∨ n.1 = 7 ∨ 8 ≤ n.1) with h6 | hn | h8
    · apply not_mem_frontier_twoObsFree_mid_of _ hfr; right
      have : (n.1 : ℝ) ≤ 6 := by exact_mod_cast h6
      simp only [witnessPt_zero, witnessPt_one]; exact ⟨by linarith, by linarith⟩
    · have hs := twoObsObst_mem_witnessPt.not.mp (hseg (3 / 5) ⟨by norm_num, by norm_num⟩)
      simp only [hn, Nat.cast_ofNat] at hs
      exact hs (Or.inl ⟨by nlinarith, by nlinarith, by norm_num, by norm_num⟩)
    · have hs := twoObsObst_mem_witnessPt.not.mp (hseg (41 / 42) ⟨by norm_num, by norm_num⟩)
      have : (8 : ℝ) ≤ n.1 := by exact_mod_cast h8
      have : (n.1 : ℝ) ≤ 12 := by exact_mod_cast (by omega : n.1 ≤ 12)
      exact hs (Or.inr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩)

/-- Strengthened multi-obstacle counterexample over the full standard-FTP set: `twoObsFree` is
non-pinched polygonal with `P_B` not directly reachable from `P_A`, yet no pair `(P₁, P₂)` from
`{P | IsStandardFTP twoObsFree twoObsPA P}` satisfies `IsEssentialFTPPair`. -/
theorem twoObs_no_essential_pair_standardFTPs :
    IsNonPinchedPolygonal twoObsFree ∧
    ¬ DirectlyReachable twoObsFree twoObsPA twoObsPB ∧
    ¬ ∃ P₁ P₂ : EuclideanSpace ℝ (Fin 2),
      IsEssentialFTPPair twoObsFree twoObsPA twoObsPB P₁ P₂
        {P | IsStandardFTP twoObsFree twoObsPA P} := by
  have hset : {P | IsStandardFTP twoObsFree twoObsPA P} = {twoObsQ1, twoObsQ2, twoObsQ3} := by
    ext P; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨twoObs_standardFTP_subset, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact twoObs_standardFTPs.1
    · exact twoObs_standardFTPs.2.1
    · exact twoObs_standardFTPs.2.2
  refine ⟨twoObs_isNonPinchedPolygonal, twoObs_not_directlyReachable, ?_⟩
  rw [hset]; exact twoObs_no_essential_pair

/-- Continuous-space DTM realizing `twoObsObst` above a valley floor `-10000 - 10 * ‖P‖`. -/
noncomputable def twoObsContDTM (P : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  @ite _ (P ∈ twoObsObst) (Classical.propDecidable _) 3000 (-10000 - 10 * ‖P‖)

/-- Definitional unfolding of `twoObsContDTM`. -/
theorem twoObsContDTM_def (P : EuclideanSpace ℝ (Fin 2)) :
    twoObsContDTM P =
      @ite _ (P ∈ twoObsObst) (Classical.propDecidable _) 3000 (-10000 - 10 * ‖P‖) := by rfl

/-- For every `P` with `‖P‖ ≤ 300` and `d ∈ [0, 300]`, the continuous free space of
`twoObsContDTM` equals `twoObsFree`. -/
theorem twoObs_contDTM_freeSpace_eq {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hP : ‖P‖ ≤ 300) (hd : d ∈ Set.Icc (0 : ℝ) 300) :
    cessna172Params.freeSpace 0 twoObsContDTM P (-2000 + d) = twoObsFree :=
  mkContDTM_freeSpace_eq twoObsObst twoObsContDTM twoObsContDTM_def hP hd

private lemma twoObs_freeSpace_PA :
    cessna172Params.freeSpace 0 twoObsContDTM twoObsPA (-2000) = twoObsFree := by
  simpa [add_zero] using twoObs_contDTM_freeSpace_eq
    (twoObsPA_def ▸ witnessPt_norm_le_300 (by norm_num) (by norm_num)) ⟨le_rfl, by norm_num⟩

private noncomputable def twoObsBypassTrajectory :
    FeasibleTrajectory cessna172Params 0 twoObsContDTM twoObsPA (-2000) twoObsPB :=
  let γ₁ := straightFeasibleTrajectory cessnaZeroWind_lt
    (twoObs_freeSpace_PA ▸ twoObs_standardFTPs.1.directlyReachable)
  have hc1_bd : γ₁.cost ∈ Set.Icc (0 : ℝ) 21 := by
    have hsqrt : Real.sqrt 10900 ≤ 105 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have h1 : γ₁.cost = witnessZeroWindSlope * Real.sqrt 10900 := by
      dsimp [γ₁]; rw [straightFeasibleTrajectory_cost, aloManifold_zero_eq, twoObsPA_def,
        twoObsQ_def.1, norm_sub_eq_sqrt, witnessPt_zero, witnessPt_one, witnessPt_zero,
        witnessPt_one, show (100 - 0 : ℝ) ^ 2 + (-30 - 0) ^ 2 = 10900 by norm_num]
    exact ⟨mul_nonneg witnessZeroWindSlope_pos.le (Real.sqrt_nonneg _) |> (h1 ▸ ·),
      by rw [h1]; nlinarith [witnessZeroWindSlope_pos, witnessZeroWindSlope_le_one_fifth,
        Real.sqrt_nonneg 10900]⟩
  let γ₂ : FeasibleTrajectory cessna172Params 0 twoObsContDTM twoObsQ1 (-2000 + γ₁.cost)
      (witnessPt 150 (-30)) := straightFeasibleTrajectory cessnaZeroWind_lt (by
    rw [twoObs_contDTM_freeSpace_eq (twoObsQ_def.1 ▸ witnessPt_norm_le_300 (by norm_num)
      (by norm_num)) ⟨hc1_bd.1, by linarith [hc1_bd.2]⟩, twoObsFree_def, directlyReachable_def]
    intro t _; rw [Set.mem_compl_iff, twoObsQ_def.1, convexCombFrom_def, linear_comb_witnessPt,
      twoObsObst_mem_witnessPt]
    have hy : (1 - t) * (-30) + t * (-30) = -30 := by ring
    rintro (h | h) <;> linarith [h.2.2.1, hy])
  have hc12_bd : γ₁.cost + γ₂.cost ∈ Set.Icc (0 : ℝ) 300 := by
    have h2 : γ₂.cost = witnessZeroWindSlope * 50 := by
      dsimp [γ₂]; rw [straightFeasibleTrajectory_cost, aloManifold_zero_eq, twoObsQ_def.1,
        norm_sub_eq_sqrt]; simp only [witnessPt_zero, witnessPt_one]
      rw [show (150 - 100 : ℝ) ^ 2 + (-30 - -30) ^ 2 = 50 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hc2_nn : 0 ≤ γ₂.cost := h2 ▸ mul_nonneg witnessZeroWindSlope_pos.le (by norm_num)
    have hc2_le : γ₂.cost ≤ 10 := by rw [h2]; nlinarith [witnessZeroWindSlope_le_one_fifth]
    exact ⟨by linarith [hc1_bd.1], by linarith [hc1_bd.2]⟩
  (γ₁.append γ₂).append (straightFeasibleTrajectory cessnaZeroWind_lt (by
    rw [FeasibleTrajectory.append_cost, twoObs_contDTM_freeSpace_eq
        (witnessPt_norm_le_300 (by norm_num) (by norm_num)) hc12_bd,
      twoObsFree_def, directlyReachable_def]
    intro t ht; rw [Set.mem_compl_iff, twoObsPB_def, convexCombFrom_def, linear_comb_witnessPt,
      twoObsObst_mem_witnessPt]
    have hx : (1 - t) * 150 + t * 300 = 150 + 150 * t := by ring
    have hy : (1 - t) * (-30) + t * 0 = -30 * (1 - t) := by ring
    rintro (h | h)
    · linarith [ht.1, h.2.1, hx]
    · linarith [ht.2, h.2.2.1, hy]))

/-- Continuous-DTM Cessna 172S realization of `twoObs_no_essential_pair_standardFTPs`: on
`FREE := cessna172Params.freeSpace 0 twoObsContDTM twoObsPA (-2000)`, `FREE` is non-pinched
polygonal with `P_B` not directly reachable, there exists a feasible Cessna 172S glide from
`(P_A, -2000)` to `P_B`, and yet no pair of standard FTPs forms an essential FTP pair. -/
theorem twoObs_contDTM_no_essential_pair :
    let FREE := cessna172Params.freeSpace 0 twoObsContDTM twoObsPA (-2000)
    IsNonPinchedPolygonal FREE ∧
    ¬ DirectlyReachable FREE twoObsPA twoObsPB ∧
    (∃ _ : FeasibleTrajectory cessna172Params 0 twoObsContDTM twoObsPA (-2000) twoObsPB, True) ∧
    ¬ ∃ P₁ P₂ : EuclideanSpace ℝ (Fin 2),
      IsEssentialFTPPair FREE twoObsPA twoObsPB P₁ P₂ {P | IsStandardFTP FREE twoObsPA P} := by
  rw [twoObs_freeSpace_PA]
  exact ⟨twoObs_no_essential_pair_standardFTPs.1, twoObs_no_essential_pair_standardFTPs.2.1,
    ⟨twoObsBypassTrajectory, trivial⟩, twoObs_no_essential_pair_standardFTPs.2.2⟩


end Papers.arxiv_2304_06499
