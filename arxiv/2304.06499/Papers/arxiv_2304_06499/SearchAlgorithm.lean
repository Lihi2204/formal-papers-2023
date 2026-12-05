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

public import Papers.arxiv_2304_06499.SafeSquaresRegularity
public import PaperLib.Optimization.Combinatorial.ShortestPath
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.Order.Floor.Ring

/-!
# ALO Trajectory Search Graph, A* Algorithm, and Theorems 4–5 (`arXiv:2304.06499v1`)

This module formalizes Section III.D (Algorithms 1–2 and Theorems 4–5) of Segal, Bar-Gill, and
Shimkin (`arXiv:2304.06499v1`), proved entirely under standard Lean axioms:

* **Iterative Search Graph `G = (V_r, E)`**: vertices `(P_i, d_i)` (`SearchVertex`), the
  `Expand` operator (`expandSuccs`), directed graph edges (`SearchEdge`), `Quiver` integration
  with edge weights `searchEdgeCost`, telescoping path weights (`searchPath_addWeight_eq_sub`),
  and continuous realization of search paths (`searchPath_to_feasibleTrajectory`,
  `RealizesSearchPath`, `validAStarPath_to_realizedTrajectory`).
* **Theorem 4 (`theorem4_aloTrajectoryExistence`)**: existence of the global ALO trajectory as
  a directed path from `(P_A, 0)` to `(P_B, γ.cost)` in the search graph `G` under non-pinched
  polygonal local free spaces.
* **A* Heuristic Consistency & Admissibility**: `aloHeuristic`, triangle-inequality consistency
  (`aloHeuristic_consistent`), feasible-potential integration with
  `PaperLib.Optimization.Combinatorial.ShortestPath`
  (`neg_aloHeuristic_isFeasiblePotential`), and graph/continuous admissibility
  (`aloHeuristic_admissible_graph`, `aloHeuristic_admissible_continuous`).
* **Algorithms 1–2, Proposition 2, & Theorem 5 (`theorem5_algoObtainsALOTrajectory`)**: concrete
  A* search with target-ground-level pruning (`cutoff = -Z_A - DTM P_B`), proven termination
  (`aStar_terminates`), soundness and optimality (`aStar_sound_and_optimal`), completeness
  (`aStar_complete`), finiteness of the altitude-bounded search graph
  (`proposition2_searchAStar_finite`), and instantiation on the ALO search graph proving that
  Algorithm 1 unconditionally terminates and recovers a continuous ALO feasible trajectory
  realizing the returned search path.
-/

public section

namespace Papers.arxiv_2304_06499

/-! ### 1. The Iterative Search Graph `G = (V_r, E)` and Quiver Integration -/

/-- Vertex `V_i = (P_i, d_i)` of the iterative ALO trajectory search graph `G = (V_r, E)`
recording horizontal position `pos` and cumulative altitude loss `altLoss`
(Section III.D, `arXiv:2304.06499v1`). -/
@[ext]
structure SearchVertex (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ) (Z_A : ℝ) (P_B : EuclideanSpace ℝ (Fin 2)) where
  /-- Horizontal position `P_i ∈ ℝ²`. -/
  pos : EuclideanSpace ℝ (Fin 2)
  /-- Cumulative altitude loss `d_i` along a path from `(P_A, 0)` to `P_i`. -/
  altLoss : ℝ

/-- Classical decidable equality on `SearchVertex`. -/
noncomputable scoped instance instDecidableEqSearchVertex {p : AircraftParams}
    {W : EuclideanSpace ℝ (Fin 2)} {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Z_A : ℝ} {P_B : EuclideanSpace ℝ (Fin 2)} :
    DecidableEq (SearchVertex p W DTM Z_A P_B) :=
  Classical.decEq _

/-- Successor horizontal points returned by `Expand(pos, Z_A + altLoss)` in Algorithm 2:
`{P_B}` when `P_B` is directly reachable from `(pos, Z_A + altLoss)`, and the set of standard
Free Tangent Points otherwise (Section III.D, Algorithm 2). -/
noncomputable def expandSuccs (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ) (Z_A : ℝ) (P_B : EuclideanSpace ℝ (Fin 2))
    (pos : EuclideanSpace ℝ (Fin 2)) (altLoss : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  @ite _ (DirectlyReachable (p.freeSpace W DTM pos (Z_A + altLoss)) pos P_B)
    (Classical.propDecidable _)
    {P_B}
    {P_T | IsStandardFTP (p.freeSpace W DTM pos (Z_A + altLoss)) pos P_T}

/-- Definitional unfolding of `expandSuccs`. -/
theorem expandSuccs_def (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ) (Z_A : ℝ) (P_B : EuclideanSpace ℝ (Fin 2))
    (pos : EuclideanSpace ℝ (Fin 2)) (altLoss : ℝ) :
    expandSuccs p W DTM Z_A P_B pos altLoss =
      @ite _ (DirectlyReachable (p.freeSpace W DTM pos (Z_A + altLoss)) pos P_B)
        (Classical.propDecidable _)
        {P_B}
        {P_T | IsStandardFTP (p.freeSpace W DTM pos (Z_A + altLoss)) pos P_T} := by rfl

/-- Directed edge relation of the search graph `G = (V_r, E)`: from a non-goal vertex `u`,
transition to a successor `v` with horizontal position in `expandSuccs` and updated cumulative
altitude loss `v.altLoss = u.altLoss + M(v.pos - u.pos)`. -/
def SearchEdge (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ) (Z_A : ℝ) (P_B : EuclideanSpace ℝ (Fin 2))
    (u v : SearchVertex p W DTM Z_A P_B) : Prop :=
  u.pos ≠ P_B ∧
    v.pos ∈ expandSuccs p W DTM Z_A P_B u.pos u.altLoss ∧
    v.altLoss = u.altLoss + p.aloManifold W (v.pos - u.pos)

/-- Definitional unfolding of `SearchEdge`. -/
theorem searchEdge_def (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ) (Z_A : ℝ) (P_B : EuclideanSpace ℝ (Fin 2))
    (u v : SearchVertex p W DTM Z_A P_B) :
    SearchEdge p W DTM Z_A P_B u v =
      (u.pos ≠ P_B ∧
        v.pos ∈ expandSuccs p W DTM Z_A P_B u.pos u.altLoss ∧
        v.altLoss = u.altLoss + p.aloManifold W (v.pos - u.pos)) := by rfl

/-- Quiver structure on `SearchVertex p W DTM Z_A P_B` induced by `SearchEdge`. -/
scoped instance instQuiverSearchVertex {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
    {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {Z_A : ℝ} {P_B : EuclideanSpace ℝ (Fin 2)} :
    Quiver (SearchVertex p W DTM Z_A P_B) where
  Hom u v := PLift (SearchEdge p W DTM Z_A P_B u v)

open scoped Papers.arxiv_2304_06499

/-- Edge cost `M(v.pos - u.pos)` of a directed search-graph edge `u ⟶ v`. -/
noncomputable def searchEdgeCost {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
    {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {Z_A : ℝ} {P_B : EuclideanSpace ℝ (Fin 2)}
    {u v : SearchVertex p W DTM Z_A P_B} (_ : u ⟶ v) : ℝ :=
  p.aloManifold W (v.pos - u.pos)

/-- Definitional unfolding of `searchEdgeCost`. -/
theorem searchEdgeCost_def {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
    {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {Z_A : ℝ} {P_B : EuclideanSpace ℝ (Fin 2)}
    {u v : SearchVertex p W DTM Z_A P_B} (e : u ⟶ v) :
    searchEdgeCost e = p.aloManifold W (v.pos - u.pos) := by rfl

section SearchGraphProperties

variable {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
variable {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {Z_A : ℝ}
variable {P_A P_B : EuclideanSpace ℝ (Fin 2)}

/-- Every search-graph edge goes to a directly reachable horizontal point. -/
theorem searchEdge_directlyReachable {u v : SearchVertex p W DTM Z_A P_B}
    (he : SearchEdge p W DTM Z_A P_B u v) :
    DirectlyReachable (p.freeSpace W DTM u.pos (Z_A + u.altLoss)) u.pos v.pos := by
  obtain ⟨_, hmem, _⟩ := he; rw [expandSuccs_def] at hmem; split_ifs at hmem with hreach
  · rw [Set.mem_singleton_iff] at hmem; rwa [hmem]
  · rw [Set.mem_ofPred_eq, isStandardFTP_def] at hmem; exact hmem.1

/-- Every search-graph edge moves to a strictly distinct horizontal point. -/
theorem searchEdge_pos_ne {u v : SearchVertex p W DTM Z_A P_B}
    (he : SearchEdge p W DTM Z_A P_B u v) : v.pos ≠ u.pos := by
  obtain ⟨hne, hmem, _⟩ := he; rw [expandSuccs_def] at hmem; split_ifs at hmem with hreach
  · rw [Set.mem_singleton_iff] at hmem; rw [hmem]; exact hne.symm
  · exact IsStandardFTP.ne_source hmem

/-- Every search-graph edge has strictly positive altitude-loss cost when `‖W‖ < V_{max}`. -/
theorem searchEdgeCost_pos (hW : ‖W‖ < p.V_max) {u v : SearchVertex p W DTM Z_A P_B}
    (e : u ⟶ v) : 0 < searchEdgeCost e := by
  rw [searchEdgeCost_def]; exact p.aloManifold_pos hW (sub_ne_zero.mpr (searchEdge_pos_ne e.down))

/-- Every search-graph edge has nonnegative altitude-loss cost when `‖W‖ < V_{max}`. -/
theorem searchEdgeCost_nonneg (hW : ‖W‖ < p.V_max) {u v : SearchVertex p W DTM Z_A P_B}
    (e : u ⟶ v) : 0 ≤ searchEdgeCost e := le_of_lt (searchEdgeCost_pos hW e)

/-- The additive weight of any directed path `π` in the search graph telescopes to the
difference of cumulative altitude losses `v.altLoss - u.altLoss`. -/
theorem searchPath_addWeight_eq_sub {u v : SearchVertex p W DTM Z_A P_B} (π : Quiver.Path u v) :
    π.addWeight searchEdgeCost = v.altLoss - u.altLoss := by
  induction π with
  | nil => simp
  | cons _ e ih => rw [Quiver.Path.addWeight_cons, ih, searchEdgeCost_def, e.down.2.2]; ring

/-- Every directed path in the search graph from `(P_A, 0)` to `v` is realized by a continuous
obstacle-avoiding `FeasibleTrajectory` from `(P_A, Z_A)` to `v.pos` of exact altitude loss
`v.altLoss`. -/
theorem searchPath_to_feasibleTrajectory (hW : ‖W‖ < p.V_max) (hPA_clear : DTM P_A ≤ -Z_A)
    {v : SearchVertex p W DTM Z_A P_B}
    (π : Quiver.Path (⟨P_A, 0⟩ : SearchVertex p W DTM Z_A P_B) v) :
    ∃ γ : FeasibleTrajectory p W DTM P_A Z_A v.pos, γ.cost = v.altLoss := by
  induction π with
  | nil =>
    have hmem : P_A ∈ p.freeSpace W DTM P_A Z_A := by
      rw [p.mem_freeSpace_iff, p.localObstacleFn_def, sub_self, p.aloManifold_zero]; linarith
    refine ⟨straightFeasibleTrajectory hW (directlyReachable_self_iff.mpr hmem), ?_⟩
    rw [straightFeasibleTrajectory_cost, sub_self, p.aloManifold_zero]
  | @cons w v _ e ih =>
    obtain ⟨γ₁, hγ₁⟩ := ih
    have hreach : DirectlyReachable (p.freeSpace W DTM w.pos (Z_A + γ₁.cost)) w.pos v.pos := by
      rw [hγ₁]; exact searchEdge_directlyReachable e.down
    refine ⟨γ₁.append (straightFeasibleTrajectory hW hreach), ?_⟩
    rw [FeasibleTrajectory.append_cost, straightFeasibleTrajectory_cost, hγ₁, e.down.2.2]

end SearchGraphProperties

/-! ### 2. Theorem 4 (`thrm:ALO_trajectoryExistence`) -/

section CastTrajectory
variable {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)} {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
variable {P₁ P₂ B₁ B₂ : EuclideanSpace ℝ (Fin 2)} {Z₁ Z₂ : ℝ}

private noncomputable def castFeasibleTrajectory (hP : P₁ = P₂) (hZ : Z₁ = Z₂) (hB : B₁ = B₂)
    (γ : FeasibleTrajectory p W DTM P₁ Z₁ B₁) : FeasibleTrajectory p W DTM P₂ Z₂ B₂ := by
  subst hP; subst hZ; subst hB; exact γ

private lemma castFeasibleTrajectory_cost (hP : P₁ = P₂) (hZ : Z₁ = Z₂) (hB : B₁ = B₂)
    (γ : FeasibleTrajectory p W DTM P₁ Z₁ B₁) :
    (castFeasibleTrajectory hP hZ hB γ).cost = γ.cost := by subst hP; subst hZ; subst hB; rfl
private lemma castFeasibleTrajectory_t_f (hP : P₁ = P₂) (hZ : Z₁ = Z₂) (hB : B₁ = B₂)
    (γ : FeasibleTrajectory p W DTM P₁ Z₁ B₁) :
    (castFeasibleTrajectory hP hZ hB γ).t_f = γ.t_f := by subst hP; subst hZ; subst hB; rfl
private lemma castFeasibleTrajectory_pos (hP : P₁ = P₂) (hZ : Z₁ = Z₂) (hB : B₁ = B₂)
    (γ : FeasibleTrajectory p W DTM P₁ Z₁ B₁) (t : ℝ) :
    (castFeasibleTrajectory hP hZ hB γ).pos t = γ.pos t := by subst hP; subst hZ; subst hB; rfl
private lemma castFeasibleTrajectory_altLossAt (hP : P₁ = P₂) (hZ : Z₁ = Z₂) (hB : B₁ = B₂)
    (γ : FeasibleTrajectory p W DTM P₁ Z₁ B₁) (t : ℝ) :
    (castFeasibleTrajectory hP hZ hB γ).altLossAt t = γ.altLossAt t := by
  subst hP; subst hZ; subst hB; rfl
private lemma castFeasibleTrajectory_isALO (hP : P₁ = P₂) (hZ : Z₁ = Z₂) (hB : B₁ = B₂)
    {γ : FeasibleTrajectory p W DTM P₁ Z₁ B₁} (hALO : IsALOTrajectory γ) :
    IsALOTrajectory (castFeasibleTrajectory hP hZ hB γ) := by
  subst hP; subst hZ; subst hB; exact hALO

end CastTrajectory

/-- Theorem 4 (`thrm:ALO_trajectoryExistence`): if a global ALO trajectory `γ` exists from
`(P_A, Z_A)` to `P_B` and all intermediate local free spaces along `γ` are non-pinched polygonal
with standard FTPs in a finite set `S`, then the search graph `G = (V_r, E)` contains a directed
path from `(P_A, 0)` to `(P_B, γ.cost)`. -/
theorem theorem4_aloTrajectoryExistence {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
    {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {P_A P_B : EuclideanSpace ℝ (Fin 2)} {Z_A : ℝ}
    (hW : ‖W‖ < p.V_max)
    (γ : FeasibleTrajectory p W DTM P_A Z_A P_B) (hALO : IsALOTrajectory γ)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (hPA : P_A ∈ S) (hPB : P_B ∈ S)
    (hS_step : ∀ P ∈ S, ∀ d ∈ Set.Icc (0 : ℝ) γ.cost,
      ¬ DirectlyReachable (p.freeSpace W DTM P (Z_A + d)) P P_B →
        IsNonPinchedPolygonal (p.freeSpace W DTM P (Z_A + d)) ∧
        ∀ Q, IsStandardFTP (p.freeSpace W DTM P (Z_A + d)) P Q → Q ∈ S) :
    Nonempty (Quiver.Path (⟨P_A, 0⟩ : SearchVertex p W DTM Z_A P_B) ⟨P_B, γ.cost⟩) := by
  obtain ⟨c_min, hc_pos, hc_bound⟩ := exists_min_step_altLoss p hW S
  have hInd : ∀ k : ℕ, ∀ P ∈ S, ∀ d ∈ Set.Icc (0 : ℝ) γ.cost,
      ∀ σ : FeasibleTrajectory p W DTM P (Z_A + d) P_B, IsALOTrajectory σ →
      d + σ.cost = γ.cost → Nat.floor ((γ.cost - d) / c_min) ≤ k →
      Nonempty (Quiver.Path (⟨P, d⟩ : SearchVertex p W DTM Z_A P_B) ⟨P_B, γ.cost⟩) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro P hP d hd σ hσ_ALO hd_sum hfloor
      by_cases hPPB : P = P_B
      · subst hPPB
        have hP_free : P ∈ p.freeSpace W DTM P (Z_A + d) := by
          have h0 := σ.pos_mem_freeSpace hW ⟨le_rfl, σ.ht_f⟩; rwa [σ.pos_zero] at h0
        have hcost0 : σ.cost = 0 := by
          have h := (theorem1_directlyReachable_alo hW
            (directlyReachable_self_iff.mpr hP_free)).2 σ hσ_ALO
          rwa [sub_self, p.aloManifold_zero] at h
        obtain rfl : d = γ.cost := by linarith
        exact ⟨Quiver.Path.nil⟩
      · by_cases hreach : DirectlyReachable (p.freeSpace W DTM P (Z_A + d)) P P_B
        · have hcost : σ.cost = p.aloManifold W (P_B - P) :=
            (theorem1_directlyReachable_alo hW hreach).2 σ hσ_ALO
          have hedge : SearchEdge p W DTM Z_A P_B ⟨P, d⟩ ⟨P_B, γ.cost⟩ := by
            refine ⟨hPPB, ?_, by linarith⟩
            rw [expandSuccs_def,
              (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h => (h hreach).elim]
            exact Set.mem_singleton P_B
          exact ⟨Quiver.Path.nil.cons ⟨hedge⟩⟩
        · obtain ⟨hpoly, hFTP_S⟩ := hS_step P hP d hd hreach
          obtain ⟨P_T, hFTP, hseg⟩ := theorem2_tangentToObstacle hW hpoly hreach σ hσ_ALO
          have hPT_S : P_T ∈ S := hFTP_S P_T hFTP
          rw [hasFixedHeadingSegmentTo_def] at hseg
          obtain ⟨t_T, ht_T, hpos_T, halt_T, _, _, _⟩ := hseg
          set d' := d + p.aloManifold W (P_T - P)
          have hZ_eq : Z_A + d + σ.altLossAt t_T = Z_A + d' := by dsimp [d']; linarith
          let σ' := castFeasibleTrajectory hpos_T hZ_eq rfl (σ.suffix ht_T)
          have hσ'_ALO := castFeasibleTrajectory_isALO hpos_T hZ_eq rfl (hσ_ALO.suffix_isALO ht_T)
          have hσ'_cost : σ'.cost = σ.cost - p.aloManifold W (P_T - P) := by
            rw [castFeasibleTrajectory_cost, FeasibleTrajectory.suffix_cost, halt_T]
          have hσ'_nonneg : 0 ≤ σ'.cost :=
            le_trans (p.aloManifold_nonneg hW _)
              (theorem1_freeSpace_lower_bound hW σ'.toFreeSpaceTrajectory)
          have hd'_sum : d' + σ'.cost = γ.cost := by dsimp [d']; linarith
          have hd'_le : d' ≤ γ.cost := by linarith
          have hstep_ge := hc_bound P hP P_T hPT_S hFTP.ne_source.symm
          have hdiv_nonneg : 0 ≤ (γ.cost - d') / c_min :=
            div_nonneg (sub_nonneg.mpr hd'_le) (le_of_lt hc_pos)
          have hdiv_add : (γ.cost - d') / c_min + 1 ≤ (γ.cost - d) / c_min := by
            rw [show (γ.cost - d') / c_min + 1 = (γ.cost - d' + c_min) / c_min by
              field_simp [ne_of_gt hc_pos]]
            exact div_le_div_of_nonneg_right (by dsimp [d']; linarith) (le_of_lt hc_pos)
          have hlt_k : Nat.floor ((γ.cost - d') / c_min) < k := by
            have := (Nat.floor_add_one hdiv_nonneg).symm; have := Nat.floor_mono hdiv_add; omega
          obtain ⟨π_tail⟩ := ih (Nat.floor ((γ.cost - d') / c_min)) hlt_k P_T hPT_S d'
            ⟨add_nonneg hd.1 (p.aloManifold_nonneg hW (P_T - P)), hd'_le⟩ σ' hσ'_ALO hd'_sum le_rfl
          have hedge : SearchEdge p W DTM Z_A P_B ⟨P, d⟩ ⟨P_T, d'⟩ := by
            refine ⟨hPPB, ?_, rfl⟩
            rw [expandSuccs_def,
              (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h => (hreach h).elim]
            exact hFTP
          exact ⟨(Quiver.Path.nil.cons (⟨hedge⟩ :
            (⟨P, d⟩ : SearchVertex p W DTM Z_A P_B) ⟶ ⟨P_T, d'⟩)).comp π_tail⟩
  have hγ_nonneg : 0 ≤ γ.cost :=
    le_trans (p.aloManifold_nonneg hW _) (theorem1_freeSpace_lower_bound hW γ.toFreeSpaceTrajectory)
  let σ₀ := castFeasibleTrajectory rfl (add_zero Z_A).symm rfl γ
  have hσ₀_cost : σ₀.cost = γ.cost := castFeasibleTrajectory_cost rfl (add_zero Z_A).symm rfl γ
  exact hInd (Nat.floor ((γ.cost - 0) / c_min)) P_A hPA 0 ⟨le_rfl, hγ_nonneg⟩ σ₀
    (castFeasibleTrajectory_isALO rfl (add_zero Z_A).symm rfl hALO) (by linarith) le_rfl

/-! ### 3. A* Heuristic Consistency and Admissibility -/

/-- A* heuristic function `h(v) = M(P_B - v.pos)`: the free-space minimal altitude loss from
`v.pos` to the landing site `P_B` (Section III.D, Algorithm 1). -/
noncomputable def aloHeuristic (p : AircraftParams) (W P_B : EuclideanSpace ℝ (Fin 2))
    {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {Z_A : ℝ} (v : SearchVertex p W DTM Z_A P_B) : ℝ :=
  p.aloManifold W (P_B - v.pos)

/-- Definitional unfolding of `aloHeuristic`. -/
theorem aloHeuristic_def (p : AircraftParams) (W P_B : EuclideanSpace ℝ (Fin 2))
    {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {Z_A : ℝ} (v : SearchVertex p W DTM Z_A P_B) :
    aloHeuristic p W P_B v = p.aloManifold W (P_B - v.pos) := by rfl

section HeuristicProps
variable {p : AircraftParams} {W P_B : EuclideanSpace ℝ (Fin 2)}
variable {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {Z_A : ℝ}

/-- The heuristic vanishes at any goal vertex (`v.pos = P_B`). -/
@[simp]
theorem aloHeuristic_goal {v : SearchVertex p W DTM Z_A P_B} (h : v.pos = P_B) :
    aloHeuristic p W P_B v = 0 := by rw [aloHeuristic_def, h, sub_self, p.aloManifold_zero]

/-- Consistency (monotonicity) of `aloHeuristic`: for every directed search-graph edge `u ⟶ v`,
`h(u) ≤ c(u, v) + h(v)`. -/
theorem aloHeuristic_consistent (hW : ‖W‖ < p.V_max) {u v : SearchVertex p W DTM Z_A P_B}
    (e : u ⟶ v) : aloHeuristic p W P_B u ≤ searchEdgeCost e + aloHeuristic p W P_B v := by
  rw [aloHeuristic_def, searchEdgeCost_def, aloHeuristic_def]
  have hsum : (v.pos - u.pos) + (P_B - v.pos) = P_B - u.pos := by abel
  rw [← hsum]; exact p.aloManifold_add_le hW (v.pos - u.pos) (P_B - v.pos)

/-- `-aloHeuristic` is a canonical feasible potential on the search graph in the sense of
`PaperLib.Optimization.Combinatorial.ShortestPath`. -/
theorem neg_aloHeuristic_isFeasiblePotential (hW : ‖W‖ < p.V_max) :
    Quiver.IsFeasiblePotential
      (searchEdgeCost (p := p) (W := W) (DTM := DTM) (Z_A := Z_A) (P_B := P_B))
      (fun v => -aloHeuristic p W P_B v) := by
  rw [Quiver.isFeasiblePotential_iff]; intro u v e; linarith [aloHeuristic_consistent hW e]

/-- Graph admissibility of `aloHeuristic`: for every directed path `π` from `u` to a goal
vertex `v` (`v.pos = P_B`), `h(u) ≤ π.addWeight searchEdgeCost`. -/
theorem aloHeuristic_admissible_graph (hW : ‖W‖ < p.V_max) {u v : SearchVertex p W DTM Z_A P_B}
    (π : Quiver.Path u v) (hv : v.pos = P_B) :
    aloHeuristic p W P_B u ≤ π.addWeight searchEdgeCost := by
  have h := (neg_aloHeuristic_isFeasiblePotential (DTM := DTM) (Z_A := Z_A) hW).sub_le_addWeight π
  simp only [aloHeuristic_goal hv, neg_zero, zero_sub, neg_neg] at h; exact h

/-- Continuous-trajectory admissibility of `aloHeuristic`: `h(u)` underestimates the altitude
loss of every continuous feasible trajectory from `(u.pos, Z_A + u.altLoss)` to `P_B`. -/
theorem aloHeuristic_admissible_continuous (hW : ‖W‖ < p.V_max) (u : SearchVertex p W DTM Z_A P_B)
    (γ : FeasibleTrajectory p W DTM u.pos (Z_A + u.altLoss) P_B) :
    aloHeuristic p W P_B u ≤ γ.cost :=
  theorem1_freeSpace_lower_bound hW γ.toFreeSpaceTrajectory

end HeuristicProps

/-! ### 4. Concrete A* Search Algorithm (Algorithms 1–2) and Theorem 5 -/

/-- Concrete finite-branching A* search problem with target-cost cutoff pruning
(modeling Algorithm 1 of `arXiv:2304.06499v1`). -/
structure AStarInstance (V : Type*) [DecidableEq V] where
  /-- Initial search vertex. -/
  start : V
  /-- Set of goal vertices. -/
  goal : Set V
  /-- Decidability of goal membership. -/
  [decGoal : DecidablePred (· ∈ goal)]
  /-- Finite successor set for each vertex. -/
  succs : V → Finset V
  /-- Nonnegative edge cost function. -/
  edgeCost : V → V → ℝ
  /-- Heuristic lower-bound estimate to the goal. -/
  h : V → ℝ
  /-- Upper bound on admissible total path cost (Algorithm 1 Line 10: `f(v) > cutoff`). -/
  cutoff : ℝ

/-- Consistency and nonnegativity conditions for an `AStarInstance`. -/
structure IsConsistentAStar {V : Type*} [DecidableEq V] (inst : AStarInstance V) : Prop where
  /-- The heuristic is everywhere nonnegative. -/
  h_nonneg : ∀ v, 0 ≤ inst.h v
  /-- The heuristic vanishes on goal vertices. -/
  h_goal : ∀ v ∈ inst.goal, inst.h v = 0
  /-- All graph edge costs are nonnegative. -/
  cost_nonneg : ∀ u v, v ∈ inst.succs u → 0 ≤ inst.edgeCost u v
  /-- The heuristic satisfies the triangle inequality along every directed edge. -/
  h_consistent : ∀ u v, v ∈ inst.succs u → inst.h u ≤ inst.edgeCost u v + inst.h v

/-- Valid directed path in an `AStarInstance` starting at `u` and ending at `v`. -/
inductive ValidAStarPath {V : Type*} [DecidableEq V] (inst : AStarInstance V) :
    V → V → List V → Prop
  | single (u : V) : ValidAStarPath inst u u [u]
  | cons {u w v : V} {rest : List V} (hEdge : w ∈ inst.succs u)
      (hRest : ValidAStarPath inst w v rest) : ValidAStarPath inst u v (u :: rest)

/-- Mutable search state of Algorithm 1 (`OPEN`, `CLOSED`, `g`, `parent`). -/
structure AStarState (V : Type*) where
  /-- Frontier vertices awaiting expansion (`OPEN`). -/
  openSet : Finset V
  /-- Expanded vertices whose minimal cost has been determined (`CLOSED`). -/
  closedSet : Finset V
  /-- Best path cost discovered so far to each vertex (`g`). -/
  gVal : V → ℝ
  /-- Predecessor pointer for optimal path reconstruction (`parent`). -/
  parent : V → Option V

/-- Output of Algorithm 1: either `failure` or `success cost path`. -/
inductive AStarResult (V : Type*) where
  /-- No admissible goal path exists within the cost cutoff. -/
  | failure
  /-- An optimal goal path was found with cost `cost` and vertex sequence `path`. -/
  | success (cost : ℝ) (path : List V)

section AStarDefs
variable {V : Type*} [DecidableEq V]

/-- Total additive edge cost of a vertex list in an `AStarInstance`. -/
def pathCost (inst : AStarInstance V) : List V → ℝ
  | [] => 0
  | [_] => 0
  | u :: w :: rest => inst.edgeCost u w + pathCost inst (w :: rest)

/-- Definitional unfolding of `pathCost` on empty list. -/
@[simp] theorem pathCost_nil (inst : AStarInstance V) : pathCost inst [] = 0 := by rfl

/-- Definitional unfolding of `pathCost` on singleton list. -/
@[simp] theorem pathCost_singleton (inst : AStarInstance V) (u : V) :
    pathCost inst [u] = 0 := by rfl

/-- Definitional unfolding of `pathCost` on a path with at least two vertices. -/
@[simp] theorem pathCost_cons_cons (inst : AStarInstance V) (u w : V) (rest : List V) :
    pathCost inst (u :: w :: rest) = inst.edgeCost u w + pathCost inst (w :: rest) := by rfl

/-- Appending a single valid edge `(w, v)` to the end of a `ValidAStarPath`. -/
theorem ValidAStarPath.snoc {inst : AStarInstance V} {u w v : V} {path : List V}
    (hp : ValidAStarPath inst u w path) (he : v ∈ inst.succs w) :
    ValidAStarPath inst u v (path ++ [v]) := by
  induction hp with
  | single _ => exact ValidAStarPath.cons he (ValidAStarPath.single v)
  | cons hEdge _ ih => exact ValidAStarPath.cons hEdge (ih he)

/-- Cost of a valid path extended by a single final edge `(w, v)`. -/
theorem ValidAStarPath.pathCost_snoc {inst : AStarInstance V} {u w v : V} {path : List V}
    (hp : ValidAStarPath inst u w path) :
    pathCost inst (path ++ [v]) = pathCost inst path + inst.edgeCost w v := by
  induction hp with
  | single _ => simp
  | @cons _ _ _ _ _ hRest ih =>
    cases hRest with
    | single _ => simp
    | cons _ _ => simp only [List.cons_append, pathCost_cons_cons] at ih ⊢; linarith

/-- Heuristic consistency along any `ValidAStarPath`: `h(u) ≤ pathCost path + h(v)`. -/
theorem IsConsistentAStar.h_le_pathCost_add {inst : AStarInstance V} (hc : IsConsistentAStar inst)
    {u v : V} {path : List V} (hp : ValidAStarPath inst u v path) :
    inst.h u ≤ pathCost inst path + inst.h v := by
  induction hp with
  | single _ => simp
  | @cons a b _ _ hEdge hRest ih =>
    have hstep := hc.h_consistent a b hEdge
    cases hRest with
    | single _ => simp only [pathCost_cons_cons, pathCost_singleton, add_zero] at ih ⊢; linarith
    | cons _ _ => simp only [pathCost_cons_cons] at ih ⊢; linarith

/-- Evaluation score `f(v) = g(v) + h(v)` in Algorithm 1. -/
def aStarFVal (inst : AStarInstance V) (s : AStarState V) (v : V) : ℝ := s.gVal v + inst.h v

/-- Definitional unfolding of `aStarFVal`. -/
theorem aStarFVal_def (inst : AStarInstance V) (s : AStarState V) (v : V) :
    aStarFVal inst s v = s.gVal v + inst.h v := by rfl

/-- Initial state of Algorithm 1 (Lines 2–5): `OPEN = {start}`, `CLOSED = ∅`, `g(start) = 0`,
`parent = none`. -/
def aStarInit (inst : AStarInstance V) : AStarState V where
  openSet := {inst.start}; closedSet := ∅; gVal := fun _ => 0; parent := fun _ => none

/-- Definitional unfolding of `aStarInit`. -/
theorem aStarInit_def (inst : AStarInstance V) :
    aStarInit inst =
      { openSet := {inst.start}, closedSet := ∅, gVal := fun _ => 0, parent := fun _ => none } :=
  by rfl

/-- Backward parent-pointer reconstruction (`Optimal-Path`, Algorithm 1 Lines 20–25) with
explicit step budget `fuel`. -/
def reconstructPath (parent : V → Option V) (start : V) : V → ℕ → List V
  | cur, 0 => [cur]
  | cur, n + 1 =>
      if cur = start then [cur]
      else match parent cur with
        | none => [cur]
        | some p => reconstructPath parent start p n ++ [cur]

/-- Definitional unfolding of `reconstructPath` at fuel `0`. -/
theorem reconstructPath_zero (parent : V → Option V) (start cur : V) :
    reconstructPath parent start cur 0 = [cur] := by rfl

/-- Definitional unfolding of `reconstructPath` at successor fuel. -/
theorem reconstructPath_succ (parent : V → Option V) (start cur : V) (n : ℕ) :
    reconstructPath parent start cur (n + 1) =
      if cur = start then [cur]
      else match parent cur with
        | none => [cur]
        | some p => reconstructPath parent start p n ++ [cur] := by rfl

/-- Vertex in `s.openSet` minimizing the A* evaluation score `aStarFVal inst s`. -/
noncomputable def aStarMinVertex (inst : AStarInstance V) (s : AStarState V)
    (hopen : s.openSet.Nonempty) : V :=
  (s.openSet.exists_min_image (aStarFVal inst s) hopen).choose

/-- Definitional unfolding of `aStarMinVertex`. -/
theorem aStarMinVertex_def (inst : AStarInstance V) (s : AStarState V)
    (hopen : s.openSet.Nonempty) :
    aStarMinVertex inst s hopen =
      (s.openSet.exists_min_image (aStarFVal inst s) hopen).choose := by rfl

/-- Next A* state obtained by moving `v` from `OPEN` to `CLOSED` and relaxing all unclosed
successors of `v` (Algorithm 1 Lines 9, 12–18). -/
noncomputable def aStarExpandState (inst : AStarInstance V) (s : AStarState V) (v : V) :
    AStarState V :=
  let open1 := s.openSet.erase v
  let closed1 := insert v s.closedSet
  let newSuccs := (inst.succs v).filter (fun w => w ∉ closed1)
  let shouldRelax (w : V) : Prop :=
    w ∈ newSuccs ∧ (w ∉ open1 ∨ s.gVal v + inst.edgeCost v w < s.gVal w)
  { openSet := open1 ∪ newSuccs, closedSet := closed1
    gVal := fun w =>
      @ite _ (shouldRelax w) (Classical.propDecidable _) (s.gVal v + inst.edgeCost v w) (s.gVal w)
    parent := fun w => @ite _ (shouldRelax w) (Classical.propDecidable _) (some v) (s.parent w) }

/-- Definitional unfolding of `aStarExpandState`. -/
theorem aStarExpandState_def (inst : AStarInstance V) (s : AStarState V) (v : V) :
    aStarExpandState inst s v =
      let open1 := s.openSet.erase v
      let closed1 := insert v s.closedSet
      let newSuccs := (inst.succs v).filter (fun w => w ∉ closed1)
      let shouldRelax (w : V) : Prop :=
        w ∈ newSuccs ∧ (w ∉ open1 ∨ s.gVal v + inst.edgeCost v w < s.gVal w)
      { openSet := open1 ∪ newSuccs, closedSet := closed1
        gVal := fun w => @ite _ (shouldRelax w) (Classical.propDecidable _)
          (s.gVal v + inst.edgeCost v w) (s.gVal w)
        parent := fun w =>
          @ite _ (shouldRelax w) (Classical.propDecidable _) (some v) (s.parent w) } := by rfl

/-- Single iteration of the Algorithm 1 main loop (Lines 7–18): pop a minimum-`f` vertex from
`OPEN`, move it to `CLOSED`, check the ground-level cutoff (Line 10) and goal test (Line 11),
and relax all unclosed successors (Lines 12–18). -/
noncomputable def aStarStep (inst : AStarInstance V) (s : AStarState V) :
    Sum (AStarResult V) (AStarState V) :=
  @dite _ s.openSet.Nonempty (Classical.propDecidable _)
    (fun hopen => @ite _ (inst.cutoff < aStarFVal inst s (aStarMinVertex inst s hopen))
      (Classical.propDecidable _) (Sum.inl .failure)
      (@ite _ (aStarMinVertex inst s hopen ∈ inst.goal) (inst.decGoal _)
        (Sum.inl (.success (s.gVal (aStarMinVertex inst s hopen))
          (reconstructPath s.parent inst.start (aStarMinVertex inst s hopen) s.closedSet.card)))
        (Sum.inr (aStarExpandState inst s (aStarMinVertex inst s hopen)))))
    (fun _ => Sum.inl .failure)

/-- Definitional unfolding of `aStarStep`. -/
theorem aStarStep_def (inst : AStarInstance V) (s : AStarState V) :
    aStarStep inst s =
      @dite _ s.openSet.Nonempty (Classical.propDecidable _)
        (fun hopen => @ite _ (inst.cutoff < aStarFVal inst s (aStarMinVertex inst s hopen))
          (Classical.propDecidable _) (Sum.inl .failure)
          (@ite _ (aStarMinVertex inst s hopen ∈ inst.goal) (inst.decGoal _)
            (Sum.inl (.success (s.gVal (aStarMinVertex inst s hopen))
              (reconstructPath s.parent inst.start (aStarMinVertex inst s hopen) s.closedSet.card)))
            (Sum.inr (aStarExpandState inst s (aStarMinVertex inst s hopen)))))
        (fun _ => Sum.inl .failure) := by rfl

/-- Bounded iteration of `aStarStep` for `n` steps (Algorithm 1 loop). -/
noncomputable def aStarRun (inst : AStarInstance V) : ℕ → AStarState V → Option (AStarResult V)
  | 0, _ => none
  | n + 1, s =>
    match aStarStep inst s with | Sum.inl res => some res | Sum.inr s' => aStarRun inst n s'

/-- Definitional unfolding of `aStarRun` at step budget `0`. -/
theorem aStarRun_zero (inst : AStarInstance V) (s : AStarState V) : aStarRun inst 0 s = none :=
  by rfl

/-- Definitional unfolding of `aStarRun` at successor step budget. -/
theorem aStarRun_succ (inst : AStarInstance V) (n : ℕ) (s : AStarState V) :
    aStarRun inst (n + 1) s =
      match aStarStep inst s with | Sum.inl res => some res | Sum.inr s' => aStarRun inst n s' :=
  by rfl

end AStarDefs

section AStarProofs

variable {V : Type*} [DecidableEq V]

private def ParentChainIn (parent : V → Option V) (S : Finset V) (start : V) : V → ℕ → Prop
  | u, 0 => u = start
  | u, k + 1 => u = start ∨ ∃ p ∈ S, parent u = some p ∧ ParentChainIn parent S start p k

omit [DecidableEq V] in
private lemma parentChainIn_mono {parent parent' : V → Option V} {S S' : Finset V}
    {start u : V} {k : ℕ} (hchain : ParentChainIn parent S start u k) (hsub : S ⊆ S')
    (hagree_S : ∀ y ∈ S, parent' y = parent y) (hagree_u : parent' u = parent u) :
    ParentChainIn parent' S' start u k := by
  induction k generalizing u with
  | zero => exact hchain
  | succ k ih =>
    rcases hchain with rfl | ⟨p, hpS, hpu, hpchain⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨p, hsub hpS, by rw [hagree_u, hpu], ih hpchain (hagree_S p hpS)⟩

private structure AStarInv (inst : AStarInstance V) (s : AStarState V) : Prop where
  disjoint : Disjoint s.openSet s.closedSet
  start_mem : inst.start ∈ s.openSet ∪ s.closedSet
  start_gVal : s.gVal inst.start = 0
  gVal_nonneg : ∀ u ∈ s.openSet ∪ s.closedSet, 0 ≤ s.gVal u
  no_goal_closed : ∀ u ∈ s.closedSet, u ∉ inst.goal
  closed_succs : ∀ u ∈ s.closedSet, ∀ w ∈ inst.succs u, w ∈ s.openSet ∪ s.closedSet
  closed_f_le_open : ∀ u ∈ s.closedSet, ∀ x ∈ s.openSet, aStarFVal inst s u ≤ aStarFVal inst s x
  closed_relax : ∀ u ∈ s.closedSet, ∀ w ∈ inst.succs u, s.gVal w ≤ s.gVal u + inst.edgeCost u w
  parent_edge : ∀ u ∈ s.openSet ∪ s.closedSet, u ≠ inst.start →
    ∃ p ∈ s.closedSet, s.parent u = some p ∧ u ∈ inst.succs p ∧
      s.gVal u = s.gVal p + inst.edgeCost p u
  parent_chain : ∀ u ∈ s.openSet ∪ s.closedSet,
    ∃ k ≤ s.closedSet.card, ParentChainIn s.parent s.closedSet inst.start u k

private lemma aStarInv_init (inst : AStarInstance V) : AStarInv inst (aStarInit inst) :=
  ⟨Finset.disjoint_empty_right _, by simp [aStarInit], rfl, fun _ _ => by simp [aStarInit],
    fun _ hu => by simp [aStarInit] at hu, fun _ hu => by simp [aStarInit] at hu,
    fun _ hu => by simp [aStarInit] at hu, fun _ hu => by simp [aStarInit] at hu,
    fun _ hu hne => by
      simp only [aStarInit, Finset.union_empty, Finset.mem_singleton] at hu; exact (hne hu).elim,
    fun _ hu => by
      simp only [aStarInit, Finset.union_empty, Finset.mem_singleton] at hu; exact ⟨0, le_rfl, hu⟩⟩

private lemma reconstruct_of_parentChainIn {inst : AStarInstance V} {s : AStarState V}
    (hinv : AStarInv inst s) {u : V} {k : ℕ} (hu : u ∈ s.openSet ∪ s.closedSet)
    (hchain : ParentChainIn s.parent s.closedSet inst.start u k) :
    ∀ m ≥ k,
      ValidAStarPath inst inst.start u (reconstructPath s.parent inst.start u m) ∧
      pathCost inst (reconstructPath s.parent inst.start u m) = s.gVal u := by
  induction k generalizing u with
  | zero =>
    intro m _; subst hchain
    cases m with
    | zero => exact ⟨ValidAStarPath.single _, by simp [reconstructPath_zero, hinv.start_gVal]⟩
    | succ m' =>
      rw [reconstructPath_succ, ite_eq_left_iff.mpr fun h => (h rfl).elim]
      exact ⟨ValidAStarPath.single _, by simp [hinv.start_gVal]⟩
  | succ k ih =>
    intro m hm; obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    by_cases hstart : u = inst.start
    · subst hstart; rw [reconstructPath_succ, ite_eq_left_iff.mpr fun h => (h rfl).elim]
      exact ⟨ValidAStarPath.single _, by simp [hinv.start_gVal]⟩
    · rcases hchain with rfl | ⟨p, hpC, hpu, hpchain⟩
      · exact (hstart rfl).elim
      · obtain ⟨p', _, hpu', hEdge, hgEq⟩ := hinv.parent_edge u hu hstart
        rcases Option.some.inj (hpu'.symm.trans hpu) with rfl
        obtain ⟨hpath_p, hcost_p⟩ := ih (Finset.mem_union_right _ hpC) hpchain m' (by omega)
        rw [reconstructPath_succ, ite_eq_right_iff.mpr fun h => (hstart h).elim, hpu]
        exact ⟨hpath_p.snoc hEdge, by rw [hpath_p.pathCost_snoc, hcost_p, hgEq]⟩

private lemma aStarInv_reconstruct {inst : AStarInstance V} {s : AStarState V}
    (hinv : AStarInv inst s) {u : V} (hu : u ∈ s.openSet ∪ s.closedSet) :
    ValidAStarPath inst inst.start u (reconstructPath s.parent inst.start u s.closedSet.card) ∧
    pathCost inst (reconstructPath s.parent inst.start u s.closedSet.card) = s.gVal u := by
  obtain ⟨k, hk, hchain⟩ := hinv.parent_chain u hu
  exact reconstruct_of_parentChainIn hinv hu hchain s.closedSet.card hk

private lemma aStarInv_step {inst : AStarInstance V} (hc : IsConsistentAStar inst)
    {s s' : AStarState V} (hinv : AStarInv inst s) (hstep : aStarStep inst s = Sum.inr s') :
    AStarInv inst s' := by
  rw [aStarStep_def] at hstep; split_ifs at hstep with hopen hcut hgoal
  injection hstep with hs'; subst hs'; rw [aStarExpandState_def]
  set v := aStarMinVertex inst s hopen
  have hv_open : v ∈ s.openSet :=
    (s.openSet.exists_min_image (aStarFVal inst s) hopen).choose_spec.1
  have hv_min : ∀ x ∈ s.openSet, aStarFVal inst s v ≤ aStarFVal inst s x :=
    (s.openSet.exists_min_image (aStarFVal inst s) hopen).choose_spec.2
  have hv_notC : v ∉ s.closedSet := Finset.disjoint_left.mp hinv.disjoint hv_open
  set open1 := s.openSet.erase v
  set closed1 := insert v s.closedSet
  set newSuccs := (inst.succs v).filter (fun w => w ∉ closed1)
  let shouldRelax (w : V) : Prop :=
    w ∈ newSuccs ∧ (w ∉ open1 ∨ s.gVal v + inst.edgeCost v w < s.gVal w)
  have hclosed1_card : closed1.card = s.closedSet.card + 1 := Finset.card_insert_of_notMem hv_notC
  have hnotRelax_closed : ∀ x ∈ closed1, ¬ shouldRelax x := fun x hx hr =>
    (Finset.mem_filter.mp hr.1).2 hx
  have hmem_union : ∀ x, x ∈ (open1 ∪ newSuccs) ∪ closed1 ↔
      x ∈ s.openSet ∪ s.closedSet ∨ x ∈ newSuccs := fun x => by
    by_cases hxv : x = v
    · subst hxv; simp [closed1, hv_open]
    · simp only [Finset.mem_union, open1, closed1, Finset.mem_erase, Finset.mem_insert, hxv,
        ne_eq, not_false_eq_true, true_and, false_or]; tauto
  have hnotRelax_in_old : ∀ x, x ∈ (open1 ∪ newSuccs) ∪ closed1 → ¬ shouldRelax x →
      x ∈ s.openSet ∪ s.closedSet := fun x hx hnr => by
    rcases (hmem_union x).mp hx with hold | hnew
    · exact hold
    · by_cases ho1 : x ∈ open1
      · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase ho1)
      · exact (hnr ⟨hnew, Or.inl ho1⟩).elim
  have hv_g_nonneg : 0 ≤ s.gVal v := hinv.gVal_nonneg v (Finset.mem_union_left _ hv_open)
  have hnotRelax_start : ¬ shouldRelax inst.start := fun hr => by
    have hnotC1 : inst.start ∉ closed1 := (Finset.mem_filter.mp hr.1).2
    have hne_v : inst.start ≠ v := fun h => hnotC1 (Finset.mem_insert.mpr (Or.inl h))
    have hnotC : inst.start ∉ s.closedSet := fun h => hnotC1 (Finset.mem_insert.mpr (Or.inr h))
    have hopen_s : inst.start ∈ s.openSet :=
      (Finset.mem_union.mp hinv.start_mem).resolve_right hnotC
    rcases hr.2 with hno1 | hlt
    · exact hno1 (Finset.mem_erase.mpr ⟨hne_v, hopen_s⟩)
    · linarith [hinv.start_gVal, hc.cost_nonneg v inst.start (Finset.mem_filter.mp hr.1).1]
  have hgu_closed : ∀ u ∈ closed1, (@ite _ (shouldRelax u) (Classical.propDecidable _)
      (s.gVal v + inst.edgeCost v u) (s.gVal u)) = s.gVal u := fun u hu =>
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h =>
      (hnotRelax_closed u hu h).elim
  refine ⟨?_, (hmem_union inst.start).mpr (Or.inl hinv.start_mem), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro x hx hxC
    rcases Finset.mem_union.mp hx with ho1 | hnew
    · rcases Finset.mem_insert.mp hxC with rfl | hC
      · exact (Finset.mem_erase.mp ho1).1 rfl
      · exact Finset.disjoint_left.mp hinv.disjoint (Finset.mem_of_mem_erase ho1) hC
    · exact (Finset.mem_filter.mp hnew).2 hxC
  · dsimp only
    exact ((@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hr =>
      (hnotRelax_start hr).elim).trans hinv.start_gVal
  · intro u hu; dsimp only; split_ifs with hr
    · exact add_nonneg hv_g_nonneg (hc.cost_nonneg v u (Finset.mem_filter.mp hr.1).1)
    · exact hinv.gVal_nonneg u (hnotRelax_in_old u hu hr)
  · intro u hu; rcases Finset.mem_insert.mp hu with rfl | huC
    · exact hgoal
    · exact hinv.no_goal_closed u huC
  · intro u hu w hw; rcases Finset.mem_insert.mp hu with rfl | huC
    · by_cases hwC : w ∈ closed1
      · exact Finset.mem_union_right _ hwC
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hwC⟩))
    · exact (hmem_union w).mpr (Or.inl (hinv.closed_succs u huC w hw))
  · intro u hu x hx; rw [aStarFVal_def, aStarFVal_def]; dsimp only; rw [hgu_closed u hu]
    have huf_le_vf : aStarFVal inst s u ≤ aStarFVal inst s v := by
      rcases Finset.mem_insert.mp hu with rfl | huC
      · exact le_rfl
      · exact hinv.closed_f_le_open u huC v hv_open
    rw [aStarFVal_def, aStarFVal_def] at huf_le_vf; split_ifs with hrx
    · linarith [hc.h_consistent v x (Finset.mem_filter.mp hrx.1).1]
    · have hx_o1 : x ∈ open1 := by
        rcases Finset.mem_union.mp hx with ho1 | hnew
        · exact ho1
        · by_contra hno1; exact hrx ⟨hnew, Or.inl hno1⟩
      have hvf_le_xf := hv_min x (Finset.mem_of_mem_erase hx_o1)
      rw [aStarFVal_def, aStarFVal_def] at hvf_le_xf; linarith
  · intro u hu w hw; dsimp only; rw [hgu_closed u hu]; split_ifs with hrw
    · rcases Finset.mem_insert.mp hu with rfl | huC
      · exact le_rfl
      · have hw_notC1 : w ∉ closed1 := (Finset.mem_filter.mp hrw.1).2
        have hw_o1 : w ∈ open1 := by
          rcases Finset.mem_union.mp (hinv.closed_succs u huC w hw) with h | h
          · exact Finset.mem_erase.mpr ⟨fun heq => hw_notC1 (heq ▸ Finset.mem_insert_self v _), h⟩
          · exact (hw_notC1 (Finset.mem_insert_of_mem h)).elim
        rcases hrw.2 with hno1 | hlt
        · exact (hno1 hw_o1).elim
        · linarith [hinv.closed_relax u huC w hw]
    · rcases Finset.mem_insert.mp hu with rfl | huC
      · by_cases hwC : w ∈ closed1
        · rcases Finset.mem_insert.mp hwC with rfl | hwC'
          · linarith [hc.cost_nonneg v v hw]
          · have hwf := hinv.closed_f_le_open w hwC' v hv_open
            rw [aStarFVal_def, aStarFVal_def] at hwf; linarith [hc.h_consistent v w hw]
        · have hw_new : w ∈ newSuccs := Finset.mem_filter.mpr ⟨hw, hwC⟩
          have hw_o1 : w ∈ open1 := by by_contra hno1; exact hrw ⟨hw_new, Or.inl hno1⟩
          by_contra hgt; push Not at hgt; exact hrw ⟨hw_new, Or.inr hgt⟩
      · exact hinv.closed_relax u huC w hw
  · intro u hu hne; dsimp only; split_ifs with hr
    · refine ⟨v, Finset.mem_insert_self v s.closedSet, rfl, (Finset.mem_filter.mp hr.1).1, ?_⟩
      rw [hgu_closed v (Finset.mem_insert_self v _)]
    · obtain ⟨p, hpC, hpu, hEdge, hgEq⟩ := hinv.parent_edge u (hnotRelax_in_old u hu hr) hne
      refine ⟨p, Finset.mem_insert_of_mem hpC, hpu, hEdge, ?_⟩
      rw [hgu_closed p (Finset.mem_insert_of_mem hpC)]; exact hgEq
  · intro u hu; dsimp only
    have hsub : s.closedSet ⊆ closed1 := Finset.subset_insert v s.closedSet
    have hagree_S : ∀ y ∈ s.closedSet,
        (@ite _ (shouldRelax y) (Classical.propDecidable _) (some v) (s.parent y)) = s.parent y :=
      fun y hy => (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h =>
        (hnotRelax_closed y (hsub hy) h).elim
    by_cases hr : shouldRelax u
    · obtain ⟨k, hk, hchain_v⟩ := hinv.parent_chain v (Finset.mem_union_left _ hv_open)
      have hagree_v : (@ite _ (shouldRelax v) (Classical.propDecidable _) (some v) (s.parent v)) =
          s.parent v := (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h =>
        (hnotRelax_closed v (Finset.mem_insert_self v _) h).elim
      refine ⟨k + 1, by omega, Or.inr ⟨v, Finset.mem_insert_self v _,
        (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h => (h hr).elim,
        parentChainIn_mono hchain_v hsub hagree_S hagree_v⟩⟩
    · obtain ⟨k, hk, hchain_u⟩ := hinv.parent_chain u (hnotRelax_in_old u hu hr)
      have hagree_u : (@ite _ (shouldRelax u) (Classical.propDecidable _) (some v) (s.parent u)) =
          s.parent u :=
        (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h => (hr h).elim
      exact ⟨k, by omega, parentChainIn_mono hchain_u hsub hagree_S hagree_u⟩

private lemma exists_open_on_path_from_closed {inst : AStarInstance V}
    (hc : IsConsistentAStar inst) {s : AStarState V} (hinv : AStarInv inst s)
    {u t : V} {path : List V} (hp : ValidAStarPath inst u t path)
    (hu : u ∈ s.openSet ∪ s.closedSet) (ht : t ∉ s.closedSet) :
    ∃ x ∈ s.openSet, aStarFVal inst s x ≤ s.gVal u + pathCost inst path + inst.h t := by
  induction hp with
  | single a =>
    rcases Finset.mem_union.mp hu with h | h
    · exact ⟨a, h, by rw [aStarFVal_def, pathCost_singleton, add_zero]⟩
    · exact (ht h).elim
  | @cons a b c rest hEdge hRest ih =>
    by_cases haC : a ∈ s.closedSet
    · obtain ⟨x, hx_open, hxf⟩ := ih (hinv.closed_succs a haC b hEdge) ht
      have hrel := hinv.closed_relax a haC b hEdge
      refine ⟨x, hx_open, ?_⟩
      cases hRest with
      | single _ => simp only [pathCost_cons_cons, pathCost_singleton, add_zero] at hxf ⊢; linarith
      | cons _ _ => simp only [pathCost_cons_cons] at hxf ⊢; linarith
    · rcases Finset.mem_union.mp hu with h | h
      · have hcons := hc.h_le_pathCost_add (ValidAStarPath.cons hEdge hRest)
        exact ⟨a, h, by rw [aStarFVal_def]; linarith⟩
      · exact (haC h).elim

private lemma exists_open_on_goal_path {inst : AStarInstance V}
    (hc : IsConsistentAStar inst) {s : AStarState V} (hinv : AStarInv inst s)
    {t : V} {path : List V} (hp : ValidAStarPath inst inst.start t path) (ht : t ∈ inst.goal) :
    ∃ x ∈ s.openSet, aStarFVal inst s x ≤ pathCost inst path := by
  obtain ⟨x, hx_open, hxf⟩ := exists_open_on_path_from_closed hc hinv hp hinv.start_mem
    (fun hC => hinv.no_goal_closed t hC ht)
  rw [hinv.start_gVal, zero_add, hc.h_goal t ht, add_zero] at hxf
  exact ⟨x, hx_open, hxf⟩

private lemma aStar_terminates_aux (inst : AStarInstance V) (V_r : Finset V)
    (hReach : ∀ v path, ValidAStarPath inst inst.start v path → v ∈ V_r) :
    ∀ n : ℕ, ∀ s : AStarState V, Disjoint s.openSet s.closedSet →
      (∀ u ∈ s.openSet ∪ s.closedSet, ∃ path, ValidAStarPath inst inst.start u path) →
      V_r.card < s.closedSet.card + n → ∃ res, aStarRun inst n s = some res := by
  intro n; induction n with
  | zero =>
    intro s _ hreach_s hcard
    have hsub : s.closedSet ⊆ V_r := fun u hu =>
      let ⟨path, hp⟩ := hreach_s u (Finset.mem_union_right _ hu); hReach u path hp
    have := Finset.card_le_card hsub; omega
  | succ n ih =>
    intro s hdisj hreach_s hcard
    rw [aStarRun_succ]
    cases hstep : aStarStep inst s with
    | inl res => exact ⟨res, rfl⟩
    | inr s' =>
      rw [aStarStep_def] at hstep; split_ifs at hstep with hopen hcut hgoal
      injection hstep with hs'; subst hs'; rw [aStarExpandState_def]
      set v := aStarMinVertex inst s hopen
      have hv_open : v ∈ s.openSet :=
        (s.openSet.exists_min_image (aStarFVal inst s) hopen).choose_spec.1
      have hv_notC : v ∉ s.closedSet := Finset.disjoint_left.mp hdisj hv_open
      have hdisj' : Disjoint (s.openSet.erase v ∪ (inst.succs v).filter (fun w =>
          w ∉ insert v s.closedSet)) (insert v s.closedSet) := by
        rw [Finset.disjoint_left]; intro x hx hxC
        rcases Finset.mem_union.mp hx with ho1 | hnew
        · rcases Finset.mem_insert.mp hxC with rfl | hC
          · exact (Finset.mem_erase.mp ho1).1 rfl
          · exact Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase ho1) hC
        · exact (Finset.mem_filter.mp hnew).2 hxC
      have hreach' : ∀ u ∈ (s.openSet.erase v ∪ (inst.succs v).filter (fun w =>
            w ∉ insert v s.closedSet)) ∪ insert v s.closedSet,
          ∃ path, ValidAStarPath inst inst.start u path := fun u hu => by
        rcases Finset.mem_union.mp hu with hleft | hC1
        · rcases Finset.mem_union.mp hleft with ho1 | hnew
          · exact hreach_s u (Finset.mem_union_left _ (Finset.mem_of_mem_erase ho1))
          · obtain ⟨pv, hpv⟩ := hreach_s v (Finset.mem_union_left _ hv_open)
            exact ⟨pv ++ [u], hpv.snoc (Finset.mem_filter.mp hnew).1⟩
        · rcases Finset.mem_insert.mp hC1 with rfl | hC
          · exact hreach_s v (Finset.mem_union_left _ hv_open)
          · exact hreach_s u (Finset.mem_union_right _ hC)
      exact ih _ hdisj' hreach' (by rw [Finset.card_insert_of_notMem hv_notC]; omega)

/-- Termination of Algorithm 1: if every vertex reachable from `inst.start` lies in a finite set
`V_r`, then running A* for `V_r.card + 1` iterations always terminates with `some res`. -/
theorem aStar_terminates (inst : AStarInstance V) (V_r : Finset V)
    (hReach : ∀ v path, ValidAStarPath inst inst.start v path → v ∈ V_r) :
    ∃ res, aStarRun inst (V_r.card + 1) (aStarInit inst) = some res := by
  refine aStar_terminates_aux inst V_r hReach (V_r.card + 1) (aStarInit inst)
    (Finset.disjoint_empty_right _) ?_ (by simp [aStarInit])
  intro u hu; simp only [aStarInit, Finset.union_empty, Finset.mem_singleton] at hu
  subst hu; exact ⟨[inst.start], ValidAStarPath.single _⟩

private lemma aStar_run_sound_and_optimal_aux {inst : AStarInstance V}
    (hc : IsConsistentAStar inst) :
    ∀ n : ℕ, ∀ s : AStarState V, AStarInv inst s →
      ∀ d path, aStarRun inst n s = some (.success d path) →
        (∃ v, v ∈ inst.goal ∧ ValidAStarPath inst inst.start v path) ∧
        pathCost inst path = d ∧ d ≤ inst.cutoff ∧
        ∀ v' path', v' ∈ inst.goal → ValidAStarPath inst inst.start v' path' →
          d ≤ pathCost inst path' := by
  intro n; induction n with
  | zero => intro _ _ _ _ h; simp [aStarRun_zero] at h
  | succ n ih =>
    intro s hinv d path hrun; rw [aStarRun_succ] at hrun
    cases hstep : aStarStep inst s with
    | inl res =>
      rw [hstep] at hrun; injection hrun with hres; subst hres
      rw [aStarStep_def] at hstep; split_ifs at hstep with hopen hcut hgoal
      · simp at hstep
      · injection hstep with hsucc; injection hsucc with hd hpath; subst hd; subst hpath
        set v := aStarMinVertex inst s hopen
        have hv_open : v ∈ s.openSet :=
          (s.openSet.exists_min_image (aStarFVal inst s) hopen).choose_spec.1
        have hv_min : ∀ x ∈ s.openSet, aStarFVal inst s v ≤ aStarFVal inst s x :=
          (s.openSet.exists_min_image (aStarFVal inst s) hopen).choose_spec.2
        obtain ⟨hvalid, hcost⟩ := aStarInv_reconstruct hinv (Finset.mem_union_left _ hv_open)
        have hfv : aStarFVal inst s v = s.gVal v := by
          rw [aStarFVal_def, hc.h_goal v hgoal, add_zero]
        push Not at hcut
        refine ⟨⟨v, hgoal, hvalid⟩, hcost, by linarith, fun v' path' hv' hp' => ?_⟩
        obtain ⟨x, hx_open, hxf⟩ := exists_open_on_goal_path hc hinv hp' hv'
        linarith [hv_min x hx_open]
      · simp at hstep
    | inr s' => rw [hstep] at hrun; exact ih s' (aStarInv_step hc hinv hstep) d path hrun

/-- Soundness and optimality of Algorithm 1: under a consistent heuristic, whenever `aStarRun`
returns `some (.success d path)`, `path` is a valid path from `inst.start` to a goal vertex with
cost `d ≤ inst.cutoff`, and `d` is minimal over all valid paths to any goal vertex. -/
theorem aStar_sound_and_optimal {inst : AStarInstance V} (hc : IsConsistentAStar inst)
    {n : ℕ} {d : ℝ} {path : List V}
    (hrun : aStarRun inst n (aStarInit inst) = some (.success d path)) :
    (∃ v, v ∈ inst.goal ∧ ValidAStarPath inst inst.start v path) ∧
    pathCost inst path = d ∧ d ≤ inst.cutoff ∧
    ∀ v' path', v' ∈ inst.goal → ValidAStarPath inst inst.start v' path' →
      d ≤ pathCost inst path' :=
  aStar_run_sound_and_optimal_aux hc n (aStarInit inst) (aStarInv_init inst) d path hrun

private lemma aStar_run_complete_aux {inst : AStarInstance V} (hc : IsConsistentAStar inst) :
    ∀ n : ℕ, ∀ s : AStarState V, AStarInv inst s →
      aStarRun inst n s = some .failure →
      ∀ v' path', v' ∈ inst.goal → ValidAStarPath inst inst.start v' path' →
        inst.cutoff < pathCost inst path' := by
  intro n; induction n with
  | zero => intro _ _ h; simp [aStarRun_zero] at h
  | succ n ih =>
    intro s hinv hrun v' path' hv' hp'; rw [aStarRun_succ] at hrun
    cases hstep : aStarStep inst s with
    | inl res =>
      rw [hstep] at hrun; injection hrun with hres; subst hres
      obtain ⟨x, hx_open, hxf⟩ := exists_open_on_goal_path hc hinv hp' hv'
      rw [aStarStep_def] at hstep; split_ifs at hstep with hopen hcut hgoal
      · have hvx := (s.openSet.exists_min_image (aStarFVal inst s) hopen).choose_spec.2 x hx_open
        rw [aStarMinVertex_def] at hcut; linarith
      · simp at hstep
      · exact (hopen ⟨x, hx_open⟩).elim
    | inr s' => rw [hstep] at hrun; exact ih s' (aStarInv_step hc hinv hstep) hrun v' path' hv' hp'

/-- Completeness of Algorithm 1: under a consistent heuristic, if `aStarRun` returns
`some .failure`, then no valid path from `inst.start` to any goal vertex has cost at most
`inst.cutoff`. -/
theorem aStar_complete {inst : AStarInstance V} (hc : IsConsistentAStar inst)
    {n : ℕ} (hrun : aStarRun inst n (aStarInit inst) = some .failure) :
    ∀ v' path', v' ∈ inst.goal → ValidAStarPath inst inst.start v' path' →
      inst.cutoff < pathCost inst path' :=
  aStar_run_complete_aux hc n (aStarInit inst) (aStarInv_init inst) hrun

end AStarProofs

/-! ### 5. Instantiating Algorithm 1 on the ALO Search Graph and Theorem 5 -/

/-- Finite successor set for `SearchVertex` restricted to candidate horizontal points `S` and
pruned above the target ground-level cutoff `-Z_A - DTM P_B` (Algorithms 1–2, Line 10). -/
noncomputable def searchSuccs (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ) (Z_A : ℝ) (P_B : EuclideanSpace ℝ (Fin 2))
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (u : SearchVertex p W DTM Z_A P_B) :
    Finset (SearchVertex p W DTM Z_A P_B) :=
  @ite _ (u.pos = P_B ∨ -Z_A - DTM P_B < u.altLoss) (Classical.propDecidable _) ∅
    ((@Finset.filter _ (fun q => q ∈ expandSuccs p W DTM Z_A P_B u.pos u.altLoss)
        (Classical.decPred _) S).image (fun q => ⟨q, u.altLoss + p.aloManifold W (q - u.pos)⟩))

/-- Definitional unfolding of `searchSuccs`. -/
theorem searchSuccs_def (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ) (Z_A : ℝ) (P_B : EuclideanSpace ℝ (Fin 2))
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (u : SearchVertex p W DTM Z_A P_B) :
    searchSuccs p W DTM Z_A P_B S u =
      @ite _ (u.pos = P_B ∨ -Z_A - DTM P_B < u.altLoss) (Classical.propDecidable _) ∅
        ((@Finset.filter _ (fun q => q ∈ expandSuccs p W DTM Z_A P_B u.pos u.altLoss)
            (Classical.decPred _) S).image
          (fun q => ⟨q, u.altLoss + p.aloManifold W (q - u.pos)⟩)) := by rfl

/-- Concrete `AStarInstance` corresponding to Algorithm 1 on `SearchVertex p W DTM Z_A P_B`
with target ground-level pruning `cutoff = -Z_A - DTM P_B`. -/
noncomputable def searchAStarInstance (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ) (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ)
    (P_B : EuclideanSpace ℝ (Fin 2)) (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    AStarInstance (SearchVertex p W DTM Z_A P_B) where
  start := ⟨P_A, 0⟩; goal := {v | v.pos = P_B}; decGoal := Classical.decPred _
  succs := searchSuccs p W DTM Z_A P_B S; edgeCost u v := p.aloManifold W (v.pos - u.pos)
  h := aloHeuristic p W P_B; cutoff := -Z_A - DTM P_B

/-- Definitional unfolding of `searchAStarInstance`. -/
theorem searchAStarInstance_def (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ) (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ)
    (P_B : EuclideanSpace ℝ (Fin 2)) (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    searchAStarInstance p W DTM P_A Z_A P_B S =
      { start := ⟨P_A, 0⟩, goal := {v | v.pos = P_B}, decGoal := Classical.decPred _
        succs := searchSuccs p W DTM Z_A P_B S
        edgeCost := fun u v => p.aloManifold W (v.pos - u.pos)
        h := aloHeuristic p W P_B, cutoff := -Z_A - DTM P_B } := by rfl

/-- Predicate stating that a continuous feasible trajectory `γ` passes through every search-graph
vertex `(P_i, d_i)` of `path` at a nondecreasing sequence of timestamps from `0` to `γ.t_f`,
matching both horizontal position and cumulative altitude loss. -/
def RealizesSearchPath {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
    {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {P_A Z_A P_B}
    (path : List (SearchVertex p W DTM Z_A P_B)) (γ : FeasibleTrajectory p W DTM P_A Z_A P_B) :
    Prop :=
  ∃ times : List ℝ, times.length = path.length ∧ times.IsChain (· ≤ ·) ∧
    times.head? = some 0 ∧ times.getLast? = some γ.t_f ∧
    ∀ (i : ℕ) (hi_t : i < times.length) (hi_p : i < path.length),
      γ.pos (times[i]'hi_t) = (path[i]'hi_p).pos ∧
      γ.altLossAt (times[i]'hi_t) = (path[i]'hi_p).altLoss

/-- Definitional unfolding of `RealizesSearchPath`. -/
theorem realizesSearchPath_def {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
    {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {P_A Z_A P_B}
    (path : List (SearchVertex p W DTM Z_A P_B)) (γ : FeasibleTrajectory p W DTM P_A Z_A P_B) :
    RealizesSearchPath path γ =
      (∃ times : List ℝ, times.length = path.length ∧ times.IsChain (· ≤ ·) ∧
        times.head? = some 0 ∧ times.getLast? = some γ.t_f ∧
        ∀ (i : ℕ) (hi_t : i < times.length) (hi_p : i < path.length),
          γ.pos (times[i]'hi_t) = (path[i]'hi_p).pos ∧
          γ.altLossAt (times[i]'hi_t) = (path[i]'hi_p).altLoss) := by rfl

section Theorem5

variable {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
variable {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {P_A P_B : EuclideanSpace ℝ (Fin 2)}
variable {Z_A : ℝ} {S : Finset (EuclideanSpace ℝ (Fin 2))}

private lemma searchSuccs_elim {u v : SearchVertex p W DTM Z_A P_B}
    (hv : v ∈ searchSuccs p W DTM Z_A P_B S u) :
    SearchEdge p W DTM Z_A P_B u v ∧ u.altLoss ≤ -Z_A - DTM P_B ∧ v.pos ∈ S := by
  classical
  rw [searchSuccs_def] at hv; split_ifs at hv with hguard
  · exact (Finset.notMem_empty v hv).elim
  · push Not at hguard; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hqS, hqExp⟩ := Finset.mem_filter.mp hq; exact ⟨⟨hguard.1, hqExp, rfl⟩, hguard.2, hqS⟩

private lemma searchEdge_of_mem_searchSuccs {u v : SearchVertex p W DTM Z_A P_B}
    (hv : v ∈ searchSuccs p W DTM Z_A P_B S u) : SearchEdge p W DTM Z_A P_B u v :=
  (searchSuccs_elim hv).1

private lemma mem_searchSuccs_of_searchEdge {u v : SearchVertex p W DTM Z_A P_B}
    (he : SearchEdge p W DTM Z_A P_B u v) (hu_le : u.altLoss ≤ -Z_A - DTM P_B)
    (hvS : v.pos ∈ S) : v ∈ searchSuccs p W DTM Z_A P_B S u := by
  classical
  rw [searchSuccs_def]; split_ifs with hguard
  · exact hguard.elim (fun h => (he.1 h).elim) (fun h => by linarith)
  · exact Finset.mem_image.mpr
      ⟨v.pos, Finset.mem_filter.mpr ⟨hvS, he.2.1⟩, SearchVertex.ext rfl he.2.2.symm⟩

/-- The concrete A* instance on `SearchVertex` satisfies `IsConsistentAStar` whenever
`‖W‖ < V_{max}`. -/
theorem searchAStarInstance_isConsistent (hW : ‖W‖ < p.V_max) :
    IsConsistentAStar (searchAStarInstance p W DTM P_A Z_A P_B S) where
  h_nonneg v := p.aloManifold_nonneg hW (P_B - v.pos)
  h_goal _ hv := aloHeuristic_goal hv
  cost_nonneg u v _ := p.aloManifold_nonneg hW (v.pos - u.pos)
  h_consistent _ _ hv := aloHeuristic_consistent hW ⟨searchEdge_of_mem_searchSuccs hv⟩

private lemma pwInt {E : Type*} [NormedAddCommGroup E] {f₁ f₂ : ℝ → E} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : IntervalIntegrable f₁ MeasureTheory.volume 0 a)
    (h₂ : IntervalIntegrable f₂ MeasureTheory.volume 0 b) :
    IntervalIntegrable (fun t => if t ≤ a then f₁ t else f₂ (t - a))
      MeasureTheory.volume 0 (a + b) := by
  have hL : IntervalIntegrable (fun t => if t ≤ a then f₁ t else f₂ (t - a))
      MeasureTheory.volume 0 a := h₁.congr fun t ht => by
    rw [Set.uIoc_of_le ha] at ht; exact (ite_eq_left_iff.mpr fun h => (h ht.2).elim).symm
  have hsh : IntervalIntegrable (fun t => f₂ (t - a)) MeasureTheory.volume a (a + b) := by
    simpa [sub_self, add_sub_cancel_left, add_comm a b] using h₂.comp_sub_right a
  exact hL.trans (hsh.congr fun t ht => by
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hb)] at ht
    exact (ite_eq_right_iff.mpr fun h => absurd ht.1 (not_lt.mpr h)).symm)

private lemma pwInt_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : ℝ → E} {a t : ℝ} (ht0 : 0 ≤ t) (hta : t ≤ a) :
    ∫ s in (0 : ℝ)..t, (if s ≤ a then f₁ s else f₂ (s - a)) = ∫ s in (0 : ℝ)..t, f₁ s :=
  intervalIntegral.integral_congr fun s hs => by
    rw [Set.uIcc_of_le ht0] at hs; exact ite_eq_left_iff.mpr fun h => (h (le_trans hs.2 hta)).elim

private lemma pwInt_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : ℝ → E} {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : s ∈ Set.Icc 0 b)
    (h₁ : IntervalIntegrable f₁ MeasureTheory.volume 0 a)
    (h₂ : IntervalIntegrable f₂ MeasureTheory.volume 0 b) :
    ∫ u in (0 : ℝ)..(a + s), (if u ≤ a then f₁ u else f₂ (u - a)) =
      (∫ u in (0 : ℝ)..a, f₁ u) + ∫ u in (0 : ℝ)..s, f₂ u := by
  have hall := pwInt ha hb h₁ h₂
  have hL := hall.mono_set (by
    rw [Set.uIcc_of_le ha, Set.uIcc_of_le (add_nonneg ha hb)]
    exact Set.Icc_subset_Icc_right (le_add_of_nonneg_right hb))
  have hR := hall.mono_set (by
    rw [Set.uIcc_of_le (le_add_of_nonneg_right hs.1), Set.uIcc_of_le (add_nonneg ha hb)]
    exact Set.Icc_subset_Icc ha (by linarith [hs.2]))
  rw [← intervalIntegral.integral_add_adjacent_intervals hL hR, pwInt_le ha le_rfl]; congr 1
  have hle : a ≤ a + s := le_add_of_nonneg_right hs.1
  rw [intervalIntegral.integral_of_le hle,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun u hu =>
      ite_eq_right_iff.mpr fun h => absurd hu.1 (not_lt.mpr h)),
    ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_comp_sub_right f₂ a,
    sub_self, add_sub_cancel_left]

private noncomputable def straightFeas (hW : ‖W‖ < p.V_max) {P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    {Z₁ : ℝ} (hreach : DirectlyReachable (p.freeSpace W DTM P₁ Z₁) P₁ P₂) :
    FeasibleTrajectory p W DTM P₁ Z₁ P₂ where
  toFreeSpaceTrajectory := straightGlideTrajectory hW P₁ P₂
  hclear := fun t ht => by
    have hmem : (straightGlideTrajectory hW P₁ P₂).pos t ∈ p.freeSpace W DTM P₁ Z₁ :=
      (directlyReachable_iff_visibleIn.mp hreach).segment_subset
        (straightGlideTrajectory_pos_mem_segment hW P₁ P₂ ht)
    rw [p.mem_freeSpace_iff, p.localObstacleFn_def] at hmem
    rw [straightGlideTrajectory_altLossAt hW P₁ P₂ ht]; linarith

private noncomputable def appendFeas {P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)} {Z₁ : ℝ}
    (γ₁ : FeasibleTrajectory p W DTM P₁ Z₁ P₂)
    (γ₂ : FeasibleTrajectory p W DTM P₂ (Z₁ + γ₁.cost) P₃) :
    FeasibleTrajectory p W DTM P₁ Z₁ P₃ where
  t_f := γ₁.t_f + γ₂.t_f; ht_f := add_nonneg γ₁.ht_f γ₂.ht_f
  V := fun t => if t ≤ γ₁.t_f then γ₁.V t else γ₂.V (t - γ₁.t_f)
  ψ := fun t => if t ≤ γ₁.t_f then γ₁.ψ t else γ₂.ψ (t - γ₁.t_f)
  pos := fun t => if t ≤ γ₁.t_f then γ₁.pos t else γ₂.pos (t - γ₁.t_f)
  hV_mem := fun t ht => by
    split_ifs with hle
    · exact γ₁.hV_mem t ⟨ht.1, hle⟩
    · exact γ₂.hV_mem (t - γ₁.t_f) ⟨by linarith, by linarith [ht.2]⟩
  hV_int := pwInt γ₁.ht_f γ₂.ht_f γ₁.hV_int γ₂.hV_int
  hvel_int := by
    convert pwInt γ₁.ht_f γ₂.ht_f γ₁.hvel_int γ₂.hvel_int using 1; ext t; split_ifs <;> rfl
  hsink_int := by
    convert pwInt γ₁.ht_f γ₂.ht_f γ₁.hsink_int γ₂.hsink_int using 1; ext t; split_ifs <;> rfl
  hpos_eq := fun t ht => by
    have hfn : (fun s => (if s ≤ γ₁.t_f then γ₁.V s else γ₂.V (s - γ₁.t_f)) •
          headingVec (if s ≤ γ₁.t_f then γ₁.ψ s else γ₂.ψ (s - γ₁.t_f)) + W) =
        fun s => if s ≤ γ₁.t_f then γ₁.V s • headingVec (γ₁.ψ s) + W
          else γ₂.V (s - γ₁.t_f) • headingVec (γ₂.ψ (s - γ₁.t_f)) + W := by ext s; split_ifs <;> rfl
    rw [hfn]; split_ifs with hle
    · rw [pwInt_le (f₁ := fun s => γ₁.V s • headingVec (γ₁.ψ s) + W)
        (f₂ := fun s => γ₂.V s • headingVec (γ₂.ψ s) + W) ht.1 hle]
      exact γ₁.hpos_eq t ⟨ht.1, hle⟩
    · have hs : t - γ₁.t_f ∈ Set.Icc 0 γ₂.t_f := ⟨by linarith, by linarith [ht.2]⟩
      have h1 := γ₁.hpos_eq γ₁.t_f ⟨γ₁.ht_f, le_rfl⟩; rw [γ₁.hpos_end] at h1
      rw [show t = γ₁.t_f + (t - γ₁.t_f) by ring,
        pwInt_add (f₁ := fun s => γ₁.V s • headingVec (γ₁.ψ s) + W)
          (f₂ := fun s => γ₂.V s • headingVec (γ₂.ψ s) + W)
          γ₁.ht_f γ₂.ht_f hs γ₁.hvel_int γ₂.hvel_int, ← add_assoc, ← h1]
      simpa using γ₂.hpos_eq (t - γ₁.t_f) hs
  hpos_end := by
    split_ifs with hle
    · have ht2 : γ₂.t_f = 0 := le_antisymm (by linarith) γ₂.ht_f
      have hPM : P₂ = P₃ := by rw [← γ₂.pos_zero, ← ht2, γ₂.hpos_end]
      rw [ht2, add_zero, γ₁.hpos_end, hPM]
    · rw [add_sub_cancel_left]; exact γ₂.hpos_end
  hclear := fun t ht => by
    rw [FreeSpaceTrajectory.altLossAt_def]; dsimp only
    have hfn : (fun s => p.sinkRate (if s ≤ γ₁.t_f then γ₁.V s else γ₂.V (s - γ₁.t_f)) 0) =
        fun s => if s ≤ γ₁.t_f then p.sinkRate (γ₁.V s) 0
          else p.sinkRate (γ₂.V (s - γ₁.t_f)) 0 := by ext s; split_ifs <;> rfl
    rw [hfn]; split_ifs with hle
    · rw [pwInt_le (f₁ := fun s => p.sinkRate (γ₁.V s) 0)
        (f₂ := fun s => p.sinkRate (γ₂.V s) 0) ht.1 hle, ← γ₁.altLossAt_def]
      exact γ₁.hclear t ⟨ht.1, hle⟩
    · have hs : t - γ₁.t_f ∈ Set.Icc 0 γ₂.t_f := ⟨by linarith, by linarith [ht.2]⟩
      rw [show t = γ₁.t_f + (t - γ₁.t_f) by ring,
        pwInt_add (f₁ := fun s => p.sinkRate (γ₁.V s) 0)
          (f₂ := fun s => p.sinkRate (γ₂.V s) 0) γ₁.ht_f γ₂.ht_f hs γ₁.hsink_int γ₂.hsink_int,
        ← γ₁.cost_def, ← γ₂.altLossAt_def, ← add_assoc]
      simpa using γ₂.hclear (t - γ₁.t_f) hs

private lemma appendFeas_pos_add {P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)} {Z₁ : ℝ}
    (γ₁ : FeasibleTrajectory p W DTM P₁ Z₁ P₂)
    (γ₂ : FeasibleTrajectory p W DTM P₂ (Z₁ + γ₁.cost) P₃) {s : ℝ} (hs : 0 ≤ s) :
    (appendFeas γ₁ γ₂).pos (γ₁.t_f + s) = γ₂.pos s := by
  dsimp only [appendFeas]; split_ifs with hle
  · rw [le_antisymm (by linarith) hs, add_zero, γ₁.hpos_end, γ₂.pos_zero]
  · rw [add_sub_cancel_left]

private lemma appendFeas_altLossAt_add {P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)} {Z₁ : ℝ}
    (γ₁ : FeasibleTrajectory p W DTM P₁ Z₁ P₂)
    (γ₂ : FeasibleTrajectory p W DTM P₂ (Z₁ + γ₁.cost) P₃) {s : ℝ} (hs : s ∈ Set.Icc 0 γ₂.t_f) :
    (appendFeas γ₁ γ₂).altLossAt (γ₁.t_f + s) = γ₁.cost + γ₂.altLossAt s := by
  rw [FreeSpaceTrajectory.altLossAt_def]; dsimp only [appendFeas]
  have hfn : (fun u => p.sinkRate (if u ≤ γ₁.t_f then γ₁.V u else γ₂.V (u - γ₁.t_f)) 0) =
      fun u => if u ≤ γ₁.t_f then p.sinkRate (γ₁.V u) 0
        else p.sinkRate (γ₂.V (u - γ₁.t_f)) 0 := by ext u; split_ifs <;> rfl
  rw [hfn, pwInt_add (f₁ := fun s => p.sinkRate (γ₁.V s) 0)
    (f₂ := fun s => p.sinkRate (γ₂.V s) 0) γ₁.ht_f γ₂.ht_f hs γ₁.hsink_int γ₂.hsink_int,
    ← γ₁.cost_def, ← γ₂.altLossAt_def]

private lemma validAStarPath_to_realized_aux (hW : ‖W‖ < p.V_max)
    {u v : SearchVertex p W DTM Z_A P_B} {path : List (SearchVertex p W DTM Z_A P_B)}
    (hp : ValidAStarPath (searchAStarInstance p W DTM P_A Z_A P_B S) u v path)
    (hclear : DTM u.pos ≤ -(Z_A + u.altLoss)) :
    ∃ (γ : FeasibleTrajectory p W DTM u.pos (Z_A + u.altLoss) v.pos) (times : List ℝ),
      γ.cost = v.altLoss - u.altLoss ∧ times.length = path.length ∧ times.IsChain (· ≤ ·) ∧
      times.head? = some 0 ∧ times.getLast? = some γ.t_f ∧ (∀ t ∈ times, t ∈ Set.Icc 0 γ.t_f) ∧
      ∀ (i : ℕ) (hi_t : i < times.length) (hi_p : i < path.length),
        γ.pos (times[i]'hi_t) = (path[i]'hi_p).pos ∧
        u.altLoss + γ.altLossAt (times[i]'hi_t) = (path[i]'hi_p).altLoss := by
  induction hp with
  | single u =>
    have hmem : u.pos ∈ p.freeSpace W DTM u.pos (Z_A + u.altLoss) := by
      rw [p.mem_freeSpace_iff, p.localObstacleFn_def, sub_self, p.aloManifold_zero]; linarith
    let γ := straightFeas hW (directlyReachable_self_iff.mpr hmem)
    have htf : γ.t_f = 0 := by
      dsimp only [γ, straightFeas]; rw [straightGlideTrajectory_t_f, sub_self, norm_zero, zero_div]
    have hcost : γ.cost = 0 := by
      dsimp only [γ, straightFeas]; rw [straightGlideTrajectory_cost, sub_self, p.aloManifold_zero]
    refine ⟨γ, [0], by rw [hcost, sub_self], rfl, List.isChain_singleton _, rfl, by simp [htf],
      fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨le_rfl, γ.ht_f⟩, fun i hi_t _ => ?_⟩
    obtain rfl : i = 0 := by simp at hi_t; omega
    simp only [List.getElem_cons_zero, γ.pos_zero, FreeSpaceTrajectory.altLossAt_zero, add_zero,
      and_self]
  | @cons u w v rest hEdge _ ih =>
    have he := searchEdge_of_mem_searchSuccs hEdge
    have hreach := searchEdge_directlyReachable he
    have hw_clear : DTM w.pos ≤ -(Z_A + w.altLoss) := by
      have hw_free : w.pos ∈ p.freeSpace W DTM u.pos (Z_A + u.altLoss) := by
        rw [directlyReachable_def] at hreach
        simpa [convexCombFrom_def] using hreach 1 ⟨zero_le_one, le_rfl⟩
      rw [p.mem_freeSpace_iff, p.localObstacleFn_def] at hw_free; linarith [he.2.2]
    obtain ⟨γ₂, times₂, hγ₂_cost, hlen₂, hch₂, hhead₂, hlast₂, hmem₂, hpt₂⟩ := ih hw_clear
    let γ₁ := straightFeas hW hreach
    have hγ₁_cost : γ₁.cost = p.aloManifold W (w.pos - u.pos) :=
      straightGlideTrajectory_cost hW u.pos w.pos
    have hZ : Z_A + w.altLoss = Z_A + u.altLoss + γ₁.cost := by rw [hγ₁_cost]; linarith [he.2.2]
    let γ₂' := castFeasibleTrajectory rfl hZ rfl γ₂
    let γ := appendFeas γ₁ γ₂'
    let times := (0 : ℝ) :: times₂.map (fun t => γ₁.t_f + t)
    have hγ_tf : γ.t_f = γ₁.t_f + γ₂.t_f := by
      change γ₁.t_f + γ₂'.t_f = _; rw [castFeasibleTrajectory_t_f]
    have hγ_cost : γ.cost = γ₁.cost + γ₂.cost := by
      rw [← FreeSpaceTrajectory.altLossAt_end]
      change (appendFeas γ₁ γ₂').altLossAt (γ₁.t_f + γ₂'.t_f) = _
      rw [appendFeas_altLossAt_add γ₁ γ₂' ⟨γ₂'.ht_f, le_rfl⟩, FreeSpaceTrajectory.altLossAt_end,
        castFeasibleTrajectory_cost]
    refine ⟨γ, times, by rw [hγ_cost, hγ₁_cost, hγ₂_cost]; linarith [he.2.2],
      by simp [times, hlen₂], ?_, rfl, ?_, ?_, ?_⟩
    · cases times₂ with
      | nil => simp at hhead₂
      | cons t₀ tl =>
        obtain rfl : t₀ = 0 := Option.some.inj hhead₂
        dsimp only [times]; rw [List.map_cons, List.isChain_cons_cons]
        exact ⟨by linarith [γ₁.ht_f], List.isChain_map_of_isChain _ (fun _ _ _ => by linarith) hch₂⟩
    · cases times₂ with
      | nil => simp at hhead₂
      | cons t₀ tl =>
        simp only [times, List.map_cons, List.getLast?_cons_cons]
        rw [← List.map_cons, List.getLast?_map, hlast₂, Option.map_some, hγ_tf]
    · intro t ht; rcases List.mem_cons.mp ht with rfl | htm
      · exact ⟨le_rfl, γ.ht_f⟩
      · obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp htm; have hI := hmem₂ t₂ ht₂
        exact ⟨add_nonneg γ₁.ht_f hI.1, by rw [hγ_tf]; linarith [hI.2]⟩
    · intro i hi_t hi_p; cases i with
      | zero =>
        simp only [times, List.getElem_cons_zero, γ.pos_zero, FreeSpaceTrajectory.altLossAt_zero,
          add_zero, and_self]
      | succ j =>
        have hj_t : j < times₂.length := by simpa [times] using hi_t
        have hj_p : j < rest.length := by simpa using hi_p
        have ht_mem := hmem₂ (times₂[j]'hj_t) (List.getElem_mem hj_t)
        have hpt := hpt₂ j hj_t hj_p
        have hidx : times[j + 1]'hi_t = γ₁.t_f + times₂[j]'hj_t := by simp [times]
        have ht_mem' : times₂[j]'hj_t ∈ Set.Icc 0 γ₂'.t_f := by
          rw [castFeasibleTrajectory_t_f]; exact ht_mem
        rw [hidx, appendFeas_pos_add γ₁ γ₂' ht_mem.1, castFeasibleTrajectory_pos,
          appendFeas_altLossAt_add γ₁ γ₂' ht_mem', castFeasibleTrajectory_altLossAt, hγ₁_cost]
        simp only [List.getElem_cons_succ]; exact ⟨hpt.1, by linarith [he.2.2, hpt.2]⟩

/-- Every valid A* path from `⟨P_A, 0⟩` to a goal vertex `v` (`v.pos = P_B`) in
`searchAStarInstance` is realized by a continuous obstacle-avoiding `FeasibleTrajectory` of
exact altitude loss `v.altLoss` matching every waypoint's position and cumulative altitude loss. -/
theorem validAStarPath_to_realizedTrajectory (hW : ‖W‖ < p.V_max)
    (hPA_clear : DTM P_A ≤ -Z_A) {v : SearchVertex p W DTM Z_A P_B}
    {path : List (SearchVertex p W DTM Z_A P_B)}
    (hp : ValidAStarPath (searchAStarInstance p W DTM P_A Z_A P_B S) ⟨P_A, 0⟩ v path)
    (hv_pos : v.pos = P_B) :
    ∃ γ_alg : FeasibleTrajectory p W DTM P_A Z_A P_B,
      γ_alg.cost = v.altLoss ∧ RealizesSearchPath path γ_alg := by
  obtain ⟨γ₀, times, hcost₀, hlen, hch, hhead, hlast, _, hpt⟩ :=
    validAStarPath_to_realized_aux hW hp (by rwa [add_zero])
  let γ_alg := castFeasibleTrajectory rfl (add_zero Z_A) hv_pos γ₀
  refine ⟨γ_alg, by rw [castFeasibleTrajectory_cost, hcost₀, sub_zero], times, hlen, hch, hhead,
    by rw [castFeasibleTrajectory_t_f, hlast], fun i hi_t hi_p => ?_⟩
  rw [castFeasibleTrajectory_pos, castFeasibleTrajectory_altLossAt]
  have h := hpt i hi_t hi_p; exact ⟨h.1, by linarith [h.2]⟩

private lemma validAStarPath_chain_props (hW : ‖W‖ < p.V_max)
    {u v : SearchVertex p W DTM Z_A P_B} {path : List (SearchVertex p W DTM Z_A P_B)}
    (hp : ValidAStarPath (searchAStarInstance p W DTM P_A Z_A P_B S) u v path)
    (huS : u.pos ∈ S) (M_step : ℝ) (hM : ∀ x ∈ S, ∀ y ∈ S, p.aloManifold W (y - x) ≤ M_step) :
    ValidStepChain p W S (path.map SearchVertex.pos) ∧
      (path.map SearchVertex.pos).head? = some u.pos ∧
      (path.map SearchVertex.pos).getLast? = some v.pos ∧
      chainAltLoss p W (path.map SearchVertex.pos) = v.altLoss - u.altLoss ∧
      (v = u ∨ v.altLoss ≤ max 0 (-Z_A - DTM P_B) + M_step) := by
  induction hp with
  | single u =>
    exact ⟨(validStepChain_iff_of_wind_lt p hW S _).mpr ⟨List.cons_ne_nil _ _,
      fun _ hP => by rwa [List.mem_singleton.mp hP], List.isChain_singleton _⟩,
      rfl, rfl, by simp, Or.inl rfl⟩
  | @cons u w v rest hEdge _ ih =>
    obtain ⟨he, hu_le, hwS⟩ := searchSuccs_elim hEdge
    obtain ⟨hch, hhead, hlast, hloss, hv_bnd⟩ := ih hwS
    rw [validStepChain_iff_of_wind_lt p hW S] at hch
    cases hrm : rest.map SearchVertex.pos with
    | nil => exact (hch.1 hrm).elim
    | cons q tl =>
      rw [hrm] at hhead hlast hloss hch; obtain rfl : q = w.pos := Option.some.inj hhead
      have hch_all : List.IsChain (· ≠ ·) ((u :: rest).map SearchVertex.pos) := by
        rw [List.map_cons, hrm]
        exact List.isChain_cons_cons.mpr ⟨(searchEdge_pos_ne he).symm, hch.2.2⟩
      refine ⟨(validStepChain_iff_of_wind_lt p hW S _).mpr ⟨List.cons_ne_nil _ _, fun P hP => ?_,
        hch_all⟩, rfl, by rw [List.map_cons, hrm, List.getLast?_cons_cons]; exact hlast,
        by rw [List.map_cons, hrm, chainAltLoss_cons_cons, hloss]; linarith [he.2.2], Or.inr ?_⟩
      · exact (List.mem_cons.mp hP).elim (fun h => h ▸ huS) (fun hP' => hch.2.1 P (hrm ▸ hP'))
      · rcases hv_bnd with rfl | hle
        · linarith [he.2.2, hM u.pos huS v.pos hwS, le_max_right (0 : ℝ) (-Z_A - DTM P_B)]
        · exact hle

/-- Proposition 2 (`prp:finiteGraph`) on the altitude-bounded A* search graph: when
`‖W‖ < V_{max}` and `P_A ∈ S`, the set of all `SearchVertex` nodes reachable from `⟨P_A, 0⟩`
in `searchAStarInstance` is finite. -/
theorem proposition2_searchAStar_finite (hW : ‖W‖ < p.V_max) (hPA : P_A ∈ S) :
    {v : SearchVertex p W DTM Z_A P_B |
      ∃ path, ValidAStarPath (searchAStarInstance p W DTM P_A Z_A P_B S) ⟨P_A, 0⟩ v path}.Finite :=
  by
  let vals := (S ×ˢ S).image (fun q => p.aloManifold W (q.2 - q.1))
  have hne : vals.Nonempty := ⟨p.aloManifold W (P_A - P_A),
    Finset.mem_image.mpr ⟨(P_A, P_A), Finset.mem_product.mpr ⟨hPA, hPA⟩, rfl⟩⟩
  set M_step := vals.max' hne
  have hM : ∀ x ∈ S, ∀ y ∈ S, p.aloManifold W (y - x) ≤ M_step := fun x hx y hy =>
    Finset.le_max' vals _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)
  have hM0 : 0 ≤ M_step := by
    have := hM P_A hPA P_A hPA; rwa [sub_self, p.aloManifold_zero] at this
  have hfin := proposition2_finite_bounded_nodes p hW S P_A (max 0 (-Z_A - DTM P_B) + M_step)
  let φ : SearchVertex p W DTM Z_A P_B → EuclideanSpace ℝ (Fin 2) × ℝ := fun v => (v.pos, v.altLoss)
  have hφ_inj : Function.Injective φ := fun _ _ h =>
    SearchVertex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine Set.Finite.of_finite_image (hfin.subset ?_) hφ_inj.injOn
  rintro _ ⟨v, ⟨path, hp⟩, rfl⟩
  obtain ⟨hch, hhead, hlast, hloss, hv_bnd⟩ := validAStarPath_chain_props hW hp hPA M_step hM
  refine ⟨path.map SearchVertex.pos, hch, hhead, hlast, by simpa using hloss, ?_⟩
  rcases hv_bnd with rfl | hle
  · exact add_nonneg (le_max_left _ _) hM0
  · exact hle

private lemma validAStarPath_to_quiverPath {u v : SearchVertex p W DTM Z_A P_B}
    {path : List (SearchVertex p W DTM Z_A P_B)}
    (hp : ValidAStarPath (searchAStarInstance p W DTM P_A Z_A P_B S) u v path) :
    ∃ π : Quiver.Path u v, π.addWeight searchEdgeCost =
      pathCost (searchAStarInstance p W DTM P_A Z_A P_B S) path := by
  induction hp with
  | single _ => exact ⟨Quiver.Path.nil, by simp⟩
  | @cons a b c rest hEdge hRest ih =>
    obtain ⟨π_rest, hcost⟩ := ih
    let e : a ⟶ b := ⟨searchEdge_of_mem_searchSuccs hEdge⟩
    refine ⟨(Quiver.Path.nil.cons e).comp π_rest, ?_⟩
    rw [Quiver.Path.addWeight_comp, Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil,
      zero_add, searchEdgeCost_def, hcost]
    cases hRest with
    | single _ => simp [searchAStarInstance]
    | cons _ _ => simp [searchAStarInstance]

private lemma quiverPath_to_validAStarPath (hW : ‖W‖ < p.V_max) {C : ℝ}
    (hC_le : C ≤ -Z_A - DTM P_B) (hPA : P_A ∈ S) (hPB : P_B ∈ S)
    (hS_ftp : ∀ P ∈ S, ∀ d ∈ Set.Icc (0 : ℝ) C,
      ¬ DirectlyReachable (p.freeSpace W DTM P (Z_A + d)) P P_B →
        ∀ Q, IsStandardFTP (p.freeSpace W DTM P (Z_A + d)) P Q → Q ∈ S)
    {v : SearchVertex p W DTM Z_A P_B}
    (π : Quiver.Path (⟨P_A, 0⟩ : SearchVertex p W DTM Z_A P_B) v) (hvC : v.altLoss ≤ C) :
    v.pos ∈ S ∧ 0 ≤ v.altLoss ∧
      ∃ path, ValidAStarPath (searchAStarInstance p W DTM P_A Z_A P_B S) ⟨P_A, 0⟩ v path ∧
        pathCost (searchAStarInstance p W DTM P_A Z_A P_B S) path =
          π.addWeight searchEdgeCost := by
  induction π with
  | nil => exact ⟨hPA, le_rfl, [⟨P_A, 0⟩], ValidAStarPath.single _, by simp⟩
  | @cons w v π' e ih =>
    have hpos := searchEdgeCost_nonneg hW e; rw [searchEdgeCost_def] at hpos
    have hwC : w.altLoss ≤ C := by linarith [e.down.2.2]
    obtain ⟨hwS, hw0, path', hvalid', hcost'⟩ := ih hwC
    have hvS : v.pos ∈ S := by
      have hmem := e.down.2.1; rw [expandSuccs_def] at hmem
      split_ifs at hmem with hreach
      · rw [Set.mem_singleton_iff] at hmem; rwa [hmem]
      · exact hS_ftp w.pos hwS w.altLoss ⟨hw0, hwC⟩ hreach v.pos hmem
    have hsucc : v ∈ (searchAStarInstance p W DTM P_A Z_A P_B S).succs w :=
      mem_searchSuccs_of_searchEdge e.down (le_trans hwC hC_le) hvS
    refine ⟨hvS, by linarith [e.down.2.2], path' ++ [v], hvalid'.snoc hsucc, ?_⟩
    rw [hvalid'.pathCost_snoc, hcost', Quiver.Path.addWeight_cons, searchEdgeCost_def]; rfl

/-- Theorem 5 (`thrm:AlgoObtainsTheALoTraj`): under the hypotheses of Theorem 4, Algorithm 1
(`aStarRun`) unconditionally terminates in finitely many iterations (discharged by Proposition 2)
with `some (.success γ.cost path)`, recovering the exact global ALO altitude loss `γ.cost` and a
continuous obstacle-avoiding ALO trajectory realizing `path`. -/
theorem theorem5_algoObtainsALOTrajectory (hW : ‖W‖ < p.V_max)
    (γ : FeasibleTrajectory p W DTM P_A Z_A P_B) (hALO : IsALOTrajectory γ)
    (hPA : P_A ∈ S) (hPB : P_B ∈ S)
    (hS_step : ∀ P ∈ S, ∀ d ∈ Set.Icc (0 : ℝ) γ.cost,
      ¬ DirectlyReachable (p.freeSpace W DTM P (Z_A + d)) P P_B →
        IsNonPinchedPolygonal (p.freeSpace W DTM P (Z_A + d)) ∧
        ∀ Q, IsStandardFTP (p.freeSpace W DTM P (Z_A + d)) P Q → Q ∈ S) :
    ∃ (N : ℕ) (path : List (SearchVertex p W DTM Z_A P_B)),
      aStarRun (searchAStarInstance p W DTM P_A Z_A P_B S) N
          (aStarInit (searchAStarInstance p W DTM P_A Z_A P_B S)) =
        some (.success γ.cost path) ∧
      ValidAStarPath (searchAStarInstance p W DTM P_A Z_A P_B S) ⟨P_A, 0⟩ ⟨P_B, γ.cost⟩ path ∧
      pathCost (searchAStarInstance p W DTM P_A Z_A P_B S) path = γ.cost ∧
      ∃ γ_alg : FeasibleTrajectory p W DTM P_A Z_A P_B,
        RealizesSearchPath path γ_alg ∧ γ_alg.cost = γ.cost ∧ IsALOTrajectory γ_alg := by
  let inst := searchAStarInstance p W DTM P_A Z_A P_B S
  have hc : IsConsistentAStar inst := searchAStarInstance_isConsistent hW
  have hfin := proposition2_searchAStar_finite (DTM := DTM) (P_B := P_B) (Z_A := Z_A) hW hPA
  let V_r := hfin.toFinset
  obtain ⟨res, hrun⟩ :=
    aStar_terminates inst V_r (fun v path hp => hfin.mem_toFinset.mpr ⟨path, hp⟩)
  obtain ⟨π_opt⟩ := theorem4_aloTrajectoryExistence hW γ hALO S hPA hPB hS_step
  have hγ_le_cutoff : γ.cost ≤ -Z_A - DTM P_B := by
    have hclr := γ.hclear γ.t_f ⟨γ.ht_f, le_rfl⟩
    rw [γ.hpos_end, FreeSpaceTrajectory.altLossAt_end] at hclr; linarith
  obtain ⟨_, _, path_opt, hvalid_opt, hcost_opt⟩ :=
    quiverPath_to_validAStarPath hW hγ_le_cutoff hPA hPB
      (fun P hP d hd hnot => (hS_step P hP d hd hnot).2) π_opt le_rfl
  have hcost_opt_eq : pathCost inst path_opt = γ.cost := by
    rw [hcost_opt, searchPath_addWeight_eq_sub]; simp
  have hPA_clear : DTM P_A ≤ -Z_A := by
    have hclr := γ.hclear 0 ⟨le_rfl, γ.ht_f⟩
    rwa [γ.pos_zero, FreeSpaceTrajectory.altLossAt_zero, add_zero] at hclr
  cases res with
  | failure =>
    have hlt := aStar_complete hc hrun ⟨P_B, γ.cost⟩ path_opt rfl hvalid_opt
    change -Z_A - DTM P_B < pathCost inst path_opt at hlt; linarith
  | success d path =>
    obtain ⟨⟨v, hv_goal, hvalid⟩, hcost, _, hmin⟩ := aStar_sound_and_optimal hc hrun
    have hd_le : d ≤ γ.cost := by
      have h := hmin ⟨P_B, γ.cost⟩ path_opt rfl hvalid_opt; linarith
    obtain ⟨π_alg, hπ_cost⟩ := validAStarPath_to_quiverPath hvalid
    have hv_alt : v.altLoss = d := by
      have hsub := searchPath_addWeight_eq_sub π_alg
      change π_alg.addWeight searchEdgeCost = v.altLoss - 0 at hsub; linarith
    obtain ⟨γ_alg, hγ_alg_cost, hreal⟩ :=
      validAStarPath_to_realizedTrajectory hW hPA_clear hvalid hv_goal
    have hγ_le_d : γ.cost ≤ d := by
      rw [← hv_alt, ← hγ_alg_cost]; rw [isALOTrajectory_def] at hALO; exact hALO γ_alg
    have hd_eq : d = γ.cost := le_antisymm hd_le hγ_le_d
    have hv_eq : v = ⟨P_B, γ.cost⟩ := SearchVertex.ext hv_goal (by rw [hv_alt, hd_eq])
    refine ⟨V_r.card + 1, path, by rwa [hd_eq] at hrun, by rwa [hv_eq] at hvalid,
      by rwa [hd_eq] at hcost, γ_alg, hreal, by rw [hγ_alg_cost, hv_alt, hd_eq], ?_⟩
    rw [isALOTrajectory_def] at hALO ⊢; intro γ'; rw [hγ_alg_cost, hv_alt, hd_eq]; exact hALO γ'

end Theorem5

end Papers.arxiv_2304_06499
