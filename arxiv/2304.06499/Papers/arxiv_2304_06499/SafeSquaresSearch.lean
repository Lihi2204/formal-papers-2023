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

public import Papers.arxiv_2304_06499.SearchAlgorithm

/-!
# Safe-Squares A* Search Graph, Proposition 2, and Theorem 5 (`arXiv:2304.06499v1`)

This module wires Algorithm 2's safe-squares local obstacle discretization
(`DiscreteDTM.discreteLO` and `DiscreteDTM.safeSquaresFree`) directly into Algorithm 1's concrete
A* search framework (`SearchAlgorithm.lean`), proved entirely under standard Lean axioms:

* **Safe-Squares Search Vertices and Expansion**: `SafeSearchVertex`, the Algorithm 2 expansion
  operator `safeExpandSuccs`, and Proposition 1's grid-containment theorem
  (`safeExpandSuccs_subset_grid`) showing every successor lies in `{P_B} ∪ G.gridPointsFinset`.
* **Safe-Squares A* Instance**: `safeSearchGrid`, `safeSearchSuccs`, `safeSearchAStarInstance`,
  and heuristic consistency (`safeSearchAStarInstance_isConsistent`).
* **Proposition 2 (`proposition2_safeSquares_graph_finite`)**: finiteness of the set of all
  vertices reachable from `⟨P_A, 0⟩` in the altitude-bounded safe-squares A* search graph,
  discharged directly from `DiscreteDTM.proposition2_discrete_grid_finite`.
* **Theorem 5 on Safe Squares (`theorem5_safeSquares_aStar`)**: unconditional finite-step
  termination, soundness, optimality, and completeness of Algorithm 1 on
  `safeSearchAStarInstance` for every `DiscreteDTM` and `‖W‖ < V_{max}`.
* **Continuous Trajectory Realization (`safeValidAStarPath_to_realizedTrajectory`,
  `theorem5_safeSquares_realizesTrajectory`)**: whenever `G.safeSquaresFree` conservatively
  inner-approximates `p.freeSpace W DTM` from an obstacle-free start `DTM P_A ≤ -Z_A`, every
  valid safe-squares A* path—and every `.success d path` returned by Algorithm 1–2—is realized
  by a continuous obstacle-avoiding `FeasibleTrajectory` of exact altitude loss `d`.
-/

public section

namespace Papers.arxiv_2304_06499

/-! ### 1. Safe-Squares Search Graph and Algorithm 2 Expansion -/

/-- Vertex `(P_i, d_i)` of Algorithm 1–2's safe-squares discrete search graph over a `DiscreteDTM`
`G`, recording horizontal position `pos` and cumulative altitude loss `altLoss`. -/
@[ext]
structure SafeSearchVertex (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (G : DiscreteDTM) (Z_A : ℝ) (P_B : EuclideanSpace ℝ (Fin 2)) where
  /-- Horizontal position `P_i ∈ ℝ²`. -/
  pos : EuclideanSpace ℝ (Fin 2)
  /-- Cumulative altitude loss `d_i` from `(P_A, 0)` to `P_i`. -/
  altLoss : ℝ

/-- Classical decidable equality on `SafeSearchVertex`. -/
noncomputable scoped instance instDecidableEqSafeSearchVertex {p : AircraftParams}
    {W : EuclideanSpace ℝ (Fin 2)} {G : DiscreteDTM} {Z_A : ℝ}
    {P_B : EuclideanSpace ℝ (Fin 2)} :
    DecidableEq (SafeSearchVertex p W G Z_A P_B) :=
  Classical.decEq _

open scoped Papers.arxiv_2304_06499

/-- Finite horizontal candidate set `{P_A, P_B} ∪ G.gridPointsFinset` for Algorithm 2's
safe-squares search graph. -/
noncomputable def safeSearchGrid (G : DiscreteDTM) (P_A P_B : EuclideanSpace ℝ (Fin 2)) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
  insert P_A (insert P_B G.gridPointsFinset)

/-- Definitional unfolding of `safeSearchGrid`. -/
theorem safeSearchGrid_def (G : DiscreteDTM) (P_A P_B : EuclideanSpace ℝ (Fin 2)) :
    safeSearchGrid G P_A P_B =
      (let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
       insert P_A (insert P_B G.gridPointsFinset)) := by rfl

/-- Membership characterization of `safeSearchGrid`. -/
@[simp]
theorem mem_safeSearchGrid_iff (G : DiscreteDTM) (P_A P_B P : EuclideanSpace ℝ (Fin 2)) :
    P ∈ safeSearchGrid G P_A P_B ↔ P = P_A ∨ P = P_B ∨ P ∈ G.gridPointsFinset := by
  rw [safeSearchGrid_def]
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
  simp only [Finset.mem_insert]

/-- Algorithm 2 (`Expand` + `Calculate-Local-Obstacle-Map` using safe squares): returns `{P_B}`
when `P_B` is directly reachable in the safe-squares free space at `(pos, Z_A + altLoss)`, and
the set of standard Free Tangent Points of that safe-squares free space otherwise. -/
noncomputable def safeExpandSuccs (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (G : DiscreteDTM) (Z_A : ℝ) (P_B pos : EuclideanSpace ℝ (Fin 2)) (altLoss : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  @ite _
    (DirectlyReachable (G.safeSquaresFree (G.discreteLO p W pos (Z_A + altLoss))) pos P_B)
    (Classical.propDecidable _)
    {P_B}
    {P_T | IsStandardFTP (G.safeSquaresFree (G.discreteLO p W pos (Z_A + altLoss))) pos P_T}

/-- Definitional unfolding of `safeExpandSuccs`. -/
theorem safeExpandSuccs_def (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (G : DiscreteDTM) (Z_A : ℝ) (P_B pos : EuclideanSpace ℝ (Fin 2)) (altLoss : ℝ) :
    safeExpandSuccs p W G Z_A P_B pos altLoss =
      @ite _
        (DirectlyReachable (G.safeSquaresFree (G.discreteLO p W pos (Z_A + altLoss))) pos P_B)
        (Classical.propDecidable _)
        {P_B}
        {P_T | IsStandardFTP (G.safeSquaresFree (G.discreteLO p W pos (Z_A + altLoss))) pos P_T} :=
  by rfl

/-- Proposition 1 applied to Algorithm 2's safe-squares expansion: every horizontal successor
produced by `safeExpandSuccs` lies in `{P_B} ∪ G.gridPointsFinset`. -/
theorem safeExpandSuccs_subset_grid (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (G : DiscreteDTM) (Z_A : ℝ) (P_B pos : EuclideanSpace ℝ (Fin 2)) (altLoss : ℝ) :
    safeExpandSuccs p W G Z_A P_B pos altLoss ⊆
      insert P_B (G.gridPointsFinset : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro Q hQ
  rw [safeExpandSuccs_def] at hQ
  split_ifs at hQ with hreach
  · rw [Set.mem_singleton_iff] at hQ; exact Or.inl hQ
  · exact Or.inr (G.safeSquares_ftp_subset_grid (G.discreteLO p W pos (Z_A + altLoss)) pos Q hQ)

/-- Every horizontal successor produced by `safeExpandSuccs` lies in `safeSearchGrid G P_A P_B`. -/
theorem safeExpandSuccs_subset_safeSearchGrid (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (G : DiscreteDTM) (Z_A : ℝ) (P_A P_B pos : EuclideanSpace ℝ (Fin 2)) (altLoss : ℝ) :
    safeExpandSuccs p W G Z_A P_B pos altLoss ⊆
      (safeSearchGrid G P_A P_B : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro Q hQ
  rcases safeExpandSuccs_subset_grid p W G Z_A P_B pos altLoss hQ with hEq | hgrid
  · exact (mem_safeSearchGrid_iff G P_A P_B Q).mpr (Or.inr (Or.inl hEq))
  · exact (mem_safeSearchGrid_iff G P_A P_B Q).mpr (Or.inr (Or.inr hgrid))

/-! ### 2. Concrete A* Instance on Safe-Squares Search Graph -/

/-- Finite successor set for `SafeSearchVertex` in Algorithm 1–2 with target-cutoff pruning
`u.pos = P_B ∨ cutoff < u.altLoss`. By `safeExpandSuccs_subset_safeSearchGrid`, filtering
`safeSearchGrid G P_A P_B` captures all successors of `safeExpandSuccs` without loss. -/
noncomputable def safeSearchSuccs (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (G : DiscreteDTM) (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ)
    (P_B : EuclideanSpace ℝ (Fin 2)) (cutoff : ℝ)
    (u : SafeSearchVertex p W G Z_A P_B) : Finset (SafeSearchVertex p W G Z_A P_B) :=
  @ite _ (u.pos = P_B ∨ cutoff < u.altLoss) (Classical.propDecidable _) ∅
    ((@Finset.filter _ (fun q => q ∈ safeExpandSuccs p W G Z_A P_B u.pos u.altLoss)
        (Classical.decPred _) (safeSearchGrid G P_A P_B)).image
      (fun q => ⟨q, u.altLoss + p.aloManifold W (q - u.pos)⟩))

/-- Definitional unfolding of `safeSearchSuccs`. -/
theorem safeSearchSuccs_def (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (G : DiscreteDTM) (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ)
    (P_B : EuclideanSpace ℝ (Fin 2)) (cutoff : ℝ)
    (u : SafeSearchVertex p W G Z_A P_B) :
    safeSearchSuccs p W G P_A Z_A P_B cutoff u =
      @ite _ (u.pos = P_B ∨ cutoff < u.altLoss) (Classical.propDecidable _) ∅
        ((@Finset.filter _ (fun q => q ∈ safeExpandSuccs p W G Z_A P_B u.pos u.altLoss)
            (Classical.decPred _) (safeSearchGrid G P_A P_B)).image
          (fun q => ⟨q, u.altLoss + p.aloManifold W (q - u.pos)⟩)) := by rfl

/-- Concrete `AStarInstance` for Algorithm 1 running on Algorithm 2's safe-squares search graph
over `DiscreteDTM` `G` with altitude-loss pruning cutoff `cutoff`. -/
noncomputable def safeSearchAStarInstance (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (G : DiscreteDTM) (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ)
    (P_B : EuclideanSpace ℝ (Fin 2)) (cutoff : ℝ) :
    AStarInstance (SafeSearchVertex p W G Z_A P_B) where
  start := ⟨P_A, 0⟩
  goal := {v | v.pos = P_B}
  decGoal := Classical.decPred _
  succs := safeSearchSuccs p W G P_A Z_A P_B cutoff
  edgeCost u v := p.aloManifold W (v.pos - u.pos)
  h v := p.aloManifold W (P_B - v.pos)
  cutoff := cutoff

/-- Definitional unfolding of `safeSearchAStarInstance`. -/
theorem safeSearchAStarInstance_def (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (G : DiscreteDTM) (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ)
    (P_B : EuclideanSpace ℝ (Fin 2)) (cutoff : ℝ) :
    safeSearchAStarInstance p W G P_A Z_A P_B cutoff =
      { start := ⟨P_A, 0⟩, goal := {v | v.pos = P_B}, decGoal := Classical.decPred _
        succs := safeSearchSuccs p W G P_A Z_A P_B cutoff
        edgeCost := fun u v => p.aloManifold W (v.pos - u.pos)
        h := fun v => p.aloManifold W (P_B - v.pos), cutoff := cutoff } := by rfl

section SafeSquaresSearchProofs

variable {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)} {G : DiscreteDTM}
variable {P_A P_B : EuclideanSpace ℝ (Fin 2)} {Z_A cutoff : ℝ}

/-- Membership characterization of `safeSearchSuccs`: a vertex `v` is a successor of `u` iff
`u.pos ≠ P_B`, `u.altLoss ≤ cutoff`, `v.pos ∈ safeExpandSuccs ...`, and `v.altLoss` advances by
`M(v.pos - u.pos)`. -/
theorem mem_safeSearchSuccs_iff {u v : SafeSearchVertex p W G Z_A P_B} :
    v ∈ safeSearchSuccs p W G P_A Z_A P_B cutoff u ↔
      u.pos ≠ P_B ∧ u.altLoss ≤ cutoff ∧
        v.pos ∈ safeExpandSuccs p W G Z_A P_B u.pos u.altLoss ∧
        v.altLoss = u.altLoss + p.aloManifold W (v.pos - u.pos) := by
  classical
  rw [safeSearchSuccs_def]
  constructor
  · intro hv
    split_ifs at hv with hguard
    · exact (Finset.notMem_empty v hv).elim
    · push Not at hguard
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨_, hqExp⟩ := Finset.mem_filter.mp hq
      exact ⟨hguard.1, hguard.2, hqExp, rfl⟩
  · rintro ⟨hne, hle, hExp, halt⟩
    split_ifs with hguard
    · exact hguard.elim (fun h => (hne h).elim) (fun h => by linarith)
    · have hvGrid : v.pos ∈ safeSearchGrid G P_A P_B :=
        safeExpandSuccs_subset_safeSearchGrid p W G Z_A P_A P_B u.pos u.altLoss hExp
      exact Finset.mem_image.mpr
        ⟨v.pos, Finset.mem_filter.mpr ⟨hvGrid, hExp⟩, SafeSearchVertex.ext rfl halt.symm⟩

private lemma safeSearchSuccs_pos_ne {u v : SafeSearchVertex p W G Z_A P_B}
    (hv : v ∈ safeSearchSuccs p W G P_A Z_A P_B cutoff u) : v.pos ≠ u.pos := by
  obtain ⟨hne, _, hExp, _⟩ := mem_safeSearchSuccs_iff.mp hv
  rw [safeExpandSuccs_def] at hExp
  split_ifs at hExp with hreach
  · rw [Set.mem_singleton_iff] at hExp; rw [hExp]; exact hne.symm
  · exact IsStandardFTP.ne_source hExp

/-- The safe-squares A* instance satisfies `IsConsistentAStar` whenever `‖W‖ < V_{max}`. -/
theorem safeSearchAStarInstance_isConsistent (hW : ‖W‖ < p.V_max) :
    IsConsistentAStar (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) where
  h_nonneg v := p.aloManifold_nonneg hW (P_B - v.pos)
  h_goal v hv := by
    change v.pos = P_B at hv
    dsimp only [safeSearchAStarInstance]; rw [hv, sub_self, p.aloManifold_zero]
  cost_nonneg u v _ := p.aloManifold_nonneg hW (v.pos - u.pos)
  h_consistent u v _ := by
    dsimp only [safeSearchAStarInstance]
    have hsum : (v.pos - u.pos) + (P_B - v.pos) = P_B - u.pos := by abel
    rw [← hsum]
    exact p.aloManifold_add_le hW (v.pos - u.pos) (P_B - v.pos)

/-! ### 3. Proposition 2 (`prp:finiteGraph`) on the Safe-Squares Search Graph -/

private lemma safeValidAStarPath_chain_props (hW : ‖W‖ < p.V_max)
    {u v : SafeSearchVertex p W G Z_A P_B} {path : List (SafeSearchVertex p W G Z_A P_B)}
    (hp : ValidAStarPath (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) u v path)
    (huS : u.pos ∈ safeSearchGrid G P_A P_B) (M_step : ℝ)
    (hM : ∀ x ∈ safeSearchGrid G P_A P_B, ∀ y ∈ safeSearchGrid G P_A P_B,
      p.aloManifold W (y - x) ≤ M_step) :
    ValidStepChain p W (safeSearchGrid G P_A P_B) (path.map SafeSearchVertex.pos) ∧
      (path.map SafeSearchVertex.pos).head? = some u.pos ∧
      (path.map SafeSearchVertex.pos).getLast? = some v.pos ∧
      chainAltLoss p W (path.map SafeSearchVertex.pos) = v.altLoss - u.altLoss ∧
      (v = u ∨ v.altLoss ≤ max 0 cutoff + M_step) := by
  induction hp with
  | single u =>
    exact ⟨(validStepChain_iff_of_wind_lt p hW _ _).mpr ⟨List.cons_ne_nil _ _,
      fun _ hP => by rwa [List.mem_singleton.mp hP], List.isChain_singleton _⟩,
      rfl, rfl, by simp, Or.inl rfl⟩
  | @cons u w v rest hEdge _ ih =>
    obtain ⟨_, hu_le, hwExp, hwAlt⟩ := mem_safeSearchSuccs_iff.mp hEdge
    have hwS : w.pos ∈ safeSearchGrid G P_A P_B :=
      safeExpandSuccs_subset_safeSearchGrid p W G Z_A P_A P_B u.pos u.altLoss hwExp
    obtain ⟨hch, hhead, hlast, hloss, hv_bnd⟩ := ih hwS
    rw [validStepChain_iff_of_wind_lt p hW] at hch
    cases hrm : rest.map SafeSearchVertex.pos with
    | nil => exact (hch.1 hrm).elim
    | cons q tl =>
      rw [hrm] at hhead hlast hloss hch
      obtain rfl : q = w.pos := Option.some.inj hhead
      have hch_all : List.IsChain (· ≠ ·) ((u :: rest).map SafeSearchVertex.pos) := by
        rw [List.map_cons, hrm]
        exact List.isChain_cons_cons.mpr ⟨(safeSearchSuccs_pos_ne hEdge).symm, hch.2.2⟩
      refine ⟨(validStepChain_iff_of_wind_lt p hW _ _).mpr ⟨List.cons_ne_nil _ _,
        fun P hP => (List.mem_cons.mp hP).elim (fun h => h ▸ huS)
          (fun hP' => hch.2.1 P (hrm ▸ hP')), hch_all⟩,
        rfl, by rw [List.map_cons, hrm, List.getLast?_cons_cons]; exact hlast,
        by rw [List.map_cons, hrm, chainAltLoss_cons_cons, hloss]; linarith, Or.inr ?_⟩
      rcases hv_bnd with rfl | hle
      · linarith [hM u.pos huS v.pos hwS, le_max_right (0 : ℝ) cutoff]
      · exact hle

/-- Proposition 2 (`prp:finiteGraph`) on Algorithm 1–2's safe-squares search graph: for any
`DiscreteDTM` `G`, wind `‖W‖ < V_{max}`, and altitude-loss cutoff `cutoff`, the set of all
vertices reachable from `⟨P_A, 0⟩` in `safeSearchAStarInstance` is finite. -/
theorem proposition2_safeSquares_graph_finite (hW : ‖W‖ < p.V_max) :
    {v : SafeSearchVertex p W G Z_A P_B |
      ∃ path, ValidAStarPath (safeSearchAStarInstance p W G P_A Z_A P_B cutoff)
        ⟨P_A, 0⟩ v path}.Finite := by
  let S := safeSearchGrid G P_A P_B
  have hPA : P_A ∈ S := (mem_safeSearchGrid_iff G P_A P_B P_A).mpr (Or.inl rfl)
  let vals := (S ×ˢ S).image (fun q => p.aloManifold W (q.2 - q.1))
  have hne : vals.Nonempty := ⟨p.aloManifold W (P_A - P_A),
    Finset.mem_image.mpr ⟨(P_A, P_A), Finset.mem_product.mpr ⟨hPA, hPA⟩, rfl⟩⟩
  set M_step := vals.max' hne
  have hM : ∀ x ∈ S, ∀ y ∈ S, p.aloManifold W (y - x) ≤ M_step := fun x hx y hy =>
    Finset.le_max' vals _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)
  have hM0 : 0 ≤ M_step := by
    have := hM P_A hPA P_A hPA; rwa [sub_self, p.aloManifold_zero] at this
  have hfin := @DiscreteDTM.proposition2_discrete_grid_finite (Classical.decEq _) G p W hW
    P_A P_B (max 0 cutoff + M_step)
  let φ : SafeSearchVertex p W G Z_A P_B → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun v => (v.pos, v.altLoss)
  have hφ_inj : Function.Injective φ := fun _ _ h =>
    SafeSearchVertex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine Set.Finite.of_finite_image (hfin.subset ?_) hφ_inj.injOn
  rintro _ ⟨v, ⟨path, hp⟩, rfl⟩
  obtain ⟨hch, hhead, hlast, hloss, hv_bnd⟩ :=
    safeValidAStarPath_chain_props hW hp hPA M_step hM
  refine ⟨path.map SafeSearchVertex.pos, hch, hhead, hlast, by simpa using hloss, ?_⟩
  rcases hv_bnd with rfl | hle
  · exact add_nonneg (le_max_left _ _) hM0
  · exact hle

/-! ### 4. Theorem 5 on Algorithm 1–2's Safe-Squares Search Graph -/

/-- Theorem 5 (`thrm:AlgoObtainsTheALoTraj`) on Algorithm 1–2's discrete safe-squares search graph:
for any `DiscreteDTM` `G`, wind `‖W‖ < V_{max}`, and altitude-loss cutoff `cutoff`, Algorithm 1
unconditionally terminates in finitely many iterations (discharged by
`proposition2_safeSquares_graph_finite`), returning:
* `some (.success d path)` achieving the minimum altitude loss among all valid paths to `P_B`
  whenever any such path has cost at most `cutoff`; and
* `some .failure` whenever every valid path to `P_B` exceeds `cutoff`. -/
theorem theorem5_safeSquares_aStar (hW : ‖W‖ < p.V_max) :
    ∃ (N : ℕ) (res : AStarResult (SafeSearchVertex p W G Z_A P_B)),
      aStarRun (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) N
          (aStarInit (safeSearchAStarInstance p W G P_A Z_A P_B cutoff)) = some res ∧
      match res with
      | .success d path =>
          (∃ v, v.pos = P_B ∧
            ValidAStarPath (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) ⟨P_A, 0⟩ v path) ∧
          pathCost (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) path = d ∧
          d ≤ cutoff ∧
          ∀ v' path', v'.pos = P_B →
            ValidAStarPath (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) ⟨P_A, 0⟩ v' path' →
            d ≤ pathCost (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) path'
      | .failure =>
          ∀ v' path', v'.pos = P_B →
            ValidAStarPath (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) ⟨P_A, 0⟩ v' path' →
            cutoff < pathCost (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) path' := by
  let inst := safeSearchAStarInstance p W G P_A Z_A P_B cutoff
  have hc : IsConsistentAStar inst := safeSearchAStarInstance_isConsistent hW
  have hfin := proposition2_safeSquares_graph_finite (G := G) (P_A := P_A) (Z_A := Z_A)
    (P_B := P_B) (cutoff := cutoff) hW
  let V_r := hfin.toFinset
  obtain ⟨res, hrun⟩ :=
    aStar_terminates inst V_r (fun v path hp => hfin.mem_toFinset.mpr ⟨path, hp⟩)
  refine ⟨V_r.card + 1, res, hrun, ?_⟩
  cases res with
  | failure => exact aStar_complete hc hrun
  | success d path => exact aStar_sound_and_optimal hc hrun

/-! ### 5. Continuous Obstacle-Avoiding Trajectory Realization -/

private lemma pwInt {E : Type*} [NormedAddCommGroup E] {f₁ f₂ : ℝ → E} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : IntervalIntegrable f₁ MeasureTheory.volume 0 a)
    (h₂ : IntervalIntegrable f₂ MeasureTheory.volume 0 b) :
    IntervalIntegrable (fun t => if t ≤ a then f₁ t else f₂ (t - a))
      MeasureTheory.volume 0 (a + b) := by
  have hL : IntervalIntegrable (fun t => if t ≤ a then f₁ t else f₂ (t - a))
      MeasureTheory.volume 0 a := h₁.congr fun t ht => by
    rw [Set.uIoc_of_le ha] at ht
    exact (ite_eq_left_iff.mpr fun h => (h ht.2).elim).symm
  have hsh : IntervalIntegrable (fun t => f₂ (t - a)) MeasureTheory.volume a (a + b) := by
    simpa [add_comm b a] using h₂.comp_sub_right a
  exact hL.trans (hsh.congr fun t ht => by
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hb)] at ht
    exact (ite_eq_right_iff.mpr fun h => absurd ht.1 (not_lt.mpr h)).symm)

private lemma pwInt_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ g : ℝ → E} {a t : ℝ} (ht0 : 0 ≤ t) (hta : t ≤ a) :
    ∫ s in (0 : ℝ)..t, (if s ≤ a then f₁ s else g s) = ∫ s in (0 : ℝ)..t, f₁ s :=
  intervalIntegral.integral_congr fun s hs => by
    rw [Set.uIcc_of_le ht0] at hs
    exact ite_eq_left_iff.mpr fun h => (h (le_trans hs.2 hta)).elim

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

private noncomputable def safeStraightFeas {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW : ‖W‖ < p.V_max) {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} {Z₁ : ℝ}
    (hreach : DirectlyReachable (p.freeSpace W DTM P₁ Z₁) P₁ P₂) :
    FeasibleTrajectory p W DTM P₁ Z₁ P₂ where
  toFreeSpaceTrajectory := straightGlideTrajectory hW P₁ P₂
  hclear := fun t ht => by
    have hmem : (straightGlideTrajectory hW P₁ P₂).pos t ∈ p.freeSpace W DTM P₁ Z₁ :=
      (directlyReachable_iff_visibleIn.mp hreach).segment_subset
        (straightGlideTrajectory_pos_mem_segment hW P₁ P₂ ht)
    rw [p.mem_freeSpace_iff, p.localObstacleFn_def] at hmem
    rw [straightGlideTrajectory_altLossAt hW P₁ P₂ ht]; linarith

private noncomputable def safeAppendFeas {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)} {Z₁ : ℝ}
    (γ₁ : FeasibleTrajectory p W DTM P₁ Z₁ P₂)
    (γ₂ : FeasibleTrajectory p W DTM P₂ (Z₁ + γ₁.cost) P₃) :
    FeasibleTrajectory p W DTM P₁ Z₁ P₃ where
  t_f := γ₁.t_f + γ₂.t_f
  ht_f := add_nonneg γ₁.ht_f γ₂.ht_f
  V := fun t => if t ≤ γ₁.t_f then γ₁.V t else γ₂.V (t - γ₁.t_f)
  ψ := fun t => if t ≤ γ₁.t_f then γ₁.ψ t else γ₂.ψ (t - γ₁.t_f)
  pos := fun t => if t ≤ γ₁.t_f then γ₁.pos t else γ₂.pos (t - γ₁.t_f)
  hV_mem := fun t ht => by
    split_ifs with hle
    · exact γ₁.hV_mem t ⟨ht.1, hle⟩
    · exact γ₂.hV_mem (t - γ₁.t_f) ⟨by linarith, by linarith [ht.2]⟩
  hV_int := pwInt γ₁.ht_f γ₂.ht_f γ₁.hV_int γ₂.hV_int
  hvel_int := by
    have hfn : (fun t => (if t ≤ γ₁.t_f then γ₁.V t else γ₂.V (t - γ₁.t_f)) •
          headingVec (if t ≤ γ₁.t_f then γ₁.ψ t else γ₂.ψ (t - γ₁.t_f)) + W) =
        fun t => if t ≤ γ₁.t_f then γ₁.V t • headingVec (γ₁.ψ t) + W
          else γ₂.V (t - γ₁.t_f) • headingVec (γ₂.ψ (t - γ₁.t_f)) + W := by
      ext t; split_ifs <;> rfl
    rw [hfn]
    exact pwInt γ₁.ht_f γ₂.ht_f γ₁.hvel_int γ₂.hvel_int
  hsink_int := by
    have hfn : (fun t => p.sinkRate (if t ≤ γ₁.t_f then γ₁.V t else γ₂.V (t - γ₁.t_f)) 0) =
        fun t => if t ≤ γ₁.t_f then p.sinkRate (γ₁.V t) 0
          else p.sinkRate (γ₂.V (t - γ₁.t_f)) 0 := by
      ext t; split_ifs <;> rfl
    rw [hfn]
    exact pwInt γ₁.ht_f γ₂.ht_f γ₁.hsink_int γ₂.hsink_int
  hpos_eq := fun t ht => by
    have hfn : (fun s => (if s ≤ γ₁.t_f then γ₁.V s else γ₂.V (s - γ₁.t_f)) •
          headingVec (if s ≤ γ₁.t_f then γ₁.ψ s else γ₂.ψ (s - γ₁.t_f)) + W) =
        fun s => if s ≤ γ₁.t_f then γ₁.V s • headingVec (γ₁.ψ s) + W
          else γ₂.V (s - γ₁.t_f) • headingVec (γ₂.ψ (s - γ₁.t_f)) + W := by
      ext s; split_ifs <;> rfl
    rw [hfn]; split_ifs with hle
    · rw [pwInt_le ht.1 hle]
      exact γ₁.hpos_eq t ⟨ht.1, hle⟩
    · have hs : t - γ₁.t_f ∈ Set.Icc 0 γ₂.t_f := ⟨by linarith, by linarith [ht.2]⟩
      have h1 := γ₁.hpos_eq γ₁.t_f ⟨γ₁.ht_f, le_rfl⟩
      rw [γ₁.hpos_end] at h1
      have ht_eq : γ₁.t_f + (t - γ₁.t_f) = t := by ring
      have hint_eq := pwInt_add (f₁ := fun s => γ₁.V s • headingVec (γ₁.ψ s) + W)
        (f₂ := fun s => γ₂.V s • headingVec (γ₂.ψ s) + W)
        γ₁.ht_f γ₂.ht_f hs γ₁.hvel_int γ₂.hvel_int
      rw [ht_eq] at hint_eq
      rw [hint_eq, ← add_assoc, ← h1]
      exact γ₂.hpos_eq (t - γ₁.t_f) hs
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
          else p.sinkRate (γ₂.V (s - γ₁.t_f)) 0 := by
      ext s; split_ifs <;> rfl
    rw [hfn]; split_ifs with hle
    · rw [pwInt_le ht.1 hle, ← γ₁.altLossAt_def]
      exact γ₁.hclear t ⟨ht.1, hle⟩
    · have hs : t - γ₁.t_f ∈ Set.Icc 0 γ₂.t_f := ⟨by linarith, by linarith [ht.2]⟩
      have ht_eq : γ₁.t_f + (t - γ₁.t_f) = t := by ring
      have hint_eq := pwInt_add (f₁ := fun s => p.sinkRate (γ₁.V s) 0)
        (f₂ := fun s => p.sinkRate (γ₂.V s) 0)
        γ₁.ht_f γ₂.ht_f hs γ₁.hsink_int γ₂.hsink_int
      rw [ht_eq] at hint_eq
      rw [hint_eq, ← γ₁.cost_def, ← γ₂.altLossAt_def, ← add_assoc]
      exact γ₂.hclear (t - γ₁.t_f) hs

private lemma safeAppendFeas_t_f {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)} {Z₁ : ℝ}
    (γ₁ : FeasibleTrajectory p W DTM P₁ Z₁ P₂)
    (γ₂ : FeasibleTrajectory p W DTM P₂ (Z₁ + γ₁.cost) P₃) :
    (safeAppendFeas γ₁ γ₂).t_f = γ₁.t_f + γ₂.t_f := rfl

private lemma safeAppendFeas_pos_add {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)} {Z₁ : ℝ}
    (γ₁ : FeasibleTrajectory p W DTM P₁ Z₁ P₂)
    (γ₂ : FeasibleTrajectory p W DTM P₂ (Z₁ + γ₁.cost) P₃) {s : ℝ} (hs : 0 ≤ s) :
    (safeAppendFeas γ₁ γ₂).pos (γ₁.t_f + s) = γ₂.pos s := by
  dsimp only [safeAppendFeas]; split_ifs with hle
  · rw [le_antisymm (by linarith) hs, add_zero, γ₁.hpos_end, γ₂.pos_zero]
  · rw [add_sub_cancel_left]

private lemma safeAppendFeas_altLossAt_add {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)} {Z₁ : ℝ}
    (γ₁ : FeasibleTrajectory p W DTM P₁ Z₁ P₂)
    (γ₂ : FeasibleTrajectory p W DTM P₂ (Z₁ + γ₁.cost) P₃) {s : ℝ}
    (hs : s ∈ Set.Icc 0 γ₂.t_f) :
    (safeAppendFeas γ₁ γ₂).altLossAt (γ₁.t_f + s) = γ₁.cost + γ₂.altLossAt s := by
  rw [FreeSpaceTrajectory.altLossAt_def]; dsimp only [safeAppendFeas]
  have hfn : (fun u => p.sinkRate (if u ≤ γ₁.t_f then γ₁.V u else γ₂.V (u - γ₁.t_f)) 0) =
      fun u => if u ≤ γ₁.t_f then p.sinkRate (γ₁.V u) 0
        else p.sinkRate (γ₂.V (u - γ₁.t_f)) 0 := by ext u; split_ifs <;> rfl
  rw [hfn, pwInt_add (f₁ := fun u => p.sinkRate (γ₁.V u) 0)
    (f₂ := fun u => p.sinkRate (γ₂.V u) 0) γ₁.ht_f γ₂.ht_f hs γ₁.hsink_int γ₂.hsink_int,
    ← γ₁.cost_def, ← γ₂.altLossAt_def]

private lemma safeAppendFeas_cost {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)} {Z₁ : ℝ}
    (γ₁ : FeasibleTrajectory p W DTM P₁ Z₁ P₂)
    (γ₂ : FeasibleTrajectory p W DTM P₂ (Z₁ + γ₁.cost) P₃) :
    (safeAppendFeas γ₁ γ₂).cost = γ₁.cost + γ₂.cost := by
  rw [← FreeSpaceTrajectory.altLossAt_end, safeAppendFeas_t_f,
    safeAppendFeas_altLossAt_add γ₁ γ₂ ⟨γ₂.ht_f, le_rfl⟩, FreeSpaceTrajectory.altLossAt_end]

private noncomputable def safeCastFeasible {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P₁ P₂ B₁ B₂ : EuclideanSpace ℝ (Fin 2)} {Z₁ Z₂ : ℝ}
    (hP : P₁ = P₂) (hZ : Z₁ = Z₂) (hB : B₁ = B₂)
    (γ : FeasibleTrajectory p W DTM P₁ Z₁ B₁) : FeasibleTrajectory p W DTM P₂ Z₂ B₂ := by
  subst hP; subst hZ; subst hB; exact γ

private lemma safeCastFeasible_cost {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P₁ P₂ B₁ B₂ : EuclideanSpace ℝ (Fin 2)} {Z₁ Z₂ : ℝ}
    (hP : P₁ = P₂) (hZ : Z₁ = Z₂) (hB : B₁ = B₂)
    (γ : FeasibleTrajectory p W DTM P₁ Z₁ B₁) :
    (safeCastFeasible hP hZ hB γ).cost = γ.cost := by subst hP; subst hZ; subst hB; rfl

private lemma safeCastFeasible_t_f {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P₁ P₂ B₁ B₂ : EuclideanSpace ℝ (Fin 2)} {Z₁ Z₂ : ℝ}
    (hP : P₁ = P₂) (hZ : Z₁ = Z₂) (hB : B₁ = B₂)
    (γ : FeasibleTrajectory p W DTM P₁ Z₁ B₁) :
    (safeCastFeasible hP hZ hB γ).t_f = γ.t_f := by subst hP; subst hZ; subst hB; rfl

private lemma safeCastFeasible_pos {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P₁ P₂ B₁ B₂ : EuclideanSpace ℝ (Fin 2)} {Z₁ Z₂ : ℝ}
    (hP : P₁ = P₂) (hZ : Z₁ = Z₂) (hB : B₁ = B₂)
    (γ : FeasibleTrajectory p W DTM P₁ Z₁ B₁) (t : ℝ) :
    (safeCastFeasible hP hZ hB γ).pos t = γ.pos t := by subst hP; subst hZ; subst hB; rfl

private lemma safeCastFeasible_altLossAt {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P₁ P₂ B₁ B₂ : EuclideanSpace ℝ (Fin 2)} {Z₁ Z₂ : ℝ}
    (hP : P₁ = P₂) (hZ : Z₁ = Z₂) (hB : B₁ = B₂)
    (γ : FeasibleTrajectory p W DTM P₁ Z₁ B₁) (t : ℝ) :
    (safeCastFeasible hP hZ hB γ).altLossAt t = γ.altLossAt t := by
  subst hP; subst hZ; subst hB; rfl

private lemma safeValidAStarPath_to_realized_aux (hW : ‖W‖ < p.V_max)
    {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hSafe : ∀ P d, 0 ≤ d →
      G.safeSquaresFree (G.discreteLO p W P (Z_A + d)) ⊆ p.freeSpace W DTM P (Z_A + d))
    {u v : SafeSearchVertex p W G Z_A P_B} {path : List (SafeSearchVertex p W G Z_A P_B)}
    (hp : ValidAStarPath (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) u v path)
    (hu : 0 ≤ u.altLoss ∧ DTM u.pos ≤ -(Z_A + u.altLoss)) :
    ∃ (γ : FeasibleTrajectory p W DTM u.pos (Z_A + u.altLoss) v.pos) (times : List ℝ),
      γ.cost = v.altLoss - u.altLoss ∧ times.length = path.length ∧ times.IsChain (· ≤ ·) ∧
      times.head? = some 0 ∧ times.getLast? = some γ.t_f ∧ (∀ t ∈ times, t ∈ Set.Icc 0 γ.t_f) ∧
      ∀ (i : ℕ) (hi_t : i < times.length) (hi_p : i < path.length),
        γ.pos (times[i]'hi_t) = (path[i]'hi_p).pos ∧
        u.altLoss + γ.altLossAt (times[i]'hi_t) = (path[i]'hi_p).altLoss := by
  induction hp with
  | single u =>
    have hmem : u.pos ∈ p.freeSpace W DTM u.pos (Z_A + u.altLoss) := by
      rw [p.mem_freeSpace_iff, p.localObstacleFn_def, sub_self, p.aloManifold_zero]
      linarith [hu.2]
    let γ := safeStraightFeas hW (directlyReachable_self_iff.mpr hmem)
    have htf : γ.t_f = 0 := by
      dsimp only [γ, safeStraightFeas]
      rw [straightGlideTrajectory_t_f, sub_self, norm_zero, zero_div]
    have hcost : γ.cost = 0 := by
      dsimp only [γ, safeStraightFeas]
      rw [straightGlideTrajectory_cost, sub_self, p.aloManifold_zero]
    refine ⟨γ, [0], by rw [hcost, sub_self], rfl, List.isChain_singleton _, rfl,
      by rw [htf]; rfl, fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨le_rfl, γ.ht_f⟩,
      fun i hi_t _ => ?_⟩
    obtain rfl : i = 0 := by rw [List.length_singleton] at hi_t; omega
    simp only [List.getElem_cons_zero, γ.pos_zero, FreeSpaceTrajectory.altLossAt_zero, add_zero,
      and_self]
  | @cons u w v rest hEdge _ ih =>
    obtain ⟨_, _, hwExp, hwAlt⟩ := mem_safeSearchSuccs_iff.mp hEdge
    have hreach_safe :
        DirectlyReachable (G.safeSquaresFree (G.discreteLO p W u.pos (Z_A + u.altLoss)))
          u.pos w.pos := by
      rw [safeExpandSuccs_def] at hwExp
      split_ifs at hwExp with hdr
      · rw [Set.mem_singleton_iff] at hwExp; rwa [hwExp]
      · rw [Set.mem_ofPred_eq, isStandardFTP_def] at hwExp; exact hwExp.1
    have hreach : DirectlyReachable (p.freeSpace W DTM u.pos (Z_A + u.altLoss)) u.pos w.pos :=
      (directlyReachable_def _ _ _).mpr fun t ht =>
        hSafe u.pos u.altLoss hu.1 ((directlyReachable_def _ _ _).mp hreach_safe t ht)
    have hw0 : 0 ≤ w.altLoss := by
      rw [hwAlt]; exact add_nonneg hu.1 (p.aloManifold_nonneg hW (w.pos - u.pos))
    have hw_clear : DTM w.pos ≤ -(Z_A + w.altLoss) := by
      have hw_free : w.pos ∈ p.freeSpace W DTM u.pos (Z_A + u.altLoss) := by
        have h1 := (directlyReachable_def _ _ _).mp hreach 1 ⟨zero_le_one, le_rfl⟩
        rwa [convexCombFrom_one] at h1
      rw [p.mem_freeSpace_iff, p.localObstacleFn_def] at hw_free; linarith
    obtain ⟨γ₂, times₂, hγ₂_cost, hlen₂, hch₂, hhead₂, hlast₂, hmem₂, hpt₂⟩ :=
      ih ⟨hw0, hw_clear⟩
    let γ₁ := safeStraightFeas hW hreach
    have hγ₁_cost : γ₁.cost = p.aloManifold W (w.pos - u.pos) := by
      dsimp only [γ₁, safeStraightFeas]; exact straightGlideTrajectory_cost hW u.pos w.pos
    have hZ : Z_A + w.altLoss = Z_A + u.altLoss + γ₁.cost := by rw [hγ₁_cost, hwAlt]; ring
    let γ₂' := safeCastFeasible rfl hZ rfl γ₂
    let γ := safeAppendFeas γ₁ γ₂'
    let times := (0 : ℝ) :: times₂.map (fun t => γ₁.t_f + t)
    have hγ_tf : γ.t_f = γ₁.t_f + γ₂.t_f := by
      dsimp only [γ, γ₂']; rw [safeAppendFeas_t_f, safeCastFeasible_t_f]
    have hγ_cost : γ.cost = γ₁.cost + γ₂.cost := by
      dsimp only [γ, γ₂']; rw [safeAppendFeas_cost, safeCastFeasible_cost]
    refine ⟨γ, times, by rw [hγ_cost, hγ₁_cost, hγ₂_cost]; linarith [hwAlt],
      by simp only [times, List.length_cons, List.length_map, hlen₂], ?_, rfl, ?_, ?_, ?_⟩
    · cases times₂ with
      | nil => cases hhead₂
      | cons t₀ tl =>
        obtain rfl : t₀ = 0 := Option.some.inj hhead₂
        dsimp only [times]; rw [List.map_cons, List.isChain_cons_cons]
        exact ⟨by linarith [γ₁.ht_f],
          List.isChain_map_of_isChain _ (fun _ _ _ => by linarith) hch₂⟩
    · cases times₂ with
      | nil => cases hhead₂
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
        have hj_t : j < times₂.length := by
          simp only [times, List.length_cons, List.length_map] at hi_t; omega
        have hj_p : j < rest.length := by
          simp only [List.length_cons] at hi_p; omega
        have ht_mem := hmem₂ (times₂[j]'hj_t) (List.getElem_mem hj_t)
        have hpt := hpt₂ j hj_t hj_p
        have hidx : times[j + 1]'hi_t = γ₁.t_f + times₂[j]'hj_t := by
          simp only [times, List.getElem_cons_succ, List.getElem_map]
        have ht_mem' : times₂[j]'hj_t ∈ Set.Icc 0 γ₂'.t_f := by
          dsimp only [γ₂']; rw [safeCastFeasible_t_f]; exact ht_mem
        dsimp only [γ]
        rw [hidx, safeAppendFeas_pos_add γ₁ γ₂' ht_mem.1,
          safeAppendFeas_altLossAt_add γ₁ γ₂' ht_mem']
        dsimp only [γ₂']
        rw [safeCastFeasible_pos, safeCastFeasible_altLossAt, hγ₁_cost]
        simp only [List.getElem_cons_succ]; exact ⟨hpt.1, by linarith [hwAlt, hpt.2]⟩

private lemma safeValidAStarPath_pathCost
    {u v : SafeSearchVertex p W G Z_A P_B} {path : List (SafeSearchVertex p W G Z_A P_B)}
    (hp : ValidAStarPath (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) u v path) :
    pathCost (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) path = v.altLoss - u.altLoss := by
  induction hp with
  | single u => simp only [pathCost_singleton, sub_self]
  | @cons u w v rest hEdge hRest ih =>
    have hwAlt := (mem_safeSearchSuccs_iff.mp hEdge).2.2.2
    have hpc : pathCost (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) (u :: rest) =
        p.aloManifold W (w.pos - u.pos) +
          pathCost (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) rest := by
      cases hRest with
      | single _ => rw [pathCost_cons_cons]; rfl
      | cons _ _ => rw [pathCost_cons_cons]; rfl
    rw [hpc, ih, hwAlt]; ring

/-- Every valid A* path from `⟨P_A, 0⟩` to a goal vertex `v` (`v.pos = P_B`) in
`safeSearchAStarInstance` is realized by a continuous obstacle-avoiding `FeasibleTrajectory` of
exact altitude loss `v.altLoss` whenever `G.safeSquaresFree` conservatively inner-approximates
`p.freeSpace W DTM`. -/
theorem safeValidAStarPath_to_realizedTrajectory (hW : ‖W‖ < p.V_max)
    {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} (hPA_clear : DTM P_A ≤ -Z_A)
    (hSafe : ∀ P d, 0 ≤ d →
      G.safeSquaresFree (G.discreteLO p W P (Z_A + d)) ⊆ p.freeSpace W DTM P (Z_A + d))
    {v : SafeSearchVertex p W G Z_A P_B} {path : List (SafeSearchVertex p W G Z_A P_B)}
    (hp : ValidAStarPath (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) ⟨P_A, 0⟩ v path)
    (hv_pos : v.pos = P_B) :
    ∃ γ_alg : FeasibleTrajectory p W DTM P_A Z_A P_B,
      γ_alg.cost = v.altLoss ∧
      RealizesSearchPath
        (path.map fun u => (⟨u.pos, u.altLoss⟩ : SearchVertex p W DTM Z_A P_B)) γ_alg := by
  obtain ⟨γ₀, times, hcost₀, hlen, hch, hhead, hlast, _, hpt⟩ :=
    safeValidAStarPath_to_realized_aux hW hSafe hp ⟨le_rfl, by rwa [add_zero]⟩
  let γ_alg := safeCastFeasible rfl (add_zero Z_A) hv_pos γ₀
  refine ⟨γ_alg, ?_, (realizesSearchPath_def _ _).mpr ⟨times, ?_, hch, hhead, ?_, ?_⟩⟩
  · dsimp only [γ_alg]; rw [safeCastFeasible_cost, hcost₀, sub_zero]
  · rw [List.length_map, hlen]
  · dsimp only [γ_alg]; rw [safeCastFeasible_t_f, hlast]
  · intro i hi_t hi_p
    have hi_p' : i < path.length := by rw [List.length_map] at hi_p; exact hi_p
    have h := hpt i hi_t hi_p'
    dsimp only [γ_alg]
    rw [safeCastFeasible_pos, safeCastFeasible_altLossAt]
    simp only [List.getElem_map]
    exact ⟨h.1, by linarith [h.2]⟩

/-- Theorem 5 (`thrm:AlgoObtainsTheALoTraj`) with continuous trajectory realization on
Algorithm 1–2's safe-squares search graph: under `‖W‖ < V_{max}`, starting terrain clearance
`DTM P_A ≤ -Z_A`, and conservative safe-squares inner approximation
`G.safeSquaresFree ⊆ p.freeSpace W DTM`, Algorithm 1 terminates in finitely many iterations and,
whenever it succeeds with `some (.success d path)`, recovers a continuous obstacle-avoiding
`FeasibleTrajectory` of exact altitude loss `d` realizing every waypoint of `path`. -/
theorem theorem5_safeSquares_realizesTrajectory (hW : ‖W‖ < p.V_max)
    {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} (hPA_clear : DTM P_A ≤ -Z_A)
    (hSafe : ∀ P d, 0 ≤ d →
      G.safeSquaresFree (G.discreteLO p W P (Z_A + d)) ⊆ p.freeSpace W DTM P (Z_A + d)) :
    ∃ (N : ℕ) (res : AStarResult (SafeSearchVertex p W G Z_A P_B)),
      aStarRun (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) N
          (aStarInit (safeSearchAStarInstance p W G P_A Z_A P_B cutoff)) = some res ∧
      match res with
      | .success d path =>
          (∃ v, v.pos = P_B ∧
            ValidAStarPath (safeSearchAStarInstance p W G P_A Z_A P_B cutoff)
              ⟨P_A, 0⟩ v path) ∧
          pathCost (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) path = d ∧
          d ≤ cutoff ∧
          (∀ v' path', v'.pos = P_B →
            ValidAStarPath (safeSearchAStarInstance p W G P_A Z_A P_B cutoff)
              ⟨P_A, 0⟩ v' path' →
            d ≤ pathCost (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) path') ∧
          ∃ γ_alg : FeasibleTrajectory p W DTM P_A Z_A P_B,
            γ_alg.cost = d ∧
            RealizesSearchPath
              (path.map fun u => (⟨u.pos, u.altLoss⟩ : SearchVertex p W DTM Z_A P_B)) γ_alg
      | .failure =>
          ∀ v' path', v'.pos = P_B →
            ValidAStarPath (safeSearchAStarInstance p W G P_A Z_A P_B cutoff)
              ⟨P_A, 0⟩ v' path' →
            cutoff < pathCost (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) path' := by
  obtain ⟨N, res, hrun, hspec⟩ := theorem5_safeSquares_aStar (G := G) (P_A := P_A)
    (Z_A := Z_A) (P_B := P_B) (cutoff := cutoff) hW
  refine ⟨N, res, hrun, ?_⟩
  cases res with
  | failure => exact hspec
  | success d path =>
    obtain ⟨⟨v, hv_pos, hv_path⟩, hcost, hcut, hmin⟩ := hspec
    obtain ⟨γ_alg, hγ_cost, hreal⟩ :=
      safeValidAStarPath_to_realizedTrajectory hW hPA_clear hSafe hv_path hv_pos
    have hv_alt : v.altLoss = d := by
      have hpc := safeValidAStarPath_pathCost hv_path
      change pathCost (safeSearchAStarInstance p W G P_A Z_A P_B cutoff) path =
        v.altLoss - 0 at hpc
      linarith
    exact ⟨⟨v, hv_pos, hv_path⟩, hcost, hcut, hmin, γ_alg, by rw [hγ_cost, hv_alt], hreal⟩

end SafeSquaresSearchProofs

end Papers.arxiv_2304_06499
