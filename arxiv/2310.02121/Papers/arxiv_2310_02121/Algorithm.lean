module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Crnković, Stefan Ivić, Mila Zovko,
   "Fast algorithm for centralized multi-agent maze exploration", arXiv:2310.02121 (v2),
   https://arxiv.org/abs/2310.02121, DOI: https://doi.org/10.3390/math14193613. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02121.JacobiConvergence
public import Papers.arxiv_2310_02121.BlackRedSOR

import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Sensor Discovery, Sequential Multi-Agent Control, and Collision Avoidance

This module formalizes dynamic sensor discovery of an unknown orthogonal maze, the induced
discovered sub-maze and local zero-source stopping criterion, sequential multi-agent
steepest-ascent control with intra-step source zeroing and optional collision avoidance (AC),
bridges from the Jacobi and Black-Red SOR solvers to the discovered-domain HEDAC potential,
component reachability invariants, the stationary-step advance lemma, and collision-free
trajectory preservation from Section 2 and Section 3.2 of Bojan Crnković, Stefan Ivić, and Mila
Zovko, *Fast algorithm for centralized multi-agent maze exploration* (`arXiv:2310.02121v2`),
under standard Lean axioms.

## Main declarations

- `discoveredVertices`, `discoveredCoords`, `discoveredEquiv`, `discoveredMaze`,
  `discoveredSource`, `exists_unvisited_mem_discoveredVertices`,
  `sum_discoveredSource_eq_zero_iff_eq_univ`: sensor-discovered domain $I(t_k)$, induced grid
  sub-maze, local source field, frontier existence, and zero-sum stopping criterion.
- `alg1Potential`, `alg1NodePotential`, `alg1Potential_tendsto_brSor`,
  `alg1Potential_tendsto_jacobi`, `alg1Candidates`, `alg1ChooseNext`, `alg1AgentSubstep`,
  `alg1InnerLoop`, `alg1Halted`, `alg1Step`, `alg1Run`, `alg1Pos`, `alg1Visited`: centralized
  exploration dynamics and iterative solver convergence bridges.
- `alg1Visited_mono`, `discoveredCoords_alg1Visited_mono`,
  `exists_agent_reachable_discoveredMaze`, `alg1InnerLoop_exists_agent_at_or_ge`,
  `alg1Pos_injective_of_acOn`: expanding-domain monotonicity, discovered-component reachability,
  stationary-step potential advance, and collision avoidance.

## Source correspondence

- `arXiv:2310.02121v2`: Section 2 (expanding discovered domain); Section 3.2 and Algorithm 1
  (sensor discovery, sequential steepest ascent, AC waiting rule, intra-step source zeroing,
  local stopping criterion, and solver integration).
-/

public section

namespace Papers.arxiv_2310_02121

open Combinatorics.Grid

section SensorDiscovery

variable {V : Finset (ℤ × ℤ)}

/-- Maze vertices known to the controller when `Vis : Finset V` has been visited: all visited
vertices together with their open one-step neighbors in `G`. -/
noncomputable def discoveredVertices (G : SimpleGraph V) (Vis : Finset V) : Finset V := by
  classical exact Vis ∪ Finset.univ.filter fun w : V ↦ ∃ v ∈ Vis, G.Adj v w

/-- A vertex belongs to `discoveredVertices G Vis` iff it is visited or adjacent to `Vis`. -/
theorem mem_discoveredVertices {G : SimpleGraph V} {Vis : Finset V} {w : V} :
    w ∈ discoveredVertices G Vis ↔ w ∈ Vis ∨ ∃ v ∈ Vis, G.Adj v w := by
  classical simp [discoveredVertices]

/-- Every visited vertex belongs to `discoveredVertices G Vis`. -/
theorem subset_discoveredVertices (G : SimpleGraph V) (Vis : Finset V) :
    Vis ⊆ discoveredVertices G Vis :=
  fun _ hw ↦ mem_discoveredVertices.mpr (Or.inl hw)

/-- Expanding the visited set monotonically expands `discoveredVertices`. -/
theorem discoveredVertices_mono (G : SimpleGraph V) {Vis₁ Vis₂ : Finset V} (h : Vis₁ ⊆ Vis₂) :
    discoveredVertices G Vis₁ ⊆ discoveredVertices G Vis₂ := fun _ hw ↦
  (mem_discoveredVertices.mp hw).elim (fun h₁ ↦ mem_discoveredVertices.mpr (Or.inl (h h₁)))
    fun ⟨v, hv, hadj⟩ ↦ mem_discoveredVertices.mpr (Or.inr ⟨v, h hv, hadj⟩)

/-- Finite lattice coordinate set $I(t_k) \subseteq V$ of all currently discovered maze nodes. -/
noncomputable def discoveredCoords (G : SimpleGraph V) (Vis : Finset V) : Finset (ℤ × ℤ) :=
  (discoveredVertices G Vis).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional formula for `discoveredCoords`. -/
theorem discoveredCoords_def (G : SimpleGraph V) (Vis : Finset V) :
    discoveredCoords G Vis =
      (discoveredVertices G Vis).map ⟨Subtype.val, Subtype.val_injective⟩ := by rfl

/-- Coordinate membership characterization for `discoveredCoords`. -/
theorem mem_discoveredCoords {G : SimpleGraph V} {Vis : Finset V} {p : ℤ × ℤ} :
    p ∈ discoveredCoords G Vis ↔ ∃ w ∈ discoveredVertices G Vis, w.1 = p := by
  simp [discoveredCoords]

/-- A domain node `w : V` has coordinate in `discoveredCoords G Vis` iff it lies in
`discoveredVertices G Vis`. -/
theorem coe_mem_discoveredCoords {G : SimpleGraph V} {Vis : Finset V} {w : V} :
    w.1 ∈ discoveredCoords G Vis ↔ w ∈ discoveredVertices G Vis :=
  mem_discoveredCoords.trans ⟨fun ⟨_, hu, heq⟩ ↦ Subtype.ext heq ▸ hu, fun hw ↦ ⟨w, hw, rfl⟩⟩

/-- Every discovered coordinate lies in the ambient maze domain `V`. -/
theorem discoveredCoords_subset (G : SimpleGraph V) (Vis : Finset V) :
    discoveredCoords G Vis ⊆ V := by
  intro p hp; rcases mem_discoveredCoords.mp hp with ⟨w, _, rfl⟩; exact w.2

/-- Expanding the visited set monotonically expands `discoveredCoords`. -/
theorem discoveredCoords_mono (G : SimpleGraph V) {Vis₁ Vis₂ : Finset V} (h : Vis₁ ⊆ Vis₂) :
    discoveredCoords G Vis₁ ⊆ discoveredCoords G Vis₂ :=
  Finset.map_subset_map.mpr (discoveredVertices_mono G h)

/-- Canonical coordinate-preserving bijection between `discoveredVertices G Vis` and
`discoveredCoords G Vis`. -/
noncomputable def discoveredEquiv (G : SimpleGraph V) (Vis : Finset V) :
    discoveredVertices G Vis ≃ discoveredCoords G Vis where
  toFun u := ⟨u.1.1, coe_mem_discoveredCoords.mpr u.2⟩
  invFun x := ⟨⟨x.1, discoveredCoords_subset G Vis x.2⟩, coe_mem_discoveredCoords.mp x.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- Underlying lattice coordinate of `discoveredEquiv G Vis u`. -/
@[simp]
theorem discoveredEquiv_coe (G : SimpleGraph V) (Vis : Finset V) (u : discoveredVertices G Vis) :
    (discoveredEquiv G Vis u).1 = u.1.1 := by rfl

/-- Underlying lattice coordinate of `(discoveredEquiv G Vis).symm x`. -/
@[simp]
theorem discoveredEquiv_symm_coe (G : SimpleGraph V) (Vis : Finset V)
    (x : discoveredCoords G Vis) : ((discoveredEquiv G Vis).symm x).1.1 = x.1 := by rfl

/-- Induced maze graph on `discoveredCoords G Vis`, retaining open corridors of `G` between
discovered nodes and placing insulating Neumann walls on undiscovered boundaries. -/
def discoveredMaze (G : SimpleGraph V) (Vis : Finset V) :
    SimpleGraph (discoveredCoords G Vis) where
  Adj x y :=
    G.Adj ⟨x.1, discoveredCoords_subset G Vis x.2⟩ ⟨y.1, discoveredCoords_subset G Vis y.2⟩
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩

/-- Adjacency characterization for `discoveredMaze`. -/
@[simp]
theorem discoveredMaze_adj (G : SimpleGraph V) (Vis : Finset V) (x y : discoveredCoords G Vis) :
    (discoveredMaze G Vis).Adj x y ↔
      G.Adj ⟨x.1, discoveredCoords_subset G Vis x.2⟩
        ⟨y.1, discoveredCoords_subset G Vis y.2⟩ := by rfl

/-- Whenever `G` is an orthogonal grid maze, `discoveredMaze G Vis` is also a grid maze. -/
theorem isGridMaze_discoveredMaze {G : SimpleGraph V} (hG : IsGridMaze G) (Vis : Finset V) :
    IsGridMaze (discoveredMaze G Vis) :=
  isGridMaze_iff.mpr fun _ _ hadj ↦ hG.adj_gridGraphZ2 hadj

/-- Monotonicity of reachability across expanding discovered domains when `Vis₁ ⊆ Vis₂`. -/
theorem discoveredMaze_reachable_mono {G : SimpleGraph V} {Vis₁ Vis₂ : Finset V}
    (h : Vis₁ ⊆ Vis₂) {x y : discoveredCoords G Vis₁}
    (hr : (discoveredMaze G Vis₁).Reachable x y) :
    (discoveredMaze G Vis₂).Reachable
      ⟨x.1, discoveredCoords_mono G h x.2⟩ ⟨y.1, discoveredCoords_mono G h y.2⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr ⊢
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail _ _ _ hbc ih => exact ih.tail hbc

/-- Discrete HEDAC source field on `discoveredCoords G Vis₀` for visited set `Vis` and scaling
factor `S : ℝ`: `0` on visited nodes and `S` on unvisited discovered nodes. -/
noncomputable def discoveredSource (G : SimpleGraph V) (Vis₀ Vis : Finset V) (S : ℝ)
    (u : discoveredCoords G Vis₀) : ℝ := by
  classical exact if ⟨u.1, discoveredCoords_subset G Vis₀ u.2⟩ ∈ Vis then 0 else S

/-- At any visited node, `discoveredSource` vanishes. -/
theorem discoveredSource_of_mem (G : SimpleGraph V) (Vis₀ Vis : Finset V) (S : ℝ)
    {u : discoveredCoords G Vis₀} (hu : (⟨u.1, discoveredCoords_subset G Vis₀ u.2⟩ : V) ∈ Vis) :
    discoveredSource G Vis₀ Vis S u = 0 := by classical simp [discoveredSource, hu]

/-- At any unvisited discovered node, `discoveredSource` equals `S`. -/
theorem discoveredSource_of_notMem (G : SimpleGraph V) (Vis₀ Vis : Finset V) (S : ℝ)
    {u : discoveredCoords G Vis₀} (hu : (⟨u.1, discoveredCoords_subset G Vis₀ u.2⟩ : V) ∉ Vis) :
    discoveredSource G Vis₀ Vis S u = S := by classical simp [discoveredSource, hu]

/-- For non-negative scaling `0 ≤ S`, `discoveredSource` is non-negative everywhere. -/
theorem discoveredSource_nonneg (G : SimpleGraph V) (Vis₀ Vis : Finset V) {S : ℝ} (hS : 0 ≤ S)
    (u : discoveredCoords G Vis₀) : 0 ≤ discoveredSource G Vis₀ Vis S u := by
  by_cases hu : (⟨u.1, discoveredCoords_subset G Vis₀ u.2⟩ : V) ∈ Vis
  · rw [discoveredSource_of_mem G Vis₀ Vis S hu]
  · rw [discoveredSource_of_notMem G Vis₀ Vis S hu]; exact hS

/-- For `0 < S`, `discoveredSource G Vis₀ Vis S u = 0` holds iff `u` lies in `Vis`. -/
theorem discoveredSource_eq_zero_iff (G : SimpleGraph V) (Vis₀ Vis : Finset V) {S : ℝ}
    (hS : 0 < S) (u : discoveredCoords G Vis₀) :
    discoveredSource G Vis₀ Vis S u = 0 ↔
      (⟨u.1, discoveredCoords_subset G Vis₀ u.2⟩ : V) ∈ Vis := by
  by_cases hu : (⟨u.1, discoveredCoords_subset G Vis₀ u.2⟩ : V) ∈ Vis <;>
    simp [discoveredSource_of_mem, discoveredSource_of_notMem, hu, hS.ne']

/-- For `0 < S`, `0 < discoveredSource G Vis₀ Vis S u` holds iff `u` is not in `Vis`. -/
theorem discoveredSource_pos_iff (G : SimpleGraph V) (Vis₀ Vis : Finset V) {S : ℝ} (hS : 0 < S)
    (u : discoveredCoords G Vis₀) :
    0 < discoveredSource G Vis₀ Vis S u ↔
      (⟨u.1, discoveredCoords_subset G Vis₀ u.2⟩ : V) ∉ Vis := by
  by_cases hu : (⟨u.1, discoveredCoords_subset G Vis₀ u.2⟩ : V) ∈ Vis <;>
    simp [discoveredSource_of_mem, discoveredSource_of_notMem, hu, hS]

/-- Compatibility with `hedacSourceFromCoverage` whenever `0 < c v.1 ↔ v ∈ Vis`. -/
theorem discoveredSource_eq_hedacSourceFromCoverage (G : SimpleGraph V) (Vis₀ Vis : Finset V)
    (S : ℝ) {c : ℤ × ℤ → ℕ} (hc : ∀ v : V, 0 < c v.1 ↔ v ∈ Vis) (u : discoveredCoords G Vis₀) :
    discoveredSource G Vis₀ Vis S u = hedacSourceFromCoverage c S u.1 := by
  let v : V := ⟨u.1, discoveredCoords_subset G Vis₀ u.2⟩
  rw [hedacSourceFromCoverage_eq_ite]
  by_cases hv : v ∈ Vis
  · have hpos : 0 < c u.1 := (hc v).mpr hv
    simp [discoveredSource_of_mem G Vis₀ Vis S hv, hpos.ne']
  · have hzero : c u.1 = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ hv ((hc v).mp hpos)
    simp [discoveredSource_of_notMem G Vis₀ Vis S hv, hzero]

/-- Frontier existence on a connected maze: whenever `Vis` is nonempty and `Vis ≠ Finset.univ`,
there exists `v ∈ Vis` adjacent to `w ∉ Vis` (hence `w ∈ discoveredVertices G Vis`). -/
theorem exists_unvisited_mem_discoveredVertices {G : SimpleGraph V} (hconn : G.Connected)
    {Vis : Finset V} (hnonempty : Vis.Nonempty) (hne : Vis ≠ Finset.univ) :
    ∃ v ∈ Vis, ∃ w ∉ Vis, G.Adj v w ∧ w ∈ discoveredVertices G Vis := by
  rcases hnonempty with ⟨v₀, hv₀⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : V, u₀ ∉ Vis := by
    by_contra! hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
  have hreach : G.Reachable v₀ u₀ := hconn v₀ u₀
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact False.elim (hu₀ hv₀)
  | @head a b hadj _ ih =>
    exact if hb : b ∈ Vis then ih hb
      else ⟨a, hv₀, b, hb, hadj, mem_discoveredVertices.mpr (Or.inr ⟨a, hv₀, hadj⟩)⟩

/-- Correctness of the local zero-source stopping criterion: on a connected maze with at least one
visited node and `0 < S`, total source over `discoveredCoords G Vis` vanishes iff
`Vis = Finset.univ`. -/
theorem sum_discoveredSource_eq_zero_iff_eq_univ {G : SimpleGraph V} (hconn : G.Connected)
    {Vis : Finset V} (hnonempty : Vis.Nonempty) {S : ℝ} (hS : 0 < S) :
    (∑ u : discoveredCoords G Vis, discoveredSource G Vis Vis S u = 0) ↔ Vis = Finset.univ := by
  refine ⟨fun hsum ↦ ?_, fun hVis ↦ Finset.sum_eq_zero fun u _ ↦
    discoveredSource_of_mem G Vis Vis S (Finset.eq_univ_iff_forall.mp hVis _)⟩
  by_contra hne
  obtain ⟨_, _, w, hw_unvis, _, hw_disc⟩ :=
    exists_unvisited_mem_discoveredVertices hconn hnonempty hne
  let u₀ : discoveredCoords G Vis := ⟨w.1, coe_mem_discoveredCoords.mpr hw_disc⟩
  have hsum_pos := Finset.sum_pos' (fun u _ ↦ discoveredSource_nonneg G Vis Vis hS.le u)
    ⟨u₀, Finset.mem_univ u₀, (discoveredSource_pos_iff G Vis Vis hS u₀).mpr hw_unvis⟩
  linarith

end SensorDiscovery

section SequentialExplorationControl

variable {V : Finset (ℤ × ℤ)} {N : ℕ}

/-- Stationary HEDAC potential field on `discoveredCoords G Vis₀` associated with current visited
set `Vis`, cooling parameter `α`, and source scaling `S`. -/
noncomputable def alg1Potential (G : SimpleGraph V) (Vis₀ Vis : Finset V) (α S : ℝ) :
    discoveredCoords G Vis₀ → ℝ :=
  hedacSolution (discoveredMaze G Vis₀) α (discoveredSource G Vis₀ Vis S)

/-- Definitional formula for `alg1Potential`. -/
theorem alg1Potential_def (G : SimpleGraph V) (Vis₀ Vis : Finset V) (α S : ℝ) :
    alg1Potential G Vis₀ Vis α S =
      hedacSolution (discoveredMaze G Vis₀) α (discoveredSource G Vis₀ Vis S) := by rfl

/-- Extension of `alg1Potential` to ambient maze vertices `V` (`0` outside `discoveredCoords`). -/
noncomputable def alg1NodePotential (G : SimpleGraph V) (Vis₀ Vis : Finset V) (α S : ℝ)
    (w : V) : ℝ :=
  if hw : w.1 ∈ discoveredCoords G Vis₀ then alg1Potential G Vis₀ Vis α S ⟨w.1, hw⟩ else 0

/-- Definitional formula for `alg1NodePotential`. -/
theorem alg1NodePotential_def (G : SimpleGraph V) (Vis₀ Vis : Finset V) (α S : ℝ) (w : V) :
    alg1NodePotential G Vis₀ Vis α S w =
      if hw : w.1 ∈ discoveredCoords G Vis₀ then alg1Potential G Vis₀ Vis α S ⟨w.1, hw⟩
      else 0 := by rfl

/-- On any discovered coordinate `hw : w.1 ∈ discoveredCoords G Vis₀`, `alg1NodePotential` agrees
with `alg1Potential`. -/
@[simp]
theorem alg1NodePotential_of_mem (G : SimpleGraph V) (Vis₀ Vis : Finset V) (α S : ℝ) {w : V}
    (hw : w.1 ∈ discoveredCoords G Vis₀) :
    alg1NodePotential G Vis₀ Vis α S w = alg1Potential G Vis₀ Vis α S ⟨w.1, hw⟩ := by
  simp [alg1NodePotential, hw]

/-- Black-Red SOR solver convergence bridge on the discovered sub-maze `discoveredMaze G Vis₀`. -/
theorem alg1Potential_tendsto_brSor {G : SimpleGraph V} (hG : IsGridMaze G) (Vis₀ Vis : Finset V)
    {α ω : ℝ} (hα : 0 < α) (hω_pos : 0 < ω) (hω_hi : ω < 2 * (4 + α) / (8 + α)) (S : ℝ)
    (u₀ : discoveredCoords G Vis₀ → ℝ) :
    Filter.Tendsto (fun r : ℕ ↦
        (hedacBRSORStep (discoveredMaze G Vis₀) α ω (discoveredSource G Vis₀ Vis S))^[r] u₀)
      Filter.atTop (nhds (alg1Potential G Vis₀ Vis α S)) := by
  rw [alg1Potential_def, hedacSolution_def]
  exact hedacBRSORStep_tendsto (isGridMaze_discoveredMaze hG Vis₀) hα hω_pos hω_hi _ u₀

/-- Point Jacobi solver convergence bridge on the discovered sub-maze `discoveredMaze G Vis₀`. -/
theorem alg1Potential_tendsto_jacobi (G : SimpleGraph V) (Vis₀ Vis : Finset V) {α : ℝ}
    (hα : 0 < α) (S : ℝ) (u₀ : discoveredCoords G Vis₀ → ℝ) :
    Filter.Tendsto (fun r : ℕ ↦
        (hedacJacobiStep (discoveredMaze G Vis₀) α (discoveredSource G Vis₀ Vis S))^[r] u₀)
      Filter.atTop (nhds (alg1Potential G Vis₀ Vis α S)) := by
  rw [alg1Potential_def]; exact hedacJacobiStep_tendsto_hedacSolution _ hα _ u₀

/-- Admissible next-step neighbor candidates for agent `i` at joint positions `pos`: open
neighbors in `discoveredVertices G Vis₀` unoccupied by other agents when `acOn = true`. -/
noncomputable def alg1Candidates (G : SimpleGraph V) (Vis₀ : Finset V) (acOn : Bool)
    (pos : Fin N → V) (i : Fin N) : Finset V := by
  classical
  exact (discoveredVertices G Vis₀).filter fun w : V ↦
    G.Adj (pos i) w ∧ (acOn = false ∨ ∀ j : Fin N, j ≠ i → pos j ≠ w)

/-- Membership characterization for `alg1Candidates`. -/
theorem mem_alg1Candidates {G : SimpleGraph V} {Vis₀ : Finset V} {acOn : Bool}
    {pos : Fin N → V} {i : Fin N} {w : V} :
    w ∈ alg1Candidates G Vis₀ acOn pos i ↔ w ∈ discoveredVertices G Vis₀ ∧
      G.Adj (pos i) w ∧ (acOn = false ∨ ∀ j : Fin N, j ≠ i → pos j ≠ w) := by
  classical simp [alg1Candidates]

private noncomputable def alg1CandidateScore (G : SimpleGraph V) (Vis₀ Vis : Finset V) (α S : ℝ)
    (w : V) : ℝ ×ₗ (ℤ ×ₗ ℤ) := toLex (alg1NodePotential G Vis₀ Vis α S w, toLex w.1)

/-- Next position selected by agent `i`: chooses the candidate maximizing `alg1NodePotential`
(breaking ties lexicographically by coordinate), or waits at `pos i` if `alg1Candidates` is
empty. -/
noncomputable def alg1ChooseNext (G : SimpleGraph V) (Vis₀ Vis : Finset V) (α S : ℝ)
    (acOn : Bool) (pos : Fin N → V) (i : Fin N) : V := by
  classical
  exact if hne : (alg1Candidates G Vis₀ acOn pos i).Nonempty then
    (Finset.exists_max_image (alg1Candidates G Vis₀ acOn pos i)
      (alg1CandidateScore G Vis₀ Vis α S) hne).choose
  else pos i

/-- When `alg1Candidates G Vis₀ acOn pos i` is empty, agent `i` waits at `pos i`. -/
theorem alg1ChooseNext_eq_self_of_empty (G : SimpleGraph V) (Vis₀ Vis : Finset V) (α S : ℝ)
    (acOn : Bool) (pos : Fin N → V) (i : Fin N) (hemp : alg1Candidates G Vis₀ acOn pos i = ∅) :
    alg1ChooseNext G Vis₀ Vis α S acOn pos i = pos i := by
  classical simp [alg1ChooseNext, Finset.not_nonempty_iff_eq_empty.mpr hemp]

/-- When `alg1Candidates G Vis₀ acOn pos i` is nonempty, `alg1ChooseNext` belongs to it. -/
theorem alg1ChooseNext_mem_candidates_of_nonempty (G : SimpleGraph V) (Vis₀ Vis : Finset V)
    (α S : ℝ) (acOn : Bool) (pos : Fin N → V) (i : Fin N)
    (hne : (alg1Candidates G Vis₀ acOn pos i).Nonempty) :
    alg1ChooseNext G Vis₀ Vis α S acOn pos i ∈ alg1Candidates G Vis₀ acOn pos i := by
  classical simpa [alg1ChooseNext, hne] using (Finset.exists_max_image _ _ hne).choose_spec.1

/-- Steepest-ascent maximization: every admissible candidate `w` has potential at most that of
`alg1ChooseNext`. -/
theorem alg1ChooseNext_potential_ge (G : SimpleGraph V) (Vis₀ Vis : Finset V) (α S : ℝ)
    (acOn : Bool) (pos : Fin N → V) (i : Fin N) {w : V}
    (hw : w ∈ alg1Candidates G Vis₀ acOn pos i) :
    alg1NodePotential G Vis₀ Vis α S w ≤
      alg1NodePotential G Vis₀ Vis α S (alg1ChooseNext G Vis₀ Vis α S acOn pos i) := by
  classical
  have hne : (alg1Candidates G Vis₀ acOn pos i).Nonempty := ⟨w, hw⟩
  have hle : alg1CandidateScore G Vis₀ Vis α S w ≤
      alg1CandidateScore G Vis₀ Vis α S (alg1ChooseNext G Vis₀ Vis α S acOn pos i) := by
    simpa [alg1ChooseNext, hne] using (Finset.exists_max_image _ _ hne).choose_spec.2 w hw
  by_contra! hlt; exact not_lt_of_ge hle (Prod.Lex.left _ _ hlt)

/-- Whenever `pos i ∈ Vis₀`, `alg1ChooseNext` remains inside `discoveredVertices G Vis₀`. -/
theorem alg1ChooseNext_mem_discoveredVertices (G : SimpleGraph V) (Vis₀ Vis : Finset V) (α S : ℝ)
    (acOn : Bool) (pos : Fin N → V) (i : Fin N) (hpos : pos i ∈ Vis₀) :
    alg1ChooseNext G Vis₀ Vis α S acOn pos i ∈ discoveredVertices G Vis₀ := by
  rcases Finset.eq_empty_or_nonempty (alg1Candidates G Vis₀ acOn pos i) with hemp | hne
  · exact alg1ChooseNext_eq_self_of_empty G Vis₀ Vis α S acOn pos i hemp ▸
      subset_discoveredVertices G Vis₀ hpos
  · exact (mem_alg1Candidates.mp
      (alg1ChooseNext_mem_candidates_of_nonempty G Vis₀ Vis α S acOn pos i hne)).1

/-- Agent `i` either waits at `pos i` or traverses an open maze edge to an adjacent node. -/
theorem alg1ChooseNext_eq_or_adj (G : SimpleGraph V) (Vis₀ Vis : Finset V) (α S : ℝ)
    (acOn : Bool) (pos : Fin N → V) (i : Fin N) :
    alg1ChooseNext G Vis₀ Vis α S acOn pos i = pos i ∨
      G.Adj (pos i) (alg1ChooseNext G Vis₀ Vis α S acOn pos i) := by
  rcases Finset.eq_empty_or_nonempty (alg1Candidates G Vis₀ acOn pos i) with hemp | hne
  · exact Or.inl (alg1ChooseNext_eq_self_of_empty G Vis₀ Vis α S acOn pos i hemp)
  · exact Or.inr (mem_alg1Candidates.mp
      (alg1ChooseNext_mem_candidates_of_nonempty G Vis₀ Vis α S acOn pos i hne)).2.1

/-- Sequential substep for agent `i` on discovered domain `Vis₀`: updates `cfg.1 i` to `next` and
inserts `next` into `cfg.2` so subsequent agents see zero source at `next`. -/
noncomputable def alg1AgentSubstep (G : SimpleGraph V) (Vis₀ : Finset V) (α S : ℝ) (acOn : Bool)
    (cfg : (Fin N → V) × Finset V) (i : Fin N) : (Fin N → V) × Finset V :=
  let next := alg1ChooseNext G Vis₀ cfg.2 α S acOn cfg.1 i
  (Function.update cfg.1 i next, insert next cfg.2)

/-- Definitional formula for `alg1AgentSubstep`. -/
theorem alg1AgentSubstep_def (G : SimpleGraph V) (Vis₀ : Finset V) (α S : ℝ) (acOn : Bool)
    (cfg : (Fin N → V) × Finset V) (i : Fin N) :
    alg1AgentSubstep G Vis₀ α S acOn cfg i =
      (Function.update cfg.1 i (alg1ChooseNext G Vis₀ cfg.2 α S acOn cfg.1 i),
        insert (alg1ChooseNext G Vis₀ cfg.2 α S acOn cfg.1 i) cfg.2) := by rfl

/-- Full sequential inner loop over agents `0, 1, …, N - 1` within one discrete time step. -/
noncomputable def alg1InnerLoop (G : SimpleGraph V) (Vis₀ : Finset V) (α S : ℝ) (acOn : Bool)
    (cfg : (Fin N → V) × Finset V) : (Fin N → V) × Finset V :=
  (List.finRange N).foldl (alg1AgentSubstep G Vis₀ α S acOn) cfg

/-- Definitional formula for `alg1InnerLoop`. -/
theorem alg1InnerLoop_def (G : SimpleGraph V) (Vis₀ : Finset V) (α S : ℝ) (acOn : Bool)
    (cfg : (Fin N → V) × Finset V) : alg1InnerLoop G Vis₀ α S acOn cfg =
      (List.finRange N).foldl (alg1AgentSubstep G Vis₀ α S acOn) cfg := by rfl

/-- Termination predicate: holds when `Vis = Finset.univ` or when an optional target exit node has
been visited. -/
def alg1Halted (target : Option V) (Vis : Finset V) : Prop :=
  Vis = Finset.univ ∨ ∃ exitNode ∈ target, exitNode ∈ Vis

/-- Characterization of `alg1Halted`. -/
@[simp] theorem alg1Halted_iff {target : Option V} {Vis : Finset V} :
    alg1Halted target Vis ↔ Vis = Finset.univ ∨ ∃ exitNode ∈ target, exitNode ∈ Vis := by rfl

/-- One outer discrete exploration step: halts in place if `alg1Halted` holds, and otherwise runs
`alg1InnerLoop` on the currently discovered domain `cfg.2`. -/
noncomputable def alg1Step (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (cfg : (Fin N → V) × Finset V) : (Fin N → V) × Finset V := by
  classical exact if alg1Halted target cfg.2 then cfg else alg1InnerLoop G cfg.2 α S acOn cfg

/-- Once `alg1Halted target cfg.2` holds, `alg1Step` leaves `cfg` unchanged. -/
theorem alg1Step_of_halted (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (cfg : (Fin N → V) × Finset V) (hhalt : alg1Halted target cfg.2) :
    alg1Step G α S acOn target cfg = cfg := by classical simp only [alg1Step, hhalt, ↓reduceIte]

/-- While `¬ alg1Halted target cfg.2`, `alg1Step` runs `alg1InnerLoop G cfg.2 α S acOn cfg`. -/
theorem alg1Step_of_not_halted (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (cfg : (Fin N → V) × Finset V) (hnot : ¬ alg1Halted target cfg.2) :
    alg1Step G α S acOn target cfg = alg1InnerLoop G cfg.2 α S acOn cfg := by
  classical simp only [alg1Step, hnot, ↓reduceIte]

/-- Joint `(positions, visitedNodes)` state after `t` exploration steps starting from `z₀`. -/
noncomputable def alg1Run (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) (t : ℕ) : (Fin N → V) × Finset V :=
  (alg1Step G α S acOn target)^[t] (z₀, Finset.univ.image z₀)

/-- Definitional formula for `alg1Run`. -/
theorem alg1Run_def (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) (t : ℕ) : alg1Run G α S acOn target z₀ t =
      (alg1Step G α S acOn target)^[t] (z₀, Finset.univ.image z₀) := by rfl

/-- Initial state of `alg1Run` at `t = 0`. -/
@[simp] theorem alg1Run_zero (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) : alg1Run G α S acOn target z₀ 0 = (z₀, Finset.univ.image z₀) := by rfl

/-- One-step recurrence for `alg1Run` at `t + 1`. -/
@[simp] theorem alg1Run_succ (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) (t : ℕ) : alg1Run G α S acOn target z₀ (t + 1) =
      alg1Step G α S acOn target (alg1Run G α S acOn target z₀ t) :=
  Function.iterate_succ_apply' _ t _

/-- Agent position vector `Fin N → V` at discrete exploration time `t`. -/
noncomputable def alg1Pos (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) (t : ℕ) : Fin N → V := (alg1Run G α S acOn target z₀ t).1

/-- Definitional formula for `alg1Pos`. -/
theorem alg1Pos_def (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) (t : ℕ) :
    alg1Pos G α S acOn target z₀ t = (alg1Run G α S acOn target z₀ t).1 := by rfl

/-- At `t = 0`, `alg1Pos` equals `z₀`. -/
@[simp] theorem alg1Pos_zero (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) : alg1Pos G α S acOn target z₀ 0 = z₀ := by rfl

/-- One-step recurrence for `alg1Pos` at `t + 1`. -/
@[simp] theorem alg1Pos_succ (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) (t : ℕ) : alg1Pos G α S acOn target z₀ (t + 1) =
      (alg1Step G α S acOn target (alg1Run G α S acOn target z₀ t)).1 := by
  rw [alg1Pos_def, alg1Run_succ]

/-- Cumulative visited vertex set `Finset V` after `t` exploration steps. -/
noncomputable def alg1Visited (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) (t : ℕ) : Finset V := (alg1Run G α S acOn target z₀ t).2

/-- Definitional formula for `alg1Visited`. -/
theorem alg1Visited_def (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) (t : ℕ) :
    alg1Visited G α S acOn target z₀ t = (alg1Run G α S acOn target z₀ t).2 := by rfl

/-- At `t = 0`, `alg1Visited` equals `Finset.univ.image z₀`. -/
@[simp] theorem alg1Visited_zero (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) : alg1Visited G α S acOn target z₀ 0 = Finset.univ.image z₀ := by rfl

/-- One-step recurrence for `alg1Visited` at `t + 1`. -/
@[simp] theorem alg1Visited_succ (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) (t : ℕ) : alg1Visited G α S acOn target z₀ (t + 1) =
      (alg1Step G α S acOn target (alg1Run G α S acOn target z₀ t)).2 := by
  rw [alg1Visited_def, alg1Run_succ]

end SequentialExplorationControl

section InvariantsAndCollisionAvoidance

variable {V : Finset (ℤ × ℤ)} {N : ℕ}

section FoldHelpers

variable {G : SimpleGraph V} {Vis₀ : Finset V} {α S : ℝ} {acOn : Bool}

private lemma foldl_substep_snd_subset (l : List (Fin N)) (cfg : (Fin N → V) × Finset V) :
    cfg.2 ⊆ (l.foldl (alg1AgentSubstep G Vis₀ α S acOn) cfg).2 := by
  induction l generalizing cfg with
  | nil => exact Finset.Subset.rfl
  | cons i l ih =>
    exact (Finset.subset_insert _ cfg.2).trans (ih (alg1AgentSubstep G Vis₀ α S acOn cfg i))

private lemma foldl_substep_fst_of_notMem {l : List (Fin N)} (cfg : (Fin N → V) × Finset V)
    {j : Fin N} (hj : j ∉ l) :
    (l.foldl (alg1AgentSubstep G Vis₀ α S acOn) cfg).1 j = cfg.1 j := by
  induction l generalizing cfg with
  | nil => rfl
  | cons i l ih =>
    have hne : j ≠ i := fun h ↦ hj (List.mem_cons.mpr (Or.inl h))
    have hnot : j ∉ l := fun h ↦ hj (List.mem_cons.mpr (Or.inr h))
    rw [List.foldl_cons, ih _ hnot]; simp [alg1AgentSubstep_def, Function.update_of_ne hne]

private lemma foldl_cons_fst_eq {i : Fin N} {l : List (Fin N)} (hi : i ∉ l)
    (cfg : (Fin N → V) × Finset V) :
    ((i :: l).foldl (alg1AgentSubstep G Vis₀ α S acOn) cfg).1 i =
      alg1ChooseNext G Vis₀ cfg.2 α S acOn cfg.1 i := by
  rw [List.foldl_cons, foldl_substep_fst_of_notMem _ hi]; simp [alg1AgentSubstep_def]

private lemma foldl_substep_snd_mem_iff {l : List (Fin N)} (hl : l.Nodup)
    (cfg : (Fin N → V) × Finset V) (w : V) :
    w ∈ (l.foldl (alg1AgentSubstep G Vis₀ α S acOn) cfg).2 ↔
      w ∈ cfg.2 ∨ ∃ i ∈ l, (l.foldl (alg1AgentSubstep G Vis₀ α S acOn) cfg).1 i = w := by
  induction l generalizing cfg with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi_not, hl'⟩ := List.nodup_cons.mp hl
    have hi_eq := foldl_cons_fst_eq (G := G) (Vis₀ := Vis₀) (α := α) (S := S) (acOn := acOn)
      hi_not cfg
    simp only [List.foldl_cons] at hi_eq
    rw [List.foldl_cons, ih hl']
    simp only [List.mem_cons, exists_eq_or_imp, hi_eq]
    rw [alg1AgentSubstep_def]; simp only [Finset.mem_insert, eq_comm]; tauto

private lemma foldl_substep_eq_or_adj {l : List (Fin N)} (hl : l.Nodup)
    (cfg : (Fin N → V) × Finset V) {i : Fin N} (hi : i ∈ l) :
    let pos' := (l.foldl (alg1AgentSubstep G Vis₀ α S acOn) cfg).1
    pos' i = cfg.1 i ∨ (G.Adj (cfg.1 i) (pos' i) ∧ pos' i ∈ discoveredVertices G Vis₀) := by
  induction l generalizing cfg with
  | nil => exact False.elim (List.not_mem_nil hi)
  | cons k l ih =>
    obtain ⟨hk_not, hl'⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hi with rfl | hi_l
    · dsimp only; rw [foldl_cons_fst_eq hk_not cfg]
      rcases Finset.eq_empty_or_nonempty (alg1Candidates G Vis₀ acOn cfg.1 i) with hemp | hne
      · exact Or.inl (alg1ChooseNext_eq_self_of_empty G Vis₀ cfg.2 α S acOn cfg.1 i hemp)
      · have hmem := mem_alg1Candidates.mp
          (alg1ChooseNext_mem_candidates_of_nonempty G Vis₀ cfg.2 α S acOn cfg.1 i hne)
        exact Or.inr ⟨hmem.2.1, hmem.1⟩
    · have hne : i ≠ k := fun h ↦ hk_not (h ▸ hi_l)
      have hcfg' : (alg1AgentSubstep G Vis₀ α S acOn cfg k).1 i = cfg.1 i := by
        simp [alg1AgentSubstep_def, Function.update_of_ne hne]
      simpa [List.foldl_cons, hcfg'] using
        ih hl' (alg1AgentSubstep G Vis₀ α S acOn cfg k) hi_l

private lemma foldl_exists_agent_at_or_ge {x₀ y : V} (hy_disc : y ∈ discoveredVertices G Vis₀)
    (hadj : G.Adj x₀ y) {l : List (Fin N)} (hl : l.Nodup) {p_star : Fin N} (hp : p_star ∈ l)
    (cfg : (Fin N → V) × Finset V) (hsub_lo : Vis₀ ⊆ cfg.2)
    (hsub_hi : (l.foldl (alg1AgentSubstep G Vis₀ α S acOn) cfg).2 ⊆ Vis₀)
    (hp_pos : cfg.1 p_star = x₀) (hunocc : ∀ j : Fin N, cfg.1 j ≠ y) :
    ∃ q : Fin N, ∃ z : V,
      (l.foldl (alg1AgentSubstep G Vis₀ α S acOn) cfg).1 q = z ∧ G.Adj x₀ z ∧
      alg1NodePotential G Vis₀ Vis₀ α S y ≤ alg1NodePotential G Vis₀ Vis₀ α S z := by
  induction l generalizing cfg with
  | nil => exact False.elim (List.not_mem_nil hp)
  | cons k l ih =>
    obtain ⟨hk_not, hl'⟩ := List.nodup_cons.mp hl
    have hcfg_vis : cfg.2 = Vis₀ := Finset.Subset.antisymm
      ((foldl_substep_snd_subset (k :: l) cfg).trans hsub_hi) hsub_lo
    rcases List.mem_cons.mp hp with rfl | hp_l
    · have hy_cand : y ∈ alg1Candidates G Vis₀ acOn cfg.1 p_star :=
        mem_alg1Candidates.mpr ⟨hy_disc, hp_pos ▸ hadj, Or.inr fun j _ ↦ hunocc j⟩
      let z_star := alg1ChooseNext G Vis₀ cfg.2 α S acOn cfg.1 p_star
      have hz_mem := alg1ChooseNext_mem_candidates_of_nonempty G Vis₀ cfg.2 α S acOn cfg.1
        p_star ⟨y, hy_cand⟩
      have hz_ge : alg1NodePotential G Vis₀ Vis₀ α S y ≤
          alg1NodePotential G Vis₀ Vis₀ α S z_star := by
        simpa [z_star, hcfg_vis] using
          alg1ChooseNext_potential_ge G Vis₀ cfg.2 α S acOn cfg.1 p_star hy_cand
      exact ⟨p_star, z_star, foldl_cons_fst_eq hk_not cfg,
        hp_pos ▸ (mem_alg1Candidates.mp hz_mem).2.1, hz_ge⟩
    · let next := alg1ChooseNext G Vis₀ cfg.2 α S acOn cfg.1 k
      by_cases hnext_y : next = y
      · exact ⟨k, y, (foldl_cons_fst_eq hk_not cfg).trans hnext_y, hadj, le_rfl⟩
      · have hne_pk : p_star ≠ k := fun h ↦ hk_not (h ▸ hp_l)
        have hp_pos' : (alg1AgentSubstep G Vis₀ α S acOn cfg k).1 p_star = x₀ := by
          simp [alg1AgentSubstep_def, Function.update_of_ne hne_pk, hp_pos]
        have hunocc' : ∀ j : Fin N, (alg1AgentSubstep G Vis₀ α S acOn cfg k).1 j ≠ y := by
          intro j; simp only [alg1AgentSubstep_def]
          by_cases hjk : j = k
          · subst hjk; simpa [next] using hnext_y
          · rw [Function.update_of_ne hjk]; exact hunocc j
        exact ih hl' hp_l _ (hsub_lo.trans (Finset.subset_insert _ _)) hsub_hi hp_pos' hunocc'

private lemma injective_substep_of_acOn (cfg : (Fin N → V) × Finset V) (i : Fin N)
    (hinj : Function.Injective cfg.1) :
    Function.Injective (alg1AgentSubstep G Vis₀ α S true cfg i).1 := by
  intro j₁ j₂ hEq; simp only [alg1AgentSubstep_def] at hEq
  let next := alg1ChooseNext G Vis₀ cfg.2 α S true cfg.1 i
  have hnot_occ : ∀ k : Fin N, k ≠ i → cfg.1 k ≠ next := fun k hki hcol ↦ by
    rcases Finset.eq_empty_or_nonempty (alg1Candidates G Vis₀ true cfg.1 i) with hemp | hne
    · exact hki (hinj (hcol.trans
        (alg1ChooseNext_eq_self_of_empty G Vis₀ cfg.2 α S true cfg.1 i hemp)))
    · rcases (mem_alg1Candidates.mp
        (alg1ChooseNext_mem_candidates_of_nonempty G Vis₀ cfg.2 α S true cfg.1 i hne)).2.2
        with hfalse | hall
      · exact Bool.noConfusion hfalse
      · exact hall k hki hcol
  by_cases hj₁ : j₁ = i <;> by_cases hj₂ : j₂ = i
  · exact hj₁.trans hj₂.symm
  · subst hj₁; simp only [Function.update_self, Function.update_of_ne hj₂] at hEq
    exact False.elim (hnot_occ j₂ hj₂ hEq.symm)
  · subst hj₂; simp only [Function.update_of_ne hj₁, Function.update_self] at hEq
    exact False.elim (hnot_occ j₁ hj₁ hEq)
  · simp only [Function.update_of_ne hj₁, Function.update_of_ne hj₂] at hEq; exact hinj hEq

private lemma foldl_injective_of_acOn (l : List (Fin N)) (cfg : (Fin N → V) × Finset V)
    (hinj : Function.Injective cfg.1) :
    Function.Injective (l.foldl (alg1AgentSubstep G Vis₀ α S true) cfg).1 := by
  induction l generalizing cfg with
  | nil => exact hinj
  | cons i l ih => exact ih _ (injective_substep_of_acOn cfg i hinj)

end FoldHelpers

/-- Visited vertices grow monotonically with the exploration step `t`. -/
theorem alg1Visited_mono (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) : Monotone (alg1Visited G α S acOn target z₀) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [alg1Visited_succ]
  by_cases hhalt : alg1Halted target (alg1Visited G α S acOn target z₀ t)
  · rw [alg1Step_of_halted G α S acOn target _ hhalt, ← alg1Visited_def]
  · rw [alg1Step_of_not_halted G α S acOn target _ hhalt, alg1InnerLoop_def, ← alg1Visited_def]
    exact foldl_substep_snd_subset (List.finRange N) _

/-- Discovered coordinates $I(t_k)$ expand monotonically with the exploration step `t`. -/
theorem discoveredCoords_alg1Visited_mono (G : SimpleGraph V) (α S : ℝ) (acOn : Bool)
    (target : Option V) (z₀ : Fin N → V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    discoveredCoords G (alg1Visited G α S acOn target z₀ t₁) ⊆
      discoveredCoords G (alg1Visited G α S acOn target z₀ t₂) :=
  discoveredCoords_mono G (alg1Visited_mono G α S acOn target z₀ ht)

/-- At every step `t`, every agent's position belongs to `alg1Visited G α S acOn target z₀ t`. -/
theorem alg1Pos_mem_alg1Visited (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) (t : ℕ) (i : Fin N) :
    alg1Pos G α S acOn target z₀ t i ∈ alg1Visited G α S acOn target z₀ t := by
  induction t with
  | zero => simp [Finset.mem_image_of_mem z₀ (Finset.mem_univ i)]
  | succ t ih =>
    rw [alg1Pos_succ, alg1Visited_succ]
    by_cases hhalt : alg1Halted target (alg1Run G α S acOn target z₀ t).2
    · rw [alg1Step_of_halted G α S acOn target _ hhalt]; exact ih
    · rw [alg1Step_of_not_halted G α S acOn target _ hhalt, alg1InnerLoop_def,
        foldl_substep_snd_mem_iff (List.nodup_finRange N)]
      exact Or.inr ⟨i, List.mem_finRange i, rfl⟩

/-- Between step `t` and step `t + 1`, each agent `i` either remains at its current vertex or
traverses an open edge into `discoveredVertices G (alg1Visited ... t)`. -/
theorem alg1Pos_eq_or_adj (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) (t : ℕ) (i : Fin N) :
    alg1Pos G α S acOn target z₀ (t + 1) i = alg1Pos G α S acOn target z₀ t i ∨
      (G.Adj (alg1Pos G α S acOn target z₀ t i) (alg1Pos G α S acOn target z₀ (t + 1) i) ∧
        alg1Pos G α S acOn target z₀ (t + 1) i ∈
          discoveredVertices G (alg1Visited G α S acOn target z₀ t)) := by
  rw [alg1Pos_succ]
  by_cases hhalt : alg1Halted target (alg1Run G α S acOn target z₀ t).2
  · rw [alg1Step_of_halted G α S acOn target _ hhalt, ← alg1Pos_def]; exact Or.inl rfl
  · rw [alg1Step_of_not_halted G α S acOn target _ hhalt, alg1InnerLoop_def]
    exact foldl_substep_eq_or_adj (List.nodup_finRange N) _ (List.mem_finRange i)

private noncomputable def discCoordOfMem {G : SimpleGraph V} {Vis : Finset V} {v : V}
    (hv : v ∈ Vis) : discoveredCoords G Vis :=
  ⟨v.1, coe_mem_discoveredCoords.mpr (subset_discoveredVertices G Vis hv)⟩

private lemma discCoordOfMem_eq {G : SimpleGraph V} {Vis : Finset V} {v₁ v₂ : V}
    (hv₁ : v₁ ∈ Vis) (hv₂ : v₂ ∈ Vis) (h : v₁ = v₂) :
    discCoordOfMem (G := G) hv₁ = discCoordOfMem hv₂ :=
  Subtype.ext (congr_arg (Subtype.val : V → ℤ × ℤ) h)

private lemma agent_step_reachable_discoveredMaze (G : SimpleGraph V) (α S : ℝ) (acOn : Bool)
    (target : Option V) (z₀ : Fin N → V) (t : ℕ) (p : Fin N) :
    (discoveredMaze G (alg1Visited G α S acOn target z₀ (t + 1))).Reachable
      (discCoordOfMem (alg1Pos_mem_alg1Visited G α S acOn target z₀ (t + 1) p))
      (discCoordOfMem (alg1Visited_mono G α S acOn target z₀ (Nat.le_succ t)
        (alg1Pos_mem_alg1Visited G α S acOn target z₀ t p))) :=
  (alg1Pos_eq_or_adj G α S acOn target z₀ t p).elim
    (fun heq ↦ discCoordOfMem_eq _ _ heq ▸ SimpleGraph.Reachable.refl _)
    fun ⟨hadj, _⟩ ↦ SimpleGraph.Adj.reachable hadj.symm

private lemma exists_agent_reachable_of_mem_alg1Visited (G : SimpleGraph V) (α S : ℝ)
    (acOn : Bool) (target : Option V) (z₀ : Fin N → V) (t : ℕ) {v : V}
    (hv : v ∈ alg1Visited G α S acOn target z₀ t) :
    ∃ p : Fin N, (discoveredMaze G (alg1Visited G α S acOn target z₀ t)).Reachable
      (discCoordOfMem (alg1Pos_mem_alg1Visited G α S acOn target z₀ t p))
      (discCoordOfMem hv) := by
  induction t with
  | zero =>
    have hv' := hv
    simp only [alg1Visited_zero, Finset.mem_image, Finset.mem_univ, true_and] at hv'
    rcases hv' with ⟨p, hp⟩; exact ⟨p, discCoordOfMem_eq _ _ hp ▸ SimpleGraph.Reachable.refl _⟩
  | succ t ih =>
    have hsub := alg1Visited_mono G α S acOn target z₀ (Nat.le_succ t)
    have hor : v ∈ alg1Visited G α S acOn target z₀ t ∨
        ∃ p : Fin N, alg1Pos G α S acOn target z₀ (t + 1) p = v := by
      have h := hv; rw [alg1Visited_succ] at h
      by_cases hhalt : alg1Halted target (alg1Run G α S acOn target z₀ t).2
      · rw [alg1Step_of_halted G α S acOn target _ hhalt, ← alg1Visited_def] at h; exact Or.inl h
      · rw [alg1Step_of_not_halted G α S acOn target _ hhalt, alg1InnerLoop_def,
          foldl_substep_snd_mem_iff (List.nodup_finRange N)] at h
        refine h.elim Or.inl fun ⟨p, _, hp⟩ ↦ Or.inr ⟨p, ?_⟩
        rw [alg1Pos_succ, alg1Step_of_not_halted G α S acOn target _ hhalt, alg1InnerLoop_def]
        exact hp
    rcases hor with hv_old | ⟨p, hp_pos⟩
    · obtain ⟨p, hp⟩ := ih hv_old
      exact ⟨p, (agent_step_reachable_discoveredMaze G α S acOn target z₀ t p).trans
        (discoveredMaze_reachable_mono hsub hp)⟩
    · exact ⟨p, discCoordOfMem_eq _ _ hp_pos ▸ SimpleGraph.Reachable.refl _⟩

/-- Discovered-component reachability invariant: at every time step `t`, every discovered node
is reachable in `discoveredMaze` from at least one agent's current position. -/
theorem exists_agent_reachable_discoveredMaze (G : SimpleGraph V) (α S : ℝ) (acOn : Bool)
    (target : Option V) (z₀ : Fin N → V) (t : ℕ) {v : V}
    (hv : v ∈ discoveredVertices G (alg1Visited G α S acOn target z₀ t)) :
    ∃ p : Fin N,
      (discoveredMaze G (alg1Visited G α S acOn target z₀ t)).Reachable
        ⟨(alg1Pos G α S acOn target z₀ t p).1,
          coe_mem_discoveredCoords.mpr
            (subset_discoveredVertices G _ (alg1Pos_mem_alg1Visited G α S acOn target z₀ t p))⟩
        ⟨v.1, coe_mem_discoveredCoords.mpr hv⟩ := by
  rcases mem_discoveredVertices.mp hv with hv_vis | ⟨u, hu_vis, hadj⟩
  · exact exists_agent_reachable_of_mem_alg1Visited G α S acOn target z₀ t hv_vis
  · obtain ⟨p, hp⟩ := exists_agent_reachable_of_mem_alg1Visited G α S acOn target z₀ t hu_vis
    exact ⟨p, hp.trans (SimpleGraph.Adj.reachable hadj)⟩

/-- Whenever all agents start inside `discoveredVertices G Vis₀`, their updated positions after
`alg1InnerLoop` remain inside `discoveredVertices G Vis₀`. -/
theorem alg1InnerLoop_pos_mem_discoveredVertices (G : SimpleGraph V) (Vis₀ : Finset V) (α S : ℝ)
    (acOn : Bool) (pos : Fin N → V) (Vis : Finset V)
    (hpos : ∀ j : Fin N, pos j ∈ discoveredVertices G Vis₀) (j : Fin N) :
    (alg1InnerLoop G Vis₀ α S acOn (pos, Vis)).1 j ∈ discoveredVertices G Vis₀ := by
  rw [alg1InnerLoop_def]
  exact (foldl_substep_eq_or_adj (List.nodup_finRange N) (pos, Vis) (List.mem_finRange j)).elim
    (fun heq ↦ heq ▸ hpos j) And.right

/-- Stationary-step potential advance lemma: if all agents start in `Vis₀`, no new vertex outside
`Vis₀` is visited during `alg1InnerLoop`, and agent `p_star` has an unoccupied discovered neighbor
`y` in `G`, then after `alg1InnerLoop` some agent `q` occupies a node reachable from `pos p_star`
in `discoveredMaze G Vis₀` with potential at least that of `y`. -/
theorem alg1InnerLoop_exists_agent_at_or_ge (G : SimpleGraph V) (Vis₀ : Finset V) (α S : ℝ)
    (acOn : Bool) {pos : Fin N → V} (hpos_mem : ∀ j : Fin N, pos j ∈ Vis₀)
    (hvis_eq : (alg1InnerLoop G Vis₀ α S acOn (pos, Vis₀)).2 = Vis₀) (p_star : Fin N) {y : V}
    (hy_disc : y ∈ discoveredVertices G Vis₀) (hadj : G.Adj (pos p_star) y)
    (hunocc : ∀ j : Fin N, pos j ≠ y) :
    let pos' := (alg1InnerLoop G Vis₀ α S acOn (pos, Vis₀)).1
    ∃ q : Fin N,
      (discoveredMaze G Vis₀).Reachable
        ⟨(pos p_star).1,
          coe_mem_discoveredCoords.mpr (subset_discoveredVertices G Vis₀ (hpos_mem p_star))⟩
        ⟨(pos' q).1,
          coe_mem_discoveredCoords.mpr
            (alg1InnerLoop_pos_mem_discoveredVertices G Vis₀ α S acOn pos Vis₀
              (fun j ↦ subset_discoveredVertices G Vis₀ (hpos_mem j)) q)⟩ ∧
      alg1NodePotential G Vis₀ Vis₀ α S y ≤ alg1NodePotential G Vis₀ Vis₀ α S (pos' q) := by
  obtain ⟨q, z, hq_eq, hadj_z, hge⟩ := foldl_exists_agent_at_or_ge hy_disc hadj
    (List.nodup_finRange N) (List.mem_finRange p_star) (pos, Vis₀)
    Finset.Subset.rfl hvis_eq.le rfl hunocc
  have hq_pos : (alg1InnerLoop G Vis₀ α S acOn (pos, Vis₀)).1 q = z := hq_eq
  refine ⟨q, SimpleGraph.Adj.reachable ?_, hq_pos ▸ hge⟩
  rw [discoveredMaze_adj]; simpa [hq_pos] using hadj_z

/-- Collision-avoidance theorem: when the anti-collision mechanism is active (`acOn = true`) and
initial agent positions `z₀` have no overlaps (`Function.Injective z₀`), at most one agent
occupies any maze node at every discrete time step `t : ℕ`. -/
theorem alg1Pos_injective_of_acOn (G : SimpleGraph V) (α S : ℝ) (target : Option V)
    {z₀ : Fin N → V} (hz₀ : Function.Injective z₀) (t : ℕ) :
    Function.Injective (alg1Pos G α S true target z₀ t) := by
  induction t with
  | zero => exact hz₀
  | succ t ih =>
    rw [alg1Pos_succ]
    by_cases hhalt : alg1Halted target (alg1Run G α S true target z₀ t).2
    · rw [alg1Step_of_halted G α S true target _ hhalt]; exact ih
    · rw [alg1Step_of_not_halted G α S true target _ hhalt, alg1InnerLoop_def]
      exact foldl_injective_of_acOn (List.finRange N) _ ih

end InvariantsAndCollisionAvoidance

end Papers.arxiv_2310_02121
