module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haim Kaplan, Matthew J. Katz, Rachel Saban,
   Micha Sharir, "The Unweighted and Weighted Reverse Shortest Path Problem for Disk Graphs",
   arXiv:2307.14663, https://arxiv.org/abs/2307.14663. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14663.UnitDiskBFS
public import Papers.arxiv_2307_14663.UnitDiskDijkstraTree
public import Papers.arxiv_2307_14663.WeightedInterDisk
import CslibFrontier.DataStructure.StateTransition.TotalCost
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted unit-disk grid Dijkstra (`arXiv:2307.14663`, Section 5.2)

This module formalizes the cell-by-cell modified Dijkstra algorithm of Section 5.2 of
`arXiv:2307.14663` (`main.tex:969-1219`), building on the geometric relaxation primitives and
balanced tree `Q` in `UnitDiskDijkstraTree`:
1. The simultaneous loop invariant `UnitDiskDijkInv` together with unconditional proofs of
   **Claim 1** (`claim1`, `main.tex:1050-1052`), **Claim 2** (`claim2`, `main.tex:1056-1059`),
   and **Claim 3** (`claim3`, `main.tex:1063-1066`) — using minimum-hop shortest paths so no
   general-position assumption is required.
2. The static additively-weighted Voronoi / balanced-tree `Q` state-transition specification
   `staticGridDijkSpec`, concrete cell-by-cell Dijkstra client `unitDiskGridDijkstra`, `≤ 53 · n`
   cell-charging weight bound, and **Theorem 7** (`thm:dec`, `main.tex:1215-1218`, `O(n log^2 n)`
   `CostHoare` decision procedure).

## Main definitions

* `Papers.arxiv_2307_14663.UnitDiskDijkInv`: simultaneous loop invariant for Claims 1–3.
* `Papers.arxiv_2307_14663.StaticGridDijkState`, `StaticGridDijkOp`, `staticGridDijkSpec`,
  `unitDiskGridDijkstra`: cell-by-cell weighted unit-disk Dijkstra specification and client.

## Main results

* `Papers.arxiv_2307_14663.claim1`, `claim2`, `claim3`: Claims 1–3 (`main.tex:1050-1066`).
* `Papers.arxiv_2307_14663.unitDiskDijkInv_step`: invariant preservation per grid-cell step.
* `Papers.arxiv_2307_14663.unitDiskGridDijkstra_spec`: exactness and `≤ 53 · n` weight bound.
* `Papers.arxiv_2307_14663.dec`: Theorem 7 (`thm:dec`, `main.tex:1215-1218`, `O(n log^2 n)`).
-/

public section

namespace Papers.arxiv_2307_14663

open Cslib.DataStructure Filter Asymptotics
open scoped NNReal ENNReal

/-! ### Simultaneous loop invariant and Claims 1–3 (`main.tex:1050-1128`) -/

/-- Simultaneous invariant maintained at the start of every iteration of the cell-by-cell modified
Dijkstra algorithm (`main.tex:1032-1040, 1050-1066`):
- `(R, U)` partitions `Fin n` into complete grid cells of size `r / √2`;
- `d s = 0` and `optDist ≤ d` everywhere;
- **Claim 1**: every settled point `x ∈ R` has exact distance label `d x = optDist s x`;
- every edge leaving `R` has been relaxed (`d u ≤ d z + ‖P z - P u‖`). -/
structure UnitDiskDijkInv {n : ℕ} (P : Fin n → Point2D) (r : ℝ) (s : Fin n)
    (R U : Finset (Fin n)) (d : Fin n → ℝ≥0∞) : Prop where
  /-- `R` and `U` cover all vertices. -/
  union_univ : R ∪ U = Finset.univ
  /-- `R` and `U` are disjoint. -/
  disjoint_RU : Disjoint R U
  /-- `R` is a union of complete grid cells of side `r / √2`. -/
  cell_closed : ∀ a ∈ R, ∀ b : Fin n,
    gridCell (r / Real.sqrt 2) (P a) = gridCell (r / Real.sqrt 2) (P b) → b ∈ R
  /-- The source `s` has label `0`. -/
  d_source : d s = 0
  /-- Every label upper-bounds the true shortest-path distance from `s`. -/
  upper_bound : ∀ a : Fin n, optDist (unitDiskGraph P r) (pointWeightNN P) s a ≤ d a
  /-- Claim 1: every settled point in `R` has exact shortest-path distance label. -/
  settled_exact : ∀ x ∈ R, d x = optDist (unitDiskGraph P r) (pointWeightNN P) s x
  /-- All edges out of `R` are relaxed. -/
  cross_relaxed : ∀ z ∈ R, ∀ u : Fin n,
    (unitDiskGraph P r).Adj z u → d u ≤ d z + (pointWeightNN P z u : ℝ≥0∞)

/-- The initial state (`R = ∅`, `U = univ`, `d(s) = 0`, `d(a) = ∞` for `a ≠ s`) satisfies
`UnitDiskDijkInv`. -/
theorem unitDiskDijkInv_init {n : ℕ} (P : Fin n → Point2D) (r : ℝ) (s : Fin n) :
    UnitDiskDijkInv P r s ∅ Finset.univ (fun a => if a = s then 0 else ⊤) where
  union_univ := by simp
  disjoint_RU := Finset.disjoint_empty_left _
  cell_closed := by simp
  d_source := by simp
  upper_bound := by
    intro a
    split_ifs with h
    · subst h; rw [optDist_self]
    · exact le_top
  settled_exact := by simp
  cross_relaxed := by simp

private theorem mem_R_or_U {n : ℕ} {P : Fin n → Point2D} {r : ℝ} {s : Fin n}
    {R U : Finset (Fin n)} {d : Fin n → ℝ≥0∞} (inv : UnitDiskDijkInv P r s R U d) (x : Fin n) :
    x ∈ R ∨ x ∈ U := by
  have hx : x ∈ R ∪ U := inv.union_univ ▸ Finset.mem_univ x
  exact Finset.mem_union.mp hx

private theorem not_mem_R_iff_mem_U {n : ℕ} {P : Fin n → Point2D} {r : ℝ} {s : Fin n}
    {R U : Finset (Fin n)} {d : Fin n → ℝ≥0∞} (inv : UnitDiskDijkInv P r s R U d) (x : Fin n) :
    x ∉ R ↔ x ∈ U := by
  constructor
  · intro hx; exact (mem_R_or_U inv x).resolve_left hx
  · intro hxU hxR; exact Finset.disjoint_left.mp inv.disjoint_RU hxR hxU

/-- **Claim 1** (`claim1`, `main.tex:1050-1052`): Every point `x ∈ R` has an exact distance label,
`d(x) = optDist(x)`. -/
theorem claim1 {n : ℕ} {P : Fin n → Point2D} {r : ℝ} {s : Fin n}
    {R U : Finset (Fin n)} {d : Fin n → ℝ≥0∞} (inv : UnitDiskDijkInv P r s R U d) :
    ∀ x ∈ R, d x = optDist (unitDiskGraph P r) (pointWeightNN P) s x :=
  inv.settled_exact

private theorem not_optDist_lt_minU {n : ℕ} {P : Fin n → Point2D} {r : ℝ} {s : Fin n}
    {R U : Finset (Fin n)} {d : Fin n → ℝ≥0∞} (inv : UnitDiskDijkInv P r s R U d)
    {v : Fin n} (hv_min : ∀ u ∈ U, d v ≤ d u) {x : Fin n} (hxU : x ∈ U) :
    ¬ (optDist (unitDiskGraph P r) (pointWeightNN P) s x < d v) := by
  intro hlt
  have hx_ne_top : optDist (unitDiskGraph P r) (pointWeightNN P) s x ≠ ⊤ := ne_top_of_lt hlt
  have hreach : (unitDiskGraph P r).Reachable s x :=
    (optDist_ne_top_iff_reachable _ _ _ _).mp hx_ne_top
  by_cases hsU : s ∈ U
  · have h0 : d v ≤ 0 := (hv_min s hsU).trans (le_of_eq inv.d_source)
    exact not_lt_of_ge (h0.trans zero_le) hlt
  · have hsR : s ∈ R := (mem_R_or_U inv s).resolve_right hsU
    have hxR : x ∉ R := (not_mem_R_iff_mem_U inv x).mpr hxU
    obtain ⟨p, hp⟩ := exists_shortest_path (pointWeightNN P) hreach
    obtain ⟨z, z', hzR, hz'R, hadj, hcut⟩ :=
      exists_cut_edge_from_source (pointWeightNN P) R hsR hxR p.1
    have hz'U : z' ∈ U := (not_mem_R_iff_mem_U inv z').mp hz'R
    have hchain : d v ≤ optDist (unitDiskGraph P r) (pointWeightNN P) s x := by
      calc d v ≤ d z' := hv_min z' hz'U
        _ ≤ d z + (pointWeightNN P z z' : ℝ≥0∞) := inv.cross_relaxed z hzR z' hadj
        _ = optDist (unitDiskGraph P r) (pointWeightNN P) s z +
              (pointWeightNN P z z' : ℝ≥0∞) := by rw [inv.settled_exact z hzR]
        _ ≤ (walkWeight (pointWeightNN P) p.1 : ℝ≥0∞) := hcut
        _ = optDist (unitDiskGraph P r) (pointWeightNN P) s x := hp
    exact not_lt_of_ge hchain hlt

/-- **Claim 2** (`claim2`, `main.tex:1056-1059`): At the beginning of a Dijkstra step, the point
`v ∈ U` with minimum distance label has exact label `d(v) = optDist(v)`, and every point `x'`
strictly closer to `s` than `v` (`optDist(x') < optDist(v)`) has already been moved to `R`. -/
theorem claim2 {n : ℕ} {P : Fin n → Point2D} {r : ℝ} {s : Fin n}
    {R U : Finset (Fin n)} {d : Fin n → ℝ≥0∞} (inv : UnitDiskDijkInv P r s R U d)
    {v : Fin n} (hvU : v ∈ U) (hv_min : ∀ u ∈ U, d v ≤ d u) :
    d v = optDist (unitDiskGraph P r) (pointWeightNN P) s v ∧
    ∀ x' : Fin n,
      optDist (unitDiskGraph P r) (pointWeightNN P) s x' <
        optDist (unitDiskGraph P r) (pointWeightNN P) s v → x' ∈ R := by
  have hdv : d v = optDist (unitDiskGraph P r) (pointWeightNN P) s v :=
    le_antisymm (le_of_not_gt (not_optDist_lt_minU inv hv_min hvU)) (inv.upper_bound v)
  refine ⟨hdv, fun x' hlt => ?_⟩
  by_contra hx'R
  have hx'U : x' ∈ U := (not_mem_R_iff_mem_U inv x').mp hx'R
  rw [← hdv] at hlt
  exact not_optDist_lt_minU inv hv_min hx'U hlt

/-- Decompose any nonempty walk `p : G.Walk s y` (`p.length ≠ 0`) into a prefix `p_pre : G.Walk s u`
followed by a final edge `u → y` with `p_pre.append (.cons h .nil) = p`. -/
private theorem walk_decompose_last {V : Type*} {G : SimpleGraph V} :
    ∀ {s y : V} (p : G.Walk s y), 0 < p.length →
      ∃ (u : V) (p_pre : G.Walk s u) (h : G.Adj u y),
        p_pre.append (.cons h .nil) = p ∧ p_pre.length + 1 = p.length := by
  intro s y p
  induction p with
  | nil => intro h; simp at h
  | @cons a b c hab q ih =>
    intro _
    cases q with
    | nil => exact ⟨a, .nil, hab, rfl, by simp⟩
    | @cons b' c' d hb'c' q' =>
      obtain ⟨u, q_pre, hu, hq_eq, hq_len⟩ := ih (by simp)
      refine ⟨u, .cons hab q_pre, hu, ?_, ?_⟩
      · simp [SimpleGraph.Walk.cons_append, hq_eq]
      · simp only [SimpleGraph.Walk.length_cons] at hq_len ⊢
        omega

/-- **Claim 3** (`claim3`, `main.tex:1063-1066`): For every reachable point `y` in the grid cell
`τ_v` of the minimum-label point `v ∈ U`, the immediate predecessor `y'` of `y` on any minimum-hop
shortest path from `s` to `y` already has exact distance label `d(y') = optDist(y')` at the start
of `v`'s Dijkstra step (proved unconditionally without requiring general position). -/
theorem claim3 {n : ℕ} {P : Fin n → Point2D} {r : ℝ} (hr : 0 < r) {s : Fin n}
    {R U : Finset (Fin n)} {d : Fin n → ℝ≥0∞} (inv : UnitDiskDijkInv P r s R U d)
    {v y y' : Fin n} (hvU : v ∈ U) (hv_min : ∀ u ∈ U, d v ≤ d u)
    (hcell : gridCell (r / Real.sqrt 2) (P y) = gridCell (r / Real.sqrt 2) (P v))
    (p_pre : (unitDiskGraph P r).Walk s y') (hadj : (unitDiskGraph P r).Adj y' y)
    (hopt : ((walkWeight (pointWeightNN P) (p_pre.append (.cons hadj .nil)) : ℝ≥0) : ℝ≥0∞) =
      optDist (unitDiskGraph P r) (pointWeightNN P) s y)
    (hminHop : ∀ q : (unitDiskGraph P r).Walk s y,
      ((walkWeight (pointWeightNN P) q : ℝ≥0) : ℝ≥0∞) =
        optDist (unitDiskGraph P r) (pointWeightNN P) s y →
      (p_pre.append (.cons hadj .nil)).length ≤ q.length) :
    d y' = optDist (unitDiskGraph P r) (pointWeightNN P) s y' := by
  have hpre_opt : ((walkWeight (pointWeightNN P) p_pre : ℝ≥0) : ℝ≥0∞) =
      optDist (unitDiskGraph P r) (pointWeightNN P) s y' :=
    optDist_prefix_of_append (pointWeightNN P) p_pre (.cons hadj .nil) hopt
  by_cases hlen0 : p_pre.length = 0
  · cases p_pre with
    | nil =>
      rw [inv.d_source, optDist_self]
    | cons _ _ => simp at hlen0
  · obtain ⟨y'', p₂, hadj₂, hp₂_eq, hp₂_len⟩ := walk_decompose_last p_pre (Nat.pos_of_ne_zero hlen0)
    have hp₂_opt : ((walkWeight (pointWeightNN P) p₂ : ℝ≥0) : ℝ≥0∞) =
        optDist (unitDiskGraph P r) (pointWeightNN P) s y'' := by
      have h1 : p₂.append
          ((SimpleGraph.Walk.cons hadj₂ .nil).append (.cons hadj .nil)) =
          p_pre.append (.cons hadj .nil) := by
        rw [← hp₂_eq, SimpleGraph.Walk.append_assoc]
      rw [← h1] at hopt
      exact optDist_prefix_of_append (pointWeightNN P) p₂ _ hopt
    have hfull_len : (p_pre.append (.cons hadj .nil)).length = p₂.length + 2 := by
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil]
      omega
    have hy''_ne_y : y'' ≠ y := by
      intro heq
      subst heq
      have hle : ((walkWeight (pointWeightNN P) p₂ : ℝ≥0) : ℝ≥0∞) ≤
          optDist (unitDiskGraph P r) (pointWeightNN P) s y'' := by
        rw [← hopt, ← hp₂_eq]
        simp only [walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero, ENNReal.coe_add]
        exact le_add_right (le_add_right le_rfl)
      have heq_w : ((walkWeight (pointWeightNN P) p₂ : ℝ≥0) : ℝ≥0∞) =
          optDist (unitDiskGraph P r) (pointWeightNN P) s y'' :=
        le_antisymm hle (optDist_le_walkWeight (pointWeightNN P) p₂)
      have hcontra := hminHop p₂ heq_w
      omega
    have hr_lt_sum : r < dist (P y'') (P y') + dist (P y') (P y) := by
      by_contra hle
      push Not at hle
      have hdist_short : dist (P y'') (P y) ≤ r :=
        (dist_triangle (P y'') (P y') (P y)).trans hle
      have hadj_short : (unitDiskGraph P r).Adj y'' y :=
        (unitDiskGraph_adj_iff P r y'' y).mpr ⟨hy''_ne_y, hdist_short⟩
      let q : (unitDiskGraph P r).Walk s y := p₂.append (.cons hadj_short .nil)
      have hq_le : ((walkWeight (pointWeightNN P) q : ℝ≥0) : ℝ≥0∞) ≤
          optDist (unitDiskGraph P r) (pointWeightNN P) s y := by
        rw [← hopt, ← hp₂_eq]
        simp only [q, walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero,
          ENNReal.coe_add, add_assoc]
        refine add_le_add_right ?_ _
        rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_add,
          coe_pointWeightNN, coe_pointWeightNN, coe_pointWeightNN]
        exact dist_triangle (P y'') (P y') (P y)
      have hq_eq : ((walkWeight (pointWeightNN P) q : ℝ≥0) : ℝ≥0∞) =
          optDist (unitDiskGraph P r) (pointWeightNN P) s y :=
        le_antisymm hq_le (optDist_le_walkWeight (pointWeightNN P) q)
      have hq_len : q.length = p₂.length + 1 := by
        simp [q, SimpleGraph.Walk.length_append]
      have hcontra := hminHop q hq_eq
      omega
    have hopt_y_eq : optDist (unitDiskGraph P r) (pointWeightNN P) s y =
        optDist (unitDiskGraph P r) (pointWeightNN P) s y'' +
          ((pointWeightNN P y'' y' : ℝ≥0∞) + (pointWeightNN P y' y : ℝ≥0∞)) := by
      rw [← hopt, ← hp₂_eq, ← hp₂_opt]
      simp only [walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero,
        ENNReal.coe_add, add_assoc]
    have hvy_lt : dist (P v) (P y) < r := dist_lt_of_same_gridCell_std hr hcell.symm
    let rNN : ℝ≥0 := ⟨r, hr.le⟩
    have hopt_y_le_vr : optDist (unitDiskGraph P r) (pointWeightNN P) s y ≤
        optDist (unitDiskGraph P r) (pointWeightNN P) s v + (rNN : ℝ≥0∞) := by
      by_cases hvy : v = y
      · subst hvy; exact le_self_add
      · have hadj_vy : (unitDiskGraph P r).Adj v y :=
          (unitDiskGraph_adj_iff P r v y).mpr ⟨hvy, hvy_lt.le⟩
        have h1 := optDist_le_add_edge (s := s) (pointWeightNN P) hadj_vy
        have h2 : (pointWeightNN P v y : ℝ≥0∞) ≤ (rNN : ℝ≥0∞) := by
          rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_pointWeightNN]
          exact hvy_lt.le
        exact h1.trans (add_le_add_right h2 _)
    have hr_lt_edges : (rNN : ℝ≥0∞) <
        (pointWeightNN P y'' y' : ℝ≥0∞) + (pointWeightNN P y' y : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_add,
        coe_pointWeightNN, coe_pointWeightNN]
      exact hr_lt_sum
    have hy''_lt_v : optDist (unitDiskGraph P r) (pointWeightNN P) s y'' <
        optDist (unitDiskGraph P r) (pointWeightNN P) s v := by
      have hy''_fin : optDist (unitDiskGraph P r) (pointWeightNN P) s y'' ≠ ⊤ := by
        rw [← hp₂_opt]; exact ENNReal.coe_ne_top
      have h1 : optDist (unitDiskGraph P r) (pointWeightNN P) s y'' + (rNN : ℝ≥0∞) <
          optDist (unitDiskGraph P r) (pointWeightNN P) s v + (rNN : ℝ≥0∞) := by
        calc optDist (unitDiskGraph P r) (pointWeightNN P) s y'' + (rNN : ℝ≥0∞)
            < optDist (unitDiskGraph P r) (pointWeightNN P) s y'' +
                ((pointWeightNN P y'' y' : ℝ≥0∞) + (pointWeightNN P y' y : ℝ≥0∞)) :=
              ENNReal.add_lt_add_left hy''_fin hr_lt_edges
          _ = optDist (unitDiskGraph P r) (pointWeightNN P) s y := hopt_y_eq.symm
          _ ≤ optDist (unitDiskGraph P r) (pointWeightNN P) s v + (rNN : ℝ≥0∞) := hopt_y_le_vr
      exact lt_of_not_ge fun hge => not_lt_of_ge (add_le_add_left hge (rNN : ℝ≥0∞)) h1
    have hy''R : y'' ∈ R := (claim2 inv hvU hv_min).2 y'' hy''_lt_v
    have hdy'_le : d y' ≤ optDist (unitDiskGraph P r) (pointWeightNN P) s y' := by
      calc d y' ≤ d y'' + (pointWeightNN P y'' y' : ℝ≥0∞) :=
            inv.cross_relaxed y'' hy''R y' hadj₂
        _ = optDist (unitDiskGraph P r) (pointWeightNN P) s y'' +
              (pointWeightNN P y'' y' : ℝ≥0∞) := by rw [inv.settled_exact y'' hy''R]
        _ = ((walkWeight (pointWeightNN P) p_pre : ℝ≥0) : ℝ≥0∞) := by
            rw [← hp₂_opt, ← hp₂_eq, walkWeight_append, walkWeight_cons, walkWeight_nil,
              add_zero, ENNReal.coe_add]
        _ = optDist (unitDiskGraph P r) (pointWeightNN P) s y' := hpre_opt
    exact le_antisymm hdy'_le (inv.upper_bound y')

/-- Full preservation of `UnitDiskDijkInv` across one cell-by-cell iteration `(R, U, d) →
(R ∪ U_τ, U \ U_τ, d₂)` (`main.tex:1034-1039, 1070-1128`). -/
theorem unitDiskDijkInv_step {n : ℕ} {P : Fin n → Point2D} {r : ℝ} (hr : 0 < r) {s : Fin n}
    {R U : Finset (Fin n)} {d : Fin n → ℝ≥0∞} (inv : UnitDiskDijkInv P r s R U d)
    {v : Fin n} (hvU : v ∈ U) (hv_min : ∀ u ∈ U, d v ≤ d u) :
    let c := r / Real.sqrt 2
    let τ := gridCell c (P v)
    let U_τ := U ∩ cellPts P c τ
    let U_N := U.filter (fun u => gridCell c (P u) ∈ gridNeighbors τ)
    let d₁ := updateDist P r d U_τ U_N
    let d₂ := updateDist P r d₁ U_N U_τ
    UnitDiskDijkInv P r s (R ∪ U_τ) (U \ U_τ) d₂ ∧
    U_τ = cellPts P c τ ∧
    (U \ U_τ).card < U.card := by
  intro c τ U_τ U_N d₁ d₂
  have hUτ_eq : U_τ = cellPts P c τ := by
    ext x
    simp only [U_τ, Finset.mem_inter, mem_cellPts_iff]
    constructor
    · exact fun h => h.2
    · intro hxτ
      refine ⟨?_, hxτ⟩
      rw [← not_mem_R_iff_mem_U inv x]
      intro hxR
      have hvR : v ∈ R := inv.cell_closed x hxR v hxτ
      exact Finset.disjoint_left.mp inv.disjoint_RU hvR hvU
  have hd₁_s : d₁ s = 0 :=
    le_antisymm ((updateDist_le_self P r d U_τ U_N s).trans (le_of_eq inv.d_source)) zero_le
  have hd₂_s : d₂ s = 0 :=
    le_antisymm ((updateDist_le_self P r d₁ U_N U_τ s).trans (le_of_eq hd₁_s)) zero_le
  have hd₁_ub : ∀ a : Fin n, optDist (unitDiskGraph P r) (pointWeightNN P) s a ≤ d₁ a :=
    optDist_le_updateDist P r s d U_τ U_N inv.upper_bound
  have hd₂_ub : ∀ a : Fin n, optDist (unitDiskGraph P r) (pointWeightNN P) s a ≤ d₂ a :=
    optDist_le_updateDist P r s d₁ U_N U_τ hd₁_ub
  have hd₁_R : ∀ x ∈ R, d₁ x = optDist (unitDiskGraph P r) (pointWeightNN P) s x := by
    intro x hxR
    have hxU : x ∉ U := fun hx => Finset.disjoint_left.mp inv.disjoint_RU hxR hx
    have hxUτ : x ∉ U_τ := fun hx => hxU (Finset.mem_inter.mp hx).1
    dsimp only [d₁]
    rw [updateDist_eq_of_notMem P r d U_τ U_N hxUτ, inv.settled_exact x hxR]
  have hd₂_R : ∀ x ∈ R, d₂ x = optDist (unitDiskGraph P r) (pointWeightNN P) s x := by
    intro x hxR
    have hxU : x ∉ U := fun hx => Finset.disjoint_left.mp inv.disjoint_RU hxR hx
    have hxUN : x ∉ U_N := fun hx => hxU (Finset.mem_filter.mp hx).1
    dsimp only [d₂]
    rw [updateDist_eq_of_notMem P r d₁ U_N U_τ hxUN, hd₁_R x hxR]
  have hd₁_Uτ : ∀ y ∈ U_τ, d₁ y = optDist (unitDiskGraph P r) (pointWeightNN P) s y := by
    intro y hyUτ
    refine le_antisymm ?_ (hd₁_ub y)
    by_cases hreach : (unitDiskGraph P r).Reachable s y
    · by_cases hys : y = s
      · subst hys; rw [hd₁_s, optDist_self]
      · obtain ⟨p, _, hp_opt, hp_minHop⟩ := exists_minHop_shortest_walk (pointWeightNN P) hreach
        have hp_pos : 0 < p.length := by
          cases p with
          | nil => exact absurd rfl hys
          | cons _ _ => simp
        obtain ⟨y', p_pre, hadj, hp_eq, _⟩ := walk_decompose_last p hp_pos
        rw [← hp_eq] at hp_opt hp_minHop
        have hy_cell : gridCell c (P y) = τ :=
          (mem_cellPts_iff P c τ y).mp (Finset.mem_inter.mp hyUτ).2
        have hopt_eq := optDist_eq_add_last_edge (pointWeightNN P) p_pre hadj hp_opt
        have hdist_y'y : dist (P y') (P y) ≤ r := ((unitDiskGraph_adj_iff P r y' y).mp hadj).2
        by_cases hy'R : y' ∈ R
        · calc d₁ y ≤ d y := updateDist_le_self P r d U_τ U_N y
            _ ≤ d y' + (pointWeightNN P y' y : ℝ≥0∞) := inv.cross_relaxed y' hy'R y hadj
            _ = optDist (unitDiskGraph P r) (pointWeightNN P) s y' +
                  (pointWeightNN P y' y : ℝ≥0∞) := by rw [inv.settled_exact y' hy'R]
            _ = optDist (unitDiskGraph P r) (pointWeightNN P) s y := hopt_eq.symm
        · have hy'U : y' ∈ U := (not_mem_R_iff_mem_U inv y').mp hy'R
          have hy'_nbr : gridCell c (P y') ∈ gridNeighbors τ := by
            rw [← hy_cell]
            exact mem_gridNeighbors_of_dist_le_std hr (by rwa [dist_comm])
          have hy'UN : y' ∈ U_N := Finset.mem_filter.mpr ⟨hy'U, hy'_nbr⟩
          have hdy' : d y' = optDist (unitDiskGraph P r) (pointWeightNN P) s y' :=
            claim3 hr inv hvU hv_min hy_cell p_pre hadj hp_opt hp_minHop
          calc d₁ y ≤ d y' + (pointWeightNN P y y' : ℝ≥0∞) :=
                updateDist_le_of_mem P r d U_τ U_N hyUτ hy'UN (by rwa [dist_comm])
            _ = optDist (unitDiskGraph P r) (pointWeightNN P) s y' +
                  (pointWeightNN P y' y : ℝ≥0∞) := by rw [hdy', pointWeightNN_comm]
            _ = optDist (unitDiskGraph P r) (pointWeightNN P) s y := hopt_eq.symm
    · rw [(optDist_eq_top_iff_not_reachable _ _ _ _).mpr hreach]
      exact le_top
  have hd₂_Uτ : ∀ y ∈ U_τ, d₂ y = optDist (unitDiskGraph P r) (pointWeightNN P) s y := by
    intro y hyUτ
    exact le_antisymm ((updateDist_le_self P r d₁ U_N U_τ y).trans (le_of_eq (hd₁_Uτ y hyUτ)))
      (hd₂_ub y)
  have hvUτ : v ∈ U_τ :=
    Finset.mem_inter.mpr ⟨hvU, (mem_cellPts_iff P c τ v).mpr rfl⟩
  refine ⟨?_, hUτ_eq, ?_⟩
  · refine
      { union_univ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
          rcases mem_R_or_U inv x with hxR | hxU
          · exact Or.inl (Or.inl hxR)
          · by_cases hx : x ∈ U_τ
            · exact Or.inl (Or.inr hx)
            · exact Or.inr ⟨hxU, hx⟩
        disjoint_RU := by
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          rcases Finset.mem_sdiff.mp hx₂ with ⟨hxU, hxUτ⟩
          rcases Finset.mem_union.mp hx₁ with hxR | hxUτ'
          · exact Finset.disjoint_left.mp inv.disjoint_RU hxR hxU
          · exact hxUτ hxUτ'
        cell_closed := by
          intro a ha b hab
          rcases Finset.mem_union.mp ha with haR | haUτ
          · exact Finset.mem_union_left _ (inv.cell_closed a haR b hab)
          · rw [hUτ_eq] at haUτ ⊢
            have ha_cell : gridCell c (P a) = τ := (mem_cellPts_iff P c τ a).mp haUτ
            exact Finset.mem_union_right _
              ((mem_cellPts_iff P c τ b).mpr (hab.symm.trans ha_cell))
        d_source := hd₂_s
        upper_bound := hd₂_ub
        settled_exact := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxR | hxUτ
          · exact hd₂_R x hxR
          · exact hd₂_Uτ x hxUτ
        cross_relaxed := by
          intro z hz u hadj
          rcases Finset.mem_union.mp hz with hzR | hzUτ
          · calc d₂ u ≤ d₁ u := updateDist_le_self P r d₁ U_N U_τ u
              _ ≤ d u := updateDist_le_self P r d U_τ U_N u
              _ ≤ d z + (pointWeightNN P z u : ℝ≥0∞) := inv.cross_relaxed z hzR u hadj
              _ = d₂ z + (pointWeightNN P z u : ℝ≥0∞) := by
                  rw [inv.settled_exact z hzR, hd₂_R z hzR]
          · by_cases huR : u ∈ R
            · rw [hd₂_R u huR, hd₂_Uτ z hzUτ]
              exact optDist_le_add_edge (s := s) (pointWeightNN P) hadj
            · have huU : u ∈ U := (not_mem_R_iff_mem_U inv u).mp huR
              have hz_cell : gridCell c (P z) = τ :=
                (mem_cellPts_iff P c τ z).mp (Finset.mem_inter.mp hzUτ).2
              have hdist : dist (P z) (P u) ≤ r := ((unitDiskGraph_adj_iff P r z u).mp hadj).2
              have hu_nbr : gridCell c (P u) ∈ gridNeighbors τ := by
                rw [← hz_cell]
                exact mem_gridNeighbors_of_dist_le_std hr hdist
              have huUN : u ∈ U_N := Finset.mem_filter.mpr ⟨huU, hu_nbr⟩
              calc d₂ u ≤ d₁ z + (pointWeightNN P u z : ℝ≥0∞) :=
                    updateDist_le_of_mem P r d₁ U_N U_τ huUN hzUτ (by rwa [dist_comm])
                _ = d₂ z + (pointWeightNN P z u : ℝ≥0∞) := by
                    rw [hd₁_Uτ z hzUτ, hd₂_Uτ z hzUτ, pointWeightNN_comm] }
  · exact Finset.card_lt_card
      (Finset.sdiff_ssubset Finset.inter_subset_left ⟨v, hvUτ⟩)

/-! ### Static-Voronoi + tree-`Q` state-transition specification and client -/

/-- State of the Section 5.2 static data structures: the current additively-weighted Voronoi
diagram `Vor(awSites)` (Step (2)) and the current balanced search tree `Q` storing `U_{τ_v}`
(Step (3)). -/
structure StaticGridDijkState (n : ℕ) where
  /-- Current site set of the Step (2) additively-weighted Voronoi diagram. -/
  awSites : Finset (Fin n)
  /-- Additive weights of the Step (2) Voronoi diagram. -/
  awWeights : Fin n → ℝ≥0∞
  /-- Current balanced binary search tree `Q` for Step (3). -/
  qTree : Option (QTree n)
  /-- Distance labels associated with the Step (3) tree `Q`. -/
  qWeights : Fin n → ℝ≥0∞

/-- Initial empty state of `StaticGridDijkState`. -/
def StaticGridDijkState.init {n : ℕ} : StaticGridDijkState n where
  awSites := ∅
  awWeights := fun _ => ⊤
  qTree := none
  qWeights := fun _ => ⊤

/-- Operations performed by the Section 5.2 cell-by-cell unit-disk Dijkstra client
(`main.tex:1034-1039, 1133-1211`). -/
inductive StaticGridDijkOp (n : ℕ) where
  /-- Step (1): extract a vertex `v ∈ U` minimizing `d(v)` (priority queue, `O(log n)`). -/
  | extractMin (U : Finset (Fin n)) (d : Fin n → ℝ≥0∞)
  /-- Step (2): build `Vor(S)` with additive weights `d` (`O(|S| log n)`). -/
  | buildAW (S : Finset (Fin n)) (d : Fin n → ℝ≥0∞)
  /-- Step (2): query nearest additively-weighted neighbor of `p` in `Vor(S)` (`O(log n)`). -/
  | queryAW (p : Point2D)
  /-- Step (3): build balanced search tree `Q` with `Vor_0, Vor` on `S` (`O(|S| log^2 n)`). -/
  | buildQ (S : Finset (Fin n)) (d : Fin n → ℝ≥0∞)
  /-- Step (3): query constrained additively-weighted neighbor of `p` in `Q` (`O(log^2 n)`). -/
  | queryQ (p : Point2D)

/-- Return type of each `StaticGridDijkOp` operation. -/
@[expose] def StaticGridDijkOp.Result {n : ℕ} : StaticGridDijkOp n → Type
  | .extractMin _ _ => Option (Fin n)
  | .buildAW _ _ => Unit
  | .queryAW _ => Option (Fin n)
  | .buildQ _ _ => Unit
  | .queryQ _ => Option (Fin n)

/-- Combinatorial weight of a `StaticGridDijkOp`: `|S|` for builds, `1` for queries and
`extractMin`. -/
def StaticGridDijkOp.weight {n : ℕ} : StaticGridDijkOp n → ℕ
  | .extractMin _ _ => 1
  | .buildAW S _ => S.card
  | .queryAW _ => 1
  | .buildQ S _ => S.card
  | .queryQ _ => 1

/-- Transition function for `staticGridDijkSpec`. -/
noncomputable def staticGridDijkStep {n : ℕ} (P : Fin n → Point2D) (r : ℝ)
    (st : StaticGridDijkState n) :
    (o : StaticGridDijkOp n) → StaticGridDijkState n × o.Result
  | .extractMin U d => (st, minByFinset U d)
  | .buildAW S d => ({ st with awSites := S, awWeights := d }, ())
  | .queryAW p =>
    (st, minByFinset st.awSites (fun b => st.awWeights b + (nndist p (P b) : ℝ≥0∞)))
  | .buildQ S d => ({ st with qTree := buildBalancedQ S d, qWeights := d }, ())
  | .queryQ p =>
    (st, match st.qTree with
      | none => none
      | some t => queryQTree P st.qWeights r t p)

/-- State-transition specification for Section 5.2 unit-disk Dijkstra. -/
noncomputable abbrev staticGridDijkSpec {n : ℕ} (P : Fin n → Point2D) (r : ℝ) :
    StateTransitionSpec :=
  StateTransitionSpec.ofFn (staticGridDijkStep P r)

/-- Functional-transition instance for `staticGridDijkSpec P r`. -/
noncomputable instance instHasStepFnStaticGridDijkSpec {n : ℕ} (P : Fin n → Point2D) (r : ℝ) :
    (staticGridDijkSpec P r).HasStepFn (staticGridDijkStep P r) :=
  StateTransitionSpec.instHasStepFnOfFn (staticGridDijkStep P r) _

/-- Step (2) client subroutine: queries `Vor(U_{N(τ_v)})` for each `a ∈ qs` and relaxes
`d_acc a := min (d_base a) (d_base b + ‖P a - P b‖)`. -/
noncomputable def relaxAWList {n : ℕ} (P : Fin n → Point2D) (r : ℝ) (d_base : Fin n → ℝ≥0∞) :
    List (Fin n) → (Fin n → ℝ≥0∞) → (staticGridDijkSpec P r).Client (Fin n → ℝ≥0∞)
  | [], d_acc => .pure d_acc
  | a :: rest, d_acc =>
    .liftBind (.queryAW (P a)) fun res =>
      let d_acc' : Fin n → ℝ≥0∞ :=
        match res with
        | none => d_acc
        | some b =>
          Function.update d_acc a (min (d_base a) (d_base b + (pointWeightNN P a b : ℝ≥0∞)))
      relaxAWList P r d_base rest d_acc'

/-- Step (3) client subroutine: queries tree `Q` (storing `U_{τ_v}`) for each `a ∈ qs` and relaxes
`d_acc a := min (d_base a) (d_base b + ‖P a - P b‖)`. -/
noncomputable def relaxQList {n : ℕ} (P : Fin n → Point2D) (r : ℝ) (d_base : Fin n → ℝ≥0∞) :
    List (Fin n) → (Fin n → ℝ≥0∞) → (staticGridDijkSpec P r).Client (Fin n → ℝ≥0∞)
  | [], d_acc => .pure d_acc
  | a :: rest, d_acc =>
    .liftBind (.queryQ (P a)) fun res =>
      let d_acc' : Fin n → ℝ≥0∞ :=
        match res with
        | none => d_acc
        | some b =>
          Function.update d_acc a (min (d_base a) (d_base b + (pointWeightNN P a b : ℝ≥0∞)))
      relaxQList P r d_base rest d_acc'

/-- Cell-by-cell modified Dijkstra while loop (`main.tex:1033-1040`) with fuel `rem`. -/
noncomputable def gridDijkLoop {n : ℕ} (P : Fin n → Point2D) (r : ℝ) :
    ℕ → Finset (Fin n) → (Fin n → ℝ≥0∞) → (staticGridDijkSpec P r).Client (Fin n → ℝ≥0∞)
  | 0, _, d => .pure d
  | rem + 1, U, d =>
    if U = ∅ then .pure d
    else
      .liftBind (.extractMin U d) fun mv =>
        match mv with
        | none => .pure d
        | some v =>
          let c := r / Real.sqrt 2
          let τ := gridCell c (P v)
          let U_τ := U ∩ cellPts P c τ
          let U_N := U.filter (fun u => gridCell c (P u) ∈ gridNeighbors τ)
          .liftBind (.buildAW U_N d) fun _ =>
            (relaxAWList P r d U_τ.toList d).bind fun d₁ =>
              .liftBind (.buildQ U_τ d₁) fun _ =>
                (relaxQList P r d₁ U_N.toList d₁).bind fun d₂ =>
                  gridDijkLoop P r rem (U \ U_τ) d₂

/-- Section 5.2 weighted unit-disk shortest-path decision client (`main.tex:972-1218`): decides
whether `optDist (unitDiskGraph P r) (pointWeightNN P) s t ≤ w` in `O(n log^2 n)` time. -/
noncomputable def unitDiskGridDijkstra {n : ℕ} (P : Fin n → Point2D) (r : ℝ)
    (s t : Fin n) (w : ℝ≥0) : (staticGridDijkSpec P r).Client Bool :=
  if 0 < r then
    let d₀ : Fin n → ℝ≥0∞ := fun a => if a = s then 0 else ⊤
    (gridDijkLoop P r n Finset.univ d₀).bind fun d_final =>
      .pure (decide (d_final t ≤ (w : ℝ≥0∞)))
  else if r = 0 then
    .pure (@decide (P s = P t) (Classical.propDecidable _))
  else
    .pure (decide (s = t))

/-! ### Correctness and `O(n log^2 n)` cell-charging analysis (`main.tex:1202-1218`) -/

private theorem relaxAWList_spec {n : ℕ} (P : Fin n → Point2D) (r : ℝ)
    (d_base : Fin n → ℝ≥0∞) (st : StaticGridDijkState n) (hW : st.awWeights = d_base) :
    ∀ (qs : List (Fin n)) (d_acc : Fin n → ℝ≥0∞),
      let res := (staticGridDijkSpec P r).clientResult st (relaxAWList P r d_base qs d_acc)
      let st' := (staticGridDijkSpec P r).clientState st (relaxAWList P r d_base qs d_acc)
      let hist := (staticGridDijkSpec P r).clientHistory st (relaxAWList P r d_base qs d_acc)
      st' = st ∧
      (∀ x : Fin n, res x =
        if x ∈ qs then
          match minByFinset st.awSites (fun b => d_base b + (nndist (P x) (P b) : ℝ≥0∞)) with
          | none => d_acc x
          | some b => min (d_base x) (d_base b + (pointWeightNN P x b : ℝ≥0∞))
        else d_acc x) ∧
      (hist.map StaticGridDijkOp.weight).sum = qs.length := by
  intro qs
  induction qs with
  | nil =>
    intro d_acc
    simp [relaxAWList, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
      StateTransitionSpec.clientHistory]
  | cons a rest ih =>
    intro d_acc
    let qres := minByFinset st.awSites (fun b => d_base b + (nndist (P a) (P b) : ℝ≥0∞))
    let d_acc' : Fin n → ℝ≥0∞ :=
      match qres with
      | none => d_acc
      | some b =>
        Function.update d_acc a (min (d_base a) (d_base b + (pointWeightNN P a b : ℝ≥0∞)))
    obtain ⟨hst, hres, hwt⟩ := ih d_acc'
    have hrun : (staticGridDijkSpec P r).runClient st (relaxAWList P r d_base (a :: rest) d_acc) =
        ((staticGridDijkSpec P r).clientResult st (relaxAWList P r d_base rest d_acc'),
          (staticGridDijkSpec P r).clientState st (relaxAWList P r d_base rest d_acc'),
          .queryAW (P a) ::
            (staticGridDijkSpec P r).clientHistory st (relaxAWList P r d_base rest d_acc')) := by
      simp only [relaxAWList, StateTransitionSpec.runClient, staticGridDijkStep, hW,
        StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
        StateTransitionSpec.clientHistory, qres, d_acc']
      cases minByFinset st.awSites (fun b => d_base b + (nndist (P a) (P b) : ℝ≥0∞)) <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · simpa [StateTransitionSpec.clientState, hrun] using hst
    · intro x
      rw [StateTransitionSpec.clientResult, hrun]
      dsimp only
      rw [hres x]
      by_cases hxr : x ∈ rest
      · simp only [hxr, List.mem_cons, or_true, ↓reduceIte]
        cases hmin : minByFinset st.awSites (fun b => d_base b + (nndist (P x) (P b) : ℝ≥0∞))
        · simp only [d_acc']
          cases hq : qres with
          | none => rfl
          | some b =>
            have hne : x ≠ a := by
              intro hxa
              subst hxa
              dsimp only [qres] at hq
              rw [hq] at hmin
              cases hmin
            simp [Function.update_of_ne hne]
        · rfl
      · simp only [hxr, ↓reduceIte, List.mem_cons, or_false]
        by_cases hxa : x = a
        · subst hxa
          simp only [↓reduceIte, d_acc', qres]
          cases minByFinset st.awSites (fun b => d_base b + (nndist (P x) (P b) : ℝ≥0∞)) with
          | none => rfl
          | some b => simp [Function.update_self]
        · simp only [hxa, ↓reduceIte, d_acc']
          cases qres with
          | none => rfl
          | some b => simp [Function.update_of_ne hxa]
    · simp only [StateTransitionSpec.clientHistory, hrun, List.map_cons, List.sum_cons,
        StaticGridDijkOp.weight, List.length_cons, hwt]
      omega

private theorem relaxQList_spec {n : ℕ} (P : Fin n → Point2D) (r : ℝ)
    (d_base : Fin n → ℝ≥0∞) (st : StaticGridDijkState n) (t : QTree n)
    (hT : st.qTree = some t) (hW : st.qWeights = d_base) :
    ∀ (qs : List (Fin n)) (d_acc : Fin n → ℝ≥0∞),
      let res := (staticGridDijkSpec P r).clientResult st (relaxQList P r d_base qs d_acc)
      let st' := (staticGridDijkSpec P r).clientState st (relaxQList P r d_base qs d_acc)
      let hist := (staticGridDijkSpec P r).clientHistory st (relaxQList P r d_base qs d_acc)
      st' = st ∧
      (∀ x : Fin n, res x =
        if x ∈ qs then
          match queryQTree P d_base r t (P x) with
          | none => d_acc x
          | some b => min (d_base x) (d_base b + (pointWeightNN P x b : ℝ≥0∞))
        else d_acc x) ∧
      (hist.map StaticGridDijkOp.weight).sum = qs.length := by
  intro qs
  induction qs with
  | nil =>
    intro d_acc
    simp [relaxQList, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
      StateTransitionSpec.clientHistory]
  | cons a rest ih =>
    intro d_acc
    let qres := queryQTree P d_base r t (P a)
    let d_acc' : Fin n → ℝ≥0∞ :=
      match qres with
      | none => d_acc
      | some b =>
        Function.update d_acc a (min (d_base a) (d_base b + (pointWeightNN P a b : ℝ≥0∞)))
    obtain ⟨hst, hres, hwt⟩ := ih d_acc'
    have hrun : (staticGridDijkSpec P r).runClient st (relaxQList P r d_base (a :: rest) d_acc) =
        ((staticGridDijkSpec P r).clientResult st (relaxQList P r d_base rest d_acc'),
          (staticGridDijkSpec P r).clientState st (relaxQList P r d_base rest d_acc'),
          .queryQ (P a) ::
            (staticGridDijkSpec P r).clientHistory st (relaxQList P r d_base rest d_acc')) := by
      simp only [relaxQList, StateTransitionSpec.runClient, staticGridDijkStep, hT, hW,
        StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
        StateTransitionSpec.clientHistory, qres, d_acc']
      cases queryQTree P d_base r t (P a) <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · simpa [StateTransitionSpec.clientState, hrun] using hst
    · intro x
      rw [StateTransitionSpec.clientResult, hrun]
      dsimp only
      rw [hres x]
      by_cases hxr : x ∈ rest
      · simp only [hxr, List.mem_cons, or_true, ↓reduceIte]
        cases hmin : queryQTree P d_base r t (P x)
        · simp only [d_acc']
          cases hq : qres with
          | none => rfl
          | some b =>
            have hne : x ≠ a := by
              intro hxa
              subst hxa
              dsimp only [qres] at hq
              rw [hq] at hmin
              cases hmin
            simp [Function.update_of_ne hne]
        · rfl
      · simp only [hxr, ↓reduceIte, List.mem_cons, or_false]
        by_cases hxa : x = a
        · subst hxa
          simp only [↓reduceIte, d_acc', qres]
          cases queryQTree P d_base r t (P x) with
          | none => rfl
          | some b => simp [Function.update_self]
        · simp only [hxa, ↓reduceIte, d_acc']
          cases qres with
          | none => rfl
          | some b => simp [Function.update_of_ne hxa]
    · simp only [StateTransitionSpec.clientHistory, hrun, List.map_cons, List.sum_cons,
        StaticGridDijkOp.weight, List.length_cons, hwt]
      omega

private theorem cell_charging_sum_le {n : ℕ} (P : Fin n → Point2D) (c : ℝ)
    (C : Finset GridCell) :
    ∑ τ ∈ C, (3 * (cellPts P c τ).card +
      2 * ∑ τ' ∈ gridNeighbors τ, (cellPts P c τ').card) ≤ 53 * n := by
  classical
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ τ ∈ C, (cellPts P c τ).card ≤ n := by
    rw [← Finset.card_biUnion]
    · exact (Finset.card_le_univ _).trans (by simp)
    · intro τ₁ _ τ₂ _ hne
      refine Finset.disjoint_left.mpr fun q h1 h2 => hne ?_
      exact ((mem_cellPts_iff P c τ₁ q).mp h1).symm.trans ((mem_cellPts_iff P c τ₂ q).mp h2)
  have h2 : ∑ τ ∈ C, ∑ τ' ∈ gridNeighbors τ, (cellPts P c τ').card ≤ 25 * n := by
    have hinner : ∀ τ, ∑ τ' ∈ gridNeighbors τ, (cellPts P c τ').card =
        (Finset.univ.filter (fun q : Fin n => gridCell c (P q) ∈ gridNeighbors τ)).card := by
      intro τ
      rw [← Finset.card_biUnion]
      · congr 1
        ext q
        simp only [Finset.mem_biUnion, mem_cellPts_iff, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨τ', hτ', hq⟩; rwa [hq]
        · intro hq; exact ⟨gridCell c (P q), hq, rfl⟩
      · intro τ₁ _ τ₂ _ hne
        refine Finset.disjoint_left.mpr fun q hq1 hq2 => hne ?_
        exact ((mem_cellPts_iff P c τ₁ q).mp hq1).symm.trans ((mem_cellPts_iff P c τ₂ q).mp hq2)
    simp_rw [hinner, Finset.card_filter]
    rw [Finset.sum_comm]
    have hq_le : ∀ q : Fin n,
        ∑ τ ∈ C, (if gridCell c (P q) ∈ gridNeighbors τ then (1 : ℕ) else 0) ≤ 25 := by
      intro q
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hsub : C.filter (fun τ => gridCell c (P q) ∈ gridNeighbors τ) ⊆
          gridNeighbors (gridCell c (P q)) := by
        intro τ hτ
        exact mem_gridNeighbors_symm.mp (Finset.mem_filter.mp hτ).2
      exact (Finset.card_le_card hsub).trans (le_of_eq (card_gridNeighbors _))
    calc ∑ q : Fin n, ∑ τ ∈ C, (if gridCell c (P q) ∈ gridNeighbors τ then (1 : ℕ) else 0)
        ≤ ∑ _q : Fin n, 25 := Finset.sum_le_sum fun q _ => hq_le q
      _ = 25 * n := by simp [mul_comm]
  omega

private theorem gridDijkLoop_spec {n : ℕ} (P : Fin n → Point2D) {r : ℝ} (hr : 0 < r) (s : Fin n) :
    ∀ (rem : ℕ) (R U : Finset (Fin n)) (d : Fin n → ℝ≥0∞) (st : StaticGridDijkState n),
      UnitDiskDijkInv P r s R U d → U.card ≤ rem →
      let c := r / Real.sqrt 2
      let res := (staticGridDijkSpec P r).clientResult st (gridDijkLoop P r rem U d)
      let hist := (staticGridDijkSpec P r).clientHistory st (gridDijkLoop P r rem U d)
      (∀ x : Fin n, res x = optDist (unitDiskGraph P r) (pointWeightNN P) s x) ∧
      (hist.map StaticGridDijkOp.weight).sum ≤
        ∑ τ ∈ U.image (fun p => gridCell c (P p)),
          (3 * (cellPts P c τ).card +
            2 * ∑ τ' ∈ gridNeighbors τ, (cellPts P c τ').card) := by
  intro rem
  induction rem with
  | zero =>
    intro R U d st inv hU_le
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU_le)
    have hR : R = Finset.univ := by
      have := inv.union_univ
      rwa [hU0, Finset.union_empty] at this
    simp only [gridDijkLoop, StateTransitionSpec.clientResult, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient, List.map_nil, List.sum_nil, Nat.zero_le, and_true]
    intro x
    exact inv.settled_exact x (hR ▸ Finset.mem_univ x)
  | succ rem ih =>
    intro R U d st inv hU_le
    set c := r / Real.sqrt 2
    by_cases hU0 : U = ∅
    · have hR : R = Finset.univ := by
        have := inv.union_univ
        rwa [hU0, Finset.union_empty] at this
      simp only [gridDijkLoop, hU0, ↓reduceIte, StateTransitionSpec.clientResult,
        StateTransitionSpec.clientHistory, StateTransitionSpec.runClient, List.map_nil,
        List.sum_nil, Nat.zero_le, and_true]
      intro x
      exact inv.settled_exact x (hR ▸ Finset.mem_univ x)
    · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU0
      obtain ⟨v, hvU, hv_min_eq, hv_le⟩ := exists_minByFinset_of_nonempty hUne d
      set τ := gridCell c (P v)
      set U_τ := U ∩ cellPts P c τ
      set U_N := U.filter (fun u => gridCell c (P u) ∈ gridNeighbors τ)
      obtain ⟨inv_next, hUτ_eq, hcard_lt⟩ := unitDiskDijkInv_step hr inv hvU hv_le
      set d₁ := updateDist P r d U_τ U_N
      set d₂ := updateDist P r d₁ U_N U_τ
      set st1 : StaticGridDijkState n := { st with awSites := U_N, awWeights := d }
      obtain ⟨hst1, hres1, hwt1⟩ := relaxAWList_spec P r d st1 rfl U_τ.toList d
      have hv_Uτ : v ∈ U_τ :=
        Finset.mem_inter.mpr ⟨hvU, (mem_cellPts_iff P c τ v).mpr rfl⟩
      have hv_UN : v ∈ U_N := Finset.mem_filter.mpr ⟨hvU, mem_gridNeighbors_self τ⟩
      have hd1_eq : (staticGridDijkSpec P r).clientResult st1 (relaxAWList P r d U_τ.toList d) =
          d₁ := by
        funext x
        rw [hres1 x]
        simp only [Finset.mem_toList, st1]
        exact updateDist_eq_step2_minByFinset P r d U_τ U_N hv_UN
          (fun b hb => hv_le b (Finset.mem_filter.mp hb).1)
          (fun a ha => (dist_lt_of_same_gridCell_std hr
            ((mem_cellPts_iff P c τ a).mp (Finset.mem_inter.mp ha).2)).le) x
      have hUτ_ne : U_τ ≠ ∅ := Finset.Nonempty.ne_empty ⟨v, hv_Uτ⟩
      cases hQ : buildBalancedQ U_τ d₁ with
      | none => exact absurd ((buildBalancedQ_spec U_τ d₁).1.mp hQ) hUτ_ne
      | some t =>
        obtain ⟨ht_leaves, ht_sort, _⟩ := (buildBalancedQ_spec U_τ d₁).2 t hQ
        set st2 : StaticGridDijkState n := { st1 with qTree := some t, qWeights := d₁ }
        obtain ⟨hst2, hres2, hwt2⟩ := relaxQList_spec P r d₁ st2 t rfl rfl U_N.toList d₁
        have hd2_eq :
            (staticGridDijkSpec P r).clientResult st2 (relaxQList P r d₁ U_N.toList d₁) = d₂ := by
          funext x
          rw [hres2 x]
          simp only [Finset.mem_toList]
          dsimp only [d₂]
          by_cases hx : x ∈ U_N
          · simp only [hx, ↓reduceIte]
            obtain ⟨hq_none, hq_some⟩ := queryQTree_spec P d₁ r t (P x) ht_sort
            cases hqt : queryQTree P d₁ r t (P x) with
            | none =>
              have hall := hq_none.mp hqt
              exact (updateDist_eq_of_forall_gt P r d₁ U_N U_τ
                (fun b hb => hall b (ht_leaves.symm ▸ hb))).symm
            | some bStar =>
              obtain ⟨hbStar_t, hbStar_r, hbStar_opt⟩ := hq_some bStar hqt
              have hbStar_Uτ : bStar ∈ U_τ := ht_leaves ▸ hbStar_t
              refine (updateDist_eq_of_min P r d₁ U_N U_τ hx hbStar_Uτ hbStar_r ?_).symm
              intro b hbUτ hbr
              have hopt_b := hbStar_opt b (ht_leaves.symm ▸ hbUτ) hbr
              simpa only [nndist_coe_eq_pointWeightNN] using hopt_b
          · simp only [hx, ↓reduceIte]
            exact (updateDist_eq_of_notMem P r d₁ U_N U_τ hx).symm
        have hcard_lt' : (U \ U_τ).card < U.card := hcard_lt
        obtain ⟨hres_tail, hwt_tail⟩ :=
          ih (R ∪ U_τ) (U \ U_τ) d₂ st2 inv_next (by omega)
        have hrun : (staticGridDijkSpec P r).runClient st (gridDijkLoop P r (rem + 1) U d) =
            ((staticGridDijkSpec P r).clientResult st2 (gridDijkLoop P r rem (U \ U_τ) d₂),
              (staticGridDijkSpec P r).clientState st2 (gridDijkLoop P r rem (U \ U_τ) d₂),
              .extractMin U d :: .buildAW U_N d ::
                ((staticGridDijkSpec P r).clientHistory st1 (relaxAWList P r d U_τ.toList d) ++
                  (.buildQ U_τ d₁ ::
                    ((staticGridDijkSpec P r).clientHistory st2 (relaxQList P r d₁ U_N.toList d₁) ++
                      (staticGridDijkSpec P r).clientHistory st2
                        (gridDijkLoop P r rem (U \ U_τ) d₂))))) := by
          simp only [gridDijkLoop, hU0, ↓reduceIte, StateTransitionSpec.runClient,
            staticGridDijkStep, hv_min_eq, StateTransitionSpec.runClient_bind,
            StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
            StateTransitionSpec.clientHistory]
          have hr1_res' : ((staticGridDijkSpec P r).runClient
              { st with awSites := U_N, awWeights := d }
              (relaxAWList P r d U_τ.toList d)).1 = d₁ := hd1_eq
          have hr1_st' : ((staticGridDijkSpec P r).runClient
              { st with awSites := U_N, awWeights := d }
              (relaxAWList P r d U_τ.toList d)).2.1 = st1 := hst1
          rw [hr1_res', hr1_st', hQ]
          have hr2_res' : ((staticGridDijkSpec P r).runClient
              { st1 with qTree := some t, qWeights := d₁ }
              (relaxQList P r d₁ U_N.toList d₁)).1 = d₂ := hd2_eq
          have hr2_st' : ((staticGridDijkSpec P r).runClient
              { st1 with qTree := some t, qWeights := d₁ }
              (relaxQList P r d₁ U_N.toList d₁)).2.1 = st2 := hst2
          rw [hr2_res', hr2_st']
        refine ⟨?_, ?_⟩
        · intro x
          rw [StateTransitionSpec.clientResult, hrun]
          exact hres_tail x
        · simp only [StateTransitionSpec.clientHistory, hrun, List.map_cons, List.sum_cons,
            List.map_append, List.sum_append, StaticGridDijkOp.weight, hwt1, hwt2,
            Finset.length_toList]
          have h1_le : 1 ≤ U_τ.card := Finset.one_le_card.mpr ⟨v, hv_Uτ⟩
          have hUN_le : U_N.card ≤ ∑ τ' ∈ gridNeighbors τ, (cellPts P c τ').card := by
            rw [← Finset.card_biUnion]
            · refine Finset.card_le_card fun u hu => ?_
              exact Finset.mem_biUnion.mpr ⟨gridCell c (P u), (Finset.mem_filter.mp hu).2,
                (mem_cellPts_iff P c _ u).mpr rfl⟩
            · intro τ₁ _ τ₂ _ hne
              refine Finset.disjoint_left.mpr fun u hu1 hu2 => hne ?_
              exact ((mem_cellPts_iff P c τ₁ u).mp hu1).symm.trans
                ((mem_cellPts_iff P c τ₂ u).mp hu2)
          have hUτ_eq' : U_τ = cellPts P c τ := hUτ_eq
          have hstep_le : 1 + U_N.card + (U_τ.card + (U_τ.card + U_N.card)) ≤
              3 * (cellPts P c τ).card +
                2 * ∑ τ' ∈ gridNeighbors τ, (cellPts P c τ').card := by
            rw [hUτ_eq'] at h1_le ⊢
            omega
          have hcells_eq : U.image (fun p => gridCell c (P p)) =
              insert τ ((U \ U_τ).image (fun p => gridCell c (P p))) := by
            ext τ'
            simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_sdiff]
            constructor
            · rintro ⟨u, huU, rfl⟩
              by_cases huτ : gridCell c (P u) = τ
              · exact Or.inl huτ
              · refine Or.inr ⟨u, ⟨huU, fun huUτ => huτ ?_⟩, rfl⟩
                exact (mem_cellPts_iff P c τ u).mp (Finset.mem_inter.mp huUτ).2
            · rintro (rfl | ⟨u, ⟨huU, _⟩, rfl⟩)
              · exact ⟨v, hvU, rfl⟩
              · exact ⟨u, huU, rfl⟩
          have hτ_notMem : τ ∉ (U \ U_τ).image (fun p => gridCell c (P p)) := by
            intro hmem
            obtain ⟨u, hu, huτ⟩ := Finset.mem_image.mp hmem
            rcases Finset.mem_sdiff.mp hu with ⟨huU, huUτ⟩
            exact huUτ (Finset.mem_inter.mpr ⟨huU, (mem_cellPts_iff P c τ u).mpr huτ⟩)
          rw [hcells_eq, Finset.sum_insert hτ_notMem]
          simp only [StateTransitionSpec.clientHistory] at hwt_tail
          omega

/-- Full functional specification of `unitDiskGridDijkstra`: exact weighted shortest-path decision
for every `r : ℝ`, and total operation weight at most `53 * n`. -/
theorem unitDiskGridDijkstra_spec {n : ℕ} (P : Fin n → Point2D) (r : ℝ)
    (s t : Fin n) (w : ℝ≥0) :
    ((staticGridDijkSpec P r).clientResult StaticGridDijkState.init
        (unitDiskGridDijkstra P r s t w) = true ↔
      optDist (unitDiskGraph P r) (pointWeightNN P) s t ≤ (w : ℝ≥0∞)) ∧
    (((staticGridDijkSpec P r).clientHistory StaticGridDijkState.init
        (unitDiskGridDijkstra P r s t w)).map StaticGridDijkOp.weight).sum ≤ 53 * n := by
  by_cases hr : 0 < r
  · simp only [unitDiskGridDijkstra, hr, ↓reduceIte]
    set d₀ : Fin n → ℝ≥0∞ := fun a => if a = s then 0 else ⊤
    obtain ⟨hres, hwt⟩ :=
      gridDijkLoop_spec P hr s n ∅ Finset.univ d₀ StaticGridDijkState.init
        (unitDiskDijkInv_init P r s) (by simp)
    have hrun : (staticGridDijkSpec P r).runClient StaticGridDijkState.init
        ((gridDijkLoop P r n Finset.univ d₀).bind fun d_final =>
          .pure (decide (d_final t ≤ (w : ℝ≥0∞)))) =
        (decide ((staticGridDijkSpec P r).clientResult StaticGridDijkState.init
            (gridDijkLoop P r n Finset.univ d₀) t ≤ (w : ℝ≥0∞)),
          (staticGridDijkSpec P r).clientState StaticGridDijkState.init
            (gridDijkLoop P r n Finset.univ d₀),
          (staticGridDijkSpec P r).clientHistory StaticGridDijkState.init
            (gridDijkLoop P r n Finset.univ d₀)) := by
      simp only [StateTransitionSpec.runClient_bind, StateTransitionSpec.clientResult,
        StateTransitionSpec.clientState, StateTransitionSpec.clientHistory,
        StateTransitionSpec.runClient, List.append_nil]
    refine ⟨?_, ?_⟩
    · rw [StateTransitionSpec.clientResult, hrun]
      dsimp only
      rw [decide_eq_true_eq, hres t]
    · rw [StateTransitionSpec.clientHistory, hrun]
      dsimp only
      exact hwt.trans (cell_charging_sum_le P (r / Real.sqrt 2) _)
  · by_cases hr0 : r = 0
    · subst hr0
      simp only [unitDiskGridDijkstra, lt_irrefl, ↓reduceIte, StateTransitionSpec.clientResult,
        StateTransitionSpec.clientHistory, StateTransitionSpec.runClient, decide_eq_true_eq,
        List.map_nil, List.sum_nil, Nat.zero_le, and_true]
      constructor
      · intro hPst
        by_cases hst : s = t
        · subst hst; rw [optDist_self]; exact zero_le
        · have hadj : (unitDiskGraph P 0).Adj s t :=
            (unitDiskGraph_adj_iff P 0 s t).mpr ⟨hst, by simp [hPst]⟩
          have h1 := optDist_le_walkWeight (pointWeightNN P) (SimpleGraph.Walk.cons hadj .nil)
          refine h1.trans ?_
          rw [walkWeight_cons, walkWeight_nil, add_zero, ENNReal.coe_le_coe,
            ← NNReal.coe_le_coe, coe_pointWeightNN, hPst, dist_self]
          exact w.coe_nonneg
      · intro hle
        have hreach : (unitDiskGraph P 0).Reachable s t :=
          (optDist_ne_top_iff_reachable _ _ _ _).mp (ne_top_of_le_ne_top ENNReal.coe_ne_top hle)
        obtain ⟨p⟩ := hreach
        have hwalk_eq : ∀ {a b : Fin n} (q : (unitDiskGraph P 0).Walk a b), P a = P b := by
          intro a b q
          induction q with
          | nil => rfl
          | @cons x y z hxy _ ih =>
            have hd : dist (P x) (P y) ≤ 0 := ((unitDiskGraph_adj_iff P 0 x y).mp hxy).2
            exact (dist_eq_zero.mp (le_antisymm hd dist_nonneg)).trans ih
        exact hwalk_eq p
    · have hr_neg : r < 0 := lt_of_le_of_ne (not_lt.mp hr) hr0
      simp only [unitDiskGridDijkstra, hr, hr0, ↓reduceIte, StateTransitionSpec.clientResult,
        StateTransitionSpec.clientHistory, StateTransitionSpec.runClient, decide_eq_true_eq,
        List.map_nil, List.sum_nil, Nat.zero_le, and_true]
      constructor
      · rintro rfl; rw [optDist_self]; exact zero_le
      · intro hle
        have hreach : (unitDiskGraph P r).Reachable s t :=
          (optDist_ne_top_iff_reachable _ _ _ _).mp (ne_top_of_le_ne_top ENNReal.coe_ne_top hle)
        obtain ⟨p⟩ := hreach
        cases p with
        | nil => rfl
        | @cons _ v _ hadj _ =>
          have hd : dist (P s) (P v) ≤ r := ((unitDiskGraph_adj_iff P r s v).mp hadj).2
          linarith [dist_nonneg (x := P s) (y := P v)]

/-- **Theorem 7** (`thm:dec`, `main.tex:1215-1218`, Section 5.2): Given `P : Fin n → Point2D`,
`s`, `t`, `w`, and `r`, `unitDiskGridDijkstra P r s t w` determines whether the weighted shortest
path from `s` to `t` in the unit disk graph `G_r` has length at most `w` in `O(n log^2 n)` time
under standard `O(log n)` heap, `O(|S| log n)` / `O(log n)` static additively-weighted Voronoi,
and `O(|S| log^2 n)` / `O(log^2 n)` balanced-tree `Q` operation charges. -/
theorem dec (C : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ => (f n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) * (Nat.log 2 n : ℝ) ^ 2) ∧
      ∀ (n : ℕ) (P : Fin n → Point2D) (r : ℝ) (s t : Fin n) (w : ℝ≥0)
        (charge : StaticGridDijkState n → StaticGridDijkOp n → ℕ),
        (∀ st U d, charge st (.extractMin U d) ≤ C * (Nat.log 2 n + 1)) →
        (∀ st S d, charge st (.buildAW S d) ≤ C * S.card * (Nat.log 2 n + 1)) →
        (∀ st p, charge st (.queryAW p) ≤ C * (Nat.log 2 n + 1)) →
        (∀ st S d, charge st (.buildQ S d) ≤ C * S.card * (Nat.log 2 n + 1) ^ 2) →
        (∀ st p, charge st (.queryQ p) ≤ C * (Nat.log 2 n + 1) ^ 2) →
        (staticGridDijkSpec P r).CostHoare charge (· = StaticGridDijkState.init)
          (unitDiskGridDijkstra P r s t w)
          (fun b _ => b = true ↔
            optDist (unitDiskGraph P r) (pointWeightNN P) s t ≤ (w : ℝ≥0∞))
          (fun _ => f n) := by
  let f : ℕ → ℕ := fun n => 53 * n * (C * (Nat.log 2 n + 1) ^ 2)
  refine ⟨f, ?_, ?_, fun n P r s t w charge hext hbuildAW hqueryAW hbuildQ hqueryQ => ?_⟩
  · intro a b hab
    have hlog : (Nat.log 2 a + 1) ^ 2 ≤ (Nat.log 2 b + 1) ^ 2 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right hab) 1) 2
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 53 hab) (Nat.mul_le_mul_left C hlog)
  · refine IsBigO.of_bound (212 * (C : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have hL2 : (Nat.log 2 n + 1) ^ 2 ≤ 4 * (Nat.log 2 n) ^ 2 := by nlinarith
    have hnat : f n ≤ 212 * C * (n * (Nat.log 2 n) ^ 2) := by
      simp only [f]
      calc 53 * n * (C * (Nat.log 2 n + 1) ^ 2)
          ≤ 53 * n * (C * (4 * (Nat.log 2 n) ^ 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C hL2)
        _ = 212 * C * (n * (Nat.log 2 n) ^ 2) := by ring
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast hnat
  · rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
    obtain ⟨hres, hwt⟩ := unitDiskGridDijkstra_spec P r s t w
    refine ⟨fun st hst => ?_, fun st hst => ?_⟩
    · subst hst
      exact ⟨(staticGridDijkSpec P r).validHistory_of_forall_valid (fun _ _ => trivial) _ _, hres⟩
    · subst hst
      let L := Nat.log 2 n + 1
      have hL_le : L ≤ L ^ 2 := by
        have hpos : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
        nlinarith
      let wOp : StaticGridDijkOp n → ℕ := fun o => o.weight * (C * L ^ 2)
      have hch : ∀ st',
          ∀ o ∈ (staticGridDijkSpec P r).clientHistory StaticGridDijkState.init
            (unitDiskGridDijkstra P r s t w), charge st' o ≤ wOp o := by
        intro st' o _
        cases o with
        | extractMin U d =>
          simp only [wOp, StaticGridDijkOp.weight, one_mul]
          exact (hext st' U d).trans (Nat.mul_le_mul_left C hL_le)
        | buildAW S d =>
          simp only [wOp, StaticGridDijkOp.weight]
          calc charge st' (.buildAW S d)
              ≤ C * S.card * L := hbuildAW st' S d
            _ ≤ C * S.card * L ^ 2 := Nat.mul_le_mul_left _ hL_le
            _ = S.card * (C * L ^ 2) := by ring
        | queryAW p =>
          simp only [wOp, StaticGridDijkOp.weight, one_mul]
          exact (hqueryAW st' p).trans (Nat.mul_le_mul_left C hL_le)
        | buildQ S d =>
          simp only [wOp, StaticGridDijkOp.weight]
          calc charge st' (.buildQ S d)
              ≤ C * S.card * L ^ 2 := hbuildQ st' S d
            _ = S.card * (C * L ^ 2) := by ring
        | queryQ p =>
          simp only [wOp, StaticGridDijkOp.weight, one_mul]
          exact hqueryQ st' p
      have htc := (staticGridDijkSpec P r).totalCost_le_sum_map
        (s := StaticGridDijkState.init) charge wOp hch
      have hmap : (((staticGridDijkSpec P r).clientHistory StaticGridDijkState.init
            (unitDiskGridDijkstra P r s t w)).map wOp).sum =
          (((staticGridDijkSpec P r).clientHistory StaticGridDijkState.init
            (unitDiskGridDijkstra P r s t w)).map StaticGridDijkOp.weight).sum * (C * L ^ 2) := by
        induction ((staticGridDijkSpec P r).clientHistory StaticGridDijkState.init
            (unitDiskGridDijkstra P r s t w)) with
        | nil => simp
        | cons o os ih =>
          simp only [List.map_cons, List.sum_cons, ih, wOp]
          ring
      rw [hmap] at htc
      exact htc.trans (Nat.mul_le_mul_right _ hwt)

end Papers.arxiv_2307_14663
