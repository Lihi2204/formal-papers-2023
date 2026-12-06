module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dani Dorfman, Haim Kaplan, Robert E.
   Tarjan, Uri Zwick, "Optimal energetic paths for electric cars", arXiv:2305.19015,
   https://arxiv.org/abs/2305.19015. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BellmanFord.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2305_19015.BellmanFord
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energetic Dijkstra's Algorithm (`e-Dijkstra`, Section 4)

This file formalizes Section 4 of *Optimal energetic paths for electric cars*
(`arXiv:2305.19015`, `main.tex:358-406`):

* Valid potential functions (`IsValidPotential`) and their equivalence with the absence of
  negative cycles, proved constructively by running upstream
  `Cslib.Algorithms.Lean.BellmanFord.bellmanFord` on the super-source graph `Option V`
  (`computePotential`, `exists_isValidPotential_iff_hasNoNegativeCycles`).
* The `A*`-style energetic Dijkstra algorithm `eDijkstra`, following the Section 4 prose
  specification (`main.tex:366-370`) — see `README.md` regarding the variable-name typos in
  Figure 2 (`main.tex:327, 333, 339-340`).
* **Lemma 4.1** (`eDijkstra_key_invariant`): monotonicity of heap keys
  `d(u) + p(u)` across deleted vs. undeleted vertices, and the consequence that every vertex
  is inserted into and deleted from the heap at most once.
* **Theorem 4.2** (`eDijkstra_correct`, `eDijkstra_isBigO_linearithmic`):
  correctness, minimum energetic path tree construction, exact operation counts (`≤ n`
  insertions, `≤ n` delete-mins, `≤ m` decrease-keys, `≤ m` arc scans), Fibonacci-heap
  `O(m + n log n)` asymptotic bound, and the non-negative arc-cost special case `p = 0`.
* **Corollary 4.3** (`allPairsEnergeticPaths_correct`, `allPairsEnergeticPaths_isBigO`):
  all-pairs minimum energetic paths in `O(mn + n^2 log n)` time by computing one valid
  potential via standard Bellman–Ford and running `eDijkstra` from every source.
-/

public section

namespace Papers.arxiv_2305_19015

universe u

/-! ### Valid potentials and standard Bellman–Ford preprocessing -/

/-- Along any walk `q : G.Walk u v`, a valid potential satisfies `p(u) - p(v) ≤ walkWeight q`. -/
theorem validPotential_le_walkWeight {V : Type u} {G : WeightedDigraph V} {p : V → ℝ}
    (hp : IsValidPotential G p) {u v : V} (q : G.Walk u v) :
    p u - p v ≤ G.walkWeight q := by
  induction q using WeightedDigraph.Walk.induction with
  | nil => simp
  | @snoc a b q' hadj ih =>
    rw [WeightedDigraph.walkWeight_snoc]
    have hstep := (isValidPotential_iff.mp hp) a b hadj
    linarith

/-- If `G` admits a valid potential function, then `G` contains no negative cycles
(`main.tex:362`). -/
theorem hasNoNegativeCycles_of_isValidPotential {V : Type u} {G : WeightedDigraph V} {p : V → ℝ}
    (hp : IsValidPotential G p) : HasNoNegativeCycles G := by
  rw [hasNoNegativeCycles_iff]
  intro v c
  have h := validPotential_le_walkWeight hp c
  linarith

/-- If every arc of `G` has non-negative cost, then the zero function `p ≡ 0` is a valid
potential (`main.tex:360`). -/
theorem isValidPotential_zero_of_nonneg {V : Type u} {G : WeightedDigraph V}
    (hnn : ∀ u v : V, G.Adj u v → 0 ≤ G.cost u v) :
    IsValidPotential G (fun _ ↦ 0) := by
  rw [isValidPotential_iff]
  intro u v hadj
  simpa using hnn u v hadj

/-- Adjacency-list representation on `Option V` adding a super-source `none` with zero-cost
arcs to every `some v` (`v ∈ vs`), used to compute a valid potential via standard
Bellman–Ford (`main.tex:397`). -/
@[nolint defsWithUnderscore]
def potentialAdj {V : Type u} (G : WeightedDigraph V) (A : OutAdjList G) (vs : List V) :
    Option V → List (Option V × ℝ)
  | none => vs.map fun v ↦ (some v, (0 : ℝ))
  | some u => (A.neighbors u).map fun v ↦ (some v, G.cost u v)

/-- Vertex list for the super-source graph `Option V`. -/
@[nolint defsWithUnderscore]
def potentialVerts {V : Type u} (vs : List V) : List (Option V) :=
  none :: vs.map some

/-- Compute a valid potential `p(v) = -δ(s*, v)` by running upstream standard Bellman–Ford
(`Cslib.Algorithms.Lean.BellmanFord.bellmanFord`) from the super-source `none`
(`main.tex:397`). Returns `none` iff `G` has a negative cycle. -/
@[nolint defsWithUnderscore]
noncomputable def computePotential {V : Type u} [DecidableEq V] (G : WeightedDigraph V)
    (A : OutAdjList G) (vs : List V) : Option (V → ℝ) :=
  (Cslib.Algorithms.Lean.BellmanFord.bellmanFord
      (potentialAdj G A vs) (potentialVerts vs) none).map fun d v ↦
    -((d (some v)).untopD 0)

private theorem mem_potentialVerts {V : Type u} {vs : List V} (hvs : ∀ v, v ∈ vs)
    (x : Option V) : x ∈ potentialVerts vs := by
  cases x with
  | none => exact List.mem_cons_self
  | some v => exact List.mem_cons_of_mem none (List.mem_map.mpr ⟨v, hvs v, rfl⟩)

private theorem not_mem_potentialAdj_none {V : Type u} {G : WeightedDigraph V}
    {A : OutAdjList G} {vs : List V} (x : Option V) (w : ℝ) :
    (none, w) ∉ potentialAdj G A vs x := by
  cases x with
  | none => simp [potentialAdj]
  | some u => simp [potentialAdj]

private theorem potentialWalk_none_eq_nil {V : Type u} {G : WeightedDigraph V}
    {A : OutAdjList G} {vs : List V}
    (c : Cslib.Algorithms.Lean.BellmanFord.Walk (potentialAdj G A vs) none none) :
    Cslib.Algorithms.Lean.BellmanFord.walkWeight c = 0 := by
  cases c with
  | nil => exact Cslib.Algorithms.Lean.BellmanFord.walkWeight_nil
  | cons _ e => exact absurd e.2 (not_mem_potentialAdj_none _ _)

private theorem potentialWalk_to_walk {V : Type u} {G : WeightedDigraph V}
    {A : OutAdjList G} {vs : List V} {u : V} {x : Option V}
    (p : Cslib.Algorithms.Lean.BellmanFord.Walk (potentialAdj G A vs) (some u) x) :
    ∃ (v : V) (_ : x = some v) (q : G.Walk u v),
      G.walkWeight q = Cslib.Algorithms.Lean.BellmanFord.walkWeight p := by
  induction p using Cslib.Algorithms.Lean.BellmanFord.Walk.induction with
  | nil =>
    exact ⟨u, rfl, WeightedDigraph.Walk.nil, by
      rw [WeightedDigraph.walkWeight_nil, Cslib.Algorithms.Lean.BellmanFord.walkWeight_nil]⟩
  | @snoc y z w p' hmem ih =>
    obtain ⟨b, rfl, q, hq⟩ := ih
    simp only [potentialAdj, List.mem_map, Prod.mk.injEq] at hmem
    obtain ⟨c, hc_mem, rfl, rfl⟩ := hmem
    have hadj : G.Adj b c := (A.mem_iff b c).mp hc_mem
    refine ⟨c, rfl, q.snoc hadj, ?_⟩
    rw [WeightedDigraph.walkWeight_snoc, Cslib.Algorithms.Lean.BellmanFord.walkWeight_snoc, hq]

private theorem walk_to_potentialWalk {V : Type u} {G : WeightedDigraph V}
    {A : OutAdjList G} {vs : List V} {u v : V} (q : G.Walk u v) :
    ∃ p : Cslib.Algorithms.Lean.BellmanFord.Walk (potentialAdj G A vs) (some u) (some v),
      Cslib.Algorithms.Lean.BellmanFord.walkWeight p = G.walkWeight q := by
  induction q using WeightedDigraph.Walk.induction with
  | nil =>
    exact ⟨Quiver.Path.nil, by
      rw [Cslib.Algorithms.Lean.BellmanFord.walkWeight_nil, WeightedDigraph.walkWeight_nil]⟩
  | @snoc a b q' hadj ih =>
    obtain ⟨p', hp'⟩ := ih
    have hmem : (some b, G.cost a b) ∈ potentialAdj G A vs (some a) :=
      List.mem_map.mpr ⟨b, (A.mem_iff a b).mpr hadj, rfl⟩
    refine ⟨Cslib.Algorithms.Lean.BellmanFord.Walk.snoc p' hmem, ?_⟩
    rw [Cslib.Algorithms.Lean.BellmanFord.walkWeight_snoc, WeightedDigraph.walkWeight_snoc, hp']

private theorem negCycleReachable_potentialAdj_iff {V : Type u} {G : WeightedDigraph V}
    {A : OutAdjList G} {vs : List V} (hvs : ∀ v, v ∈ vs) :
    Cslib.Algorithms.Lean.BellmanFord.NegCycleReachable (potentialAdj G A vs) none ↔
      ¬ HasNoNegativeCycles G := by
  constructor
  · rintro ⟨x, _, c, hc⟩ hno
    cases x with
    | none =>
      rw [potentialWalk_none_eq_nil c] at hc
      exact lt_irrefl 0 hc
    | some v =>
      obtain ⟨v', hv', q, hq⟩ := potentialWalk_to_walk c
      cases hv'
      have hge := (hasNoNegativeCycles_iff.mp hno) v q
      linarith
  · intro hneg
    rw [hasNoNegativeCycles_iff] at hneg
    push Not at hneg
    obtain ⟨v, c, hc⟩ := hneg
    have hreach_edge : (some v, (0 : ℝ)) ∈ potentialAdj G A vs none :=
      List.mem_map.mpr ⟨v, hvs v, rfl⟩
    let p_reach :
        Cslib.Algorithms.Lean.BellmanFord.Walk (potentialAdj G A vs) none (some v) :=
      Cslib.Algorithms.Lean.BellmanFord.Walk.snoc Quiver.Path.nil hreach_edge
    obtain ⟨pc, hpc⟩ := walk_to_potentialWalk (A := A) (vs := vs) c
    exact ⟨some v, ⟨p_reach⟩, pc, by linarith⟩

/-- `computePotential` fails iff `G` contains a negative cycle. -/
theorem computePotential_eq_none_iff {V : Type u} [DecidableEq V] {G : WeightedDigraph V}
    (A : OutAdjList G) {vs : List V} (hvs : ∀ v, v ∈ vs) :
    computePotential G A vs = none ↔ ¬ HasNoNegativeCycles G := by
  unfold computePotential
  rw [Option.map_eq_none_iff,
    Cslib.Algorithms.Lean.BellmanFord.bellmanFord_eq_none_iff (mem_potentialVerts hvs),
    negCycleReachable_potentialAdj_iff (A := A) hvs]

/-- Whenever `computePotential` returns `some p`, `p` is a valid potential for `G`
(`main.tex:397`). -/
theorem isValidPotential_of_computePotential_eq_some {V : Type u} [DecidableEq V]
    {G : WeightedDigraph V} (A : OutAdjList G) {vs : List V} (hvs : ∀ v, v ∈ vs)
    {p : V → ℝ} (hp : computePotential G A vs = some p) :
    IsValidPotential G p := by
  unfold computePotential at hp
  rw [Option.map_eq_some_iff] at hp
  obtain ⟨d, hd_bf, rfl⟩ := hp
  have hnot_neg : ¬ Cslib.Algorithms.Lean.BellmanFord.NegCycleReachable
      (potentialAdj G A vs) none := by
    rw [← Cslib.Algorithms.Lean.BellmanFord.bellmanFord_eq_none_iff (mem_potentialVerts hvs),
      hd_bf]
    simp
  have hd_eq : d = Cslib.Algorithms.Lean.BellmanFord.distances
      (potentialAdj G A vs) (potentialVerts vs) none := by
    have hsome := Cslib.Algorithms.Lean.BellmanFord.bellmanFord_eq_some
      (mem_potentialVerts hvs) hnot_neg
    rw [hd_bf] at hsome
    exact Option.some.inj hsome
  have hchk := Cslib.Algorithms.Lean.BellmanFord.check_distances
    (mem_potentialVerts hvs) hnot_neg
  rw [← hd_eq, Cslib.Algorithms.Lean.BellmanFord.check_iff] at hchk
  have hfin : ∀ v : V, d (some v) ≠ ⊤ := by
    intro v
    have h0 : d none ≤ (0 : WithTop ℝ) := by
      rw [hd_eq]
      exact Cslib.Algorithms.Lean.BellmanFord.distances_self_le
    have hmem : (some v, (0 : ℝ)) ∈ potentialAdj G A vs none :=
      List.mem_map.mpr ⟨v, hvs v, rfl⟩
    have hle := hchk none (mem_potentialVerts hvs none) (some v) 0 hmem
    have hle0 : d (some v) ≤ (0 : WithTop ℝ) := by
      calc d (some v) ≤ d none + ((0 : ℝ) : WithTop ℝ) := hle
        _ ≤ (0 : WithTop ℝ) + (0 : WithTop ℝ) := add_le_add h0 le_rfl
        _ = (0 : WithTop ℝ) := by simp
    exact ne_top_of_le_ne_top (WithTop.coe_ne_top) hle0
  rw [isValidPotential_iff]
  intro u v hadj
  obtain ⟨du, hdu⟩ := WithTop.ne_top_iff_exists.mp (hfin u)
  obtain ⟨dv, hdv⟩ := WithTop.ne_top_iff_exists.mp (hfin v)
  have hmem : (some v, G.cost u v) ∈ potentialAdj G A vs (some u) :=
    List.mem_map.mpr ⟨v, (A.mem_iff u v).mpr hadj, rfl⟩
  have hle := hchk (some u) (mem_potentialVerts hvs (some u)) (some v) (G.cost u v) hmem
  rw [← hdu, ← hdv, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
  have huntop_u : (d (some u)).untopD 0 = du := by rw [← hdu]; rfl
  have huntop_v : (d (some v)).untopD 0 = dv := by rw [← hdv]; rfl
  rw [huntop_u, huntop_v]
  linarith

/-- If `G` has no negative cycles, `computePotential` returns `some p` for a valid potential `p`. -/
theorem computePotential_spec {V : Type u} [DecidableEq V] {G : WeightedDigraph V}
    (A : OutAdjList G) {vs : List V} (hvs : ∀ v, v ∈ vs) (hno : HasNoNegativeCycles G) :
    ∃ p : V → ℝ, computePotential G A vs = some p ∧ IsValidPotential G p := by
  cases h : computePotential G A vs with
  | none =>
    exact absurd hno ((computePotential_eq_none_iff A hvs).mp h)
  | some p =>
    exact ⟨p, rfl, isValidPotential_of_computePotential_eq_some A hvs h⟩

/-- A finite weighted digraph admits a valid potential function if and only if it contains no
negative cycles (`main.tex:362`). -/
theorem exists_isValidPotential_iff_hasNoNegativeCycles {V : Type u} [Finite V]
    {G : WeightedDigraph V} :
    (∃ p : V → ℝ, IsValidPotential G p) ↔ HasNoNegativeCycles G := by
  constructor
  · rintro ⟨p, hp⟩
    exact hasNoNegativeCycles_of_isValidPotential hp
  · intro hno
    classical
    have : Fintype V := Fintype.ofFinite V
    let A := canonicalOutAdj G
    let vs := (Finset.univ : Finset V).toList
    have hvs : ∀ v : V, v ∈ vs := fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v)
    obtain ⟨p, _, hp⟩ := computePotential_spec A hvs hno
    exact ⟨p, hp⟩

/-! ### The `e-Dijkstra` algorithm (`main.tex:366-370`) -/

/-- Heap key `d(v) + p(v)` of vertex `v` in `e-Dijkstra` (`main.tex:366`). -/
@[nolint defsWithUnderscore]
def eDijkKey {V : Type u} (dist : V → WithTop ℝ) (p : V → ℝ) (v : V) : WithTop ℝ :=
  dist v + (p v : WithTop ℝ)

private theorem eDijkKey_strictMono {a b : WithTop ℝ} (hab : a < b) (r : ℝ) :
    a + (r : WithTop ℝ) < b + (r : WithTop ℝ) := by
  cases a with
  | top => exact absurd hab (not_lt_of_ge le_top)
  | coe x =>
    cases b with
    | top =>
      rw [WithTop.top_add, ← WithTop.coe_add]
      exact WithTop.coe_lt_top _
    | coe y =>
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
      linarith [WithTop.coe_lt_coe.mp hab]

private theorem eDijkKey_relax_le {V : Type u} {G : WeightedDigraph V} {p : V → ℝ}
    (hp : IsValidPotential G p) (B : ℝ) (dist : V → WithTop ℝ) {u v : V} (hadj : G.Adj u v) :
    eDijkKey dist p u ≤ eAdd B (dist u) (WithTop.some (G.cost u v)) + (p v : WithTop ℝ) := by
  unfold eDijkKey
  cases hu : dist u with
  | top =>
    simp [eAdd_top_left]
  | coe x =>
    have hadd : (x : WithTop ℝ) + (G.cost u v : WithTop ℝ) ≤
        eAdd B (WithTop.some x) (WithTop.some (G.cost u v)) :=
      add_le_eAdd B (WithTop.some x) (WithTop.some (G.cost u v))
    have hpot := (isValidPotential_iff.mp hp) u v hadj
    have h1 : (x : WithTop ℝ) + (p u : WithTop ℝ) ≤
        ((x : WithTop ℝ) + (G.cost u v : WithTop ℝ)) + (p v : WithTop ℝ) := by
      rw [← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
      linarith
    exact h1.trans (add_le_add hadd le_rfl)

/-- Execution state of `e-Dijkstra` (`main.tex:366-370`), recording tentative costs `dist`,
predecessor pointers `pred`, active heap membership `heap`, deleted vertices `deleted`,
per-vertex insert/delete counts (for Lemma 4.1), and total operation counts (for Theorem 4.2). -/
structure EDijkState (V : Type u) where
  /-- Tentative energetic costs `d(v)`. -/
  dist : V → WithTop ℝ
  /-- Predecessor pointers `π(v)`. -/
  pred : V → Option V
  /-- Active vertices currently in the min-heap `H`. -/
  heap : Finset V
  /-- Vertices already deleted from the min-heap `H`. -/
  deleted : Finset V
  /-- Number of times each vertex has been inserted into `H`. -/
  insertCount : V → ℕ
  /-- Number of times each vertex has been deleted from `H`. -/
  deleteCount : V → ℕ
  /-- Total `insert` operations performed on `H`. -/
  inserts : ℕ
  /-- Total `delete-min` operations performed on `H`. -/
  deleteMins : ℕ
  /-- Total `decrease-key` operations performed on `H`. -/
  decreaseKeys : ℕ
  /-- Total outgoing arc inspections performed. -/
  arcScans : ℕ

attribute [nolint defsWithUnderscore] EDijkState.dist EDijkState.pred EDijkState.heap
  EDijkState.deleted EDijkState.insertCount EDijkState.deleteCount EDijkState.inserts
  EDijkState.deleteMins EDijkState.decreaseKeys EDijkState.arcScans

/-- Initial state of `e-Dijkstra` from source `s`: `d(s) = 0`, `d(v) = ∞` for `v ≠ s`,
`π ≡ null`, and `H = {s}` (`main.tex:366`). -/
@[nolint defsWithUnderscore]
def eDijkInit {V : Type u} [DecidableEq V] (s : V) : EDijkState V where
  dist := Function.update (fun _ ↦ ⊤) s (0 : ℝ)
  pred := fun _ ↦ none
  heap := {s}
  deleted := ∅
  insertCount := Function.update (fun _ ↦ 0) s 1
  deleteCount := fun _ ↦ 0
  inserts := 1
  deleteMins := 0
  decreaseKeys := 0
  arcScans := 0

/-- Select a vertex of minimum heap key `d(u) + p(u)` from a nonempty heap `H`. -/
@[nolint defsWithUnderscore]
noncomputable def eDijkMinVertex {V : Type u} (p : V → ℝ) (st : EDijkState V)
    (hne : st.heap.Nonempty) : V :=
  Classical.choose (Finset.exists_min_image st.heap (eDijkKey st.dist p) hne)

private theorem eDijkMinVertex_mem {V : Type u} (p : V → ℝ) (st : EDijkState V)
    (hne : st.heap.Nonempty) : eDijkMinVertex p st hne ∈ st.heap :=
  (Classical.choose_spec (Finset.exists_min_image st.heap (eDijkKey st.dist p) hne)).1

private theorem eDijkMinVertex_le {V : Type u} (p : V → ℝ) (st : EDijkState V)
    (hne : st.heap.Nonempty) {v : V} (hv : v ∈ st.heap) :
    eDijkKey st.dist p (eDijkMinVertex p st hne) ≤ eDijkKey st.dist p v :=
  (Classical.choose_spec (Finset.exists_min_image st.heap (eDijkKey st.dist p) hne)).2 v hv

/-- Relax outgoing arc `u → v` during a scan of `u` in `e-Dijkstra` (`main.tex:369`). -/
@[nolint defsWithUnderscore]
noncomputable def eDijkRelaxArc {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ)
    (u v : V) (st : EDijkState V) : EDijkState V :=
  let cand := eAdd B (st.dist u) (WithTop.some (G.cost u v))
  if cand < st.dist v then
    { dist := Function.update st.dist v cand
      pred := Function.update st.pred v (some u)
      heap := insert v st.heap
      deleted := st.deleted
      insertCount :=
        if v ∈ st.heap then st.insertCount
        else Function.update st.insertCount v (st.insertCount v + 1)
      deleteCount := st.deleteCount
      inserts := if v ∈ st.heap then st.inserts else st.inserts + 1
      deleteMins := st.deleteMins
      decreaseKeys := if v ∈ st.heap then st.decreaseKeys + 1 else st.decreaseKeys
      arcScans := st.arcScans + 1 }
  else
    { st with arcScans := st.arcScans + 1 }

/-- Scan a list of outgoing neighbors `nbrs` of vertex `u` in `e-Dijkstra`. -/
@[nolint defsWithUnderscore]
noncomputable def eDijkScanList {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ)
    (u : V) (nbrs : List V) (st : EDijkState V) : EDijkState V :=
  nbrs.foldl (fun acc v ↦ eDijkRelaxArc G B u v acc) st

/-- Execute one scan step of `e-Dijkstra` (`main.tex:369`): if `H` is empty, return `st`;
otherwise delete a minimum-key vertex `u ∈ H` and relax all outgoing arcs `uv`. -/
@[nolint defsWithUnderscore]
noncomputable def eDijkStep {V : Type u} [DecidableEq V] {G : WeightedDigraph V} (B : ℝ)
    (p : V → ℝ) (A : OutAdjList G) (st : EDijkState V) : EDijkState V :=
  if hne : st.heap.Nonempty then
    let u := eDijkMinVertex p st hne
    let st₀ : EDijkState V :=
      { st with
        heap := st.heap.erase u
        deleted := insert u st.deleted
        deleteCount := Function.update st.deleteCount u (st.deleteCount u + 1)
        deleteMins := st.deleteMins + 1 }
    eDijkScanList G B u (A.neighbors u) st₀
  else
    st

/-- Run `k` scan steps of `e-Dijkstra` from source `s`. -/
@[nolint defsWithUnderscore]
noncomputable def eDijkRun {V : Type u} [DecidableEq V] {G : WeightedDigraph V} (B : ℝ)
    (p : V → ℝ) (A : OutAdjList G) (s : V) (k : ℕ) : EDijkState V :=
  (eDijkStep B p A)^[k] (eDijkInit s)

/-- The complete `e-Dijkstra` algorithm on a finite graph: run `n = |V|` scan steps from
source `s` (proven below to terminate with `heap = ∅` whenever `p` is a valid potential). -/
@[nolint defsWithUnderscore]
noncomputable def eDijkstra {V : Type u} [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    (B : ℝ) (p : V → ℝ) (A : OutAdjList G) (s : V) : EDijkState V :=
  eDijkRun B p A s (Fintype.card V)

/-! ### Invariants, Lemma 4.1, and Theorem 4.2 -/

/-- State invariant maintained between iterations of `e-Dijkstra`. -/
private structure EDijkInv {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ)
    (p : V → ℝ) (A : OutAdjList G) (s : V) (st : EDijkState V) : Prop where
  disjoint : Disjoint st.heap st.deleted
  unseen_top : ∀ v, v ∉ st.heap → v ∉ st.deleted → st.dist v = ⊤
  key_le : ∀ u ∈ st.deleted, ∀ v ∉ st.deleted, eDijkKey st.dist p u ≤ eDijkKey st.dist p v
  sound : ∀ v : V, st.dist v < ⊤ → ∃ q : G.Walk s v, pathEnergeticCost G B q = st.dist v
  predInv : PredInv G B s st.dist st.pred
  relaxed : ∀ u ∈ st.deleted, ∀ v, G.Adj u v →
    st.dist v ≤ eAdd B (st.dist u) (WithTop.some (G.cost u v))
  insertCount_eq : ∀ v, st.insertCount v = if v ∈ st.heap ∨ v ∈ st.deleted then 1 else 0
  deleteCount_eq : ∀ v, st.deleteCount v = if v ∈ st.deleted then 1 else 0
  inserts_eq : st.inserts = st.heap.card + st.deleted.card
  deleteMins_eq : st.deleteMins = st.deleted.card
  decreaseKeys_le : st.decreaseKeys ≤ st.arcScans
  arcScans_eq : st.arcScans = ∑ u ∈ st.deleted, (A.neighbors u).length

/-- State invariant maintained while scanning the remaining outgoing neighbors `rem` of the
most recently deleted vertex `u`. -/
private structure EDijkScanInv {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ)
    (p : V → ℝ) (A : OutAdjList G) (s u : V) (rem : List V) (st : EDijkState V) : Prop where
  u_mem : u ∈ st.deleted
  key_max : ∀ a ∈ st.deleted, eDijkKey st.dist p a ≤ eDijkKey st.dist p u
  disjoint : Disjoint st.heap st.deleted
  unseen_top : ∀ v, v ∉ st.heap → v ∉ st.deleted → st.dist v = ⊤
  key_le : ∀ a ∈ st.deleted, ∀ b ∉ st.deleted, eDijkKey st.dist p a ≤ eDijkKey st.dist p b
  sound : ∀ v : V, st.dist v < ⊤ → ∃ q : G.Walk s v, pathEnergeticCost G B q = st.dist v
  predInv : PredInv G B s st.dist st.pred
  relaxed_other : ∀ a ∈ st.deleted, a ≠ u → ∀ b, G.Adj a b →
    st.dist b ≤ eAdd B (st.dist a) (WithTop.some (G.cost a b))
  relaxed_u : ∀ b, G.Adj u b → b ∉ rem →
    st.dist b ≤ eAdd B (st.dist u) (WithTop.some (G.cost u b))
  insertCount_eq : ∀ v, st.insertCount v = if v ∈ st.heap ∨ v ∈ st.deleted then 1 else 0
  deleteCount_eq : ∀ v, st.deleteCount v = if v ∈ st.deleted then 1 else 0
  inserts_eq : st.inserts = st.heap.card + st.deleted.card
  deleteMins_eq : st.deleteMins = st.deleted.card
  decreaseKeys_le : st.decreaseKeys ≤ st.arcScans
  arcScans_eq : st.arcScans + rem.length = ∑ a ∈ st.deleted, (A.neighbors a).length

private theorem eDijkInv_init {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ)
    (p : V → ℝ) (A : OutAdjList G) (s : V) :
    EDijkInv G B p A s (eDijkInit s) where
  disjoint := Finset.disjoint_empty_right _
  unseen_top v hv _ := by
    simp only [eDijkInit, Finset.mem_singleton] at hv ⊢
    simp [hv]
  key_le u hu := by simp [eDijkInit] at hu
  sound v hv := by
    dsimp only [eDijkInit] at hv ⊢
    by_cases hvs : v = s
    · subst hvs
      exact ⟨WeightedDigraph.Walk.nil, by rw [pathEnergeticCost_nil]; simp⟩
    · simp [hvs] at hv
  predInv := predInv_init G B s
  relaxed u hu := by simp [eDijkInit] at hu
  insertCount_eq v := by
    by_cases hvs : v = s <;> simp [eDijkInit, hvs]
  deleteCount_eq v := by simp [eDijkInit]
  inserts_eq := by simp [eDijkInit]
  deleteMins_eq := by simp [eDijkInit]
  decreaseKeys_le := le_rfl
  arcScans_eq := by simp [eDijkInit]

private theorem eDijkRelaxArc_scanInv {V : Type u} [DecidableEq V] {G : WeightedDigraph V}
    {B : ℝ} (hB : 0 ≤ B) {p : V → ℝ} (hp : IsValidPotential G p) (A : OutAdjList G)
    {s u v : V} (hadj : G.Adj u v) (rem : List V) {st : EDijkState V}
    (hinv : EDijkScanInv G B p A s u (v :: rem) st) :
    EDijkScanInv G B p A s u rem (eDijkRelaxArc G B u v st) := by
  have hneg : HasNoTraversableNegativeCycles G B :=
    (hasNoNegativeCycles_of_isValidPotential hp).hasNoTraversableNegativeCycles B
  unfold eDijkRelaxArc
  dsimp only
  set cand := eAdd B (st.dist u) (WithTop.some (G.cost u v))
  by_cases hlt : cand < st.dist v
  · -- Key step of Lemma 4.1 (`main.tex:379`): `v` cannot have already been deleted!
    have hkey_ge : eDijkKey st.dist p u ≤ cand + (p v : WithTop ℝ) :=
      eDijkKey_relax_le hp B st.dist hadj
    have hv_not_del : v ∉ st.deleted := by
      intro hv_del
      have hmax := hinv.key_max v hv_del
      have hstrict : cand + (p v : WithTop ℝ) < eDijkKey st.dist p v :=
        eDijkKey_strictMono hlt (p v)
      exact not_lt_of_ge hmax (lt_of_le_of_lt hkey_ge hstrict)
    have hvu : v ≠ u := fun h ↦ hv_not_del (h ▸ hinv.u_mem)
    simp only [hlt, ↓reduceIte]
    refine
      { u_mem := hinv.u_mem
        key_max := ?_
        disjoint := ?_
        unseen_top := ?_
        key_le := ?_
        sound := ?_
        predInv := hinv.predInv.relax hB hneg hadj hlt
        relaxed_other := ?_
        relaxed_u := ?_
        insertCount_eq := ?_
        deleteCount_eq := hinv.deleteCount_eq
        inserts_eq := ?_
        deleteMins_eq := hinv.deleteMins_eq
        decreaseKeys_le := ?_
        arcScans_eq := ?_ }
    · intro a ha
      have hav : a ≠ v := fun h ↦ hv_not_del (h ▸ ha)
      simpa only [eDijkKey, Function.update_of_ne hav, Function.update_of_ne hvu.symm] using
        hinv.key_max a ha
    · rw [Finset.disjoint_insert_left]
      exact ⟨hv_not_del, hinv.disjoint⟩
    · intro w hw_h hw_d
      dsimp only at hw_h hw_d ⊢
      have hwv : w ≠ v := fun h ↦ hw_h (h ▸ Finset.mem_insert_self v st.heap)
      have hw_h' : w ∉ st.heap := fun h ↦ hw_h (Finset.mem_insert_of_mem h)
      rw [Function.update_of_ne hwv]
      exact hinv.unseen_top w hw_h' hw_d
    · intro a ha b hb
      dsimp only at ha hb ⊢
      have hav : a ≠ v := fun h ↦ hv_not_del (h ▸ ha)
      rw [eDijkKey, Function.update_of_ne hav]
      by_cases hbv : b = v
      · subst hbv
        rw [eDijkKey, Function.update_self]
        exact (hinv.key_max a ha).trans hkey_ge
      · rw [eDijkKey, Function.update_of_ne hbv]
        exact hinv.key_le a ha b hb
    · intro w hw
      dsimp only at hw ⊢
      by_cases hwv : w = v
      · subst hwv
        rw [Function.update_self] at hw ⊢
        have hu_lt : st.dist u < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro hu_top
          simp [cand, hu_top, eAdd_top_left] at hw
        obtain ⟨q, hq⟩ := hinv.sound u hu_lt
        exact ⟨q.snoc hadj, by rw [pathEnergeticCost_cons G hB q hadj, hq]⟩
      · rw [Function.update_of_ne hwv] at hw ⊢
        exact hinv.sound w hw
    · intro a ha hau b hab
      dsimp only at ha ⊢
      have hav : a ≠ v := fun h ↦ hv_not_del (h ▸ ha)
      rw [Function.update_of_ne hav]
      have hle : Function.update st.dist v cand b ≤ st.dist b := by
        by_cases hbv : b = v
        · subst hbv; simp [hlt.le]
        · simp [hbv]
      exact hle.trans (hinv.relaxed_other a ha hau b hab)
    · intro b hub hb_rem
      dsimp only
      rw [Function.update_of_ne hvu.symm]
      by_cases hbv : b = v
      · subst hbv
        simp [cand]
      · rw [Function.update_of_ne hbv]
        exact hinv.relaxed_u b hub (fun h ↦ by
          rcases List.mem_cons.mp h with rfl | h'
          · exact hbv rfl
          · exact hb_rem h')
    · intro w
      dsimp only
      by_cases hv_mem : v ∈ st.heap
      · simp only [hv_mem, ↓reduceIte, Finset.insert_eq_of_mem hv_mem]
        exact hinv.insertCount_eq w
      · simp only [hv_mem, ↓reduceIte]
        by_cases hwv : w = v
        · subst hwv
          have h0 := hinv.insertCount_eq w
          simp only [hv_mem, hv_not_del, or_self, ↓reduceIte] at h0
          simp [h0]
        · rw [Function.update_of_ne hwv, hinv.insertCount_eq w]
          simp [Finset.mem_insert, hwv]
    · dsimp only
      by_cases hv_mem : v ∈ st.heap
      · simp only [hv_mem, ↓reduceIte, Finset.insert_eq_of_mem hv_mem]
        exact hinv.inserts_eq
      · simp only [hv_mem, ↓reduceIte, Finset.card_insert_of_notMem hv_mem]
        have := hinv.inserts_eq
        omega
    · dsimp only
      have := hinv.decreaseKeys_le
      split_ifs <;> omega
    · dsimp only
      have := hinv.arcScans_eq
      rw [List.length_cons] at this
      omega
  · simp only [hlt, ↓reduceIte]
    refine
      { u_mem := hinv.u_mem
        key_max := hinv.key_max
        disjoint := hinv.disjoint
        unseen_top := hinv.unseen_top
        key_le := hinv.key_le
        sound := hinv.sound
        predInv := hinv.predInv
        relaxed_other := hinv.relaxed_other
        relaxed_u := ?_
        insertCount_eq := hinv.insertCount_eq
        deleteCount_eq := hinv.deleteCount_eq
        inserts_eq := hinv.inserts_eq
        deleteMins_eq := hinv.deleteMins_eq
        decreaseKeys_le := by dsimp only; have := hinv.decreaseKeys_le; omega
        arcScans_eq := by
          dsimp only
          have := hinv.arcScans_eq
          rw [List.length_cons] at this
          omega }
    intro b hub hb_rem
    by_cases hbv : b = v
    · subst hbv
      exact not_lt.mp hlt
    · exact hinv.relaxed_u b hub (fun h ↦ by
        rcases List.mem_cons.mp h with rfl | h'
        · exact hbv rfl
        · exact hb_rem h')

private theorem eDijkScanList_inv {V : Type u} [DecidableEq V] {G : WeightedDigraph V}
    {B : ℝ} (hB : 0 ≤ B) {p : V → ℝ} (hp : IsValidPotential G p) (A : OutAdjList G)
    {s u : V} (nbrs : List V) (hnbrs : ∀ v ∈ nbrs, G.Adj u v) {st : EDijkState V}
    (hinv : EDijkScanInv G B p A s u nbrs st) :
    EDijkInv G B p A s (eDijkScanList G B u nbrs st) ∧
      (eDijkScanList G B u nbrs st).deleted = st.deleted := by
  unfold eDijkScanList
  induction nbrs generalizing st with
  | nil =>
    refine ⟨?_, rfl⟩
    exact
      { disjoint := hinv.disjoint
        unseen_top := hinv.unseen_top
        key_le := hinv.key_le
        sound := hinv.sound
        predInv := hinv.predInv
        relaxed := fun a ha b hab ↦ by
          by_cases hau : a = u
          · subst hau; exact hinv.relaxed_u b hab (by simp)
          · exact hinv.relaxed_other a ha hau b hab
        insertCount_eq := hinv.insertCount_eq
        deleteCount_eq := hinv.deleteCount_eq
        inserts_eq := hinv.inserts_eq
        deleteMins_eq := hinv.deleteMins_eq
        decreaseKeys_le := hinv.decreaseKeys_le
        arcScans_eq := by simpa using hinv.arcScans_eq }
  | cons v vs ih =>
    simp only [List.foldl_cons]
    have hstep := eDijkRelaxArc_scanInv hB hp A (hnbrs v List.mem_cons_self) vs hinv
    have hdel : (eDijkRelaxArc G B u v st).deleted = st.deleted := by
      unfold eDijkRelaxArc; dsimp only; split_ifs <;> rfl
    obtain ⟨h1, h2⟩ := ih (fun x hx ↦ hnbrs x (List.mem_cons_of_mem v hx)) hstep
    exact ⟨h1, h2.trans hdel⟩

private theorem eDijkStep_inv {V : Type u} [DecidableEq V] {G : WeightedDigraph V} {B : ℝ}
    (hB : 0 ≤ B) {p : V → ℝ} (hp : IsValidPotential G p) (A : OutAdjList G) {s : V}
    {st : EDijkState V} (hinv : EDijkInv G B p A s st) :
    EDijkInv G B p A s (eDijkStep B p A st) ∧
      (st.heap = ∅ → eDijkStep B p A st = st) ∧
      (st.heap.Nonempty → (eDijkStep B p A st).deleted.card = st.deleted.card + 1) := by
  by_cases hne : st.heap.Nonempty
  · set u := eDijkMinVertex p st hne
    have hu_heap : u ∈ st.heap := eDijkMinVertex_mem p st hne
    have hu_not_del : u ∉ st.deleted := Finset.disjoint_left.mp hinv.disjoint hu_heap
    set st₀ : EDijkState V :=
      { st with
        heap := st.heap.erase u
        deleted := insert u st.deleted
        deleteCount := Function.update st.deleteCount u (st.deleteCount u + 1)
        deleteMins := st.deleteMins + 1 }
    have hstep_eq : eDijkStep B p A st = eDijkScanList G B u (A.neighbors u) st₀ := by
      unfold eDijkStep
      simp only [hne, ↓reduceDIte, u, st₀]
    rw [hstep_eq]
    have hscan0 : EDijkScanInv G B p A s u (A.neighbors u) st₀ := by
      refine
        { u_mem := Finset.mem_insert_self u st.deleted
          key_max := ?_
          disjoint := ?_
          unseen_top := ?_
          key_le := ?_
          sound := hinv.sound
          predInv := hinv.predInv
          relaxed_other := ?_
          relaxed_u := ?_
          insertCount_eq := ?_
          deleteCount_eq := ?_
          inserts_eq := ?_
          deleteMins_eq := ?_
          decreaseKeys_le := hinv.decreaseKeys_le
          arcScans_eq := ?_ }
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact le_rfl
        · exact hinv.key_le a ha' u hu_not_del
      · rw [Finset.disjoint_insert_right]
        exact ⟨Finset.notMem_erase u st.heap,
          hinv.disjoint.mono_left (Finset.erase_subset u st.heap)⟩
      · intro v hv_h hv_d
        have hvu : v ≠ u := fun h ↦ hv_d (h ▸ Finset.mem_insert_self u st.deleted)
        have hv_h' : v ∉ st.heap := fun h ↦ hv_h (Finset.mem_erase.mpr ⟨hvu, h⟩)
        have hv_d' : v ∉ st.deleted := fun h ↦ hv_d (Finset.mem_insert_of_mem h)
        exact hinv.unseen_top v hv_h' hv_d'
      · intro a ha b hb
        have hbu : b ≠ u := fun h ↦ hb (h ▸ Finset.mem_insert_self u st.deleted)
        have hb_d : b ∉ st.deleted := fun h ↦ hb (Finset.mem_insert_of_mem h)
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · by_cases hb_h : b ∈ st.heap
          · exact eDijkMinVertex_le p st hne hb_h
          · dsimp only [st₀, eDijkKey]
            rw [hinv.unseen_top b hb_h hb_d, WithTop.top_add]
            exact le_top
        · exact hinv.key_le a ha' b hb_d
      · intro a ha hau b hab
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact absurd rfl hau
        · exact hinv.relaxed a ha' b hab
      · intro b hub hb_not
        exact absurd ((A.mem_iff u b).mpr hub) hb_not
      · intro v
        rw [hinv.insertCount_eq v]
        by_cases hvu : v = u
        · subst hvu
          simp [st₀, hu_heap]
        · simp [st₀, Finset.mem_erase, Finset.mem_insert, hvu]
      · intro v
        by_cases hvu : v = u
        · subst hvu
          have h0 := hinv.deleteCount_eq u
          simp only [hu_not_del, ↓reduceIte] at h0
          simp [st₀, h0]
        · simp [st₀, Finset.mem_insert, hvu, hinv.deleteCount_eq v]
      · dsimp only [st₀]
        have hcard_e := Finset.card_erase_add_one hu_heap
        have hcard_i := Finset.card_insert_of_notMem hu_not_del
        have hins := hinv.inserts_eq
        omega
      · dsimp only [st₀]
        rw [Finset.card_insert_of_notMem hu_not_del, hinv.deleteMins_eq]
      · dsimp only [st₀]
        rw [Finset.sum_insert hu_not_del, hinv.arcScans_eq, add_comm]
    obtain ⟨hres, hdel⟩ := eDijkScanList_inv hB hp A (A.neighbors u)
      (fun v hv ↦ (A.mem_iff u v).mp hv) hscan0
    refine ⟨hres, fun hempty ↦ absurd hempty hne.ne_empty, fun _ ↦ ?_⟩
    rw [hdel]
    exact Finset.card_insert_of_notMem hu_not_del
  · have heq : eDijkStep B p A st = st := by
      unfold eDijkStep
      simp only [hne, ↓reduceDIte]
    rw [heq]
    exact ⟨hinv, fun _ ↦ rfl, fun h ↦ absurd h hne⟩

private theorem eDijkRun_inv {V : Type u} [DecidableEq V] {G : WeightedDigraph V} {B : ℝ}
    (hB : 0 ≤ B) {p : V → ℝ} (hp : IsValidPotential G p) (A : OutAdjList G) (s : V) (k : ℕ) :
    EDijkInv G B p A s (eDijkRun B p A s k) ∧
      ((eDijkRun B p A s k).heap = ∅ ∨ (eDijkRun B p A s k).deleted.card = k) := by
  induction k with
  | zero =>
    exact ⟨eDijkInv_init G B p A s, Or.inr (by simp [eDijkRun, eDijkInit])⟩
  | succ k ih =>
    obtain ⟨hinv, hcard⟩ := ih
    have hstep_eq : eDijkRun B p A s (k + 1) = eDijkStep B p A (eDijkRun B p A s k) :=
      Function.iterate_succ_apply' (eDijkStep B p A) k (eDijkInit s)
    rw [hstep_eq]
    obtain ⟨hinv', hempty, hne⟩ := eDijkStep_inv hB hp A hinv
    refine ⟨hinv', ?_⟩
    by_cases h : (eDijkRun B p A s k).heap = ∅
    · rw [hempty h]
      exact Or.inl h
    · rcases hcard with h' | hcard_k
      · exact absurd h' h
      · exact Or.inr (by rw [hne (Finset.nonempty_iff_ne_empty.mpr h), hcard_k])

/-- **Lemma 4.1 (`main.tex:374-376`)**:
If `p` is a valid potential for `G`, then after every iteration `k` of `e-Dijkstra`:
1. every deleted vertex `u` and undeleted vertex `v` satisfy `d(u) + p(u) ≤ d(v) + p(v)`;
2. the active heap and deleted set are disjoint;
3. each vertex `v` is inserted into and deleted from `H` at most once. -/
theorem eDijkstra_key_invariant {V : Type u} [DecidableEq V] {G : WeightedDigraph V} {B : ℝ}
    (hB : 0 ≤ B) {p : V → ℝ} (hp : IsValidPotential G p) (A : OutAdjList G) (s : V) (k : ℕ) :
    let st := eDijkRun B p A s k
    (∀ u ∈ st.deleted, ∀ v ∉ st.deleted, eDijkKey st.dist p u ≤ eDijkKey st.dist p v) ∧
    Disjoint st.heap st.deleted ∧
    (∀ v : V, st.insertCount v ≤ 1 ∧ st.deleteCount v ≤ 1) := by
  obtain ⟨hinv, _⟩ := eDijkRun_inv hB hp A s k
  refine ⟨hinv.key_le, hinv.disjoint, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [hinv.insertCount_eq v]; split_ifs <;> omega
  · rw [hinv.deleteCount_eq v]; split_ifs <;> omega

/-- **Theorem 4.2 (`main.tex:386-389`, correctness & operation counts)**:
If `p` is a valid potential for `G` (which implies `G` has no negative cycles by
`hasNoNegativeCycles_of_isValidPotential`), then `eDijkstra B p A s`:
1. terminates with an empty heap `H = ∅`;
2. computes `d(v) = δ_B(s, v)` for every vertex `v ∈ V` (via Lemma 4.1 and Corollary 3.2);
3. produces predecessor pointers `π` forming a tree of minimum energetic paths from `s`;
4. performs at most `n` heap insertions, `n` delete-min operations, `m` decrease-key
   operations, and `m` outgoing arc scans. -/
theorem eDijkstra_correct {V : Type u} [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    [DecidableRel G.Adj] {B : ℝ} (hB : 0 ≤ B) {p : V → ℝ} (hp : IsValidPotential G p)
    (A : OutAdjList G) (s : V) :
    let st := eDijkstra B p A s
    st.heap = ∅ ∧
    (∀ v : V, st.dist v = energeticCost G B s v) ∧
    IsMinEnergeticTree G B s st.pred ∧
    st.inserts ≤ Fintype.card V ∧
    st.deleteMins ≤ Fintype.card V ∧
    st.decreaseKeys ≤ G.arcCount ∧
    st.arcScans ≤ G.arcCount := by
  unfold eDijkstra
  obtain ⟨hinv, hterm⟩ := eDijkRun_inv hB hp A s (Fintype.card V)
  set st := eDijkRun B p A s (Fintype.card V)
  have hheap : st.heap = ∅ := by
    rcases hterm with h | hcard
    · exact h
    · by_contra hne
      have hpos : 0 < st.heap.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hunion : (st.heap ∪ st.deleted).card ≤ Fintype.card V := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hinv.disjoint, hcard] at hunion
      omega
  have hrelax_all : ∀ u v : V, G.Adj u v →
      st.dist v ≤ eAdd B (st.dist u) (WithTop.some (G.cost u v)) := by
    intro u v hadj
    by_cases hu : u ∈ st.deleted
    · exact hinv.relaxed u hu v hadj
    · have hu_top : st.dist u = ⊤ :=
        hinv.unseen_top u (by simp [hheap]) hu
      rw [hu_top, eAdd_top_left]
      exact le_top
  -- Apply Corollary 3.2 (`energeticCost_eq_of_relax_le`), matching `main.tex:392`.
  have hdist_s : st.dist s ≤ 0 := by
    rw [hinv.predInv.dist_source, WithTop.coe_zero]
  have hdist : ∀ v : V, st.dist v = energeticCost G B s v :=
    energeticCost_eq_of_relax_le hB hdist_s hinv.sound hrelax_all
  have htree : IsMinEnergeticTree G B s st.pred :=
    hinv.predInv.toIsMinEnergeticTree hB hdist
  have hcard_del : st.deleted.card ≤ Fintype.card V := Finset.card_le_univ _
  have harcs : st.arcScans ≤ G.arcCount := by
    rw [hinv.arcScans_eq, ← A.sum_length_eq_arcCount]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  refine ⟨hheap, hdist, htree, ?_, ?_, hinv.decreaseKeys_le.trans harcs, harcs⟩
  · rw [hinv.inserts_eq, hheap, Finset.card_empty, zero_add]
    exact hcard_del
  · rw [hinv.deleteMins_eq]
    exact hcard_del

/-- Non-negative arc-cost special case (`main.tex:360`): when all arc costs are non-negative,
`e-Dijkstra` with zero potential `p ≡ 0` (heap keys `d(v)`) computes all minimum energetic
paths and a minimum energetic path tree from `s`. -/
theorem eDijkstra_nonneg_correct {V : Type u} [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    [DecidableRel G.Adj] {B : ℝ} (hB : 0 ≤ B)
    (hnn : ∀ u v : V, G.Adj u v → 0 ≤ G.cost u v) (A : OutAdjList G) (s : V) :
    let st := eDijkstra B (fun _ ↦ 0) A s
    st.heap = ∅ ∧
    (∀ v : V, st.dist v = energeticCost G B s v) ∧
    IsMinEnergeticTree G B s st.pred ∧
    st.inserts ≤ Fintype.card V ∧
    st.deleteMins ≤ Fintype.card V ∧
    st.decreaseKeys ≤ G.arcCount ∧
    st.arcScans ≤ G.arcCount :=
  eDijkstra_correct hB (isValidPotential_zero_of_nonneg hnn) A s

/-! ### Running-time bounds for Theorem 4.2 (`O(m + n log n)`) and Corollary 4.3 -/

/-- Operation-level cost of `e-Dijkstra` when heap `insert` costs `cI`, `delete-min` costs `cE`,
`decrease-key` costs `cD`, and initialization / arc inspection cost `1` unit each. -/
@[nolint defsWithUnderscore]
def eDijkCost {V : Type u} [Fintype V] (cI cE cD : ℕ) (st : EDijkState V) : ℕ :=
  Fintype.card V + st.inserts * cI + st.deleteMins * cE + st.decreaseKeys * cD + st.arcScans

/-- Worst-case operation budget of `e-Dijkstra` on a graph with `n` vertices and `m` arcs under
heap charges `(cI, cE, cD)`. -/
@[nolint defsWithUnderscore]
def eDijkBudget (cI cE cD n m : ℕ) : ℕ :=
  n + n * cI + n * cE + m * cD + m

/-- Worst-case Fibonacci-heap budget of `e-Dijkstra` when `insert` and `decrease-key` cost at
most `C` and `delete-min` costs at most `C * (⌊log₂ n⌋ + 1)` (`main.tex:389, 394`). -/
@[nolint defsWithUnderscore]
def eDijkFibBudget (C n m : ℕ) : ℕ :=
  eDijkBudget C (C * (Nat.log 2 n + 1)) C n m

/-- Operation-cost bound for `e-Dijkstra` under arbitrary heap-operation charges `(cI, cE, cD)`. -/
theorem eDijkCost_le_budget {V : Type u} [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    [DecidableRel G.Adj] {B : ℝ} (hB : 0 ≤ B) {p : V → ℝ} (hp : IsValidPotential G p)
    (A : OutAdjList G) (s : V) (cI cE cD : ℕ) :
    eDijkCost cI cE cD (eDijkstra B p A s) ≤ eDijkBudget cI cE cD (Fintype.card V) G.arcCount := by
  have h := eDijkstra_correct hB hp A s
  unfold eDijkCost eDijkBudget
  have h1 : (eDijkstra B p A s).inserts * cI ≤ Fintype.card V * cI :=
    Nat.mul_le_mul_right cI h.2.2.2.1
  have h2 : (eDijkstra B p A s).deleteMins * cE ≤ Fintype.card V * cE :=
    Nat.mul_le_mul_right cE h.2.2.2.2.1
  have h3 : (eDijkstra B p A s).decreaseKeys * cD ≤ G.arcCount * cD :=
    Nat.mul_le_mul_right cD h.2.2.2.2.2.1
  have h4 : (eDijkstra B p A s).arcScans ≤ G.arcCount := h.2.2.2.2.2.2
  omega

/-- Monotonicity of `eDijkCost` in the heap operation charges `(cI, cE, cD)`. -/
theorem eDijkCost_mono {V : Type u} [Fintype V] {cI cI' cE cE' cD cD' : ℕ}
    (hI : cI ≤ cI') (hE : cE ≤ cE') (hD : cD ≤ cD') (st : EDijkState V) :
    eDijkCost cI cE cD st ≤ eDijkCost cI' cE' cD' st := by
  unfold eDijkCost
  have h1 : st.inserts * cI ≤ st.inserts * cI' := Nat.mul_le_mul_left _ hI
  have h2 : st.deleteMins * cE ≤ st.deleteMins * cE' := Nat.mul_le_mul_left _ hE
  have h3 : st.decreaseKeys * cD ≤ st.decreaseKeys * cD' := Nat.mul_le_mul_left _ hD
  omega

/-- Fibonacci-heap operation-cost bound for `e-Dijkstra` under any charges bounded by
`cI ≤ C`, `cE ≤ C * (⌊log₂ n⌋ + 1)`, and `cD ≤ C` (`main.tex:388, 394`). -/
theorem eDijkCost_le_fibBudget {V : Type u} [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    [DecidableRel G.Adj] {B : ℝ} (hB : 0 ≤ B) {p : V → ℝ} (hp : IsValidPotential G p)
    (A : OutAdjList G) (s : V) {C cI cE cD : ℕ}
    (hI : cI ≤ C) (hE : cE ≤ C * (Nat.log 2 (Fintype.card V) + 1)) (hD : cD ≤ C) :
    eDijkCost cI cE cD (eDijkstra B p A s) ≤ eDijkFibBudget C (Fintype.card V) G.arcCount :=
  (eDijkCost_mono hI hE hD _).trans
    (eDijkCost_le_budget hB hp A s C (C * (Nat.log 2 (Fintype.card V) + 1)) C)

/-- **Theorem 4.2 (asymptotic `O(m + n log n)` bound, `main.tex:388, 394`)**:
With Fibonacci-heap charges (`O(1)` insert and decrease-key, `O(log n)` delete-min), the
worst-case operation budget `eDijkFibBudget C n m` is monotone, satisfies
`eDijkFibBudget C (n, m) = O(m + n log₂ n)` uniformly in `m` as `n → ∞`, and upper-bounds
`eDijkCost` on every graph with a valid potential. -/
theorem eDijkstra_isBigO_linearithmic (C : ℕ) :
    Monotone (fun q : ℕ × ℕ ↦ eDijkFibBudget C q.1 q.2) ∧
    (fun q : ℕ × ℕ ↦ (eDijkFibBudget C q.1 q.2 : ℝ))
      =O[Filter.comap Prod.fst Filter.atTop]
      (fun q : ℕ × ℕ ↦ ((q.2 + q.1 * Nat.log 2 q.1 : ℕ) : ℝ)) ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedDigraph V) [DecidableRel G.Adj]
      (A : OutAdjList G) (B : ℝ) (p : V → ℝ) (s : V),
      0 ≤ B → IsValidPotential G p →
      eDijkCost C (C * (Nat.log 2 (Fintype.card V) + 1)) C (eDijkstra B p A s) ≤
        eDijkFibBudget C (Fintype.card V) G.arcCount := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨n₁, m₁⟩ ⟨n₂, m₂⟩ ⟨hn, hm⟩
    dsimp only [eDijkFibBudget, eDijkBudget]
    have hlog : Nat.log 2 n₁ ≤ Nat.log 2 n₂ := Nat.log_mono_right hn
    have hcE : C * (Nat.log 2 n₁ + 1) ≤ C * (Nat.log 2 n₂ + 1) :=
      Nat.mul_le_mul_left C (Nat.add_le_add_right hlog 1)
    have h1 : n₁ * C ≤ n₂ * C := Nat.mul_le_mul_right C hn
    have h2 : n₁ * (C * (Nat.log 2 n₁ + 1)) ≤ n₂ * (C * (Nat.log 2 n₂ + 1)) :=
      Nat.mul_le_mul hn hcE
    have h3 : m₁ * C ≤ m₂ * C := Nat.mul_le_mul_right C hm
    omega
  · refine Asymptotics.IsBigO.of_bound ((3 * C + 1 : ℕ) : ℝ) (Filter.eventually_comap.mpr ?_)
    filter_upwards [Filter.eventually_ge_atTop 2] with _ hn ⟨n, m⟩ rfl
    have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have hle : eDijkFibBudget C n m ≤ (3 * C + 1) * (m + n * Nat.log 2 n) := by
      unfold eDijkFibBudget eDijkBudget
      generalize Nat.log 2 n = L at hL ⊢
      have hnL : n ≤ n * L := Nat.le_mul_of_pos_right n hL
      have hCn : n * C ≤ C * (n * L) := by
        calc n * C = C * n := Nat.mul_comm n C
          _ ≤ C * (n * L) := Nat.mul_le_mul_left C hnL
      have hCe : n * (C * (L + 1)) = C * (n * L) + C * n := by ring
      have hCn2 : C * n ≤ C * (n * L) := Nat.mul_le_mul_left C hnL
      have hmC : m * C = C * m := Nat.mul_comm m C
      nlinarith
    have hleR : (eDijkFibBudget C n m : ℝ) ≤ (((3 * C + 1) * (m + n * Nat.log 2 n) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle
    rw [Real.norm_natCast, Real.norm_natCast]
    simpa only [Nat.cast_mul] using hleR
  · intro V _ _ G _ A B p s hB hp
    exact eDijkCost_le_budget hB hp A s C (C * (Nat.log 2 (Fintype.card V) + 1)) C

/-! ### All-pairs minimum energetic paths (Corollary 4.3, `main.tex:401-403`) -/

/-- All-pairs minimum energetic paths algorithm (`main.tex:397-403`): compute a valid potential
once via standard Bellman–Ford on the super-source graph, then run `e-Dijkstra` from every
source vertex `s ∈ V`. -/
@[nolint defsWithUnderscore]
noncomputable def allPairsEnergeticPaths {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedDigraph V) (B : ℝ) (A : OutAdjList G) (vs : List V) :
    Option (V → EDijkState V) :=
  (computePotential G A vs).map fun p s ↦ eDijkstra B p A s

/-- Operation count of running standard Bellman–Ford
(`Cslib.Algorithms.Lean.BellmanFord.bellmanFord adj verts src`): `|verts|` distance
initializations plus `|verts| - 1` relaxation rounds and `1` verification check, where each
pass scans every vertex in `verts` and every outgoing edge in `adj u`. -/
@[nolint defsWithUnderscore]
def bellmanFordOps {W : Type*} (adj : W → List (W × ℝ)) (verts : List W) : ℕ :=
  verts.length +
    ((verts.length - 1) + 1) * (verts.length + (verts.map fun u ↦ (adj u).length).sum)

/-- Exact standard Bellman–Ford preprocessing operation count executed by
`computePotential G A vs`. -/
@[nolint defsWithUnderscore]
def potentialPreprocOps {V : Type u} (G : WeightedDigraph V) (A : OutAdjList G)
    (vs : List V) : ℕ :=
  bellmanFordOps (potentialAdj G A vs) (potentialVerts vs)

/-- Worst-case preprocessing budget of standard Bellman–Ford potential computation on a
graph with `n` vertices and `m` arcs. -/
@[nolint defsWithUnderscore]
def potentialPreprocBudget (n m : ℕ) : ℕ :=
  (n + 1) + (n + 1) * (m + 2 * n + 1)

/-- Exact expansion of `potentialPreprocOps G A vs` in terms of `vs.length` and the scanned
adjacency list lengths along `vs`. -/
theorem potentialPreprocOps_eq {V : Type u} (G : WeightedDigraph V) (A : OutAdjList G)
    (vs : List V) :
    potentialPreprocOps G A vs =
      (vs.length + 1) +
        (vs.length + 1) * ((vs.map fun v ↦ (A.neighbors v).length).sum + 2 * vs.length + 1) := by
  unfold potentialPreprocOps bellmanFordOps potentialVerts
  have hlen : (none :: vs.map some).length = vs.length + 1 := by simp
  have hmap :
      ((none :: vs.map some).map fun u ↦ (potentialAdj G A vs u).length).sum =
        vs.length + (vs.map fun v ↦ (A.neighbors v).length).sum := by
    simp [potentialAdj, List.map_map, Function.comp_def]
  rw [hlen, hmap]
  have hsub : vs.length + 1 - 1 + 1 = vs.length + 1 := by omega
  rw [hsub]
  ring

/-- Bounding `potentialPreprocOps` by `vs.length` for any vertex list `vs` on a finite graph. -/
theorem potentialPreprocOps_le_by_length {V : Type u} [Fintype V] {G : WeightedDigraph V}
    (A : OutAdjList G) (vs : List V) :
    potentialPreprocOps G A vs ≤
      (vs.length + 1) +
        (vs.length + 1) * (vs.length * Fintype.card V + 2 * vs.length + 1) := by
  rw [potentialPreprocOps_eq]
  have hsum : (vs.map fun v ↦ (A.neighbors v).length).sum ≤ vs.length * Fintype.card V := by
    induction vs with
    | nil => simp
    | cons v tl ih =>
      have hv : (A.neighbors v).length ≤ Fintype.card V := by
        classical
        calc (A.neighbors v).length = (A.neighbors v).toFinset.card :=
              (List.toFinset_card_of_nodup (A.nodup v)).symm
          _ ≤ Fintype.card V := Finset.card_le_univ _
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-- When `vs` is duplicate-free (`vs.Nodup`) and covers `V`, `potentialPreprocOps G A vs` equals
`potentialPreprocBudget (Fintype.card V) G.arcCount`. -/
theorem potentialPreprocOps_eq_of_nodup {V : Type u} [Fintype V] {G : WeightedDigraph V}
    [DecidableRel G.Adj] (A : OutAdjList G) {vs : List V} (hvs : ∀ v, v ∈ vs)
    (hnodup : vs.Nodup) :
    potentialPreprocOps G A vs = potentialPreprocBudget (Fintype.card V) G.arcCount := by
  classical
  have huniv : vs.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v ↦
    List.mem_toFinset.mpr (hvs v)
  have hcard : vs.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnodup, huniv, Finset.card_univ]
  have hsum : (vs.map fun v ↦ (A.neighbors v).length).sum = G.arcCount := by
    rw [← A.sum_length_eq_arcCount, ← huniv, List.sum_toFinset _ hnodup]
  rw [potentialPreprocOps_eq, hcard, hsum]
  rfl

/-- Total operation count of `allPairsEnergeticPaths G B A vs` under Fibonacci-heap charges `C`:
the exact Bellman–Ford preprocessing count `potentialPreprocOps G A vs` plus the sum of
`eDijkCost` over all single-source `e-Dijkstra` runs. -/
@[nolint defsWithUnderscore]
def allPairsCost {V : Type u} [Fintype V] {G : WeightedDigraph V}
    (C : ℕ) (A : OutAdjList G) (vs : List V) (res : V → EDijkState V) : ℕ :=
  potentialPreprocOps G A vs +
    ∑ s : V, eDijkCost C (C * (Nat.log 2 (Fintype.card V) + 1)) C (res s)

/-- Worst-case operation budget of `allPairsEnergeticPaths` on a graph with `n` vertices and
`m` arcs under Fibonacci-heap charges `C`. -/
@[nolint defsWithUnderscore]
def allPairsBudget (C n m : ℕ) : ℕ :=
  potentialPreprocBudget n m + n * eDijkFibBudget C n m

/-- **Corollary 4.3 (`main.tex:401-403`, correctness and operation bound)**:
On any finite graph `G` with no negative cycles and duplicate-free vertex list `vs`,
`allPairsEnergeticPaths` returns `some res` computing `δ_B(s, t)` and a minimum energetic path
tree from every source `s ∈ V`, with total operation count at most
`allPairsBudget C n m`. -/
theorem allPairsEnergeticPaths_correct {V : Type u} [Fintype V] [DecidableEq V]
    {G : WeightedDigraph V} [DecidableRel G.Adj] {B : ℝ} (hB : 0 ≤ B)
    (hno : HasNoNegativeCycles G) (A : OutAdjList G) {vs : List V} (hvs : ∀ v, v ∈ vs)
    (hnodup : vs.Nodup) (C : ℕ) :
    ∃ res : V → EDijkState V,
      allPairsEnergeticPaths G B A vs = some res ∧
      (∀ s t : V, (res s).dist t = energeticCost G B s t) ∧
      (∀ s : V, IsMinEnergeticTree G B s (res s).pred) ∧
      allPairsCost C A vs res ≤ allPairsBudget C (Fintype.card V) G.arcCount := by
  obtain ⟨p, hp_eq, hp_val⟩ := computePotential_spec A hvs hno
  refine ⟨fun s ↦ eDijkstra B p A s, ?_, ?_, ?_, ?_⟩
  · simp [allPairsEnergeticPaths, hp_eq]
  · intro s t
    exact (eDijkstra_correct hB hp_val A s).2.1 t
  · intro s
    exact (eDijkstra_correct hB hp_val A s).2.2.1
  · unfold allPairsCost allPairsBudget
    rw [potentialPreprocOps_eq_of_nodup A hvs hnodup]
    refine Nat.add_le_add_left ?_ _
    have hsum : ∑ s : V, eDijkCost C (C * (Nat.log 2 (Fintype.card V) + 1)) C
        (eDijkstra B p A s) ≤
        ∑ _s : V, eDijkFibBudget C (Fintype.card V) G.arcCount :=
      Finset.sum_le_sum fun s _ ↦
        eDijkCost_le_budget hB hp_val A s C (C * (Nat.log 2 (Fintype.card V) + 1)) C
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul] using hsum

/-- **Corollary 4.3 (`main.tex:401-403`, asymptotic `O(mn + n^2 log n)` bound)**:
The worst-case all-pairs operation budget `allPairsBudget C n m` is monotone and satisfies
`allPairsBudget C (n, m) = O(m * n + n^2 * log₂ n)` uniformly in `m` as `n → ∞`. -/
theorem allPairsEnergeticPaths_isBigO (C : ℕ) :
    Monotone (fun q : ℕ × ℕ ↦ allPairsBudget C q.1 q.2) ∧
    (fun q : ℕ × ℕ ↦ (allPairsBudget C q.1 q.2 : ℝ))
      =O[Filter.comap Prod.fst Filter.atTop]
      (fun q : ℕ × ℕ ↦ ((q.2 * q.1 + q.1 ^ 2 * Nat.log 2 q.1 : ℕ) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n₁, m₁⟩ ⟨n₂, m₂⟩ ⟨hn, hm⟩
    dsimp only [allPairsBudget, potentialPreprocBudget]
    have h1 : (n₁ + 1) * (m₁ + 2 * n₁ + 1) ≤ (n₂ + 1) * (m₂ + 2 * n₂ + 1) :=
      Nat.mul_le_mul (Nat.add_le_add_right hn 1) (by omega)
    have hfib : eDijkFibBudget C n₁ m₁ ≤ eDijkFibBudget C n₂ m₂ :=
      (eDijkstra_isBigO_linearithmic.{0} C).1 ⟨hn, hm⟩
    have h2 : n₁ * eDijkFibBudget C n₁ m₁ ≤ n₂ * eDijkFibBudget C n₂ m₂ :=
      Nat.mul_le_mul hn hfib
    omega
  · refine Asymptotics.IsBigO.of_bound ((3 * C + 7 : ℕ) : ℝ) (Filter.eventually_comap.mpr ?_)
    filter_upwards [Filter.eventually_ge_atTop 2] with _ hn ⟨n, m⟩ rfl
    have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have hle : allPairsBudget C n m ≤ (3 * C + 7) * (m * n + n ^ 2 * Nat.log 2 n) := by
      unfold allPairsBudget potentialPreprocBudget eDijkFibBudget eDijkBudget
      generalize Nat.log 2 n = L at hL ⊢
      have hn2 : n ≤ n ^ 2 := by nlinarith
      have hnL : n ≤ n * L := Nat.le_mul_of_pos_right n hL
      have hn2L : n ^ 2 ≤ n ^ 2 * L := Nat.le_mul_of_pos_right (n ^ 2) hL
      have hCn : n * C ≤ C * (n * L) := by
        calc n * C = C * n := Nat.mul_comm n C
          _ ≤ C * (n * L) := Nat.mul_le_mul_left C hnL
      have hCe : n * (C * (L + 1)) = C * (n * L) + C * n := by ring
      have hCn2 : C * n ≤ C * (n * L) := Nat.mul_le_mul_left C hnL
      have hfib : n + n * C + n * (C * (L + 1)) + m * C + m ≤ (3 * C + 1) * (m + n * L) := by
        have hmC : m * C = C * m := Nat.mul_comm m C
        nlinarith
      have hnfib : n * (n + n * C + n * (C * (L + 1)) + m * C + m) ≤
          (3 * C + 1) * (m * n + n ^ 2 * L) := by
        calc n * (n + n * C + n * (C * (L + 1)) + m * C + m)
            ≤ n * ((3 * C + 1) * (m + n * L)) := Nat.mul_le_mul_left n hfib
          _ = (3 * C + 1) * (m * n + n ^ 2 * L) := by ring
      have hpre : (n + 1) + (n + 1) * (m + 2 * n + 1) ≤ 6 * (m * n + n ^ 2 * L) := by
        have h1 : (n + 1) + (n + 1) * (m + 2 * n + 1) ≤ 2 * m * n + 6 * n ^ 2 := by nlinarith
        nlinarith
      calc (n + 1) + (n + 1) * (m + 2 * n + 1) +
            n * (n + n * C + n * (C * (L + 1)) + m * C + m)
          ≤ 6 * (m * n + n ^ 2 * L) + (3 * C + 1) * (m * n + n ^ 2 * L) :=
            Nat.add_le_add hpre hnfib
        _ = (3 * C + 7) * (m * n + n ^ 2 * L) := by ring
    have hleR : (allPairsBudget C n m : ℝ) ≤
        (((3 * C + 7) * (m * n + n ^ 2 * Nat.log 2 n) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle
    rw [Real.norm_natCast, Real.norm_natCast]
    simpa only [Nat.cast_mul] using hleR

end Papers.arxiv_2305_19015
