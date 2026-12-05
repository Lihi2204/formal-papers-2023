module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Bennett, Colin Cooper, Alan Frieze,
   "Rainbow Greedy Matching Algorithms", arXiv:2307.00657, https://arxiv.org/abs/2307.00657.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# GREEDY and MODIFIED GREEDY Rainbow Matching Algorithms

This module formalizes the finite Markov-chain models for the **GREEDY** (`main.tex:232-248`) and
**MODIFIED GREEDY** (`main.tex:261-278`) rainbow matching algorithms operating on the uniform
`m`-edge Erdős–Rényi random graph `SimpleGraph.uniformRandom (Fin n) m` with independent uniform
edge coloring from `Fin q`, together with their deterministic rainbow-matching and counting
invariants (including `\eqref{qt}`, `main.tex:593-595`) and the paper's comparison conjecture
(`main.tex:311`).

## Main declarations

- `IsMatchingEdges`, `IsRainbow`, `IsRainbowMatching`: matching, rainbow coloring, and rainbow
  matching predicates on finite edge sets (`main.tex:226`).
- `AlgState`, `initState`, `removeEdgeAndColor`, `removeIsolatedVertex`: shared finite algorithm
  state and atomic update transitions.
- `greedyStepPMF`, `modGreedyStepPMF`: one-step transition kernels for GREEDY and MODIFIED GREEDY.
- `graphPMF`, `colorPMF`, `markovChainPMF`, `greedyRunPMF`, `modGreedyRunPMF`, `greedyMeasure`,
  `modGreedyMeasure`: initial random graph and coloring distributions, finite-horizon Markov
  trajectories, and probability measures whose graph marginal equals
  `SimpleGraph.uniformRandom (Fin n) m`.
- `runState`, `edgeCount`, `vertCount`, `colorCount`, `matchingCount`, `finalMatchingSize`,
  `mOf`, `qOf`: trajectory observables and parameter scalings.
- `ValidState`, `greedy_validState`, `greedy_output_isRainbowMatching`, `greedy_terminated`,
  `greedy_before_stop`, `greedy_finalMatchingSize_bounds`, `modGreedy_validState`,
  `modGreedy_output_isRainbowMatching`, `modGreedy_terminated`, `modGreedy_before_stop`,
  `modGreedy_finalMatchingSize_bounds`: deterministic invariants on algorithm trajectories.
- `coupledMeasure`, `greedyLeModifiedGreedyConjecture`: coupled probability space and comparison
  conjecture (`main.tex:311`).
-/

public section

namespace Papers.arxiv_2307_00657

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

/-! ### 1. Rainbow Matchings -/

/-- A finite set of edges `M` is a matching in `G` if every edge lies in `G.edgeSet` and distinct
edges in `M` share no common vertex. -/
def IsMatchingEdges {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂))

/-- Definitional unfolding of `IsMatchingEdges`. -/
theorem isMatchingEdges_def {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsMatchingEdges G M ↔
      (∀ e ∈ M, e ∈ G.edgeSet) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂)) :=
  Iff.rfl

/-- The empty edge set is a matching in any graph. -/
@[simp]
theorem isMatchingEdges_empty {V : Type*} (G : SimpleGraph V) :
    IsMatchingEdges G ∅ := by
  simp [isMatchingEdges_def]

/-- A finite set of edges `S` is rainbow colored under `col` (`main.tex:226`) if `col` is injective
on `S`. -/
def IsRainbow {V C : Type*} (col : Sym2 V → C) (S : Finset (Sym2 V)) : Prop :=
  (S : Set (Sym2 V)).InjOn col

/-- Definitional unfolding of `IsRainbow`. -/
theorem isRainbow_def {V C : Type*} (col : Sym2 V → C) (S : Finset (Sym2 V)) :
    IsRainbow col S ↔ (S : Set (Sym2 V)).InjOn col :=
  Iff.rfl

/-- The empty edge set is rainbow colored under any coloring. -/
@[simp]
theorem isRainbow_empty {V C : Type*} (col : Sym2 V → C) :
    IsRainbow col ∅ := by
  simp [isRainbow_def]

/-- A finite set of edges `M` is a rainbow matching in `G` under `col` if it is both a matching in
`G` and rainbow colored. -/
def IsRainbowMatching {V C : Type*} (G : SimpleGraph V) (col : Sym2 V → C)
    (M : Finset (Sym2 V)) : Prop :=
  IsMatchingEdges G M ∧ IsRainbow col M

/-- Definitional unfolding of `IsRainbowMatching`. -/
theorem isRainbowMatching_def {V C : Type*} (G : SimpleGraph V) (col : Sym2 V → C)
    (M : Finset (Sym2 V)) :
    IsRainbowMatching G col M ↔ IsMatchingEdges G M ∧ IsRainbow col M :=
  Iff.rfl

/-- The empty edge set is a rainbow matching. -/
@[simp]
theorem isRainbowMatching_empty {V C : Type*} (G : SimpleGraph V) (col : Sym2 V → C) :
    IsRainbowMatching G col ∅ :=
  ⟨isMatchingEdges_empty G, isRainbow_empty col⟩

/-! ### 2. Shared Algorithm State and Atomic Transitions -/

/-- Finite state tracked by both GREEDY and MODIFIED GREEDY: remaining active vertices `verts`,
remaining active edges `edges`, remaining unused colors `colors`, and accumulated rainbow matching
`matching`. -/
@[ext]
structure AlgState (n q : ℕ) where
  /-- Remaining active vertices. -/
  verts : Finset (Fin n)
  /-- Remaining active edges. -/
  edges : Finset (Sym2 (Fin n))
  /-- Remaining unused colors. -/
  colors : Finset (Fin q)
  /-- Accumulated rainbow matching edges. -/
  matching : Finset (Sym2 (Fin n))
  deriving DecidableEq

/-- Equivalence between `AlgState n q` and its 4-tuple of finite sets. -/
def algStateEquiv (n q : ℕ) :
    AlgState n q ≃
      Finset (Fin n) × Finset (Sym2 (Fin n)) × Finset (Fin q) × Finset (Sym2 (Fin n)) where
  toFun s := (s.verts, s.edges, s.colors, s.matching)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv t := by rfl

instance instFintypeAlgState (n q : ℕ) : Fintype (AlgState n q) :=
  Fintype.ofEquiv _ (algStateEquiv n q).symm

instance instMeasurableSpaceAlgState (n q : ℕ) : MeasurableSpace (AlgState n q) := ⊤

instance instDiscreteMeasurableSpaceAlgState (n q : ℕ) :
    DiscreteMeasurableSpace (AlgState n q) :=
  ⟨fun _ ↦ trivial⟩

/-- Initial algorithm state for a graph `G` on `Fin n` and `q` available colors. -/
noncomputable def initState (n q : ℕ) (G : SimpleGraph (Fin n)) : AlgState n q :=
  let _ := Classical.decRel G.Adj
  ⟨Finset.univ, G.edgeFinset, Finset.univ, ∅⟩

@[simp]
theorem initState_verts (n q : ℕ) (G : SimpleGraph (Fin n)) :
    (initState n q G).verts = Finset.univ := by rfl

@[simp]
theorem initState_colors (n q : ℕ) (G : SimpleGraph (Fin n)) :
    (initState n q G).colors = Finset.univ := by rfl

@[simp]
theorem initState_matching (n q : ℕ) (G : SimpleGraph (Fin n)) :
    (initState n q G).matching = ∅ := by rfl

@[simp]
theorem mem_initState_edges {n q : ℕ} {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ (initState n q G).edges ↔ e ∈ G.edgeSet := by
  classical
  simp [initState]

@[simp]
theorem card_initState_edges (n q : ℕ) (G : SimpleGraph (Fin n)) :
    (initState n q G).edges.card = G.edgeSet.ncard := by
  classical
  have h : ((initState n q G).edges : Set (Sym2 (Fin n))) = G.edgeSet := by
    ext e
    simp
  rw [← Set.ncard_coe_finset, h]

/-- Atomic update adding edge `e` to the matching, removing both endpoints of `e` from `verts`,
deleting all incident edges and all edges of color `col e` from `edges`, and removing `col e` from
`colors`. -/
def removeEdgeAndColor {n q : ℕ} (col : Sym2 (Fin n) → Fin q) (s : AlgState n q)
    (e : Sym2 (Fin n)) : AlgState n q :=
  let verts' := s.verts.filter (fun v ↦ v ∉ e)
  let edges' := s.edges.filter (fun f ↦ (∀ v ∈ f, v ∈ verts') ∧ col f ≠ col e)
  let colors' := s.colors.erase (col e)
  ⟨verts', edges', colors', insert e s.matching⟩

/-- Definitional unfolding of `removeEdgeAndColor`. -/
theorem removeEdgeAndColor_def {n q : ℕ} (col : Sym2 (Fin n) → Fin q) (s : AlgState n q)
    (e : Sym2 (Fin n)) :
    removeEdgeAndColor col s e =
      ⟨s.verts.filter (fun v ↦ v ∉ e),
       s.edges.filter (fun f ↦ (∀ v ∈ f, v ∈ s.verts.filter (fun v ↦ v ∉ e)) ∧ col f ≠ col e),
       s.colors.erase (col e),
       insert e s.matching⟩ := by rfl

@[simp]
theorem removeEdgeAndColor_verts {n q : ℕ} (col : Sym2 (Fin n) → Fin q) (s : AlgState n q)
    (e : Sym2 (Fin n)) :
    (removeEdgeAndColor col s e).verts = s.verts.filter (fun v ↦ v ∉ e) := by rfl

@[simp]
theorem removeEdgeAndColor_edges {n q : ℕ} (col : Sym2 (Fin n) → Fin q) (s : AlgState n q)
    (e : Sym2 (Fin n)) :
    (removeEdgeAndColor col s e).edges =
      s.edges.filter (fun f ↦ (∀ v ∈ f, v ∈ s.verts.filter (fun v ↦ v ∉ e)) ∧ col f ≠ col e) := by
  rfl

@[simp]
theorem removeEdgeAndColor_colors {n q : ℕ} (col : Sym2 (Fin n) → Fin q) (s : AlgState n q)
    (e : Sym2 (Fin n)) :
    (removeEdgeAndColor col s e).colors = s.colors.erase (col e) := by rfl

@[simp]
theorem removeEdgeAndColor_matching {n q : ℕ} (col : Sym2 (Fin n) → Fin q) (s : AlgState n q)
    (e : Sym2 (Fin n)) :
    (removeEdgeAndColor col s e).matching = insert e s.matching := by rfl

/-- Atomic update deleting an isolated vertex `v` from `verts` in MODIFIED GREEDY. -/
def removeIsolatedVertex {n q : ℕ} (s : AlgState n q) (v : Fin n) : AlgState n q :=
  ⟨s.verts.erase v, s.edges, s.colors, s.matching⟩

@[simp]
theorem removeIsolatedVertex_verts {n q : ℕ} (s : AlgState n q) (v : Fin n) :
    (removeIsolatedVertex s v).verts = s.verts.erase v := by rfl

@[simp]
theorem removeIsolatedVertex_edges {n q : ℕ} (s : AlgState n q) (v : Fin n) :
    (removeIsolatedVertex s v).edges = s.edges := by rfl

@[simp]
theorem removeIsolatedVertex_colors {n q : ℕ} (s : AlgState n q) (v : Fin n) :
    (removeIsolatedVertex s v).colors = s.colors := by rfl

@[simp]
theorem removeIsolatedVertex_matching {n q : ℕ} (s : AlgState n q) (v : Fin n) :
    (removeIsolatedVertex s v).matching = s.matching := by rfl

/-! ### 3. One-Step Transition Kernels for GREEDY and MODIFIED GREEDY -/

/-- Uniform probability mass function on a nonempty finite set `s`. -/
noncomputable def uniformFinsetPMF {α : Type*} (s : Finset α) (hs : s.Nonempty) : PMF α :=
  let _ := Classical.decEq α
  PMF.ofFinset (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
    (by
      have hcard : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
      have htop : (s.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top s.card
      simp [Finset.sum_ite_mem, ENNReal.mul_inv_cancel hcard htop])
    (fun a ha ↦ by simp [ha])

theorem uniformFinsetPMF_apply {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    (a : α) :
    uniformFinsetPMF s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  simp [uniformFinsetPMF]

@[simp]
theorem support_uniformFinsetPMF {α : Type*} (s : Finset α) (hs : s.Nonempty) :
    (uniformFinsetPMF s hs).support = (s : Set α) := by
  classical
  ext a
  simp only [uniformFinsetPMF, PMF.mem_support_ofFinset_iff, Finset.mem_coe]
  by_cases ha : a ∈ s
  · simp [ha, ENNReal.natCast_ne_top]
  · simp [ha]

/-- One step of the GREEDY algorithm (`main.tex:237-247`): if `s.edges` is nonempty, choose an edge
`e ∈ s.edges` uniformly at random and apply `removeEdgeAndColor`; otherwise remain at `s`. -/
noncomputable def greedyStepPMF {n q : ℕ} (col : Sym2 (Fin n) → Fin q) (s : AlgState n q) :
    PMF (AlgState n q) :=
  if h : s.edges.Nonempty then
    (uniformFinsetPMF s.edges h).map (removeEdgeAndColor col s)
  else
    PMF.pure s

/-- One step of the MODIFIED GREEDY algorithm (`main.tex:264-277`): if `s.edges` and `s.verts` are
nonempty, choose `v ∈ s.verts` uniformly at random; if `v` has incident edges in `s.edges`, choose
one uniformly at random and apply `removeEdgeAndColor`, otherwise remove the isolated vertex `v`;
if `s.edges` is empty, remain at `s`. -/
noncomputable def modGreedyStepPMF {n q : ℕ} (col : Sym2 (Fin n) → Fin q) (s : AlgState n q) :
    PMF (AlgState n q) :=
  if s.edges.Nonempty then
    if hV : s.verts.Nonempty then
      (uniformFinsetPMF s.verts hV).bind fun v ↦
        let inc := s.edges.filter (fun e ↦ v ∈ e)
        if hinc : inc.Nonempty then
          (uniformFinsetPMF inc hinc).map (removeEdgeAndColor col s)
        else
          PMF.pure (removeIsolatedVertex s v)
    else
      PMF.pure s
  else
    PMF.pure s

theorem greedyStepPMF_of_empty {n q : ℕ} (col : Sym2 (Fin n) → Fin q) {s : AlgState n q}
    (h : s.edges = ∅) :
    greedyStepPMF col s = PMF.pure s := by
  simp [greedyStepPMF, h]

theorem greedyStepPMF_of_nonempty {n q : ℕ} (col : Sym2 (Fin n) → Fin q) {s : AlgState n q}
    (h : s.edges.Nonempty) :
    greedyStepPMF col s = (uniformFinsetPMF s.edges h).map (removeEdgeAndColor col s) := by
  simp [greedyStepPMF, h]

theorem modGreedyStepPMF_of_empty {n q : ℕ} (col : Sym2 (Fin n) → Fin q) {s : AlgState n q}
    (h : s.edges = ∅) :
    modGreedyStepPMF col s = PMF.pure s := by
  simp [modGreedyStepPMF, h]

theorem modGreedyStepPMF_of_nonempty {n q : ℕ} (col : Sym2 (Fin n) → Fin q) {s : AlgState n q}
    (hE : s.edges.Nonempty) (hV : s.verts.Nonempty) :
    modGreedyStepPMF col s =
      (uniformFinsetPMF s.verts hV).bind fun v ↦
        let inc := s.edges.filter (fun e ↦ v ∈ e)
        if hinc : inc.Nonempty then
          (uniformFinsetPMF inc hinc).map (removeEdgeAndColor col s)
        else
          PMF.pure (removeIsolatedVertex s v) := by
  simp [modGreedyStepPMF, hE, hV]

/-! ### 4. Trajectory Space, Initial Distributions, and Probability Measures -/

/-- Sample space for a single `n`-step algorithm run: initial graph, edge coloring, and state
trajectory `Fin (n + 1) → AlgState n q`. -/
abbrev AlgRun (n q : ℕ) :=
  SimpleGraph (Fin n) × (Sym2 (Fin n) → Fin q) × (Fin (n + 1) → AlgState n q)

/-- Sample space coupling GREEDY and MODIFIED GREEDY on the same random graph and edge coloring. -/
abbrev CoupledAlgRun (n q : ℕ) :=
  SimpleGraph (Fin n) × (Sym2 (Fin n) → Fin q) ×
    (Fin (n + 1) → AlgState n q) × (Fin (n + 1) → AlgState n q)

/-- The finite set of simple graphs on `Fin n` with exactly `m` edges. -/
noncomputable def graphFinset (n m : ℕ) : Finset (SimpleGraph (Fin n)) :=
  ({G : SimpleGraph (Fin n) | G.edgeSet.ncard = m}.toFinite).toFinset

@[simp]
theorem mem_graphFinset {n m : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ graphFinset n m ↔ G.edgeSet.ncard = m := by
  simp [graphFinset]

@[simp]
theorem card_graphFinset (n m : ℕ) :
    (graphFinset n m).card = (n.choose 2).choose m := by
  rw [graphFinset, ← Set.ncard_eq_toFinset_card, SimpleGraph.ncard_setOf_edgeSet_ncard_eq,
    Fintype.card_fin]

theorem graphFinset_nonempty {n m : ℕ} (hm : m ≤ n.choose 2) :
    (graphFinset n m).Nonempty := by
  rw [← Finset.card_pos, card_graphFinset]
  exact Nat.choose_pos hm

/-- Uniform PMF on `m`-edge simple graphs on `Fin n`. -/
noncomputable def graphPMF (n m : ℕ) (hm : m ≤ n.choose 2) : PMF (SimpleGraph (Fin n)) :=
  uniformFinsetPMF (graphFinset n m) (graphFinset_nonempty hm)

/-- The measure associated to `graphPMF n m hm` coincides with the canonical
`SimpleGraph.uniformRandom (Fin n) m`. -/
theorem graphPMF_toMeasure (n m : ℕ) (hm : m ≤ n.choose 2) :
    (graphPMF n m hm).toMeasure = SimpleGraph.uniformRandom (Fin n) m := by
  classical
  have : IsProbabilityMeasure (SimpleGraph.uniformRandom (Fin n) m) :=
    SimpleGraph.isProbabilityMeasure_uniformRandom (by simpa using hm)
  refine Measure.ext_of_singleton fun G ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ G (measurableSet_singleton G), graphPMF,
    uniformFinsetPMF_apply, SimpleGraph.uniformRandom_singleton]
  simp [Fintype.card_fin]

/-- Independent uniform edge coloring PMF `Sym2 (Fin n) → Fin q`. -/
noncomputable def colorPMF (n q : ℕ) (hq : 0 < q) : PMF (Sym2 (Fin n) → Fin q) :=
  have _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  uniformFinsetPMF (Finset.univ : Finset (Sym2 (Fin n) → Fin q)) Finset.univ_nonempty

theorem graphPMF_apply (n m : ℕ) (hm : m ≤ n.choose 2) (G : SimpleGraph (Fin n)) :
    let _ := Classical.decEq (SimpleGraph (Fin n))
    graphPMF n m hm G = if G.edgeSet.ncard = m then (((n.choose 2).choose m : ℝ≥0∞))⁻¹ else 0 := by
  classical
  simp [graphPMF, uniformFinsetPMF_apply]

theorem colorPMF_apply (n q : ℕ) (hq : 0 < q) (col : Sym2 (Fin n) → Fin q) :
    colorPMF n q hq col = ((Fintype.card (Sym2 (Fin n) → Fin q) : ℝ≥0∞))⁻¹ := by
  classical
  have _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  simp [colorPMF, uniformFinsetPMF_apply]

/-- Finite-horizon Markov chain PMF iterating transition kernel `K` for `k` steps from `s₀`. -/
noncomputable def markovChainPMF {α : Type*} (K : α → PMF α) (s₀ : α) :
    (k : ℕ) → PMF (Fin (k + 1) → α)
  | 0 => PMF.pure (fun _ ↦ s₀)
  | k + 1 =>
    (markovChainPMF K s₀ k).bind fun path ↦
      (K (path (Fin.last k))).map fun s' ↦
        Fin.snoc path s'

@[simp]
theorem markovChainPMF_zero {α : Type*} (K : α → PMF α) (s₀ : α) :
    markovChainPMF K s₀ 0 = PMF.pure (fun _ ↦ s₀) := by rfl

theorem markovChainPMF_succ {α : Type*} (K : α → PMF α) (s₀ : α) (k : ℕ) :
    markovChainPMF K s₀ (k + 1) =
      (markovChainPMF K s₀ k).bind fun path ↦
        (K (path (Fin.last k))).map fun s' ↦
          Fin.snoc path s' := by rfl

/-- Support characterization for `markovChainPMF`. -/
theorem mem_support_markovChainPMF {α : Type*} {K : α → PMF α} {s₀ : α} :
    ∀ {k : ℕ} {path : Fin (k + 1) → α},
      path ∈ (markovChainPMF K s₀ k).support ↔
        path 0 = s₀ ∧ ∀ i : Fin k, path i.succ ∈ (K (path i.castSucc)).support
  | 0, path => by
    simp only [markovChainPMF, PMF.support_pure, Set.mem_singleton_iff, IsEmpty.forall_iff,
      and_true]
    constructor
    · intro h
      simp [h]
    · intro h
      funext i
      fin_cases i
      exact h
  | k + 1, path => by
    simp only [markovChainPMF, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
      Set.mem_image, exists_prop]
    constructor
    · rintro ⟨p, hp, s', hs', rfl⟩
      rw [mem_support_markovChainPMF] at hp
      refine ⟨?_, fun i ↦ ?_⟩
      · simpa using hp.1
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa using hs'
        · rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
          exact hp.2 j
    · rintro ⟨h0, hstep⟩
      refine ⟨Fin.init path, ?_, path (Fin.last (k + 1)), ?_, Fin.snoc_init_self path⟩
      · rw [mem_support_markovChainPMF]
        refine ⟨?_, fun j ↦ ?_⟩
        · simpa [Fin.init] using h0
        · simpa [Fin.init] using hstep j.castSucc
      · simpa [Fin.init] using hstep (Fin.last k)

/-- Full trajectory PMF for GREEDY starting from `G(n, m)` with independent uniform `q`-coloring. -/
noncomputable def greedyRunPMF (n m q : ℕ) (hm : m ≤ n.choose 2) (hq : 0 < q) :
    PMF (AlgRun n q) :=
  (graphPMF n m hm).bind fun G ↦
    (colorPMF n q hq).bind fun col ↦
      (markovChainPMF (greedyStepPMF col) (initState n q G) n).map fun path ↦
        (G, col, path)

theorem greedyRunPMF_def (n m q : ℕ) (hm : m ≤ n.choose 2) (hq : 0 < q) :
    greedyRunPMF n m q hm hq =
      (graphPMF n m hm).bind fun G ↦
        (colorPMF n q hq).bind fun col ↦
          (markovChainPMF (greedyStepPMF col) (initState n q G) n).map fun path ↦
            (G, col, path) := by rfl

/-- Full trajectory PMF for MODIFIED GREEDY starting from `G(n, m)` with independent uniform
`q`-coloring. -/
noncomputable def modGreedyRunPMF (n m q : ℕ) (hm : m ≤ n.choose 2) (hq : 0 < q) :
    PMF (AlgRun n q) :=
  (graphPMF n m hm).bind fun G ↦
    (colorPMF n q hq).bind fun col ↦
      (markovChainPMF (modGreedyStepPMF col) (initState n q G) n).map fun path ↦
        (G, col, path)

theorem modGreedyRunPMF_def (n m q : ℕ) (hm : m ≤ n.choose 2) (hq : 0 < q) :
    modGreedyRunPMF n m q hm hq =
      (graphPMF n m hm).bind fun G ↦
        (colorPMF n q hq).bind fun col ↦
          (markovChainPMF (modGreedyStepPMF col) (initState n q G) n).map fun path ↦
            (G, col, path) := by rfl

/-- Coupled trajectory PMF running GREEDY and MODIFIED GREEDY on the same `(G, col)`. -/
noncomputable def coupledRunPMF (n m q : ℕ) (hm : m ≤ n.choose 2) (hq : 0 < q) :
    PMF (CoupledAlgRun n q) :=
  (graphPMF n m hm).bind fun G ↦
    (colorPMF n q hq).bind fun col ↦
      (markovChainPMF (greedyStepPMF col) (initState n q G) n).bind fun pathG ↦
        (markovChainPMF (modGreedyStepPMF col) (initState n q G) n).map fun pathMG ↦
          (G, col, pathG, pathMG)

theorem coupledRunPMF_def (n m q : ℕ) (hm : m ≤ n.choose 2) (hq : 0 < q) :
    coupledRunPMF n m q hm hq =
      (graphPMF n m hm).bind fun G ↦
        (colorPMF n q hq).bind fun col ↦
          (markovChainPMF (greedyStepPMF col) (initState n q G) n).bind fun pathG ↦
            (markovChainPMF (modGreedyStepPMF col) (initState n q G) n).map fun pathMG ↦
              (G, col, pathG, pathMG) := by rfl

/-- Probability measure on `AlgRun n q` induced by GREEDY (zero outside the valid parameter range
`m ≤ n.choose 2 ∧ 0 < q`). -/
noncomputable def greedyMeasure (n m q : ℕ) : Measure (AlgRun n q) :=
  if h : m ≤ n.choose 2 ∧ 0 < q then
    (greedyRunPMF n m q h.1 h.2).toMeasure
  else
    0

/-- Probability measure on `AlgRun n q` induced by MODIFIED GREEDY (zero outside
`m ≤ n.choose 2 ∧ 0 < q`). -/
noncomputable def modGreedyMeasure (n m q : ℕ) : Measure (AlgRun n q) :=
  if h : m ≤ n.choose 2 ∧ 0 < q then
    (modGreedyRunPMF n m q h.1 h.2).toMeasure
  else
    0

/-- Coupled probability measure on `CoupledAlgRun n q` running both algorithms on the same
`(G, col)`. -/
noncomputable def coupledMeasure (n m q : ℕ) : Measure (CoupledAlgRun n q) :=
  if h : m ≤ n.choose 2 ∧ 0 < q then
    (coupledRunPMF n m q h.1 h.2).toMeasure
  else
    0

theorem greedyMeasure_eq_toMeasure {n m q : ℕ} (hm : m ≤ n.choose 2) (hq : 0 < q) :
    greedyMeasure n m q = (greedyRunPMF n m q hm hq).toMeasure := by
  simp [greedyMeasure, hm, hq]

theorem modGreedyMeasure_eq_toMeasure {n m q : ℕ} (hm : m ≤ n.choose 2) (hq : 0 < q) :
    modGreedyMeasure n m q = (modGreedyRunPMF n m q hm hq).toMeasure := by
  simp [modGreedyMeasure, hm, hq]

theorem coupledMeasure_eq_toMeasure {n m q : ℕ} (hm : m ≤ n.choose 2) (hq : 0 < q) :
    coupledMeasure n m q = (coupledRunPMF n m q hm hq).toMeasure := by
  simp [coupledMeasure, hm, hq]

/-- `greedyMeasure n m q` is a probability measure whenever `m ≤ n.choose 2` and `0 < q`. -/
theorem isProbabilityMeasure_greedyMeasure {n m q : ℕ} (hm : m ≤ n.choose 2) (hq : 0 < q) :
    IsProbabilityMeasure (greedyMeasure n m q) := by
  rw [greedyMeasure_eq_toMeasure hm hq]
  exact PMF.toMeasure.isProbabilityMeasure _

/-- `modGreedyMeasure n m q` is a probability measure whenever `m ≤ n.choose 2` and `0 < q`. -/
theorem isProbabilityMeasure_modGreedyMeasure {n m q : ℕ} (hm : m ≤ n.choose 2) (hq : 0 < q) :
    IsProbabilityMeasure (modGreedyMeasure n m q) := by
  rw [modGreedyMeasure_eq_toMeasure hm hq]
  exact PMF.toMeasure.isProbabilityMeasure _

/-- `coupledMeasure n m q` is a probability measure whenever `m ≤ n.choose 2` and `0 < q`. -/
theorem isProbabilityMeasure_coupledMeasure {n m q : ℕ} (hm : m ≤ n.choose 2) (hq : 0 < q) :
    IsProbabilityMeasure (coupledMeasure n m q) := by
  rw [coupledMeasure_eq_toMeasure hm hq]
  exact PMF.toMeasure.isProbabilityMeasure _

private lemma pmf_map_const {α β : Type*} (p : PMF α) (b : β) :
    p.map (fun _ ↦ b) = PMF.pure b :=
  PMF.map_const p b

private lemma pmf_bind_const {α β : Type*} (p : PMF α) (q : PMF β) :
    p.bind (fun _ ↦ q) = q := by
  ext y
  simp

/-- The graph marginal of `greedyMeasure n m q` equals `SimpleGraph.uniformRandom (Fin n) m`. -/
theorem greedyMeasure_map_graph {n m q : ℕ} (hq : 0 < q) :
    (greedyMeasure n m q).map Prod.fst = SimpleGraph.uniformRandom (Fin n) m := by
  by_cases hm : m ≤ n.choose 2
  · rw [greedyMeasure_eq_toMeasure hm hq, PMF.toMeasure_map Prod.fst _ measurable_fst,
      ← graphPMF_toMeasure n m hm]
    congr 1
    simp only [greedyRunPMF, PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const,
      pmf_bind_const, PMF.bind_pure]
  · simp only [greedyMeasure, hm, false_and, ↓reduceDIte, Measure.map_zero]
    symm
    exact SimpleGraph.uniformRandom_eq_zero_of_lt
      (by simpa [Fintype.card_fin] using lt_of_not_ge hm)

/-- The graph marginal of `modGreedyMeasure n m q` equals `SimpleGraph.uniformRandom (Fin n) m`. -/
theorem modGreedyMeasure_map_graph {n m q : ℕ} (hq : 0 < q) :
    (modGreedyMeasure n m q).map Prod.fst = SimpleGraph.uniformRandom (Fin n) m := by
  by_cases hm : m ≤ n.choose 2
  · rw [modGreedyMeasure_eq_toMeasure hm hq, PMF.toMeasure_map Prod.fst _ measurable_fst,
      ← graphPMF_toMeasure n m hm]
    congr 1
    simp only [modGreedyRunPMF, PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const,
      pmf_bind_const, PMF.bind_pure]
  · simp only [modGreedyMeasure, hm, false_and, ↓reduceDIte, Measure.map_zero]
    symm
    exact SimpleGraph.uniformRandom_eq_zero_of_lt
      (by simpa [Fintype.card_fin] using lt_of_not_ge hm)

/-- The GREEDY marginal of `coupledMeasure n m q` equals `greedyMeasure n m q`. -/
theorem coupledMeasure_map_greedy (n m q : ℕ) :
    (coupledMeasure n m q).map (fun ω ↦ (ω.1, ω.2.1, ω.2.2.1)) = greedyMeasure n m q := by
  by_cases h : m ≤ n.choose 2 ∧ 0 < q
  · have hm : Measurable (fun ω : CoupledAlgRun n q ↦ (ω.1, ω.2.1, ω.2.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd |>.prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    rw [coupledMeasure_eq_toMeasure h.1 h.2, greedyMeasure_eq_toMeasure h.1 h.2,
      PMF.toMeasure_map _ _ hm]
    congr 1
    simp only [coupledRunPMF, greedyRunPMF, PMF.map_bind, PMF.map_comp, Function.comp_def,
      pmf_map_const]
    rfl
  · simp [coupledMeasure, greedyMeasure, h]

/-- The MODIFIED GREEDY marginal of `coupledMeasure n m q` equals `modGreedyMeasure n m q`. -/
theorem coupledMeasure_map_modGreedy (n m q : ℕ) :
    (coupledMeasure n m q).map (fun ω ↦ (ω.1, ω.2.1, ω.2.2.2)) = modGreedyMeasure n m q := by
  by_cases h : m ≤ n.choose 2 ∧ 0 < q
  · have hm : Measurable (fun ω : CoupledAlgRun n q ↦ (ω.1, ω.2.1, ω.2.2.2)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd |>.prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    rw [coupledMeasure_eq_toMeasure h.1 h.2, modGreedyMeasure_eq_toMeasure h.1 h.2,
      PMF.toMeasure_map _ _ hm]
    congr 1
    simp only [coupledRunPMF, modGreedyRunPMF, PMF.map_bind, PMF.map_comp, Function.comp_def,
      pmf_bind_const]
  · simp [coupledMeasure, modGreedyMeasure, h]

/-! ### 5. Trajectory Observables and Parameter Scalings -/

/-- State at step `t` (clamped at `n`) along a run `ω`. -/
def runState {n q : ℕ} (ω : AlgRun n q) (t : ℕ) : AlgState n q :=
  ω.2.2 ⟨min t n, Nat.lt_succ_of_le (Nat.min_le_right t n)⟩

/-- Number of remaining edges `μ(t)` at step `t`. -/
def edgeCount {n q : ℕ} (ω : AlgRun n q) (t : ℕ) : ℕ :=
  (runState ω t).edges.card

/-- Number of remaining vertices `ν(t)` at step `t`. -/
def vertCount {n q : ℕ} (ω : AlgRun n q) (t : ℕ) : ℕ :=
  (runState ω t).verts.card

/-- Number of remaining unused colors `q(t)` at step `t`. -/
def colorCount {n q : ℕ} (ω : AlgRun n q) (t : ℕ) : ℕ :=
  (runState ω t).colors.card

/-- Number of matching edges selected up to step `t`. -/
def matchingCount {n q : ℕ} (ω : AlgRun n q) (t : ℕ) : ℕ :=
  (runState ω t).matching.card

/-- Size `μ` of the final rainbow matching output by the algorithm. -/
def finalMatchingSize {n q : ℕ} (ω : AlgRun n q) : ℕ :=
  matchingCount ω n

/-- Edge count scaling `m = ⌊c n / 2⌋` (`main.tex:226`). -/
noncomputable def mOf (c : ℝ) (n : ℕ) : ℕ :=
  ⌊c * n / 2⌋₊

/-- Color count scaling `q = ⌊κ n⌋` (`main.tex:250,280`). -/
noncomputable def qOf (κ : ℝ) (n : ℕ) : ℕ :=
  ⌊κ * n⌋₊

theorem runState_def {n q : ℕ} (ω : AlgRun n q) (t : ℕ) :
    runState ω t = ω.2.2 ⟨min t n, Nat.lt_succ_of_le (Nat.min_le_right t n)⟩ := by rfl

@[simp]
theorem edgeCount_eq {n q : ℕ} (ω : AlgRun n q) (t : ℕ) :
    edgeCount ω t = (runState ω t).edges.card := by rfl

@[simp]
theorem vertCount_eq {n q : ℕ} (ω : AlgRun n q) (t : ℕ) :
    vertCount ω t = (runState ω t).verts.card := by rfl

@[simp]
theorem colorCount_eq {n q : ℕ} (ω : AlgRun n q) (t : ℕ) :
    colorCount ω t = (runState ω t).colors.card := by rfl

@[simp]
theorem matchingCount_eq {n q : ℕ} (ω : AlgRun n q) (t : ℕ) :
    matchingCount ω t = (runState ω t).matching.card := by rfl

@[simp]
theorem finalMatchingSize_eq {n q : ℕ} (ω : AlgRun n q) :
    finalMatchingSize ω = matchingCount ω n := by rfl

theorem mOf_def (c : ℝ) (n : ℕ) : mOf c n = ⌊c * n / 2⌋₊ := by rfl

theorem qOf_def (κ : ℝ) (n : ℕ) : qOf κ n = ⌊κ * n⌋₊ := by rfl

/-! ### 6. Deterministic Invariants -/

/-- Validity invariant for an algorithm state `s` relative to `(G, col)`: remaining edges are
non-diagonal edges of `G` with endpoints in `s.verts` and colors in `s.colors`; `s.matching` is a
rainbow matching in `G` whose endpoints are disjoint from `s.verts` and whose colors are disjoint
from `s.colors`. -/
structure ValidState {n q : ℕ} (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Fin q)
    (s : AlgState n q) : Prop where
  edges_subset : ∀ e ∈ s.edges, e ∈ G.edgeSet
  endpoints_mem : ∀ e ∈ s.edges, ∀ v ∈ e, v ∈ s.verts
  colors_mem : ∀ e ∈ s.edges, col e ∈ s.colors
  matching_isRainbowMatching : IsRainbowMatching G col s.matching
  verts_disjoint : ∀ e ∈ s.matching, ∀ v ∈ e, v ∉ s.verts
  colors_disjoint : ∀ e ∈ s.matching, col e ∉ s.colors

private lemma validState_init {n q : ℕ} (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Fin q) :
    ValidState G col (initState n q G) where
  edges_subset _ he := mem_initState_edges.mp he
  endpoints_mem _ _ _ _ := Finset.mem_univ _
  colors_mem _ _ := Finset.mem_univ _
  matching_isRainbowMatching := isRainbowMatching_empty G col
  verts_disjoint _ he := by simp at he
  colors_disjoint _ he := by simp at he

private lemma validState_removeEdgeAndColor {n q : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Fin q} {s : AlgState n q} (hs : ValidState G col s)
    {e : Sym2 (Fin n)} (he : e ∈ s.edges) :
    ValidState G col (removeEdgeAndColor col s e) where
  edges_subset f hf := hs.edges_subset f (Finset.mem_filter.mp hf).1
  endpoints_mem f hf v hv := (Finset.mem_filter.mp hf).2.1 v hv
  colors_mem f hf := by
    rcases Finset.mem_filter.mp hf with ⟨hfs, _, hcol⟩
    exact Finset.mem_erase.mpr ⟨hcol, hs.colors_mem f hfs⟩
  matching_isRainbowMatching := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro f hf
      rw [removeEdgeAndColor_matching] at hf
      rcases Finset.mem_insert.mp hf with hfe | hf
      · exact hfe ▸ hs.edges_subset e he
      · exact hs.matching_isRainbowMatching.1.1 f hf
    · intro f₁ hf₁ f₂ hf₂ hne v ⟨hv₁, hv₂⟩
      rw [removeEdgeAndColor_matching] at hf₁ hf₂
      rcases Finset.mem_insert.mp hf₁ with h1 | hf₁ <;>
        rcases Finset.mem_insert.mp hf₂ with h2 | hf₂
      · exact hne (h1.trans h2.symm)
      · exact hs.verts_disjoint f₂ hf₂ v hv₂ (hs.endpoints_mem e he v (h1 ▸ hv₁))
      · exact hs.verts_disjoint f₁ hf₁ v hv₁ (hs.endpoints_mem e he v (h2 ▸ hv₂))
      · exact hs.matching_isRainbowMatching.1.2 f₁ hf₁ f₂ hf₂ hne v ⟨hv₁, hv₂⟩
    · intro f₁ hf₁ f₂ hf₂ hcol
      simp only [removeEdgeAndColor_matching, Finset.coe_insert, Set.mem_insert_iff,
        Finset.mem_coe] at hf₁ hf₂
      rcases hf₁ with h1 | hf₁ <;> rcases hf₂ with h2 | hf₂
      · exact h1.trans h2.symm
      · exact absurd ((h1 ▸ hcol) ▸ hs.colors_mem e he) (hs.colors_disjoint f₂ hf₂)
      · exact absurd ((h2 ▸ hcol).symm ▸ hs.colors_mem e he) (hs.colors_disjoint f₁ hf₁)
      · exact hs.matching_isRainbowMatching.2 hf₁ hf₂ hcol
  verts_disjoint f hf v hv hv' := by
    rcases Finset.mem_filter.mp hv' with ⟨hvs, hvne⟩
    rw [removeEdgeAndColor_matching] at hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact hvne hv
    · exact hs.verts_disjoint f hf v hv hvs
  colors_disjoint f hf hcf := by
    rcases Finset.mem_erase.mp hcf with ⟨hneq, hcs⟩
    rw [removeEdgeAndColor_matching] at hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact hneq rfl
    · exact hs.colors_disjoint f hf hcs

private lemma validState_removeIsolatedVertex {n q : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Fin q} {s : AlgState n q} (hs : ValidState G col s)
    {v : Fin n} (hiso : ∀ e ∈ s.edges, v ∉ e) :
    ValidState G col (removeIsolatedVertex s v) where
  edges_subset := hs.edges_subset
  endpoints_mem e he w hw := by
    refine Finset.mem_erase.mpr ⟨?_, hs.endpoints_mem e he w hw⟩
    rintro rfl
    exact hiso e he hw
  colors_mem := hs.colors_mem
  matching_isRainbowMatching := hs.matching_isRainbowMatching
  verts_disjoint e he w hw hw' := hs.verts_disjoint e he w hw (Finset.mem_of_mem_erase hw')
  colors_disjoint := hs.colors_disjoint

private lemma card_verts_removeEdgeAndColor {n q : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Fin q} {s : AlgState n q} (hs : ValidState G col s)
    {e : Sym2 (Fin n)} (he : e ∈ s.edges) :
    (removeEdgeAndColor col s e).verts.card + 2 = s.verts.card := by
  have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (hs.edges_subset e he)
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
  have hu : u ∈ s.verts := hs.endpoints_mem s(u, v) he u (Sym2.mem_mk_left u v)
  have hv : v ∈ s.verts := hs.endpoints_mem s(u, v) he v (Sym2.mem_mk_right u v)
  have hfilt : s.verts.filter (fun w ↦ w ∉ s(u, v)) = (s.verts.erase u).erase v := by
    ext w
    simp [and_comm, and_left_comm, and_assoc, ne_comm]
  have hv' : v ∈ s.verts.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  rw [removeEdgeAndColor_verts, hfilt]
  have h1 := Finset.card_erase_add_one hv'
  have h2 := Finset.card_erase_add_one hu
  omega

private lemma card_colors_removeEdgeAndColor {n q : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Fin q} {s : AlgState n q} (hs : ValidState G col s)
    {e : Sym2 (Fin n)} (he : e ∈ s.edges) :
    (removeEdgeAndColor col s e).colors.card + 1 = s.colors.card :=
  Finset.card_erase_add_one (hs.colors_mem e he)

private lemma card_matching_removeEdgeAndColor {n q : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Fin q} {s : AlgState n q} (hs : ValidState G col s)
    {e : Sym2 (Fin n)} (he : e ∈ s.edges) :
    (removeEdgeAndColor col s e).matching.card = s.matching.card + 1 := by
  have hnotmem : e ∉ s.matching := fun hm ↦ hs.colors_disjoint e hm (hs.colors_mem e he)
  simp [hnotmem]

private lemma card_edges_removeEdgeAndColor_lt {n q : ℕ} {col : Sym2 (Fin n) → Fin q}
    {s : AlgState n q} {e : Sym2 (Fin n)} (he : e ∈ s.edges) :
    (removeEdgeAndColor col s e).edges.card + 1 ≤ s.edges.card := by
  have hss : (removeEdgeAndColor col s e).edges ⊂ s.edges := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
    have := heq ▸ he
    simp at this
  exact Finset.card_lt_card hss

private lemma two_le_card_verts_of_edges_nonempty {n q : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Fin q} {s : AlgState n q} (hs : ValidState G col s)
    (hne : s.edges.Nonempty) :
    2 ≤ s.verts.card := by
  rcases hne with ⟨e, he⟩
  have := card_verts_removeEdgeAndColor hs he
  omega

/-- Initial and transition properties for every run in the support of `greedyRunPMF`. -/
theorem greedy_support_props {n m q : ℕ} {hm : m ≤ n.choose 2} {hq : 0 < q}
    {ω : AlgRun n q} (hω : ω ∈ (greedyRunPMF n m q hm hq).support) :
    ω.1.edgeSet.ncard = m ∧
      runState ω 0 = initState n q ω.1 ∧
      ∀ t < n, runState ω (t + 1) ∈ (greedyStepPMF ω.2.1 (runState ω t)).support := by
  rcases ω with ⟨G, col, path⟩
  simp only [greedyRunPMF, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image,
    exists_prop] at hω
  rcases hω with ⟨G', hG', col', _, path', hpath', heq⟩
  injection heq with hGeq hrest
  injection hrest with hcoleq hpatheq
  subst hGeq hcoleq hpatheq
  rw [graphPMF, support_uniformFinsetPMF, Finset.mem_coe, mem_graphFinset] at hG'
  rw [mem_support_markovChainPMF] at hpath'
  refine ⟨hG', ?_, fun t ht ↦ ?_⟩
  · simpa [runState] using hpath'.1
  · have hmin1 : min t n = t := Nat.min_eq_left ht.le
    have hmin2 : min (t + 1) n = t + 1 := Nat.min_eq_left ht
    have hi := hpath'.2 ⟨t, ht⟩
    simpa [runState, hmin1, hmin2] using hi

/-- Initial and transition properties for every run in the support of `modGreedyRunPMF`. -/
theorem modGreedy_support_props {n m q : ℕ} {hm : m ≤ n.choose 2} {hq : 0 < q}
    {ω : AlgRun n q} (hω : ω ∈ (modGreedyRunPMF n m q hm hq).support) :
    ω.1.edgeSet.ncard = m ∧
      runState ω 0 = initState n q ω.1 ∧
      ∀ t < n, runState ω (t + 1) ∈ (modGreedyStepPMF ω.2.1 (runState ω t)).support := by
  rcases ω with ⟨G, col, path⟩
  simp only [modGreedyRunPMF, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image,
    exists_prop] at hω
  rcases hω with ⟨G', hG', col', _, path', hpath', heq⟩
  injection heq with hGeq hrest
  injection hrest with hcoleq hpatheq
  subst hGeq hcoleq hpatheq
  rw [graphPMF, support_uniformFinsetPMF, Finset.mem_coe, mem_graphFinset] at hG'
  rw [mem_support_markovChainPMF] at hpath'
  refine ⟨hG', ?_, fun t ht ↦ ?_⟩
  · simpa [runState] using hpath'.1
  · have hmin1 : min t n = t := Nat.min_eq_left ht.le
    have hmin2 : min (t + 1) n = t + 1 := Nat.min_eq_left ht
    have hi := hpath'.2 ⟨t, ht⟩
    simpa [runState, hmin1, hmin2] using hi

/-- Case split on transitions in the support of `greedyStepPMF`. -/
theorem mem_support_greedyStepPMF {n q : ℕ} {col : Sym2 (Fin n) → Fin q}
    {s s' : AlgState n q} (hs' : s' ∈ (greedyStepPMF col s).support) :
    (s.edges = ∅ ∧ s' = s) ∨ (∃ e ∈ s.edges, s' = removeEdgeAndColor col s e) := by
  by_cases hE : s.edges.Nonempty
  · rw [greedyStepPMF_of_nonempty col hE, PMF.support_map, support_uniformFinsetPMF] at hs'
    rcases hs' with ⟨e, he, rfl⟩
    exact Or.inr ⟨e, he, rfl⟩
  · have hempty : s.edges = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    rw [greedyStepPMF_of_empty col hempty, PMF.support_pure] at hs'
    exact Or.inl ⟨hempty, hs'⟩

/-- Case split on transitions in the support of `modGreedyStepPMF` from a valid state. -/
theorem mem_support_modGreedyStepPMF {n q : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Fin q} {s s' : AlgState n q} (hvalid : ValidState G col s)
    (hs' : s' ∈ (modGreedyStepPMF col s).support) :
    (s.edges = ∅ ∧ s' = s) ∨
    (∃ e ∈ s.edges, s' = removeEdgeAndColor col s e) ∨
    (∃ v ∈ s.verts, (∀ e ∈ s.edges, v ∉ e) ∧ s' = removeIsolatedVertex s v) := by
  by_cases hE : s.edges.Nonempty
  · have hV : s.verts.Nonempty := by
      rw [← Finset.card_pos]
      have := two_le_card_verts_of_edges_nonempty hvalid hE
      omega
    rw [modGreedyStepPMF_of_nonempty col hE hV, PMF.support_bind] at hs'
    simp only [Set.mem_iUnion, support_uniformFinsetPMF, Finset.mem_coe, exists_prop] at hs'
    rcases hs' with ⟨v, hv, hs'⟩
    by_cases hinc : (s.edges.filter (fun e ↦ v ∈ e)).Nonempty
    · simp only [hinc, ↓reduceDIte, PMF.support_map, support_uniformFinsetPMF] at hs'
      rcases hs' with ⟨e, he, rfl⟩
      exact Or.inr (Or.inl ⟨e, (Finset.mem_filter.mp he).1, rfl⟩)
    · simp only [hinc, ↓reduceDIte, PMF.support_pure] at hs'
      have hiso : ∀ e ∈ s.edges, v ∉ e := by
        intro e he hve
        exact hinc ⟨e, Finset.mem_filter.mpr ⟨he, hve⟩⟩
      exact Or.inr (Or.inr ⟨v, hv, hiso, hs'⟩)
  · have hempty : s.edges = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    rw [modGreedyStepPMF_of_empty col hempty, PMF.support_pure] at hs'
    exact Or.inl ⟨hempty, hs'⟩

/-- Every state along a trajectory in the support of GREEDY satisfies `ValidState`. -/
theorem greedy_validState {n m q : ℕ} {hm : m ≤ n.choose 2} {hq : 0 < q}
    {ω : AlgRun n q} (hω : ω ∈ (greedyRunPMF n m q hm hq).support) (t : ℕ) :
    ValidState ω.1 ω.2.1 (runState ω t) := by
  have ⟨_, h0, hstep⟩ := greedy_support_props hω
  suffices ∀ k ≤ n, ValidState ω.1 ω.2.1 (runState ω k) by
    have hcl : runState ω t = runState ω (min t n) := by simp [runState]
    rw [hcl]
    exact this (min t n) (Nat.min_le_right t n)
  intro k hk
  induction k with
  | zero =>
    rw [h0]
    exact validState_init ω.1 ω.2.1
  | succ k ih =>
    have hvk := ih (Nat.le_of_succ_le hk)
    rcases mem_support_greedyStepPMF (hstep k hk) with ⟨_, heq⟩ | ⟨e, he, heq⟩
    · rw [heq]; exact hvk
    · rw [heq]; exact validState_removeEdgeAndColor hvk he

/-- The final matching output by GREEDY is always a rainbow matching in `G`. -/
theorem greedy_output_isRainbowMatching {n m q : ℕ} {hm : m ≤ n.choose 2} {hq : 0 < q}
    {ω : AlgRun n q} (hω : ω ∈ (greedyRunPMF n m q hm hq).support) :
    IsRainbowMatching ω.1 ω.2.1 (runState ω n).matching :=
  (greedy_validState hω n).matching_isRainbowMatching

/-- Before GREEDY stops, at step `t ≤ n` with active edges remaining, `ν(t) + 2t = n`,
`|M(t)| = t`, and `q(t) + t = q`. -/
theorem greedy_before_stop {n m q : ℕ} {hm : m ≤ n.choose 2} {hq : 0 < q}
    {ω : AlgRun n q} (hω : ω ∈ (greedyRunPMF n m q hm hq).support)
    {t : ℕ} (ht : t ≤ n) (hne : (runState ω t).edges.Nonempty) :
    vertCount ω t + 2 * t = n ∧ matchingCount ω t = t ∧ colorCount ω t + t = q := by
  have ⟨_, h0, hstep⟩ := greedy_support_props hω
  induction t with
  | zero =>
    simp [vertCount, matchingCount, colorCount, h0]
  | succ k ih =>
    have hvk := greedy_validState hω k
    rcases mem_support_greedyStepPMF (hstep k ht) with ⟨hempty, heq⟩ | ⟨e, he, heq⟩
    · exfalso
      rw [heq, hempty] at hne
      exact Finset.not_nonempty_empty hne
    · have ⟨hv, hm_eq, hcol⟩ := ih (Nat.le_of_succ_le ht) ⟨e, he⟩
      have hvc := card_verts_removeEdgeAndColor hvk he
      have hmc := card_matching_removeEdgeAndColor hvk he
      have hcc := card_colors_removeEdgeAndColor hvk he
      simp only [vertCount, matchingCount, colorCount, heq] at *
      omega

/-- GREEDY always terminates (no active edges remain) by step `n`. -/
theorem greedy_terminated {n m q : ℕ} {hm : m ≤ n.choose 2} {hq : 0 < q}
    {ω : AlgRun n q} (hω : ω ∈ (greedyRunPMF n m q hm hq).support) :
    (runState ω n).edges = ∅ := by
  by_contra h
  have hne : (runState ω n).edges.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
  have h2 := two_le_card_verts_of_edges_nonempty (greedy_validState hω n) hne
  have ⟨hv, _, _⟩ := greedy_before_stop hω le_rfl hne
  simp only [vertCount] at hv
  omega

/-- Deterministic bounds on the final GREEDY matching size from step `t`:
`t ≤ μ ≤ t + μ(t)`. -/
theorem greedy_finalMatchingSize_bounds {n m q : ℕ} {hm : m ≤ n.choose 2} {hq : 0 < q}
    {ω : AlgRun n q} (hω : ω ∈ (greedyRunPMF n m q hm hq).support)
    {t : ℕ} (ht : t ≤ n) (hne : (runState ω t).edges.Nonempty) :
    t ≤ finalMatchingSize ω ∧ finalMatchingSize ω ≤ t + edgeCount ω t := by
  have ⟨_, _, hstep⟩ := greedy_support_props hω
  have hmono : ∀ k, t ≤ k → k ≤ n →
      matchingCount ω t ≤ matchingCount ω k ∧
        matchingCount ω k + edgeCount ω k ≤ matchingCount ω t + edgeCount ω t := by
    intro k htk hkn
    induction k, htk using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ k htk ih =>
      have ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hkn)
      have hvk := greedy_validState hω k
      rcases mem_support_greedyStepPMF (hstep k hkn) with ⟨_, heq⟩ | ⟨e, he, heq⟩
      · simp only [matchingCount, edgeCount, heq] at *
        exact ⟨ih1, ih2⟩
      · have hmc := card_matching_removeEdgeAndColor hvk he
        have hec := card_edges_removeEdgeAndColor_lt (col := ω.2.1) he
        simp only [matchingCount, edgeCount, heq] at *
        omega
  have ⟨h1, h2⟩ := hmono n ht le_rfl
  have ⟨_, hmt, _⟩ := greedy_before_stop hω ht hne
  rw [finalMatchingSize_eq]
  rw [hmt] at h1 h2
  omega

/-- Every state along a trajectory in the support of MODIFIED GREEDY satisfies `ValidState`. -/
theorem modGreedy_validState {n m q : ℕ} {hm : m ≤ n.choose 2} {hq : 0 < q}
    {ω : AlgRun n q} (hω : ω ∈ (modGreedyRunPMF n m q hm hq).support) (t : ℕ) :
    ValidState ω.1 ω.2.1 (runState ω t) := by
  have ⟨_, h0, hstep⟩ := modGreedy_support_props hω
  suffices ∀ k ≤ n, ValidState ω.1 ω.2.1 (runState ω k) by
    have hcl : runState ω t = runState ω (min t n) := by simp [runState]
    rw [hcl]
    exact this (min t n) (Nat.min_le_right t n)
  intro k hk
  induction k with
  | zero =>
    rw [h0]
    exact validState_init ω.1 ω.2.1
  | succ k ih =>
    have hvk := ih (Nat.le_of_succ_le hk)
    rcases mem_support_modGreedyStepPMF hvk (hstep k hk) with
      ⟨_, heq⟩ | ⟨e, he, heq⟩ | ⟨v, _, hiso, heq⟩
    · rw [heq]; exact hvk
    · rw [heq]; exact validState_removeEdgeAndColor hvk he
    · rw [heq]; exact validState_removeIsolatedVertex hvk hiso

/-- The final matching output by MODIFIED GREEDY is always a rainbow matching in `G`. -/
theorem modGreedy_output_isRainbowMatching {n m q : ℕ} {hm : m ≤ n.choose 2} {hq : 0 < q}
    {ω : AlgRun n q} (hω : ω ∈ (modGreedyRunPMF n m q hm hq).support) :
    IsRainbowMatching ω.1 ω.2.1 (runState ω n).matching :=
  (modGreedy_validState hω n).matching_isRainbowMatching

/-- Before MODIFIED GREEDY stops, at step `t ≤ n` with active edges remaining,
`ν(t) + t + |M(t)| = n`, `q(t) + |M(t)| = q`, and `q(t) + n = t + ν(t) + q` (`\eqref{qt}`). -/
theorem modGreedy_before_stop {n m q : ℕ} {hm : m ≤ n.choose 2} {hq : 0 < q}
    {ω : AlgRun n q} (hω : ω ∈ (modGreedyRunPMF n m q hm hq).support)
    {t : ℕ} (ht : t ≤ n) (hne : (runState ω t).edges.Nonempty) :
    vertCount ω t + t + matchingCount ω t = n ∧
      colorCount ω t + matchingCount ω t = q ∧
      colorCount ω t + n = t + vertCount ω t + q := by
  have ⟨_, h0, hstep⟩ := modGreedy_support_props hω
  induction t with
  | zero =>
    simp [vertCount, matchingCount, colorCount, h0]
    omega
  | succ k ih =>
    have hvk := modGreedy_validState hω k
    rcases mem_support_modGreedyStepPMF hvk (hstep k ht) with
      ⟨hempty, heq⟩ | ⟨e, he, heq⟩ | ⟨v, hv, _, heq⟩
    · exfalso
      rw [heq, hempty] at hne
      exact Finset.not_nonempty_empty hne
    · have ⟨hv_eq, hcol_eq, _⟩ := ih (Nat.le_of_succ_le ht) ⟨e, he⟩
      have hvc := card_verts_removeEdgeAndColor hvk he
      have hmc := card_matching_removeEdgeAndColor hvk he
      have hcc := card_colors_removeEdgeAndColor hvk he
      simp only [vertCount, matchingCount, colorCount, heq] at *
      omega
    · have hne_k : (runState ω k).edges.Nonempty := by
        simpa [heq] using hne
      have ⟨hv_eq, hcol_eq, _⟩ := ih (Nat.le_of_succ_le ht) hne_k
      have hvc : (removeIsolatedVertex (runState ω k) v).verts.card + 1 =
          (runState ω k).verts.card :=
        Finset.card_erase_add_one hv
      simp only [vertCount, matchingCount, colorCount, heq, removeIsolatedVertex_matching,
        removeIsolatedVertex_colors] at *
      omega

/-- MODIFIED GREEDY always terminates (no active edges remain) by step `n`. -/
theorem modGreedy_terminated {n m q : ℕ} {hm : m ≤ n.choose 2} {hq : 0 < q}
    {ω : AlgRun n q} (hω : ω ∈ (modGreedyRunPMF n m q hm hq).support) :
    (runState ω n).edges = ∅ := by
  by_contra h
  have hne : (runState ω n).edges.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
  have h2 := two_le_card_verts_of_edges_nonempty (modGreedy_validState hω n) hne
  have ⟨hv, _, _⟩ := modGreedy_before_stop hω le_rfl hne
  simp only [vertCount] at hv
  omega

/-- Deterministic bounds on the final MODIFIED GREEDY matching size from any step `t ≤ n`:
`|M(t)| ≤ μ` and `2 μ ≤ 2 |M(t)| + ν(t)`. -/
theorem modGreedy_finalMatchingSize_bounds {n m q : ℕ} {hm : m ≤ n.choose 2} {hq : 0 < q}
    {ω : AlgRun n q} (hω : ω ∈ (modGreedyRunPMF n m q hm hq).support)
    {t : ℕ} (ht : t ≤ n) :
    matchingCount ω t ≤ finalMatchingSize ω ∧
      2 * finalMatchingSize ω ≤ 2 * matchingCount ω t + vertCount ω t := by
  have ⟨_, _, hstep⟩ := modGreedy_support_props hω
  have hmono : ∀ k, t ≤ k → k ≤ n →
      matchingCount ω t ≤ matchingCount ω k ∧
        2 * matchingCount ω k + vertCount ω k ≤ 2 * matchingCount ω t + vertCount ω t := by
    intro k htk hkn
    induction k, htk using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ k htk ih =>
      have ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hkn)
      have hvk := modGreedy_validState hω k
      rcases mem_support_modGreedyStepPMF hvk (hstep k hkn) with
        ⟨_, heq⟩ | ⟨e, he, heq⟩ | ⟨v, hv, _, heq⟩
      · simp only [matchingCount, vertCount, heq] at *
        exact ⟨ih1, ih2⟩
      · have hmc := card_matching_removeEdgeAndColor hvk he
        have hvc := card_verts_removeEdgeAndColor hvk he
        simp only [matchingCount, vertCount, heq] at *
        omega
      · have hvc : (removeIsolatedVertex (runState ω k) v).verts.card + 1 =
            (runState ω k).verts.card :=
          Finset.card_erase_add_one hv
        simp only [matchingCount, vertCount, heq, removeIsolatedVertex_matching] at *
        omega
  have ⟨h1, h2⟩ := hmono n ht le_rfl
  rw [finalMatchingSize_eq]
  omega

/-! ### 7. Conjecture (`main.tex:311`) -/

/-- Conjecture (`main.tex:311`): for every `c > 0` and `κ > 0`, with high probability the rainbow
matching produced by GREEDY has size at most that produced by MODIFIED GREEDY. -/
def greedyLeModifiedGreedyConjecture : Prop :=
  ∀ c κ : ℝ, 0 < c → 0 < κ →
    Filter.Tendsto
      (fun n ↦ (coupledMeasure n (mOf c n) (qOf κ n)).real
        {ω | (ω.2.2.1 ⟨n, Nat.lt_succ_self n⟩).matching.card ≤
             (ω.2.2.2 ⟨n, Nat.lt_succ_self n⟩).matching.card})
      Filter.atTop (nhds 1)

/-- Definitional unfolding of `greedyLeModifiedGreedyConjecture`. -/
theorem greedyLeModifiedGreedyConjecture_def :
    greedyLeModifiedGreedyConjecture ↔
      ∀ c κ : ℝ, 0 < c → 0 < κ →
        Filter.Tendsto
          (fun n ↦ (coupledMeasure n (mOf c n) (qOf κ n)).real
            {ω | (ω.2.2.1 ⟨n, Nat.lt_succ_self n⟩).matching.card ≤
                 (ω.2.2.2 ⟨n, Nat.lt_succ_self n⟩).matching.card})
          Filter.atTop (nhds 1) :=
  Iff.rfl

end Papers.arxiv_2307_00657
