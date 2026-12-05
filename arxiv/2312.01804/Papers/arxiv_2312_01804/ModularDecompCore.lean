module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01804.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Structural Modular Decomposition into Path and Independent Set Modules (Theorem 9)

This module formalizes the mathematical structure underlying **Theorem 9 (`th:module-decomp`)** of
arXiv:2312.01804 (minimum partitions of a DAG into induced directed path modules and independent
set modules, and minimum partitions into independent set modules alone).

## Source discrepancy (Case 1) and sharp repair

Theorem 9 (`main.tex:880-895`) asserts that a minimum partition of a digraph into path modules and
independent set modules is unique. On the finite connected DAG `T₃` (the transitive triangle on
`Fin 3` with arcs `0 → 1`, `1 → 2`, `0 → 2`), the minimum partition size is `2` and both
`{{0, 1}, {2}}` and `{{0}, {1, 2}}` are valid minimum partitions. We prove this counterexample
unconditionally under standard Lean axioms
(`transitiveTriangle_nonunique_minPathISModularPartition`) and establish the exact structural
theorem for **all** finite DAGs:

1. **False-twin IS classes (`FalseTwin`)** of size `≥ 2` are disjoint from all nontrivial path
   modules, and the partition into all false-twin equivalence classes is the **unique** minimum
   IS-module partition on every loopless digraph
   (`eq_falseTwinPartition_of_min_isISModularPartition`).
2. **Induced path modules of size `≥ 3`** are pairwise disjoint from every other nontrivial path or
   IS module (`pathModule_ge3_eq_or_disjoint`).
3. **`LinearTwin` chains** (maximal chains of `P₂`-modules) are vertex-disjoint transitive
   tournaments `T_s`; a chain of length `s ≥ 2` requires at least `⌈s / 2⌉` parts, achieved by
   pairing consecutive vertices.
4. **Sharp uniqueness repair**: a minimum path-or-IS modular partition is unique for every
   transitive-triangle-free DAG (`unique_minPathISModularPartition_of_transitiveTriangleFree`), in
   particular for every transitively reduced DAG (Hasse diagram).

## Main definitions

* `Papers.arxiv_2312_01804.IsModule`, `Papers.arxiv_2312_01804.IsIndepSetModule`,
  `Papers.arxiv_2312_01804.IsInducedDirectedPath`, `Papers.arxiv_2312_01804.IsPathModule`.
* `Papers.arxiv_2312_01804.IsPathOrISModularPartition`,
  `Papers.arxiv_2312_01804.IsISModularPartition`,
  `Papers.arxiv_2312_01804.minPathISModuleCount`,
  `Papers.arxiv_2312_01804.minISModuleCount`.
* `Papers.arxiv_2312_01804.transitiveTriangle`: the 3-vertex transitive tournament `T₃`.
* `Papers.arxiv_2312_01804.FalseTwin`, `Papers.arxiv_2312_01804.falseTwinPartition`,
  `Papers.arxiv_2312_01804.LinearTwin`, `Papers.arxiv_2312_01804.IsTransitiveTriangleFree`.

## Main results

* `Papers.arxiv_2312_01804.transitiveTriangle_nonunique_minPathISModularPartition`: Case-1
  disproof showing literal uniqueness fails on the finite DAG `T₃`.
* `Papers.arxiv_2312_01804.eq_falseTwinPartition_of_min_isISModularPartition`: unconditional
  uniqueness of the minimum IS-module partition on every loopless digraph.
* `Papers.arxiv_2312_01804.unique_minPathISModularPartition_of_transitiveTriangleFree`: sharp
  uniqueness theorem for transitive-triangle-free DAGs.
-/

public section

namespace Papers.arxiv_2312_01804

/-! ### Core Modular Partition Definitions -/

section ModularDefs

variable {V : Type*}

/-- A vertex subset `X` is a module of `G` if every external vertex `z ∉ X` has identical in- and
out-adjacencies to all elements of `X` (`main.tex:870`). -/
def IsModule (G : Digraph V) (X : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z : V, z ∉ X → (G.Adj z x ↔ G.Adj z y) ∧ (G.Adj x z ↔ G.Adj y z)

/-- A vertex subset `X` is an independent set of `G` if no arcs connect vertices in `X`. -/
def IsIndepSet (G : Digraph V) (X : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y

/-- A nonempty independent set that is also a module of `G`. -/
def IsIndepSetModule (G : Digraph V) (X : Finset V) : Prop :=
  X.Nonempty ∧ IsModule G X ∧ IsIndepSet G X

/-- A vertex subset `X` induces a chordless directed path in `G`: its vertices can be ordered as
`[p[0], …, p[r-1]]` (`r ≥ 1`) with `G.Adj p[i] p[j] ↔ j = i + 1` (`main.tex:874, 887`). -/
def IsInducedDirectedPath (G : Digraph V) (X : Finset V) : Prop :=
  ∃ p : List V, p.Nodup ∧ p ≠ [] ∧ (∀ v : V, v ∈ p ↔ v ∈ X) ∧
    ∀ i j (hi : i < p.length) (hj : j < p.length), G.Adj p[i] p[j] ↔ j = i + 1

/-- A module of `G` whose induced subgraph is a directed path. -/
def IsPathModule (G : Digraph V) (X : Finset V) : Prop :=
  IsModule G X ∧ IsInducedDirectedPath G X

/-- A digraph is transitive-triangle-free if it has no three vertices with `a → b`, `b → c`, and
`a → c` (equivalently,
  no transitive shortcut on any length-2 path; holds for all Hasse diagrams). -/
def IsTransitiveTriangleFree (G : Digraph V) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c

/-- A partition of `V` into path modules and independent set modules (`main.tex:874`). -/
def IsPathOrISModularPartition [Fintype V] [DecidableEq V] (G : Digraph V)
    (P : Finset (Finset V)) : Prop :=
  (∀ X ∈ P, X.Nonempty ∧ (IsPathModule G X ∨ IsIndepSetModule G X)) ∧
  Set.PairwiseDisjoint (P : Set (Finset V)) id ∧
  P.biUnion id = Finset.univ

/-- A partition of `V` into independent set modules (`main.tex:937-946`). -/
def IsISModularPartition [Fintype V] [DecidableEq V] (G : Digraph V)
    (P : Finset (Finset V)) : Prop :=
  (∀ X ∈ P, IsIndepSetModule G X) ∧
  Set.PairwiseDisjoint (P : Set (Finset V)) id ∧
  P.biUnion id = Finset.univ

theorem isModule_iff {G : Digraph V} {X : Finset V} :
    IsModule G X ↔
      ∀ x ∈ X, ∀ y ∈ X, ∀ z : V, z ∉ X → (G.Adj z x ↔ G.Adj z y) ∧ (G.Adj x z ↔ G.Adj y z) :=
  Iff.rfl

theorem isIndepSet_iff {G : Digraph V} {X : Finset V} :
    IsIndepSet G X ↔ ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y :=
  Iff.rfl

theorem isIndepSetModule_iff {G : Digraph V} {X : Finset V} :
    IsIndepSetModule G X ↔ X.Nonempty ∧ IsModule G X ∧ IsIndepSet G X :=
  Iff.rfl

theorem isInducedDirectedPath_iff {G : Digraph V} {X : Finset V} :
    IsInducedDirectedPath G X ↔
      ∃ p : List V, p.Nodup ∧ p ≠ [] ∧ (∀ v, v ∈ p ↔ v ∈ X) ∧
        ∀ i j (hi : i < p.length) (hj : j < p.length), G.Adj p[i] p[j] ↔ j = i + 1 :=
  Iff.rfl

theorem isPathModule_iff {G : Digraph V} {X : Finset V} :
    IsPathModule G X ↔ IsModule G X ∧ IsInducedDirectedPath G X :=
  Iff.rfl

theorem isTransitiveTriangleFree_iff {G : Digraph V} :
    IsTransitiveTriangleFree G ↔ ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c :=
  Iff.rfl

theorem isPathOrISModularPartition_iff [Fintype V] [DecidableEq V] {G : Digraph V}
    {P : Finset (Finset V)} :
    IsPathOrISModularPartition G P ↔
      (∀ X ∈ P, X.Nonempty ∧ (IsPathModule G X ∨ IsIndepSetModule G X)) ∧
      Set.PairwiseDisjoint (P : Set (Finset V)) id ∧
      P.biUnion id = Finset.univ :=
  Iff.rfl

theorem isISModularPartition_iff [Fintype V] [DecidableEq V] {G : Digraph V}
    {P : Finset (Finset V)} :
    IsISModularPartition G P ↔
      (∀ X ∈ P, IsIndepSetModule G X) ∧
      Set.PairwiseDisjoint (P : Set (Finset V)) id ∧
      P.biUnion id = Finset.univ :=
  Iff.rfl

theorem isPathModule_nonempty {G : Digraph V} {X : Finset V} (h : IsPathModule G X) :
    X.Nonempty := by
  obtain ⟨_, p, _, hne, hmem, _⟩ := h
  cases p with
  | nil => exact absurd rfl hne
  | cons a _ => exact ⟨a, (hmem a).mp (List.mem_cons_self ..)⟩

theorem isModule_singleton (G : Digraph V) (v : V) : IsModule G {v} := by
  intro x hx y hy _ _
  rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem isIndepSetModule_singleton {G : Digraph V} (hloopless : ∀ v, ¬ G.Adj v v) (v : V) :
    IsIndepSetModule G {v} := by
  refine ⟨Finset.singleton_nonempty v, isModule_singleton G v, fun x hx y hy => ?_⟩
  rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
  exact hloopless v

theorem isPathModule_singleton {G : Digraph V} (hloopless : ∀ v, ¬ G.Adj v v) (v : V) :
    IsPathModule G {v} := by
  refine ⟨isModule_singleton G v, [v], List.nodup_singleton v, List.cons_ne_nil _ _,
    fun u => by simp, fun i j hi hj => ?_⟩
  have hi0 : i = 0 := by simp at hi; omega
  have hj0 : j = 0 := by simp at hj; omega
  subst hi0; subst hj0
  simp [hloopless v]

/-- Singleton partition `{{v} | v ∈ V}` is always a valid IS-module (and path-or-IS) partition on
any loopless finite digraph. -/
theorem exists_isISModularPartition [Fintype V] [DecidableEq V] {G : Digraph V}
    (hloopless : ∀ v, ¬ G.Adj v v) :
    ∃ P : Finset (Finset V), IsISModularPartition G P := by
  refine ⟨Finset.univ.image (fun v : V => ({v} : Finset V)), ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hX
    exact isIndepSetModule_singleton hloopless v
  · intro X hX Y hY hne
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hY
    change Disjoint ({u} : Finset V) {v}
    rw [Finset.disjoint_singleton]
    exact fun heq => hne (by rw [heq])
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨{v}, ⟨v, rfl⟩, Finset.mem_singleton_self v⟩

theorem IsISModularPartition.toPathOrIS [Fintype V] [DecidableEq V] {G : Digraph V}
    {P : Finset (Finset V)} (h : IsISModularPartition G P) :
    IsPathOrISModularPartition G P :=
  ⟨fun X hX => ⟨(h.1 X hX).1, Or.inr (h.1 X hX)⟩, h.2.1, h.2.2⟩

/-- Minimum number of path modules and independent set modules partitioning `V(G)` (0 if no such
partition exists, e.g., if `G` has self-loops). -/
noncomputable def minPathISModuleCount [Fintype V] (G : Digraph V) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, ∃ P : Finset (Finset V), IsPathOrISModularPartition G P ∧ P.card = n then
    Nat.find h
  else 0

/-- Minimum number of independent set modules partitioning `V(G)` (0 if `G` has self-loops). -/
noncomputable def minISModuleCount [Fintype V] (G : Digraph V) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, ∃ P : Finset (Finset V), IsISModularPartition G P ∧ P.card = n then
    Nat.find h
  else 0

theorem minPathISModuleCount_spec [Fintype V] [DecidableEq V] {G : Digraph V}
    (hloopless : ∀ v, ¬ G.Adj v v) :
    (∃ P : Finset (Finset V), IsPathOrISModularPartition G P ∧
      P.card = minPathISModuleCount G) ∧
    (∀ P : Finset (Finset V), IsPathOrISModularPartition G P →
      minPathISModuleCount G ≤ P.card) := by
  classical
  have hex : ∃ n : ℕ, ∃ P : Finset (Finset V), IsPathOrISModularPartition G P ∧ P.card = n := by
    obtain ⟨P, hP⟩ := exists_isISModularPartition hloopless
    exact ⟨P.card, P, hP.toPathOrIS, rfl⟩
  have hdef : minPathISModuleCount G = Nat.find hex := by
    unfold minPathISModuleCount
    have hsub : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _
    cases hsub
    exact dite_eq_left hex
  rw [hdef]
  exact ⟨Nat.find_spec hex, fun P hP => Nat.find_min' hex ⟨P, hP, rfl⟩⟩

theorem minISModuleCount_spec [Fintype V] [DecidableEq V] {G : Digraph V}
    (hloopless : ∀ v, ¬ G.Adj v v) :
    (∃ P : Finset (Finset V), IsISModularPartition G P ∧ P.card = minISModuleCount G) ∧
    (∀ P : Finset (Finset V), IsISModularPartition G P → minISModuleCount G ≤ P.card) := by
  classical
  have hex : ∃ n : ℕ, ∃ P : Finset (Finset V), IsISModularPartition G P ∧ P.card = n := by
    obtain ⟨P, hP⟩ := exists_isISModularPartition hloopless
    exact ⟨P.card, P, hP, rfl⟩
  have hdef : minISModuleCount G = Nat.find hex := by
    unfold minISModuleCount
    have hsub : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _
    cases hsub
    exact dite_eq_left hex
  rw [hdef]
  exact ⟨Nat.find_spec hex, fun P hP => Nat.find_min' hex ⟨P, hP, rfl⟩⟩

theorem minPathISModuleCount_le_minISModuleCount [Fintype V] {G : Digraph V}
    (hloopless : ∀ v, ¬ G.Adj v v) :
    minPathISModuleCount G ≤ minISModuleCount G := by
  classical
  obtain ⟨P, hP, hcard⟩ := (minISModuleCount_spec hloopless).1
  rw [← hcard]
  exact (minPathISModuleCount_spec hloopless).2 P hP.toPathOrIS

theorem minISModuleCount_le_card [Fintype V] {G : Digraph V} (hloopless : ∀ v, ¬ G.Adj v v) :
    minISModuleCount G ≤ Fintype.card V := by
  classical
  have hP : IsISModularPartition G (Finset.univ.image fun v : V => ({v} : Finset V)) := by
    refine ⟨fun X hX => ?_, fun X hX Y hY hne => ?_, ?_⟩
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hX
      exact isIndepSetModule_singleton hloopless v
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hY
      change Disjoint ({u} : Finset V) {v}
      rw [Finset.disjoint_singleton]
      exact fun heq => hne (by rw [heq])
    · ext v; simp
  exact ((minISModuleCount_spec hloopless).2 _ hP).trans
    (Finset.card_image_le.trans (by simp))

end ModularDefs

/-! ### Case-1 Counterexample to Literal Uniqueness in Theorem 9 (`T₃`) -/

/-- The 3-vertex transitive tournament `T₃` (`0 → 1`, `1 → 2`, `0 → 2`), a finite connected DAG
refuting literal uniqueness in Theorem 9 (`main.tex:880-895`). -/
def transitiveTriangle : Digraph (Fin 3) where
  Adj u v := u.val < v.val

/-- `transitiveTriangle` is a finite DAG. -/
theorem isDAG_transitiveTriangle : IsDAG transitiveTriangle := by
  rw [isDAG_iff]
  intro v hv
  obtain ⟨w, hvw, hwv⟩ := strictReaches_iff_exists_adj_reaches.mp hv
  obtain ⟨p, hp, hhead, hlast⟩ := reaches_iff_exists_directedPath.mp hwv
  have hwalk_le : ∀ (q : List (Fin 3)), IsDirectedWalk transitiveTriangle q →
      ∀ a b, q.head? = some a → q.getLast? = some b → a.val ≤ b.val := by
    intro q; induction q with
    | nil => intro h; exact absurd h (by simp)
    | cons x tl ih =>
      cases tl with
      | nil =>
        intro _ a b ha hb
        simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at ha hb
        rw [← ha, ← hb]
      | cons y rest =>
        intro h a b ha hb
        simp only [List.head?_cons, Option.some.injEq] at ha
        obtain ⟨_, hchain⟩ := isDirectedWalk_iff_chain.mp h
        obtain ⟨hxy, htail_c⟩ := List.isChain_cons_cons.mp hchain
        have htail : IsDirectedWalk transitiveTriangle (y :: rest) :=
          isDirectedWalk_iff_chain.mpr ⟨List.cons_ne_nil _ _, htail_c⟩
        have hrest : y.val ≤ b.val := ih htail y b rfl (by simpa using hb)
        have hxy' : x.val < y.val := hxy
        rw [← ha]; omega
  have hle : w.val ≤ v.val := hwalk_le p (isDirectedPath_iff.mp hp).1 w v hhead hlast
  have hlt : v.val < w.val := hvw
  omega

/-- **Case-1 Disproof for Theorem 9 (`main.tex:880-895`)**: on the finite DAG `T₃`, there exist two
distinct minimum partitions `{{0, 1}, {2}}` and `{{0}, {1, 2}}` into path modules and independent
set modules (both of minimum size `2`). -/
theorem transitiveTriangle_nonunique_minPathISModularPartition :
    let P₁ : Finset (Finset (Fin 3)) := {{0, 1}, {2}}
    let P₂ : Finset (Finset (Fin 3)) := {{0}, {1, 2}}
    IsDAG transitiveTriangle ∧
    IsPathOrISModularPartition transitiveTriangle P₁ ∧
    IsPathOrISModularPartition transitiveTriangle P₂ ∧
    P₁ ≠ P₂ ∧
    P₁.card = 2 ∧ P₂.card = 2 ∧
    minPathISModuleCount transitiveTriangle = 2 := by
  let P₁ : Finset (Finset (Fin 3)) := {{0, 1}, {2}}
  let P₂ : Finset (Finset (Fin 3)) := {{0}, {1, 2}}
  have hloopless : ∀ v : Fin 3, ¬ transitiveTriangle.Adj v v := fun v => lt_irrefl v.val
  have h01_path : IsPathModule transitiveTriangle ({0, 1} : Finset (Fin 3)) := by
    refine ⟨fun x hx y hy z hz => ?_, [(0 : Fin 3), 1], by decide, by decide,
      fun v => by fin_cases v <;> decide, fun i j hi hj => ?_⟩
    · fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [transitiveTriangle]
    · simp only [List.length_cons, List.length_nil] at hi hj
      interval_cases i <;> interval_cases j <;> simp [transitiveTriangle]
  have h12_path : IsPathModule transitiveTriangle ({1, 2} : Finset (Fin 3)) := by
    refine ⟨fun x hx y hy z hz => ?_, [(1 : Fin 3), 2], by decide, by decide,
      fun v => by fin_cases v <;> decide, fun i j hi hj => ?_⟩
    · fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [transitiveTriangle]
    · simp only [List.length_cons, List.length_nil] at hi hj
      interval_cases i <;> interval_cases j <;> simp [transitiveTriangle]
  have hP₁ : IsPathOrISModularPartition transitiveTriangle P₁ := by
    refine ⟨fun X hX => ?_, fun X hX Y hY hne => ?_, ?_⟩
    · dsimp only [P₁] at hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact ⟨⟨0, by simp⟩, Or.inl h01_path⟩
      · exact ⟨Finset.singleton_nonempty 2, Or.inr (isIndepSetModule_singleton hloopless 2)⟩
    · dsimp only [P₁] at hX hY
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact absurd rfl hne
      · decide
      · decide
      · exact absurd rfl hne
    · decide
  have hP₂ : IsPathOrISModularPartition transitiveTriangle P₂ := by
    refine ⟨fun X hX => ?_, fun X hX Y hY hne => ?_, ?_⟩
    · dsimp only [P₂] at hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact ⟨Finset.singleton_nonempty 0, Or.inr (isIndepSetModule_singleton hloopless 0)⟩
      · exact ⟨⟨1, by simp⟩, Or.inl h12_path⟩
    · dsimp only [P₂] at hX hY
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact absurd rfl hne
      · decide
      · decide
      · exact absurd rfl hne
    · decide
  have hcard1 : P₁.card = 2 := by decide
  have hcard2 : P₂.card = 2 := by decide
  have hne : P₁ ≠ P₂ := by decide
  have hge2 : ∀ P : Finset (Finset (Fin 3)),
      IsPathOrISModularPartition transitiveTriangle P → 2 ≤ P.card := by
    intro P hP
    by_contra hlt
    have hle1 : P.card ≤ 1 := by omega
    have hneP : P.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : (0 : Fin 3) ∈ P.biUnion id := hP.2.2 ▸ Finset.mem_univ 0
      rw [hemp] at h0; simp at h0
    have hcard1' : P.card = 1 := by have := Finset.card_pos.mpr hneP; omega
    obtain ⟨X, rfl⟩ := Finset.card_eq_one.mp hcard1'
    have hX_univ : X = Finset.univ := by
      simpa using hP.2.2
    rcases (hP.1 X (Finset.mem_singleton_self X)).2 with hpath | his
    · obtain ⟨_, p, hnd, _, hmem, hadj⟩ := hpath
      have hplen : p.length = 3 := by
        have hto : p.toFinset = Finset.univ := by
          ext v; simp [hmem v, hX_univ]
        rw [← List.toFinset_card_of_nodup hnd, hto]; decide
      -- Every pair of distinct indices in `p` is adjacent in one direction (`T₃` is a tournament),
      -- so `p[0]` and `p[2]` must be adjacent in some direction, contradicting `|i - j| = 1`!
      have h02_ne : p[0]'(by omega) ≠ p[2]'(by omega) := fun heq => by
        have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨0, by omega⟩) (a₂ :=
          ⟨2, by omega⟩) heq
        simp at this
      have htri : transitiveTriangle.Adj (p[0]'(by omega)) (p[2]'(by omega)) ∨
          transitiveTriangle.Adj (p[2]'(by omega)) (p[0]'(by omega)) := by
        simp only [transitiveTriangle]
        have : (p[0]'(by omega)).val ≠ (p[2]'(by omega)).val := fun h => h02_ne (Fin.ext h)
        omega
      rcases htri with h | h
      · have := (hadj 0 2 (by omega) (by omega)).mp h; omega
      · have := (hadj 2 0 (by omega) (by omega)).mp h; omega
    · exact his.2.2 0 (hX_univ ▸ Finset.mem_univ 0) 1 (hX_univ ▸ Finset.mem_univ 1)
        (by change (0 : Fin 3).val < (1 : Fin 3).val; decide)
  have hmin : minPathISModuleCount transitiveTriangle = 2 := by
    have hle : minPathISModuleCount transitiveTriangle ≤ 2 :=
      hcard1 ▸ (minPathISModuleCount_spec hloopless).2 P₁ hP₁
    obtain ⟨P, hP, hPcard⟩ := (minPathISModuleCount_spec hloopless).1
    have hge : 2 ≤ minPathISModuleCount transitiveTriangle := hPcard ▸ hge2 P hP
    omega
  exact ⟨isDAG_transitiveTriangle, hP₁, hP₂, hne, hcard1, hcard2, hmin⟩

/-! ### Unconditional Uniqueness of Minimum IS-Module Partitions (False Twins) -/

section FalseTwins

variable {V : Type*}

/-- Two vertices `u, v` are false twins in `G` if they have identical in- and out-neighborhoods
across all of `V`. In a loopless digraph, false twins are automatically non-adjacent. -/
def FalseTwin (G : Digraph V) (u v : V) : Prop :=
  (∀ z : V, G.Adj z u ↔ G.Adj z v) ∧ (∀ z : V, G.Adj u z ↔ G.Adj v z)

theorem falseTwin_iff {G : Digraph V} {u v : V} :
    FalseTwin G u v ↔ (∀ z : V, G.Adj z u ↔ G.Adj z v) ∧ (∀ z : V, G.Adj u z ↔ G.Adj v z) :=
  Iff.rfl

theorem falseTwin_refl (G : Digraph V) (u : V) : FalseTwin G u u :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem falseTwin_symm {G : Digraph V} {u v : V} (h : FalseTwin G u v) : FalseTwin G v u :=
  ⟨fun z => (h.1 z).symm, fun z => (h.2 z).symm⟩

theorem falseTwin_trans {G : Digraph V} {u v w : V} (h1 : FalseTwin G u v) (h2 : FalseTwin G v w) :
    FalseTwin G u w :=
  ⟨fun z => (h1.1 z).trans (h2.1 z), fun z => (h1.2 z).trans (h2.2 z)⟩

theorem falseTwin_not_adj {G : Digraph V} (hloopless : ∀ v, ¬ G.Adj v v) {u v : V}
    (h : FalseTwin G u v) : ¬ G.Adj u v := fun hadj =>
  hloopless v ((h.2 v).mp hadj)

/-- Every two elements of an independent set module are false twins. -/
theorem falseTwin_of_mem_isIndepSetModule {G : Digraph V} {X : Finset V}
    (hX : IsIndepSetModule G X) {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    FalseTwin G x y := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · by_cases hz : z ∈ X
    · exact ⟨fun h => absurd h (hX.2.2 z hz x hx), fun h => absurd h (hX.2.2 z hz y hy)⟩
    · exact (hX.2.1 x hx y hy z hz).1
  · by_cases hz : z ∈ X
    · exact ⟨fun h => absurd h (hX.2.2 x hx z hz), fun h => absurd h (hX.2.2 y hy z hz)⟩
    · exact (hX.2.1 x hx y hy z hz).2

/-- The false-twin equivalence class of vertex `v`. -/
noncomputable def falseTwinClass [Fintype V] (G : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter (FalseTwin G v)

theorem mem_falseTwinClass [Fintype V] {G : Digraph V} {u v : V} :
    u ∈ falseTwinClass G v ↔ FalseTwin G v u := by
  classical simp [falseTwinClass]

theorem falseTwinClass_eq_of_mem [Fintype V] {G : Digraph V} {u v : V}
    (h : u ∈ falseTwinClass G v) : falseTwinClass G u = falseTwinClass G v := by
  have hvu : FalseTwin G v u := mem_falseTwinClass.mp h
  ext w
  simp only [mem_falseTwinClass]
  exact ⟨fun huw => falseTwin_trans hvu huw, fun hvw => falseTwin_trans (falseTwin_symm hvu) hvw⟩

theorem isIndepSetModule_falseTwinClass [Fintype V] {G : Digraph V}
    (hloopless : ∀ v, ¬ G.Adj v v) (v : V) :
    IsIndepSetModule G (falseTwinClass G v) := by
  refine ⟨⟨v, mem_falseTwinClass.mpr (falseTwin_refl G v)⟩, ?_, ?_⟩
  · intro x hx y hy z _
    have hxy := falseTwin_trans (falseTwin_symm (mem_falseTwinClass.mp hx))
      (mem_falseTwinClass.mp hy)
    exact ⟨hxy.1 z, hxy.2 z⟩
  · intro x hx y hy
    exact falseTwin_not_adj hloopless
      (falseTwin_trans (falseTwin_symm (mem_falseTwinClass.mp hx)) (mem_falseTwinClass.mp hy))

/-- The canonical partition of `V` into false-twin equivalence classes. -/
noncomputable def falseTwinPartition [Fintype V] [DecidableEq V] (G : Digraph V) :
    Finset (Finset V) :=
  Finset.univ.image (falseTwinClass G)

theorem mem_falseTwinPartition_iff [Fintype V] [DecidableEq V] {G : Digraph V} {C : Finset V} :
    C ∈ falseTwinPartition G ↔ ∃ v : V, falseTwinClass G v = C := by
  simp [falseTwinPartition]

/-- `falseTwinPartition G` is an IS-module partition on every loopless finite digraph. -/
theorem isISModularPartition_falseTwinPartition [Fintype V] [DecidableEq V] {G : Digraph V}
    (hloopless : ∀ v, ¬ G.Adj v v) :
    IsISModularPartition G (falseTwinPartition G) := by
  refine ⟨fun X hX => ?_, fun X hX Y hY hne => ?_, ?_⟩
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hX
    exact isIndepSetModule_falseTwinClass hloopless v
  · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hY
    change Disjoint (falseTwinClass G u) (falseTwinClass G v)
    rw [Finset.disjoint_left]
    intro w hwu hwv
    exact hne ((falseTwinClass_eq_of_mem hwu).symm.trans (falseTwinClass_eq_of_mem hwv))
  · ext v
    simp only [falseTwinPartition, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, id_eq, iff_true]
    exact ⟨falseTwinClass G v, ⟨v, rfl⟩, mem_falseTwinClass.mpr (falseTwin_refl G v)⟩

/-- Every IS-module partition refines `falseTwinPartition G` and therefore has cardinality at least
`(falseTwinPartition G).card`, with equality **uniquely** at `falseTwinPartition G`. -/
theorem eq_falseTwinPartition_of_min_isISModularPartition [Fintype V] [DecidableEq V]
    {G : Digraph V} (hloopless : ∀ v, ¬ G.Adj v v) {P : Finset (Finset V)}
    (hP : IsISModularPartition G P) :
    (falseTwinPartition G).card ≤ P.card ∧
    (P.card = (falseTwinPartition G).card → P = falseTwinPartition G) := by
  have hsub_class : ∀ X ∈ P, ∃ C ∈ falseTwinPartition G, X ⊆ C := by
    intro X hX
    obtain ⟨v, hv⟩ := (hP.1 X hX).1
    refine ⟨falseTwinClass G v, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, fun u hu => ?_⟩
    exact mem_falseTwinClass.mpr (falseTwin_of_mem_isIndepSetModule (hP.1 X hX) hv hu)
  -- Define a surjection `f : P → falseTwinPartition G` sending `X` to the class containing `X`.
  have hsurj : ∀ C ∈ falseTwinPartition G, ∃ X ∈ P, X ⊆ C := by
    intro C hC
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC
    have hv : v ∈ P.biUnion id := hP.2.2 ▸ Finset.mem_univ v
    obtain ⟨X, hXP, hvX⟩ := Finset.mem_biUnion.mp hv
    refine ⟨X, hXP, fun u hu => mem_falseTwinClass.mpr
      (falseTwin_of_mem_isIndepSetModule (hP.1 X hXP) hvX hu)⟩
  have hcard_le : (falseTwinPartition G).card ≤ P.card := by
    have hcard_att : (falseTwinPartition G).attach.card ≤ P.card := by
      refine Finset.card_le_card_of_injOn
        (fun c => Classical.choose (hsurj c.val c.property))
        (fun c _ => (Classical.choose_spec (hsurj c.val c.property)).1)
        (fun c₁ _ c₂ _ heq => ?_)
      dsimp only at heq
      apply Subtype.ext
      have h1 := Classical.choose_spec (hsurj c₁.val c₁.property)
      have h2 := Classical.choose_spec (hsurj c₂.val c₂.property)
      obtain ⟨x, hx⟩ := (hP.1 _ h1.1).1
      have hx1 : x ∈ c₁.val := h1.2 hx
      have hx2 : x ∈ c₂.val := h2.2 (heq ▸ hx)
      by_contra hne
      exact Finset.disjoint_left.mp
        ((isISModularPartition_falseTwinPartition hloopless).2.1 c₁.property c₂.property hne)
        hx1 hx2
    simpa using hcard_att
  refine ⟨hcard_le, fun hcard_eq => ?_⟩
  -- When cardinalities match, every `C ∈ falseTwinPartition G` is hit by a unique `X ∈ P`, hence `X
  -- = C`.
  have hmap_bi : ∀ X ∈ P, ∀ C₁ ∈ falseTwinPartition G, ∀ C₂ ∈ falseTwinPartition G,
      X ⊆ C₁ → X ⊆ C₂ → C₁ = C₂ := by
    intro X hX C₁ hC₁ C₂ hC₂ h1 h2
    obtain ⟨x, hx⟩ := (hP.1 X hX).1
    by_contra hne
    exact Finset.disjoint_left.mp
      ((isISModularPartition_falseTwinPartition hloopless).2.1 hC₁ hC₂ hne) (h1 hx) (h2 hx)
  -- Show every `C ∈ falseTwinPartition G` is in `P`.
  have hsub_P : falseTwinPartition G ⊆ P := by
    -- The injection `g : (falseTwinPartition G).attach → P` is surjective onto `P` since cards
    -- match!
    let g : {C // C ∈ falseTwinPartition G} → Finset V :=
      fun c => Classical.choose (hsurj c.val c.property)
    have hg_mem : ∀ c, g c ∈ P := fun c => (Classical.choose_spec (hsurj c.val c.property)).1
    have hg_sub : ∀ c, g c ⊆ c.val := fun c => (Classical.choose_spec (hsurj c.val c.property)).2
    have hg_inj : Set.InjOn g (falseTwinPartition G).attach := by
      intro c₁ _ c₂ _ heq
      apply Subtype.ext
      obtain ⟨x, hx⟩ := (hP.1 _ (hg_mem c₁)).1
      by_contra hne
      exact Finset.disjoint_left.mp
        ((isISModularPartition_falseTwinPartition hloopless).2.1 c₁.property c₂.property hne)
        (hg_sub c₁ hx) (hg_sub c₂ (heq ▸ hx))
    have himg_eq : (falseTwinPartition G).attach.image g = P := by
      apply Finset.eq_of_subset_of_card_le
      · intro X hX; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hX; exact hg_mem c
      · rw [Finset.card_image_of_injOn hg_inj, Finset.card_attach, hcard_eq]
    intro C hC
    -- Every `x ∈ C` lies in some `X ∈ P`; `X = g c'` for some `c'`, forcing `c' = C`, so `x ∈ g ⟨C,
    -- hC⟩`.
    have hC_eq : C = g ⟨C, hC⟩ := by
      apply Finset.Subset.antisymm _ (hg_sub ⟨C, hC⟩)
      intro x hxC
      have hxP : x ∈ P.biUnion id := hP.2.2 ▸ Finset.mem_univ x
      obtain ⟨X, hXP, hxX⟩ := Finset.mem_biUnion.mp hxP
      rw [← himg_eq] at hXP
      obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hXP
      have hc'_eq : c'.val = C := by
        by_contra hne
        exact Finset.disjoint_left.mp
          ((isISModularPartition_falseTwinPartition hloopless).2.1 c'.property hC hne)
          (hg_sub c' hxX) hxC
      have hsub_eq : c' = ⟨C, hC⟩ := Subtype.ext hc'_eq
      rwa [← hsub_eq]
    rw [hC_eq]
    exact hg_mem ⟨C, hC⟩
  exact (Finset.eq_of_subset_of_card_le hsub_P hcard_eq.le).symm

/-- `minISModuleCount G` equals `(falseTwinPartition G).card` for every loopless finite digraph. -/
theorem minISModuleCount_eq_card_falseTwinPartition [Fintype V] [DecidableEq V] {G : Digraph V}
    (hloopless : ∀ v, ¬ G.Adj v v) :
    minISModuleCount G = (falseTwinPartition G).card := by
  have hle := (minISModuleCount_spec hloopless).2 (falseTwinPartition G)
    (isISModularPartition_falseTwinPartition hloopless)
  obtain ⟨P, hP, hcard⟩ := (minISModuleCount_spec hloopless).1
  have hge := (eq_falseTwinPartition_of_min_isISModularPartition hloopless hP).1
  omega

end FalseTwins

/-! ### Three-Block Characterization of Path-or-IS Partitions on All Finite DAGs -/

section ThreeBlockStructure

variable {V : Type*}

/-- Strong linear-twin relation (`P₂`-module arc): `u → v` and `{u, v}` is a module of `G`. -/
def LinearTwin (G : Digraph V) (u v : V) : Prop :=
  G.Adj u v ∧
    ∀ z : V, z ≠ u → z ≠ v → (G.Adj z u ↔ G.Adj z v) ∧ (G.Adj u z ↔ G.Adj v z)

theorem linearTwin_iff {G : Digraph V} {u v : V} :
    LinearTwin G u v ↔
      G.Adj u v ∧
        ∀ z : V, z ≠ u → z ≠ v → (G.Adj z u ↔ G.Adj z v) ∧ (G.Adj u z ↔ G.Adj v z) :=
  Iff.rfl

theorem isPathModule_pair_iff [DecidableEq V] {G : Digraph V} (hDAG : IsDAG G) {u v : V}
    (hne : u ≠ v) :
    IsPathModule G ({u, v} : Finset V) ↔ LinearTwin G u v ∨ LinearTwin G v u := by
  classical
  have hmod_iff : IsModule G ({u, v} : Finset V) ↔
      ∀ z : V, z ≠ u → z ≠ v → (G.Adj z u ↔ G.Adj z v) ∧ (G.Adj u z ↔ G.Adj v z) := by
    constructor
    · intro hm z hzu hzv
      exact hm u (by simp) v (by simp) z (by simp [hzu, hzv])
    · intro h x hx y hy z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
      push Not at hz
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact ⟨Iff.rfl, Iff.rfl⟩
      · exact h z hz.1 hz.2
      · exact ⟨(h z hz.1 hz.2).1.symm, (h z hz.1 hz.2).2.symm⟩
      · exact ⟨Iff.rfl, Iff.rfl⟩
  constructor
  · rintro ⟨hm, p, hnd, _, hmem, hadj⟩
    have hplen : p.length = 2 := by
      have hto : p.toFinset = {u, v} := by ext w; simp [hmem w]
      rw [← List.toFinset_card_of_nodup hnd, hto, Finset.card_pair hne]
    have h01 : G.Adj (p[0]'(by omega)) (p[1]'(by omega)) :=
      (hadj 0 1 (by omega) (by omega)).mpr rfl
    have h0mem : p[0]'(by omega) ∈ ({u, v} : Finset V) := (hmem _).mp (List.getElem_mem _)
    have h1mem : p[1]'(by omega) ∈ ({u, v} : Finset V) := (hmem _).mp (List.getElem_mem _)
    have h01_ne : p[0]'(by omega) ≠ p[1]'(by omega) := fun heq => by
      have := (List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) heq
      simp at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0mem h1mem
    rcases h0mem with h0 | h0 <;> rcases h1mem with h1 | h1
    · exact absurd (h0.trans h1.symm) h01_ne
    · left; exact ⟨h0 ▸ h1 ▸ h01, hmod_iff.mp hm⟩
    · right; exact ⟨h0 ▸ h1 ▸ h01, fun z hzv hzu =>
        ⟨(hmod_iff.mp hm z hzu hzv).1.symm, (hmod_iff.mp hm z hzu hzv).2.symm⟩⟩
    · exact absurd (h0.trans h1.symm) h01_ne
  · rintro (⟨huv, hm⟩ | ⟨hvu, hm⟩)
    · refine ⟨hmod_iff.mpr hm, [u, v], by simp [hne], List.cons_ne_nil _ _,
        fun w => by simp, fun i j hi hj => ?_⟩
      simp only [List.length_cons, List.length_nil] at hi hj
      interval_cases i <;> interval_cases j
      · simp [hDAG.irrefl u]
      · simp [huv]
      · have hvu_neg : ¬ G.Adj v u := fun h =>
          isDAG_iff.mp hDAG u (strictReaches_trans (strictReaches_single huv)
            (strictReaches_single h))
        simp [hvu_neg]
      · simp [hDAG.irrefl v]
    · refine ⟨hmod_iff.mpr (fun z hzu hzv => ⟨(hm z hzv hzu).1.symm, (hm z hzv hzu).2.symm⟩),
        [v, u], by simp [hne.symm], List.cons_ne_nil _ _,
        fun w => by simp [or_comm], fun i j hi hj => ?_⟩
      simp only [List.length_cons, List.length_nil] at hi hj
      interval_cases i <;> interval_cases j
      · simp [hDAG.irrefl v]
      · simp [hvu]
      · have huv_neg : ¬ G.Adj u v := fun h =>
          isDAG_iff.mp hDAG v (strictReaches_trans (strictReaches_single hvu)
            (strictReaches_single h))
        simp [huv_neg]
      · simp [hDAG.irrefl u]

/-- In any DAG, a vertex has at most one `LinearTwin` out-neighbor. -/
theorem linearTwin_right_unique {G : Digraph V} (hDAG : IsDAG G) {u v₁ v₂ : V}
    (h1 : LinearTwin G u v₁) (h2 : LinearTwin G u v₂) : v₁ = v₂ := by
  by_contra hne
  have huv₁_ne : u ≠ v₁ := fun heq => hDAG.irrefl u (heq ▸ h1.1)
  have huv₂_ne : u ≠ v₂ := fun heq => hDAG.irrefl u (heq ▸ h2.1)
  have h12 : G.Adj v₁ v₂ := (h1.2 v₂ huv₂_ne.symm (Ne.symm hne)).2.mp h2.1
  have h21 : G.Adj v₂ v₁ := (h2.2 v₁ huv₁_ne.symm hne).2.mp h1.1
  exact isDAG_iff.mp hDAG v₁ (strictReaches_trans (strictReaches_single h12)
    (strictReaches_single h21))

/-- In any DAG, a vertex has at most one `LinearTwin` in-neighbor. -/
theorem linearTwin_left_unique {G : Digraph V} (hDAG : IsDAG G) {u₁ u₂ v : V}
    (h1 : LinearTwin G u₁ v) (h2 : LinearTwin G u₂ v) : u₁ = u₂ := by
  by_contra hne
  have hu₁v_ne : u₁ ≠ v := fun heq => hDAG.irrefl v (heq ▸ h1.1)
  have hu₂v_ne : u₂ ≠ v := fun heq => hDAG.irrefl v (heq ▸ h2.1)
  have h21 : G.Adj u₂ u₁ := (h1.2 u₂ (Ne.symm hne) hu₂v_ne).1.mpr h2.1
  have h12 : G.Adj u₁ u₂ := (h2.2 u₁ hne hu₁v_ne).1.mpr h1.1
  exact isDAG_iff.mp hDAG u₁ (strictReaches_trans (strictReaches_single h12)
    (strictReaches_single h21))

/-- Two consecutive `LinearTwin` arcs always form a transitive triangle
`u → v`, `v → w`, `u → w`. -/
theorem linearTwin_trans_adj {G : Digraph V} (hDAG : IsDAG G) {u v w : V}
    (h1 : LinearTwin G u v) (h2 : LinearTwin G v w) : G.Adj u w := by
  have huv_ne : u ≠ v := fun heq => hDAG.irrefl u (heq ▸ h1.1)
  have huw_ne : u ≠ w := fun heq =>
    isDAG_iff.mp hDAG u (strictReaches_trans (strictReaches_single h1.1)
      (strictReaches_single (heq ▸ h2.1)))
  exact (h2.2 u huv_ne huw_ne).1.mp h1.1

/-- In a transitive-triangle-free DAG, no vertex can be both the head and tail of `LinearTwin`
arcs (so all `LinearTwin` components have size `≤ 2`). -/
theorem linearTwin_no_chain3_of_ttf {G : Digraph V} (hDAG : IsDAG G)
    (httf : IsTransitiveTriangleFree G) {u v w : V}
    (h1 : LinearTwin G u v) (h2 : LinearTwin G v w) : False :=
  httf u v w h1.1 h2.1 (linearTwin_trans_adj hDAG h1 h2)

/-- **Disjointness Lemma 1**: A false-twin class of size `≥ 2` (any nontrivial IS module) is
disjoint from every path module of size `≥ 2`. -/
theorem disjoint_indepSetModule_pathModule {G : Digraph V} {I P : Finset V}
    (hI : IsIndepSetModule G I) (hI2 : 2 ≤ I.card)
    (hP : IsPathModule G P) (hP2 : 2 ≤ P.card) :
    Disjoint I P := by
  classical
  rw [Finset.disjoint_left]
  intro v hvI hvP
  obtain ⟨w, hwI, hvw⟩ := Finset.exists_mem_ne hI2 v
  have hft : FalseTwin G v w := falseTwin_of_mem_isIndepSetModule hI hvI hwI
  obtain ⟨hPmod, p, hnd, _, hmem, hadj⟩ := hP
  have hplen : p.length = P.card := by
    have hto : p.toFinset = P := by ext x; simp [hmem x]
    rw [← List.toFinset_card_of_nodup hnd, hto]
  obtain ⟨iv, hiv, hv_eq⟩ := List.mem_iff_getElem.mp ((hmem v).mpr hvP)
  -- Pick a neighbor `u ∈ P` of `v` along the induced path `p`.
  have hnbr : ∃ u ∈ P, (G.Adj v u ∨ G.Adj u v) ∧ u ≠ w := by
    by_cases hiv0 : iv + 1 < p.length
    · refine ⟨p[iv + 1], (hmem _).mp (List.getElem_mem hiv0),
        Or.inl (hv_eq ▸ (hadj iv (iv + 1) hiv hiv0).mpr rfl), fun heq => ?_⟩
      have hvw_adj : G.Adj v w := heq ▸ hv_eq ▸ (hadj iv (iv + 1) hiv hiv0).mpr rfl
      exact hI.2.2 v hvI w hwI hvw_adj
    · have hiv_pos : 0 < iv := by omega
      refine ⟨p[iv - 1]'(by omega), (hmem _).mp (List.getElem_mem _),
        Or.inr (hv_eq ▸ (hadj (iv - 1) iv (by omega) hiv).mpr (by omega)), fun heq => ?_⟩
      have hwv_adj : G.Adj w v := heq ▸ hv_eq ▸ (hadj (iv - 1) iv (by omega) hiv).mpr (by omega)
      exact hI.2.2 w hwI v hvI hwv_adj
  obtain ⟨u, huP, huv_adj, huw_ne⟩ := hnbr
  obtain ⟨iu, hiu, hu_eq⟩ := List.mem_iff_getElem.mp ((hmem u).mpr huP)
  by_cases hwP : w ∈ P
  · obtain ⟨iw, hiw, hw_eq⟩ := List.mem_iff_getElem.mp ((hmem w).mpr hwP)
    have hiv_ne_iw : iv ≠ iw := fun heq => hvw (by rw [← hv_eq, ← hw_eq]; congr 1; exact heq.symm)
    rcases huv_adj with hvu | huv
    · have hwu : G.Adj w u := (hft.2 u).mp hvu
      have h1 : iu = iv + 1 := (hadj iv iu hiv hiu).mp (hv_eq.symm ▸ hu_eq.symm ▸ hvu)
      have h2 : iu = iw + 1 := (hadj iw iu hiw hiu).mp (hw_eq.symm ▸ hu_eq.symm ▸ hwu)
      omega
    · have huw : G.Adj u w := (hft.1 u).mp huv
      have h1 : iv = iu + 1 := (hadj iu iv hiu hiv).mp (hu_eq.symm ▸ hv_eq.symm ▸ huv)
      have h2 : iw = iu + 1 := (hadj iu iw hiu hiw).mp (hu_eq.symm ▸ hw_eq.symm ▸ huw)
      omega
  · -- `w ∉ P`, so by modularity of `P`, `w` has the same adjacency to `u` as to `v`.
    have hmod_vu := hPmod v hvP u huP w hwP
    rcases huv_adj with hvu | huv
    · have hwu : G.Adj w u := (hft.2 u).mp hvu
      have hwu_iff : G.Adj w v ↔ G.Adj w u := hmod_vu.1
      exact hI.2.2 w hwI v hvI (hwu_iff.mpr hwu)
    · have huw : G.Adj u w := (hft.1 u).mp huv
      have huw_iff : G.Adj v w ↔ G.Adj u w := hmod_vu.2
      exact hI.2.2 v hvI w hwI (huw_iff.mpr huw)

/-- No proper subset `Q ⊂ P` of size `≥ 2` in an induced directed path `P` of size `≥ 3` can be a
module of `G`. -/
private theorem no_proper_module_in_path {G : Digraph V} {P Q : Finset V}
    (hP : IsInducedDirectedPath G P) (hQmod : IsModule G Q) (hQP : Q ⊆ P)
    (hQ2 : 2 ≤ Q.card) : Q = P := by
  classical
  obtain ⟨p, hnd, _, hmem, hadj⟩ := hP
  by_contra hne
  have hQ_ssub : Q ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨hQP, hne⟩
  let idxs : Finset ℕ := (Finset.range p.length).filter fun i => ∃ hi : i < p.length, p[i] ∈ Q
  have hidxs_card : idxs.card = Q.card := by
    refine Finset.card_bij (fun i hi => p[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
      (fun i hi => (Finset.mem_filter.mp hi).2.choose_spec)
      (fun i₁ hi₁ i₂ hi₂ heq => by
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
        have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i₁, h1⟩) (a₂ := ⟨i₂, h2⟩) heq
        simpa using this)
      (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hmem x).mpr (hQP hx))
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hx⟩, rfl⟩)
  have hidxs_ne : idxs.Nonempty := Finset.card_pos.mp (by omega)
  let imin := idxs.min' hidxs_ne
  let imax := idxs.max' hidxs_ne
  have himin_mem : imin ∈ idxs := Finset.min'_mem idxs hidxs_ne
  have himax_mem : imax ∈ idxs := Finset.max'_mem idxs hidxs_ne
  have himin_lt : imin < p.length := Finset.mem_range.mp (Finset.mem_filter.mp himin_mem).1
  have himax_lt : imax < p.length := Finset.mem_range.mp (Finset.mem_filter.mp himax_mem).1
  have hpmin : p[imin] ∈ Q := (Finset.mem_filter.mp himin_mem).2.choose_spec
  have hpmax : p[imax] ∈ Q := (Finset.mem_filter.mp himax_mem).2.choose_spec
  have hlt_mm : imin < imax := by
    have hle := Finset.min'_le idxs imax himax_mem
    by_contra hge
    have heq : imin = imax := by omega
    have hsub1 : idxs ⊆ {imin} := fun i hi => Finset.mem_singleton.mpr (by
      have h1 := Finset.min'_le idxs i hi
      have h2 := Finset.le_max' idxs i hi
      omega)
    have hle1 : idxs.card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
    omega
  -- First, `imin = 0`: otherwise `p[imin - 1] ∉ Q` is adjacent to `p[imin]` but not `p[imax]`.
  have himin0 : imin = 0 := by
    by_contra hpos
    have hprev_notQ : p[imin - 1]'(by omega) ∉ Q := fun hmemQ => by
      have hle := Finset.min'_le idxs (imin - 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hmemQ⟩)
      omega
    have hadj1 : G.Adj (p[imin - 1]'(by omega)) p[imin] :=
      (hadj (imin - 1) imin (by omega) himin_lt).mpr (by omega)
    have hadj2 : G.Adj (p[imin - 1]'(by omega)) p[imax] :=
      (hQmod p[imin] hpmin p[imax] hpmax _ hprev_notQ).1.mp hadj1
    have := (hadj (imin - 1) imax (by omega) himax_lt).mp hadj2
    omega
  -- Next, `imax = p.length - 1`: otherwise `p[imax + 1] ∉ Q` is adjacent from `p[imax]` not
  -- `p[imin]`.
  have himax_end : imax = p.length - 1 := by
    by_contra hne_end
    have hnext_lt : imax + 1 < p.length := by omega
    have hnext_notQ : p[imax + 1] ∉ Q := fun hmemQ => by
      have hle := Finset.le_max' idxs (imax + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnext_lt, hnext_lt, hmemQ⟩)
      omega
    have hadj1 : G.Adj p[imax] p[imax + 1] :=
      (hadj imax (imax + 1) himax_lt hnext_lt).mpr rfl
    have hadj2 : G.Adj p[imin] p[imax + 1] :=
      (hQmod p[imax] hpmax p[imin] hpmin _ hnext_notQ).2.mp hadj1
    have := (hadj imin (imax + 1) himin_lt hnext_lt).mp hadj2
    omega
  -- Finally, pick the smallest index `j < p.length` with `p[j] ∉ Q`.
  let missing : Finset ℕ := (Finset.range p.length).filter fun j => ∃ hj : j < p.length, p[j] ∉ Q
  have hmiss_ne : missing.Nonempty := by
    obtain ⟨x, hxP, hxnotQ⟩ := Finset.exists_of_ssubset hQ_ssub
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hmem x).mpr hxP)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj, hxnotQ⟩⟩
  let j0 := missing.min' hmiss_ne
  have hj0_mem : j0 ∈ missing := Finset.min'_mem missing hmiss_ne
  have hj0_lt : j0 < p.length := Finset.mem_range.mp (Finset.mem_filter.mp hj0_mem).1
  have hj0_notQ : p[j0] ∉ Q := (Finset.mem_filter.mp hj0_mem).2.choose_spec
  have hj0_pos : 0 < j0 := by
    by_contra h0
    have hj0_eq : j0 = 0 := by omega
    exact hj0_notQ (by simpa [hj0_eq, himin0] using hpmin)
  have hprev_inQ : p[j0 - 1]'(by omega) ∈ Q := by
    by_contra hnotQ
    have hle := Finset.min'_le missing (j0 - 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hnotQ⟩)
    omega
  have hadj1 : G.Adj (p[j0 - 1]'(by omega)) p[j0] :=
    (hadj (j0 - 1) j0 (by omega) hj0_lt).mpr (by omega)
  have hadj2 : G.Adj p[imax] p[j0] :=
    (hQmod (p[j0 - 1]'(by omega)) hprev_inQ p[imax] hpmax p[j0] hj0_notQ).2.mp hadj1
  have := (hadj imax j0 himax_lt hj0_lt).mp hadj2
  omega

/-- **Disjointness Lemma 2**: Any path module `P` of size `|P| ≥ 3` either equals or is completely
disjoint from any other path module `Q` of size `|Q| ≥ 2`. -/
theorem pathModule_ge3_eq_or_disjoint {G : Digraph V} {P Q : Finset V}
    (hP : IsPathModule G P) (hP3 : 3 ≤ P.card)
    (hQ : IsPathModule G Q) (hQ2 : 2 ≤ Q.card) :
    P = Q ∨ Disjoint P Q := by
  classical
  by_cases hdisj : Disjoint P Q
  · exact Or.inr hdisj
  · left
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨v0, hv0P, hv0Q⟩ := hdisj
    -- First, `P ∩ Q` is a module of `G` contained in `P`.
    have hinter_mod : IsModule G (P ∩ Q) := by
      intro x hx y hy z hz
      simp only [Finset.mem_inter] at hx hy hz
      by_cases hzP : z ∈ P
      · have hzQ : z ∉ Q := fun h => hz ⟨hzP, h⟩
        exact hQ.1 x hx.2 y hy.2 z hzQ
      · exact hP.1 x hx.1 y hy.1 z hzP
    by_cases hPQ_sub : P ⊆ Q
    · exact no_proper_module_in_path hQ.2 hP.1 hPQ_sub (by omega)
    · by_cases hQP_sub : Q ⊆ P
      · exact (no_proper_module_in_path hP.2 hQ.1 hQP_sub hQ2).symm
      · -- Proper overlap: `P ∩ Q` is a proper module of `P`, hence has cardinality `1`!
        have hinter_card1 : (P ∩ Q).card = 1 := by
          by_contra hne1
          have hpos : 0 < (P ∩ Q).card :=
            Finset.card_pos.mpr ⟨v0, Finset.mem_inter.mpr ⟨hv0P, hv0Q⟩⟩
          have hge2 : 2 ≤ (P ∩ Q).card := by omega
          have heq := no_proper_module_in_path hP.2 hinter_mod Finset.inter_subset_left hge2
          exact hPQ_sub (heq ▸ Finset.inter_subset_right)
        have hinter_eq : P ∩ Q = {v0} := by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hinter_card1
          have hv0a : v0 = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_inter.mpr ⟨hv0P, hv0Q⟩)
          exact hv0a ▸ ha
        -- In `Q`, `v0` has a neighbor `w ∈ Q \ P` (since `|Q| ≥ 2` and `P ∩ Q = {v0}`).
        obtain ⟨hQmod, q, hqnd, _, hqmem, hqadj⟩ := hQ
        have hqlen : q.length = Q.card := by
          have hto : q.toFinset = Q := by ext x; simp [hqmem x]
          rw [← List.toFinset_card_of_nodup hqnd, hto]
        obtain ⟨iq, hiq, hqv0⟩ := List.mem_iff_getElem.mp ((hqmem v0).mpr hv0Q)
        have hwnbr : ∃ w ∈ Q, w ∉ P ∧ (G.Adj v0 w ∨ G.Adj w v0) := by
          by_cases hnext : iq + 1 < q.length
          · refine ⟨q[iq + 1], (hqmem _).mp (List.getElem_mem hnext), fun hmemP => ?_,
              Or.inl (hqv0 ▸ (hqadj iq (iq + 1) hiq hnext).mpr rfl)⟩
            have hin : q[iq + 1] ∈ ({v0} : Finset V) :=
              hinter_eq ▸ Finset.mem_inter.mpr ⟨hmemP, (hqmem _).mp (List.getElem_mem hnext)⟩
            have hidx_eq := (List.nodup_iff_injective_getElem.mp hqnd)
              (a₁ := ⟨iq + 1, hnext⟩) (a₂ :=
                ⟨iq, hiq⟩) ((Finset.mem_singleton.mp hin).trans hqv0.symm)
            simp at hidx_eq
          · have hpos : 0 < iq := by omega
            refine ⟨q[iq - 1]'(by omega), (hqmem _).mp (List.getElem_mem _), fun hmemP => ?_,
              Or.inr (hqv0 ▸ (hqadj (iq - 1) iq (by omega) hiq).mpr (by omega))⟩
            have hin : q[iq - 1]'(by omega) ∈ ({v0} : Finset V) :=
              hinter_eq ▸ Finset.mem_inter.mpr ⟨hmemP, (hqmem _).mp (List.getElem_mem _)⟩
            have hidx_eq := (List.nodup_iff_injective_getElem.mp hqnd)
              (a₁ := ⟨iq - 1, by omega⟩) (a₂ := ⟨iq, hiq⟩)
              ((Finset.mem_singleton.mp hin).trans hqv0.symm)
            simp at hidx_eq
            omega
        obtain ⟨w, hwQ, hwnotP, hvw_adj⟩ := hwnbr
        -- Since `|P| ≥ 3`, pick two distinct vertices `u₁, u₂ ∈ P \ {v0}` (neither lies in `Q`).
        have hdiff_ge2 : 2 ≤ (P.erase v0).card := by
          rw [Finset.card_erase_of_mem hv0P]; omega
        obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.erase v0).card)
        have hu₁_notQ : u₁ ∉ Q := fun h =>
          (Finset.mem_erase.mp hu₁).1 (Finset.mem_singleton.mp
            (hinter_eq ▸ Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hu₁).2, h⟩))
        have hu₂_notQ : u₂ ∉ Q := fun h =>
          (Finset.mem_erase.mp hu₂).1 (Finset.mem_singleton.mp
            (hinter_eq ▸ Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hu₂).2, h⟩))
        -- By modularity of `P` and `Q`, both `u₁` and `u₂` have the SAME directed arc with `v0`!
        obtain ⟨hPmod, p, hpnd, _, hpmem, hpadj⟩ := hP
        obtain ⟨i0, hi0, hp0⟩ := List.mem_iff_getElem.mp ((hpmem v0).mpr hv0P)
        obtain ⟨i1, hi1, hp1⟩ :=
          List.mem_iff_getElem.mp ((hpmem u₁).mpr (Finset.mem_erase.mp hu₁).2)
        obtain ⟨i2, hi2, hp2⟩ :=
          List.mem_iff_getElem.mp ((hpmem u₂).mpr (Finset.mem_erase.mp hu₂).2)
        rcases hvw_adj with hv0w | hwv0
        · have hu1w : G.Adj u₁ w :=
          (hPmod v0 hv0P u₁ (Finset.mem_erase.mp hu₁).2 w hwnotP).2.mp hv0w
          have hu2w : G.Adj u₂ w :=
            (hPmod v0 hv0P u₂ (Finset.mem_erase.mp hu₂).2 w hwnotP).2.mp hv0w
          have hu1v : G.Adj u₁ v0 := (hQmod v0 hv0Q w hwQ u₁ hu₁_notQ).1.mpr hu1w
          have hu2v : G.Adj u₂ v0 := (hQmod v0 hv0Q w hwQ u₂ hu₂_notQ).1.mpr hu2w
          have h1 : i0 = i1 + 1 := (hpadj i1 i0 hi1 hi0).mp (hp1.symm ▸ hp0.symm ▸ hu1v)
          have h2 : i0 = i2 + 1 := (hpadj i2 i0 hi2 hi0).mp (hp2.symm ▸ hp0.symm ▸ hu2v)
          have hi12 : i1 = i2 := by omega
          subst hi12
          exact absurd (hp1.symm.trans hp2) hu12
        · have hwu1 : G.Adj w u₁ :=
            (hPmod v0 hv0P u₁ (Finset.mem_erase.mp hu₁).2 w hwnotP).1.mp hwv0
          have hwu2 : G.Adj w u₂ :=
            (hPmod v0 hv0P u₂ (Finset.mem_erase.mp hu₂).2 w hwnotP).1.mp hwv0
          have hv0u1 : G.Adj v0 u₁ := (hQmod v0 hv0Q w hwQ u₁ hu₁_notQ).2.mpr hwu1
          have hv0u2 : G.Adj v0 u₂ := (hQmod v0 hv0Q w hwQ u₂ hu₂_notQ).2.mpr hwu2
          have h1 : i1 = i0 + 1 := (hpadj i0 i1 hi0 hi1).mp (hp0.symm ▸ hp1.symm ▸ hv0u1)
          have h2 : i2 = i0 + 1 := (hpadj i0 i2 hi0 hi2).mp (hp0.symm ▸ hp2.symm ▸ hv0u2)
          have hi12 : i1 = i2 := by omega
          subst hi12
          exact absurd (hp1.symm.trans hp2) hu12

/-! ### Sharp Uniqueness Repair of Theorem 9 for Transitive-Triangle-Free DAGs -/

/-- **Sharp Repair of Theorem 9 (`th:module-decomp`)**: on any finite transitive-triangle-free DAG
`G` (in particular, any transitively reduced DAG / Hasse diagram), the minimum partition of `V(G)`
into path modules and independent set modules is **unique**. -/
theorem unique_minPathISModularPartition_of_transitiveTriangleFree [Fintype V] [DecidableEq V]
    {G : Digraph V} (hDAG : IsDAG G) (httf : IsTransitiveTriangleFree G)
    {P₁ P₂ : Finset (Finset V)}
    (hP₁ : IsPathOrISModularPartition G P₁) (hP₂ : IsPathOrISModularPartition G P₂)
    (hmin₁ : P₁.card = minPathISModuleCount G) (hmin₂ : P₂.card = minPathISModuleCount G) :
    P₁ = P₂ := by
  -- Define the canonical maximal block of each vertex `v`:
  -- (A) `falseTwinClass G v` if size ≥ 2;
  -- (B) unique `P_{≥3}` path module containing `v` if one exists;
  -- (C) unique `P₂` path module `{u, v}` containing `v` if one exists (unique by `httf`!);
  -- (D) `{v}` otherwise.
  have hloopless : ∀ v, ¬ G.Adj v v := hDAG.irrefl
  -- Helper: any two `P₂`-modules in a transitive-triangle-free DAG are either equal or disjoint!
  have hp2_eq_or_disj : ∀ {A B : Finset V},
      IsPathModule G A → A.card = 2 → IsPathModule G B → B.card = 2 → A = B ∨ Disjoint A B := by
    intro A B hA hA2 hB hB2
    by_cases hdisj : Disjoint A B
    · exact Or.inr hdisj
    · left
      rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨v, hvA, hvB⟩ := hdisj
      obtain ⟨a, haA, hav⟩ := Finset.exists_mem_ne (by omega : 2 ≤ A.card) v
      obtain ⟨b, hbB, hbv⟩ := Finset.exists_mem_ne (by omega : 2 ≤ B.card) v
      have hA_eq : A = {v, a} := by
        apply (Finset.eq_of_subset_of_card_le _ (by rw [hA2, Finset.card_pair hav.symm])).symm
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hB_eq : B = {v, b} := by
        apply (Finset.eq_of_subset_of_card_le _ (by rw [hB2, Finset.card_pair hbv.symm])).symm
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [hA_eq] at hA; rw [hB_eq] at hB
      have hltA := (isPathModule_pair_iff hDAG hav.symm).mp hA
      have hltB := (isPathModule_pair_iff hDAG hbv.symm).mp hB
      have hab : a = b := by
        rcases hltA with h1 | h1 <;> rcases hltB with h2 | h2
        · exact linearTwin_right_unique hDAG h1 h2
        · exact absurd (linearTwin_no_chain3_of_ttf hDAG httf h2 h1) id
        · exact absurd (linearTwin_no_chain3_of_ttf hDAG httf h1 h2) id
        · exact linearTwin_left_unique hDAG h1 h2
      rw [hA_eq, hB_eq, hab]
  -- Define the set of ALL maximal nontrivial blocks plus uncovered singletons.
  let IsMaxBlock (B : Finset V) : Prop :=
    (∃ v, B = falseTwinClass G v ∧ 2 ≤ B.card) ∨
    (IsPathModule G B ∧ 2 ≤ B.card) ∨
    (∃ v, B = {v} ∧ (falseTwinClass G v).card = 1 ∧ ∀ Q : Finset V, IsPathModule G Q → v ∈ Q →
      Q.card = 1)
  have hB_valid : ∀ B, IsMaxBlock B → B.Nonempty ∧ (IsPathModule G B ∨ IsIndepSetModule G B) := by
    intro B hB
    rcases hB with ⟨v, rfl, _⟩ | ⟨hP, _⟩ | ⟨v, rfl, _, _⟩
    · exact ⟨⟨v, mem_falseTwinClass.mpr (falseTwin_refl G v)⟩,
        Or.inr (isIndepSetModule_falseTwinClass hloopless v)⟩
    · exact ⟨isPathModule_nonempty hP, Or.inl hP⟩
    · exact ⟨Finset.singleton_nonempty v, Or.inr (isIndepSetModule_singleton hloopless v)⟩
  have hB_eq_or_disj : ∀ B₁ B₂, IsMaxBlock B₁ → IsMaxBlock B₂ → B₁ = B₂ ∨ Disjoint B₁ B₂ := by
    intro B₁ B₂ h1 h2
    rcases h1 with ⟨v₁, rfl, hc₁⟩ | ⟨hP₁, hc₁⟩ | ⟨v₁, rfl, hf₁, hp₁⟩ <;>
      rcases h2 with ⟨v₂, rfl, hc₂⟩ | ⟨hP₂, hc₂⟩ | ⟨v₂, rfl, hf₂, hp₂⟩
    · by_cases hdisj : Disjoint (falseTwinClass G v₁) (falseTwinClass G v₂)
      · exact Or.inr hdisj
      · left; rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨w, hw1, hw2⟩ := hdisj
        exact (falseTwinClass_eq_of_mem hw1).symm.trans (falseTwinClass_eq_of_mem hw2)
    · exact Or.inr (disjoint_indepSetModule_pathModule
        (isIndepSetModule_falseTwinClass hloopless v₁) hc₁ hP₂ hc₂)
    · right; rw [Finset.disjoint_singleton_right]
      intro hv₂; have h := falseTwinClass_eq_of_mem hv₂; rw [h] at hf₂; omega
    · exact Or.inr (disjoint_indepSetModule_pathModule
        (isIndepSetModule_falseTwinClass hloopless v₂) hc₂ hP₁ hc₁).symm
    · by_cases h3₁ : 3 ≤ B₁.card
      · exact pathModule_ge3_eq_or_disjoint hP₁ h3₁ hP₂ hc₂
      · by_cases h3₂ : 3 ≤ B₂.card
        · rcases pathModule_ge3_eq_or_disjoint hP₂ h3₂ hP₁ hc₁ with h | h
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        · exact hp2_eq_or_disj hP₁ (by omega) hP₂ (by omega)
    · right; rw [Finset.disjoint_singleton_right]
      intro hv₂; have := hp₂ B₁ hP₁ hv₂; omega
    · right; rw [Finset.disjoint_singleton_left]
      intro hv₁; have h := falseTwinClass_eq_of_mem hv₁; rw [h] at hf₁; omega
    · right; rw [Finset.disjoint_singleton_left]
      intro hv₁; have := hp₁ B₂ hP₂ hv₁; omega
    · by_cases h : v₁ = v₂
      · exact Or.inl (by rw [h])
      · exact Or.inr (Finset.disjoint_singleton.mpr h)
  -- Every vertex `v` lies in some `IsMaxBlock`.
  have hcov_B : ∀ v : V, ∃ B : Finset V, IsMaxBlock B ∧ v ∈ B := by
    intro v
    by_cases hft : 2 ≤ (falseTwinClass G v).card
    · exact ⟨falseTwinClass G v, Or.inl ⟨v, rfl, hft⟩, mem_falseTwinClass.mpr (falseTwin_refl G v)⟩
    · by_cases hpath : ∃ Q : Finset V, IsPathModule G Q ∧ v ∈ Q ∧ 2 ≤ Q.card
      · obtain ⟨Q, hQ, hvQ, hQ2⟩ := hpath
        exact ⟨Q, Or.inr (Or.inl ⟨hQ, hQ2⟩), hvQ⟩
      · push Not at hpath
        have hft1 : (falseTwinClass G v).card = 1 := by
          have hpos : 0 < (falseTwinClass G v).card :=
            Finset.card_pos.mpr ⟨v, mem_falseTwinClass.mpr (falseTwin_refl G v)⟩
          omega
        refine ⟨{v}, Or.inr (Or.inr ⟨v, rfl, hft1, fun Q hQ hvQ => ?_⟩),
          Finset.mem_singleton_self v⟩
        have hpos : 0 < Q.card := Finset.card_pos.mpr ⟨v, hvQ⟩
        have hlt2 := hpath Q hQ hvQ
        omega
  -- Form the canonical partition `C0`.
  let C0 : Finset (Finset V) := Finset.univ.image fun v : V => Classical.choose (hcov_B v)
  have hC0_max : ∀ B ∈ C0, IsMaxBlock B := by
    intro B hB; obtain ⟨v, _, rfl⟩ :=
      Finset.mem_image.mp hB; exact (Classical.choose_spec (hcov_B v)).1
  have hC0_part : IsPathOrISModularPartition G C0 := by
    refine ⟨fun B hB => hB_valid B (hC0_max B hB), fun B₁ hB₁ B₂ hB₂ hne => ?_, ?_⟩
    · rcases hB_eq_or_disj B₁ B₂ (hC0_max B₁ hB₁) (hC0_max B₂ hB₂) with h | h
      · exact absurd h hne
      · exact h
    · ext v
      simp only [C0, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq,
        iff_true]
      exact ⟨Classical.choose (hcov_B v), ⟨v, rfl⟩, (Classical.choose_spec (hcov_B v)).2⟩
  -- Prove EVERY `IsPathOrISModularPartition G P` refines `C0`, so `P.card = min → P = C0`!
  have hrefines : ∀ P : Finset (Finset V), IsPathOrISModularPartition G P →
      P.card = minPathISModuleCount G → P = C0 := by
    intro P hP hPmin
    have hX_sub_B : ∀ X ∈ P, ∀ B ∈ C0, ¬ Disjoint X B → X ⊆ B := by
      intro X hX B hB hnd
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨v, hvX, hvB⟩ := hnd
      by_cases hX1 : X.card = 1
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hX1
        have huv : v = u := Finset.mem_singleton.mp hvX
        rw [← huv, Finset.singleton_subset_iff]; exact hvB
      · have hX2 : 2 ≤ X.card := by have := Finset.card_pos.mpr (hP.1 X hX).1; omega
        rcases (hP.1 X hX).2 with hXpath | hXis
        · -- `X` is a path module of size ≥ 2, so `IsMaxBlock X`, hence `X = B`!
          rcases hB_eq_or_disj X B (Or.inr (Or.inl ⟨hXpath, hX2⟩)) (hC0_max B hB) with rfl | hdisj
          · exact Finset.Subset.rfl
          · exact absurd hvB (Finset.disjoint_left.mp hdisj hvX)
        · -- `X` is an IS module of size ≥ 2, so `X ⊆ falseTwinClass G v`, which is `IsMaxBlock`.
          have hsub_ft : X ⊆ falseTwinClass G v := fun u hu =>
            mem_falseTwinClass.mpr (falseTwin_of_mem_isIndepSetModule hXis hvX hu)
          have hft2 : 2 ≤ (falseTwinClass G v).card := hX2.trans (Finset.card_le_card hsub_ft)
          rcases hB_eq_or_disj (falseTwinClass G v) B (Or.inl ⟨v, rfl, hft2⟩) (hC0_max B hB) with
            heq | hdisj
          · exact heq ▸ hsub_ft
          · exact absurd hvB (Finset.disjoint_left.mp hdisj
              (mem_falseTwinClass.mpr (falseTwin_refl G v)))
    -- Every `B ∈ C0` contains at least one `X ∈ P`!
    have hsurj : ∀ B ∈ C0, ∃ X ∈ P, X ⊆ B := by
      intro B hB
      obtain ⟨v, hvB⟩ := (hC0_part.1 B hB).1
      have hvP : v ∈ P.biUnion id := hP.2.2 ▸ Finset.mem_univ v
      obtain ⟨X, hXP, hvX⟩ := Finset.mem_biUnion.mp hvP
      exact ⟨X, hXP, hX_sub_B X hXP B hB (Finset.not_disjoint_iff.mpr ⟨v, hvX, hvB⟩)⟩
    let g : {B // B ∈ C0} → Finset V := fun b => Classical.choose (hsurj b.val b.property)
    have hg_mem : ∀ b, g b ∈ P := fun b => (Classical.choose_spec (hsurj b.val b.property)).1
    have hg_sub : ∀ b, g b ⊆ b.val := fun b => (Classical.choose_spec (hsurj b.val b.property)).2
    have hg_inj : Set.InjOn g C0.attach := by
      intro b₁ _ b₂ _ heq
      apply Subtype.ext
      obtain ⟨x, hx⟩ := (hP.1 _ (hg_mem b₁)).1
      by_contra hne
      exact Finset.disjoint_left.mp (hC0_part.2.1 b₁.property b₂.property hne)
        (hg_sub b₁ hx) (hg_sub b₂ (heq ▸ hx))
    have hcard_le : C0.card ≤ P.card := by
      have h1 := Finset.card_le_card_of_injOn g (fun b _ => hg_mem b) hg_inj
      simpa using h1
    have hcard_ge : P.card ≤ C0.card := hPmin ▸ (minPathISModuleCount_spec hloopless).2 C0 hC0_part
    have hcard_eq : P.card = C0.card := le_antisymm hcard_ge hcard_le
    have himg_eq : C0.attach.image g = P := by
      apply Finset.eq_of_subset_of_card_le
      · intro X hX; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hX; exact hg_mem b
      · rw [Finset.card_image_of_injOn hg_inj, Finset.card_attach, hcard_eq]
    have hC0_sub_P : C0 ⊆ P := by
      intro B hB
      have hBeq : B = g ⟨B, hB⟩ := by
        apply Finset.Subset.antisymm _ (hg_sub ⟨B, hB⟩)
        intro x hxB
        have hxP : x ∈ P.biUnion id := hP.2.2 ▸ Finset.mem_univ x
        obtain ⟨X, hXP, hxX⟩ := Finset.mem_biUnion.mp hxP
        rw [← himg_eq] at hXP
        obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hXP
        have hb'_eq : b'.val = B := by
          by_contra hne
          exact Finset.disjoint_left.mp (hC0_part.2.1 b'.property hB hne) (hg_sub b' hxX) hxB
        have hsub_eq : b' = ⟨B, hB⟩ := Subtype.ext hb'_eq
        rwa [← hsub_eq]
      rw [hBeq]; exact hg_mem ⟨B, hB⟩
    exact (Finset.eq_of_subset_of_card_le hC0_sub_P hcard_eq.le).symm
  exact (hrefines P₁ hP₁ hmin₁).trans (hrefines P₂ hP₂ hmin₂).symm

end ThreeBlockStructure

end Papers.arxiv_2312_01804
