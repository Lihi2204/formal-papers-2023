module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Equi, Arianne Meijer - van de
   Griend, Veli Mäkinen, "From Bit-Parallelism to Quantum String Matching for Labelled Graphs",
   arXiv:2302.02848, https://arxiv.org/abs/2302.02848. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Layered
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Quiver.Path.Vertices

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Quantum String Matching on Plain Text and Level DAGs

This module establishes the foundational mathematical definitions for `arXiv:2302.02848`
(*From Bit-Parallelism to Quantum String Matching for Labelled Graphs*, Sections 2, 3, and 5.2):

- Exact and cyclic string matching predicates on strings and finite arrays.
- Node-labeled directed graphs (`LabeledDigraph`), directed paths, and the **String Matching in
  Labeled Graphs** (`SMLG`) problem (Problem 1, `main.tex:133–136`).
- Level DAGs via `Cslib.LayeredDigraph` and finite topologically ordered `IndexedLevelDAG`,
  together with the relation between `Cslib.LayeredDigraph` and the equal-path-length condition
  (including a 5-vertex counterexample showing equal-path-length does not imply a level grading).
- The classical Shift-And algorithm for plain text and for indexed level DAGs
  (Section 5.2, `main.tex:264–282`) with exact correctness proofs.
- Unitary gate primitives on finite-dimensional Hilbert spaces (`EuclideanSpace ℂ ι`, reusing
  `Cslib.Quantum.ket` and `Cslib.Quantum.measureProb`), including permutation/involution unitaries,
  De Morgan OR gates, QRAM character swaps, and equal-superposition branch states.
-/

public section

namespace Papers.arxiv_2302_02848

open Finset

/-! ### Strings and Plain-Text Matching (Sections 2 & 4) -/

/-- Pattern `P` occurs as a contiguous substring of text `T` starting at 0-based index `i`. -/
def HasSubstringMatch {α : Type*} (T P : List α) (i : ℕ) : Prop :=
  i + P.length ≤ T.length ∧ ∀ (j : Fin P.length), T[i + j.val]? = some P[j.val]

/-- Pattern `P` occurs somewhere as a contiguous substring of text `T`. -/
def HasPlainTextMatch {α : Type*} (T P : List α) : Prop :=
  ∃ i, HasSubstringMatch T P i

/-- For a nonempty pattern `P`, `HasSubstringMatch T P i` holds iff
`(T.drop i).take P.length = P`. -/
theorem hasSubstringMatch_iff_take_drop {α : Type*} (T P : List α) (hP : 0 < P.length) (i : ℕ) :
    HasSubstringMatch T P i ↔ (T.drop i).take P.length = P := by
  constructor
  · rintro ⟨hle, hchar⟩
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]
      omega
    · intro k hk₁ hk₂
      have hget := hchar ⟨k, hk₂⟩
      rw [List.getElem?_eq_getElem (by omega)] at hget
      have hval : T[i + k]'(by omega) = P[k] := Option.some.inj hget
      simpa [List.getElem_take, List.getElem_drop] using hval
  · intro h
    have hlen : ((T.drop i).take P.length).length = P.length := congrArg List.length h
    simp only [List.length_take, List.length_drop] at hlen
    have hle : i + P.length ≤ T.length := by omega
    refine ⟨hle, fun j ↦ ?_⟩
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1
    have hjk := congrArg (fun l ↦ l[j.val]?) h
    simp only [List.getElem?_take_of_lt j.isLt, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega : i + j.val < T.length),
      List.getElem?_eq_getElem j.isLt] at hjk
    exact Option.some.inj hjk

/-- Non-cyclic prefix match on finite arrays: `T[i..i+j] = P[0..j]` with `i + j < n`. -/
def HasPrefixMatchFin {α : Type*} {n m : ℕ} (T : Fin n → α) (P : Fin m → α)
    (i j : ℕ) : Prop :=
  ∃ h : i + j < n, ∀ (r : ℕ), (hr : r ≤ j) → (hrm : r < m) → T ⟨i + r, by omega⟩ = P ⟨r, hrm⟩

/-- Exact non-cyclic full match of `P : Fin m → α` in `T : Fin n → α` starting at `i`. -/
def HasExactMatchFin {α : Type*} {n m : ℕ} (T : Fin n → α) (P : Fin m → α) (i : ℕ) : Prop :=
  ∃ h : i + m ≤ n, ∀ (r : Fin m), T ⟨i + r.val, by omega⟩ = P r

/-- Cyclic prefix match on `T : Fin n → α`: `T[(i + r) mod n] = P[r]` for `0 ≤ r ≤ j` (`r < m`). -/
def HasCyclicPrefixMatch {α : Type*} {n m : ℕ} (hn : 0 < n) (T : Fin n → α) (P : Fin m → α)
    (i : Fin n) (j : ℕ) : Prop :=
  ∀ (r : ℕ), r ≤ j → (hrm : r < m) → T ⟨(i.val + r) % n, Nat.mod_lt _ hn⟩ = P ⟨r, hrm⟩

/-- Cyclic full match of `P : Fin m → α` in `T : Fin n → α` starting at `i`. -/
def HasCyclicMatch {α : Type*} {n m : ℕ} (hn : 0 < n) (T : Fin n → α) (P : Fin m → α)
    (i : Fin n) : Prop :=
  ∀ (r : Fin m), T ⟨(i.val + r.val) % n, Nat.mod_lt _ hn⟩ = P r

/-- Semantic characterization of `HasPrefixMatchFin`. -/
theorem hasPrefixMatchFin_iff {α : Type*} {n m : ℕ} (T : Fin n → α) (P : Fin m → α) (i j : ℕ) :
    HasPrefixMatchFin T P i j ↔
      ∃ h : i + j < n, ∀ (r : ℕ), (hr : r ≤ j) → (hrm : r < m) →
        T ⟨i + r, by omega⟩ = P ⟨r, hrm⟩ :=
  Iff.rfl

/-- Semantic characterization of `HasExactMatchFin`. -/
theorem hasExactMatchFin_iff {α : Type*} {n m : ℕ} (T : Fin n → α) (P : Fin m → α) (i : ℕ) :
    HasExactMatchFin T P i ↔
      ∃ h : i + m ≤ n, ∀ (r : Fin m), T ⟨i + r.val, by omega⟩ = P r :=
  Iff.rfl

/-- Semantic characterization of `HasCyclicPrefixMatch`. -/
theorem hasCyclicPrefixMatch_iff {α : Type*} {n m : ℕ} (hn : 0 < n) (T : Fin n → α)
    (P : Fin m → α) (i : Fin n) (j : ℕ) :
    HasCyclicPrefixMatch hn T P i j ↔
      ∀ (r : ℕ), r ≤ j → (hrm : r < m) →
        T ⟨(i.val + r) % n, Nat.mod_lt _ hn⟩ = P ⟨r, hrm⟩ :=
  Iff.rfl

/-- Semantic characterization of `HasCyclicMatch`. -/
theorem hasCyclicMatch_iff {α : Type*} {n m : ℕ} (hn : 0 < n) (T : Fin n → α) (P : Fin m → α)
    (i : Fin n) :
    HasCyclicMatch hn T P i ↔
      ∀ (r : Fin m), T ⟨(i.val + r.val) % n, Nat.mod_lt _ hn⟩ = P r :=
  Iff.rfl

/-- When `i + j < n`, cyclic prefix matching coincides with non-cyclic prefix matching. -/
theorem hasCyclicPrefixMatch_iff_hasPrefixMatchFin {α : Type*} {n m : ℕ} (hn : 0 < n)
    (T : Fin n → α) (P : Fin m → α) (i : Fin n) (j : ℕ) (hbound : i.val + j < n) :
    HasCyclicPrefixMatch hn T P i j ↔ HasPrefixMatchFin T P i.val j := by
  constructor
  · intro h
    refine ⟨hbound, fun r hr hrm ↦ ?_⟩
    have hmod : (i.val + r) % n = i.val + r := Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using h r hr hrm
  · rintro ⟨_, h⟩ r hr hrm
    have hmod : (i.val + r) % n = i.val + r := Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using h r hr hrm

/-- For `0 < m`, cyclic prefix matching up to `j = m - 1` is cyclic full matching. -/
theorem hasCyclicPrefixMatch_last_iff {α : Type*} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (T : Fin n → α) (P : Fin m → α) (i : Fin n) :
    HasCyclicPrefixMatch hn T P i (m - 1) ↔ HasCyclicMatch hn T P i := by
  constructor
  · intro h r
    exact h r.val (by omega) r.isLt
  · intro h r _ hrm
    exact h ⟨r, hrm⟩

/-- When `i + m ≤ n`, cyclic full matching coincides with exact non-cyclic matching. -/
theorem hasCyclicMatch_iff_hasExactMatchFin {α : Type*} {n m : ℕ} (hn : 0 < n)
    (T : Fin n → α) (P : Fin m → α) (i : Fin n) (hbound : i.val + m ≤ n) :
    HasCyclicMatch hn T P i ↔ HasExactMatchFin T P i.val := by
  constructor
  · intro h
    refine ⟨hbound, fun r ↦ ?_⟩
    have hmod : (i.val + r.val) % n = i.val + r.val := Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using h r
  · rintro ⟨_, h⟩ r
    have hmod : (i.val + r.val) % n = i.val + r.val := Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using h r

/-! ### Labeled Digraphs, SMLG (Problem 1), and Level DAGs (Sections 2 & 5) -/

/-- The underlying thin quiver of a `Digraph V`, with at most one arrow between any two vertices. -/
abbrev digraphQuiver {V : Type*} (G : Digraph V) : Quiver V where
  Hom a b := PLift (G.Adj a b)

/-- Directed paths in a `Digraph V`. -/
abbrev DigraphPath {V : Type*} (G : Digraph V) (a b : V) :=
  @Quiver.Path V (digraphQuiver G) a b

/-- A digraph is acyclic if every closed directed path has length zero. -/
def IsAcyclicDigraph {V : Type*} (G : Digraph V) : Prop :=
  ∀ (v : V) (p : DigraphPath G v v), @Quiver.Path.length V (digraphQuiver G) v v p = 0

/-- The prose equal-path-length property (`main.tex:110, 285`): for every two vertices `u, v`,
all directed paths from `u` to `v` have the same length. -/
def HasEqualPathLengths {V : Type*} (G : Digraph V) : Prop :=
  ∀ (u v : V) (p q : DigraphPath G u v),
    @Quiver.Path.length V (digraphQuiver G) u v p =
      @Quiver.Path.length V (digraphQuiver G) u v q

/-- Every `Cslib.LayeredDigraph` is acyclic (`Cslib.LayeredDigraph.Path.layer_end`). -/
theorem layeredDigraph_isAcyclic {V : Type*} (G : Cslib.LayeredDigraph V) :
    IsAcyclicDigraph G.toDigraph := by
  intro v p
  have h : G.layer v = G.layer v + @Quiver.Path.length V (digraphQuiver G.toDigraph) v v p :=
    Cslib.LayeredDigraph.Path.layer_end (G := G) p
  omega

/-- Every `Cslib.LayeredDigraph` has equal path lengths between any pair of vertices. -/
theorem layeredDigraph_hasEqualPathLengths {V : Type*} (G : Cslib.LayeredDigraph V) :
    HasEqualPathLengths G.toDigraph := by
  intro u v p q
  have hp : G.layer v = G.layer u + @Quiver.Path.length V (digraphQuiver G.toDigraph) u v p :=
    Cslib.LayeredDigraph.Path.layer_end (G := G) p
  have hq : G.layer v = G.layer u + @Quiver.Path.length V (digraphQuiver G.toDigraph) u v q :=
    Cslib.LayeredDigraph.Path.layer_end (G := G) q
  omega

/-- Five-vertex DAG with edges `0→1, 1→2, 3→2, 3→4, 0→4`: every pair of vertices has at most one
directed path between them (hence equal path lengths), yet no `Cslib.LayeredDigraph` grading
exists because `0→1→2←3→4←0` forms an unbalanced undirected cycle of net length `2 - 1 + 1 - 1 = 1`.
-/
def unbalancedEqualPathDigraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 0 ∧ v = 4)

private theorem unbalanced_adj_cases {u v : Fin 5} (h : unbalancedEqualPathDigraph.Adj u v) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 0 ∧ v = 4) :=
  h

private def unbalancedRank : Fin 5 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 2

private theorem unbalanced_rank_lt {u v : Fin 5} (h : unbalancedEqualPathDigraph.Adj u v) :
    unbalancedRank u < unbalancedRank v := by
  rcases unbalanced_adj_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem unbalanced_path_rank_le {u v : Fin 5}
    (p : DigraphPath unbalancedEqualPathDigraph u v) :
    unbalancedRank u + @Quiver.Path.length _ (digraphQuiver unbalancedEqualPathDigraph) u v p ≤
      unbalancedRank v := by
  induction p with
  | nil => simp
  | cons p e ih =>
    have hlt := unbalanced_rank_lt e.down
    change unbalancedRank u + (@Quiver.Path.length _ (digraphQuiver _) _ _ p + 1) ≤ _
    omega

/-- `unbalancedEqualPathDigraph` is acyclic. -/
theorem unbalancedEqualPathDigraph_isAcyclic : IsAcyclicDigraph unbalancedEqualPathDigraph := by
  intro v p
  have h := unbalanced_path_rank_le p
  omega

/-- Every pair of vertices in `unbalancedEqualPathDigraph` has all paths of the same length. -/
theorem unbalancedEqualPathDigraph_hasEqualPathLengths :
    HasEqualPathLengths unbalancedEqualPathDigraph := by
  intro u v p q
  have hlen : ∀ (a b : Fin 5) (r : DigraphPath unbalancedEqualPathDigraph a b),
      @Quiver.Path.length _ (digraphQuiver unbalancedEqualPathDigraph) a b r =
        if a = 0 ∧ b = 2 then 2 else if a = b then 0 else 1 := by
    intro a b r
    cases r with
    | nil =>
      split_ifs with h02 hEq
      · exfalso; exact absurd (h02.1.symm.trans h02.2) (by decide)
      · rfl
      · exact absurd rfl hEq
    | cons r₁ e₁ =>
      cases r₁ with
      | nil =>
        rcases unbalanced_adj_cases e₁.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      | cons r₂ e₂ =>
        cases r₂ with
        | nil =>
          rcases unbalanced_adj_cases e₂.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases unbalanced_adj_cases e₁.down with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
              ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            simp_all
        | cons r₃ e₃ =>
          have h1 := unbalanced_rank_lt e₁.down
          have h2 := unbalanced_rank_lt e₂.down
          have h3 := unbalanced_rank_lt e₃.down
          have hle : unbalancedRank b ≤ 2 := by
            fin_cases b <;> decide
          omega
  rw [hlen u v p, hlen u v q]

/-- **Counterexample to the converse of `layeredDigraph_hasEqualPathLengths`**: an acyclic digraph
satisfies `HasEqualPathLengths` (`main.tex:110, 285`) without admitting any layer grading
`layer : V → ℕ` with `Adj a b → layer b = layer a + 1`. -/
theorem not_exists_layeredDigraph_of_equalPathLengths :
    ∃ (G : Digraph (Fin 5)), IsAcyclicDigraph G ∧ HasEqualPathLengths G ∧
      ¬ ∃ (layer : Fin 5 → ℕ), ∀ a b, G.Adj a b → layer b = layer a + 1 := by
  refine ⟨unbalancedEqualPathDigraph, unbalancedEqualPathDigraph_isAcyclic,
    unbalancedEqualPathDigraph_hasEqualPathLengths, ?_⟩
  rintro ⟨layer, hlayer⟩
  have h01 : layer 1 = layer 0 + 1 := hlayer 0 1 (Or.inl ⟨rfl, rfl⟩)
  have h12 : layer 2 = layer 1 + 1 := hlayer 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h32 : layer 2 = layer 3 + 1 := hlayer 3 2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h34 : layer 4 = layer 3 + 1 := hlayer 3 4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have h04 : layer 4 = layer 0 + 1 := hlayer 0 4 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  omega

/-- A node-labeled directed graph `G = (V, E, ℓ)` over alphabet `α` (`main.tex:129`). -/
@[ext] structure LabeledDigraph (V α : Type*) extends Digraph V where
  /-- Node labeling function `ℓ : V → α`. -/
  label : V → α

namespace LabeledDigraph

variable {V α : Type*}

/-- Directed paths in a `LabeledDigraph`. -/
abbrev Path (G : LabeledDigraph V α) (a b : V) := DigraphPath G.toDigraph a b

/-- The string spelled by the node labels along a directed path `p`. -/
def Path.word {G : LabeledDigraph V α} {a b : V} (p : G.Path a b) : List α :=
  (@Quiver.Path.vertices V (digraphQuiver G.toDigraph) a b p).map G.label

@[simp] theorem Path.word_nil (G : LabeledDigraph V α) (v : V) :
    Path.word (G := G) (@Quiver.Path.nil V (digraphQuiver G.toDigraph) v) = [G.label v] := by
  rfl

@[simp] theorem Path.word_cons {G : LabeledDigraph V α} {a b c : V}
    (p : G.Path a b) (e : PLift (G.Adj b c)) :
    Path.word (G := G) (@Quiver.Path.cons V (digraphQuiver G.toDigraph) a b c p e) =
      Path.word p ++ [G.label c] := by
  simp [Path.word, Quiver.Path.vertices_cons]

theorem Path.word_length {G : LabeledDigraph V α} {a b : V} (p : G.Path a b) :
    p.word.length = @Quiver.Path.length V (digraphQuiver G.toDigraph) a b p + 1 := by
  simp [Path.word, Quiver.Path.vertices_length]

theorem Path.word_ne_nil {G : LabeledDigraph V α} {a b : V} (p : G.Path a b) :
    p.word ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [Path.word_length] at this
  simp at this

end LabeledDigraph

/-- Pattern `P` has a match in `G` ending at vertex `v` (`main.tex:131`). -/
def HasGraphMatchEndingAt {V α : Type*} (G : LabeledDigraph V α) (P : List α) (v : V) : Prop :=
  ∃ (u : V) (p : G.Path u v), p.word = P

/-- **Problem 1 (`SMLG`, `main.tex:133–136`)**: pattern `P` occurs as the label of some directed
path in the labeled graph `G`. -/
def HasGraphMatch {V α : Type*} (G : LabeledDigraph V α) (P : List α) : Prop :=
  ∃ (v : V), HasGraphMatchEndingAt G P v

/-- Prefix `P[0..j]` has a match in `G` ending at vertex `v`. -/
def HasPrefixMatchEndingAt {V α : Type*} (G : LabeledDigraph V α) (P : List α) (v : V)
    (j : ℕ) : Prop :=
  HasGraphMatchEndingAt G (P.take (j + 1)) v

/-- Semantic characterization of `HasPrefixMatchEndingAt`. -/
theorem hasPrefixMatchEndingAt_iff {V α : Type*} (G : LabeledDigraph V α) (P : List α) (v : V)
    (j : ℕ) :
    HasPrefixMatchEndingAt G P v j ↔ HasGraphMatchEndingAt G (P.take (j + 1)) v := by
  rfl

/-- Semantic characterization of `HasGraphMatchEndingAt`. -/
theorem hasGraphMatchEndingAt_iff {V α : Type*} (G : LabeledDigraph V α) (P : List α) (v : V) :
    HasGraphMatchEndingAt G P v ↔ ∃ (u : V) (p : G.Path u v), p.word = P :=
  Iff.rfl

/-- Semantic characterization of `HasGraphMatch`. -/
theorem hasGraphMatch_iff {V α : Type*} (G : LabeledDigraph V α) (P : List α) :
    HasGraphMatch G P ↔ ∃ (v : V), HasGraphMatchEndingAt G P v :=
  Iff.rfl

/-- A prefix match of length 1 (`P[0..0]`) ends at `v` iff `ℓ(v) = P[0]`. -/
theorem hasPrefixMatchEndingAt_zero_iff {V α : Type*} (G : LabeledDigraph V α) (P : List α)
    (hP : 0 < P.length) (v : V) :
    HasPrefixMatchEndingAt G P v 0 ↔ G.label v = P[0] := by
  have htake : P.take 1 = [P[0]] := by
    cases P with
    | nil => simp at hP
    | cons a l => rfl
  simp only [HasPrefixMatchEndingAt, HasGraphMatchEndingAt, Nat.zero_add, htake]
  constructor
  · rintro ⟨u, p, hp⟩
    cases p with
    | nil =>
      rw [LabeledDigraph.Path.word_nil] at hp
      exact (List.cons.inj hp).1
    | cons p' e =>
      have hlen := congrArg List.length hp
      rw [LabeledDigraph.Path.word_cons, List.length_append,
        LabeledDigraph.Path.word_length] at hlen
      simp at hlen
  · intro hv
    exact ⟨v, @Quiver.Path.nil V (digraphQuiver G.toDigraph) v, by simp [hv]⟩

/-- Recursive characterization of prefix matches (`j + 1 < |P|`): `P[0..j+1]` matches a path ending
at `v` iff `ℓ(v) = P[j+1]` and `P[0..j]` matches a path ending at some in-neighbor `u` of `v`. -/
theorem hasPrefixMatchEndingAt_succ_iff {V α : Type*} (G : LabeledDigraph V α) (P : List α)
    {j : ℕ} (hj : j + 1 < P.length) (v : V) :
    HasPrefixMatchEndingAt G P v (j + 1) ↔
      G.label v = P[j + 1] ∧ ∃ u, G.Adj u v ∧ HasPrefixMatchEndingAt G P u j := by
  have htake : P.take (j + 2) = P.take (j + 1) ++ [P[j + 1]] := List.take_succ_eq_append_getElem hj
  simp only [HasPrefixMatchEndingAt, HasGraphMatchEndingAt, htake]
  constructor
  · rintro ⟨w, p, hp⟩
    cases p with
    | nil =>
      have hlen := congrArg List.length hp
      rw [LabeledDigraph.Path.word_nil, List.length_append, List.length_take] at hlen
      simp only [List.length_singleton] at hlen
      omega
    | cons q e =>
      rw [LabeledDigraph.Path.word_cons] at hp
      have hq : LabeledDigraph.Path.word (G := G) q = P.take (j + 1) :=
        List.append_inj_left' hp rfl
      have hv : [G.label v] = [P[j + 1]] := List.append_inj_right' hp rfl
      exact ⟨(List.cons.inj hv).1, _, e.down, w, q, hq⟩
  · rintro ⟨hv, u, hadj, w, q, hq⟩
    refine ⟨w, @Quiver.Path.cons V (digraphQuiver G.toDigraph) w u v q ⟨hadj⟩, ?_⟩
    rw [LabeledDigraph.Path.word_cons, hq, hv]

/-- For nonempty `P`, `P[0..|P|-1]` matches at `v` iff the full pattern `P` matches at `v`. -/
theorem hasPrefixMatchEndingAt_last_iff {V α : Type*} (G : LabeledDigraph V α) (P : List α)
    (hP : 0 < P.length) (v : V) :
    HasPrefixMatchEndingAt G P v (P.length - 1) ↔ HasGraphMatchEndingAt G P v := by
  simp [HasPrefixMatchEndingAt, Nat.sub_add_cancel hP]

/-- A finite topologically level-ordered labeled level DAG (`main.tex:129, 285, 305, 472`):
vertices `Fin numVertices` are partitioned into `numLevels` levels `L_0, ..., L_{L-1}` in
non-decreasing layer order, every edge advances exactly one layer (`Cslib.LayeredDigraph`), and
`L_0` consists precisely of all vertices with in-degree `0`. -/
structure IndexedLevelDAG (α : Type*) where
  /-- Number of vertices `n = |V|`. -/
  numVertices : ℕ
  /-- Number of levels `L`. -/
  numLevels : ℕ
  /-- Underlying layered digraph structure on `Fin numVertices`. -/
  toLayered : Cslib.LayeredDigraph (Fin numVertices)
  /-- Node labeling function `ℓ : V → α`. -/
  label : Fin numVertices → α
  /-- Every vertex lies in a level strictly below `numLevels`. -/
  layer_lt : ∀ v, toLayered.layer v < numLevels
  /-- Vertices are indexed in non-decreasing level order (hence topological order). -/
  layer_mono : ∀ {u v : Fin numVertices}, u ≤ v → toLayered.layer u ≤ toLayered.layer v
  /-- Level `0` consists precisely of source nodes (in-degree `0`). -/
  source_iff_layer_zero : ∀ v : Fin numVertices,
    toLayered.layer v = 0 ↔ ∀ u, ¬ toLayered.Adj u v
  /-- Decidability of adjacency for algorithmic enumeration of in-neighbors. -/
  decAdj : DecidableRel toLayered.Adj

attribute [instance] IndexedLevelDAG.decAdj

namespace IndexedLevelDAG

variable {α : Type*} (G : IndexedLevelDAG α)

/-- The underlying `LabeledDigraph` of an `IndexedLevelDAG`. -/
@[expose] def toLabeledDigraph : LabeledDigraph (Fin G.numVertices) α where
  Adj := G.toLayered.Adj
  label := G.label

@[simp] theorem toLabeledDigraph_adj (u v : Fin G.numVertices) :
    G.toLabeledDigraph.Adj u v ↔ G.toLayered.Adj u v := Iff.rfl

@[simp] theorem toLabeledDigraph_label (v : Fin G.numVertices) :
    G.toLabeledDigraph.label v = G.label v := rfl

/-- Topological ordering: every edge `(u, v)` satisfies `u < v`. -/
theorem adj_lt {u v : Fin G.numVertices} (h : G.toLayered.Adj u v) : u < v := by
  by_contra hle
  have hvu : v ≤ u := le_of_not_gt hle
  have hlayer := G.layer_mono hvu
  have hadj := G.toLayered.layer_adj h
  omega

/-- Every edge into a vertex at level `l` comes from a vertex at level `l - 1`. -/
theorem layer_of_adj {u v : Fin G.numVertices} (h : G.toLayered.Adj u v) :
    G.toLayered.layer u + 1 = G.toLayered.layer v :=
  (G.toLayered.layer_adj h).symm

/-- Every vertex at level `l ≥ 1` has at least one in-neighbor. -/
theorem exists_inNeighbor_of_layer_pos {v : Fin G.numVertices} (hv : 0 < G.toLayered.layer v) :
    ∃ u, G.toLayered.Adj u v := by
  by_contra h
  push Not at h
  have h0 := (G.source_iff_layer_zero v).mpr h
  omega

/-- List of in-neighbors of vertex `v` in topological index order (`in_i`, `main.tex:129, 295`). -/
abbrev inNeighbors (v : Fin G.numVertices) : List (Fin G.numVertices) :=
  (List.finRange G.numVertices).filter fun u ↦ decide (G.toLayered.Adj u v)

/-- Membership in `G.inNeighbors v` is equivalent to `G.toLayered.Adj u v`. -/
theorem mem_inNeighbors_iff {u v : Fin G.numVertices} :
    u ∈ G.inNeighbors v ↔ G.toLayered.Adj u v := by
  simp [inNeighbors]

/-- In-degree `D_i = |in(v_i)|` of vertex `v`. -/
abbrev inDeg (v : Fin G.numVertices) : ℕ := (G.inNeighbors v).length

/-- The length of `G.inNeighbors v` equals `G.inDeg v`. -/
theorem length_inNeighbors (v : Fin G.numVertices) :
    (G.inNeighbors v).length = G.inDeg v := by
  rfl

/-- Total number of edges `|E| = ∑_i D_i`. -/
def numEdges : ℕ := ∑ v : Fin G.numVertices, G.inDeg v

/-- Edge count `|E|` equals the sum of vertex in-degrees. -/
theorem numEdges_eq : G.numEdges = ∑ v : Fin G.numVertices, G.inDeg v := by
  rfl

/-- Every vertex at level `l ≥ 1` has strictly positive in-degree `D_i ≥ 1`. -/
theorem inDeg_pos_of_layer_pos {v : Fin G.numVertices} (hv : 0 < G.toLayered.layer v) :
    0 < G.inDeg v := by
  obtain ⟨u, hu⟩ := G.exists_inNeighbor_of_layer_pos hv
  exact List.length_pos_of_mem ((G.mem_inNeighbors_iff).mpr hu)

/-- Vertices at level `l` in topological index order (`L_l`, `main.tex:305`). -/
abbrev levelVertices (l : ℕ) : List (Fin G.numVertices) :=
  (List.finRange G.numVertices).filter fun v ↦ decide (G.toLayered.layer v = l)

/-- Membership in `G.levelVertices l` is equivalent to `G.toLayered.layer v = l`. -/
theorem mem_levelVertices_iff {l : ℕ} {v : Fin G.numVertices} :
    v ∈ G.levelVertices l ↔ G.toLayered.layer v = l := by
  simp [levelVertices]

/-- Concatenating `G.levelVertices l` for `l = 0, ..., L - 1` yields `List.finRange n` in exact
index order, because vertices are ordered by non-decreasing layer. -/
theorem flatMap_levelVertices_eq_finRange :
    (List.range G.numLevels).flatMap G.levelVertices = List.finRange G.numVertices := by
  have hfilt : ∀ k, (List.range k).flatMap G.levelVertices =
      (List.finRange G.numVertices).filter fun v ↦ decide (G.toLayered.layer v < k) := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
      have hgen : ∀ (xs : List (Fin G.numVertices)),
          xs.Pairwise (fun a b ↦ G.toLayered.layer a ≤ G.toLayered.layer b) →
          xs.filter (fun v ↦ decide (G.toLayered.layer v < k)) ++
            xs.filter (fun v ↦ decide (G.toLayered.layer v = k)) =
          xs.filter (fun v ↦ decide (G.toLayered.layer v < k + 1)) := by
        intro xs hpair
        induction xs with
        | nil => rfl
        | cons x xs ihxs =>
          rw [List.pairwise_cons] at hpair
          by_cases hx : G.toLayered.layer x < k
          · have hxne : G.toLayered.layer x ≠ k := by omega
            have hxlt : G.toLayered.layer x < k + 1 := by omega
            rw [List.filter_cons_of_pos (by simp [hx]),
              List.filter_cons_of_neg (by simp [hxne]),
              List.filter_cons_of_pos (by simp [hxlt]), List.cons_append, ihxs hpair.2]
          · by_cases hxeq : G.toLayered.layer x = k
            · have hnil : xs.filter (fun v ↦ decide (G.toLayered.layer v < k)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro y hy
                have hxy := hpair.1 y hy
                simp only [decide_eq_true_eq]
                omega
              have hxlt : G.toLayered.layer x < k + 1 := by omega
              rw [List.filter_cons_of_neg (by simp [hx]),
                List.filter_cons_of_pos (by simp [hxeq]),
                List.filter_cons_of_pos (by simp [hxlt]), hnil, List.nil_append,
                ← ihxs hpair.2, hnil, List.nil_append]
            · have hge : ¬ G.toLayered.layer x < k + 1 := by omega
              rw [List.filter_cons_of_neg (by simp [hx]),
                List.filter_cons_of_neg (by simp [hxeq]),
                List.filter_cons_of_neg (by simp [hge]), ihxs hpair.2]
      apply hgen
      exact (List.pairwise_lt_finRange G.numVertices).imp fun h ↦ G.layer_mono (le_of_lt h)
  rw [hfilt G.numLevels]
  apply List.filter_eq_self.mpr
  intro v _
  exact decide_eq_true (G.layer_lt v)

/-- The sum of level sizes `|L_l|` over `l < L` equals `|V|`. -/
theorem sum_levelVertices_length :
    ((List.range G.numLevels).map fun l ↦ (G.levelVertices l).length).sum = G.numVertices := by
  have h := congrArg List.length G.flatMap_levelVertices_eq_finRange
  simpa [List.length_flatMap] using h

/-- No pattern of length at least `2` can match a path ending at a level-0 (source) node. -/
theorem not_hasGraphMatchEndingAt_of_layer_zero {P : List α} (hP : 2 ≤ P.length)
    {v : Fin G.numVertices} (hv : G.toLayered.layer v = 0) :
    ¬ HasGraphMatchEndingAt G.toLabeledDigraph P v := by
  rintro ⟨u, p, hp⟩
  cases p with
  | nil =>
    have hlen := congrArg List.length hp
    rw [LabeledDigraph.Path.word_nil] at hlen
    simp at hlen
    omega
  | cons q e =>
    exact (G.source_iff_layer_zero v).mp hv _ e.down

/-- For a nonempty level DAG, any match ending at a vertex of level `l` requires `|P| ≤ l + 1`. -/
theorem length_le_layer_succ_of_match {P : List α} {v : Fin G.numVertices}
    (h : HasGraphMatchEndingAt G.toLabeledDigraph P v) :
    P.length ≤ G.toLayered.layer v + 1 := by
  rcases h with ⟨u, p, rfl⟩
  rw [LabeledDigraph.Path.word_length]
  have hend : G.toLayered.layer v =
      G.toLayered.layer u +
        @Quiver.Path.length _ (digraphQuiver G.toLabeledDigraph.toDigraph) u v p :=
    Cslib.LayeredDigraph.Path.layer_end (G := G.toLayered) p
  omega

/-- Every match in `G` has pattern length at most `G.numLevels`. -/
theorem length_le_numLevels_of_match {P : List α} (h : HasGraphMatch G.toLabeledDigraph P) :
    P.length ≤ G.numLevels := by
  rcases h with ⟨v, hv⟩
  have h1 := G.length_le_layer_succ_of_match hv
  have h2 := G.layer_lt v
  omega

end IndexedLevelDAG

/-! ### Classical Shift-And Algorithm (Section 5.2, `main.tex:264–282`) -/

/-- One step of the classical Shift-And bit-vector update (`main.tex:268–273`):
sets bit `0` via shift-and-increment (`B' = (B << 1) | 1`), then ANDs with the character mask
`M[c]` (`j ↦ P[j] = c`). -/
def classicalShiftAndStep {α : Type*} [DecidableEq α] {m : ℕ} (P : Fin m → α) (c : α)
    (prev : Fin m → Bool) : Fin m → Bool :=
  fun j ↦ decide (P j = c) && (if h : j.val = 0 then true else prev ⟨j.val - 1, by omega⟩)

/-- Classical Shift-And bit-vector on plain text `T` after processing `T[0..i]`. -/
def classicalShiftAndText {α : Type*} [DecidableEq α] {n m : ℕ} (T : Fin n → α) (P : Fin m → α) :
    (i : ℕ) → i < n → Fin m → Bool
  | 0, h0 => fun j ↦ decide (j.val = 0) && decide (P j = T ⟨0, h0⟩)
  | i + 1, hi => classicalShiftAndStep P (T ⟨i + 1, hi⟩) (classicalShiftAndText T P i (by omega))

/-- **Correctness of classical Shift-And for plain text (`main.tex:267–274`)**:
bit `j` after scanning `T[0..i]` is `true` iff `j ≤ i` and `P[0..j] = T[i - j .. i]`. -/
theorem classicalShiftAndText_correct {α : Type*} [DecidableEq α] {n m : ℕ}
    (T : Fin n → α) (P : Fin m → α) (i : ℕ) (hi : i < n) (j : Fin m) :
    classicalShiftAndText T P i hi j = true ↔
      ∃ hle : j.val ≤ i, ∀ (r : ℕ), (hr : r ≤ j.val) →
        T ⟨i - j.val + r, by omega⟩ = P ⟨r, by omega⟩ := by
  induction i generalizing j with
  | zero =>
    simp only [classicalShiftAndText, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hj0, hP⟩
      refine ⟨by omega, fun r hr ↦ ?_⟩
      have hr0 : r = 0 := by omega
      subst hr0
      have hidx : (⟨0 - j.val + 0, by omega⟩ : Fin n) = ⟨0, hi⟩ := Fin.ext (by dsimp; omega)
      have hj_eq : (⟨0, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      rw [hidx, hj_eq]
      exact hP.symm
    · rintro ⟨hj0, hmatch⟩
      have hjz : j.val = 0 := by omega
      refine ⟨hjz, ?_⟩
      have h0 := hmatch 0 (by omega)
      have hidx : (⟨0 - j.val + 0, by omega⟩ : Fin n) = ⟨0, hi⟩ := Fin.ext (by dsimp; omega)
      have hj_eq : (⟨0, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      rw [hidx, hj_eq] at h0
      exact h0.symm
  | succ i ih =>
    simp only [classicalShiftAndText, classicalShiftAndStep, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceDIte, and_true]
      constructor
      · intro hP
        refine ⟨by omega, fun r hr ↦ ?_⟩
        have hr0 : r = 0 := by omega
        subst hr0
        have hidx : (⟨i + 1 - 0 + 0, by omega⟩ : Fin n) = ⟨i + 1, hi⟩ := Fin.ext (by dsimp)
        have hj_eq : (⟨0, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        rw [hidx, hj_eq]
        exact hP.symm
      · rintro ⟨_, hmatch⟩
        have h0 := hmatch 0 (by omega)
        have hidx : (⟨i + 1 - 0 + 0, by omega⟩ : Fin n) = ⟨i + 1, hi⟩ := Fin.ext (by dsimp)
        have hj_eq : (⟨0, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        rw [hidx, hj_eq] at h0
        exact h0.symm
    · simp only [hj0, ↓reduceDIte]
      rw [ih (by omega) ⟨j.val - 1, by omega⟩]
      constructor
      · rintro ⟨hchar, hle, hprev⟩
        have hle' : j.val ≤ i + 1 := by dsimp at hle; omega
        refine ⟨hle', fun r hr ↦ ?_⟩
        by_cases hrl : r < j.val
        · have hstep := hprev r (by dsimp; omega)
          have hidx : (⟨i + 1 - j.val + r, by omega⟩ : Fin n) =
              ⟨i - (j.val - 1) + r, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          exact hstep
        · have hrj : r = j.val := by omega
          have hidx : (⟨i + 1 - j.val + r, by omega⟩ : Fin n) = ⟨i + 1, hi⟩ :=
            Fin.ext (by dsimp; omega)
          have hfin : (⟨r, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
          rw [hidx, hfin]
          exact hchar.symm
      · rintro ⟨hle, hmatch⟩
        refine ⟨?_, by dsimp; omega, fun r hr ↦ ?_⟩
        · have hlast := hmatch j.val le_rfl
          have hidx : (⟨i + 1 - j.val + j.val, by omega⟩ : Fin n) = ⟨i + 1, hi⟩ :=
            Fin.ext (by dsimp; omega)
          have hfin : (⟨j.val, j.isLt⟩ : Fin m) = j := Fin.ext rfl
          rw [hidx, hfin] at hlast
          exact hlast.symm
        · have hrl : r ≤ j.val - 1 := by dsimp at hr; exact hr
          have hstep := hmatch r (by omega)
          have hidx : (⟨i - (j.val - 1) + r, by omega⟩ : Fin n) =
              ⟨i + 1 - j.val + r, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          exact hstep

/-- Classical Shift-And bit-vector on an `IndexedLevelDAG` (`main.tex:276–282`), computed by
strong recursion along the topological vertex order. -/
def classicalShiftAndDAG {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α) :
    (v : Fin G.numVertices) → Fin P.length → Bool :=
  WellFounded.fix (C := fun _ ↦ Fin P.length → Bool)
    (InvImage.wf Fin.val Nat.lt_wfRel.wf)
    (fun v rec j ↦
      decide (G.label v = P[j.val]) &&
        (if hj : j.val = 0 then true
         else (G.inNeighbors v).any fun u ↦
           if hu : u.val < v.val then rec u hu ⟨j.val - 1, by omega⟩ else false))

/-- Unfolding equation for `classicalShiftAndDAG` at vertex `v` and pattern index `j`. -/
theorem classicalShiftAndDAG_eq {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α) (P : List α)
    (v : Fin G.numVertices) (j : Fin P.length) :
    classicalShiftAndDAG G P v j =
      (decide (G.label v = P[j.val]) &&
        (if j.val = 0 then true
         else (G.inNeighbors v).any fun u ↦ classicalShiftAndDAG G P u ⟨j.val - 1, by omega⟩)) := by
  conv_lhs => unfold classicalShiftAndDAG
  rw [WellFounded.fix_eq]
  by_cases hj : j.val = 0
  · simp [hj]
  · simp only [hj, ↓reduceDIte, ↓reduceIte]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true]
    refine exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
    have hlt : u.val < v.val := G.adj_lt (G.mem_inNeighbors_iff.mp hu)
    simp [hlt, classicalShiftAndDAG]

/-- **Correctness of classical Shift-And for labeled DAGs (`main.tex:276–282`)**:
`classicalShiftAndDAG G P v j = true` iff `P[0..j]` has a match in `G` ending at `v`. -/
theorem classicalShiftAndDAG_correct {α : Type*} [DecidableEq α] (G : IndexedLevelDAG α)
    (P : List α) (v : Fin G.numVertices) (j : Fin P.length) :
    classicalShiftAndDAG G P v j = true ↔
      HasPrefixMatchEndingAt G.toLabeledDigraph P v j.val := by
  induction hj : j.val generalizing v j with
  | zero =>
    rw [classicalShiftAndDAG_eq]
    simp only [hj, ↓reduceIte, Bool.and_true, decide_eq_true_eq]
    exact (hasPrefixMatchEndingAt_zero_iff G.toLabeledDigraph P (by omega) v).symm
  | succ k ih =>
    rw [classicalShiftAndDAG_eq]
    simp only [hj, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true, G.mem_inNeighbors_iff, Nat.add_sub_cancel]
    have hrec := hasPrefixMatchEndingAt_succ_iff G.toLabeledDigraph P (j := k) (by omega) v
    rw [hrec]
    constructor
    · rintro ⟨hchar, u, hadj, hprev⟩
      refine ⟨hchar, u, hadj, ?_⟩
      exact (ih u ⟨k, by omega⟩ rfl).mp hprev
    · rintro ⟨hchar, u, hadj, hprev⟩
      refine ⟨hchar, u, hadj, ?_⟩
      exact (ih u ⟨k, by omega⟩ rfl).mpr hprev

/-! ### Quantum Unitary Primitives on Finite Basis Types (Section 3, `main.tex:138–155`) -/

section QuantumPrimitives

variable {ι : Type*}

/-- Unitary linear isometry induced by a permutation `e` of computational basis states
(`|x⟩ ↦ |e x⟩`). -/
noncomputable def permUnitary [Fintype ι] (e : Equiv.Perm ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e

@[simp] theorem permUnitary_apply [Fintype ι] (e : Equiv.Perm ι) (ψ : EuclideanSpace ℂ ι)
    (y : ι) : (permUnitary e ψ).ofLp y = ψ.ofLp (e.symm y) := by
  rfl

/-- `permUnitary e` maps basis state `|x⟩` to `|e x⟩`. -/
@[simp] theorem permUnitary_ket [Fintype ι] [DecidableEq ι] (e : Equiv.Perm ι) (x : ι) :
    permUnitary e (Cslib.Quantum.ket x) = Cslib.Quantum.ket (e x) := by
  ext y
  simp only [permUnitary_apply, Cslib.Quantum.ket_apply, Equiv.symm_apply_eq]

@[simp] theorem permUnitary_one [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    permUnitary (1 : Equiv.Perm ι) ψ = ψ := by
  ext y
  rfl

theorem permUnitary_mul [Fintype ι] (e₁ e₂ : Equiv.Perm ι) (ψ : EuclideanSpace ℂ ι) :
    permUnitary (e₁ * e₂) ψ = permUnitary e₁ (permUnitary e₂ ψ) := by
  ext y
  rfl

/-- Unitary linear isometry induced by an involution `f : ι → ι` (`|x⟩ ↦ |f x⟩`). -/
noncomputable def involUnitary [Fintype ι] (f : ι → ι) (hf : Function.Involutive f) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  permUnitary (hf.toPerm f)

@[simp] theorem involUnitary_ket [Fintype ι] [DecidableEq ι] (f : ι → ι)
    (hf : Function.Involutive f) (x : ι) :
    involUnitary f hf (Cslib.Quantum.ket x) = Cslib.Quantum.ket (f x) := by
  simp [involUnitary]

/-- Applying an involutive gate (such as a QRAM XOR read, `main.tex:155`) twice restores the
original state. -/
theorem involUnitary_self [Fintype ι] (f : ι → ι) (hf : Function.Involutive f)
    (ψ : EuclideanSpace ℂ ι) :
    involUnitary f hf (involUnitary f hf ψ) = ψ := by
  ext y
  simp [involUnitary, permUnitary_apply, hf y]

/-- De Morgan's reversible OR gate (`main.tex:309`): applying `X` to both inputs, Toffoli to the
target, `X` to the target, and `X` to both inputs maps `(a, b, r) ↦ (a, b, !(r ^^ (!a && !b)))`. -/
def deMorganOrBit (a b r : Bool) : Bool :=
  !(r ^^ (!a && !b))

/-- On a `false`-initialized target qubit, `deMorganOrBit` computes logical OR `a || b`. -/
@[simp] theorem deMorganOrBit_false (a b : Bool) : deMorganOrBit a b false = (a || b) := by
  cases a <;> cases b <;> rfl

/-- `deMorganOrBit a b` is an involution in the target bit `r`. -/
theorem deMorganOrBit_involutive (a b : Bool) : Function.Involutive (deMorganOrBit a b) := by
  intro r
  cases a <;> cases b <;> cases r <;> rfl

/-- Reversible QRAM character-load involution on `Option α`: swaps `none ↔ some a` and fixes all
other values, modelling `|0⟩_C ↦ |a⟩_C` and its exact uncomputation `|a⟩_C ↦ |0⟩_C`. -/
def swapNoneSome {α : Type*} [DecidableEq α] (a : α) : Option α → Option α
  | none => some a
  | some b => if b = a then none else some b

@[simp] theorem swapNoneSome_none {α : Type*} [DecidableEq α] (a : α) :
    swapNoneSome a none = some a := by
  rfl

@[simp] theorem swapNoneSome_some_self {α : Type*} [DecidableEq α] (a : α) :
    swapNoneSome a (some a) = none := by
  simp [swapNoneSome]

/-- `swapNoneSome a` is an involution on `Option α`. -/
theorem swapNoneSome_involutive {α : Type*} [DecidableEq α] (a : α) :
    Function.Involutive (swapNoneSome a) := by
  intro x
  cases x with
  | none => simp [swapNoneSome]
  | some b =>
    by_cases h : b = a
    · subst h; simp [swapNoneSome]
    · simp [swapNoneSome, h]

/-- Equal superposition `(1 / √N) ∑_{j : Fin N} |f j⟩` over `N` computational-basis branches. -/
noncomputable def uniformBranchState [DecidableEq ι] {N : ℕ} (f : Fin N → ι) :
    EuclideanSpace ℂ ι :=
  (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • ∑ j : Fin N, Cslib.Quantum.ket (f j)

/-- A permutation unitary maps `uniformBranchState f` to `uniformBranchState (e ∘ f)`. -/
theorem permUnitary_uniformBranchState [Fintype ι] [DecidableEq ι] {N : ℕ} (e : Equiv.Perm ι)
    (f : Fin N → ι) :
    permUnitary e (uniformBranchState f) = uniformBranchState (e ∘ f) := by
  simp only [uniformBranchState, map_smul, map_sum, permUnitary_ket, Function.comp_apply]

/-- Amplitude of `uniformBranchState f` at basis state `y` when `f` is injective. -/
theorem uniformBranchState_apply [DecidableEq ι] {N : ℕ} {f : Fin N → ι}
    (hf : Function.Injective f) (y : ι) :
    (uniformBranchState f).ofLp y =
      if ∃ j : Fin N, f j = y then (((Real.sqrt N)⁻¹ : ℝ) : ℂ) else 0 := by
  have hsum : (∑ j : Fin N, (Cslib.Quantum.ket (f j) : EuclideanSpace ℂ ι)).ofLp y =
      ∑ j : Fin N, (Cslib.Quantum.ket (f j)).ofLp y := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [uniformBranchState, PiLp.smul_apply, smul_eq_mul, hsum, Cslib.Quantum.ket_apply]
  by_cases hy : ∃ j : Fin N, f j = y
  · obtain ⟨j₀, rfl⟩ := hy
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨j₀, rfl⟩ h, sum_eq_single j₀]
    · simp
    · intro j _ hne
      have : f j₀ ≠ f j := fun h ↦ hne (hf h).symm
      simp [this]
    · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    have hzero : ∑ j : Fin N, (if y = f j then (1 : ℂ) else 0) = 0 :=
      sum_eq_zero fun j _ ↦ by
        have : y ≠ f j := fun h ↦ hy ⟨j, h.symm⟩
        simp [this]
    simp [hzero]

/-- `uniformBranchState f` is a unit vector whenever `0 < N` and `f` is injective. -/
theorem norm_uniformBranchState [Fintype ι] [DecidableEq ι] {N : ℕ} (hN : 0 < N)
    {f : Fin N → ι} (hf : Function.Injective f) :
    ‖uniformBranchState f‖ = 1 := by
  have hsq : ‖uniformBranchState f‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ y : ι, ‖(uniformBranchState f).ofLp y‖ ^ 2 =
        ∑ j : Fin N, ‖(((Real.sqrt N)⁻¹ : ℝ) : ℂ)‖ ^ 2 := by
      have hset : ∑ y : ι, ‖(uniformBranchState f).ofLp y‖ ^ 2 =
          ∑ y ∈ univ.image f, ‖(((Real.sqrt N)⁻¹ : ℝ) : ℂ)‖ ^ 2 := by
        rw [← sum_filter_add_sum_filter_not univ (fun y ↦ y ∈ univ.image f)]
        have h1 : ∑ y ∈ univ.filter (fun y ↦ y ∈ univ.image f),
            ‖(uniformBranchState f).ofLp y‖ ^ 2 =
            ∑ y ∈ univ.image f, ‖(((Real.sqrt N)⁻¹ : ℝ) : ℂ)‖ ^ 2 := by
          rw [filter_mem_eq_inter, univ_inter]
          refine sum_congr rfl fun y hy ↦ ?_
          obtain ⟨j, _, rfl⟩ := mem_image.mp hy
          simp [uniformBranchState_apply hf]
        have h2 : ∑ y ∈ univ.filter (fun y ↦ y ∉ univ.image f),
            ‖(uniformBranchState f).ofLp y‖ ^ 2 = 0 := by
          refine sum_eq_zero fun y hy ↦ ?_
          have hny : ¬ ∃ j : Fin N, f j = y := by
            rintro ⟨j, rfl⟩
            exact (mem_filter.mp hy).2 (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
          simp [uniformBranchState_apply hf, hny]
        linarith
      rw [hset, sum_image (fun a _ b _ hab ↦ hf hab)]
    rw [hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp
  nlinarith [norm_nonneg (uniformBranchState f)]

/-- Measurement probability of a predicate set `S` on `uniformBranchState f` equals the fraction
`#{j | f j ∈ S} / N`. -/
theorem measureProb_uniformBranchState [DecidableEq ι] {N : ℕ} {f : Fin N → ι}
    (hf : Function.Injective f) (S : Finset ι) :
    Cslib.Quantum.measureProb (uniformBranchState f) S =
      ((univ.filter fun j : Fin N ↦ f j ∈ S).card : ℝ) / N := by
  rw [Cslib.Quantum.measureProb]
  have h1 : ∑ y ∈ S, ‖(uniformBranchState f).ofLp y‖ ^ 2 =
      ∑ y ∈ S ∩ univ.image f, ‖(((Real.sqrt N)⁻¹ : ℝ) : ℂ)‖ ^ 2 := by
    rw [← sum_filter_add_sum_filter_not S (fun y ↦ y ∈ univ.image f)]
    have ha : ∑ y ∈ S.filter (fun y ↦ y ∈ univ.image f),
        ‖(uniformBranchState f).ofLp y‖ ^ 2 =
        ∑ y ∈ S ∩ univ.image f, ‖(((Real.sqrt N)⁻¹ : ℝ) : ℂ)‖ ^ 2 := by
      rw [filter_mem_eq_inter]
      refine sum_congr rfl fun y hy ↦ ?_
      obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_inter.mp hy).2
      simp [uniformBranchState_apply hf]
    have hb : ∑ y ∈ S.filter (fun y ↦ y ∉ univ.image f),
        ‖(uniformBranchState f).ofLp y‖ ^ 2 = 0 := by
      refine sum_eq_zero fun y hy ↦ ?_
      have hny : ¬ ∃ j : Fin N, f j = y := by
        rintro ⟨j, rfl⟩
        exact (mem_filter.mp hy).2 (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
      simp [uniformBranchState_apply hf, hny]
    linarith
  have himg : S ∩ univ.image f = (univ.filter fun j : Fin N ↦ f j ∈ S).image f := by
    ext y
    simp only [mem_inter, mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨hyS, j, rfl⟩; exact ⟨j, hyS, rfl⟩
    · rintro ⟨j, hjS, rfl⟩; exact ⟨hjS, j, rfl⟩
  rw [h1, himg, sum_image (fun a _ b _ hab ↦ hf hab), sum_const, nsmul_eq_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N),
    div_eq_mul_inv]

/-- **Single-branch state distance**: if two branch encodings `f, g : Fin N → ι` agree
on all branches `j ≠ j₀` and differ at `j₀`, then the squared Hilbert-space distance between
`uniformBranchState f` and `uniformBranchState g` is exactly `2 / N`. -/
theorem norm_sq_sub_uniformBranchState_of_agree_except_one [Fintype ι] [DecidableEq ι] {N : ℕ}
    {f g : Fin N → ι} {j₀ : Fin N}
    (hagree : ∀ j : Fin N, j ≠ j₀ → f j = g j) (hne : f j₀ ≠ g j₀) :
    ‖uniformBranchState f - uniformBranchState g‖ ^ 2 = 2 / (N : ℝ) := by
  have hdiff : uniformBranchState f - uniformBranchState g =
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • (Cslib.Quantum.ket (f j₀) - Cslib.Quantum.ket (g j₀)) := by
    simp only [uniformBranchState, ← smul_sub, ← sum_sub_distrib]
    congr 1
    rw [sum_eq_single j₀]
    · intro j _ hj
      simp [hagree j hj]
    · simp
  rw [hdiff, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg N)]
  have hket : ‖Cslib.Quantum.ket (f j₀) - Cslib.Quantum.ket (g j₀)‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    let φ : ι → ℝ := fun y ↦ ‖(Cslib.Quantum.ket (f j₀) - Cslib.Quantum.ket (g j₀)).ofLp y‖ ^ 2
    have hsplit : ∑ y : ι, φ y = φ (f j₀) + φ (g j₀) := by
      rw [← sum_pair hne]
      refine (sum_subset (subset_univ _) fun y _ hy ↦ ?_).symm
      have hy1 : y ≠ f j₀ := fun h ↦ hy (by simp [h])
      have hy2 : y ≠ g j₀ := fun h ↦ hy (by simp [h])
      simp [φ, Cslib.Quantum.ket_apply, hy1, hy2]
    change ∑ y : ι, φ y = 2
    rw [hsplit]
    simp [φ, Cslib.Quantum.ket_apply, hne, hne.symm]
    norm_num
  rw [hket]
  ring

end QuantumPrimitives

end Papers.arxiv_2302_02848

end
