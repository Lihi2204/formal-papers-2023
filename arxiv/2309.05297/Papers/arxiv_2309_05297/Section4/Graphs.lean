module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kajal Das, "On Ahn-Hendrey-Kim-Oum question
   for twin-width of graphs with 6 vertices", arXiv:2309.05297,
   https://arxiv.org/abs/2309.05297. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connected Six-Vertex Graphs from Section 4

Defines the `112` connected `6`-vertex simple graphs (`paperGraph : Fin 112 → SimpleGraph (Fin 6)`)
listed in Section 4 of Kajal Das, *On Ahn-Hendrey-Kim-Oum question for twin-width of graphs with
6 vertices* (`arXiv:2309.05297`), equips them with decidable adjacency, and proves connectivity for
every graph via a sound `5`-step boolean reachability checker (`bfsConnected6`) under standard Lean
axioms.

## Main declarations

- `paperGraphEdges`: canonical edge lists `(u, v)` (`u < v`) for the `112` graphs.
- `paperAdj`: symmetric irreflexive boolean adjacency predicate for `paperGraph k`.
- `paperGraph`: the `SimpleGraph (Fin 6)` family indexed by `k : Fin 112`.
- `paperGraph_connected`: proof that `(paperGraph k).Connected` holds for every `k : Fin 112`.

## Source correspondence

- Section 4 (`arXiv:2309.05297`, graphs `1..112` with vertices `a..f` indexed by `0..5`):
  `paperGraphEdges`, `paperGraph`, `paperGraph_connected`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_05297

/-- Canonical edge list `(u, v)` with `u < v` for each of the `112` connected `6`-vertex
graphs (`k : Fin 112` indexes graph `k.1 + 1` with vertices `a..f` mapped to `0..5`). -/
def paperGraphEdges (k : Fin 112) : List (Fin 6 × Fin 6) :=
  match k.1 with
  | 0 => [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
    (2, 5), (3, 4), (3, 5), (4, 5)]
  | 1 => [(0, 1), (0, 2), (0, 3), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5),
    (3, 4), (3, 5), (4, 5)]
  | 2 => [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5),
    (3, 4), (4, 5)]
  | 3 => [(0, 1), (0, 2), (0, 3), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4),
    (3, 5), (4, 5)]
  | 4 => [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4),
    (4, 5)]
  | 5 => [(0, 1), (0, 3), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 5), (3, 4), (3, 5),
    (4, 5)]
  | 6 => [(0, 1), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5),
    (4, 5)]
  | 7 => [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (2, 5), (3, 4),
    (4, 5)]
  | 8 => [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (3, 4), (3, 5),
    (4, 5)]
  | 9 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5)]
  | 10 => [(0, 1), (0, 3), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)]
  | 11 => [(0, 1), (0, 2), (0, 3), (0, 5), (1, 2), (1, 5), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)]
  | 12 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
  | 13 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 4), (4, 5)]
  | 14 => [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 5), (3, 4), (4, 5)]
  | 15 => [(0, 1), (0, 2), (0, 3), (0, 5), (1, 2), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)]
  | 16 => [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 4), (4, 5)]
  | 17 => [(0, 1), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5)]
  | 18 => [(0, 1), (0, 3), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (2, 5), (3, 4), (3, 5)]
  | 19 => [(0, 1), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (4, 5)]
  | 20 => [(0, 1), (0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
  | 21 => [(0, 1), (0, 2), (0, 4), (1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (3, 4), (4, 5)]
  | 22 => [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 3), (3, 4), (4, 5)]
  | 23 => [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5)]
  | 24 => [(0, 1), (0, 3), (0, 5), (1, 2), (1, 3), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)]
  | 25 => [(0, 1), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (4, 5)]
  | 26 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4), (3, 5), (4, 5)]
  | 27 => [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (2, 3), (3, 4), (4, 5)]
  | 28 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5)]
  | 29 => [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (3, 4), (4, 5)]
  | 30 => [(0, 1), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5)]
  | 31 => [(0, 1), (0, 3), (0, 5), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 4), (4, 5)]
  | 32 => [(0, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (4, 5)]
  | 33 => [(0, 1), (1, 2), (1, 3), (1, 5), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)]
  | 34 => [(0, 1), (0, 2), (0, 4), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5)]
  | 35 => [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (3, 4), (3, 5), (4, 5)]
  | 36 => [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5)]
  | 37 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4)]
  | 38 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4), (4, 5)]
  | 39 => [(0, 1), (0, 4), (1, 2), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)]
  | 40 => [(0, 1), (0, 2), (0, 3), (0, 5), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5)]
  | 41 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (1, 5), (2, 3), (2, 5)]
  | 42 => [(0, 1), (0, 2), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)]
  | 43 => [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5)]
  | 44 => [(0, 1), (0, 3), (0, 5), (1, 2), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)]
  | 45 => [(0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4), (3, 5), (4, 5)]
  | 46 => [(0, 1), (0, 2), (0, 3), (0, 5), (1, 2), (1, 5), (2, 3), (3, 4), (4, 5)]
  | 47 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 3), (3, 4), (3, 5), (4, 5)]
  | 48 => [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5)]
  | 49 => [(0, 1), (0, 3), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)]
  | 50 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
  | 51 => [(0, 1), (0, 3), (0, 5), (1, 2), (1, 4), (2, 3), (2, 5), (3, 4), (4, 5)]
  | 52 => [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (3, 4), (3, 5), (4, 5)]
  | 53 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (3, 5)]
  | 54 => [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (3, 4), (3, 5), (4, 5)]
  | 55 => [(0, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5)]
  | 56 => [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5)]
  | 57 => [(0, 1), (0, 3), (0, 4), (1, 2), (1, 3), (2, 3), (3, 4), (3, 5)]
  | 58 => [(0, 1), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5), (2, 3), (3, 4)]
  | 59 => [(0, 1), (0, 3), (0, 4), (1, 2), (1, 3), (2, 3), (2, 5), (3, 4)]
  | 60 => [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (3, 4), (4, 5)]
  | 61 => [(0, 1), (0, 2), (0, 3), (0, 5), (1, 2), (3, 4), (3, 5), (4, 5)]
  | 62 => [(0, 1), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4), (4, 5)]
  | 63 => [(0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4), (4, 5)]
  | 64 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 3), (3, 4), (4, 5)]
  | 65 => [(0, 1), (0, 3), (1, 5), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)]
  | 66 => [(0, 1), (0, 3), (0, 5), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5)]
  | 67 => [(0, 1), (0, 2), (0, 5), (1, 2), (2, 3), (2, 4), (3, 4), (4, 5)]
  | 68 => [(0, 1), (0, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)]
  | 69 => [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5)]
  | 70 => [(0, 3), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (3, 4), (4, 5)]
  | 71 => [(0, 1), (0, 2), (0, 4), (1, 2), (1, 5), (2, 3), (3, 4), (4, 5)]
  | 72 => [(0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5)]
  | 73 => [(0, 1), (0, 3), (0, 5), (1, 2), (1, 4), (2, 3), (3, 4), (4, 5)]
  | 74 => [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (3, 4), (4, 5)]
  | 75 => [(0, 1), (1, 2), (1, 3), (1, 4), (2, 3), (3, 4), (3, 5)]
  | 76 => [(0, 1), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 4)]
  | 77 => [(0, 1), (0, 2), (0, 3), (0, 5), (3, 4), (3, 5), (4, 5)]
  | 78 => [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (2, 3), (4, 5)]
  | 79 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 3), (3, 5)]
  | 80 => [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (2, 4), (4, 5)]
  | 81 => [(0, 1), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (4, 5)]
  | 82 => [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (4, 5)]
  | 83 => [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5)]
  | 84 => [(0, 1), (0, 4), (1, 2), (2, 3), (2, 4), (2, 5), (3, 4)]
  | 85 => [(0, 1), (0, 4), (1, 2), (2, 3), (2, 4), (3, 4), (3, 5)]
  | 86 => [(0, 1), (0, 4), (1, 2), (1, 5), (2, 3), (2, 4), (3, 4)]
  | 87 => [(0, 1), (0, 2), (0, 3), (0, 5), (1, 2), (3, 4), (4, 5)]
  | 88 => [(0, 1), (0, 5), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5)]
  | 89 => [(0, 2), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4), (4, 5)]
  | 90 => [(0, 1), (0, 3), (1, 2), (1, 4), (2, 3), (3, 4), (4, 5)]
  | 91 => [(0, 1), (0, 2), (1, 3), (2, 3), (2, 4), (3, 5), (4, 5)]
  | 92 => [(0, 1), (0, 2), (0, 3), (1, 5), (2, 4), (3, 5), (4, 5)]
  | 93 => [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2)]
  | 94 => [(0, 1), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5)]
  | 95 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 5)]
  | 96 => [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (3, 4)]
  | 97 => [(0, 1), (1, 2), (1, 3), (2, 3), (2, 4), (4, 5)]
  | 98 => [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5)]
  | 99 => [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 5)]
  | 100 => [(0, 1), (0, 2), (0, 3), (0, 5), (3, 4), (4, 5)]
  | 101 => [(0, 1), (0, 2), (1, 3), (2, 3), (2, 4), (3, 5)]
  | 102 => [(0, 1), (1, 2), (1, 4), (2, 3), (3, 4), (3, 5)]
  | 103 => [(0, 1), (0, 3), (1, 2), (2, 3), (2, 4), (4, 5)]
  | 104 => [(0, 1), (0, 4), (1, 2), (2, 3), (3, 4), (3, 5)]
  | 105 => [(0, 1), (0, 5), (1, 2), (2, 3), (3, 4), (4, 5)]
  | 106 => [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)]
  | 107 => [(0, 2), (1, 2), (2, 3), (2, 4), (4, 5)]
  | 108 => [(0, 2), (1, 2), (2, 3), (3, 4), (3, 5)]
  | 109 => [(0, 1), (1, 2), (2, 3), (2, 5), (4, 5)]
  | 110 => [(0, 1), (1, 2), (1, 3), (3, 4), (4, 5)]
  | 111 => [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
  | _ => []

/-- Symmetric irreflexive boolean adjacency predicate induced by an undirected edge list. -/
def adjOfEdges (edges : List (Fin 6 × Fin 6)) (u v : Fin 6) : Bool :=
  u != v && edges.any fun e ↦ (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

private lemma adjOfEdges_comm (edges : List (Fin 6 × Fin 6)) (u v : Fin 6) :
    adjOfEdges edges u v = adjOfEdges edges v u := by
  rw [Bool.eq_iff_iff]
  simp only [adjOfEdges, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq]
  rw [ne_comm]
  simp only [or_comm]

/-- Boolean adjacency predicate for the `k`-th `6`-vertex graph (`k : Fin 112`). -/
def paperAdj (k : Fin 112) (u v : Fin 6) : Bool :=
  adjOfEdges (paperGraphEdges k) u v

private lemma paperAdj_comm (k : Fin 112) (u v : Fin 6) :
    paperAdj k u v = paperAdj k v u :=
  adjOfEdges_comm (paperGraphEdges k) u v

/-- The `112` connected `6`-vertex simple graphs (`k : Fin 112` indexes graph `k.1 + 1`, with
vertices `a..f` mapped to `0..5`). -/
def paperGraph (k : Fin 112) : SimpleGraph (Fin 6) where
  Adj u v := paperAdj k u v = true
  symm := ⟨fun u v h ↦ by rwa [paperAdj_comm]⟩
  loopless := ⟨fun v h ↦ by simp [paperAdj, adjOfEdges] at h⟩

/-- Decidable adjacency instance for `paperGraph k`. -/
instance instDecidableRelPaperGraphAdj (k : Fin 112) : DecidableRel (paperGraph k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (paperAdj k u v = true))

@[simp, grind =]
theorem paperGraph_adj (k : Fin 112) (u v : Fin 6) :
    (paperGraph k).Adj u v ↔ paperAdj k u v = true :=
  Iff.rfl

theorem paperGraph_adj_iff (k : Fin 112) (u v : Fin 6) :
    (paperGraph k).Adj u v ↔
      u ≠ v ∧ ((u, v) ∈ paperGraphEdges k ∨ (v, u) ∈ paperGraphEdges k) := by
  simp only [paperGraph_adj, paperAdj, adjOfEdges, Bool.and_eq_true, bne_iff_ne,
    List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hne, ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
    · exact ⟨hne, Or.inl he⟩
    · exact ⟨hne, Or.inr he⟩
  · rintro ⟨hne, huv | hvu⟩
    · exact ⟨hne, ⟨(u, v), huv, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨hne, ⟨(v, u), hvu, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- One breadth-first expansion step of vertices reachable in `Fin 6`. -/
def reachStep6 (adj : Fin 6 → Fin 6 → Bool) (s : List (Fin 6)) : List (Fin 6) :=
  s ++ (List.finRange 6).filter fun w ↦ ! s.contains w && s.any (adj · w)

/-- List of vertices reachable from `0` in at most `n` steps under `adj`. -/
def reachIter6 (adj : Fin 6 → Fin 6 → Bool) : ℕ → List (Fin 6)
  | 0 => [0]
  | n + 1 => reachStep6 adj (reachIter6 adj n)

/-- Computable `5`-step reachability checker from vertex `0` on `Fin 6`. -/
def bfsConnected6 (adj : Fin 6 → Fin 6 → Bool) : Bool :=
  (List.finRange 6).all (reachIter6 adj 5).contains

private lemma reachable_of_mem_reachStep6 {G : SimpleGraph (Fin 6)} {adj : Fin 6 → Fin 6 → Bool}
    (hadj : ∀ u v, adj u v = true → G.Adj u v) {s : List (Fin 6)}
    (hs : ∀ u ∈ s, G.Reachable 0 u) {w : Fin 6} (hw : w ∈ reachStep6 adj s) :
    G.Reachable 0 w := by
  simp only [reachStep6, List.mem_append, List.mem_filter, Bool.and_eq_true] at hw
  rcases hw with hmem | ⟨_, _, hstep⟩
  · exact hs w hmem
  · rw [List.any_eq_true] at hstep
    obtain ⟨u, hu, huw⟩ := hstep
    exact (hs u hu).trans (hadj u w huw).reachable

private lemma reachable_of_mem_reachIter6 {G : SimpleGraph (Fin 6)} {adj : Fin 6 → Fin 6 → Bool}
    (hadj : ∀ u v, adj u v = true → G.Adj u v) (n : ℕ) {w : Fin 6}
    (hw : w ∈ reachIter6 adj n) : G.Reachable 0 w := by
  induction n generalizing w with
  | zero =>
    simp only [reachIter6, List.mem_singleton] at hw
    subst hw
    exact SimpleGraph.Reachable.refl 0
  | succ n ih =>
    exact reachable_of_mem_reachStep6 hadj (fun u hu ↦ ih hu) hw

/-- Soundness of `bfsConnected6`: if `adj` implies adjacency in `G` and `bfsConnected6 adj = true`,
then `G` is connected. -/
theorem connected_of_bfsConnected6 (G : SimpleGraph (Fin 6)) (adj : Fin 6 → Fin 6 → Bool)
    (hadj : ∀ u v, adj u v = true → G.Adj u v) (hbfs : bfsConnected6 adj = true) :
    G.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w ↦ ?_⟩
  have hmem : w ∈ reachIter6 adj 5 := by
    have hall : (List.finRange 6).all (reachIter6 adj 5).contains = true := hbfs
    rw [List.all_eq_true] at hall
    exact List.mem_of_elem_eq_true (hall w (List.mem_finRange w))
  exact reachable_of_mem_reachIter6 hadj 5 hmem

/-- Every one of the `112` enumerated `6`-vertex graphs is connected. -/
theorem paperGraph_connected (k : Fin 112) : (paperGraph k).Connected := by
  have hcheck : ∀ i : Fin 112, bfsConnected6 (paperAdj i) = true := by decide
  exact connected_of_bfsConnected6 (paperGraph k) (paperAdj k) (fun _ _ h ↦ h) (hcheck k)

end Papers.arxiv_2309_05297
