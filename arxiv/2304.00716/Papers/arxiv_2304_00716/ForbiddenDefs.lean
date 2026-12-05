module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, Lihua Feng, Yuejian Peng, "A
   Spectral Extremal Problem on Non-Bipartite Triangle-Free Graphs", arXiv:2304.00716v2,
   https://arxiv.org/abs/2304.00716, DOI: https://doi.org/10.37236/12009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SubdividedBipartiteExt
public import Papers.arxiv_2304_00716.Defs

/-!
# Candidate Comparison Graphs and Concrete Forbidden Induced Subgraphs

This module defines the candidate comparison graph families ($G_2, G_4, G_5, G_6$ and the Subcase
1.2 auxiliary family) and the fifteen concrete forbidden induced subgraphs ($H_1..H_3$,
$T_1..T_4$, $J_1..J_4$, and $L_1..L_4$) used in the local-structure classification of even-size
non-bipartite triangle-free extremal graphs (`arXiv:2304.00716v2`, under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2304_00716.graphG2`, `Papers.arxiv_2304_00716.graphG4`,
  `Papers.arxiv_2304_00716.graphG5`, `Papers.arxiv_2304_00716.graphG6`,
  `Papers.arxiv_2304_00716.graphSubcase12Aux`: candidate comparison graphs analyzed in the
  local-structure classification.
* `Papers.arxiv_2304_00716.graphH1` .. `Papers.arxiv_2304_00716.graphL4`: the fifteen
  concrete forbidden induced subgraphs $H_1, H_2, H_3$, $T_1, \dots, T_4$, $J_1, \dots, J_4$,
  and $L_1, \dots, L_4$.

## Source correspondence

* Figure 3 and Section 4 Subcases 1.1–1.2 and Case 2
  (`2023-11-29-non-bipartite_triangle-free.tex`, lines 1197–1372): `graphG2`, `graphG4`,
  `graphG5`, `graphG6`, `graphSubcase12Aux`.
* Lemmas 3.2–3.5 (`2023-11-29-non-bipartite_triangle-free.tex`, Section 3, lines 957–1022):
  `graphH1` .. `graphL4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_00716

private def pathFourC5Adj (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨
  (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
  (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

/-! ### Candidate comparison graphs $G_2, G_4, G_5, G_6$ and Subcase 1.2 auxiliary family -/

/-- Vertex type of candidate graph $G_2$, obtained from $C_5$ by blowing up $u_2$ into
`Fin ((m - 4) / 2)` and attaching a single pendant vertex `Unit` to index `0` of that blow-up. -/
abbrev G2Vert (m : ℕ) : Type :=
  Fin 4 ⊕ Fin ((m - 4) / 2) ⊕ Unit

/-- Candidate graph $G_2$ of size `m` (even `m ≥ 6`), obtained from $C_5$ by blowing up $u_2$ to
`(m - 4) / 2` vertices and hanging one pendant edge on a single vertex of that blow-up. -/
def graphG2 (m : ℕ) : SimpleGraph (G2Vert m) where
  Adj u v :=
    match u, v with
    | .inl a, .inl b => pathFourC5Adj a b
    | .inl a, .inr (.inl _) => a = 0 ∨ a = 1
    | .inr (.inl _), .inl a => a = 0 ∨ a = 1
    | .inr (.inl j), .inr (.inr ()) => j.1 = 0
    | .inr (.inr ()), .inr (.inl j) => j.1 = 0
    | _, _ => False
  symm.symm u v h := by
    rcases u with a | j | ⟨⟩ <;> rcases v with b | j' | ⟨⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [pathFourC5Adj]
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
  loopless.irrefl u h := by
    rcases u with a | j | ⟨⟩
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        exact absurd h (by decide)
    · exact h
    · exact h

/-- Definitional unfolding of adjacency in `graphG2`. -/
theorem graphG2_adj_def (m : ℕ) :
    (graphG2 m).Adj = fun u v ↦
      match u, v with
      | .inl a, .inl b =>
          (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2) ∨
          (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
      | .inl a, .inr (.inl _) => a = 0 ∨ a = 1
      | .inr (.inl _), .inl a => a = 0 ∨ a = 1
      | .inr (.inl j), .inr (.inr ()) => j.1 = 0
      | .inr (.inr ()), .inr (.inl j) => j.1 = 0
      | _, _ => False := by
  rfl

/-- Decidability of adjacency in `graphG2 m`. -/
instance instDecidableRelGraphG2Adj (m : ℕ) : DecidableRel (graphG2 m).Adj
  | .inl a, .inl b =>
      decidable_of_iff
        ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2) ∨
          (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) (by rfl)
  | .inl a, .inr (.inl _) => decidable_of_iff (a = 0 ∨ a = 1) (by rfl)
  | .inr (.inl _), .inl a => decidable_of_iff (a = 0 ∨ a = 1) (by rfl)
  | .inr (.inl j), .inr (.inr ()) => decidable_of_iff (j.1 = 0) (by rfl)
  | .inr (.inr ()), .inr (.inl j) => decidable_of_iff (j.1 = 0) (by rfl)
  | .inl _, .inr (.inr ()) => isFalse (by simp [graphG2])
  | .inr (.inr ()), .inl _ => isFalse (by simp [graphG2])
  | .inr (.inl _), .inr (.inl _) => isFalse (by simp [graphG2])
  | .inr (.inr ()), .inr (.inr ()) => isFalse (by simp [graphG2])

@[simp]
theorem graphG2_adj (m : ℕ) (u v : G2Vert m) :
    (graphG2 m).Adj u v ↔
      match u, v with
      | .inl a, .inl b =>
          (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2) ∨
          (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
      | .inl a, .inr (.inl _) => a = 0 ∨ a = 1
      | .inr (.inl _), .inl a => a = 0 ∨ a = 1
      | .inr (.inl j), .inr (.inr ()) => j.1 = 0
      | .inr (.inr ()), .inr (.inl j) => j.1 = 0
      | _, _ => False := by
  rcases u with a | j | ⟨⟩ <;> rcases v with b | j' | ⟨⟩ <;> rfl

/-- Vertex type of candidate graph $G_4$, obtained from $SK_{2, (m - 4) / 2}$ by attaching three
pendant vertices `Fin 3` to `Sum.inl 0`. -/
abbrev G4Vert (m : ℕ) : Type :=
  SimpleGraph.SubdividedBipartiteVert 2 ((m - 4) / 2) ⊕ Fin 3

/-- Candidate graph $G_4$ of size `m` (even `m ≥ 8`), obtained from $SK_{2, (m - 4) / 2}$ by
hanging three pendant edges on `Sum.inl 0`. -/
def graphG4 (m : ℕ) : SimpleGraph (G4Vert m) where
  Adj u v :=
    match u, v with
    | .inl x, .inl y => (SimpleGraph.subdividedCompleteBipartite 2 ((m - 4) / 2)).Adj x y
    | .inl (.inl i), .inr _ => i.1 = 0
    | .inr _, .inl (.inl i) => i.1 = 0
    | _, _ => False
  symm.symm u v h := by
    rcases u with (i | j | ⟨⟩) | r <;> rcases v with (i' | j' | ⟨⟩) | r' <;>
      first | exact h.symm | exact h
  loopless.irrefl u h := by
    rcases u with x | r
    · exact (SimpleGraph.subdividedCompleteBipartite 2 ((m - 4) / 2)).loopless.irrefl x h
    · exact h

/-- Definitional unfolding of adjacency in `graphG4`. -/
theorem graphG4_adj_def (m : ℕ) :
    (graphG4 m).Adj = fun u v ↦
      match u, v with
      | .inl x, .inl y => (SimpleGraph.subdividedCompleteBipartite 2 ((m - 4) / 2)).Adj x y
      | .inl (.inl i), .inr _ => i.1 = 0
      | .inr _, .inl (.inl i) => i.1 = 0
      | _, _ => False := by
  rfl

/-- Decidability of adjacency in `graphG4 m`. -/
instance instDecidableRelGraphG4Adj (m : ℕ) : DecidableRel (graphG4 m).Adj
  | .inl x, .inl y =>
      decidable_of_iff
        ((SimpleGraph.subdividedCompleteBipartite 2 ((m - 4) / 2)).Adj x y) (by rfl)
  | .inl (.inl i), .inr _ => decidable_of_iff (i.1 = 0) (by rfl)
  | .inr _, .inl (.inl i) => decidable_of_iff (i.1 = 0) (by rfl)
  | .inl (.inr _), .inr _ => isFalse (by simp [graphG4])
  | .inr _, .inl (.inr _) => isFalse (by simp [graphG4])
  | .inr _, .inr _ => isFalse (by simp [graphG4])

@[simp]
theorem graphG4_adj_inl_inl (m : ℕ) (x y : SimpleGraph.SubdividedBipartiteVert 2 ((m - 4) / 2)) :
    (graphG4 m).Adj (.inl x) (.inl y) ↔
      (SimpleGraph.subdividedCompleteBipartite 2 ((m - 4) / 2)).Adj x y := by
  rfl

@[simp]
theorem graphG4_adj_inl_inr (m : ℕ) (x : SimpleGraph.SubdividedBipartiteVert 2 ((m - 4) / 2))
    (r : Fin 3) : (graphG4 m).Adj (.inl x) (.inr r) ↔ x = .inl 0 := by
  rcases x with i | j | ⟨⟩
  · simp only [graphG4, Sum.inl.injEq]
    exact ⟨fun h ↦ Fin.ext h, fun h ↦ by subst h; rfl⟩
  · simp [graphG4]
  · simp [graphG4]

@[simp]
theorem graphG4_adj_inr_inl (m : ℕ) (r : Fin 3)
    (x : SimpleGraph.SubdividedBipartiteVert 2 ((m - 4) / 2)) :
    (graphG4 m).Adj (.inr r) (.inl x) ↔ x = .inl 0 := by
  rw [SimpleGraph.adj_comm, graphG4_adj_inl_inr]

@[simp]
theorem graphG4_adj_inr_inr (m : ℕ) (r s : Fin 3) : ¬ (graphG4 m).Adj (.inr r) (.inr s) := by
  simp [graphG4]

/-- Vertex type of candidate graph $G_5$, obtained from $C_5$ by blowing up $u_2$ into
`Fin ((m - 6) / 2)` and attaching three pendant vertices `Fin 3` to index `0` of that blow-up. -/
abbrev G5Vert (m : ℕ) : Type :=
  Fin 4 ⊕ Fin ((m - 6) / 2) ⊕ Fin 3

/-- Candidate graph $G_5$ of size `m` (even `m ≥ 8`), obtained from $C_5$ by blowing up $u_2$ to
`(m - 6) / 2` vertices and hanging three pendant edges on a single vertex of that blow-up. -/
def graphG5 (m : ℕ) : SimpleGraph (G5Vert m) where
  Adj u v :=
    match u, v with
    | .inl a, .inl b => pathFourC5Adj a b
    | .inl a, .inr (.inl _) => a = 0 ∨ a = 1
    | .inr (.inl _), .inl a => a = 0 ∨ a = 1
    | .inr (.inl j), .inr (.inr _) => j.1 = 0
    | .inr (.inr _), .inr (.inl j) => j.1 = 0
    | _, _ => False
  symm.symm u v h := by
    rcases u with a | j | r <;> rcases v with b | j' | r'
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [pathFourC5Adj]
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
  loopless.irrefl u h := by
    rcases u with a | j | r
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        exact absurd h (by decide)
    · exact h
    · exact h

/-- Definitional unfolding of adjacency in `graphG5`. -/
theorem graphG5_adj_def (m : ℕ) :
    (graphG5 m).Adj = fun u v ↦
      match u, v with
      | .inl a, .inl b =>
          (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2) ∨
          (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
      | .inl a, .inr (.inl _) => a = 0 ∨ a = 1
      | .inr (.inl _), .inl a => a = 0 ∨ a = 1
      | .inr (.inl j), .inr (.inr _) => j.1 = 0
      | .inr (.inr _), .inr (.inl j) => j.1 = 0
      | _, _ => False := by
  rfl

/-- Decidability of adjacency in `graphG5 m`. -/
instance instDecidableRelGraphG5Adj (m : ℕ) : DecidableRel (graphG5 m).Adj
  | .inl a, .inl b =>
      decidable_of_iff
        ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2) ∨
          (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) (by rfl)
  | .inl a, .inr (.inl _) => decidable_of_iff (a = 0 ∨ a = 1) (by rfl)
  | .inr (.inl _), .inl a => decidable_of_iff (a = 0 ∨ a = 1) (by rfl)
  | .inr (.inl j), .inr (.inr _) => decidable_of_iff (j.1 = 0) (by rfl)
  | .inr (.inr _), .inr (.inl j) => decidable_of_iff (j.1 = 0) (by rfl)
  | .inl _, .inr (.inr _) => isFalse (by simp [graphG5])
  | .inr (.inr _), .inl _ => isFalse (by simp [graphG5])
  | .inr (.inl _), .inr (.inl _) => isFalse (by simp [graphG5])
  | .inr (.inr _), .inr (.inr _) => isFalse (by simp [graphG5])

@[simp]
theorem graphG5_adj (m : ℕ) (u v : G5Vert m) :
    (graphG5 m).Adj u v ↔
      match u, v with
      | .inl a, .inl b =>
          (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2) ∨
          (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
      | .inl a, .inr (.inl _) => a = 0 ∨ a = 1
      | .inr (.inl _), .inl a => a = 0 ∨ a = 1
      | .inr (.inl j), .inr (.inr _) => j.1 = 0
      | .inr (.inr _), .inr (.inl j) => j.1 = 0
      | _, _ => False := by
  rcases u with a | j | r <;> rcases v with b | j' | r' <;> rfl

/-- Vertex type of candidate graph $G_6$, obtained from $C_5$ by blowing up $u_2$ into an
independent set `Fin ((m - 3) / 5)` and joining three independent vertices `Fin 3` completely to
that independent set. -/
abbrev G6Vert (m : ℕ) : Type :=
  Fin 4 ⊕ Fin ((m - 3) / 5) ⊕ Fin 3

/-- Candidate graph $G_6$ (for `m = 5 * k + 8`), obtained from $C_5$ by blowing up $u_2$ to
`(m - 3) / 5` vertices and joining three independent vertices completely to that blow-up. -/
def graphG6 (m : ℕ) : SimpleGraph (G6Vert m) where
  Adj u v :=
    match u, v with
    | .inl a, .inl b => pathFourC5Adj a b
    | .inl a, .inr (.inl _) => a = 0 ∨ a = 1
    | .inr (.inl _), .inl a => a = 0 ∨ a = 1
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inr (.inl _) => True
    | _, _ => False
  symm.symm u v h := by
    rcases u with a | j | r <;> rcases v with b | j' | r'
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [pathFourC5Adj]
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
  loopless.irrefl u h := by
    rcases u with a | j | r
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        exact absurd h (by decide)
    · exact h
    · exact h

/-- Definitional unfolding of adjacency in `graphG6`. -/
theorem graphG6_adj_def (m : ℕ) :
    (graphG6 m).Adj = fun u v ↦
      match u, v with
      | .inl a, .inl b =>
          (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2) ∨
          (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
      | .inl a, .inr (.inl _) => a = 0 ∨ a = 1
      | .inr (.inl _), .inl a => a = 0 ∨ a = 1
      | .inr (.inl _), .inr (.inr _) => True
      | .inr (.inr _), .inr (.inl _) => True
      | _, _ => False := by
  rfl

/-- Decidability of adjacency in `graphG6 m`. -/
instance instDecidableRelGraphG6Adj (m : ℕ) : DecidableRel (graphG6 m).Adj
  | .inl a, .inl b =>
      decidable_of_iff
        ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2) ∨
          (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) (by rfl)
  | .inl a, .inr (.inl _) => decidable_of_iff (a = 0 ∨ a = 1) (by rfl)
  | .inr (.inl _), .inl a => decidable_of_iff (a = 0 ∨ a = 1) (by rfl)
  | .inr (.inl _), .inr (.inr _) => isTrue (by simp [graphG6])
  | .inr (.inr _), .inr (.inl _) => isTrue (by simp [graphG6])
  | .inl _, .inr (.inr _) => isFalse (by simp [graphG6])
  | .inr (.inr _), .inl _ => isFalse (by simp [graphG6])
  | .inr (.inl _), .inr (.inl _) => isFalse (by simp [graphG6])
  | .inr (.inr _), .inr (.inr _) => isFalse (by simp [graphG6])

@[simp]
theorem graphG6_adj (m : ℕ) (u v : G6Vert m) :
    (graphG6 m).Adj u v ↔
      match u, v with
      | .inl a, .inl b =>
          (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2) ∨
          (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
      | .inl a, .inr (.inl _) => a = 0 ∨ a = 1
      | .inr (.inl _), .inl a => a = 0 ∨ a = 1
      | .inr (.inl _), .inr (.inr _) => True
      | .inr (.inr _), .inr (.inl _) => True
      | _, _ => False := by
  rcases u with a | j | r <;> rcases v with b | j' | r' <;> rfl

/-- Vertex type of the Subcase 1.2 auxiliary graph `graphSubcase12Aux a b k`, extending $SK_{a, b}$
by `k` independent vertices joined to all unsubdivided left vertices `{Sum.inl i | i.1 ≠ 0}`. -/
abbrev Subcase12AuxVert (a b k : ℕ) : Type :=
  SimpleGraph.SubdividedBipartiteVert a b ⊕ Fin k

/-- Auxiliary graph family `graphSubcase12Aux a b k` (`a, b ≥ 3`, `1 ≤ k ≤ 3`), obtained from
$SK_{a, b}$ by adding `k` independent vertices joined to every unsubdivided left vertex
`Sum.inl i` (`i.1 ≠ 0`). At `a = 3, b = 3, k = 1`, this graph is isomorphic to $L_3$. -/
def graphSubcase12Aux (a b k : ℕ) : SimpleGraph (Subcase12AuxVert a b k) where
  Adj u v :=
    match u, v with
    | .inl x, .inl y => (SimpleGraph.subdividedCompleteBipartite a b).Adj x y
    | .inl (.inl i), .inr _ => i.1 ≠ 0
    | .inr _, .inl (.inl i) => i.1 ≠ 0
    | _, _ => False
  symm.symm u v h := by
    rcases u with (i | j | ⟨⟩) | r <;> rcases v with (i' | j' | ⟨⟩) | r' <;>
      first | exact h.symm | exact h
  loopless.irrefl u h := by
    rcases u with x | r
    · exact (SimpleGraph.subdividedCompleteBipartite a b).loopless.irrefl x h
    · exact h

/-- Definitional unfolding of adjacency in `graphSubcase12Aux`. -/
theorem graphSubcase12Aux_adj_def (a b k : ℕ) :
    (graphSubcase12Aux a b k).Adj = fun u v ↦
      match u, v with
      | .inl x, .inl y => (SimpleGraph.subdividedCompleteBipartite a b).Adj x y
      | .inl (.inl i), .inr _ => i.1 ≠ 0
      | .inr _, .inl (.inl i) => i.1 ≠ 0
      | _, _ => False := by
  rfl

/-- Decidability of adjacency in `graphSubcase12Aux a b k`. -/
instance instDecidableRelGraphSubcase12AuxAdj (a b k : ℕ) :
    DecidableRel (graphSubcase12Aux a b k).Adj
  | .inl x, .inl y =>
      decidable_of_iff
        ((SimpleGraph.subdividedCompleteBipartite a b).Adj x y) (by rfl)
  | .inl (.inl i), .inr _ => decidable_of_iff (i.1 ≠ 0) (by rfl)
  | .inr _, .inl (.inl i) => decidable_of_iff (i.1 ≠ 0) (by rfl)
  | .inl (.inr _), .inr _ => isFalse (by simp [graphSubcase12Aux])
  | .inr _, .inl (.inr _) => isFalse (by simp [graphSubcase12Aux])
  | .inr _, .inr _ => isFalse (by simp [graphSubcase12Aux])

@[simp]
theorem graphSubcase12Aux_adj_inl_inl (a b k : ℕ)
    (x y : SimpleGraph.SubdividedBipartiteVert a b) :
    (graphSubcase12Aux a b k).Adj (.inl x) (.inl y) ↔
      (SimpleGraph.subdividedCompleteBipartite a b).Adj x y := by
  rfl

@[simp]
theorem graphSubcase12Aux_adj_inl_inr (a b k : ℕ) (x : SimpleGraph.SubdividedBipartiteVert a b)
    (r : Fin k) : (graphSubcase12Aux a b k).Adj (.inl x) (.inr r) ↔
      ∃ i : Fin a, i.1 ≠ 0 ∧ x = .inl i := by
  rcases x with i | j | ⟨⟩ <;> simp [graphSubcase12Aux]

@[simp]
theorem graphSubcase12Aux_adj_inr_inl (a b k : ℕ) (r : Fin k)
    (x : SimpleGraph.SubdividedBipartiteVert a b) :
    (graphSubcase12Aux a b k).Adj (.inr r) (.inl x) ↔
      ∃ i : Fin a, i.1 ≠ 0 ∧ x = .inl i := by
  rw [SimpleGraph.adj_comm, graphSubcase12Aux_adj_inl_inr]

@[simp]
theorem graphSubcase12Aux_adj_inr_inr (a b k : ℕ) (r s : Fin k) :
    ¬ (graphSubcase12Aux a b k).Adj (.inr r) (.inr s) := by
  simp [graphSubcase12Aux]

/-! ### Concrete forbidden induced subgraphs $H_1..H_3$, $T_1..T_4$, $J_1..J_4$, and $L_1..L_4$ -/

/-- Forbidden 9-vertex graph $H_1$: a 5-cycle `0-1-2-3-4-0` with four pendant vertices `5, 6, 7, 8`
attached to vertex `0`. -/
def graphH1 : SimpleGraph (Fin 9) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (0, 6), (0, 7), (0, 8)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true
  symm.symm := by decide +revert
  loopless.irrefl := by decide +revert

/-- Decidability of adjacency in `graphH1`. -/
instance instDecidableRelGraphH1Adj : DecidableRel graphH1.Adj :=
  fun u v ↦ decidable_of_iff
    (([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (0, 6), (0, 7), (0, 8)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true) (by rfl)

@[simp]
theorem graphH1_adj (u v : Fin 9) :
    graphH1.Adj u v ↔
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (0, 6), (0, 7), (0, 8)].any fun e ↦
        (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true := by
  rfl

/-- Forbidden 7-vertex graph $H_2$: a 5-cycle `0-1-2-3-4-0` together with two non-adjacent vertices
`5 ~ {0, 2}` and `6 ~ {1, 3}`. -/
def graphH2 : SimpleGraph (Fin 7) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 1), (6, 3)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true
  symm.symm := by decide +revert
  loopless.irrefl := by decide +revert

/-- Decidability of adjacency in `graphH2`. -/
instance instDecidableRelGraphH2Adj : DecidableRel graphH2.Adj :=
  fun u v ↦ decidable_of_iff
    (([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 1), (6, 3)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true) (by rfl)

@[simp]
theorem graphH2_adj (u v : Fin 7) :
    graphH2.Adj u v ↔
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 1), (6, 3)].any fun e ↦
        (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true := by
  rfl

/-- Forbidden 7-vertex graph $H_3$: a 5-cycle `0-1-2-3-4-0` together with two non-adjacent vertices
`5 ~ {0, 2}` and `6 ~ {2, 4}`. -/
def graphH3 : SimpleGraph (Fin 7) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 2), (6, 4)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true
  symm.symm := by decide +revert
  loopless.irrefl := by decide +revert

/-- Decidability of adjacency in `graphH3`. -/
instance instDecidableRelGraphH3Adj : DecidableRel graphH3.Adj :=
  fun u v ↦ decidable_of_iff
    (([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 2), (6, 4)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true) (by rfl)

@[simp]
theorem graphH3_adj (u v : Fin 7) :
    graphH3.Adj u v ↔
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 2), (6, 4)].any fun e ↦
        (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true := by
  rfl

/-- Forbidden 7-vertex graph $T_1$: a 5-cycle `0-1-2-3-4-0` together with an adjacent pair `5 ~ 6`
satisfying `5 ~ 0` and `6 ~ 1`. -/
def graphT1 : SimpleGraph (Fin 7) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (6, 1), (5, 6)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true
  symm.symm := by decide +revert
  loopless.irrefl := by decide +revert

/-- Decidability of adjacency in `graphT1`. -/
instance instDecidableRelGraphT1Adj : DecidableRel graphT1.Adj :=
  fun u v ↦ decidable_of_iff
    (([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (6, 1), (5, 6)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true) (by rfl)

@[simp]
theorem graphT1_adj (u v : Fin 7) :
    graphT1.Adj u v ↔
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (6, 1), (5, 6)].any fun e ↦
        (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true := by
  rfl

/-- Forbidden 7-vertex graph $T_2$: a 5-cycle `0-1-2-3-4-0` together with an adjacent pair `5 ~ 6`
satisfying `5 ~ 0` and `6 ~ 2`. -/
def graphT2 : SimpleGraph (Fin 7) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (6, 2), (5, 6)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true
  symm.symm := by decide +revert
  loopless.irrefl := by decide +revert

/-- Decidability of adjacency in `graphT2`. -/
instance instDecidableRelGraphT2Adj : DecidableRel graphT2.Adj :=
  fun u v ↦ decidable_of_iff
    (([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (6, 2), (5, 6)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true) (by rfl)

@[simp]
theorem graphT2_adj (u v : Fin 7) :
    graphT2.Adj u v ↔
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (6, 2), (5, 6)].any fun e ↦
        (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true := by
  rfl

/-- Forbidden 7-vertex graph $T_3$: a 5-cycle `0-1-2-3-4-0` together with `5 ~ {0, 2}`, `6 ~ 3`,
and `5 ~ 6`. -/
def graphT3 : SimpleGraph (Fin 7) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 3), (5, 6)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true
  symm.symm := by decide +revert
  loopless.irrefl := by decide +revert

/-- Decidability of adjacency in `graphT3`. -/
instance instDecidableRelGraphT3Adj : DecidableRel graphT3.Adj :=
  fun u v ↦ decidable_of_iff
    (([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 3), (5, 6)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true) (by rfl)

@[simp]
theorem graphT3_adj (u v : Fin 7) :
    graphT3.Adj u v ↔
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 3), (5, 6)].any fun e ↦
        (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true := by
  rfl

/-- Forbidden 7-vertex graph $T_4$: a 5-cycle `0-1-2-3-4-0` together with two non-adjacent vertices
`5 ~ {0, 2}` and `6 ~ 3`. -/
def graphT4 : SimpleGraph (Fin 7) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 3)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true
  symm.symm := by decide +revert
  loopless.irrefl := by decide +revert

/-- Decidability of adjacency in `graphT4`. -/
instance instDecidableRelGraphT4Adj : DecidableRel graphT4.Adj :=
  fun u v ↦ decidable_of_iff
    (([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 3)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true) (by rfl)

@[simp]
theorem graphT4_adj (u v : Fin 7) :
    graphT4.Adj u v ↔
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 3)].any fun e ↦
        (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true := by
  rfl

/-- Forbidden 7-vertex graph $J_1$: a 5-cycle `0-1-2-3-4-0` with a path `0-5-6` of length 2
attached to `0`. -/
def graphJ1 : SimpleGraph (Fin 7) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true
  symm.symm := by decide +revert
  loopless.irrefl := by decide +revert

/-- Decidability of adjacency in `graphJ1`. -/
instance instDecidableRelGraphJ1Adj : DecidableRel graphJ1.Adj :=
  fun u v ↦ decidable_of_iff
    (([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true) (by rfl)

@[simp]
theorem graphJ1_adj (u v : Fin 7) :
    graphJ1.Adj u v ↔
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6)].any fun e ↦
        (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true := by
  rfl

/-- Forbidden 8-vertex graph $J_2$: a 5-cycle `0-1-2-3-4-0` together with `5 ~ {0, 2}` and two
pendant vertices `6, 7` attached to `5`. -/
def graphJ2 : SimpleGraph (Fin 8) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 5), (7, 5)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true
  symm.symm := by decide +revert
  loopless.irrefl := by decide +revert

/-- Decidability of adjacency in `graphJ2`. -/
instance instDecidableRelGraphJ2Adj : DecidableRel graphJ2.Adj :=
  fun u v ↦ decidable_of_iff
    (([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 5), (7, 5)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true) (by rfl)

@[simp]
theorem graphJ2_adj (u v : Fin 8) :
    graphJ2.Adj u v ↔
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 5), (7, 5)].any fun e ↦
        (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true := by
  rfl

/-- Forbidden 9-vertex graph $J_3$: a 5-cycle `0-1-2-3-4-0` together with `5 ~ {0, 2}`,
`6 ~ {0, 2}`, `7 ~ 5`, `8 ~ 6`, and `7 ~ 8`. -/
def graphJ3 : SimpleGraph (Fin 9) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 0), (6, 2), (7, 5),
      (8, 6), (7, 8)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true
  symm.symm := by decide +revert
  loopless.irrefl := by decide +revert

/-- Decidability of adjacency in `graphJ3`. -/
instance instDecidableRelGraphJ3Adj : DecidableRel graphJ3.Adj :=
  fun u v ↦ decidable_of_iff
    (([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 0), (6, 2), (7, 5),
      (8, 6), (7, 8)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true) (by rfl)

@[simp]
theorem graphJ3_adj (u v : Fin 9) :
    graphJ3.Adj u v ↔
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 0), (6, 2), (7, 5),
        (8, 6), (7, 8)].any fun e ↦
        (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true := by
  rfl

/-- Forbidden 9-vertex graph $J_4$: a 5-cycle `0-1-2-3-4-0` together with `5 ~ {0, 2}`,
`6 ~ {1, 3}`, `5 ~ 6`, `7 ~ 5`, `8 ~ 6`, and `7 ~ 8`. -/
def graphJ4 : SimpleGraph (Fin 9) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 1), (6, 3), (5, 6),
      (7, 5), (8, 6), (7, 8)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true
  symm.symm := by decide +revert
  loopless.irrefl := by decide +revert

/-- Decidability of adjacency in `graphJ4`. -/
instance instDecidableRelGraphJ4Adj : DecidableRel graphJ4.Adj :=
  fun u v ↦ decidable_of_iff
    (([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 1), (6, 3), (5, 6),
      (7, 5), (8, 6), (7, 8)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true) (by rfl)

@[simp]
theorem graphJ4_adj (u v : Fin 9) :
    graphJ4.Adj u v ↔
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 1), (6, 3), (5, 6),
        (7, 5), (8, 6), (7, 8)].any fun e ↦
        (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true := by
  rfl

/-- Forbidden 8-vertex graph $L_1$: a 5-cycle `0-1-2-3-4-0` together with `5 ~ {0, 2}`,
`6 ~ {0, 2}`, and `7 ~ {1, 5}`. -/
def graphL1 : SimpleGraph (Fin 8) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 0), (6, 2), (7, 1),
      (7, 5)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true
  symm.symm := by decide +revert
  loopless.irrefl := by decide +revert

/-- Decidability of adjacency in `graphL1`. -/
instance instDecidableRelGraphL1Adj : DecidableRel graphL1.Adj :=
  fun u v ↦ decidable_of_iff
    (([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 0), (6, 2), (7, 1),
      (7, 5)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true) (by rfl)

@[simp]
theorem graphL1_adj (u v : Fin 8) :
    graphL1.Adj u v ↔
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 0), (6, 2), (7, 1),
        (7, 5)].any fun e ↦
        (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true := by
  rfl

/-- Forbidden 8-vertex graph $L_2$: a 5-cycle `0-1-2-3-4-0` together with `5 ~ {0, 2}`,
`6 ~ {1, 5}`, and `7 ~ 1`. -/
def graphL2 : SimpleGraph (Fin 8) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 1), (7, 1), (6, 5)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true
  symm.symm := by decide +revert
  loopless.irrefl := by decide +revert

/-- Decidability of adjacency in `graphL2`. -/
instance instDecidableRelGraphL2Adj : DecidableRel graphL2.Adj :=
  fun u v ↦ decidable_of_iff
    (([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 1), (7, 1), (6, 5)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true) (by rfl)

@[simp]
theorem graphL2_adj (u v : Fin 8) :
    graphL2.Adj u v ↔
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 1), (7, 1), (6, 5)].any fun e ↦
        (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true := by
  rfl

/-- Forbidden 8-vertex graph $L_3$: a 5-cycle `0-1-2-3-4-0` together with `5 ~ {0, 2}`,
`6 ~ {1, 3}`, `5 ~ 6`, and `7 ~ {1, 5}`. -/
def graphL3 : SimpleGraph (Fin 8) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 1), (6, 3), (5, 6),
      (7, 1), (7, 5)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true
  symm.symm := by decide +revert
  loopless.irrefl := by decide +revert

/-- Decidability of adjacency in `graphL3`. -/
instance instDecidableRelGraphL3Adj : DecidableRel graphL3.Adj :=
  fun u v ↦ decidable_of_iff
    (([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 1), (6, 3), (5, 6),
      (7, 1), (7, 5)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true) (by rfl)

@[simp]
theorem graphL3_adj (u v : Fin 8) :
    graphL3.Adj u v ↔
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 1), (6, 3), (5, 6),
        (7, 1), (7, 5)].any fun e ↦
        (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true := by
  rfl

/-- Forbidden 8-vertex graph $L_4$: a 5-cycle `0-1-2-3-4-0` together with `5 ~ {0, 2}`,
`6 ~ {1, 3}`, `5 ~ 6`, and `7 ~ 1`. -/
def graphL4 : SimpleGraph (Fin 8) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 1), (6, 3), (5, 6),
      (7, 1)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true
  symm.symm := by decide +revert
  loopless.irrefl := by decide +revert

/-- Decidability of adjacency in `graphL4`. -/
instance instDecidableRelGraphL4Adj : DecidableRel graphL4.Adj :=
  fun u v ↦ decidable_of_iff
    (([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 1), (6, 3), (5, 6),
      (7, 1)].any fun e ↦
      (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true) (by rfl)

@[simp]
theorem graphL4_adj (u v : Fin 8) :
    graphL4.Adj u v ↔
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 1), (6, 3), (5, 6),
        (7, 1)].any fun e ↦
        (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true := by
  rfl

end Papers.arxiv_2304_00716
