module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AvoidingEulerian
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Definitions and Paper-Specific Graph Constructions for arXiv:2304.11021

This module defines the paper-specific graph families, walk/circuit builders, and explicit finite
graph witnesses (including those specified via TikZ diagrams) used across the formalization of
G. Erskine, T. Griggs, R. Lewis, and J. Tuite, *Mutually avoiding Eulerian circuits*
(`arXiv:2304.11021`):

1. **Circuit concatenation and edge-list helpers**: `walkFromList` converts a finite list of
   consecutive adjacent vertices into a `SimpleGraph.Walk`, together with step-offset, length, and
   edge-list API lemmas (`walkFromList_length`, `walkFromList_getVert`, `walkFromList_edges`).
2. **Section 2 edge-maximal families**:
   - `completeMinusTrianglesGraph`: $K_n$ with $n/3$ disjoint triangles deleted ($n \equiv 3
     \pmod 6$, Theorem `thm:3mod6`).
   - `consecutiveCirculant` and `cycleComplementGraph`: circulant graphs on `ZMod n` for Theorem
     `thm:oddncirc`.
   - `doubledCycleComplement`: the circulant graph of order $4m+2$ and degree $4m-2$ built from
     two copies of $K_{2m+1} \setminus C_{2m+1}$ (Theorem `thm:max2mod4` Proof 2).
   - `multipartite4And6Cycle`: $K_{4,\dots,4,6} + C_6$ on $4k+2$ vertices (Theorem
     `thm:max2mod4` Proof 1).
   - Explicit 8-vertex graphs from Figures `fig:doubly_8` (`doublyOrder8_a..e`, where `(e)` is
     $K_{4,4}$) and `fig:notdoubly_8` (`complementCube`, complement of $Q_3$).
3. **Section 4 edge-excess graphs and $\Gamma(a,b,c,d)$**:
   - `excessOneExample`, `excessTwoSingleHexExample` (Figure `fig:xs12`).
   - `gammaGraph a b c d` (Notation $\Gamma(a,b,c,d)$) with vertices $u, v$ of degree 4 and four
     internal paths $A, B, C, D$ of lengths $a+1, b+1, c+1, d+1$.
   - `minimalOrder8_a`, `minimalOrder8_b` (Figure `fig:minimal_8`),
     `order9Excess3_a`, `order9Excess3_b` (Figure `fig:n9e12`).
4. **Section 5 saturation, cut-vertex 4-regular, and doubling constructions**:
   - `k66MinusC8C4` (Figure `fig:n12ind4`), `order12FourRegInd1` (Figure `fig:n12ind1`),
     `lambdaGraph a b c` ($\Lambda(a,b,c)$, Figure `fig:Lambda457`).
   - `doubledCirculantGraph` and `doubledCirculantCrossSubgraph` (Theorem `thm:gendoub`).

## Main declarations

- `Papers.arxiv_2304_11021.graphFromPairs`, `Papers.arxiv_2304_11021.walkFromList`
- `Papers.arxiv_2304_11021.completeMinusTrianglesGraph`,
  `Papers.arxiv_2304_11021.consecutiveCirculant`,
  `Papers.arxiv_2304_11021.cycleComplementGraph`,
  `Papers.arxiv_2304_11021.doubledCycleComplement`,
  `Papers.arxiv_2304_11021.multipartite4And6Cycle`
- `Papers.arxiv_2304_11021.complementCube`, `Papers.arxiv_2304_11021.doublyOrder8_a`,
  `Papers.arxiv_2304_11021.doublyOrder8_b`, `Papers.arxiv_2304_11021.doublyOrder8_c`,
  `Papers.arxiv_2304_11021.doublyOrder8_d`, `Papers.arxiv_2304_11021.doublyOrder8_e`
- `Papers.arxiv_2304_11021.excessOneExample`,
  `Papers.arxiv_2304_11021.excessTwoSingleHexExample`,
  `Papers.arxiv_2304_11021.GammaVertex`, `Papers.arxiv_2304_11021.gammaGraph`
- `Papers.arxiv_2304_11021.minimalOrder8_a`, `Papers.arxiv_2304_11021.minimalOrder8_b`,
  `Papers.arxiv_2304_11021.order9Excess3_a`, `Papers.arxiv_2304_11021.order9Excess3_b`
- `Papers.arxiv_2304_11021.k66MinusC8C4`, `Papers.arxiv_2304_11021.order12FourRegInd1`,
  `Papers.arxiv_2304_11021.lambdaGraph`, `Papers.arxiv_2304_11021.doubledCirculantGraph`,
  `Papers.arxiv_2304_11021.doubledCirculantCrossSubgraph`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`):
- Figures `\label{fig:doubly_8}` (`ind2_8{c,d,e,f}`, `ind3_8`), `\label{fig:notdoubly_8}`
  (`ind1_8`), `\label{fig:xs12}` (`xs1`, `xs2`), `\label{fig:Gamma_abcd}` (`Gamma_abcd`),
  `\label{fig:minimal_8}` (`ind2_8a`, `ind2_8b`), `\label{fig:n9e12}` (`ind2_9_12{a,b}`),
  `\label{fig:n12ind4}` (`n12ind4`), `\label{fig:n12ind1}` (`n12ind1`), `\label{fig:Lambda457}`
  (`Lambda457`).
- Graph families for Sections 2, 3, 4, and 5 (`sec:maximal`, `sec:bipartite`, `sec:minimal`,
  `sec:index`, `sec:summary`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

/-! ### Finite graph and walk builders from explicit edge/vertex lists -/

section Builders

/-- Build a finite simple graph on `Fin n` from an explicit list of unordered edge pairs. -/
def graphFromPairs (n : ℕ) (es : List (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e | ∃ p ∈ es, s(p.1, p.2) = e}

theorem graphFromPairs_def (n : ℕ) (es : List (Fin n × Fin n)) :
    graphFromPairs n es = SimpleGraph.fromEdgeSet {e | ∃ p ∈ es, s(p.1, p.2) = e} := rfl

@[simp, grind =]
theorem graphFromPairs_adj {n : ℕ} {es : List (Fin n × Fin n)} {u v : Fin n} :
    (graphFromPairs n es).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es) := by
  simp only [graphFromPairs_def, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hab, hsym⟩, hne⟩
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne, Or.inl hab⟩
    · exact ⟨hne, Or.inr hab⟩
  · rintro ⟨hne, huv | hvu⟩
    · exact ⟨⟨(u, v), huv, rfl⟩, hne⟩
    · exact ⟨⟨(v, u), hvu, Sym2.eq_swap⟩, hne⟩

instance instDecidableRelGraphFromPairsAdj (n : ℕ) (es : List (Fin n × Fin n)) :
    DecidableRel (graphFromPairs n es).Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphFromPairs_adj

/-- Build a `G.Walk` starting at `u` from a list `vs` of consecutive adjacent vertices, ending at
`vs.getLastD u`. -/
def walkFromList {V : Type*} {G : SimpleGraph V} :
    (vs : List V) → (u : V) →
      (∀ i (hi : i < vs.length), G.Adj ((u :: vs)[i]'(by simp; omega)) (vs[i]'hi)) →
      G.Walk u (vs.getLastD u)
  | [], _, _ => Walk.nil
  | v :: vs, u, hadj =>
    let h0 : G.Adj u v := hadj 0 (by simp)
    let rest := walkFromList vs v (fun i hi ↦ hadj (i + 1) (by simp; omega))
    Walk.copy (Walk.cons h0 rest) rfl (List.getLastD_cons).symm

@[simp]
theorem walkFromList_length {V : Type*} {G : SimpleGraph V} (u : V) (vs : List V)
    (hadj : ∀ i (hi : i < vs.length), G.Adj ((u :: vs)[i]'(by simp; omega)) (vs[i]'hi)) :
    (walkFromList vs u hadj).length = vs.length := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih =>
    simp only [walkFromList, Walk.length_copy, Walk.length_cons, ih]
    simp

@[simp]
theorem walkFromList_getVert {V : Type*} {G : SimpleGraph V} (u : V) (vs : List V)
    (hadj : ∀ i (hi : i < vs.length), G.Adj ((u :: vs)[i]'(by simp; omega)) (vs[i]'hi))
    (k : ℕ) (hk : k ≤ vs.length) :
    (walkFromList vs u hadj).getVert k = (u :: vs)[k]'(by simp; omega) := by
  induction vs generalizing u k with
  | nil =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0; rfl
  | cons v vs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [walkFromList, Walk.getVert_copy, Walk.getVert_cons_succ,
        List.getElem_cons_succ]
      exact ih v _ k' (Nat.le_of_succ_le_succ hk)

theorem walkFromList_edges {V : Type*} {G : SimpleGraph V} (u : V) (vs : List V)
    (hadj : ∀ i (hi : i < vs.length), G.Adj ((u :: vs)[i]'(by simp; omega)) (vs[i]'hi)) :
    (walkFromList vs u hadj).edges =
      ((u :: vs).zip vs).map (fun p ↦ s(p.1, p.2)) := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih =>
    simp only [walkFromList, Walk.edges_copy, Walk.edges_cons, List.zip_cons_cons, List.map_cons]
    rw [ih v _]

end Builders

/-! ### Section 2: Edge-maximal doubly Eulerian graph families and order-8 figures -/

section MaximalFamilies

/-- The circulant graph on `ZMod n` with connection set `{±1, ±2, ..., ±f}` (degree `2f` when
`2f < n`), used for odd order `n ≥ 23` with `f = (n - 3) / 2` in `thm:oddncirc`. -/
def consecutiveCirculant (n f : ℕ) : SimpleGraph (ZMod n) :=
  circulantGraph
    {x : ZMod n | ∃ k : ℕ, 1 ≤ k ∧ k ≤ f ∧ (x = (k : ZMod n) ∨ x = -(k : ZMod n))}

theorem consecutiveCirculant_def (n f : ℕ) :
    consecutiveCirculant n f =
      circulantGraph
        {x : ZMod n | ∃ k : ℕ, 1 ≤ k ∧ k ≤ f ∧ (x = (k : ZMod n) ∨ x = -(k : ZMod n))} :=
  rfl

@[simp, grind =]
theorem consecutiveCirculant_adj {n f : ℕ} {u v : ZMod n} :
    (consecutiveCirculant n f).Adj u v ↔
      u ≠ v ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ f ∧
        (u - v = (k : ZMod n) ∨ u - v = -(k : ZMod n) ∨
         v - u = (k : ZMod n) ∨ v - u = -(k : ZMod n)) := by
  simp only [consecutiveCirculant_def, circulantGraph_adj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hne, ⟨k, hk1, hkf, h | h⟩ | ⟨k, hk1, hkf, h | h⟩⟩
    · exact ⟨hne, k, hk1, hkf, Or.inl h⟩
    · exact ⟨hne, k, hk1, hkf, Or.inr (Or.inl h)⟩
    · exact ⟨hne, k, hk1, hkf, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨hne, k, hk1, hkf, Or.inr (Or.inr (Or.inr h))⟩
  · rintro ⟨hne, k, hk1, hkf, h | h | h | h⟩
    · exact ⟨hne, Or.inl ⟨k, hk1, hkf, Or.inl h⟩⟩
    · exact ⟨hne, Or.inl ⟨k, hk1, hkf, Or.inr h⟩⟩
    · exact ⟨hne, Or.inr ⟨k, hk1, hkf, Or.inl h⟩⟩
    · exact ⟨hne, Or.inr ⟨k, hk1, hkf, Or.inr h⟩⟩

/-- The graph obtained from $K_n$ on `ZMod n` by deleting the $n/3$ disjoint triangles formed by
chords of step $n/3$, for `n = 6 * s + 3` (`thm:3mod6`). -/
def completeMinusTrianglesGraph (n : ℕ) : SimpleGraph (ZMod n) :=
  circulantGraph
    {x : ZMod n | x ≠ 0 ∧ x ≠ ((n / 3 : ℕ) : ZMod n) ∧ x ≠ -((n / 3 : ℕ) : ZMod n)}

theorem completeMinusTrianglesGraph_def (n : ℕ) :
    completeMinusTrianglesGraph n =
      circulantGraph
        {x : ZMod n | x ≠ 0 ∧ x ≠ ((n / 3 : ℕ) : ZMod n) ∧ x ≠ -((n / 3 : ℕ) : ZMod n)} :=
  rfl

@[simp, grind =]
theorem completeMinusTrianglesGraph_adj {n : ℕ} {u v : ZMod n} :
    (completeMinusTrianglesGraph n).Adj u v ↔
      u ≠ v ∧ u - v ≠ ((n / 3 : ℕ) : ZMod n) ∧ u - v ≠ -((n / 3 : ℕ) : ZMod n) := by
  simp only [completeMinusTrianglesGraph_def, circulantGraph_adj, Set.mem_ofPred_eq, ne_eq]
  constructor
  · rintro ⟨hne, ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩⟩
    · exact ⟨hne, h1, h2⟩
    · refine ⟨hne, fun h ↦ h2 ?_, fun h ↦ h1 ?_⟩
      · have : v - u = -(u - v) := by ring
        rw [this, h]
      · have : v - u = -(u - v) := by ring
        rw [this, h, neg_neg]
  · rintro ⟨hne, h1, h2⟩
    exact ⟨hne, Or.inl ⟨sub_ne_zero.mpr hne, h1, h2⟩⟩

/-- For `n = 13` in Theorem `thm:oddncirc` (and `K_{2m+1} \setminus C_{2m+1}` in Proof 2 of
Theorem `thm:max2mod4`), the circulant graph on `ZMod n` obtained by removing step `±1`. -/
def cycleComplementGraph (n : ℕ) : SimpleGraph (ZMod n) :=
  circulantGraph {x : ZMod n | x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1}

theorem cycleComplementGraph_def (n : ℕ) :
    cycleComplementGraph n = circulantGraph {x : ZMod n | x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1} := rfl

@[simp, grind =]
theorem cycleComplementGraph_adj {n : ℕ} {u v : ZMod n} :
    (cycleComplementGraph n).Adj u v ↔ u ≠ v ∧ u - v ≠ 1 ∧ u - v ≠ -1 := by
  simp only [cycleComplementGraph_def, circulantGraph_adj, Set.mem_ofPred_eq, ne_eq]
  constructor
  · rintro ⟨hne, ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩⟩
    · exact ⟨hne, h1, h2⟩
    · refine ⟨hne, fun h ↦ h2 ?_, fun h ↦ h1 ?_⟩
      · have : v - u = -(u - v) := by ring
        rw [this, h]
      · have : v - u = -(u - v) := by ring
        rw [this, h, neg_neg]
  · rintro ⟨hne, h1, h2⟩
    exact ⟨hne, Or.inl ⟨sub_ne_zero.mpr hne, h1, h2⟩⟩

instance instDecidableRelCycleComplementGraphAdj (n : ℕ) :
    DecidableRel (cycleComplementGraph n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ cycleComplementGraph_adj

/-- The doubled complement-of-cycle graph on `Fin 2 × ZMod (2 * m + 1)` from Proof 2 of Theorem
`thm:max2mod4`: two copies of $K_{2m+1} \setminus C_{2m+1}$ joined by all cross edges
`(0, x) ~ (1, y)` for `x ≠ y`. -/
def doubledCycleComplement (m : ℕ) : SimpleGraph (Fin 2 × ZMod (2 * m + 1)) where
  Adj u v :=
    if u.1 = v.1 then (cycleComplementGraph (2 * m + 1)).Adj u.2 v.2
    else u.2 ≠ v.2
  symm := ⟨fun u v h ↦ by
    by_cases heq : u.1 = v.1
    · simp only [heq, ↓reduceIte] at h ⊢; exact h.symm
    · have hne : v.1 ≠ u.1 := Ne.symm heq
      simp only [heq, hne, ↓reduceIte] at h ⊢; exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    simp only [↓reduceIte] at h
    exact (cycleComplementGraph (2 * m + 1)).loopless.irrefl u.2 h⟩

@[simp, grind =]
theorem doubledCycleComplement_adj {m : ℕ} {u v : Fin 2 × ZMod (2 * m + 1)} :
    (doubledCycleComplement m).Adj u v ↔
      (u.1 = v.1 ∧ (cycleComplementGraph (2 * m + 1)).Adj u.2 v.2) ∨
        (u.1 ≠ v.1 ∧ u.2 ≠ v.2) := by
  change (if u.1 = v.1 then _ else _) ↔ _
  split_ifs with h <;> simp [h]

instance instDecidableRelDoubledCycleComplementAdj (m : ℕ) :
    DecidableRel (doubledCycleComplement m).Adj :=
  fun u v ↦ decidable_of_iff' _ (doubledCycleComplement_adj (u := u) (v := v))

/-- Vertex type for $K_{4,\dots,4,6} + C_6$ (Proof 1 of Theorem `thm:max2mod4` for $n = 4k+2$):
`k - 1` parts of size `4` together with one part of size `6`. -/
abbrev Multipartite46Vertex (k : ℕ) : Type := Fin (k - 1) × Fin 4 ⊕ Fin 6

/-- The graph $K_{4,\dots,4,6} + C_6$ on `4 * (k - 1) + 6` vertices: all edges between distinct
parts together with a `6`-cycle on the size-`6` part. -/
def multipartite4And6Cycle (k : ℕ) : SimpleGraph (Multipartite46Vertex k) where
  Adj u v :=
    match u, v with
    | Sum.inl (i, _), Sum.inl (j, _) => i ≠ j
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr a, Sum.inr b => (cycleGraph 6).Adj a b
  symm := ⟨fun u v h ↦ by
    rcases u with ⟨i, a⟩ | a <;> rcases v with ⟨j, b⟩ | b
    · exact h.symm
    · exact trivial
    · exact trivial
    · exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases u with ⟨i, a⟩ | a
    · exact h rfl
    · exact (cycleGraph 6).loopless.irrefl a h⟩

@[simp, grind =]
theorem multipartite4And6Cycle_adj_inl_inl {k : ℕ} {i j : Fin (k - 1)} {a b : Fin 4} :
    (multipartite4And6Cycle k).Adj (.inl (i, a)) (.inl (j, b)) ↔ i ≠ j := Iff.rfl

@[simp, grind =]
theorem multipartite4And6Cycle_adj_inl_inr {k : ℕ} {p : Fin (k - 1) × Fin 4} {b : Fin 6} :
    (multipartite4And6Cycle k).Adj (.inl p) (.inr b) ↔ True := Iff.rfl

@[simp, grind =]
theorem multipartite4And6Cycle_adj_inr_inl {k : ℕ} {a : Fin 6} {q : Fin (k - 1) × Fin 4} :
    (multipartite4And6Cycle k).Adj (.inr a) (.inl q) ↔ True := Iff.rfl

@[simp, grind =]
theorem multipartite4And6Cycle_adj_inr_inr {k : ℕ} {a b : Fin 6} :
    (multipartite4And6Cycle k).Adj (.inr a) (.inr b) ↔ (cycleGraph 6).Adj a b := Iff.rfl

instance instDecidableRelMultipartite4And6CycleAdj (k : ℕ) :
    DecidableRel (multipartite4And6Cycle k).Adj
  | .inl _, .inl _ => decidable_of_iff' _ multipartite4And6Cycle_adj_inl_inl
  | .inl _, .inr _ => decidable_of_iff' _ multipartite4And6Cycle_adj_inl_inr
  | .inr _, .inl _ => decidable_of_iff' _ multipartite4And6Cycle_adj_inr_inl
  | .inr a, .inr b => decidable_of_iff' _ (multipartite4And6Cycle_adj_inr_inr (a := a) (b := b))

/-- Figure `fig:doubly_8` (a) (`ind2_8c.tex`): 4-regular doubly Eulerian graph of order 8. -/
def doublyOrder8_a : SimpleGraph (Fin 8) :=
  graphFromPairs 8 [(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(1,7),(2,4),(2,5),(2,6),(2,7),
    (3,5),(3,6),(3,7),(4,7)]

/-- Figure `fig:doubly_8` (b) (`ind2_8d.tex`): 4-regular doubly Eulerian graph of order 8. -/
def doublyOrder8_b : SimpleGraph (Fin 8) :=
  graphFromPairs 8 [(0,3),(0,4),(0,5),(0,6),(1,3),(1,5),(1,6),(1,7),(2,4),(2,5),(2,6),(2,7),
    (3,4),(3,6),(4,7),(5,7)]

/-- Figure `fig:doubly_8` (c) (`ind2_8e.tex`): 4-regular doubly Eulerian graph of order 8. -/
def doublyOrder8_c : SimpleGraph (Fin 8) :=
  graphFromPairs 8 [(0,3),(0,4),(0,5),(0,7),(1,3),(1,5),(1,6),(1,7),(2,4),(2,5),(2,6),(2,7),
    (3,4),(3,6),(4,6),(5,7)]

/-- Figure `fig:doubly_8` (d) (`ind2_8f.tex`): 4-regular doubly Eulerian graph of order 8. -/
def doublyOrder8_d : SimpleGraph (Fin 8) :=
  graphFromPairs 8 [(0,2),(0,4),(0,5),(0,6),(1,3),(1,4),(1,6),(1,7),(2,4),(2,5),(2,7),(3,5),
    (3,6),(3,7),(4,6),(5,7)]

/-- Figure `fig:doubly_8` (e) (`ind3_8.tex`, isomorphic to $K_{4,4}$): 4-regular order-8 graph
with avoidance index 3. -/
def doublyOrder8_e : SimpleGraph (Fin 8) :=
  graphFromPairs 8 [(0,2),(0,4),(0,1),(0,7),(1,3),(1,5),(1,6),(2,3),(2,5),(2,6),(3,4),(3,7),
    (4,5),(4,6),(5,7),(6,7)]

/-- Figure `fig:notdoubly_8` (`ind1_8.tex`): complement of the cube $Q_3$, the unique 4-regular
graph of order 8 that is not doubly Eulerian. -/
def complementCube : SimpleGraph (Fin 8) :=
  graphFromPairs 8 [(0,3),(0,5),(0,6),(0,7),(1,2),(1,4),(1,6),(1,7),(2,4),(2,5),(2,7),(3,4),
    (3,5),(3,6),(4,7),(5,6)]

end MaximalFamilies

/-! ### Section 4: Edge-excess graphs, $\Gamma(a,b,c,d)$, and small witnesses -/

section MinimalFamilies

/-- Figure `fig:xs12` (a) (`xs1.tex`): order-8 Eulerian graph of edge excess `1` (two cycles
sharing one valency-4 vertex). -/
def excessOneExample : SimpleGraph (Fin 8) :=
  graphFromPairs 8 [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(5,6),(6,7),(0,7)]

/-- Figure `fig:xs12` (b) (`xs2.tex`): order-10 Eulerian graph of edge excess `2` with one
valency-6 vertex and nine valency-2 vertices. -/
def excessTwoSingleHexExample : SimpleGraph (Fin 10) :=
  graphFromPairs 10 [(0,1),(1,2),(2,5),(5,0),(1,8),(8,6),(6,7),(7,1),(1,9),(9,4),(4,3),(3,1)]

/-- Canonical vertex type of $\Gamma(a,b,c,d)$: degree-4 hubs `u` and `v`, together with internal
degree-2 vertices along paths `A`, `B`, `C`, `D` indexed from `u` to `v`. -/
inductive GammaVertex (a b c d : ℕ) : Type
  | u
  | v
  | onA (i : Fin a)
  | onB (i : Fin b)
  | onC (i : Fin c)
  | onD (i : Fin d)
  deriving DecidableEq

instance instFintypeGammaVertex (a b c d : ℕ) : Fintype (GammaVertex a b c d) where
  elems :=
    ({GammaVertex.u, GammaVertex.v} : Finset _) ∪
      (Finset.univ.map ⟨GammaVertex.onA, fun _ _ h ↦ by cases h; rfl⟩) ∪
      (Finset.univ.map ⟨GammaVertex.onB, fun _ _ h ↦ by cases h; rfl⟩) ∪
      (Finset.univ.map ⟨GammaVertex.onC, fun _ _ h ↦ by cases h; rfl⟩) ∪
      (Finset.univ.map ⟨GammaVertex.onD, fun _ _ h ↦ by cases h; rfl⟩)
  complete x := by
    cases x with
    | u => simp
    | v => simp
    | onA i =>
      simp only [Finset.mem_union, Finset.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, Finset.mem_univ _, rfl⟩)))
    | onB i =>
      simp only [Finset.mem_union, Finset.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨i, Finset.mem_univ _, rfl⟩))
    | onC i =>
      simp only [Finset.mem_union, Finset.mem_map]
      exact Or.inl (Or.inr ⟨i, Finset.mem_univ _, rfl⟩)
    | onD i =>
      simp only [Finset.mem_union, Finset.mem_map]
      exact Or.inr ⟨i, Finset.mem_univ _, rfl⟩

/-- Raw adjacency relation for $\Gamma(a, b, c, d)$ on `GammaVertex a b c d`. -/
def gammaAdjAux {a b c d : ℕ} : GammaVertex a b c d → GammaVertex a b c d → Prop
  | .u, .v => a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0
  | .v, .u => a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0
  | .u, .onA i => i.val = 0
  | .onA i, .u => i.val = 0
  | .v, .onA i => i.val + 1 = a
  | .onA i, .v => i.val + 1 = a
  | .onA i, .onA j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .u, .onB i => i.val = 0
  | .onB i, .u => i.val = 0
  | .v, .onB i => i.val + 1 = b
  | .onB i, .v => i.val + 1 = b
  | .onB i, .onB j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .u, .onC i => i.val = 0
  | .onC i, .u => i.val = 0
  | .v, .onC i => i.val + 1 = c
  | .onC i, .v => i.val + 1 = c
  | .onC i, .onC j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .u, .onD i => i.val = 0
  | .onD i, .u => i.val = 0
  | .v, .onD i => i.val + 1 = d
  | .onD i, .v => i.val + 1 = d
  | .onD i, .onD j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | _, _ => False

/-- The graph $\Gamma(a, b, c, d)$ from Section 4 (`sec:minimal`), consisting of two valency-4
vertices `u` and `v` joined by four internally disjoint paths `A`, `B`, `C`, `D` having
`a, b, c, d` valency-2 vertices respectively. -/
def gammaGraph (a b c d : ℕ) : SimpleGraph (GammaVertex a b c d) where
  Adj := gammaAdjAux
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp only [gammaAdjAux] at h ⊢ <;> tauto⟩
  loopless := ⟨fun x h ↦ by
    cases x <;> simp only [gammaAdjAux] at h
    all_goals omega⟩

instance instDecidableRelGammaGraphAdj (a b c d : ℕ) : DecidableRel (gammaGraph a b c d).Adj :=
  fun x y ↦ by
    change Decidable (gammaAdjAux x y)
    cases x <;> cases y <;> simp only [gammaAdjAux] <;> infer_instance

@[simp]
theorem gammaGraph_adj_u_v {a b c d : ℕ} :
    (gammaGraph a b c d).Adj .u .v ↔ a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := Iff.rfl

@[simp]
theorem gammaGraph_adj_u_onA {a b c d : ℕ} {i : Fin a} :
    (gammaGraph a b c d).Adj .u (.onA i) ↔ i.val = 0 := Iff.rfl

@[simp]
theorem gammaGraph_adj_v_onA {a b c d : ℕ} {i : Fin a} :
    (gammaGraph a b c d).Adj .v (.onA i) ↔ i.val + 1 = a := Iff.rfl

@[simp]
theorem gammaGraph_adj_onA_onA {a b c d : ℕ} {i j : Fin a} :
    (gammaGraph a b c d).Adj (.onA i) (.onA j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
  Iff.rfl

/-- Figure `fig:minimal_8` (a) (`ind2_8a.tex`, isomorphic to $\Gamma(0,2,2,2)$): order-8 non-regular
graph with avoidance index 2 and edge excess 2. -/
def minimalOrder8_a : SimpleGraph (Fin 8) :=
  graphFromPairs 8 [(0,3),(0,6),(1,4),(1,6),(2,5),(2,6),(3,7),(4,7),(5,7),(6,7)]

/-- Figure `fig:minimal_8` (b) (`ind2_8b.tex`): order-8 non-regular graph with avoidance index 2
and edge excess 4. -/
def minimalOrder8_b : SimpleGraph (Fin 8) :=
  graphFromPairs 8 [(0,4),(0,5),(0,6),(0,7),(1,4),(1,5),(1,6),(1,7),(2,6),(2,7),(3,6),(3,7)]

/-- Figure `fig:n9e12` (a) (`ind2_9_12a.tex`): order-9 bipartite doubly Eulerian graph with edge
excess 3. -/
def order9Excess3_a : SimpleGraph (Fin 9) :=
  graphFromPairs 9 [(0,6),(0,7),(1,6),(1,7),(2,6),(2,8),(3,6),(3,8),(4,7),(4,8),(5,7),(5,8)]

/-- Figure `fig:n9e12` (b) (`ind2_9_12b.tex`): second order-9 bipartite doubly Eulerian graph with
edge excess 3. -/
def order9Excess3_b : SimpleGraph (Fin 9) :=
  graphFromPairs 9 [(0,4),(0,6),(1,5),(1,7),(2,6),(2,7),(3,6),(3,7),(4,8),(5,8),(6,8),(7,8)]

end MinimalFamilies

/-! ### Section 5: Saturation, cut-vertex 4-regular graphs, $\Lambda(a,b,c)$, and doubling -/

section IndexFamilies

/-- Figure `fig:n12ind4` (`n12ind4.tex`): order-12 4-regular bipartite saturated non-Cayley graph
($K_{6,6}$ minus an 8-cycle and a 4-cycle). -/
def k66MinusC8C4 : SimpleGraph (Fin 12) :=
  graphFromPairs 12 [(0,6),(0,7),(0,8),(0,9),(1,6),(1,7),(1,8),(1,9),
    (2,6),(2,8),(2,10),(2,11),(3,6),(3,9),(3,10),(3,11),
    (4,7),(4,8),(4,10),(4,11),(5,7),(5,9),(5,10),(5,11)]

/-- Figure `fig:n12ind1` (`n12ind1.tex`): unique 4-regular graph of order 12 that is not doubly
Eulerian. -/
def order12FourRegInd1 : SimpleGraph (Fin 12) :=
  graphFromPairs 12 [(0,3),(0,6),(0,8),(0,9),(1,4),(1,7),(1,10),(1,11),
    (2,5),(2,7),(2,10),(2,11),(3,6),(3,8),(3,9),(4,7),(4,10),(4,11),
    (5,8),(5,9),(5,10),(6,8),(6,9),(7,11)]

/-- The graph $\Lambda(a, b, c)$ of order $n = a + b + c + 3$ from Section 6 (`fig:Lambda457`): an
$n$-cycle together with a triangle on three vertices separated along the cycle by $a$, $b$, and $c$
degree-2 vertices. -/
def lambdaGraph (a b c : ℕ) : SimpleGraph (Fin (a + b + c + 3)) :=
  let n := a + b + c + 3
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨a + 1, by omega⟩
  let w : Fin n := ⟨a + b + 2, by omega⟩
  cycleGraph n ⊔ SimpleGraph.fromEdgeSet {s(u, v), s(v, w), s(w, u)}

theorem lambdaGraph_def (a b c : ℕ) :
    lambdaGraph a b c =
      let n := a + b + c + 3
      cycleGraph n ⊔ SimpleGraph.fromEdgeSet
        {s((⟨0, by omega⟩ : Fin n), (⟨a + 1, by omega⟩ : Fin n)),
         s((⟨a + 1, by omega⟩ : Fin n), (⟨a + b + 2, by omega⟩ : Fin n)),
         s((⟨a + b + 2, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n))} :=
  rfl

/-- The doubling construction `doubledCirculantGraph s` of an Eulerian circulant `circulantGraph s`
on vertex set `Fin 2 × G` (Theorem `thm:gendoub`): `0` is the original copy with edges `(0, i) ~
(0, i + t)` for `t ∈ s`, while cross and primed edges `(0, i) ~ (1, i + t)` and `(1, i) ~ (1, i +
t)` realize `H'`. -/
def doubledCirculantGraph {G : Type*} (s : Set G) [AddGroup G] :
    SimpleGraph (Fin 2 × G) where
  Adj u v :=
    u ≠ v ∧ (v.2 - u.2 ∈ s ∨ u.2 - v.2 ∈ s)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem doubledCirculantGraph_adj {G : Type*} [AddGroup G] {s : Set G} {u v : Fin 2 × G} :
    (doubledCirculantGraph s).Adj u v ↔
      u ≠ v ∧ (v.2 - u.2 ∈ s ∨ u.2 - v.2 ∈ s) :=
  Iff.rfl

instance instDecidableRelDoubledCirculantGraphAdj {G : Type*} [DecidableEq G] [AddGroup G]
    (s : Set G) [DecidablePred (· ∈ s)] : DecidableRel (doubledCirculantGraph s).Adj :=
  fun _ _ ↦ decidable_of_iff' _ doubledCirculantGraph_adj

/-- The spanning subgraph `H'` of `doubledCirculantGraph s` consisting solely of cross edges
`(0, i) ~ (1, j)` and primed edges `(1, i) ~ (1, j)` (i.e. removing the `(0, ·) ~ (0, ·)` copy
of `G`). -/
def doubledCirculantCrossSubgraph {G : Type*} (s : Set G) [AddGroup G] :
    SimpleGraph (Fin 2 × G) where
  Adj u v :=
    u ≠ v ∧ (u.1 = 1 ∨ v.1 = 1) ∧ (v.2 - u.2 ∈ s ∨ u.2 - v.2 ∈ s)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem doubledCirculantCrossSubgraph_adj {G : Type*} [AddGroup G] {s : Set G}
    {u v : Fin 2 × G} :
    (doubledCirculantCrossSubgraph s).Adj u v ↔
      u ≠ v ∧ (u.1 = 1 ∨ v.1 = 1) ∧ (v.2 - u.2 ∈ s ∨ u.2 - v.2 ∈ s) :=
  Iff.rfl

instance instDecidableRelDoubledCirculantCrossSubgraphAdj {G : Type*} [DecidableEq G]
    [AddGroup G] (s : Set G) [DecidablePred (· ∈ s)] :
    DecidableRel (doubledCirculantCrossSubgraph s).Adj :=
  fun _ _ ↦ decidable_of_iff' _ doubledCirculantCrossSubgraph_adj

end IndexFamilies

end Papers.arxiv_2304_11021
