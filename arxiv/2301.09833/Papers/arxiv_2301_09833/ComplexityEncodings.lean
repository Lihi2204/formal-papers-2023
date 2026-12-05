module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moshe Y. Vardi, Zhiwei Zhang, "Solving
   Quantum-Inspired Perfect Matching Problems via Tutte's Theorem-Based Hybrid Boolean
   Constraints", arXiv:2301.09833 (v2), https://arxiv.org/abs/2301.09833v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2301_09833.Defs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: Finite Bicolored Multigraph Carriers and Bit-Tensor Encodings

Defines the finite-alphabet representations and Boolean tensor/coloring encodings underlying the
$\mathrm{coNP}$ upper bound (Proposition 2, `mainPaper.tex:243-250`) of Vardi and Zhang (2023),
`arXiv:2301.09833v2`, under standard Lean axioms:

- **Finite bicolored multigraphs (`FinBicoloredGraph`, `FinTwoColoredGraph`)**: finite-vertex
  loopless multigraph carriers equipped with `toBicoloredGraph` and an exact adjacency-matrix
  characterization `inducedColorGraph_adj_iff`.
- **Finite-alphabet encodings**: `encodeFinBicoloredGraph`, `encodeFinTwoColoredGraph`, and
  `encodeColoring`, with exact lengths (`length_encodeFinBicoloredGraph`, `length_encodeColoring`),
  entry lookups (`edgeMatrix_getD`, `encodeColoring_getD`), injectivity
  (`encodeFinBicoloredGraph_injective`), and polynomial-time projection/slice decoding
  (`finBicoloredGraph_unpack_polyTime`, `vcSlice_eq_encodeColoring`).

## Source correspondence

- `mainPaper.tex`:
  - Section 3 (`mainPaper.tex:175-186, 243-250`): `FinBicoloredGraph`, `FinTwoColoredGraph`,
    `encodeFinBicoloredGraph`, `encodeFinTwoColoredGraph`, `encodeColoring`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2301_09833

open Computability
open scoped Graph

/-! ### 1. Finite Bicolored Multigraph Carriers and Bit-Tensor Encodings -/

/-- A finite loopless bicolored multigraph with `numVertices` vertices (`Fin numVertices`),
`numColors` colors (`Fin numColors`), and at most one edge for each colored endpoint pair
`{(u, a), (v, b)}`, specified by the symmetric Boolean tensor `adjColor`. -/
@[ext]
structure FinBicoloredGraph where
  /-- Number of vertices `|V|`. -/
  numVertices : ℕ
  /-- Number of endpoint colors `d`. -/
  numColors : ℕ
  /-- Adjacency indicator for colored endpoint pairs `((u, a), (v, b))`. -/
  adjColor : Fin numVertices → Fin numColors → Fin numVertices → Fin numColors → Bool
  /-- No self-loops exist on any vertex `u`. -/
  loopless : ∀ u a b, adjColor u a u b = false
  /-- Undirected symmetry of colored edges. -/
  symm : ∀ u a v b, adjColor u a v b = adjColor v b u a

/-- Underlying `Sym2` edge set of a `FinBicoloredGraph`. -/
def FinBicoloredGraph.edgeSet (G : FinBicoloredGraph) :
    Set (Sym2 (Fin G.numVertices × Fin G.numColors)) :=
  { e | ∃ (u v : Fin G.numVertices) (a b : Fin G.numColors),
      G.adjColor u a v b = true ∧ e = s((u, a), (v, b)) }

lemma FinBicoloredGraph.edgeSet_def (G : FinBicoloredGraph) :
    G.edgeSet = { e | ∃ (u v : Fin G.numVertices) (a b : Fin G.numColors),
      G.adjColor u a v b = true ∧ e = s((u, a), (v, b)) } := by rfl

/-- Looplessness of `FinBicoloredGraph.edgeSet`. -/
theorem FinBicoloredGraph.edgeSet_loopless (G : FinBicoloredGraph) :
    ∀ p q : Fin G.numVertices × Fin G.numColors, s(p, q) ∈ G.edgeSet → p.1 ≠ q.1 := by
  rintro ⟨u, a⟩ ⟨v, b⟩ ⟨x, y, cx, cy, hadj, heq⟩ huv
  dsimp only at huv
  subst huv
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hx : x = u := (congrArg Prod.fst h1).symm
    have hy : y = u := (congrArg Prod.fst h2).symm
    subst hx; subst hy
    rw [G.loopless] at hadj; cases hadj
  · have hx : x = u := (congrArg Prod.fst h2).symm
    have hy : y = u := (congrArg Prod.fst h1).symm
    subst hx; subst hy
    rw [G.loopless] at hadj; cases hadj

/-- Canonical `BicoloredGraph` associated with `G : FinBicoloredGraph`. -/
noncomputable def FinBicoloredGraph.toBicoloredGraph (G : FinBicoloredGraph) :
    BicoloredGraph (Fin G.numVertices)
      (Sym2 (Fin G.numVertices × Fin G.numColors)) G.numColors :=
  BicoloredGraph.ofSym2Edges (Fin G.numVertices) G.numColors G.edgeSet G.edgeSet_loopless

lemma FinBicoloredGraph.toBicoloredGraph_def (G : FinBicoloredGraph) :
    G.toBicoloredGraph = BicoloredGraph.ofSym2Edges (Fin G.numVertices) G.numColors G.edgeSet
      G.edgeSet_loopless := by rfl

/-- Characterization of adjacency in the induced graph `(G.toBicoloredGraph).inducedColorGraph c`
in terms of `G.adjColor`. -/
theorem FinBicoloredGraph.inducedColorGraph_adj_iff (G : FinBicoloredGraph)
    (c : Fin G.numVertices → Fin G.numColors) (u v : Fin G.numVertices) :
    ((G.toBicoloredGraph).inducedColorGraph c).toGraph.Adj u v ↔
      G.adjColor u (c u) v (c v) = true := by
  constructor
  · rintro ⟨e, he⟩
    rw [BicoloredGraph.inducedColorGraph_isLink_iff, FinBicoloredGraph.toBicoloredGraph_def,
      BicoloredGraph.ofSym2Edges_isLink] at he
    obtain ⟨⟨heE, a, b, heab⟩, hcu, hcv⟩ := he
    have hl : G.toBicoloredGraph.toGraph.IsLink e u v := by
      rw [FinBicoloredGraph.toBicoloredGraph_def, BicoloredGraph.ofSym2Edges_isLink]
      exact ⟨heE, a, b, heab⟩
    have huv : u ≠ v := fun h ↦ (G.toBicoloredGraph).loopless.not_isLoopAt e u (h ▸ hl)
    have ha : a = c u := by
      have h1 : G.toBicoloredGraph.endpointColor e u = a := by
        rw [FinBicoloredGraph.toBicoloredGraph_def, BicoloredGraph.ofSym2Edges_endpointColor, heab,
          sym2EndpointColor_mk_left huv]
      exact h1.symm.trans hcu
    have hb : b = c v := by
      have h1 : G.toBicoloredGraph.endpointColor e v = b := by
        rw [FinBicoloredGraph.toBicoloredGraph_def, BicoloredGraph.ofSym2Edges_endpointColor, heab,
          sym2EndpointColor_mk_right huv]
      exact h1.symm.trans hcv
    obtain ⟨x, y, cx, cy, hadj, hexy⟩ := heE
    have hsym : s((x, cx), (y, cy)) = s((u, c u), (v, c v)) := hexy.symm.trans (ha ▸ hb ▸ heab)
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1; cases h2; exact hadj
    · cases h1; cases h2; rw [G.symm]; exact hadj
  · intro hadj
    have huv : u ≠ v := by
      intro rfl
      rw [G.loopless] at hadj; cases hadj
    refine ⟨s((u, c u), (v, c v)), (G.toBicoloredGraph.inducedColorGraph_isLink_iff c).mpr ?_⟩
    rw [FinBicoloredGraph.toBicoloredGraph_def, BicoloredGraph.ofSym2Edges_isLink,
      BicoloredGraph.ofSym2Edges_endpointColor, BicoloredGraph.ofSym2Edges_endpointColor]
    exact ⟨⟨⟨u, v, c u, c v, hadj, rfl⟩, c u, c v, rfl⟩,
      sym2EndpointColor_mk_left huv _ _, sym2EndpointColor_mk_right huv _ _⟩

/-- Two-colored specialization (`d = 2`) of `FinBicoloredGraph` for `Dicke` and `W` problems. -/
@[ext]
structure FinTwoColoredGraph where
  /-- Number of vertices `|V|`. -/
  numVertices : ℕ
  /-- Adjacency indicator for red/blue endpoint pairs. -/
  adjColor : Fin numVertices → Fin 2 → Fin numVertices → Fin 2 → Bool
  /-- No self-loops exist on any vertex `u`. -/
  loopless : ∀ u a b, adjColor u a u b = false
  /-- Undirected symmetry of colored edges. -/
  symm : ∀ u a v b, adjColor u a v b = adjColor v b u a

/-- Canonical embedding of `FinTwoColoredGraph` into `FinBicoloredGraph` with `numColors = 2`. -/
@[expose] def FinTwoColoredGraph.toFinBicoloredGraph
    (G : FinTwoColoredGraph) : FinBicoloredGraph where
  numVertices := G.numVertices
  numColors := 2
  adjColor := G.adjColor
  loopless := G.loopless
  symm := G.symm

lemma FinTwoColoredGraph.toFinBicoloredGraph_def (G : FinTwoColoredGraph) :
    G.toFinBicoloredGraph =
      ⟨G.numVertices, 2, G.adjColor, G.loopless, G.symm⟩ := by rfl

/-- Canonical `BicoloredGraph (Fin G.numVertices) _ 2` associated with `G : FinTwoColoredGraph`. -/
noncomputable def FinTwoColoredGraph.toBicoloredGraph (G : FinTwoColoredGraph) :
    BicoloredGraph (Fin G.numVertices) (Sym2 (Fin G.numVertices × Fin 2)) 2 :=
  G.toFinBicoloredGraph.toBicoloredGraph

lemma FinTwoColoredGraph.toBicoloredGraph_def (G : FinTwoColoredGraph) :
    G.toBicoloredGraph = G.toFinBicoloredGraph.toBicoloredGraph := by rfl

/-- Flattened row-major Boolean adjacency tensor of length `(n * d) * (n * d)`. -/
def FinBicoloredGraph.edgeMatrix (G : FinBicoloredGraph) : List Bool :=
  (List.finRange G.numVertices).flatMap fun u ↦
    (List.finRange G.numColors).flatMap fun a ↦
      (List.finRange G.numVertices).flatMap fun v ↦
        (List.finRange G.numColors).map fun b ↦
          G.adjColor u a v b

lemma FinBicoloredGraph.edgeMatrix_def (G : FinBicoloredGraph) :
    G.edgeMatrix =
      (List.finRange G.numVertices).flatMap fun u ↦
        (List.finRange G.numColors).flatMap fun a ↦
          (List.finRange G.numVertices).flatMap fun v ↦
            (List.finRange G.numColors).map fun b ↦
              G.adjColor u a v b := by rfl

/-- Finite-alphabet encoding of `FinBicoloredGraph` pairing unary `numVertices`, unary
`numColors`, and the flattened `edgeMatrix` bit-vector. -/
def encodeFinBicoloredGraph (G : FinBicoloredGraph) : List ((Unit ⊕ Unit) ⊕ Bool) :=
  encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
    ((G.numVertices, G.numColors), G.edgeMatrix)

lemma encodeFinBicoloredGraph_def (G : FinBicoloredGraph) :
    encodeFinBicoloredGraph G =
      encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
        ((G.numVertices, G.numColors), G.edgeMatrix) := by rfl

/-- Finite-alphabet encoding of `FinTwoColoredGraph` inherited from `encodeFinBicoloredGraph`. -/
def encodeFinTwoColoredGraph (G : FinTwoColoredGraph) : List ((Unit ⊕ Unit) ⊕ Bool) :=
  encodeFinBicoloredGraph G.toFinBicoloredGraph

lemma encodeFinTwoColoredGraph_def (G : FinTwoColoredGraph) :
    encodeFinTwoColoredGraph G = encodeFinBicoloredGraph G.toFinBicoloredGraph := by rfl

/-- Polynomial-time unpacking from `encodeFinBicoloredGraph` to the underlying product encoding of
`((G.numVertices, G.numColors), G.edgeMatrix)`. -/
theorem finBicoloredGraph_unpack_polyTime :
    ComputableInPolyTime encodeFinBicoloredGraph
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (fun G ↦ ((G.numVertices, G.numColors), G.edgeMatrix)) :=
  (computableInPolyTime_id
    (id : List ((Unit ⊕ Unit) ⊕ Bool) → List ((Unit ⊕ Unit) ⊕ Bool))).reencode
    fun G ↦ by rw [encodeFinBicoloredGraph_def]; rfl

/-- Polynomial-time coercion from `FinTwoColoredGraph` to `FinBicoloredGraph`. -/
theorem finTwoColoredGraph_toFinBicoloredGraph_polyTime :
    ComputableInPolyTime encodeFinTwoColoredGraph encodeFinBicoloredGraph
      FinTwoColoredGraph.toFinBicoloredGraph :=
  (computableInPolyTime_id
    (id : List ((Unit ⊕ Unit) ⊕ Bool) → List ((Unit ⊕ Unit) ⊕ Bool))).reencode
    fun G ↦ by rw [encodeFinTwoColoredGraph_def]; rfl

/-- Bitstring encoding `vc_v^i` of length `n * d` for a vertex coloring `c : Fin n → Fin d`. -/
def encodeColoring (n d : ℕ) (c : Fin n → Fin d) : List Bool :=
  (List.finRange n).flatMap fun v ↦
    (List.finRange d).map fun i ↦ decide (c v = i)

lemma encodeColoring_def (n d : ℕ) (c : Fin n → Fin d) :
    encodeColoring n d c =
      (List.finRange n).flatMap fun v ↦ (List.finRange d).map fun i ↦ decide (c v = i) := by rfl

/-! ### 2. Indexing, Length, Injectivity, and Slice-Decoding Helpers -/

theorem length_flatMap_const {α β : Type*} (L : List α) (f : α → List β) (m : ℕ)
    (hf : ∀ a, (f a).length = m) : (L.flatMap f).length = L.length * m := by
  induction L with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, hf a, ih, Nat.add_one_mul]; omega

theorem getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

theorem length_edgeMatrix (G : FinBicoloredGraph) :
    G.edgeMatrix.length = (G.numVertices * G.numColors) * (G.numVertices * G.numColors) := by
  let n := G.numVertices
  let d := G.numColors
  have h1 : ∀ u a v, ((List.finRange d).map fun b ↦ G.adjColor u a v b).length = d :=
    fun _ _ _ ↦ by simp [d]
  have h2 : ∀ u a, ((List.finRange n).flatMap fun v ↦
      (List.finRange d).map fun b ↦ G.adjColor u a v b).length = n * d :=
    fun u a ↦ by rw [length_flatMap_const _ _ d (h1 u a), List.length_finRange]
  have h3 : ∀ u, ((List.finRange d).flatMap fun a ↦ (List.finRange n).flatMap fun v ↦
      (List.finRange d).map fun b ↦ G.adjColor u a v b).length = d * (n * d) :=
    fun u ↦ by rw [length_flatMap_const _ _ (n * d) (h2 u), List.length_finRange]
  rw [FinBicoloredGraph.edgeMatrix_def, length_flatMap_const _ _ (d * (n * d)) h3,
    List.length_finRange]
  ring

theorem length_encodeFinBicoloredGraph (G : FinBicoloredGraph) :
    (encodeFinBicoloredGraph G).length =
      G.numVertices + G.numColors +
        (G.numVertices * G.numColors) * (G.numVertices * G.numColors) := by
  simp [encodeFinBicoloredGraph_def, length_unaryUnit, length_edgeMatrix, add_assoc]

theorem edgeMatrix_getD (G : FinBicoloredGraph)
    (u : Fin G.numVertices) (a : Fin G.numColors)
    (v : Fin G.numVertices) (b : Fin G.numColors) :
    G.edgeMatrix.getD
      (((u.1 * G.numColors + a.1) * G.numVertices + v.1) * G.numColors + b.1) false =
      G.adjColor u a v b := by
  let n := G.numVertices
  let d := G.numColors
  have h1 : ∀ u a v, ((List.finRange d).map fun b ↦ G.adjColor u a v b).length = d :=
    fun _ _ _ ↦ by simp [d]
  have h2 : ∀ u a, ((List.finRange n).flatMap fun v ↦
      (List.finRange d).map fun b ↦ G.adjColor u a v b).length = n * d :=
    fun u a ↦ by rw [length_flatMap_const _ _ d (h1 u a), List.length_finRange]
  have h3 : ∀ u, ((List.finRange d).flatMap fun a ↦ (List.finRange n).flatMap fun v ↦
      (List.finRange d).map fun b ↦ G.adjColor u a v b).length = d * (n * d) :=
    fun u ↦ by rw [length_flatMap_const _ _ (n * d) (h2 u), List.length_finRange]
  have hvb : v.1 * d + b.1 < n * d := by
    have hv := v.2; have hb := b.2
    have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hv)
    nlinarith
  have havb : a.1 * (n * d) + (v.1 * d + b.1) < d * (n * d) := by
    have ha := a.2
    have := Nat.mul_le_mul_right (n * d) (Nat.succ_le_of_lt ha)
    nlinarith
  have hidx : (((u.1 * d + a.1) * n + v.1) * d + b.1) =
      u.1 * (d * (n * d)) + (a.1 * (n * d) + (v.1 * d + b.1)) := by ring
  rw [List.getD_eq_getElem?_getD, hidx, FinBicoloredGraph.edgeMatrix_def,
    getElem?_flatMap_const h3 _ u.1 _ havb]
  have hu : u.1 < (List.finRange n).length := by simp [n]
  have ha : a.1 < (List.finRange d).length := by simp [d]
  have hv : v.1 < (List.finRange n).length := by simp [n]
  have hb : b.1 < (List.finRange d).length := by simp [d]
  rw [List.getElem?_eq_getElem hu, List.getElem_finRange]
  dsimp only [Option.bind_some]
  rw [getElem?_flatMap_const (h2 _) _ a.1 _ hvb]
  rw [List.getElem?_eq_getElem ha, List.getElem_finRange]
  dsimp only [Option.bind_some]
  rw [getElem?_flatMap_const (h1 _ _) _ v.1 b.1 b.2]
  rw [List.getElem?_eq_getElem hv, List.getElem_finRange]
  dsimp only [Option.bind_some]
  rw [List.getElem?_map, List.getElem?_eq_getElem hb, List.getElem_finRange]
  rfl

theorem encodeFinBicoloredGraph_injective : Function.Injective encodeFinBicoloredGraph := by
  intro G₁ G₂ h
  have hn : G₁.numVertices = G₂.numVertices := by
    have hflt := congrArg (fun L : List ((Unit ⊕ Unit) ⊕ Bool) ↦
      (L.filterMap fun | .inl (.inl ()) => some () | _ => none).length) h
    simpa [encodeFinBicoloredGraph_def, encodeProdList_apply, unaryUnit_def,
      List.filterMap_append, List.filterMap_map, Function.comp_def] using hflt
  have hd : G₁.numColors = G₂.numColors := by
    have hflt := congrArg (fun L : List ((Unit ⊕ Unit) ⊕ Bool) ↦
      (L.filterMap fun | .inl (.inr ()) => some () | _ => none).length) h
    simpa [encodeFinBicoloredGraph_def, encodeProdList_apply, unaryUnit_def,
      List.filterMap_append, List.filterMap_map, Function.comp_def] using hflt
  have hmat : G₁.edgeMatrix = G₂.edgeMatrix := by
    have hflt := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeFinBicoloredGraph_def, encodeProdList_apply,
      List.filterMap_append, List.filterMap_map, Function.comp_def] using hflt
  cases G₁ with
  | mk n₁ d₁ adj₁ hl₁ hs₁ =>
    cases G₂ with
    | mk n₂ d₂ adj₂ hl₂ hs₂ =>
      dsimp only at hn hd hmat
      subst hn; subst hd
      congr 1
      funext u a v b
      have he₁ := edgeMatrix_getD ⟨n₁, d₁, adj₁, hl₁, hs₁⟩ u a v b
      have he₂ := edgeMatrix_getD ⟨n₁, d₁, adj₂, hl₂, hs₂⟩ u a v b
      dsimp only at he₁ he₂
      rw [← he₁, ← he₂, hmat]

@[simp, grind =]
theorem length_encodeColoring (n d : ℕ) (c : Fin n → Fin d) :
    (encodeColoring n d c).length = n * d := by
  rw [encodeColoring_def, length_flatMap_const _ _ d (fun _ ↦ by simp), List.length_finRange]

theorem encodeColoring_getD (n d : ℕ) (c : Fin n → Fin d) (v : Fin n) (i : Fin d) :
    (encodeColoring n d c).getD (v.1 * d + i.1) false = decide (c v = i) := by
  rw [List.getD_eq_getElem?_getD, encodeColoring_def,
    getElem?_flatMap_const (m := d) (fun _ ↦ by simp) _ v.1 i.1 i.2]
  simp [v.2, i.2]

theorem count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext x; simp
  rw [← hlen]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun u _ ↦ by simp [u.2]

theorem odd_exists_mem_of_odd_sum {α : Type*} (s : Finset α) (f : α → ℕ)
    (hodd : Odd (∑ a ∈ s, f a)) : ∃ a ∈ s, Odd (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hodd
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Nat.odd_add] at hodd
    by_cases hfa : Odd (f a)
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · have hsum : Odd (∑ x ∈ s, f x) := by
        rw [← Nat.not_even_iff_odd]
        exact fun hev ↦ hfa (hodd.mpr hev)
      obtain ⟨b, hbs, hfb⟩ := ih hsum
      exact ⟨b, Finset.mem_insert_of_mem hbs, hfb⟩

theorem vcSlice_eq_encodeColoring {n d : ℕ} {w : List Bool}
    (hvalid : ∀ v : Fin n,
      (Finset.univ.filter fun i : Fin d ↦ w.getD (v.1 * d + i.1) false = true).card = 1) :
    ∃ c : Fin n → Fin d,
      (∀ v : Fin n, ∀ i : Fin d, w.getD (v.1 * d + i.1) false = decide (c v = i)) ∧
      ((List.range (n * d)).map fun k ↦ w.getD k false) = encodeColoring n d c := by
  have hc_ex : ∀ v : Fin n, ∃! i₀ : Fin d, w.getD (v.1 * d + i₀.1) false = true := by
    intro v
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (hvalid v)
    refine ⟨i₀, ?_, fun i hi ↦ ?_⟩
    · have hm : i₀ ∈ Finset.univ.filter fun i : Fin d ↦ w.getD (v.1 * d + i.1) false = true := by
        rw [hi₀]; exact Finset.mem_singleton_self i₀
      exact (Finset.mem_filter.mp hm).2
    · have hm : i ∈ ({i₀} : Finset (Fin d)) := by
        rw [← hi₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      exact Finset.mem_singleton.mp hm
  let c : Fin n → Fin d := fun v ↦ (hc_ex v).choose
  have hc_spec : ∀ (v : Fin n) (i : Fin d), w.getD (v.1 * d + i.1) false = decide (c v = i) := by
    intro v i
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    refine ⟨fun hi ↦ ((hc_ex v).choose_spec.2 i hi).symm, ?_⟩
    rintro rfl
    exact (hc_ex v).choose_spec.1
  refine ⟨c, hc_spec, List.ext_getElem (by simp) fun k hk _ ↦ ?_⟩
  simp only [List.length_map, List.length_range] at hk
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by simp [hn0] at hk
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by simp [hd0] at hk
  let v : Fin n := ⟨k / d, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let i : Fin d := ⟨k % d, Nat.mod_lt k hd_pos⟩
  have hk_eq : v.1 * d + i.1 = k := by
    dsimp [v, i]; rw [Nat.mul_comm]; exact Nat.div_add_mod k d
  rw [List.getElem_map, List.getElem_range]
  have hec := encodeColoring_getD n d c v i
  rw [List.getD_eq_getElem?_getD, hk_eq] at hec
  have hk_enc : k < (encodeColoring n d c).length := by simpa using hk
  rw [List.getElem?_eq_getElem hk_enc, Option.getD_some, ← hc_spec v i, hk_eq] at hec
  exact hec.symm

end Papers.arxiv_2301_09833
