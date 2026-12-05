module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I-Cheng Liao, Hsueh-I Lu, "A Simple
   2-Approximation for Maximum-Leaf Spanning Tree", arXiv:2303.03125,
   https://arxiv.org/abs/2303.03125, DOI: https://doi.org/10.1142/S0129054123420029. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03125.Defs
public import Papers.arxiv_2303_03125.LinearTimeOps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sym

/-!
# Graph Input Encoding and Linked-List Invariants for Section 4

This module connects the Word RAM memory operations in `LinearTimeProg.lean` to the graph
structures of `Defs.lean`. It defines the edge-list encoding `GraphInput` / `encodeGraphInput`,
the static singly-linked adjacency invariant (`StaticGraphInv`), and the dynamic doubly-linked
unspanned-neighbor invariant (`DynUInv`), and proves exact functional and `memoryCost`
specifications for `initGraphProg`, `findRootProg`, `unlinkHalfEdgeProg`, `addVertexProg`, and
`expandProg`.

## Main definitions

* `Papers.arxiv_2303_03125.GraphInput`, `encodeGraphInput`: undirected edge-list representation
  of a finite simple graph `G` on `Fin n` as Word RAM input words.
* `Papers.arxiv_2303_03125.IsSList`, `IsDList`: memory-level singly- and doubly-linked list
  predicates over half-edge indices `< 2 * m`.
* `Papers.arxiv_2303_03125.StaticGraphInv`, `DynUInv`: static adjacency and dynamic
  unspanned-neighbor list invariants.

## Main results

* `Papers.arxiv_2303_03125.exists_graphInput`: every finite simple graph on `Fin n` admits a
  `GraphInput` of length `G.edgeSet.ncard`.
* `Papers.arxiv_2303_03125.initGraphProg_spec`, `findRootProg_spec`,
  `unlinkHalfEdgeProg_spec`, `addVertexProg_spec`, `expandProg_spec`: exact functional and
  `memoryCost` specifications for the Section 4 data-structure primitives.
-/

public section

namespace Papers.arxiv_2303_03125

open SimpleGraph Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### 1. Undirected Edge-List Input Encoding -/

/-- Undirected edge-list representation of a finite simple graph `G` on `Fin n`. -/
@[ext]
structure GraphInput {n : ℕ} (G : SimpleGraph (Fin n)) where
  /-- Ordered list of undirected edges `(u, v)` of `G`. -/
  edges : List (Fin n × Fin n)
  /-- No self-loops appear in `edges`. -/
  loopless : ∀ e ∈ edges, e.1 ≠ e.2
  /-- No undirected edge `{u, v}` appears more than once. -/
  nodup_undir : edges.Pairwise fun e₁ e₂ ↦ s(e₁.1, e₁.2) ≠ s(e₂.1, e₂.2)
  /-- `edges` represents `G.Adj` faithfully. -/
  adj_iff : ∀ u v : Fin n, G.Adj u v ↔ (u, v) ∈ edges ∨ (v, u) ∈ edges

/-- Word RAM input word sequence `[n, m, u_0, v_0, ..., u_{m-1}, v_{m-1}]`. -/
@[expose] def encodeGraphInput {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G) : List ℕ :=
  n :: inp.edges.length :: inp.edges.flatMap fun e ↦ [e.1.1, e.2.1]

theorem length_encodeGraphInput {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G) :
    (encodeGraphInput inp).length = 2 + 2 * inp.edges.length := by
  have hflat : ∀ (L : List (Fin n × Fin n)),
      (L.flatMap fun e ↦ [e.1.1, e.2.1]).length = 2 * L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons e L ih => simp [List.flatMap_cons, ih]; omega
  simp [encodeGraphInput, hflat]
  omega

theorem encodeGraphInput_getD_zero {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G) :
    (encodeGraphInput inp).getD 0 0 = n := rfl

theorem encodeGraphInput_getD_one {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G) :
    (encodeGraphInput inp).getD 1 0 = inp.edges.length := rfl

theorem encodeGraphInput_edge_mem {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G)
    {e : ℕ} (he : e < inp.edges.length) :
    (Memory.State.init (encodeGraphInput inp)).mem (edgeUAddr e) = (inp.edges[e]).1.1 ∧
    (Memory.State.init (encodeGraphInput inp)).mem (edgeVAddr e) = (inp.edges[e]).2.1 := by
  have hflat_getD : ∀ (L : List (Fin n × Fin n)) (i : ℕ) (hi : i < L.length),
      (L.flatMap fun p ↦ [p.1.1, p.2.1]).getD (2 * i) 0 = (L[i]).1.1 ∧
      (L.flatMap fun p ↦ [p.1.1, p.2.1]).getD (2 * i + 1) 0 = (L[i]).2.1 := by
    intro L
    induction L with
    | nil => intro i hi; simp at hi
    | cons p L ih =>
      intro i hi
      cases i with
      | zero => simp [List.flatMap_cons]
      | succ i =>
        have h1 : 2 * (i + 1) = (2 * i) + 2 := by omega
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ, h1]
        exact ih i (by simpa using hi)
  have hinit : ∀ a : ℕ, 0 < a →
      (Memory.State.init (encodeGraphInput inp)).mem a =
        (encodeGraphInput inp).getD (a - 1) 0 := fun a ha ↦ by
    change (if a = 0 then _ else _) = _
    rw [ite_eq_right (by omega)]
  rw [hinit (edgeUAddr e) (by simp only [edgeAddr_offsets]; omega),
    hinit (edgeVAddr e) (by simp only [edgeAddr_offsets]; omega)]
  have hu : edgeUAddr e - 1 = 2 * e + 2 := by simp only [edgeAddr_offsets]; omega
  have hv : edgeVAddr e - 1 = (2 * e + 1) + 2 := by simp only [edgeAddr_offsets]; omega
  rw [hu, hv]
  exact hflat_getD inp.edges e he

theorem inputFits_encodeGraphInput {n w : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G)
    (hfit : Fits w (20 + 8 * n + 16 * inp.edges.length)) :
    InputFits w (encodeGraphInput inp) := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [length_encodeGraphInput]
    exact hfit.of_le (by omega)
  · simp only [encodeGraphInput, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | ⟨e, _, rfl | rfl⟩
    · exact hfit.of_le (by omega)
    · exact hfit.of_le (by omega)
    · exact hfit.of_le (by have := e.1.2; omega)
    · exact hfit.of_le (by have := e.2.2; omega)

/-- Every finite simple graph `G` on `Fin n` admits an undirected edge-list `GraphInput`. -/
theorem exists_graphInput {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ inp : GraphInput G, inp.edges.length = G.edgeSet.ncard := by
  classical
  let E := G.edgeFinset.toList
  have hE_nodup : E.Nodup := G.edgeFinset.nodup_toList
  have hE_mem : ∀ e : Sym2 (Fin n), e ∈ E ↔ e ∈ G.edgeSet := fun e ↦ by
    simp [E]
  -- Orient each `Sym2` edge by choosing a representative pair `(u, v)`.
  let orient : Sym2 (Fin n) → Fin n × Fin n := fun e ↦
    (Quot.exists_rep e).choose
  have horient_mk : ∀ e : Sym2 (Fin n), s((orient e).1, (orient e).2) = e := fun e ↦
    (Quot.exists_rep e).choose_spec
  let edges := E.map orient
  have hloopless : ∀ p ∈ edges, p.1 ≠ p.2 := by
    rintro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have heG : e ∈ G.edgeSet := (hE_mem e).mp he
    rw [← horient_mk e] at heG
    exact G.ne_of_adj heG
  have hnodup : edges.Pairwise fun e₁ e₂ ↦ s(e₁.1, e₁.2) ≠ s(e₂.1, e₂.2) := by
    rw [List.pairwise_map]
    refine hE_nodup.imp fun {e₁ e₂} hne ↦ ?_
    rwa [horient_mk e₁, horient_mk e₂]
  have hadj : ∀ u v : Fin n, G.Adj u v ↔ (u, v) ∈ edges ∨ (v, u) ∈ edges := by
    intro u v
    constructor
    · intro h
      have hmem : s(u, v) ∈ E := (hE_mem s(u, v)).mpr h
      have hp_mem : orient s(u, v) ∈ edges := List.mem_map_of_mem hmem
      have hsym : s((orient s(u, v)).1, (orient s(u, v)).2) = s(u, v) := horient_mk s(u, v)
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; have heq : orient s(u, v) = (u, v) := Prod.ext h1 h2; rwa [← heq]
      · right; have heq : orient s(u, v) = (v, u) := Prod.ext h1 h2; rwa [← heq]
    · rintro (h | h)
      · obtain ⟨e, he, heq⟩ := List.mem_map.mp h
        have heG : e ∈ G.edgeSet := (hE_mem e).mp he
        rw [← horient_mk e, heq] at heG
        exact heG
      · obtain ⟨e, he, heq⟩ := List.mem_map.mp h
        have heG : e ∈ G.edgeSet := (hE_mem e).mp he
        rw [← horient_mk e, heq] at heG
        exact heG.symm
  refine ⟨⟨edges, hloopless, hnodup, hadj⟩, ?_⟩
  rw [List.length_map, Finset.length_toList, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

theorem length_edges_eq_ncard_edgeSet {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G) :
    inp.edges.length = G.edgeSet.ncard := by
  classical
  let f : Fin inp.edges.length → Sym2 (Fin n) :=
    fun i ↦ s((inp.edges[i]).1, (inp.edges[i]).2)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp inp.nodup_undir i.1 j.1 i.2 j.2 hlt hij
    · exact List.pairwise_iff_getElem.mp inp.nodup_undir j.1 i.1 j.2 i.2 hgt hij.symm
  have hrange : Set.range f = G.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_range, SimpleGraph.mem_edgeSet, f, Sym2.eq_iff]
      rw [inp.adj_iff]
      constructor
      · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · left
          have hmem : inp.edges[i.1] ∈ inp.edges := List.getElem_mem i.2
          have heq : inp.edges[i.1] = (u, v) := Prod.ext h1 h2
          rwa [← heq]
        · right
          have hmem : inp.edges[i.1] ∈ inp.edges := List.getElem_mem i.2
          have heq : inp.edges[i.1] = (v, u) := Prod.ext h1 h2
          rwa [← heq]
      · rintro (h | h)
        · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h
          exact ⟨⟨i, hi⟩, Or.inl ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩⟩
        · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h
          exact ⟨⟨i, hi⟩, Or.inr ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩⟩
  rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ,
    Nat.card_fin]

theorem vertex_le_edges_add_one {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (inp : GraphInput G) : n ≤ inp.edges.length + 1 := by
  classical
  obtain ⟨T, hT_le, hT_tree⟩ := hG.exists_isTree_le
  have hsub : T.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_mono hT_le
  have hle : T.edgeSet.ncard ≤ G.edgeSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hTcard : T.edgeSet.ncard + 1 = n := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    simpa [Fintype.card_fin] using hT_tree.card_edgeFinset
  rw [length_edges_eq_ncard_edgeSet]
  omega

/-! ### 2. Half-Edge Specification Functions -/

/-- Owner vertex of half-edge `h : Fin (2 * inp.edges.length)`. -/
@[expose] def heOwnerSpec {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G)
    (h : Fin (2 * inp.edges.length)) : Fin n :=
  if h.1 % 2 = 0 then (inp.edges[h.1 / 2]'(by omega)).1 else (inp.edges[h.1 / 2]'(by omega)).2

/-- Target vertex of half-edge `h : Fin (2 * inp.edges.length)`. -/
@[expose] def heTargetSpec {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G)
    (h : Fin (2 * inp.edges.length)) : Fin n :=
  if h.1 % 2 = 0 then (inp.edges[h.1 / 2]'(by omega)).2 else (inp.edges[h.1 / 2]'(by omega)).1

/-- Twin half-edge index of `h : Fin (2 * m)`. -/
@[expose] def heTwinSpec {m : ℕ} (h : Fin (2 * m)) : Fin (2 * m) :=
  if hh : h.1 % 2 = 0 then ⟨h.1 + 1, by omega⟩ else ⟨h.1 - 1, by omega⟩

theorem heTwinSpec_invol {m : ℕ} (h : Fin (2 * m)) : heTwinSpec (heTwinSpec h) = h := by
  ext
  unfold heTwinSpec
  by_cases h1 : h.1 % 2 = 0
  · have h2 : (h.1 + 1) % 2 ≠ 0 := by omega
    simp [h1, h2]
  · have h2 : (h.1 - 1) % 2 = 0 := by omega
    simp [h1, h2]
    omega

theorem heOwnerSpec_twin {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G)
    (h : Fin (2 * inp.edges.length)) :
    heOwnerSpec inp (heTwinSpec h) = heTargetSpec inp h := by
  unfold heOwnerSpec heTargetSpec heTwinSpec
  split_ifs with h1 h2 h3 <;> dsimp only at *
  · omega
  · have hd : (h.1 + 1) / 2 = h.1 / 2 := by omega
    simp [hd]
  · have hd : (h.1 - 1) / 2 = h.1 / 2 := by omega
    simp [hd]
  · omega

theorem heTargetSpec_twin {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G)
    (h : Fin (2 * inp.edges.length)) :
    heTargetSpec inp (heTwinSpec h) = heOwnerSpec inp h := by
  rw [← heOwnerSpec_twin, heTwinSpec_invol]

theorem heOwnerSpec_even {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G)
    (e : ℕ) (he : e < inp.edges.length) :
    heOwnerSpec inp ⟨2 * e, by omega⟩ = (inp.edges[e]).1 ∧
    heTargetSpec inp ⟨2 * e, by omega⟩ = (inp.edges[e]).2 ∧
    (heTwinSpec (m := inp.edges.length) ⟨2 * e, by omega⟩).1 = 2 * e + 1 := by
  unfold heOwnerSpec heTargetSpec heTwinSpec
  have hm : (2 * e) % 2 = 0 := by omega
  have hd : (2 * e) / 2 = e := by omega
  simp [hm, hd]

theorem heOwnerSpec_odd {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G)
    (e : ℕ) (he : e < inp.edges.length) :
    heOwnerSpec inp ⟨2 * e + 1, by omega⟩ = (inp.edges[e]).2 ∧
    heTargetSpec inp ⟨2 * e + 1, by omega⟩ = (inp.edges[e]).1 ∧
    (heTwinSpec (m := inp.edges.length) ⟨2 * e + 1, by omega⟩).1 = 2 * e := by
  unfold heOwnerSpec heTargetSpec heTwinSpec
  have hd : (2 * e + 1) / 2 = e := by omega
  simp [hd]

/-- Simplicity of `G`: every directed edge `(u, v)` with `G.Adj u v` corresponds to a unique
half-edge `h`. -/
theorem adj_iff_existsUnique_he {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G)
    (u v : Fin n) :
    G.Adj u v ↔ ∃! h : Fin (2 * inp.edges.length),
      heOwnerSpec inp h = u ∧ heTargetSpec inp h = v := by
  constructor
  · intro hadj
    have huv := (inp.adj_iff u v).mp hadj
    have hex : ∃ h : Fin (2 * inp.edges.length),
        heOwnerSpec inp h = u ∧ heTargetSpec inp h = v := by
      rcases huv with hmem | hmem
      · obtain ⟨e, he, heq⟩ := List.getElem_of_mem hmem
        refine ⟨⟨2 * e, by omega⟩, ?_⟩
        obtain ⟨ho, ht, _⟩ := heOwnerSpec_even inp e he
        rw [ho, ht, heq]; exact ⟨rfl, rfl⟩
      · obtain ⟨e, he, heq⟩ := List.getElem_of_mem hmem
        refine ⟨⟨2 * e + 1, by omega⟩, ?_⟩
        obtain ⟨ho, ht, _⟩ := heOwnerSpec_odd inp e he
        rw [ho, ht, heq]; exact ⟨rfl, rfl⟩
    obtain ⟨h, hh⟩ := hex
    refine ⟨h, hh, fun h' hh' ↦ ?_⟩
    have hsym : s((inp.edges[h'.1 / 2]'(by omega)).1, (inp.edges[h'.1 / 2]'(by omega)).2) =
        s((inp.edges[h.1 / 2]'(by omega)).1, (inp.edges[h.1 / 2]'(by omega)).2) := by
      have h1 : s(heOwnerSpec inp h', heTargetSpec inp h') =
          s((inp.edges[h'.1 / 2]'(by omega)).1, (inp.edges[h'.1 / 2]'(by omega)).2) := by
        unfold heOwnerSpec heTargetSpec
        split_ifs
        · rfl
        · exact Sym2.eq_swap
      have h2 : s(heOwnerSpec inp h, heTargetSpec inp h) =
          s((inp.edges[h.1 / 2]'(by omega)).1, (inp.edges[h.1 / 2]'(by omega)).2) := by
        unfold heOwnerSpec heTargetSpec
        split_ifs
        · rfl
        · exact Sym2.eq_swap
      rw [← h1, ← h2, hh'.1, hh'.2, hh.1, hh.2]
    have hdiv : h'.1 / 2 = h.1 / 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp inp.nodup_undir _ _ (by omega) (by omega) hlt hsym
      · exact List.pairwise_iff_getElem.mp inp.nodup_undir _ _ (by omega) (by omega) hgt hsym.symm
    have hmod : h'.1 % 2 = h.1 % 2 := by
      by_contra hne
      have hloop : u = v := by
        have h1 := hh'.1; have h2 := hh'.2; have h3 := hh.1; have h4 := hh.2
        dsimp only [heOwnerSpec] at h1 h3
        dsimp only [heTargetSpec] at h2 h4
        split_ifs at h1 h2 h3 h4 <;> try omega
        · rw [← h1, ← h4]; simp [hdiv]
        · rw [← h1, ← h4]; simp [hdiv]
      exact G.ne_of_adj hadj hloop
    ext; omega
  · rintro ⟨h, ⟨ho, ht⟩, _⟩
    rw [inp.adj_iff]
    have hmem : inp.edges[h.1 / 2]'(by omega) ∈ inp.edges := List.getElem_mem (by omega)
    dsimp only [heOwnerSpec] at ho
    dsimp only [heTargetSpec] at ht
    split_ifs at ho ht
    · left; have heq : inp.edges[h.1 / 2]'(by omega) = (u, v) := Prod.ext ho ht; rwa [← heq]
    · right; have heq : inp.edges[h.1 / 2]'(by omega) = (v, u) := Prod.ext ht ho; rwa [← heq]

theorem heTargetSpec_injOn_owner {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G)
    {w : Fin n} {h₁ h₂ : Fin (2 * inp.edges.length)}
    (ho₁ : heOwnerSpec inp h₁ = w) (ho₂ : heOwnerSpec inp h₂ = w)
    (ht : heTargetSpec inp h₁ = heTargetSpec inp h₂) : h₁ = h₂ := by
  have hadj : G.Adj w (heTargetSpec inp h₁) :=
    (adj_iff_existsUnique_he inp w (heTargetSpec inp h₁)).mpr
      ⟨h₁, ⟨ho₁, rfl⟩, fun h' ⟨ho', ht'⟩ ↦ by
        -- Use uniqueness via `adj_iff` directly:
        have hadj' : G.Adj w (heTargetSpec inp h₁) := by
          rw [inp.adj_iff]
          have hmem : inp.edges[h₁.1 / 2]'(by omega) ∈ inp.edges := List.getElem_mem (by omega)
          dsimp only [heOwnerSpec] at ho₁
          dsimp only [heTargetSpec]
          split_ifs at ho₁ ⊢
          · left
            have heq : inp.edges[h₁.1 / 2]'(by omega) = (w, (inp.edges[h₁.1 / 2]'(by omega)).2) :=
              Prod.ext ho₁ rfl
            rwa [← heq]
          · right
            have heq : inp.edges[h₁.1 / 2]'(by omega) = ((inp.edges[h₁.1 / 2]'(by omega)).1, w) :=
              Prod.ext rfl ho₁
            rwa [← heq]
        exact ((adj_iff_existsUnique_he inp w (heTargetSpec inp h₁)).mp hadj').unique
          ⟨ho', ht'⟩ ⟨ho₁, rfl⟩⟩
  exact ((adj_iff_existsUnique_he inp w (heTargetSpec inp h₁)).mp hadj).unique
    ⟨ho₁, rfl⟩ ⟨ho₂, ht.symm⟩

/-! ### 3. Singly- and Doubly-Linked List Predicates -/

/-- Singly-linked list in `adjNextAddr c` starting at `head`, terminated by `2 * c.m`. -/
@[expose] def IsSList (c : WramCtx) (s : Memory.State) : ℕ → List (Fin (2 * c.m)) → Prop
  | head, [] => head = 2 * c.m
  | head, x :: xs => head = x.1 ∧ IsSList c s (s.mem (adjNextAddr c x.1)) xs

/-- Doubly-linked list in `uPrevAddr c` / `uNextAddr c` starting at `head` with left predecessor
`prevPtr` and sentinel `2 * c.m`. -/
@[expose] def IsDList (c : WramCtx) (s : Memory.State) :
    ℕ → ℕ → List (Fin (2 * c.m)) → Prop
  | _, head, [] => head = 2 * c.m
  | prevPtr, head, x :: xs =>
      head = x.1 ∧
      s.mem (uPrevAddr c x.1) = prevPtr ∧
      IsDList c s x.1 (s.mem (uNextAddr c x.1)) xs

theorem isSList_congr {c : WramCtx} {s s' : Memory.State} {head : ℕ}
    {L : List (Fin (2 * c.m))} (h : ∀ x ∈ L, s'.mem (adjNextAddr c x.1) = s.mem (adjNextAddr c x.1))
    (hs : IsSList c s head L) : IsSList c s' head L := by
  induction L generalizing head with
  | nil => exact hs
  | cons x xs ih =>
    refine ⟨hs.1, ?_⟩
    rw [h x List.mem_cons_self]
    exact ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)) hs.2

theorem isDList_congr {c : WramCtx} {s s' : Memory.State} {prevPtr head : ℕ}
    {L : List (Fin (2 * c.m))}
    (hp : ∀ x ∈ L, s'.mem (uPrevAddr c x.1) = s.mem (uPrevAddr c x.1))
    (hn : ∀ x ∈ L, s'.mem (uNextAddr c x.1) = s.mem (uNextAddr c x.1))
    (hs : IsDList c s prevPtr head L) : IsDList c s' prevPtr head L := by
  induction L generalizing prevPtr head with
  | nil => exact hs
  | cons x xs ih =>
    refine ⟨hs.1, by rw [hp x List.mem_cons_self]; exact hs.2.1, ?_⟩
    rw [hn x List.mem_cons_self]
    exact ih (fun y hy ↦ hp y (List.mem_cons_of_mem _ hy))
      (fun y hy ↦ hn y (List.mem_cons_of_mem _ hy)) hs.2.2

theorem adjChainTerminates_of_isSList {c : WramCtx} {s : Memory.State} :
    ∀ {L : List (Fin (2 * c.m))} {k head : ℕ},
      IsSList c s head L → L.length ≤ k → AdjChainTerminates c s k head
  | [], 0, head, hL, _ => by rw [hL]; exact Nat.lt_irrefl _
  | [], k + 1, head, hL, _ => fun hlt ↦ (Nat.lt_irrefl _ (hL ▸ hlt)).elim
  | x :: xs, 0, _, _, hlen => by simp at hlen
  | x :: xs, k + 1, head, hL, hlen => fun _ ↦ by
    rw [hL.1]
    exact adjChainTerminates_of_isSList hL.2 (by simpa using hlen)

/-! ### 4. Static Adjacency and Dynamic Unspanned-Neighbor Invariants -/

/-- Static graph memory invariant established by `initGraphProg` and preserved forever. -/
structure StaticGraphInv {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G)
    (c : WramCtx) (s : Memory.State) : Prop where
  /-- Context vertex count matches `n`. -/
  n_eq : c.n = n
  /-- Context edge count matches `inp.edges.length`. -/
  m_eq : c.m = inp.edges.length
  /-- Every half-edge stores its owner, target, and twin faithfully. -/
  he_spec : ∀ h : Fin (2 * inp.edges.length),
    s.mem (heOwnerAddr c h.1) = (heOwnerSpec inp h).1 ∧
    s.mem (heTargetAddr c h.1) = (heTargetSpec inp h).1 ∧
    s.mem (heTwinAddr c h.1) = (heTwinSpec h).1
  /-- Each vertex's static adjacency list is stored faithfully in `adjHead`/`adjNext`. -/
  adj_lists : ∀ v : Fin n, ∃ L : List (Fin (2 * c.m)),
    IsSList c s (s.mem (adjHeadAddr c v.1)) L ∧ L.Nodup ∧
    ∀ h : Fin (2 * c.m), h ∈ L ↔ heOwnerSpec inp ⟨h.1, by omega⟩ = v

/-- Dynamic unspanned-neighbor invariant relative to a spanned vertex set `S : Set (Fin n)`. -/
structure DynUInv {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G)
    (c : WramCtx) (S : Set (Fin n)) (s : Memory.State) : Prop where
  /-- Context vertex count matches `n`. -/
  n_eq : c.n = n
  /-- Context edge count matches `inp.edges.length`. -/
  m_eq : c.m = inp.edges.length
  /-- `inU[h] = 1` when target of `h` is outside `S`, and `0` when target of `h` is in `S`. -/
  inU_spec : ∀ h : Fin (2 * inp.edges.length),
    (heTargetSpec inp h ∉ S → s.mem (inUAddr c h.1) = 1) ∧
    (heTargetSpec inp h ∈ S → s.mem (inUAddr c h.1) = 0)
  /-- Each vertex `w` has a `Nodup` doubly-linked list `uList w` of half-edges to unspanned
  neighbors, with `uDeg[w] = (uList w).length`. -/
  u_lists : ∀ w : Fin n, ∃ L : List (Fin (2 * c.m)),
    IsDList c s (2 * c.m) (s.mem (uHeadAddr c w.1)) L ∧ L.Nodup ∧
    (∀ h : Fin (2 * c.m), h ∈ L ↔
      heOwnerSpec inp ⟨h.1, by omega⟩ = w ∧ heTargetSpec inp ⟨h.1, by omega⟩ ∉ S) ∧
    s.mem (uDegAddr c w.1) = L.length

theorem StaticGraphInv.congr_immutable {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {s s' : Memory.State} (hs : StaticGraphInv inp c s)
    (h : ∀ a, ImmutableAddr c a → s'.mem a = s.mem a) : StaticGraphInv inp c s' := by
  have hn := hs.n_eq
  have hm := hs.m_eq
  refine ⟨hn, hm, fun x ↦ ?_, fun v ↦ ?_⟩
  · have h1 := h (heOwnerAddr c x.1) (Or.inr (Or.inr (Or.inl
      ⟨by simp only [halfEdgeAddr_offsets]; omega, by simp only [halfEdgeAddr_offsets]; omega⟩)))
    have h2 := h (heTargetAddr c x.1) (Or.inr (Or.inr (Or.inl
      ⟨by simp only [halfEdgeAddr_offsets]; omega,
        by simp only [halfEdgeAddr_offsets]; omega⟩)))
    have h3 := h (heTwinAddr c x.1) (Or.inr (Or.inr (Or.inl
      ⟨by simp only [halfEdgeAddr_offsets]; omega,
        by simp only [halfEdgeAddr_offsets]; omega⟩)))
    rw [h1, h2, h3]; exact hs.he_spec x
  · obtain ⟨L, hL, hnd, hmem⟩ := hs.adj_lists v
    refine ⟨L, ?_, hnd, hmem⟩
    rw [h (adjHeadAddr c v.1) (Or.inr (Or.inl
      ⟨by simp only [vertexAddr_offsets]; omega, by simp only [vertexAddr_offsets]; omega⟩))]
    exact isSList_congr (fun x _ ↦
      h (adjNextAddr c x.1) (Or.inr (Or.inr (Or.inl
        ⟨by simp only [halfEdgeAddr_offsets]; omega,
          by simp only [halfEdgeAddr_offsets]; omega⟩)))) hL

theorem StaticGraphInv.allAdjTerminate {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {s : Memory.State} (hs : StaticGraphInv inp c s) : AllAdjTerminate c s := by
  intro v hv
  have hn := hs.n_eq
  obtain ⟨L, hL, hnd, _⟩ := hs.adj_lists ⟨v, by omega⟩
  have hlen : L.length ≤ 2 * c.m := by
    have := hnd.length_le_card
    simpa [Fintype.card_fin] using this
  exact adjChainTerminates_of_isSList hL hlen

theorem StaticGraphInv.adjList_length {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {s : Memory.State} (hs : StaticGraphInv inp c s) {v : Fin n}
    {L : List (Fin (2 * c.m))} (hnd : L.Nodup)
    (hmem : ∀ h : Fin (2 * c.m), h ∈ L ↔ heOwnerSpec inp ⟨h.1, by have := hs.m_eq; omega⟩ = v) :
    L.length = (G.neighborSet v).ncard := by
  classical
  have hm := hs.m_eq
  let f : Fin (2 * c.m) → Fin n := fun h ↦ heTargetSpec inp ⟨h.1, by omega⟩
  have hmap_nd : (L.map f).Nodup := by
    refine List.Nodup.map_on ?_ hnd
    intro x hx y hy hxy
    have h1 := (hmem x).mp hx
    have h2 := (hmem y).mp hy
    dsimp only [f] at hxy
    have heq := heTargetSpec_injOn_owner inp h1 h2 hxy
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  have hset : (L.map f).toFinset = (G.neighborSet v).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_map, Set.mem_toFinset, mem_neighborSet]
    constructor
    · rintro ⟨h, hh, rfl⟩
      have ho := (hmem h).mp hh
      exact (adj_iff_existsUnique_he inp v _).mpr ⟨⟨h.1, by omega⟩, ⟨ho, rfl⟩, fun h' ⟨ho', ht'⟩ ↦
        heTargetSpec_injOn_owner inp ho' ho ht'⟩
    · intro hadj
      obtain ⟨h, ⟨ho, ht⟩, _⟩ := (adj_iff_existsUnique_he inp v w).mp hadj
      exact ⟨⟨h.1, by omega⟩, (hmem ⟨h.1, by omega⟩).mpr ho, ht⟩
  have hcard1 : (L.map f).toFinset.card = L.length := by
    rw [List.toFinset_card_of_nodup hmap_nd, List.length_map]
  rw [← hcard1, hset, ← Set.ncard_eq_toFinset_card']

theorem DynUInv.uDeg_eq_ncard {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {S : Set (Fin n)} {s : Memory.State} (hd : DynUInv inp c S s) (w : Fin n) :
    s.mem (uDegAddr c w.1) = {x : Fin n | x ∉ S ∧ G.Adj w x}.ncard := by
  classical
  have hm := hd.m_eq
  obtain ⟨L, _, hnd, hmem, hdeg⟩ := hd.u_lists w
  rw [hdeg]
  let f : Fin (2 * c.m) → Fin n := fun h ↦ heTargetSpec inp ⟨h.1, by omega⟩
  have hmap_nd : (L.map f).Nodup := by
    refine List.Nodup.map_on ?_ hnd
    intro x hx y hy hxy
    have h1 := ((hmem x).mp hx).1
    have h2 := ((hmem y).mp hy).1
    dsimp only [f] at hxy
    exact Fin.ext (by simpa using congrArg Fin.val (heTargetSpec_injOn_owner inp h1 h2 hxy))
  have hset : (L.map f).toFinset = ({x : Fin n | x ∉ S ∧ G.Adj w x} : Set (Fin n)).toFinset := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, Set.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, hh, rfl⟩
      obtain ⟨ho, hnotS⟩ := (hmem h).mp hh
      refine ⟨hnotS, (adj_iff_existsUnique_he inp w _).mpr
        ⟨⟨h.1, by omega⟩, ⟨ho, rfl⟩, fun h' ⟨ho', ht'⟩ ↦ heTargetSpec_injOn_owner inp ho' ho ht'⟩⟩
    · rintro ⟨hnotS, hadj⟩
      obtain ⟨h, ⟨ho, ht⟩, _⟩ := (adj_iff_existsUnique_he inp w x).mp hadj
      exact ⟨⟨h.1, by omega⟩, (hmem ⟨h.1, by omega⟩).mpr ⟨ho, ht ▸ hnotS⟩, ht⟩
  have hcard1 : (L.map f).toFinset.card = L.length := by
    rw [List.toFinset_card_of_nodup hmap_nd, List.length_map]
  rw [← hcard1, hset, ← Set.ncard_eq_toFinset_card']

theorem DynUInv.uDeg_eq_outsideNeighbors {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {T : G.Subgraph} {s : Memory.State} (hd : DynUInv inp c T.verts s) (w : Fin n) :
    s.mem (uDegAddr c w.1) = (outsideNeighbors G T w).ncard :=
  hd.uDeg_eq_ncard w

theorem DynUInv.uHead_lt_iff_pos_uDeg {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {S : Set (Fin n)} {s : Memory.State} (hd : DynUInv inp c S s) (w : Fin n) :
    s.mem (uHeadAddr c w.1) < 2 * c.m ↔ 0 < s.mem (uDegAddr c w.1) := by
  obtain ⟨L, hD, _, _, hdeg⟩ := hd.u_lists w
  rw [hdeg]
  cases L with
  | nil => rw [hD]; simp
  | cons x xs => rw [hD.1]; simp [x.2]

theorem DynUInv.congr_u {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {S : Set (Fin n)} {s s' : Memory.State} (hd : DynUInv inp c S s)
    (h : ∀ a, (uHeadAddr c 0 ≤ a ∧ a < w2ArrAddr c 0) ∨
      (uPrevAddr c 0 ≤ a ∧ a < c.sb + scratchSize c.n c.m) → s'.mem a = s.mem a) :
    DynUInv inp c S s' := by
  have hn := hd.n_eq
  have hm := hd.m_eq
  refine ⟨hn, hm, fun x ↦ ?_, fun w ↦ ?_⟩
  · rw [h (inUAddr c x.1) (Or.inr
      ⟨by simp only [halfEdgeAddr_offsets]; omega,
        by simp only [halfEdgeAddr_offsets, scratchSize_eq_add]; omega⟩)]
    exact hd.inU_spec x
  · obtain ⟨L, hD, hnd, hmem, hdeg⟩ := hd.u_lists w
    refine ⟨L, ?_, hnd, hmem, ?_⟩
    · rw [h (uHeadAddr c w.1) (Or.inl
        ⟨by simp only [vertexAddr_offsets]; omega, by simp only [vertexAddr_offsets]; omega⟩)]
      exact isDList_congr
        (fun x _ ↦ h (uPrevAddr c x.1) (Or.inr
          ⟨by simp only [halfEdgeAddr_offsets]; omega,
            by simp only [halfEdgeAddr_offsets, scratchSize_eq_add]; omega⟩))
        (fun x _ ↦ h (uNextAddr c x.1) (Or.inr
          ⟨by simp only [halfEdgeAddr_offsets]; omega,
            by simp only [halfEdgeAddr_offsets, scratchSize_eq_add]; omega⟩)) hD
    · rw [h (uDegAddr c w.1) (Or.inl
        ⟨by simp only [vertexAddr_offsets]; omega, by simp only [vertexAddr_offsets]; omega⟩)]
      exact hdeg

/-! ### 5. Initialization (`initGraphProg_spec`) and Root Discovery (`findRootProg_spec`) -/

/-- Partial initialization invariant after inserting the first `e` edges (`2 * e` half-edges). -/
private structure InitInv {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G)
    (c : WramCtx) (e : ℕ) (s : Memory.State) : Prop where
  n_eq : c.n = n
  m_eq : c.m = inp.edges.length
  input_preserved : ∀ (i : ℕ) (hi : i < inp.edges.length),
    s.mem (edgeUAddr i) = (inp.edges[i]'hi).1.1 ∧ s.mem (edgeVAddr i) = (inp.edges[i]'hi).2.1
  meta_zero : ∀ j < 5, s.mem (c.sb + j) = 0
  parent_zero : ∀ v < n, s.mem (parentAddr c v) = 0
  inT_zero : ∀ v < n, s.mem (inTAddr c v) = 0
  he_spec : ∀ h : Fin (2 * inp.edges.length), h.1 < 2 * e →
    s.mem (heOwnerAddr c h.1) = (heOwnerSpec inp h).1 ∧
    s.mem (heTargetAddr c h.1) = (heTargetSpec inp h).1 ∧
    s.mem (heTwinAddr c h.1) = (heTwinSpec h).1 ∧
    s.mem (inUAddr c h.1) = 1
  lists : ∀ w : Fin n, ∃ L : List (Fin (2 * c.m)),
    IsSList c s (s.mem (adjHeadAddr c w.1)) L ∧
    IsDList c s (2 * c.m) (s.mem (uHeadAddr c w.1)) L ∧
    L.Nodup ∧
    (∀ h : Fin (2 * c.m), h ∈ L ↔ h.1 < 2 * e ∧ heOwnerSpec inp ⟨h.1, by omega⟩ = w) ∧
    s.mem (uDegAddr c w.1) = L.length

private theorem insertHalfEdgeProg_step {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {k : ℕ} {s : Memory.State}
    (hn : c.n = n) (hm : c.m = inp.edges.length) (hk : k < 2 * inp.edges.length)
    (hhe : ∀ h : Fin (2 * inp.edges.length), h.1 < k →
      s.mem (heOwnerAddr c h.1) = (heOwnerSpec inp h).1 ∧
      s.mem (heTargetAddr c h.1) = (heTargetSpec inp h).1 ∧
      s.mem (heTwinAddr c h.1) = (heTwinSpec h).1 ∧
      s.mem (inUAddr c h.1) = 1)
    (hlists : ∀ w : Fin n, ∃ L : List (Fin (2 * c.m)),
      IsSList c s (s.mem (adjHeadAddr c w.1)) L ∧
      IsDList c s (2 * c.m) (s.mem (uHeadAddr c w.1)) L ∧
      L.Nodup ∧
      (∀ h : Fin (2 * c.m), h ∈ L ↔ h.1 < k ∧ heOwnerSpec inp ⟨h.1, by omega⟩ = w) ∧
      s.mem (uDegAddr c w.1) = L.length) :
    let hFin : Fin (2 * inp.edges.length) := ⟨k, hk⟩
    let u := heOwnerSpec inp hFin
    let v := heTargetSpec inp hFin
    let tw := heTwinSpec hFin
    let s' := (Memory.spec 0).clientState s (insertHalfEdgeProg (c, ((k, u.1), (v.1, tw.1))))
    (∀ a, a < adjHeadAddr c 0 ∨ c.sb + scratchSize c.n c.m ≤ a → s'.mem a = s.mem a) ∧
    (∀ h : Fin (2 * inp.edges.length), h.1 < k + 1 →
      s'.mem (heOwnerAddr c h.1) = (heOwnerSpec inp h).1 ∧
      s'.mem (heTargetAddr c h.1) = (heTargetSpec inp h).1 ∧
      s'.mem (heTwinAddr c h.1) = (heTwinSpec h).1 ∧
      s'.mem (inUAddr c h.1) = 1) ∧
    (∀ w : Fin n, ∃ L : List (Fin (2 * c.m)),
      IsSList c s' (s'.mem (adjHeadAddr c w.1)) L ∧
      IsDList c s' (2 * c.m) (s'.mem (uHeadAddr c w.1)) L ∧
      L.Nodup ∧
      (∀ h : Fin (2 * c.m), h ∈ L ↔ h.1 < k + 1 ∧ heOwnerSpec inp ⟨h.1, by omega⟩ = w) ∧
      s'.mem (uDegAddr c w.1) = L.length) := by
  intro hFin u v tw s'
  have hcond : k < 2 * c.m ∧ u.1 < c.n ∧ v.1 < c.n ∧ tw.1 < 2 * c.m :=
    ⟨by omega, by omega, by omega, by have := tw.2; omega⟩
  obtain ⟨Lu, hLuS, hLuD, hLuNd, hLuMem, hLuDeg⟩ := hlists u
  have hLu_len : Lu.length < 2 * c.m := by
    have hnot : (⟨k, by omega⟩ : Fin (2 * c.m)) ∉ Lu := fun h ↦ by
      have := ((hLuMem _).mp h).1; dsimp only at this; omega
    have hsub : Lu.toFinset ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
      have : (⟨k, by omega⟩ : Fin (2 * c.m)) ∈ Lu.toFinset := by rw [heq]; exact Finset.mem_univ _
      exact hnot (List.mem_toFinset.mp this)
    have hlt := Finset.card_lt_card hsub
    rw [List.toFinset_card_of_nodup hLuNd, Finset.card_univ, Fintype.card_fin] at hlt
    exact hlt
  have hLu_oldU : s.mem (uHeadAddr c u.1) = 2 * c.m ∨
      ∃ y : Fin (2 * c.m), Lu.head? = some y ∧ s.mem (uHeadAddr c u.1) = y.1 ∧ y.1 < k := by
    cases Lu with
    | nil => exact Or.inl hLuD
    | cons y ys =>
      refine Or.inr ⟨y, rfl, hLuD.1, ((hLuMem y).mp List.mem_cons_self).1⟩
  -- Compute exact `s'.mem` at any address `a`.
  have hs'_eq : ∀ a : ℕ, s'.mem a =
      if a = uDegAddr c u.1 then Lu.length + 1
      else if a = inUAddr c k then 1
      else if a = uHeadAddr c u.1 then k
      else if s.mem (uHeadAddr c u.1) < 2 * c.m ∧ a = uPrevAddr c (s.mem (uHeadAddr c u.1)) then k
      else if a = uNextAddr c k then s.mem (uHeadAddr c u.1)
      else if a = uPrevAddr c k then 2 * c.m
      else if a = adjHeadAddr c u.1 then k
      else if a = adjNextAddr c k then s.mem (adjHeadAddr c u.1)
      else if a = heTwinAddr c k then tw.1
      else if a = heTargetAddr c k then v.1
      else if a = heOwnerAddr c k then u.1
      else s.mem a := fun a ↦ by
    have hmem := clientState_insertHalfEdgeProg_mem (c := c) (s := s)
      hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2 (by rw [hLuDeg]; exact hLu_len) a
    rw [hLuDeg] at hmem
    exact hmem
  have hs'_ne : ∀ (a : ℕ), a < adjHeadAddr c 0 ∨ c.sb + scratchSize c.n c.m ≤ a →
      s'.mem a = s.mem a := by
    intro a ha
    rw [hs'_eq a]
    simp only [vertexAddr_offsets, halfEdgeAddr_offsets, scratchSize_eq_add] at ha ⊢
    rcases ha with h1 | h1 <;> repeat (rw [ite_eq_right (by omega)])
  refine ⟨hs'_ne, ?_, ?_⟩
  · intro h hh
    rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | heq
    · have hprev := hhe h hlt
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hs'_eq]; simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
        repeat (rw [ite_eq_right (by omega)])
        exact hprev.1
      · rw [hs'_eq]; simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
        repeat (rw [ite_eq_right (by omega)])
        exact hprev.2.1
      · rw [hs'_eq]; simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
        repeat (rw [ite_eq_right (by omega)])
        exact hprev.2.2.1
      · rw [hs'_eq]; simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
        repeat (rw [ite_eq_right (by omega)])
        exact hprev.2.2.2
    · have hEq : h = hFin := Fin.ext heq
      subst hEq
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hs'_eq]; simp only [hFin, vertexAddr_offsets, halfEdgeAddr_offsets]
        repeat (rw [ite_eq_right (by omega)])
        rw [ite_true]
      · rw [hs'_eq]; simp only [hFin, vertexAddr_offsets, halfEdgeAddr_offsets]
        repeat (rw [ite_eq_right (by omega)])
        rw [ite_true]
      · rw [hs'_eq]; simp only [hFin, vertexAddr_offsets, halfEdgeAddr_offsets]
        repeat (rw [ite_eq_right (by omega)])
        rw [ite_true]
      · rw [hs'_eq]; simp only [hFin, vertexAddr_offsets, halfEdgeAddr_offsets]
        rw [ite_eq_right (by omega), ite_true]
  · intro w
    by_cases hwu : w = u
    · subst hwu
      let kFin : Fin (2 * c.m) := ⟨k, by omega⟩
      refine ⟨kFin :: Lu, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · rw [hs'_eq]; simp only [kFin, vertexAddr_offsets, halfEdgeAddr_offsets]
          repeat (rw [ite_eq_right (by omega)])
          rw [ite_true]
        · have hnx : s'.mem (adjNextAddr c k) = s.mem (adjHeadAddr c u.1) := by
            rw [hs'_eq]; simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
            repeat (rw [ite_eq_right (by omega)])
            rw [ite_true]
          rw [hnx]
          refine isSList_congr (fun x hx ↦ ?_) hLuS
          have hxk : x.1 < k := ((hLuMem x).mp hx).1
          rw [hs'_eq]; simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
          repeat (rw [ite_eq_right (by omega)])
      · refine ⟨?_, ?_, ?_⟩
        · rw [hs'_eq]; simp only [kFin, vertexAddr_offsets, halfEdgeAddr_offsets]
          repeat (rw [ite_eq_right (by omega)])
          rw [ite_true]
        · rw [hs'_eq]; simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
          repeat (rw [ite_eq_right (by omega)])
          have hne_prev : ¬(s.mem (c.sb + 16 + 3 * c.n + u.1) < 2 * c.m ∧
              c.sb + 16 + 8 * c.n + 8 * c.m + k =
                c.sb + 16 + 8 * c.n + 8 * c.m + s.mem (c.sb + 16 + 3 * c.n + u.1)) := by
            intro ⟨hlt, heq⟩
            rcases hLu_oldU with hnil | ⟨y, _, hyhead, hyk⟩
            · simp only [vertexAddr_offsets] at hnil; omega
            · simp only [vertexAddr_offsets] at hyhead; omega
          rw [ite_eq_right hne_prev, ite_eq_right (by omega), ite_eq_left rfl]
        · have hnx : s'.mem (uNextAddr c k) = s.mem (uHeadAddr c u.1) := by
            rw [hs'_eq]; simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
            repeat (rw [ite_eq_right (by omega)])
            rw [ite_true]
          rw [hnx]
          cases Lu with
          | nil => exact hLuD
          | cons y ys =>
            have hyk : y.1 < k := ((hLuMem y).mp List.mem_cons_self).1
            have hy_not_ys : y ∉ ys := (List.nodup_cons.mp hLuNd).1
            refine ⟨hLuD.1, ?_, ?_⟩
            · rw [hs'_eq]; simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
              repeat (rw [ite_eq_right (by omega)])
              have hyhead : s.mem (c.sb + 16 + 3 * c.n + u.1) = y.1 := hLuD.1
              rw [ite_eq_left ⟨by rw [hyhead]; exact y.2, by rw [hyhead]⟩]
            · have hynx : s'.mem (uNextAddr c y.1) = s.mem (uNextAddr c y.1) := by
                rw [hs'_eq]; simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
                repeat (rw [ite_eq_right (by omega)])
              rw [hynx]
              refine isDList_congr (fun z hz ↦ ?_) (fun z hz ↦ ?_) hLuD.2.2
              · have hzk : z.1 < k := ((hLuMem z).mp (List.mem_cons_of_mem _ hz)).1
                have hzy : z.1 ≠ y.1 := fun h ↦ hy_not_ys ((Fin.ext h) ▸ hz)
                have hyhead : s.mem (uHeadAddr c u.1) = y.1 := hLuD.1
                rw [hs'_eq]; simp only [vertexAddr_offsets, halfEdgeAddr_offsets] at hyhead ⊢
                repeat (rw [ite_eq_right (by omega)])
              · have hzk : z.1 < k := ((hLuMem z).mp (List.mem_cons_of_mem _ hz)).1
                rw [hs'_eq]; simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
                repeat (rw [ite_eq_right (by omega)])
      · exact List.nodup_cons.mpr
          ⟨fun hkmem ↦ by have := ((hLuMem kFin).mp hkmem).1; dsimp only [kFin] at this; omega,
            hLuNd⟩
      · intro h
        rw [List.mem_cons, hLuMem]
        constructor
        · rintro (rfl | ⟨hlt, ho⟩)
          · exact ⟨by dsimp only [kFin]; omega, rfl⟩
          · exact ⟨by omega, ho⟩
        · rintro ⟨hlt, ho⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
          · exact Or.inr ⟨h1, ho⟩
          · exact Or.inl (Fin.ext h2)
      · rw [hs'_eq, ite_eq_left rfl]; simp
    · obtain ⟨Lw, hLwS, hLwD, hLwNd, hLwMem, hLwDeg⟩ := hlists w
      have hw_ne : w.1 ≠ u.1 := Fin.val_ne_of_ne hwu
      have hhead_ne : s.mem (uHeadAddr c u.1) < 2 * c.m →
          ∀ x ∈ Lw, x.1 ≠ s.mem (uHeadAddr c u.1) := by
        intro hold x hx heq
        rcases hLu_oldU with hnil | ⟨y, hyh, hyhead, _⟩
        · omega
        · have hx' : x = y := Fin.ext (heq.trans hyhead)
          have h1 := ((hLwMem x).mp hx).2
          have h2 := ((hLuMem y).mp (List.mem_of_head? hyh)).2
          rw [hx'] at h1
          exact hwu (h1.symm.trans h2)
      refine ⟨Lw, ?_, ?_, hLwNd, ?_, ?_⟩
      · have hh : s'.mem (adjHeadAddr c w.1) = s.mem (adjHeadAddr c w.1) := by
          rw [hs'_eq]; simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
          repeat (rw [ite_eq_right (by omega)])
        rw [hh]
        refine isSList_congr (fun x hx ↦ ?_) hLwS
        have hxk : x.1 < k := ((hLwMem x).mp hx).1
        rw [hs'_eq]; simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
        repeat (rw [ite_eq_right (by omega)])
      · have hh : s'.mem (uHeadAddr c w.1) = s.mem (uHeadAddr c w.1) := by
          rw [hs'_eq]; simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
          repeat (rw [ite_eq_right (by omega)])
        rw [hh]
        refine isDList_congr (fun x hx ↦ ?_) (fun x hx ↦ ?_) hLwD
        · have hxk : x.1 < k := ((hLwMem x).mp hx).1
          rw [hs'_eq]
          have hne_u : s.mem (uHeadAddr c u.1) < 2 * c.m → x.1 ≠ s.mem (uHeadAddr c u.1) :=
            fun hlt => hhead_ne hlt x hx
          simp only [vertexAddr_offsets, halfEdgeAddr_offsets] at hne_u ⊢
          repeat (rw [ite_eq_right (by omega)])
        · have hxk : x.1 < k := ((hLwMem x).mp hx).1
          rw [hs'_eq]; simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
          repeat (rw [ite_eq_right (by omega)])
      · intro h
        rw [hLwMem]
        constructor
        · rintro ⟨hlt, ho⟩; exact ⟨by omega, ho⟩
        · rintro ⟨hlt, ho⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
          · exact ⟨h1, ho⟩
          · exfalso
            have hEq : (⟨h.1, by omega⟩ : Fin (2 * inp.edges.length)) = hFin := Fin.ext h2
            rw [hEq] at ho
            exact hwu ho.symm
      · rw [hs'_eq]; simp only [vertexAddr_offsets, halfEdgeAddr_offsets]
        repeat (rw [ite_eq_right (by omega)])
        exact hLwDeg

/-- Full specification of `initGraphProg`: starting from `State.init (encodeGraphInput inp)` after
allocating `scratchSize n m`, `initGraphProg` establishes `StaticGraphInv`, `DynUInv inp c ∅`,
zeroed queue pointers, zeroed `inT`, and zeroed `parent`. -/
theorem initGraphProg_spec {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G) :
    let words := encodeGraphInput inp
    let m := inp.edges.length
    let s0 := Memory.State.init words
    let c : WramCtx := ⟨n, m, s0.frontier⟩
    let sInit : Memory.State := ⟨s0.mem, s0.frontier + scratchSize n m⟩
    let s1 := (Memory.spec 0).clientState sInit (initGraphProg c)
    StaticGraphInv inp c s1 ∧
    DynUInv inp c ∅ s1 ∧
    (∀ j < 5, s1.mem (c.sb + j) = 0) ∧
    (∀ v < n, s1.mem (inTAddr c v) = 0) ∧
    (∀ v < n, s1.mem (parentAddr c v) = 0) := by
  intro words m s0 c sInit s1
  have hsb : c.sb = 3 + 2 * m := by
    dsimp only [c, s0, Memory.State.init]
    rw [length_encodeGraphInput]; omega
  -- Step through the 6 `fillRange` calls and then the `iterate initEdgeStep` loop.
  let sA := (Memory.spec 0).clientState sInit (fillRange ((c.sb, 0), 5))
  let sB := (Memory.spec 0).clientState sA (fillRange ((parentAddr c 0, 0), n))
  let sC := (Memory.spec 0).clientState sB (fillRange ((inTAddr c 0, 0), n))
  let sD := (Memory.spec 0).clientState sC (fillRange ((adjHeadAddr c 0, 2 * m), n))
  let sE := (Memory.spec 0).clientState sD (fillRange ((uHeadAddr c 0, 2 * m), n))
  let sF := (Memory.spec 0).clientState sE (fillRange ((uDegAddr c 0, 0), n))
  have hs1_eq : s1 = (Memory.spec 0).clientState sF (iterate initEdgeStep c m 0) :=
    clientState_initGraphProg c sInit
  have hcn : c.n = n := rfl
  have hcm : c.m = m := rfl
  have hA := fillRange_spec c.sb 0 5 sInit
  have hB := fillRange_spec (parentAddr c 0) 0 n sA
  have hC := fillRange_spec (inTAddr c 0) 0 n sB
  have hD := fillRange_spec (adjHeadAddr c 0) (2 * m) n sC
  have hE := fillRange_spec (uHeadAddr c 0) (2 * m) n sD
  have hF := fillRange_spec (uDegAddr c 0) 0 n sE
  have hInit0 : InitInv inp c 0 sF := by
    refine ⟨rfl, rfl, fun i hi ↦ ?_, fun j hj ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_,
      fun h hh ↦ by omega, fun w ↦ ⟨[], ?_, ?_, List.nodup_nil, fun h ↦ by simp, ?_⟩⟩
    · have hpres : ∀ a < c.sb, sF.mem a = s0.mem a := fun a ha ↦ by
        rw [hF.2 a (Or.inl (by simp only [vertexAddr_offsets]; omega)),
          hE.2 a (Or.inl (by simp only [vertexAddr_offsets]; omega)),
          hD.2 a (Or.inl (by simp only [vertexAddr_offsets]; omega)),
          hC.2 a (Or.inl (by simp only [vertexAddr_offsets]; omega)),
          hB.2 a (Or.inl (by simp only [vertexAddr_offsets]; omega)),
          hA.2 a (Or.inl ha)]
      rw [hpres _ (by simp only [edgeAddr_offsets]; omega),
        hpres _ (by simp only [edgeAddr_offsets]; omega)]
      exact encodeGraphInput_edge_mem inp hi
    · rw [hF.2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega)),
        hE.2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega)),
        hD.2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega)),
        hC.2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega)),
        hB.2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega))]
      exact hA.1 j hj
    · rw [hF.2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega)),
        hE.2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega)),
        hD.2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega)),
        hC.2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega))]
      exact hB.1 v hv
    · rw [hF.2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega)),
        hE.2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega)),
        hD.2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega))]
      exact hC.1 v hv
    · change sF.mem (adjHeadAddr c w.1) = 2 * c.m
      rw [hF.2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega)),
        hE.2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega))]
      exact hD.1 w.1 w.2
    · change sF.mem (uHeadAddr c w.1) = 2 * c.m
      rw [hF.2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega))]
      exact hE.1 w.1 w.2
    · exact hF.1 w.1 w.2
  have hloop := iterate_invariant_of initEdgeStep c
    (fun rem e t ↦ e + rem = m ∧ InitInv inp c e t)
    (fun rem e t ⟨hsum, hinv⟩ ↦ by
      have he : e < m := by omega
      have hcn' := hinv.n_eq
      have hcm' := hinv.m_eq
      have hedge := hinv.input_preserved e he
      have hu_lt : (inp.edges[e]).1.1 < n := (inp.edges[e]).1.2
      have hv_lt : (inp.edges[e]).2.1 < n := (inp.edges[e]).2.2
      have hres : (Memory.spec 0).clientResult t (initEdgeStep (c, e)) = e + 1 :=
        clientResult_initEdgeStep c e t
      have hst : (Memory.spec 0).clientState t (initEdgeStep (c, e)) =
          (Memory.spec 0).clientState
            ((Memory.spec 0).clientState t
              (insertHalfEdgeProg (c, ((2 * e, (inp.edges[e]).1.1),
                ((inp.edges[e]).2.1, 2 * e + 1)))))
            (insertHalfEdgeProg (c, ((2 * e + 1, (inp.edges[e]).2.1),
              ((inp.edges[e]).1.1, 2 * e)))) :=
        clientState_initEdgeStep_of_lt (by omega) hedge.1 hedge.2 (by omega) (by omega)
      rw [hres, hst]
      refine ⟨by omega, ?_⟩
      obtain ⟨ho0, ht0, htw0⟩ := heOwnerSpec_even inp e he
      obtain ⟨ho1, ht1, htw1⟩ := heOwnerSpec_odd inp e he
      have hstep1 := insertHalfEdgeProg_step hinv.n_eq hinv.m_eq
        (k := 2 * e) (by omega) hinv.he_spec hinv.lists
      dsimp only at hstep1
      rw [ho0, ht0, htw0] at hstep1
      obtain ⟨hpres1, hhe1, hlists1⟩ := hstep1
      have hstep2 := insertHalfEdgeProg_step hinv.n_eq hinv.m_eq
        (k := 2 * e + 1) (by omega) hhe1 hlists1
      dsimp only at hstep2
      rw [ho1, ht1, htw1] at hstep2
      obtain ⟨hpres2, hhe2, hlists2⟩ := hstep2
      refine ⟨rfl, rfl, fun i hi ↦ ?_, fun j hj ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_,
        fun h hh ↦ hhe2 h (by omega), fun w ↦ ?_⟩
      · rw [hpres2 _ (Or.inl (by simp only [edgeAddr_offsets, vertexAddr_offsets]; omega)),
          hpres1 _ (Or.inl (by simp only [edgeAddr_offsets, vertexAddr_offsets]; omega)),
          hpres2 _ (Or.inl (by simp only [edgeAddr_offsets, vertexAddr_offsets]; omega)),
          hpres1 _ (Or.inl (by simp only [edgeAddr_offsets, vertexAddr_offsets]; omega))]
        exact hinv.input_preserved i hi
      · rw [hpres2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega)),
          hpres1 _ (Or.inl (by simp only [vertexAddr_offsets]; omega))]
        exact hinv.meta_zero j hj
      · rw [hpres2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega)),
          hpres1 _ (Or.inl (by simp only [vertexAddr_offsets]; omega))]
        exact hinv.parent_zero v hv
      · rw [hpres2 _ (Or.inl (by simp only [vertexAddr_offsets]; omega)),
          hpres1 _ (Or.inl (by simp only [vertexAddr_offsets]; omega))]
        exact hinv.inT_zero v hv
      · obtain ⟨L, hS, hD, hnd, hmem, hdeg⟩ := hlists2 w
        exact ⟨L, hS, hD, hnd, fun h ↦ by
          rw [hmem]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩, hdeg⟩)
    (n := m) (a := 0) (s := sF) ⟨Nat.zero_add _, hInit0⟩
  rw [hs1_eq]
  have hend := hloop.2
  have he_eq : ((Memory.spec 0).clientResult sF (iterate initEdgeStep c m 0)) = m := by
    have := hloop.1; omega
  rw [he_eq] at hend
  refine ⟨⟨rfl, rfl, fun h ↦ ?_, fun v ↦ ?_⟩, ⟨rfl, rfl, fun h ↦ ?_, fun w ↦ ?_⟩,
    hend.meta_zero, hend.inT_zero, hend.parent_zero⟩
  · have hh := hend.he_spec h h.2
    exact ⟨hh.1, hh.2.1, hh.2.2.1⟩
  · obtain ⟨L, hS, _, hnd, hmem, _⟩ := hend.lists v
    exact ⟨L, hS, hnd, fun h ↦ by have hh : h.1 < 2 * m := h.2; simpa [hh] using hmem h⟩
  · exact ⟨fun _ ↦ (hend.he_spec h h.2).2.2.2, fun hmem ↦ hmem.elim⟩
  · obtain ⟨L, _, hD, hnd, hmem, hdeg⟩ := hend.lists w
    exact ⟨L, hD, hnd, fun h ↦ by have hh : h.1 < 2 * m := h.2; simpa [hh] using hmem h, hdeg⟩

/-- Specification of `findRootProg`: either returns `r < n` with `2 ≤ d_G(r)`, or returns `n` and
every vertex of `G` has degree `< 2`. -/
theorem findRootProg_spec {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {s : Memory.State} (hd : DynUInv inp c ∅ s) :
    let r := (Memory.spec 0).clientResult s (findRootProg c)
    (r < n ∧ ∃ hr : r < n, 2 ≤ (G.neighborSet ⟨r, hr⟩).ncard) ∨
    (r = n ∧ ∀ v : Fin n, (G.neighborSet v).ncard < 2) := by
  have hn := hd.n_eq
  have hdeg : ∀ v : Fin n, s.mem (uDegAddr c v.1) = (G.neighborSet v).ncard := fun v ↦ by
    have := hd.uDeg_eq_ncard v
    simpa [SimpleGraph.neighborSet] using this
  rw [clientResult_findRootProg]
  have hinv := iterate_invariant_of findRootStep c
    (fun rem (vb : ℕ × ℕ) t ↦
      t = s ∧ vb.1 + rem = n ∧
      ((vb.2 < vb.1 ∧ ∃ hb : vb.2 < n, 2 ≤ (G.neighborSet ⟨vb.2, hb⟩).ncard) ∨
       (vb.2 = n ∧ ∀ v : Fin n, v.1 < vb.1 → (G.neighborSet v).ncard < 2)))
    (fun rem vb t ⟨ht, hsum, hst⟩ ↦ by
      subst t
      have hv_lt : vb.1 < n := by omega
      have hst_eq : (Memory.spec 0).clientState s (findRootStep (c, vb)) = s :=
        clientState_findRootStep_of_lt (by omega)
      have hres_eq : (Memory.spec 0).clientResult s (findRootStep (c, vb)) =
          if 2 ≤ s.mem (uDegAddr c vb.1) ∧ vb.2 = n then (vb.1 + 1, vb.1)
          else (vb.1 + 1, vb.2) := by
        simpa [hn] using clientResult_findRootStep_of_lt (s := s) (c := c) (vb := vb) (by omega)
      rw [hst_eq, hres_eq]
      split_ifs with hc
      · refine ⟨rfl, by omega, Or.inl ⟨by omega, hv_lt, ?_⟩⟩
        rw [← hdeg ⟨vb.1, hv_lt⟩]; exact hc.1
      · refine ⟨rfl, by omega, ?_⟩
        rcases hst with ⟨hlt, hb, hge⟩ | ⟨heq, hall⟩
        · exact Or.inl ⟨by omega, hb, hge⟩
        · refine Or.inr ⟨heq, fun v hv ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h1 | h2
          · exact hall v h1
          · have hlt2 : ¬(2 ≤ s.mem (uDegAddr c vb.1)) := fun h2' ↦ hc ⟨h2', heq⟩
            have hveq : v = ⟨vb.1, hv_lt⟩ := Fin.ext h2
            have hd_eq : s.mem (uDegAddr c vb.1) = (G.neighborSet ⟨vb.1, hv_lt⟩).ncard :=
              hdeg ⟨vb.1, hv_lt⟩
            rw [hveq, ← hd_eq]; omega)
    (n := c.n) (a := (0, c.n)) (s := s)
    ⟨rfl, by omega, Or.inr ⟨hn, fun v hv ↦ by omega⟩⟩
  rcases hinv.2.2 with ⟨hlt, hb, hge⟩ | ⟨heq, hall⟩
  · exact Or.inl ⟨hb, hb, hge⟩
  · refine Or.inr ⟨heq, fun v ↦ hall v ?_⟩
    have := hinv.2.1; omega

end Papers.arxiv_2303_03125
