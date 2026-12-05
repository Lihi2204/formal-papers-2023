module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elkaïoum M. Moutuou, Obaï B. K. Ali, Habib
   Benali, "Topology and spectral interconnectivities of higher-order multilayer networks",
   arXiv:2305.05860 (v1), https://arxiv.org/abs/2305.05860v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05860.Bicomplex
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.FinCases

/-!
# Multiplex Networks, Diffusion Bicomplexes, and Concrete Paper Bicomplexes

Multiplex networks on an ordered vertex set, diffusion crossimplicial bicomplexes `X^{s→t}`,
their `(0, 0)`-cross-edge bijection with `E_s` and layer-order asymmetry, downward-closed
generation from maximal pairs and cell generator lists, and concrete formalizations of the two
synthetic bicomplexes from the paper (the 14-node bicomplex of Figure 3 and the 12-node
kites-and-cones bicomplex of Figure 6).

## Main declarations

- `Papers.arxiv_2305_05860.Multiplex`, `Multiplex.toCrossMulticomplex`,
  `Papers.arxiv_2305_05860.diffusionBicomplex`,
  `Papers.arxiv_2305_05860.diffusionCellZeroZeroEquivEdgeSet`,
  `Papers.arxiv_2305_05860.diffusionBicomplex_ne_comm`,
  `Papers.arxiv_2305_05860.diffusionBicomplex_ne_swap`,
  `Papers.arxiv_2305_05860.diffusionBicomplex_literal_not_downward_closed_on_K3`.
- `Papers.arxiv_2305_05860.ofMaximalPairs`,
  `Papers.arxiv_2305_05860.ofGeneratedCells`.
- `Papers.arxiv_2305_05860.fig3Bicomplex`, `Papers.arxiv_2305_05860.fig3TopGraph`,
  `Papers.arxiv_2305_05860.fig3BotGraph`, `Papers.arxiv_2305_05860.fig3CrossEdges`,
  `Papers.arxiv_2305_05860.fig3CellZeroZeroEquiv`.
- `Papers.arxiv_2305_05860.fig6Bicomplex`, `Papers.arxiv_2305_05860.fig6TopGraph`,
  `Papers.arxiv_2305_05860.fig6BotGraph`, `Papers.arxiv_2305_05860.fig6CrossEdges`,
  `Papers.arxiv_2305_05860.fig6CellZeroZeroEquiv`.

## Source correspondence

- `mplex.tex:25-36`: multiplex networks `ℳ`, diffusion bicomplexes `X^{s→t}`, correspondence of
  `X^{s→t}_{0,0}` with `E_s`, and non-symmetry `X^{s→t} ≠ X^{t→s}`.
- `cross-hom.tex:172-253`: the 14-node synthetic 2-dimensional crossimplicial bicomplex
  `fig3Bicomplex`.
- `tikz/SI_kites_cones.tex:1-70` (`SI_cones_kites.tex`): the 12-node kites-and-cones
  crossimplicial bicomplex `fig6Bicomplex`.

## Formalization Notes

- `mplex.tex:30-34`: the `(0, 1)`-crossimplex condition for `X^{s→t}` omits the order
  constraints `i < j` and `i < k` required for its `(0, 0)`-crossfaces `({i}, {j})` and
  `({i}, {k})` to satisfy the stated `i < j` condition for `X^{s→t}_{0,0}`; formalized on the
  complete 2-layer multiplex on `Fin 3` in
  `diffusionBicomplex_literal_not_downward_closed_on_K3`.
- `cross-hom.tex:249`: the caption of Figure 3 omits the top intralayer edge `[v^1_3, v^1_4]`,
  which is drawn in the figure (`cross-hom.tex:221`) and used in the text (`cross-hom.tex:253`)
  for the cycle `v^1_2 - v^1_3 - v^1_4 - v^2_1 - v^1_2` and the count of 6 uncovered top edges;
  included in `fig3Bicomplex`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2305_05860

/-! ### 1. Multiplex networks and diffusion bicomplexes -/

section MultiplexSection

/-- A multiplex network `ℳ` indexed by `M` on a shared vertex type `V`: a family of simple
graphs `ℳ.graph s` on `V` for `s : M`. -/
@[ext]
structure Multiplex (M : Type*) (V : Type*) where
  /-- The intralayer simple graph `Γ^s` on `V` for layer `s`. -/
  graph : M → SimpleGraph V

/-- The complete multiplex on `M` and `V`, in which every layer is the complete graph `⊤`. -/
def completeMultiplex (M : Type*) (V : Type*) : Multiplex M V where
  graph := fun _ ↦ ⊤

/-- Layer evaluation of `completeMultiplex M V` is `⊤`. -/
@[simp, grind =]
theorem completeMultiplex_graph {M V : Type*} (s : M) :
    (completeMultiplex M V).graph s = ⊤ :=
  rfl

/-- The `2`-dimensional diffusion crossimplicial bicomplex `X^{s→t}` associated to a pair of
layers `(s, t)` in a multiplex `ℳ` on a linearly ordered vertex set `V`. -/
def diffusionBicomplex {M V : Type*} [LinearOrder V] (ℳ : Multiplex M V) (s t : M) :
    CrossBicomplex V V where
  simplices := {a |
    (a.1.Nonempty ∨ a.2.Nonempty) ∧
      (a.1.Nonempty → a.1.card = 1) ∧
      (a.2.Nonempty → a.2.card ≤ 2 ∧ (ℳ.graph t).IsClique (a.2 : Set V)) ∧
      ∀ i ∈ a.1, ∀ j ∈ a.2, i < j ∧ (ℳ.graph s).Adj i j}
  nonempty_of_mem h := h.1
  subset_mem {a b} h hb1 hb2 hbne := by
    refine ⟨hbne, fun hb1ne ↦ ?_, fun hb2ne ↦ ?_, fun i hi j hj ↦ h.2.2.2 i (hb1 hi) j (hb2 hj)⟩
    · have ha1ne : a.1.Nonempty := hb1ne.mono hb1
      have ha1card : a.1.card = 1 := h.2.1 ha1ne
      have hpos : 0 < b.1.card := Finset.card_pos.mpr hb1ne
      have hle : b.1.card ≤ a.1.card := Finset.card_le_card hb1
      omega
    · have ha2ne : a.2.Nonempty := hb2ne.mono hb2
      obtain ⟨ha2card, ha2cl⟩ := h.2.2.1 ha2ne
      exact ⟨(Finset.card_le_card hb2).trans ha2card, ha2cl.subset (Finset.coe_subset.mpr hb2)⟩
  inl_singleton_mem v := by
    refine ⟨Or.inl (singleton_nonempty v), fun _ ↦ card_singleton v, fun h ↦ ?_, fun _ _ _ h ↦ ?_⟩
    · simp at h
    · simp at h
  inr_singleton_mem v := by
    refine ⟨Or.inr (singleton_nonempty v), fun h ↦ ?_, fun _ ↦ ⟨by simp, by simp⟩, fun _ h ↦ ?_⟩
    · simp at h
    · simp at h

/-- Definitional characterization of `diffusionBicomplex`. -/
theorem diffusionBicomplex_def {M V : Type*} [LinearOrder V] (ℳ : Multiplex M V) (s t : M) :
    diffusionBicomplex ℳ s t =
      { simplices := {a |
          (a.1.Nonempty ∨ a.2.Nonempty) ∧
            (a.1.Nonempty → a.1.card = 1) ∧
            (a.2.Nonempty → a.2.card ≤ 2 ∧ (ℳ.graph t).IsClique (a.2 : Set V)) ∧
            ∀ i ∈ a.1, ∀ j ∈ a.2, i < j ∧ (ℳ.graph s).Adj i j}
        nonempty_of_mem := (diffusionBicomplex ℳ s t).nonempty_of_mem
        subset_mem := (diffusionBicomplex ℳ s t).subset_mem
        inl_singleton_mem := (diffusionBicomplex ℳ s t).inl_singleton_mem
        inr_singleton_mem := (diffusionBicomplex ℳ s t).inr_singleton_mem } :=
  rfl

/-- Membership characterization for `diffusionBicomplex ℳ s t`. -/
@[simp, grind =]
theorem mem_diffusionBicomplex_iff {M V : Type*} [LinearOrder V] {ℳ : Multiplex M V}
    {s t : M} {a : Finset V × Finset V} :
    a ∈ diffusionBicomplex ℳ s t ↔
      (a.1.Nonempty ∨ a.2.Nonempty) ∧
        (a.1.Nonempty → a.1.card = 1) ∧
        (a.2.Nonempty → a.2.card ≤ 2 ∧ (ℳ.graph t).IsClique (a.2 : Set V)) ∧
        ∀ i ∈ a.1, ∀ j ∈ a.2, i < j ∧ (ℳ.graph s).Adj i j :=
  Iff.rfl

/-- The crossimplicial multicomplex on `S ⊆ ℕ` formed by all diffusion bicomplexes
`diffusionBicomplex ℳ s t` for distinct `s ≠ t` in `S`. -/
def Multiplex.toCrossMulticomplex {S : Set ℕ} {V : Type*} [LinearOrder V]
    (ℳ : Multiplex S V) : CrossMulticomplex S where
  vertex _ := V
  bicomplex {s t} _ := diffusionBicomplex ℳ s t

/-- Vertex types of `ℳ.toCrossMulticomplex` equal `V`. -/
@[simp, grind =]
theorem Multiplex.toCrossMulticomplex_vertex {S : Set ℕ} {V : Type*} [LinearOrder V]
    (ℳ : Multiplex S V) (s : S) : ℳ.toCrossMulticomplex.vertex s = V :=
  rfl

/-- Pairwise bicomplexes of `ℳ.toCrossMulticomplex` equal `diffusionBicomplex ℳ s t`. -/
@[simp, grind =]
theorem Multiplex.toCrossMulticomplex_bicomplex {S : Set ℕ} {V : Type*} [LinearOrder V]
    (ℳ : Multiplex S V) {s t : S} (hst : s ≠ t) :
    ℳ.toCrossMulticomplex.bicomplex hst = diffusionBicomplex ℳ s t :=
  rfl

/-- The top intralayer complex of `diffusionBicomplex ℳ s t` is discrete (`⊥`). -/
@[simp]
theorem topComplex_diffusionBicomplex {M V : Type*} [LinearOrder V] (ℳ : Multiplex M V)
    (s t : M) : (diffusionBicomplex ℳ s t).topComplex = ⊥ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [CrossBicomplex.mem_topComplex_iff, mem_diffusionBicomplex_iff,
    TauCeti.AbstractSimplicialComplex.mem_bot]
  constructor
  · rintro ⟨hne, hcard, _, _⟩
    have hσne : σ.Nonempty := hne.resolve_right (by simp)
    exact Finset.card_eq_one.mp (hcard hσne)
  · rintro ⟨v, rfl⟩
    exact (diffusionBicomplex ℳ s t).inl_singleton_mem v

/-- The top intralayer graph of `diffusionBicomplex ℳ s t` is edgeless (`⊥`). -/
@[simp]
theorem topGraph_diffusionBicomplex {M V : Type*} [LinearOrder V] (ℳ : Multiplex M V)
    (s t : M) : (diffusionBicomplex ℳ s t).topGraph = ⊥ := by
  ext u v
  rw [CrossBicomplex.topGraph_adj, SimpleGraph.bot_adj, iff_false]
  rintro ⟨hne, hmem⟩
  have h1 := (mem_diffusionBicomplex_iff.mp hmem).2.1 (Finset.insert_nonempty u {v})
  rw [Finset.card_pair hne] at h1
  omega

/-- The bottom intralayer complex of `diffusionBicomplex ℳ s t` is the `1`-skeleton of the
Whitney clique complex of `ℳ.graph t` (vertices and edges of `Γ^t`). -/
@[simp]
theorem botComplex_diffusionBicomplex {M V : Type*} [LinearOrder V] (ℳ : Multiplex M V)
    (s t : M) :
    (diffusionBicomplex ℳ s t).botComplex = (ℳ.graph t).cliqueComplex.skeleton 1 := by
  refine SetLike.ext fun σ ↦ ?_
  rw [CrossBicomplex.mem_botComplex_iff, mem_diffusionBicomplex_iff,
    AbstractSimplicialComplex.mem_skeleton, SimpleGraph.mem_cliqueComplex_iff]
  constructor
  · rintro ⟨hne, _, hbot, _⟩
    have hσne : σ.Nonempty := hne.resolve_left (by simp)
    obtain ⟨hcard, hcl⟩ := hbot hσne
    exact ⟨⟨hσne, hcl⟩, hcard⟩
  · rintro ⟨⟨hσne, hcl⟩, hcard⟩
    refine ⟨Or.inr hσne, fun h ↦ by simp at h, fun _ ↦ ⟨hcard, hcl⟩, fun i hi ↦ by simp at hi⟩

/-- The bottom intralayer graph of `diffusionBicomplex ℳ s t` recovers `ℳ.graph t`. -/
@[simp]
theorem botGraph_diffusionBicomplex {M V : Type*} [LinearOrder V] (ℳ : Multiplex M V)
    (s t : M) : (diffusionBicomplex ℳ s t).botGraph = ℳ.graph t := by
  ext u v
  rw [CrossBicomplex.botGraph_adj]
  constructor
  · rintro ⟨hne, hmem⟩
    obtain ⟨_, hcl⟩ := (mem_diffusionBicomplex_iff.mp hmem).2.2.1 (Finset.insert_nonempty u {v})
    rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair] at hcl
    exact hcl hne
  · intro hadj
    refine ⟨hadj.ne, Or.inr (Finset.insert_nonempty u {v}), fun h ↦ by simp at h, fun _ ↦ ⟨?_, ?_⟩,
      fun _ h ↦ by simp at h⟩
    · rw [Finset.card_pair hadj.ne]
    · rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]; exact fun _ ↦ hadj

/-- Singleton cross-edge characterization in `diffusionBicomplex ℳ s t`. -/
theorem mem_diffusionBicomplex_pair_zero_zero_iff {M V : Type*} [LinearOrder V]
    {ℳ : Multiplex M V} {s t : M} {i j : V} :
    ({i}, {j}) ∈ diffusionBicomplex ℳ s t ↔ i < j ∧ (ℳ.graph s).Adj i j := by
  rw [mem_diffusionBicomplex_iff]
  constructor
  · rintro ⟨_, _, _, hadj⟩
    exact hadj i (mem_singleton_self i) j (mem_singleton_self j)
  · rintro ⟨hij, hadj⟩
    refine ⟨Or.inl (singleton_nonempty i), fun _ ↦ card_singleton i, fun _ ↦ ⟨by simp, by simp⟩,
      fun i' hi' j' hj' ↦ ?_⟩
    rw [mem_singleton] at hi' hj'
    subst hi'; subst hj'
    exact ⟨hij, hadj⟩

/-- Characterization of `(0, 0)`-crossimplices in `diffusionBicomplex ℳ s t`. -/
theorem mem_diffusionBicomplex_cell_zero_zero_iff {M V : Type*} [LinearOrder V]
    {ℳ : Multiplex M V} {s t : M} {a : Finset V × Finset V} :
    a ∈ (diffusionBicomplex ℳ s t).crossimplices 0 0 ↔
      ∃ i j : V, i < j ∧ (ℳ.graph s).Adj i j ∧ a = ({i}, {j}) := by
  rw [CrossBicomplex.mem_crossimplices_iff]
  constructor
  · rintro ⟨ha, h1, h2⟩
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : a.1.card = 1)
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (by omega : a.2.card = 1)
    have hpair : a = ({i}, {j}) := Prod.ext hi hj
    rw [hpair, mem_diffusionBicomplex_pair_zero_zero_iff] at ha
    exact ⟨i, j, ha.1, ha.2, hpair⟩
  · rintro ⟨i, j, hij, hadj, rfl⟩
    exact ⟨mem_diffusionBicomplex_pair_zero_zero_iff.mpr ⟨hij, hadj⟩, by simp, by simp⟩

/-- Canonical ordered pair `(min u v, max u v)` associated to `s(u, v) : Sym2 V`. -/
def sym2OrderedPair {V : Type*} [LinearOrder V] : Sym2 V → V × V :=
  Sym2.lift ⟨fun u v ↦ (min u v, max u v), fun u v ↦ Prod.ext (min_comm u v) (max_comm u v)⟩

/-- Evaluation of `sym2OrderedPair` on `s(u, v)`. -/
@[simp, grind =]
theorem sym2OrderedPair_mk {V : Type*} [LinearOrder V] (u v : V) :
    sym2OrderedPair s(u, v) = (min u v, max u v) :=
  Sym2.lift_mk ..

/-- Canonical bijection between `(0, 0)`-crossimplices of `diffusionBicomplex ℳ s t` and the
edge set of `ℳ.graph s` (confirming that `(0, 0)`-Laplacians of `X^{s→t}` are indexed over
`E_s`). -/
noncomputable def diffusionCellZeroZeroEquivEdgeSet {M V : Type*} [LinearOrder V]
    (ℳ : Multiplex M V) (s t : M) :
    (diffusionBicomplex ℳ s t).Cell 0 0 ≃ (ℳ.graph s).edgeSet where
  toFun a :=
    let p := (diffusionBicomplex ℳ s t).cellZeroZeroEquiv a
    ⟨s(p.1.1, p.1.2), (ℳ.graph s).mem_edgeSet.mpr
      ((mem_diffusionBicomplex_pair_zero_zero_iff.mp p.2).2)⟩
  invFun e :=
    let ij := sym2OrderedPair e.1
    ⟨({ij.1}, {ij.2}), by
      rcases e with ⟨e1, hed⟩
      induction e1 using Sym2.ind with
      | _ u v =>
        have hadj : (ℳ.graph s).Adj u v := (ℳ.graph s).mem_edgeSet.mp hed
        rw [show ij = (min u v, max u v) from sym2OrderedPair_mk u v]
        rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          exact mem_diffusionBicomplex_cell_zero_zero_iff.mpr ⟨u, v, hlt, hadj, rfl⟩
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
          exact mem_diffusionBicomplex_cell_zero_zero_iff.mpr ⟨v, u, hgt, hadj.symm, rfl⟩⟩
  left_inv a := by
    apply CrossBicomplex.Cell.ext
    set p := (diffusionBicomplex ℳ s t).cellZeroZeroEquiv a
    have ha : a.1 = ({p.1.1}, {p.1.2}) := (CrossBicomplex.cellZeroZeroEquiv_apply_eq_iff).mp rfl
    have hlt : p.1.1 < p.1.2 := (mem_diffusionBicomplex_pair_zero_zero_iff.mp p.2).1
    change ({(sym2OrderedPair s(p.1.1, p.1.2)).1}, {(sym2OrderedPair s(p.1.1, p.1.2)).2}) = a.1
    rw [sym2OrderedPair_mk, min_eq_left hlt.le, max_eq_right hlt.le, ← ha]
  right_inv e := by
    apply Subtype.ext
    rcases e with ⟨e1, hed⟩
    induction e1 using Sym2.ind with
    | _ u v =>
      have hstep : ({(sym2OrderedPair s(u, v)).1}, {(sym2OrderedPair s(u, v)).2}) =
          (({min u v}, {max u v}) : Finset V × Finset V) := by rw [sym2OrderedPair_mk]
      have hadj : (ℳ.graph s).Adj u v := (ℳ.graph s).mem_edgeSet.mp hed
      have hmem : ({min u v}, {max u v}) ∈ (diffusionBicomplex ℳ s t).crossimplices 0 0 := by
        rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          exact mem_diffusionBicomplex_cell_zero_zero_iff.mpr ⟨u, v, hlt, hadj, rfl⟩
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
          exact mem_diffusionBicomplex_cell_zero_zero_iff.mpr ⟨v, u, hgt, hadj.symm, rfl⟩
      let p := (diffusionBicomplex ℳ s t).cellZeroZeroEquiv
        ⟨({(sym2OrderedPair s(u, v)).1}, {(sym2OrderedPair s(u, v)).2}), hstep ▸ hmem⟩
      have heqv : p.1 = (min u v, max u v) :=
        (CrossBicomplex.cellZeroZeroEquiv_apply_eq_iff).mpr hstep
      change s(p.1.1, p.1.2) = s(u, v)
      rw [heqv]
      rcases le_total u v with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap]

/-- Forward evaluation of `diffusionCellZeroZeroEquivEdgeSet` maps `({i}, {j})` to `s(i, j)`. -/
@[simp, grind =]
theorem diffusionCellZeroZeroEquivEdgeSet_apply {M V : Type*} [LinearOrder V]
    (ℳ : Multiplex M V) (s t : M) (a : (diffusionBicomplex ℳ s t).Cell 0 0) :
    (diffusionCellZeroZeroEquivEdgeSet ℳ s t a).1 =
      s(((diffusionBicomplex ℳ s t).cellZeroZeroEquiv a).1.1,
        ((diffusionBicomplex ℳ s t).cellZeroZeroEquiv a).1.2) :=
  rfl

/-- Inverse evaluation of `diffusionCellZeroZeroEquivEdgeSet` on `s(u, v)` yields
`({min u v}, {max u v})`. -/
@[simp, grind =]
theorem diffusionCellZeroZeroEquivEdgeSet_symm_apply {M V : Type*} [LinearOrder V]
    (ℳ : Multiplex M V) (s t : M) {u v : V} (he : s(u, v) ∈ (ℳ.graph s).edgeSet) :
    ((diffusionCellZeroZeroEquivEdgeSet ℳ s t).symm ⟨s(u, v), he⟩).1 =
      (({min u v}, {max u v}) : Finset V × Finset V) := by
  change ({(sym2OrderedPair s(u, v)).1}, {(sym2OrderedPair s(u, v)).2}) =
    (({min u v}, {max u v}) : Finset V × Finset V)
  rw [sym2OrderedPair_mk]

/-- Pair characterization of `(0, 1)`-cells `({i}, {j, k})` in `diffusionBicomplex ℳ s t`. -/
theorem mem_diffusionBicomplex_pair_zero_one_iff {M V : Type*} [LinearOrder V]
    {ℳ : Multiplex M V} {s t : M} {i j k : V} (hjk : j ≠ k) :
    ({i}, {j, k}) ∈ diffusionBicomplex ℳ s t ↔
      i < j ∧ i < k ∧ (ℳ.graph s).Adj i j ∧ (ℳ.graph s).Adj i k ∧ (ℳ.graph t).Adj j k := by
  rw [mem_diffusionBicomplex_iff]
  constructor
  · rintro ⟨_, _, hbot, hadj⟩
    obtain ⟨_, hcl⟩ := hbot (insert_nonempty j {k})
    rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair] at hcl
    have hij := hadj i (mem_singleton_self i) j (mem_insert_self j {k})
    have hik := hadj i (mem_singleton_self i) k (mem_insert_of_mem (mem_singleton_self k))
    exact ⟨hij.1, hik.1, hij.2, hik.2, hcl hjk⟩
  · rintro ⟨hij, hik, hasij, hasik, hatjk⟩
    refine ⟨Or.inl (singleton_nonempty i), fun _ ↦ card_singleton i, fun _ ↦ ⟨?_, ?_⟩, ?_⟩
    · rw [card_pair hjk]
    · rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]; exact fun _ ↦ hatjk
    · intro i' hi' x hx
      rw [mem_singleton] at hi'; subst hi'
      rcases mem_insert.mp hx with rfl | hx'
      · exact ⟨hij, hasij⟩
      · rw [mem_singleton] at hx'; subst hx'; exact ⟨hik, hasik⟩

/-- Characterization of `(0, 1)`-crossimplices in `diffusionBicomplex ℳ s t`. -/
theorem mem_diffusionBicomplex_cell_zero_one_iff {M V : Type*} [LinearOrder V]
    {ℳ : Multiplex M V} {s t : M} {a : Finset V × Finset V} :
    a ∈ (diffusionBicomplex ℳ s t).crossimplices 0 1 ↔
      ∃ i j k : V, j ≠ k ∧ i < j ∧ i < k ∧
        (ℳ.graph s).Adj i j ∧ (ℳ.graph s).Adj i k ∧ (ℳ.graph t).Adj j k ∧ a = ({i}, {j, k}) := by
  rw [CrossBicomplex.mem_crossimplices_iff]
  constructor
  · rintro ⟨ha, h1, h2⟩
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : a.1.card = 1)
    obtain ⟨j, k, hjk, hjkset⟩ := Finset.card_eq_two.mp (by omega : a.2.card = 2)
    have hpair : a = ({i}, {j, k}) := Prod.ext hi hjkset
    rw [hpair, mem_diffusionBicomplex_pair_zero_one_iff hjk] at ha
    exact ⟨i, j, k, hjk, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, hpair⟩
  · rintro ⟨i, j, k, hjk, hij, hik, hasij, hasik, hatjk, rfl⟩
    exact ⟨(mem_diffusionBicomplex_pair_zero_one_iff hjk).mpr ⟨hij, hik, hasij, hasik, hatjk⟩,
      by simp, by simp [Finset.card_pair hjk]⟩

/-- Every `(k, l)`-cell type of `diffusionBicomplex ℳ s t` is empty whenever `1 ≤ k`. -/
theorem isEmpty_diffusionBicomplex_cell_of_one_le_fst {M V : Type*} [LinearOrder V]
    (ℳ : Multiplex M V) (s t : M) {k l : ℤ} (hk : 1 ≤ k) :
    IsEmpty ((diffusionBicomplex ℳ s t).Cell k l) :=
  ⟨fun a ↦ by
    have := (mem_diffusionBicomplex_iff.mp a.2.1).2.1
      (Finset.card_pos.mp (by have := a.2.2.1; omega))
    have := a.2.2.1; omega⟩

/-- The `(1, 0)`-cell type `X^{s→t}_{1,0}` of `diffusionBicomplex ℳ s t` is empty. -/
theorem isEmpty_diffusionBicomplex_cell_one_zero {M V : Type*} [LinearOrder V]
    (ℳ : Multiplex M V) (s t : M) :
    IsEmpty ((diffusionBicomplex ℳ s t).Cell 1 0) :=
  isEmpty_diffusionBicomplex_cell_of_one_le_fst ℳ s t le_rfl

/-- All higher top intralayer cell types `X^{s→t}_{k+1,-1}` of `diffusionBicomplex ℳ s t` are
empty. -/
theorem isEmpty_diffusionBicomplex_cell_nat_succ_neg_one {M V : Type*} [LinearOrder V]
    (ℳ : Multiplex M V) (s t : M) (k : ℕ) :
    IsEmpty ((diffusionBicomplex ℳ s t).Cell ((k + 1 : ℕ) : ℤ) (-1)) :=
  isEmpty_diffusionBicomplex_cell_of_one_le_fst ℳ s t (by omega)

/-- Every `(k, l)`-cell type of `diffusionBicomplex ℳ s t` is empty whenever `2 ≤ l`. -/
theorem isEmpty_diffusionBicomplex_cell_of_two_le_snd {M V : Type*} [LinearOrder V]
    (ℳ : Multiplex M V) (s t : M) {k l : ℤ} (hl : 2 ≤ l) :
    IsEmpty ((diffusionBicomplex ℳ s t).Cell k l) :=
  ⟨fun a ↦ by
    have := ((mem_diffusionBicomplex_iff.mp a.2.1).2.2.1
      (Finset.card_pos.mp (by have := a.2.2.2; omega))).1
    have := a.2.2.2; omega⟩

/-- Every crossimplex of `diffusionBicomplex ℳ s t` has at most `3` vertices in total (so
`diffusionBicomplex ℳ s t` is at most `2`-dimensional). -/
theorem card_le_three_of_mem_diffusionBicomplex {M V : Type*} [LinearOrder V]
    {ℳ : Multiplex M V} {s t : M} {a : Finset V × Finset V}
    (ha : a ∈ diffusionBicomplex ℳ s t) : a.1.card + a.2.card ≤ 3 := by
  rw [mem_diffusionBicomplex_iff] at ha
  have h1 : a.1.card ≤ 1 := by
    by_cases hne : a.1.Nonempty
    · exact (ha.2.1 hne).le
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  have h2 : a.2.card ≤ 2 := by
    by_cases hne : a.2.Nonempty
    · exact (ha.2.2.1 hne).1
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  omega

/-- `diffusionBicomplex ℳ s t = diffusionBicomplex ℳ t s` if and only if `ℳ.graph s = ℳ.graph t`. -/
theorem diffusionBicomplex_eq_comm_iff {M V : Type*} [LinearOrder V] (ℳ : Multiplex M V)
    (s t : M) :
    diffusionBicomplex ℳ s t = diffusionBicomplex ℳ t s ↔ ℳ.graph s = ℳ.graph t := by
  constructor
  · intro h; simpa [botGraph_diffusionBicomplex] using (congrArg CrossBicomplex.botGraph h).symm
  · intro h; ext a; simp only [CrossBicomplex.mem_simplices_iff, mem_diffusionBicomplex_iff, h]

/-- Non-symmetry of diffusion bicomplexes: if `E_s ≠ E_t`, then `X^{s→t} ≠ X^{t→s}`. -/
theorem diffusionBicomplex_ne_comm {M V : Type*} [LinearOrder V] (ℳ : Multiplex M V)
    {s t : M} (h : (ℳ.graph s).edgeSet ≠ (ℳ.graph t).edgeSet) :
    diffusionBicomplex ℳ s t ≠ diffusionBicomplex ℳ t s := fun heq ↦
  h (SimpleGraph.edgeSet_inj.mpr ((diffusionBicomplex_eq_comm_iff ℳ s t).mp heq))

/-- Non-symmetry of diffusion bicomplexes under `ℳ.graph s ≠ ℳ.graph t`. -/
theorem diffusionBicomplex_ne_of_graph_ne {M V : Type*} [LinearOrder V] (ℳ : Multiplex M V)
    {s t : M} (h : ℳ.graph s ≠ ℳ.graph t) :
    diffusionBicomplex ℳ s t ≠ diffusionBicomplex ℳ t s :=
  fun heq ↦ h ((diffusionBicomplex_eq_comm_iff ℳ s t).mp heq)

/-- A diffusion bicomplex `X^{s→t}` is not the layer-swap `(X^{t→s}).swap` whenever `ℳ.graph s`
has at least one edge. -/
theorem diffusionBicomplex_ne_swap {M V : Type*} [LinearOrder V] (ℳ : Multiplex M V)
    {s t : M} (hs : ℳ.graph s ≠ ⊥) :
    diffusionBicomplex ℳ s t ≠ (diffusionBicomplex ℳ t s).swap := by
  intro h
  have ht := congrArg CrossBicomplex.topGraph h
  have hswap : ((diffusionBicomplex ℳ t s).swap).topGraph = (diffusionBicomplex ℳ t s).botGraph :=
    rfl
  rw [topGraph_diffusionBicomplex, hswap, botGraph_diffusionBicomplex] at ht
  exact hs ht.symm

/-- Counterexample on the complete `2`-layer multiplex on `Fin 3` (`completeMultiplex (Fin 2)
(Fin 3)`): without the order conditions `i < j` and `i < k` on `(0, 1)`-crossimplices, the triple
`({2}, {0, 1})` satisfies the literal adjacency condition for a `(0, 1)`-crossimplex while its
bottom crossface `({2}, {0})` fails `2 < 0` for `(0, 0)`-crossimplices, so no `CrossBicomplex` can
have those exact `(0, 0)` and `(0, 1)` cell sets. -/
theorem diffusionBicomplex_literal_not_downward_closed_on_K3 :
    let ℳ := completeMultiplex (Fin 2) (Fin 3)
    let lit00 : Finset (Fin 3) × Finset (Fin 3) → Prop :=
      fun a ↦ ∃ i j : Fin 3, i < j ∧ (ℳ.graph 0).Adj i j ∧ a = ({i}, {j})
    let lit01 : Finset (Fin 3) × Finset (Fin 3) → Prop :=
      fun a ↦ ∃ i j k : Fin 3, j ≠ k ∧
        (ℳ.graph 0).Adj i j ∧ (ℳ.graph 0).Adj i k ∧ (ℳ.graph 1).Adj j k ∧ a = ({i}, {j, k})
    lit01 ({2}, {0, 1}) ∧ ¬ lit00 ({2}, {0}) ∧
      ¬ ∃ X : CrossBicomplex (Fin 3) (Fin 3),
        (∀ a, a ∈ X.crossimplices 0 0 ↔ lit00 a) ∧
          (∀ a, a ∈ X.crossimplices 0 1 ↔ lit01 a) := by
  intro ℳ lit00 lit01
  have h01 : lit01 ({2}, {0, 1}) := ⟨2, 0, 1, by decide, by simp [ℳ], by simp [ℳ], by simp [ℳ], rfl⟩
  have h00 : ¬ lit00 ({2}, {0}) := by
    rintro ⟨i, j, hij, _, heq⟩
    have hi : i = 2 := Finset.singleton_injective (congrArg Prod.fst heq).symm
    have hj : j = 0 := Finset.singleton_injective (congrArg Prod.snd heq).symm
    subst hi; subst hj; exact absurd hij (by decide)
  refine ⟨h01, h00, ?_⟩
  rintro ⟨X, hX00, hX01⟩
  have hmem01 : ({2}, {0, 1}) ∈ X := ((hX01 ({2}, {0, 1})).mpr h01).1
  have hmem00 : ({2}, {0}) ∈ X := X.subset_mem hmem01 (Finset.Subset.refl _)
    (Finset.singleton_subset_iff.mpr (by simp)) (Or.inl (singleton_nonempty 2))
  exact h00 ((hX00 ({2}, {0})).mp ⟨hmem00, by simp, by simp⟩)

end MultiplexSection

/-! ### 2. Downward-closed CSBs generated from maximal pairs and cell lists -/

section GeneratedCSB

/-- The smallest crossimplicial bicomplex on `(V₁, V₂)` containing all nonempty pairs in `S`. -/
def ofMaximalPairs {V₁ V₂ : Type*} (S : Set (Finset V₁ × Finset V₂)) : CrossBicomplex V₁ V₂ where
  simplices := {a |
    (a.1.Nonempty ∨ a.2.Nonempty) ∧
      ((∃ p ∈ S, a.1 ⊆ p.1 ∧ a.2 ⊆ p.2) ∨ a.1.card + a.2.card = 1)}
  nonempty_of_mem h := h.1
  subset_mem {a b} h hb1 hb2 hbne := by
    refine ⟨hbne, ?_⟩
    rcases h.2 with ⟨p, hp, hp1, hp2⟩ | hcard
    · exact Or.inl ⟨p, hp, hb1.trans hp1, hb2.trans hp2⟩
    · refine Or.inr ?_
      have hle : b.1.card + b.2.card ≤ a.1.card + a.2.card :=
        Nat.add_le_add (Finset.card_le_card hb1) (Finset.card_le_card hb2)
      have hpos : 1 ≤ b.1.card + b.2.card := by
        rcases hbne with h1 | h2
        · have := Finset.card_pos.mpr h1; omega
        · have := Finset.card_pos.mpr h2; omega
      omega
  inl_singleton_mem v := ⟨Or.inl (singleton_nonempty v), Or.inr (by simp)⟩
  inr_singleton_mem v := ⟨Or.inr (singleton_nonempty v), Or.inr (by simp)⟩

/-- Definitional characterization of `ofMaximalPairs`. -/
theorem ofMaximalPairs_def {V₁ V₂ : Type*} (S : Set (Finset V₁ × Finset V₂)) :
    ofMaximalPairs S =
      { simplices := {a |
          (a.1.Nonempty ∨ a.2.Nonempty) ∧
            ((∃ p ∈ S, a.1 ⊆ p.1 ∧ a.2 ⊆ p.2) ∨ a.1.card + a.2.card = 1)}
        nonempty_of_mem := (ofMaximalPairs S).nonempty_of_mem
        subset_mem := (ofMaximalPairs S).subset_mem
        inl_singleton_mem := (ofMaximalPairs S).inl_singleton_mem
        inr_singleton_mem := (ofMaximalPairs S).inr_singleton_mem } :=
  rfl

private theorem card_add_card_eq_one_iff {V₁ V₂ : Type*} {a : Finset V₁ × Finset V₂} :
    a.1.card + a.2.card = 1 ↔ (∃ v : V₁, a = ({v}, ∅)) ∨ (∃ v : V₂, a = (∅, {v})) := by
  constructor
  · intro h
    have hsplit : a.1.card = 1 ∨ a.1.card = 0 := by omega
    rcases hsplit with hc1 | hc0
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1
      have h2 : a.2 = ∅ := Finset.card_eq_zero.mp (by omega)
      exact Or.inl ⟨v, Prod.ext hv h2⟩
    · have h1 : a.1 = ∅ := Finset.card_eq_zero.mp hc0
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : a.2.card = 1)
      exact Or.inr ⟨v, Prod.ext h1 hv⟩
  · rintro (⟨v, rfl⟩ | ⟨v, rfl⟩) <;> simp

/-- Cardinality-based membership characterization for `ofMaximalPairs S`. -/
theorem mem_ofMaximalPairs_card_iff {V₁ V₂ : Type*} {S : Set (Finset V₁ × Finset V₂)}
    {a : Finset V₁ × Finset V₂} :
    a ∈ ofMaximalPairs S ↔
      (a.1.Nonempty ∨ a.2.Nonempty) ∧
        ((∃ p ∈ S, a.1 ⊆ p.1 ∧ a.2 ⊆ p.2) ∨ a.1.card + a.2.card = 1) :=
  Iff.rfl

/-- Membership characterization for `ofMaximalPairs S`. -/
@[simp, grind =]
theorem mem_ofMaximalPairs_iff {V₁ V₂ : Type*} {S : Set (Finset V₁ × Finset V₂)}
    {a : Finset V₁ × Finset V₂} :
    a ∈ ofMaximalPairs S ↔
      (a.1.Nonempty ∨ a.2.Nonempty) ∧
        ((∃ p ∈ S, a.1 ⊆ p.1 ∧ a.2 ⊆ p.2) ∨
          (∃ v : V₁, a = ({v}, ∅)) ∨ (∃ v : V₂, a = (∅, {v}))) := by
  rw [mem_ofMaximalPairs_card_iff, card_add_card_eq_one_iff]

/-- Every nonempty pair in `S` belongs to `ofMaximalPairs S`. -/
theorem subset_ofMaximalPairs {V₁ V₂ : Type*} {S : Set (Finset V₁ × Finset V₂)}
    {p : Finset V₁ × Finset V₂} (hp : p ∈ S) (hne : p.1.Nonempty ∨ p.2.Nonempty) :
    p ∈ ofMaximalPairs S :=
  (mem_ofMaximalPairs_card_iff).mpr
    ⟨hne, Or.inl ⟨p, hp, Finset.Subset.refl _, Finset.Subset.refl _⟩⟩

/-- Universal property of `ofMaximalPairs S`: it is the smallest CSB containing all nonempty pairs
in `S`. -/
theorem ofMaximalPairs_le_iff {V₁ V₂ : Type*} {S : Set (Finset V₁ × Finset V₂)}
    {X : CrossBicomplex V₁ V₂} :
    ofMaximalPairs S ≤ X ↔ ∀ p ∈ S, p.1.Nonempty ∨ p.2.Nonempty → p ∈ X := by
  constructor
  · exact fun h p hp hne ↦ h (subset_ofMaximalPairs hp hne)
  · intro h a ha
    rw [CrossBicomplex.mem_simplices_iff, mem_ofMaximalPairs_iff] at ha
    rcases ha with ⟨hne, ⟨p, hp, hp1, hp2⟩ | (⟨v, rfl⟩ | ⟨v, rfl⟩)⟩
    · exact X.subset_mem (h p hp (hne.elim (fun h1 ↦ Or.inl (h1.mono hp1))
        (fun h2 ↦ Or.inr (h2.mono hp2)))) hp1 hp2 hne
    · exact X.inl_singleton_mem v
    · exact X.inr_singleton_mem v

/-- The crossimplicial bicomplex generated by a finite list `L` of maximal crossimplices. -/
def ofGeneratedCells {V₁ V₂ : Type*} (L : List (Finset V₁ × Finset V₂)) : CrossBicomplex V₁ V₂ :=
  ofMaximalPairs {p | p ∈ L}

/-- Definitional characterization of `ofGeneratedCells`. -/
theorem ofGeneratedCells_def {V₁ V₂ : Type*} (L : List (Finset V₁ × Finset V₂)) :
    ofGeneratedCells L = ofMaximalPairs {p | p ∈ L} := rfl

/-- Membership characterization for `ofGeneratedCells L`. -/
@[simp, grind =]
theorem mem_ofGeneratedCells_iff {V₁ V₂ : Type*} {L : List (Finset V₁ × Finset V₂)}
    {a : Finset V₁ × Finset V₂} :
    a ∈ ofGeneratedCells L ↔
      (a.1.Nonempty ∨ a.2.Nonempty) ∧
        (a.1.card + a.2.card = 1 ∨ ∃ p ∈ L, a.1 ⊆ p.1 ∧ a.2 ⊆ p.2) := by
  rw [ofGeneratedCells_def, mem_ofMaximalPairs_card_iff]
  exact and_congr_right fun _ ↦ or_comm

/-- Computable decidability of membership in `ofGeneratedCells L` when vertices have decidable
equality. -/
instance instDecidableMemOfGeneratedCells {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (L : List (Finset V₁ × Finset V₂)) : DecidablePred (· ∈ ofGeneratedCells L) := fun a ↦
  decidable_of_iff ((a.1.Nonempty ∨ a.2.Nonempty) ∧
      (a.1.card + a.2.card = 1 ∨ L.any (fun p ↦ decide (a.1 ⊆ p.1 ∧ a.2 ⊆ p.2))))
    (by dsimp only; rw [mem_ofGeneratedCells_iff]; simp [List.any_eq_true])

private theorem mem_ofGeneratedCells_of_two_le_card {V₁ V₂ : Type*}
    {L : List (Finset V₁ × Finset V₂)} {a : Finset V₁ × Finset V₂}
    (ha : a ∈ ofGeneratedCells L) (hcard : 2 ≤ a.1.card + a.2.card) :
    ∃ p ∈ L, a.1 ⊆ p.1 ∧ a.2 ⊆ p.2 := by
  rcases (mem_ofGeneratedCells_iff.mp ha).2 with h1 | hgen
  · omega
  · exact hgen

private theorem isEmpty_cell_of_card_le_three_ofGeneratedCells {V₁ V₂ : Type*}
    {L : List (Finset V₁ × Finset V₂)} (hL : ∀ p ∈ L, p.1.card + p.2.card ≤ 3)
    {k l : ℤ} (hkl : 2 ≤ k + l) :
    IsEmpty ((ofGeneratedCells L).Cell k l) :=
  ⟨fun a ↦ by
    have := a.2.2.1; have := a.2.2.2
    obtain ⟨p, hpL, hp1, hp2⟩ := mem_ofGeneratedCells_of_two_le_card a.2.1 (by omega)
    have := hL p hpL; have := Finset.card_le_card hp1; have := Finset.card_le_card hp2
    omega⟩

private theorem mem_crossimplices_ofGeneratedCells_exact {V₁ V₂ : Type*}
    {L M : List (Finset V₁ × Finset V₂)} {c₁ c₂ : ℕ} (hc : 2 ≤ c₁ + c₂)
    (hL : ∀ p ∈ L, c₁ ≤ p.1.card ∧ c₂ ≤ p.2.card → p ∈ M ∧ p.1.card = c₁ ∧ p.2.card = c₂)
    (hM : ∀ m ∈ M, m ∈ L ∧ m.1.card = c₁ ∧ m.2.card = c₂)
    {a : Finset V₁ × Finset V₂} :
    a ∈ (ofGeneratedCells L).crossimplices ((c₁ : ℤ) - 1) ((c₂ : ℤ) - 1) ↔ a ∈ M := by
  rw [CrossBicomplex.mem_crossimplices_iff]
  constructor
  · rintro ⟨ha, h1, h2⟩
    have ha1 : a.1.card = c₁ := by omega
    have ha2 : a.2.card = c₂ := by omega
    obtain ⟨p, hpL, hp1, hp2⟩ := mem_ofGeneratedCells_of_two_le_card ha (by omega)
    obtain ⟨hpM, hpc1, hpc2⟩ :=
      hL p hpL ⟨ha1 ▸ Finset.card_le_card hp1, ha2 ▸ Finset.card_le_card hp2⟩
    exact (Prod.ext (Finset.eq_of_subset_of_card_le hp1 (by omega))
      (Finset.eq_of_subset_of_card_le hp2 (by omega)) : a = p) ▸ hpM
  · intro haM
    obtain ⟨haL, ha1, ha2⟩ := hM a haM
    have hne : a.1.Nonempty ∨ a.2.Nonempty := (by omega : 0 < a.1.card ∨ 0 < a.2.card).elim
      (fun h ↦ Or.inl (Finset.card_pos.mp h)) (fun h ↦ Or.inr (Finset.card_pos.mp h))
    refine ⟨mem_ofGeneratedCells_iff.mpr ⟨hne, Or.inr ⟨a, haL, Finset.Subset.refl _,
      Finset.Subset.refl _⟩⟩, by omega, by omega⟩

/-- Equivalence between `{x : α // x ∈ L}` and `Fin L.length` for a duplicate-free list `L`. -/
def listSubtypeEquivFin {α : Type*} [DecidableEq α] (L : List α) (hnd : L.Nodup) :
    {x : α // x ∈ L} ≃ Fin L.length where
  toFun x := ⟨L.idxOf x.1, List.idxOf_lt_length_of_mem x.2⟩
  invFun i := ⟨L[i], List.getElem_mem ..⟩
  left_inv x := Subtype.ext (List.getElem_idxOf _)
  right_inv i :=
    Fin.ext (hnd.getElem_inj_iff.mp (List.getElem_idxOf
      (List.idxOf_lt_length_of_mem (List.getElem_mem i.isLt))))

/-- Equivalence between `(1, -1)`-cells of a CSB `X` and the edge set of `X.topGraph`. -/
noncomputable def cellOneNegOneEquivEdgeSet {V₁ V₂ : Type*} [DecidableEq V₁]
    (X : CrossBicomplex V₁ V₂) : X.Cell 1 (-1) ≃ X.topGraph.edgeSet where
  toFun a := by
    classical
    let h := Finset.card_eq_two.mp (by have := a.2.2.1; omega : a.1.1.card = 2)
    have huv : h.choose ≠ h.choose_spec.choose ∧ a.1.1 = {h.choose, h.choose_spec.choose} :=
      h.choose_spec.choose_spec
    have hc2 : a.1.2 = ∅ := Finset.card_eq_zero.mp (by have := a.2.2.2; omega)
    have hp : ({h.choose, h.choose_spec.choose}, (∅ : Finset V₂)) = a.1 :=
      Prod.ext huv.2.symm hc2.symm
    exact ⟨s(h.choose, h.choose_spec.choose),
      X.topGraph.mem_edgeSet.mpr (CrossBicomplex.topGraph_adj.mpr ⟨huv.1, hp.symm ▸ a.2.1⟩)⟩
  invFun e :=
    let p : Finset V₁ × Finset V₂ := Sym2.lift
      ⟨fun u v ↦ ({u, v}, ∅), fun u v ↦ Prod.ext (Finset.pair_comm u v) rfl⟩ e.1
    ⟨p, by
      rcases e with ⟨e1, hed⟩
      induction e1 using Sym2.ind with
      | _ u v =>
        have hadj := CrossBicomplex.topGraph_adj.mp (X.topGraph.mem_edgeSet.mp hed)
        rw [show p = ({u, v}, ∅) from Sym2.lift_mk ..]
        exact ⟨hadj.2, by simp [Finset.card_pair hadj.1], by simp⟩⟩
  left_inv a := by
    classical
    apply CrossBicomplex.Cell.ext
    let h := Finset.card_eq_two.mp (by have := a.2.2.1; omega : a.1.1.card = 2)
    have hc2 : a.1.2 = ∅ := Finset.card_eq_zero.mp (by have := a.2.2.2; omega)
    dsimp only; rw [Sym2.lift_mk]
    exact Prod.ext h.choose_spec.choose_spec.2.symm hc2.symm
  right_inv e := by
    classical
    apply Subtype.ext
    rcases e with ⟨e1, hed⟩
    induction e1 using Sym2.ind with
    | _ u v =>
      have hadj := CrossBicomplex.topGraph_adj.mp (X.topGraph.mem_edgeSet.mp hed)
      have hmem : ({u, v}, (∅ : Finset V₂)) ∈ X.crossimplices 1 (-1) :=
        ⟨hadj.2, by simp [Finset.card_pair hadj.1], by simp⟩
      let a : X.Cell 1 (-1) :=
        ⟨Sym2.lift ⟨fun x y ↦ ({x, y}, ∅), fun x y ↦ Prod.ext (Finset.pair_comm x y) rfl⟩ s(u, v),
          by rw [Sym2.lift_mk]; exact hmem⟩
      have ha1 : a.1.1 = {u, v} := by dsimp only [a]; rw [Sym2.lift_mk]
      let hex := Finset.card_eq_two.mp (by rw [ha1, Finset.card_pair hadj.1] : a.1.1.card = 2)
      let u' := hex.choose
      let v' := hex.choose_spec.choose
      have hpair : ({u', v'} : Finset V₁) = {u, v} := hex.choose_spec.choose_spec.2.symm.trans ha1
      have hsym : s(u', v') = s(u, v) := by
        rw [Finset.Subset.antisymm_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff,
          Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton] at hpair
        rcases hpair with ⟨⟨hu' | hu', hv' | hv'⟩, ⟨hu | hu, hv | hv⟩⟩ <;>
          first
          | exact absurd (hu'.trans hv'.symm) hex.choose_spec.choose_spec.1
          | exact absurd (hu.trans hv.symm) hadj.1
          | exact Sym2.eq_iff.mpr (Or.inl ⟨hu', hv'⟩)
          | exact Sym2.eq_iff.mpr (Or.inr ⟨hu', hv'⟩)
      exact hsym

/-- Equivalence between `(-1, 1)`-cells of a CSB `X` and the edge set of `X.botGraph`. -/
noncomputable def cellNegOneOneEquivEdgeSet {V₁ V₂ : Type*} [DecidableEq V₂]
    (X : CrossBicomplex V₁ V₂) : X.Cell (-1) 1 ≃ X.botGraph.edgeSet :=
  let eswap : X.Cell (-1) 1 ≃ X.swap.Cell 1 (-1) :=
    { toFun := fun a ↦ ⟨(a.1.2, a.1.1), a.2.1, a.2.2.2, a.2.2.1⟩
      invFun := fun b ↦ ⟨(b.1.2, b.1.1), b.2.1, b.2.2.2, b.2.2.1⟩
      left_inv := fun _ ↦ CrossBicomplex.Cell.ext rfl
      right_inv := fun _ ↦ CrossBicomplex.Cell.ext rfl }
  eswap.trans (cellOneNegOneEquivEdgeSet X.swap)

private theorem nat_card_fromEdgeSet_eq_length {V : Type*}
    (L : List (Sym2 V)) (hnd : L.Nodup) (hdiag : ∀ e ∈ L, ¬ e.IsDiag) :
    Nat.card (SimpleGraph.fromEdgeSet {e | e ∈ L}).edgeSet = L.length := by
  classical
  have heq : (SimpleGraph.fromEdgeSet {e | e ∈ L}).edgeSet = {e | e ∈ L} := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Sym2.mem_diagSet]
    exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, hdiag e he⟩⟩
  rw [heq]
  exact (Nat.card_congr (listSubtypeEquivFin L hnd)).trans (Nat.card_fin L.length)

/-- Characterization of `(0, 0)`-crossimplices when `(0, 0)`-pairs match a list `E`. -/
theorem mem_cell_zero_zero_iff_list {V₁ V₂ : Type*}
    (X : CrossBicomplex V₁ V₂) (E : List (V₁ × V₂))
    (hiff : ∀ u v, ({u}, {v}) ∈ X ↔ (u, v) ∈ E) {a : Finset V₁ × Finset V₂} :
    a ∈ X.crossimplices 0 0 ↔ ∃ p ∈ E, a = ({p.1}, {p.2}) := by
  rw [CrossBicomplex.mem_crossimplices_iff]
  constructor
  · rintro ⟨ha, h1, h2⟩
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : a.1.card = 1)
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : a.2.card = 1)
    have hpair : a = ({u}, {v}) := Prod.ext hu hv
    rw [hpair, hiff] at ha
    exact ⟨(u, v), ha, hpair⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(hiff p.1 p.2).mpr hp, by simp, by simp⟩

/-- Canonical bijection between `X.Cell 0 0` and `Fin E.length` when `(0, 0)`-cross-edges
match a duplicate-free list `E`. -/
noncomputable def cellZeroZeroEquivFin {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (X : CrossBicomplex V₁ V₂) (E : List (V₁ × V₂)) (hnd : E.Nodup)
    (hiff : ∀ u v, ({u}, {v}) ∈ X ↔ (u, v) ∈ E) : X.Cell 0 0 ≃ Fin E.length where
  toFun a :=
    let p := X.cellZeroZeroEquiv a
    ⟨E.idxOf p.1, List.idxOf_lt_length_of_mem ((hiff p.1.1 p.1.2).mp p.2)⟩
  invFun i :=
    ⟨({E[i].1}, {E[i].2}),
      (mem_cell_zero_zero_iff_list X E hiff).mpr ⟨E[i], List.getElem_mem .., rfl⟩⟩
  left_inv a := by
    apply CrossBicomplex.Cell.ext
    set p := X.cellZeroZeroEquiv a
    have hp : a.1 = ({p.1.1}, {p.1.2}) := (CrossBicomplex.cellZeroZeroEquiv_apply_eq_iff).mp rfl
    have hidx : E.idxOf p.1 < E.length :=
      List.idxOf_lt_length_of_mem ((hiff p.1.1 p.1.2).mp p.2)
    have hget : E[(⟨E.idxOf p.1, hidx⟩ : Fin E.length)] = p.1 := List.getElem_idxOf hidx
    change ({E[(⟨E.idxOf p.1, hidx⟩ : Fin E.length)].1},
      {E[(⟨E.idxOf p.1, hidx⟩ : Fin E.length)].2}) = a.1
    rw [hget, ← hp]
  right_inv i := by
    have heqv : (X.cellZeroZeroEquiv ⟨({E[i].1}, {E[i].2}),
        (mem_cell_zero_zero_iff_list X E hiff).mpr ⟨E[i], List.getElem_mem .., rfl⟩⟩).1 = E[i] :=
      (CrossBicomplex.cellZeroZeroEquiv_apply_eq_iff).mpr rfl
    apply Fin.ext; dsimp only; rw [heqv]
    have hidx : E.idxOf E[i.1] < E.length := List.idxOf_lt_length_of_mem (List.getElem_mem ..)
    exact hnd.getElem_inj_iff.mp (List.getElem_idxOf hidx)

private theorem card_pair_le_two {α : Type*} [DecidableEq α] (x y : α) :
    ({x, y} : Finset α).card ≤ 2 :=
  (Finset.card_insert_le x {y}).trans (by simp)

private theorem card_triple_le_three {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α).card ≤ 3 :=
  (Finset.card_insert_le x {y, z}).trans (Nat.succ_le_succ (card_pair_le_two y z))

private theorem reachable_zero_of_adj_succ {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (h : ∀ i : Fin n, G.Adj i.castSucc i.succ) (w : Fin (n + 1)) : G.Reachable 0 w := by
  rcases w with ⟨k, hk⟩
  induction k with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ m ih =>
    exact (ih (Nat.lt_of_succ_lt hk)).trans (h ⟨m, Nat.succ_lt_succ_iff.mp hk⟩).reachable

end GeneratedCSB

/-! ### 3. Concrete paper bicomplexes (Figures 3 and 6) -/

section ConcreteBicomplexes

/-- Maximal crossimplices generating the 14-node synthetic bicomplex `fig3Bicomplex` (`Fin 8` top
layer and `Fin 6` bottom layer). -/
def fig3Generators : List (Finset (Fin 8) × Finset (Fin 6)) :=
  [ ({5, 6, 7}, ∅), ({0, 1}, ∅), ({1, 2}, ∅), ({1, 3}, ∅), ({2, 3}, ∅), ({3, 4}, ∅),
    (∅, {0, 1, 2}), (∅, {3, 4, 5}), (∅, {2, 3}),
    ({0, 1}, {1}), ({1, 2}, {1}), ({4}, {1}), ({4}, {4}), ({6}, {1, 2}), ({6}, {4, 5}) ]

/-- Definitional equation for `fig3Generators`. -/
theorem fig3Generators_def :
    fig3Generators =
      [ ({5, 6, 7}, ∅), ({0, 1}, ∅), ({1, 2}, ∅), ({1, 3}, ∅), ({2, 3}, ∅), ({3, 4}, ∅),
        (∅, {0, 1, 2}), (∅, {3, 4, 5}), (∅, {2, 3}),
        ({0, 1}, {1}), ({1, 2}, {1}), ({4}, {1}), ({4}, {4}), ({6}, {1, 2}), ({6}, {4, 5}) ] := rfl

/-- The 14-node `2`-dimensional crossimplicial bicomplex on `Fin 8` and `Fin 6` from Figure 3. -/
def fig3Bicomplex : CrossBicomplex (Fin 8) (Fin 6) :=
  ofGeneratedCells fig3Generators

/-- Definitional equation for `fig3Bicomplex`. -/
theorem fig3Bicomplex_def : fig3Bicomplex = ofGeneratedCells fig3Generators := rfl

/-- Decidable membership for `fig3Bicomplex`. -/
instance : DecidablePred (· ∈ fig3Bicomplex) :=
  instDecidableMemOfGeneratedCells fig3Generators

/-- Membership characterization for `fig3Bicomplex`. -/
@[simp, grind =]
theorem mem_fig3Bicomplex_iff {a : Finset (Fin 8) × Finset (Fin 6)} :
    a ∈ fig3Bicomplex ↔ a ∈ ofGeneratedCells fig3Generators :=
  Iff.rfl

/-- Top edge list of `fig3Bicomplex` (`8` intralayer edges on `Fin 8`). -/
def fig3TopEdgeList : List (Sym2 (Fin 8)) :=
  [s(0, 1), s(1, 2), s(1, 3), s(2, 3), s(3, 4), s(5, 6), s(6, 7), s(5, 7)]

/-- Definitional equation for `fig3TopEdgeList`. -/
theorem fig3TopEdgeList_def :
    fig3TopEdgeList = [s(0, 1), s(1, 2), s(1, 3), s(2, 3), s(3, 4), s(5, 6), s(6, 7), s(5, 7)] :=
  rfl

/-- Explicit top intralayer graph `X_{1,-1}` of `fig3Bicomplex`. -/
def fig3TopGraph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet {e | e ∈ fig3TopEdgeList}

/-- Decidable adjacency for `fig3TopGraph`. -/
instance : DecidableRel fig3TopGraph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromEdgeSet {e | e ∈ fig3TopEdgeList}).Adj)

/-- Definitional equation for `fig3TopGraph`. -/
theorem fig3TopGraph_def : fig3TopGraph = SimpleGraph.fromEdgeSet {e | e ∈ fig3TopEdgeList} := rfl

/-- Bottom edge list of `fig3Bicomplex` (`7` intralayer edges on `Fin 6`). -/
def fig3BotEdgeList : List (Sym2 (Fin 6)) :=
  [s(0, 1), s(1, 2), s(0, 2), s(2, 3), s(3, 4), s(4, 5), s(3, 5)]

/-- Definitional equation for `fig3BotEdgeList`. -/
theorem fig3BotEdgeList_def :
    fig3BotEdgeList = [s(0, 1), s(1, 2), s(0, 2), s(2, 3), s(3, 4), s(4, 5), s(3, 5)] := rfl

/-- Explicit bottom intralayer graph `X_{-1,1}` of `fig3Bicomplex`. -/
def fig3BotGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet {e | e ∈ fig3BotEdgeList}

/-- Decidable adjacency for `fig3BotGraph`. -/
instance : DecidableRel fig3BotGraph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromEdgeSet {e | e ∈ fig3BotEdgeList}).Adj)

/-- Definitional equation for `fig3BotGraph`. -/
theorem fig3BotGraph_def : fig3BotGraph = SimpleGraph.fromEdgeSet {e | e ∈ fig3BotEdgeList} := rfl

/-- Exact list of the `9` `(0, 0)`-cross-edges `(v^1_i, v^2_j)` of `fig3Bicomplex`. -/
def fig3CrossEdges : List (Fin 8 × Fin 6) :=
  [(0, 1), (1, 1), (2, 1), (4, 1), (4, 4), (6, 1), (6, 2), (6, 4), (6, 5)]

/-- Definitional equation for `fig3CrossEdges`. -/
theorem fig3CrossEdges_def :
    fig3CrossEdges = [(0, 1), (1, 1), (2, 1), (4, 1), (4, 4), (6, 1), (6, 2), (6, 4), (6, 5)] := rfl

private theorem fig3_topEdge_check :
    ∀ u v : Fin 8,
      (u ≠ v ∧ (({u, v} : Finset (Fin 8)).card + (∅ : Finset (Fin 6)).card = 1 ∨
        ∃ p ∈ fig3Generators, ({u, v} : Finset (Fin 8)) ⊆ p.1 ∧ (∅ : Finset (Fin 6)) ⊆ p.2)) ↔
        s(u, v) ∈ fig3TopEdgeList ∧ u ≠ v := by
  decide

private theorem fig3_botEdge_check :
    ∀ u v : Fin 6,
      (u ≠ v ∧ ((∅ : Finset (Fin 8)).card + ({u, v} : Finset (Fin 6)).card = 1 ∨
        ∃ p ∈ fig3Generators, (∅ : Finset (Fin 8)) ⊆ p.1 ∧ ({u, v} : Finset (Fin 6)) ⊆ p.2)) ↔
        s(u, v) ∈ fig3BotEdgeList ∧ u ≠ v := by
  decide

private theorem fig3_crossEdge_check :
    ∀ u : Fin 8, ∀ v : Fin 6,
      (({u} : Finset (Fin 8)).card + ({v} : Finset (Fin 6)).card = 1 ∨
        ∃ p ∈ fig3Generators, ({u} : Finset (Fin 8)) ⊆ p.1 ∧ ({v} : Finset (Fin 6)) ⊆ p.2) ↔
        (u, v) ∈ fig3CrossEdges := by
  decide

private theorem fig3TopGraph_comp_inv :
    ∀ u v : Fin 8, fig3TopGraph.Adj u v →
      (if u.1 ≤ 4 then (0 : Fin 2) else 1) = (if v.1 ≤ 4 then 0 else 1) := by
  decide

/-- The top intralayer graph `fig3Bicomplex.topGraph` equals `fig3TopGraph`. -/
@[simp]
theorem topGraph_fig3Bicomplex : fig3Bicomplex.topGraph = fig3TopGraph := by
  ext u v
  rw [CrossBicomplex.topGraph_adj, mem_fig3Bicomplex_iff, mem_ofGeneratedCells_iff,
    fig3TopGraph_def, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq,
    and_iff_right (Or.inl (Finset.insert_nonempty u {v}))]
  exact fig3_topEdge_check u v

/-- The bottom intralayer graph `fig3Bicomplex.botGraph` equals `fig3BotGraph`. -/
@[simp]
theorem botGraph_fig3Bicomplex : fig3Bicomplex.botGraph = fig3BotGraph := by
  ext u v
  rw [CrossBicomplex.botGraph_adj, mem_fig3Bicomplex_iff, mem_ofGeneratedCells_iff,
    fig3BotGraph_def, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq,
    and_iff_right (Or.inr (Finset.insert_nonempty u {v}))]
  exact fig3_botEdge_check u v

/-- `fig3Bicomplex.topGraph` has `8` edges. -/
theorem card_edgeSet_topGraph_fig3Bicomplex :
    Nat.card fig3Bicomplex.topGraph.edgeSet = 8 := by
  rw [topGraph_fig3Bicomplex, fig3TopGraph_def]
  exact nat_card_fromEdgeSet_eq_length fig3TopEdgeList (by decide) (by decide)

/-- `fig3Bicomplex.botGraph` has `7` edges. -/
theorem card_edgeSet_botGraph_fig3Bicomplex :
    Nat.card fig3Bicomplex.botGraph.edgeSet = 7 := by
  rw [botGraph_fig3Bicomplex, fig3BotGraph_def]
  exact nat_card_fromEdgeSet_eq_length fig3BotEdgeList (by decide) (by decide)

/-- Explicit bijection between the connected components of `fig3Bicomplex.topGraph` and `Fin 2`. -/
def fig3TopComponentEquiv : fig3Bicomplex.topGraph.ConnectedComponent ≃ Fin 2 where
  toFun := SimpleGraph.ConnectedComponent.lift
    (fun v : Fin 8 ↦ if v.1 ≤ 4 then (0 : Fin 2) else 1)
    (fun _ _ p hp ↦ by
      clear hp
      induction p with
      | nil => rfl
      | cons hadj _ ih =>
        rw [topGraph_fig3Bicomplex] at hadj
        exact (fig3TopGraph_comp_inv _ _ hadj).trans ih)
  invFun i :=
    if i = 0 then fig3Bicomplex.topGraph.connectedComponentMk 0
    else fig3Bicomplex.topGraph.connectedComponentMk 5
  left_inv := SimpleGraph.ConnectedComponent.ind fun v ↦ by
    have mk_eq {u w : Fin 8} (h : fig3Bicomplex.topGraph.Adj u w) :=
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h
    have h01 := mk_eq (by rw [topGraph_fig3Bicomplex]; decide : fig3Bicomplex.topGraph.Adj 0 1)
    have h12 := mk_eq (by rw [topGraph_fig3Bicomplex]; decide : fig3Bicomplex.topGraph.Adj 1 2)
    have h23 := mk_eq (by rw [topGraph_fig3Bicomplex]; decide : fig3Bicomplex.topGraph.Adj 2 3)
    have h34 := mk_eq (by rw [topGraph_fig3Bicomplex]; decide : fig3Bicomplex.topGraph.Adj 3 4)
    have h56 := mk_eq (by rw [topGraph_fig3Bicomplex]; decide : fig3Bicomplex.topGraph.Adj 5 6)
    have h67 := mk_eq (by rw [topGraph_fig3Bicomplex]; decide : fig3Bicomplex.topGraph.Adj 6 7)
    simp only [SimpleGraph.ConnectedComponent.lift_mk]
    fin_cases v <;> simp [← h01, ← h12, ← h23, ← h34, ← h56, ← h67]
  right_inv i := by
    fin_cases i <;> simp

/-- `fig3Bicomplex.topGraph` has `2` connected components (`{0, 1, 2, 3, 4}` and `{5, 6, 7}`). -/
theorem card_connectedComponent_topGraph_fig3Bicomplex :
    Nat.card fig3Bicomplex.topGraph.ConnectedComponent = 2 :=
  (Nat.card_congr fig3TopComponentEquiv).trans (Nat.card_fin 2)

/-- `fig3Bicomplex.botGraph` is connected. -/
theorem connected_botGraph_fig3Bicomplex : fig3Bicomplex.botGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, reachable_zero_of_adj_succ ?_⟩
  intro i
  rw [botGraph_fig3Bicomplex]
  revert i; decide

/-- `fig3Bicomplex.botGraph` has `1` connected component. -/
theorem card_connectedComponent_botGraph_fig3Bicomplex :
    Nat.card fig3Bicomplex.botGraph.ConnectedComponent = 1 :=
  SimpleGraph.card_connectedComponent_eq_one_iff.mpr connected_botGraph_fig3Bicomplex

/-- Exact characterization of `(0, 0)`-cross-edges in `fig3Bicomplex`. -/
theorem mem_fig3Bicomplex_zero_zero_iff (u : Fin 8) (v : Fin 6) :
    ({u}, {v}) ∈ fig3Bicomplex ↔ (u, v) ∈ fig3CrossEdges := by
  rw [mem_fig3Bicomplex_iff, mem_ofGeneratedCells_iff,
    and_iff_right (Or.inl (singleton_nonempty u))]
  exact fig3_crossEdge_check u v

/-- Exact characterization of `(0, 0)`-crossimplices in `fig3Bicomplex`. -/
theorem mem_fig3Bicomplex_cell_zero_zero_iff {a : Finset (Fin 8) × Finset (Fin 6)} :
    a ∈ fig3Bicomplex.crossimplices 0 0 ↔ ∃ p ∈ fig3CrossEdges, a = ({p.1}, {p.2}) :=
  mem_cell_zero_zero_iff_list fig3Bicomplex fig3CrossEdges mem_fig3Bicomplex_zero_zero_iff

/-- Explicit bijection between `fig3Bicomplex.Cell 0 0` and `Fin 9` matching `fig3CrossEdges`. -/
noncomputable def fig3CellZeroZeroEquiv : fig3Bicomplex.Cell 0 0 ≃ Fin 9 :=
  cellZeroZeroEquivFin fig3Bicomplex fig3CrossEdges (by decide) mem_fig3Bicomplex_zero_zero_iff

/-- Evaluation of `(fig3CellZeroZeroEquiv).symm i` on `i : Fin 9`. -/
@[simp, grind =]
theorem fig3CellZeroZeroEquiv_symm_val (i : Fin 9) :
    (fig3CellZeroZeroEquiv.symm i).1 = ({fig3CrossEdges[i].1}, {fig3CrossEdges[i].2}) :=
  rfl

/-- `fig3Bicomplex` has exactly `9` `(0, 0)`-cross-edges. -/
theorem card_cell_zero_zero_fig3Bicomplex : Nat.card (fig3Bicomplex.Cell 0 0) = 9 :=
  (Nat.card_congr fig3CellZeroZeroEquiv).trans (Nat.card_fin 9)

private theorem mem_fig3Generators_bounds {p : Finset (Fin 8) × Finset (Fin 6)}
    (hp : p ∈ fig3Generators) :
    p.1.card + p.2.card ≤ 3 ∧
      (2 ≤ p.1.card → 1 ≤ p.2.card → p = ({0, 1}, {1}) ∨ p = ({1, 2}, {1})) ∧
      (1 ≤ p.1.card → 2 ≤ p.2.card → p = ({6}, {1, 2}) ∨ p = ({6}, {4, 5})) ∧
      (3 ≤ p.1.card → p = ({5, 6, 7}, ∅)) ∧
      (3 ≤ p.2.card → p = (∅, {0, 1, 2}) ∨ p = (∅, {3, 4, 5})) := by
  simp only [fig3Generators, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals dsimp only
  · have := card_triple_le_three (5 : Fin 8) 6 7; rw [Finset.card_empty]
    exact ⟨by omega, fun _ h ↦ by omega, fun _ h ↦ by omega, fun _ ↦ rfl, fun h ↦ by omega⟩
  · have := card_pair_le_two (0 : Fin 8) 1; rw [Finset.card_empty]
    exact ⟨by omega, fun _ h ↦ by omega, fun _ h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · have := card_pair_le_two (1 : Fin 8) 2; rw [Finset.card_empty]
    exact ⟨by omega, fun _ h ↦ by omega, fun _ h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · have := card_pair_le_two (1 : Fin 8) 3; rw [Finset.card_empty]
    exact ⟨by omega, fun _ h ↦ by omega, fun _ h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · have := card_pair_le_two (2 : Fin 8) 3; rw [Finset.card_empty]
    exact ⟨by omega, fun _ h ↦ by omega, fun _ h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · have := card_pair_le_two (3 : Fin 8) 4; rw [Finset.card_empty]
    exact ⟨by omega, fun _ h ↦ by omega, fun _ h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · have := card_triple_le_three (0 : Fin 6) 1 2; rw [Finset.card_empty]
    exact ⟨by omega, fun h _ ↦ by omega, fun h _ ↦ by omega, fun h ↦ by omega, fun _ ↦ Or.inl rfl⟩
  · have := card_triple_le_three (3 : Fin 6) 4 5; rw [Finset.card_empty]
    exact ⟨by omega, fun h _ ↦ by omega, fun h _ ↦ by omega, fun h ↦ by omega, fun _ ↦ Or.inr rfl⟩
  · have := card_pair_le_two (2 : Fin 6) 3; rw [Finset.card_empty]
    exact ⟨by omega, fun h _ ↦ by omega, fun h _ ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · have := card_pair_le_two (0 : Fin 8) 1; rw [Finset.card_singleton]
    exact ⟨by omega, fun _ _ ↦ Or.inl rfl, fun _ h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · have := card_pair_le_two (1 : Fin 8) 2; rw [Finset.card_singleton]
    exact ⟨by omega, fun _ _ ↦ Or.inr rfl, fun _ h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · rw [Finset.card_singleton, Finset.card_singleton]
    exact ⟨by omega, fun h _ ↦ by omega, fun _ h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · rw [Finset.card_singleton, Finset.card_singleton]
    exact ⟨by omega, fun h _ ↦ by omega, fun _ h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · have := card_pair_le_two (1 : Fin 6) 2; rw [Finset.card_singleton]
    exact ⟨by omega, fun h _ ↦ by omega, fun _ _ ↦ Or.inl rfl, fun h ↦ by omega, fun h ↦ by omega⟩
  · have := card_pair_le_two (4 : Fin 6) 5; rw [Finset.card_singleton]
    exact ⟨by omega, fun h _ ↦ by omega, fun _ _ ↦ Or.inr rfl, fun h ↦ by omega, fun h ↦ by omega⟩

/-- Exact characterization of `(1, 0)`-cross-triangles in `fig3Bicomplex`. -/
theorem mem_fig3Bicomplex_cell_one_zero_iff {a : Finset (Fin 8) × Finset (Fin 6)} :
    a ∈ fig3Bicomplex.crossimplices 1 0 ↔ a = ({0, 1}, {1}) ∨ a = ({1, 2}, {1}) := by
  have h := mem_crossimplices_ofGeneratedCells_exact (L := fig3Generators)
    (M := [({0, 1}, {1}), ({1, 2}, {1})]) (c₁ := 2) (c₂ := 1) (by omega)
    (fun p hp ⟨h1, h2⟩ ↦ by
      rcases (mem_fig3Generators_bounds hp).2.1 h1 h2 with rfl | rfl <;>
        exact ⟨by simp, Finset.card_pair (by decide), Finset.card_singleton 1⟩)
    (fun m hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;>
        exact ⟨by simp [fig3Generators], Finset.card_pair (by decide), Finset.card_singleton 1⟩)
    (a := a)
  simpa [fig3Bicomplex_def] using h

/-- Exact characterization of `(0, 1)`-cross-triangles in `fig3Bicomplex`. -/
theorem mem_fig3Bicomplex_cell_zero_one_iff {a : Finset (Fin 8) × Finset (Fin 6)} :
    a ∈ fig3Bicomplex.crossimplices 0 1 ↔ a = ({6}, {1, 2}) ∨ a = ({6}, {4, 5}) := by
  have h := mem_crossimplices_ofGeneratedCells_exact (L := fig3Generators)
    (M := [({6}, {1, 2}), ({6}, {4, 5})]) (c₁ := 1) (c₂ := 2) (by omega)
    (fun p hp ⟨h1, h2⟩ ↦ by
      rcases (mem_fig3Generators_bounds hp).2.2.1 h1 h2 with rfl | rfl <;>
        exact ⟨by simp, Finset.card_singleton 6, Finset.card_pair (by decide)⟩)
    (fun m hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;>
        exact ⟨by simp [fig3Generators], Finset.card_singleton 6, Finset.card_pair (by decide)⟩)
    (a := a)
  simpa [fig3Bicomplex_def] using h

/-- Exact characterization of `(2, -1)`-triangles in `fig3Bicomplex`. -/
theorem mem_fig3Bicomplex_cell_two_neg_one_iff {a : Finset (Fin 8) × Finset (Fin 6)} :
    a ∈ fig3Bicomplex.crossimplices 2 (-1) ↔ a = ({5, 6, 7}, ∅) := by
  have h3 : ({5, 6, 7} : Finset (Fin 8)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have h := mem_crossimplices_ofGeneratedCells_exact (L := fig3Generators)
    (M := [({5, 6, 7}, ∅)]) (c₁ := 3) (c₂ := 0) (by omega)
    (fun p hp ⟨h1, _⟩ ↦ by
      rw [(mem_fig3Generators_bounds hp).2.2.2.1 h1]; exact ⟨by simp, h3, Finset.card_empty⟩)
    (fun m hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
      exact ⟨by simp [fig3Generators], h3, Finset.card_empty⟩)
    (a := a)
  simpa [fig3Bicomplex_def] using h

/-- Exact characterization of `(-1, 2)`-triangles in `fig3Bicomplex`. -/
theorem mem_fig3Bicomplex_cell_neg_one_two_iff {a : Finset (Fin 8) × Finset (Fin 6)} :
    a ∈ fig3Bicomplex.crossimplices (-1) 2 ↔ a = (∅, {0, 1, 2}) ∨ a = (∅, {3, 4, 5}) := by
  have h012 : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have h345 : ({3, 4, 5} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have h := mem_crossimplices_ofGeneratedCells_exact (L := fig3Generators)
    (M := [(∅, {0, 1, 2}), (∅, {3, 4, 5})]) (c₁ := 0) (c₂ := 3) (by omega)
    (fun p hp ⟨_, h2⟩ ↦ by
      rcases (mem_fig3Generators_bounds hp).2.2.2.2 h2 with rfl | rfl
      · exact ⟨by simp, Finset.card_empty, h012⟩
      · exact ⟨by simp, Finset.card_empty, h345⟩)
    (fun m hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ⟨by simp [fig3Generators], Finset.card_empty, h012⟩
      · exact ⟨by simp [fig3Generators], Finset.card_empty, h345⟩)
    (a := a)
  simpa [fig3Bicomplex_def] using h

/-- `fig3Bicomplex` has `8` `(0, -1)`-cells (top vertices). -/
theorem card_cell_zero_neg_one_fig3Bicomplex : Nat.card (fig3Bicomplex.Cell 0 (-1)) = 8 :=
  (Nat.card_congr fig3Bicomplex.cellZeroNegOneEquiv).trans (Nat.card_fin 8)

/-- `fig3Bicomplex` has `6` `(-1, 0)`-cells (bottom vertices). -/
theorem card_cell_neg_one_zero_fig3Bicomplex : Nat.card (fig3Bicomplex.Cell (-1) 0) = 6 :=
  (Nat.card_congr fig3Bicomplex.cellNegOneZeroEquiv).trans (Nat.card_fin 6)

/-- `fig3Bicomplex` has `8` `(1, -1)`-cells (top edges). -/
theorem card_cell_one_neg_one_fig3Bicomplex : Nat.card (fig3Bicomplex.Cell 1 (-1)) = 8 :=
  (Nat.card_congr (cellOneNegOneEquivEdgeSet fig3Bicomplex)).trans
    card_edgeSet_topGraph_fig3Bicomplex

/-- `fig3Bicomplex` has `7` `(-1, 1)`-cells (bottom edges). -/
theorem card_cell_neg_one_one_fig3Bicomplex : Nat.card (fig3Bicomplex.Cell (-1) 1) = 7 :=
  (Nat.card_congr (cellNegOneOneEquivEdgeSet fig3Bicomplex)).trans
    card_edgeSet_botGraph_fig3Bicomplex

/-- `fig3Bicomplex` has no cells of dimension `≥ 3` (`2 ≤ k + l`). -/
theorem isEmpty_fig3Bicomplex_cell_of_two_le_sum {k l : ℤ} (hkl : 2 ≤ k + l) :
    IsEmpty (fig3Bicomplex.Cell k l) := by
  rw [fig3Bicomplex_def]
  exact isEmpty_cell_of_card_le_three_ofGeneratedCells
    (fun p hp ↦ (mem_fig3Generators_bounds hp).1) hkl

/-- Maximal crossimplices generating the 12-node kites-and-cones bicomplex `fig6Bicomplex`
(`Fin 7` top layer and `Fin 5` bottom layer). -/
def fig6Generators : List (Finset (Fin 7) × Finset (Fin 5)) :=
  [ ({0, 1}, ∅), ({1, 2}, ∅), ({2, 3}, ∅), ({3, 4}, ∅), ({5, 6}, ∅),
    (∅, {0, 1, 2}), (∅, {2, 3}), (∅, {3, 4}),
    ({0, 1}, {1}), ({1, 2}, {1}), ({4}, {1}), ({4}, {4}),
    ({6}, {1, 2}), ({6}, {2, 3}), ({6}, {3, 4}) ]

/-- Definitional equation for `fig6Generators`. -/
theorem fig6Generators_def :
    fig6Generators =
      [ ({0, 1}, ∅), ({1, 2}, ∅), ({2, 3}, ∅), ({3, 4}, ∅), ({5, 6}, ∅),
        (∅, {0, 1, 2}), (∅, {2, 3}), (∅, {3, 4}),
        ({0, 1}, {1}), ({1, 2}, {1}), ({4}, {1}), ({4}, {4}),
        ({6}, {1, 2}), ({6}, {2, 3}), ({6}, {3, 4}) ] := rfl

/-- The 12-node `2`-dimensional crossimplicial bicomplex on `Fin 7` and `Fin 5` from Figure 6
(kites and cones). -/
def fig6Bicomplex : CrossBicomplex (Fin 7) (Fin 5) :=
  ofGeneratedCells fig6Generators

/-- Definitional equation for `fig6Bicomplex`. -/
theorem fig6Bicomplex_def : fig6Bicomplex = ofGeneratedCells fig6Generators := rfl

/-- Decidable membership for `fig6Bicomplex`. -/
instance : DecidablePred (· ∈ fig6Bicomplex) :=
  instDecidableMemOfGeneratedCells fig6Generators

/-- Membership characterization for `fig6Bicomplex`. -/
@[simp, grind =]
theorem mem_fig6Bicomplex_iff {a : Finset (Fin 7) × Finset (Fin 5)} :
    a ∈ fig6Bicomplex ↔ a ∈ ofGeneratedCells fig6Generators :=
  Iff.rfl

/-- Top edge list of `fig6Bicomplex` (`5` intralayer edges on `Fin 7`). -/
def fig6TopEdgeList : List (Sym2 (Fin 7)) :=
  [s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(5, 6)]

/-- Explicit top intralayer graph `X_{1,-1}` of `fig6Bicomplex`. -/
def fig6TopGraph : SimpleGraph (Fin 7) :=
  SimpleGraph.fromEdgeSet {e | e ∈ fig6TopEdgeList}

/-- Decidable adjacency for `fig6TopGraph`. -/
instance : DecidableRel fig6TopGraph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromEdgeSet {e | e ∈ fig6TopEdgeList}).Adj)

/-- Definitional equation for `fig6TopGraph`. -/
theorem fig6TopGraph_def : fig6TopGraph = SimpleGraph.fromEdgeSet {e | e ∈ fig6TopEdgeList} := rfl

/-- Bottom edge list of `fig6Bicomplex` (`5` intralayer edges on `Fin 5`). -/
def fig6BotEdgeList : List (Sym2 (Fin 5)) :=
  [s(0, 1), s(1, 2), s(0, 2), s(2, 3), s(3, 4)]

/-- Explicit bottom intralayer graph `X_{-1,1}` of `fig6Bicomplex`. -/
def fig6BotGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet {e | e ∈ fig6BotEdgeList}

/-- Decidable adjacency for `fig6BotGraph`. -/
instance : DecidableRel fig6BotGraph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromEdgeSet {e | e ∈ fig6BotEdgeList}).Adj)

/-- Definitional equation for `fig6BotGraph`. -/
theorem fig6BotGraph_def : fig6BotGraph = SimpleGraph.fromEdgeSet {e | e ∈ fig6BotEdgeList} := rfl

/-- Exact list of the `9` `(0, 0)`-cross-edges `(v^1_i, v^2_j)` of `fig6Bicomplex`. -/
def fig6CrossEdges : List (Fin 7 × Fin 5) :=
  [(0, 1), (1, 1), (2, 1), (4, 1), (4, 4), (6, 1), (6, 2), (6, 3), (6, 4)]

/-- Definitional equation for `fig6CrossEdges`. -/
theorem fig6CrossEdges_def :
    fig6CrossEdges = [(0, 1), (1, 1), (2, 1), (4, 1), (4, 4), (6, 1), (6, 2), (6, 3), (6, 4)] := rfl

private theorem fig6_topEdge_check :
    ∀ u v : Fin 7,
      (u ≠ v ∧ (({u, v} : Finset (Fin 7)).card + (∅ : Finset (Fin 5)).card = 1 ∨
        ∃ p ∈ fig6Generators, ({u, v} : Finset (Fin 7)) ⊆ p.1 ∧ (∅ : Finset (Fin 5)) ⊆ p.2)) ↔
        s(u, v) ∈ fig6TopEdgeList ∧ u ≠ v := by
  decide

private theorem fig6_botEdge_check :
    ∀ u v : Fin 5,
      (u ≠ v ∧ ((∅ : Finset (Fin 7)).card + ({u, v} : Finset (Fin 5)).card = 1 ∨
        ∃ p ∈ fig6Generators, (∅ : Finset (Fin 7)) ⊆ p.1 ∧ ({u, v} : Finset (Fin 5)) ⊆ p.2)) ↔
        s(u, v) ∈ fig6BotEdgeList ∧ u ≠ v := by
  decide

private theorem fig6_crossEdge_check :
    ∀ u : Fin 7, ∀ v : Fin 5,
      (({u} : Finset (Fin 7)).card + ({v} : Finset (Fin 5)).card = 1 ∨
        ∃ p ∈ fig6Generators, ({u} : Finset (Fin 7)) ⊆ p.1 ∧ ({v} : Finset (Fin 5)) ⊆ p.2) ↔
        (u, v) ∈ fig6CrossEdges := by
  decide

private theorem fig6TopGraph_comp_inv :
    ∀ u v : Fin 7, fig6TopGraph.Adj u v →
      (if u.1 ≤ 4 then (0 : Fin 2) else 1) = (if v.1 ≤ 4 then 0 else 1) := by
  decide

/-- The top intralayer graph `fig6Bicomplex.topGraph` equals `fig6TopGraph`. -/
@[simp]
theorem topGraph_fig6Bicomplex : fig6Bicomplex.topGraph = fig6TopGraph := by
  ext u v
  rw [CrossBicomplex.topGraph_adj, mem_fig6Bicomplex_iff, mem_ofGeneratedCells_iff,
    fig6TopGraph_def, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq,
    and_iff_right (Or.inl (Finset.insert_nonempty u {v}))]
  exact fig6_topEdge_check u v

/-- The bottom intralayer graph `fig6Bicomplex.botGraph` equals `fig6BotGraph`. -/
@[simp]
theorem botGraph_fig6Bicomplex : fig6Bicomplex.botGraph = fig6BotGraph := by
  ext u v
  rw [CrossBicomplex.botGraph_adj, mem_fig6Bicomplex_iff, mem_ofGeneratedCells_iff,
    fig6BotGraph_def, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq,
    and_iff_right (Or.inr (Finset.insert_nonempty u {v}))]
  exact fig6_botEdge_check u v

/-- `fig6Bicomplex.topGraph` has `5` edges. -/
theorem card_edgeSet_topGraph_fig6Bicomplex :
    Nat.card fig6Bicomplex.topGraph.edgeSet = 5 := by
  rw [topGraph_fig6Bicomplex, fig6TopGraph_def]
  exact nat_card_fromEdgeSet_eq_length fig6TopEdgeList (by decide) (by decide)

/-- `fig6Bicomplex.botGraph` has `5` edges. -/
theorem card_edgeSet_botGraph_fig6Bicomplex :
    Nat.card fig6Bicomplex.botGraph.edgeSet = 5 := by
  rw [botGraph_fig6Bicomplex, fig6BotGraph_def]
  exact nat_card_fromEdgeSet_eq_length fig6BotEdgeList (by decide) (by decide)

/-- Explicit bijection between the connected components of `fig6Bicomplex.topGraph` and `Fin 2`. -/
def fig6TopComponentEquiv : fig6Bicomplex.topGraph.ConnectedComponent ≃ Fin 2 where
  toFun := SimpleGraph.ConnectedComponent.lift
    (fun v : Fin 7 ↦ if v.1 ≤ 4 then (0 : Fin 2) else 1)
    (fun _ _ p hp ↦ by
      clear hp
      induction p with
      | nil => rfl
      | cons hadj _ ih =>
        rw [topGraph_fig6Bicomplex] at hadj
        exact (fig6TopGraph_comp_inv _ _ hadj).trans ih)
  invFun i :=
    if i = 0 then fig6Bicomplex.topGraph.connectedComponentMk 0
    else fig6Bicomplex.topGraph.connectedComponentMk 5
  left_inv := SimpleGraph.ConnectedComponent.ind fun v ↦ by
    have mk_eq {u w : Fin 7} (h : fig6Bicomplex.topGraph.Adj u w) :=
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h
    have h01 := mk_eq (by rw [topGraph_fig6Bicomplex]; decide : fig6Bicomplex.topGraph.Adj 0 1)
    have h12 := mk_eq (by rw [topGraph_fig6Bicomplex]; decide : fig6Bicomplex.topGraph.Adj 1 2)
    have h23 := mk_eq (by rw [topGraph_fig6Bicomplex]; decide : fig6Bicomplex.topGraph.Adj 2 3)
    have h34 := mk_eq (by rw [topGraph_fig6Bicomplex]; decide : fig6Bicomplex.topGraph.Adj 3 4)
    have h56 := mk_eq (by rw [topGraph_fig6Bicomplex]; decide : fig6Bicomplex.topGraph.Adj 5 6)
    simp only [SimpleGraph.ConnectedComponent.lift_mk]
    fin_cases v <;> simp [← h01, ← h12, ← h23, ← h34, ← h56]
  right_inv i := by
    fin_cases i <;> simp

/-- `fig6Bicomplex.topGraph` has `2` connected components (`{0, 1, 2, 3, 4}` and `{5, 6}`). -/
theorem card_connectedComponent_topGraph_fig6Bicomplex :
    Nat.card fig6Bicomplex.topGraph.ConnectedComponent = 2 :=
  (Nat.card_congr fig6TopComponentEquiv).trans (Nat.card_fin 2)

/-- `fig6Bicomplex.botGraph` is connected. -/
theorem connected_botGraph_fig6Bicomplex : fig6Bicomplex.botGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, reachable_zero_of_adj_succ ?_⟩
  intro i
  rw [botGraph_fig6Bicomplex]
  revert i; decide

/-- `fig6Bicomplex.botGraph` has `1` connected component. -/
theorem card_connectedComponent_botGraph_fig6Bicomplex :
    Nat.card fig6Bicomplex.botGraph.ConnectedComponent = 1 :=
  SimpleGraph.card_connectedComponent_eq_one_iff.mpr connected_botGraph_fig6Bicomplex

/-- Exact characterization of `(0, 0)`-cross-edges in `fig6Bicomplex`. -/
theorem mem_fig6Bicomplex_zero_zero_iff (u : Fin 7) (v : Fin 5) :
    ({u}, {v}) ∈ fig6Bicomplex ↔ (u, v) ∈ fig6CrossEdges := by
  rw [mem_fig6Bicomplex_iff, mem_ofGeneratedCells_iff,
    and_iff_right (Or.inl (singleton_nonempty u))]
  exact fig6_crossEdge_check u v

/-- Exact characterization of `(0, 0)`-crossimplices in `fig6Bicomplex`. -/
theorem mem_fig6Bicomplex_cell_zero_zero_iff {a : Finset (Fin 7) × Finset (Fin 5)} :
    a ∈ fig6Bicomplex.crossimplices 0 0 ↔ ∃ p ∈ fig6CrossEdges, a = ({p.1}, {p.2}) :=
  mem_cell_zero_zero_iff_list fig6Bicomplex fig6CrossEdges mem_fig6Bicomplex_zero_zero_iff

/-- Explicit bijection between `fig6Bicomplex.Cell 0 0` and `Fin 9` matching `fig6CrossEdges`. -/
noncomputable def fig6CellZeroZeroEquiv : fig6Bicomplex.Cell 0 0 ≃ Fin 9 :=
  cellZeroZeroEquivFin fig6Bicomplex fig6CrossEdges (by decide) mem_fig6Bicomplex_zero_zero_iff

/-- Evaluation of `(fig6CellZeroZeroEquiv).symm i` on `i : Fin 9`. -/
@[simp, grind =]
theorem fig6CellZeroZeroEquiv_symm_val (i : Fin 9) :
    (fig6CellZeroZeroEquiv.symm i).1 = ({fig6CrossEdges[i].1}, {fig6CrossEdges[i].2}) :=
  rfl

/-- `fig6Bicomplex` has `9` `(0, 0)`-cross-edges. -/
theorem card_cell_zero_zero_fig6Bicomplex : Nat.card (fig6Bicomplex.Cell 0 0) = 9 :=
  (Nat.card_congr fig6CellZeroZeroEquiv).trans (Nat.card_fin 9)

private theorem mem_fig6Generators_bounds {p : Finset (Fin 7) × Finset (Fin 5)}
    (hp : p ∈ fig6Generators) :
    p.1.card + p.2.card ≤ 3 ∧
      (2 ≤ p.1.card → 1 ≤ p.2.card → p = ({0, 1}, {1}) ∨ p = ({1, 2}, {1})) ∧
      (1 ≤ p.1.card → 2 ≤ p.2.card →
        p = ({6}, {1, 2}) ∨ p = ({6}, {2, 3}) ∨ p = ({6}, {3, 4})) ∧
      p.1.card ≤ 2 ∧
      (3 ≤ p.2.card → p = (∅, {0, 1, 2})) := by
  simp only [fig6Generators, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals dsimp only
  · have h := card_pair_le_two (0 : Fin 7) 1; rw [Finset.card_empty]
    exact ⟨by omega, fun _ h ↦ by omega, fun _ h ↦ by omega, by omega, fun h ↦ by omega⟩
  · have h := card_pair_le_two (1 : Fin 7) 2; rw [Finset.card_empty]
    exact ⟨by omega, fun _ h ↦ by omega, fun _ h ↦ by omega, by omega, fun h ↦ by omega⟩
  · have h := card_pair_le_two (2 : Fin 7) 3; rw [Finset.card_empty]
    exact ⟨by omega, fun _ h ↦ by omega, fun _ h ↦ by omega, by omega, fun h ↦ by omega⟩
  · have h := card_pair_le_two (3 : Fin 7) 4; rw [Finset.card_empty]
    exact ⟨by omega, fun _ h ↦ by omega, fun _ h ↦ by omega, by omega, fun h ↦ by omega⟩
  · have h := card_pair_le_two (5 : Fin 7) 6; rw [Finset.card_empty]
    exact ⟨by omega, fun _ h ↦ by omega, fun _ h ↦ by omega, by omega, fun h ↦ by omega⟩
  · have := card_triple_le_three (0 : Fin 5) 1 2; rw [Finset.card_empty]
    exact ⟨by omega, fun h _ ↦ by omega, fun h _ ↦ by omega, by omega, fun _ ↦ rfl⟩
  · have h := card_pair_le_two (2 : Fin 5) 3; rw [Finset.card_empty]
    exact ⟨by omega, fun h _ ↦ by omega, fun h _ ↦ by omega, by omega, fun h ↦ by omega⟩
  · have h := card_pair_le_two (3 : Fin 5) 4; rw [Finset.card_empty]
    exact ⟨by omega, fun h _ ↦ by omega, fun h _ ↦ by omega, by omega, fun h ↦ by omega⟩
  · have := card_pair_le_two (0 : Fin 7) 1; rw [Finset.card_singleton]
    exact ⟨by omega, fun _ _ ↦ Or.inl rfl, fun _ h ↦ by omega, by omega, fun h ↦ by omega⟩
  · have := card_pair_le_two (1 : Fin 7) 2; rw [Finset.card_singleton]
    exact ⟨by omega, fun _ _ ↦ Or.inr rfl, fun _ h ↦ by omega, by omega, fun h ↦ by omega⟩
  · rw [Finset.card_singleton, Finset.card_singleton]
    exact ⟨by omega, fun h _ ↦ by omega, fun _ h ↦ by omega, by omega, fun h ↦ by omega⟩
  · rw [Finset.card_singleton, Finset.card_singleton]
    exact ⟨by omega, fun h _ ↦ by omega, fun _ h ↦ by omega, by omega, fun h ↦ by omega⟩
  · have := card_pair_le_two (1 : Fin 5) 2; rw [Finset.card_singleton]
    exact ⟨by omega, fun h _ ↦ by omega, fun _ _ ↦ Or.inl rfl, by omega, fun h ↦ by omega⟩
  · have := card_pair_le_two (2 : Fin 5) 3; rw [Finset.card_singleton]
    exact ⟨by omega, fun h _ ↦ by omega, fun _ _ ↦ Or.inr (Or.inl rfl), by omega,
      fun h ↦ by omega⟩
  · have := card_pair_le_two (3 : Fin 5) 4; rw [Finset.card_singleton]
    exact ⟨by omega, fun h _ ↦ by omega, fun _ _ ↦ Or.inr (Or.inr rfl), by omega,
      fun h ↦ by omega⟩

/-- Exact characterization of `(1, 0)`-cross-triangles in `fig6Bicomplex`. -/
theorem mem_fig6Bicomplex_cell_one_zero_iff {a : Finset (Fin 7) × Finset (Fin 5)} :
    a ∈ fig6Bicomplex.crossimplices 1 0 ↔ a = ({0, 1}, {1}) ∨ a = ({1, 2}, {1}) := by
  have h := mem_crossimplices_ofGeneratedCells_exact (L := fig6Generators)
    (M := [({0, 1}, {1}), ({1, 2}, {1})]) (c₁ := 2) (c₂ := 1) (by omega)
    (fun p hp ⟨h1, h2⟩ ↦ by
      rcases (mem_fig6Generators_bounds hp).2.1 h1 h2 with rfl | rfl <;>
        exact ⟨by simp, Finset.card_pair (by decide), Finset.card_singleton 1⟩)
    (fun m hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;>
        exact ⟨by simp [fig6Generators], Finset.card_pair (by decide), Finset.card_singleton 1⟩)
    (a := a)
  simpa [fig6Bicomplex_def] using h

/-- Exact characterization of `(0, 1)`-cross-triangles in `fig6Bicomplex`. -/
theorem mem_fig6Bicomplex_cell_zero_one_iff {a : Finset (Fin 7) × Finset (Fin 5)} :
    a ∈ fig6Bicomplex.crossimplices 0 1 ↔
      a = ({6}, {1, 2}) ∨ a = ({6}, {2, 3}) ∨ a = ({6}, {3, 4}) := by
  have h := mem_crossimplices_ofGeneratedCells_exact (L := fig6Generators)
    (M := [({6}, {1, 2}), ({6}, {2, 3}), ({6}, {3, 4})]) (c₁ := 1) (c₂ := 2) (by omega)
    (fun p hp ⟨h1, h2⟩ ↦ by
      rcases (mem_fig6Generators_bounds hp).2.2.1 h1 h2 with rfl | rfl | rfl <;>
        exact ⟨by simp, Finset.card_singleton 6, Finset.card_pair (by decide)⟩)
    (fun m hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;>
        exact ⟨by simp [fig6Generators], Finset.card_singleton 6, Finset.card_pair (by decide)⟩)
    (a := a)
  simpa [fig6Bicomplex_def, or_assoc] using h

/-- `fig6Bicomplex` has no `(2, -1)`-cells (top triangles). -/
theorem isEmpty_fig6Bicomplex_cell_two_neg_one : IsEmpty (fig6Bicomplex.Cell 2 (-1)) :=
  ⟨fun a ↦ by
    have ha1 : a.1.1.card = 3 := by have := a.2.2.1; omega
    obtain ⟨p, hpL, hp1, _⟩ := mem_ofGeneratedCells_of_two_le_card a.2.1 (by omega)
    have hp1card : 3 ≤ p.1.card := ha1 ▸ Finset.card_le_card hp1
    have hle := (mem_fig6Generators_bounds hpL).2.2.2.1
    omega⟩

/-- Exact characterization of `(-1, 2)`-triangles in `fig6Bicomplex`. -/
theorem mem_fig6Bicomplex_cell_neg_one_two_iff {a : Finset (Fin 7) × Finset (Fin 5)} :
    a ∈ fig6Bicomplex.crossimplices (-1) 2 ↔ a = (∅, {0, 1, 2}) := by
  have h012 : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have h := mem_crossimplices_ofGeneratedCells_exact (L := fig6Generators)
    (M := [(∅, {0, 1, 2})]) (c₁ := 0) (c₂ := 3) (by omega)
    (fun p hp ⟨_, h2⟩ ↦ by
      rw [(mem_fig6Generators_bounds hp).2.2.2.2 h2]; exact ⟨by simp, Finset.card_empty, h012⟩)
    (fun m hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
      exact ⟨by simp [fig6Generators], Finset.card_empty, h012⟩)
    (a := a)
  simpa [fig6Bicomplex_def] using h

/-- `fig6Bicomplex` has `7` `(0, -1)`-cells (top vertices). -/
theorem card_cell_zero_neg_one_fig6Bicomplex : Nat.card (fig6Bicomplex.Cell 0 (-1)) = 7 :=
  (Nat.card_congr fig6Bicomplex.cellZeroNegOneEquiv).trans (Nat.card_fin 7)

/-- `fig6Bicomplex` has `5` `(-1, 0)`-cells (bottom vertices). -/
theorem card_cell_neg_one_zero_fig6Bicomplex : Nat.card (fig6Bicomplex.Cell (-1) 0) = 5 :=
  (Nat.card_congr fig6Bicomplex.cellNegOneZeroEquiv).trans (Nat.card_fin 5)

/-- `fig6Bicomplex` has `5` `(1, -1)`-cells (top edges). -/
theorem card_cell_one_neg_one_fig6Bicomplex : Nat.card (fig6Bicomplex.Cell 1 (-1)) = 5 :=
  (Nat.card_congr (cellOneNegOneEquivEdgeSet fig6Bicomplex)).trans
    card_edgeSet_topGraph_fig6Bicomplex

/-- `fig6Bicomplex` has `5` `(-1, 1)`-cells (bottom edges). -/
theorem card_cell_neg_one_one_fig6Bicomplex : Nat.card (fig6Bicomplex.Cell (-1) 1) = 5 :=
  (Nat.card_congr (cellNegOneOneEquivEdgeSet fig6Bicomplex)).trans
    card_edgeSet_botGraph_fig6Bicomplex

/-- `fig6Bicomplex` has no cells of dimension `≥ 3` (`2 ≤ k + l`). -/
theorem isEmpty_fig6Bicomplex_cell_of_two_le_sum {k l : ℤ} (hkl : 2 ≤ k + l) :
    IsEmpty (fig6Bicomplex.Cell k l) := by
  rw [fig6Bicomplex_def]
  exact isEmpty_cell_of_card_le_three_ofGeneratedCells
    (fun p hp ↦ (mem_fig6Generators_bounds hp).1) hkl

end ConcreteBicomplexes

end Papers.arxiv_2305_05860

end
