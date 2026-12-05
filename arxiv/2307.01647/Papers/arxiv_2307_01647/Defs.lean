module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gu, Shuaichao Wang, "The degree and
   codegree threshold for generalized triangle and some trees covering", arXiv:2307.01647,
   https://arxiv.org/abs/2307.01647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.Hypergraph.CodegreeTuran
public import PaperLib.Combinatorics.Hypergraph.LooseForest
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Core Definitions and Extremal Constructions for `arXiv:2307.01647`

Core hypergraph-covering predicates, degree/codegree covering thresholds $c_1(n, F)$ and
$c_2(n, F)$, pattern $3$-graphs ($T$, $T^1$, $T^2$, $T^3$, $S_k$, $P_k$), link graphs, $B_t^-$,
extremal constructions $G_1, \dots, G_9$ (plus balanced $G_3'$ and the `Fin 7` $S_3$-covering
counterexample), and reusable link/degree/matching bridge lemmas for Ran Gu and Shuaichao Wang
(2023), *The degree and codegree threshold for generalized triangle and some trees covering*
(`arXiv:2307.01647`, `CC BY 4.0`).

## Main declarations

- `Papers.arxiv_2307_01647.HasCoveringAt`, `HasCovering`,
  `coveringDegThreshold` ($c_1$), `coveringCodegThreshold` ($c_2$).
- `Papers.arxiv_2307_01647.genTriangle` ($T$), `HasGenTrianglePos1`, `HasGenTrianglePos2`,
  `HasGenTrianglePos3`, `starHypergraph` ($S_k$), `HasStarCenterCoveringAt`,
  `linearPath` ($P_k$, isomorphic to `loosePath 3 k`), `HasLinearPathPos2At`.
- `Papers.arxiv_2307_01647.linkGraph`, `bookGraphMinus` ($B_t^-$).
- `Papers.arxiv_2307_01647.constG1` .. `constG9`, `constG3Balanced`, `fin7S3Counterexample`.

## Source correspondence

Corresponds to Section 1 (Introduction) and Constructions 1–9 (`document.tex:151-961`).

## Formalization Notes

See `README.md#formalization-notes` for `constG3` (`Obs \ref{nnn}`), `Thm \ref{s32}` at `n = 7`,
and `Obs \ref{lower pk2}` / `Prop \ref{pk2}(i)`.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2307_01647

/-! ### 1. Hypergraph Covering Predicates and Covering Thresholds -/

section CoveringAndThresholds

variable {r : ℕ} {U V W : Type*}

/-- A vertex `u : V` in an `r`-uniform hypergraph `H` is *covered by a copy of `F`* if there exists
an injective hypergraph homomorphism `f : U → V` from `F` into `H` with `u` in the range of `f`. -/
def HasCoveringAt [DecidableEq V] (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    (u : V) : Prop :=
  ∃ f : U → V, F.IsEmbed H f ∧ u ∈ Set.range f

/-- Definitional unfolding of `HasCoveringAt`. -/
lemma hasCoveringAt_def [DecidableEq V] (F : UniformHypergraph r U)
    (H : UniformHypergraph r V) (u : V) :
    HasCoveringAt F H u ↔ ∃ f : U → V, F.IsEmbed H f ∧ u ∈ Set.range f := by rfl

/-- Characterization of `HasCoveringAt` exposing injectivity, edge preservation, and hitting `u`. -/
lemma hasCoveringAt_iff [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} {u : V} :
    HasCoveringAt F H u ↔
      ∃ f : U → V, Function.Injective f ∧ (∀ e ∈ F.edges, e.image f ∈ H.edges) ∧
        ∃ a : U, f a = u := by
  simp [hasCoveringAt_def, isEmbed_iff, isHom_iff, Set.mem_range, and_assoc]

/-- Transferring a covering at `u` along a vertex equivalence `φ : V ≃ W`. -/
lemma HasCoveringAt.mapEquiv [DecidableEq V] [DecidableEq W] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : V ≃ W) {u : V} (h : HasCoveringAt F H u) :
    HasCoveringAt F (H.mapEquiv φ) (φ u) := by
  rcases hasCoveringAt_iff.mp h with ⟨f, hfinj, hfhom, a, rfl⟩
  refine hasCoveringAt_iff.mpr ⟨φ ∘ f, φ.injective.comp hfinj, fun e he ↦ ?_, a, rfl⟩
  have himg : e.image (φ ∘ f) = (e.image f).image φ := by ext w; simp
  rw [himg, image_mem_mapEquiv_edges_iff]
  exact hfhom e he

/-- Pulling back a covering across `H.mapEquiv φ`. -/
@[simp] lemma hasCoveringAt_mapEquiv_iff [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : V ≃ W) {u : V} :
    HasCoveringAt F (H.mapEquiv φ) (φ u) ↔ HasCoveringAt F H u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapEquiv φ⟩
  have h1 := h.mapEquiv φ.symm
  have hEq : (H.mapEquiv φ).mapEquiv φ.symm = H := by
    rw [mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_id]
  simpa [hEq] using h1

/-- An `r`-uniform hypergraph `H` *has an `F`-covering* (`HasCovering F H`) if every vertex
`u : V` is covered by a copy of `F` in `H`. -/
def HasCovering [DecidableEq V] (F : UniformHypergraph r U) (H : UniformHypergraph r V) : Prop :=
  ∀ u : V, HasCoveringAt F H u

/-- Definitional unfolding of `HasCovering`. -/
lemma hasCovering_def [DecidableEq V] (F : UniformHypergraph r U) (H : UniformHypergraph r V) :
    HasCovering F H ↔ ∀ u : V, HasCoveringAt F H u := by rfl

lemma hasCovering_iff [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} : HasCovering F H ↔ ∀ u : V, HasCoveringAt F H u := by rfl

/-- Vertex bijections preserve `HasCovering`. -/
@[simp] lemma hasCovering_mapEquiv_iff [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : V ≃ W) :
    HasCovering F (H.mapEquiv φ) ↔ HasCovering F H :=
  ⟨fun h u ↦ (hasCoveringAt_mapEquiv_iff φ).mp (h (φ u)),
    fun h w ↦ by simpa using (hasCoveringAt_mapEquiv_iff φ).mpr (h (φ.symm w))⟩

/-- Decidability of `HasCoveringAt` when `U` and `V` are finite. -/
instance instDecidableHasCoveringAt [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (F : UniformHypergraph r U) (H : UniformHypergraph r V) (u : V) :
    Decidable (HasCoveringAt F H u) :=
  decidable_of_iff' _ hasCoveringAt_iff

/-- Decidability of `HasCovering` when `U` and `V` are finite. -/
instance instDecidableHasCovering [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (F : UniformHypergraph r U) (H : UniformHypergraph r V) :
    Decidable (HasCovering F H) :=
  decidable_of_iff' _ hasCovering_iff

/-- The **degree threshold for `F`-covering** `c_1(n, F)`: the largest minimum degree `H.minDegree`
among all `n`-vertex `r`-uniform hypergraphs `H` on `Fin n` having no `F`-covering (or `0` when
none exist). -/
noncomputable def coveringDegThreshold (n : ℕ) (F : UniformHypergraph r U) : ℕ := by
  classical
  exact if h : 1 ≤ n then
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp h
    ((Finset.univ : Finset (Finset ↥(complete r (Fin n)).edges)).filter
      fun I ↦ ¬ HasCovering F (ofEdgeSubset I)).sup fun I ↦ (ofEdgeSubset I).minDegree
  else 0

/-- Definitional unfolding of `coveringDegThreshold`. -/
lemma coveringDegThreshold_def (n : ℕ) (F : UniformHypergraph r U) :
    coveringDegThreshold n F = by
      classical
      exact if h : 1 ≤ n then
        let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp h
        ((Finset.univ : Finset (Finset ↥(complete r (Fin n)).edges)).filter
          fun I ↦ ¬ HasCovering F (ofEdgeSubset I)).sup fun I ↦ (ofEdgeSubset I).minDegree
      else 0 := by rfl

private lemma ofEdgeSubset_filter_eq [Fintype V] [DecidableEq V] (G : UniformHypergraph r V) :
    ofEdgeSubset ((complete r V).edges.attach.filter fun e ↦ e.1 ∈ G.edges) = G := by
  ext e
  simp only [edges_ofEdgeSubset, mem_map, Function.Embedding.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right, mem_filter, mem_attach, true_and]
  exact ⟨fun ⟨_, he⟩ ↦ he, fun he ↦ ⟨mem_edges_complete.mpr (G.edge_card e he), he⟩⟩

/-- If `1 ≤ n` and `H` is an `r`-graph on `V` (`|V| = n`) without an `F`-covering, then
`H.minDegree ≤ coveringDegThreshold n F`. -/
theorem minDegree_le_coveringDegThreshold [Fintype V] [Nonempty V] [DecidableEq V]
    {n : ℕ} {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (hcard : Fintype.card V = n) (hno : ¬ HasCovering F H) :
    H.minDegree ≤ coveringDegThreshold n F := by
  classical
  have hn : 1 ≤ n := hcard ▸ Fintype.card_pos
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let φ : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let H' := H.mapEquiv φ
  have hno' : ¬ HasCovering F H' := fun hc ↦ hno ((hasCovering_mapEquiv_iff φ).mp hc)
  let I : Finset ↥(complete r (Fin n)).edges :=
    (complete r (Fin n)).edges.attach.filter fun e ↦ e.1 ∈ H'.edges
  have hI : ofEdgeSubset I = H' := ofEdgeSubset_filter_eq H'
  have hmem : I ∈ (Finset.univ : Finset (Finset ↥(complete r (Fin n)).edges)).filter
      fun J ↦ ¬ HasCovering F (ofEdgeSubset J) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI ▸ hno'⟩
  have hmin_eq : H'.minDegree = H.minDegree := (H.isoMapEquiv φ).symm.minDegree_eq
  rw [coveringDegThreshold_def]
  split_ifs
  rw [← hmin_eq, ← hI]
  exact Finset.le_sup (f := fun J ↦ (ofEdgeSubset J).minDegree) hmem

/-- Upper-bound criterion for `coveringDegThreshold`: if every `r`-graph on `Fin n` with
`d < H.minDegree` has an `F`-covering, then `coveringDegThreshold n F ≤ d`. -/
theorem coveringDegThreshold_le_of_forall {n d : ℕ} (hn : 1 ≤ n)
    {F : UniformHypergraph r U}
    (hcov : ∀ H : UniformHypergraph r (Fin n),
      let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      d < H.minDegree → HasCovering F H) :
    coveringDegThreshold n F ≤ d := by
  classical
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [coveringDegThreshold_def]
  split_ifs
  refine Finset.sup_le fun I hI ↦ ?_
  by_contra hgt
  push Not at hgt
  exact (Finset.mem_filter.mp hI).2 (hcov (ofEdgeSubset I) hgt)

/-- Witness criterion for `coveringDegThreshold`: if some hypergraph on `Fin n` has no
`F`-covering, then some `H` on `Fin n` attains `minDegree = coveringDegThreshold n F` without an
`F`-covering. -/
theorem exists_not_hasCovering_minDegree_eq {n : ℕ} (hn : 1 ≤ n) {F : UniformHypergraph r U}
    (hex : ∃ H : UniformHypergraph r (Fin n), ¬ HasCovering F H) :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    ∃ H : UniformHypergraph r (Fin n),
      ¬ HasCovering F H ∧ H.minDegree = coveringDegThreshold n F := by
  classical
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨H₀, hH₀⟩ := hex
  let I₀ : Finset ↥(complete r (Fin n)).edges :=
    (complete r (Fin n)).edges.attach.filter fun e ↦ e.1 ∈ H₀.edges
  have hI₀ : ofEdgeSubset I₀ = H₀ := ofEdgeSubset_filter_eq H₀
  have hne : ((Finset.univ : Finset (Finset ↥(complete r (Fin n)).edges)).filter
      fun I ↦ ¬ HasCovering F (ofEdgeSubset I)).Nonempty :=
    ⟨I₀, Finset.mem_filter.mpr ⟨Finset.mem_univ I₀, hI₀ ▸ hH₀⟩⟩
  obtain ⟨I, hI, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun J ↦ (ofEdgeSubset J).minDegree)
  refine ⟨ofEdgeSubset I, (Finset.mem_filter.mp hI).2, ?_⟩
  rw [coveringDegThreshold_def]
  split_ifs
  exact hsup.symm

/-- The **codegree threshold for `F`-covering** `c_2(n, F)` (`c_{r-1}(n, F)` in general): the
largest minimum `(r - 1)`-codegree `H.minCodegree` among all `n`-vertex `r`-uniform hypergraphs `H`
on `Fin n` having no `F`-covering (or `0` when none exist). -/
noncomputable def coveringCodegThreshold (n : ℕ) (F : UniformHypergraph r U) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset ↥(complete r (Fin n)).edges)).filter
    fun I ↦ ¬ HasCovering F (ofEdgeSubset I)).sup fun I ↦ (ofEdgeSubset I).minCodegree

/-- Definitional unfolding of `coveringCodegThreshold`. -/
lemma coveringCodegThreshold_def (n : ℕ) (F : UniformHypergraph r U) :
    coveringCodegThreshold n F = by
      classical
      exact ((Finset.univ : Finset (Finset ↥(complete r (Fin n)).edges)).filter
        fun I ↦ ¬ HasCovering F (ofEdgeSubset I)).sup fun I ↦ (ofEdgeSubset I).minCodegree := by
  rfl

/-- Any `r`-graph `H` on `V` (`|V| = n`) without an `F`-covering satisfies
`H.minCodegree ≤ coveringCodegThreshold n F`. -/
theorem minCodegree_le_coveringCodegThreshold [Fintype V] [DecidableEq V]
    {n : ℕ} {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (hcard : Fintype.card V = n) (hno : ¬ HasCovering F H) :
    H.minCodegree ≤ coveringCodegThreshold n F := by
  classical
  let φ : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let H' := H.mapEquiv φ
  have hno' : ¬ HasCovering F H' := fun hc ↦ hno ((hasCovering_mapEquiv_iff φ).mp hc)
  let I : Finset ↥(complete r (Fin n)).edges :=
    (complete r (Fin n)).edges.attach.filter fun e ↦ e.1 ∈ H'.edges
  have hI : ofEdgeSubset I = H' := ofEdgeSubset_filter_eq H'
  have hmem : I ∈ (Finset.univ : Finset (Finset ↥(complete r (Fin n)).edges)).filter
      fun J ↦ ¬ HasCovering F (ofEdgeSubset J) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI ▸ hno'⟩
  have hcodeg : H'.minCodegree = H.minCodegree := minCodegree_mapEquiv φ H
  rw [coveringCodegThreshold_def, ← hcodeg, ← hI]
  exact Finset.le_sup (f := fun J ↦ (ofEdgeSubset J).minCodegree) hmem

/-- Upper-bound criterion for `coveringCodegThreshold`: if every `r`-graph on `Fin n` with
`d < H.minCodegree` has an `F`-covering, then `coveringCodegThreshold n F ≤ d`. -/
theorem coveringCodegThreshold_le_of_forall {n d : ℕ} {F : UniformHypergraph r U}
    (hcov : ∀ H : UniformHypergraph r (Fin n), d < H.minCodegree → HasCovering F H) :
    coveringCodegThreshold n F ≤ d := by
  classical
  rw [coveringCodegThreshold_def]
  refine Finset.sup_le fun I hI ↦ ?_
  by_contra hgt
  push Not at hgt
  exact (Finset.mem_filter.mp hI).2 (hcov (ofEdgeSubset I) hgt)

/-- Lower-bound witness criterion: if an `r`-graph on `Fin n` with `¬ HasCovering F H` exists, then
some such `H` attains `coveringCodegThreshold n F`. -/
theorem exists_not_hasCovering_minCodegree_eq {n : ℕ} {F : UniformHypergraph r U}
    (hex : ∃ H : UniformHypergraph r (Fin n), ¬ HasCovering F H) :
    ∃ H : UniformHypergraph r (Fin n),
      ¬ HasCovering F H ∧ H.minCodegree = coveringCodegThreshold n F := by
  classical
  obtain ⟨H₀, hH₀⟩ := hex
  let I₀ : Finset ↥(complete r (Fin n)).edges :=
    (complete r (Fin n)).edges.attach.filter fun e ↦ e.1 ∈ H₀.edges
  have hI₀ : ofEdgeSubset I₀ = H₀ := ofEdgeSubset_filter_eq H₀
  have hne : ((Finset.univ : Finset (Finset ↥(complete r (Fin n)).edges)).filter
      fun I ↦ ¬ HasCovering F (ofEdgeSubset I)).Nonempty :=
    ⟨I₀, Finset.mem_filter.mpr ⟨Finset.mem_univ I₀, hI₀ ▸ hH₀⟩⟩
  obtain ⟨I, hI, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun J ↦ (ofEdgeSubset J).minCodegree)
  exact ⟨ofEdgeSubset I, (Finset.mem_filter.mp hI).2, by rw [coveringCodegThreshold_def, ← hsup]⟩

end CoveringAndThresholds

/-! ### 2. Canonical Pattern 3-Graphs (`T`, `S_k`, `P_k`) and Specific Vertex Positions -/

section Patterns

/-- The **generalized triangle** $T$: $5$ vertices `{0, 1, 2, 3, 4}` (corresponding to
`v_1, ..., v_5`) and hyperedges `{{0, 1, 2}, {0, 1, 3}, {2, 3, 4}}`. -/
@[expose] def genTriangle : UniformHypergraph 3 (Fin 5) where
  edges := {{0, 1, 2}, {0, 1, 3}, {2, 3, 4}}
  edge_card e he := by
    rcases mem_insert.mp he with rfl | he
    · decide
    · rcases mem_insert.mp he with rfl | he
      · decide
      · rw [mem_singleton.mp he]; decide

lemma genTriangle_def :
    genTriangle.edges = {{0, 1, 2}, {0, 1, 3}, {2, 3, 4}} := rfl

@[simp] lemma mem_genTriangle_edges {e : Finset (Fin 5)} :
    e ∈ genTriangle.edges ↔ e = {0, 1, 2} ∨ e = {0, 1, 3} ∨ e = {2, 3, 4} := by
  simp [genTriangle_def]

/-- Vertex `u` is covered by a generalized triangle in position **$T^1$** (`u` plays `v_5` in
`{{s, t, x}, {s, t, y}, {x, y, u}}` with `u, s, t, x, y` pairwise distinct). -/
def HasGenTrianglePos1 {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (u : V) : Prop :=
  ∃ s t x y : V,
    ([u, s, t, x, y] : List V).Nodup ∧
      {s, t, x} ∈ H.edges ∧ {s, t, y} ∈ H.edges ∧ {x, y, u} ∈ H.edges

lemma hasGenTrianglePos1_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (u : V) :
    HasGenTrianglePos1 H u ↔
      ∃ s t x y : V,
        ([u, s, t, x, y] : List V).Nodup ∧
          {s, t, x} ∈ H.edges ∧ {s, t, y} ∈ H.edges ∧ {x, y, u} ∈ H.edges := Iff.rfl

/-- Vertex `u` is covered by a generalized triangle in position **$T^2$** (`u` plays `v_3` or `v_4`
in `{{p, q, x}, {p, q, u}, {u, x, y}}` with `u, p, q, x, y` pairwise distinct). -/
def HasGenTrianglePos2 {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (u : V) : Prop :=
  ∃ p q x y : V,
    ([u, p, q, x, y] : List V).Nodup ∧
      {p, q, x} ∈ H.edges ∧ {p, q, u} ∈ H.edges ∧ {u, x, y} ∈ H.edges

lemma hasGenTrianglePos2_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (u : V) :
    HasGenTrianglePos2 H u ↔
      ∃ p q x y : V,
        ([u, p, q, x, y] : List V).Nodup ∧
          {p, q, x} ∈ H.edges ∧ {p, q, u} ∈ H.edges ∧ {u, x, y} ∈ H.edges := Iff.rfl

/-- Vertex `u` is covered by a generalized triangle in position **$T^3$** (`u` plays `v_1` or `v_2`
in `{{u, x, y}, {u, x, z}, {y, z, f}}` with `u, x, y, z, f` pairwise distinct). -/
def HasGenTrianglePos3 {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (u : V) : Prop :=
  ∃ x y z f : V,
    ([u, x, y, z, f] : List V).Nodup ∧
      {u, x, y} ∈ H.edges ∧ {u, x, z} ∈ H.edges ∧ {y, z, f} ∈ H.edges

lemma hasGenTrianglePos3_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (u : V) :
    HasGenTrianglePos3 H u ↔
      ∃ x y z f : V,
        ([u, x, y, z, f] : List V).Nodup ∧
          {u, x, y} ∈ H.edges ∧ {u, x, z} ∈ H.edges ∧ {y, z, f} ∈ H.edges := Iff.rfl

/-- Any of $T^1$, $T^2$, $T^3$ yields a covering of `u` by `genTriangle`. -/
theorem hasCoveringAt_genTriangle_iff {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u : V} :
    HasCoveringAt genTriangle H u ↔
      HasGenTrianglePos1 H u ∨ HasGenTrianglePos2 H u ∨ HasGenTrianglePos3 H u := by
  classical
  constructor
  · intro h
    rcases hasCoveringAt_iff.mp h with ⟨f, hfinj, hfhom, a, rfl⟩
    have h012 : {f 0, f 1, f 2} ∈ H.edges := by
      have hm := hfhom {0, 1, 2} (by simp)
      rwa [image_insert, image_insert, image_singleton] at hm
    have h013 : {f 0, f 1, f 3} ∈ H.edges := by
      have hm := hfhom {0, 1, 3} (by simp)
      rwa [image_insert, image_insert, image_singleton] at hm
    have h234 : {f 2, f 3, f 4} ∈ H.edges := by
      have hm := hfhom {2, 3, 4} (by simp)
      rwa [image_insert, image_insert, image_singleton] at hm
    have hnd : ∀ l : List (Fin 5), l.Nodup → (l.map f).Nodup := fun l hl ↦ hl.map hfinj
    fin_cases a
    · refine Or.inr (Or.inr ⟨f 1, f 2, f 3, f 4, hnd [0, 1, 2, 3, 4] (by decide),
        h012, h013, h234⟩)
    · refine Or.inr (Or.inr ⟨f 0, f 2, f 3, f 4, hnd [1, 0, 2, 3, 4] (by decide), ?_, ?_, h234⟩)
      · convert h012 using 1; ext w; simp; tauto
      · convert h013 using 1; ext w; simp; tauto
    · refine Or.inr (Or.inl ⟨f 0, f 1, f 3, f 4, hnd [2, 0, 1, 3, 4] (by decide),
        h013, h012, h234⟩)
    · refine Or.inr (Or.inl ⟨f 0, f 1, f 2, f 4, hnd [3, 0, 1, 2, 4] (by decide),
        h012, h013, ?_⟩)
      convert h234 using 1; ext w; simp; tauto
    · exact Or.inl ⟨f 0, f 1, f 2, f 3, hnd [4, 0, 1, 2, 3] (by decide), h012, h013, h234⟩
  · rintro (⟨s, t, x, y, hnd, h1, h2, h3⟩ | ⟨p, q, x, y, hnd, h1, h2, h3⟩ |
      ⟨x, y, z, f', hnd, h1, h2, h3⟩)
    · let g : Fin 5 → V := ![s, t, x, y, u]
      have hg : Function.Injective g := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [g, List.nodup_cons]
      refine hasCoveringAt_iff.mpr ⟨g, hg, fun e he ↦ ?_, 4, rfl⟩
      rcases mem_genTriangle_edges.mp he with rfl | rfl | rfl <;>
        simpa [g, image_insert, image_singleton] using ‹_›
    · let g : Fin 5 → V := ![p, q, x, u, y]
      have hg : Function.Injective g := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [g, List.nodup_cons]
      refine hasCoveringAt_iff.mpr ⟨g, hg, fun e he ↦ ?_, 3, rfl⟩
      rcases mem_genTriangle_edges.mp he with rfl | rfl | rfl
      · simpa [g, image_insert, image_singleton] using h1
      · simpa [g, image_insert, image_singleton] using h2
      · convert h3 using 1; ext w; simp [g]; tauto
    · let g : Fin 5 → V := ![u, x, y, z, f']
      have hg : Function.Injective g := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [g, List.nodup_cons]
      refine hasCoveringAt_iff.mpr ⟨g, hg, fun e he ↦ ?_, 0, rfl⟩
      rcases mem_genTriangle_edges.mp he with rfl | rfl | rfl <;>
        simpa [g, image_insert, image_singleton] using ‹_›

/-- The `i`-th edge `{0, 2 * i + 1, 2 * i + 2}` of the `3`-uniform `k`-star `starHypergraph k`. -/
def starHypergraphEdge (k : ℕ) (i : Fin k) : Finset (Fin (2 * k + 1)) :=
  {0, ⟨2 * i.1 + 1, by omega⟩, ⟨2 * i.1 + 2, by omega⟩}

lemma starHypergraphEdge_def (k : ℕ) (i : Fin k) :
    starHypergraphEdge k i = {0, ⟨2 * i.1 + 1, by omega⟩, ⟨2 * i.1 + 2, by omega⟩} := by rfl

private lemma card_starHypergraphEdge (k : ℕ) (i : Fin k) :
    (starHypergraphEdge k i).card = 3 := by
  have h01 : (0 : Fin (2 * k + 1)) ≠ ⟨2 * i.1 + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h02 : (0 : Fin (2 * k + 1)) ≠ ⟨2 * i.1 + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h12 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2 * i.1 + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hnot : (0 : Fin (2 * k + 1)) ∉
      ({⟨2 * i.1 + 1, by omega⟩, ⟨2 * i.1 + 2, by omega⟩} : Finset (Fin (2 * k + 1))) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨h01, h02⟩
  exact (card_insert_of_notMem hnot).trans (by rw [card_pair h12])

/-- The `3`-uniform **`k`-star** $S_k$ on `Fin (2 * k + 1)` with center `0` and `k` hyperedges
`{0, 2 * i + 1, 2 * i + 2}` for `i : Fin k`. -/
def starHypergraph (k : ℕ) : UniformHypergraph 3 (Fin (2 * k + 1)) where
  edges := Finset.univ.image (starHypergraphEdge k)
  edge_card _ he := by
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact card_starHypergraphEdge k i

lemma starHypergraph_edges_def (k : ℕ) :
    (starHypergraph k).edges = Finset.univ.image (starHypergraphEdge k) := by rfl

@[simp] lemma mem_starHypergraph_edges {k : ℕ} {e : Finset (Fin (2 * k + 1))} :
    e ∈ (starHypergraph k).edges ↔
      ∃ i : Fin k, ({0, ⟨2 * i.1 + 1, by omega⟩, ⟨2 * i.1 + 2, by omega⟩} :
        Finset (Fin (2 * k + 1))) = e := by
  rw [starHypergraph_edges_def]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, starHypergraphEdge_def]

/-- Vertex `u` is the **center** of a copy of $S_k$ in `H` (`f 0 = u`). -/
def HasStarCenterCoveringAt {V : Type*} [DecidableEq V] (k : ℕ) (H : UniformHypergraph 3 V)
    (u : V) : Prop :=
  ∃ f : Fin (2 * k + 1) → V, (starHypergraph k).IsEmbed H f ∧ f 0 = u

lemma hasStarCenterCoveringAt_def {V : Type*} [DecidableEq V] (k : ℕ)
    (H : UniformHypergraph 3 V) (u : V) :
    HasStarCenterCoveringAt k H u ↔
      ∃ f : Fin (2 * k + 1) → V, (starHypergraph k).IsEmbed H f ∧ f 0 = u := Iff.rfl

theorem HasStarCenterCoveringAt.hasCoveringAt {V : Type*} [DecidableEq V] {k : ℕ}
    {H : UniformHypergraph 3 V} {u : V} (h : HasStarCenterCoveringAt k H u) :
    HasCoveringAt (starHypergraph k) H u := by
  rcases h with ⟨f, hf, h0⟩
  exact ⟨f, hf, 0, h0⟩

/-- The `3`-uniform **linear `k`-path** $P_k$, instantiated directly via the canonical
`PaperLib` carrier `TauCeti.UniformHypergraph.loosePath 3 k` on `Fin (1 + 2 * k)`. -/
abbrev linearPath (k : ℕ) : UniformHypergraph 3 (Fin (1 + 2 * k)) := loosePath 3 k

/-- The edges of `linearPath k` are `{2 * j, 2 * j + 1, 2 * j + 2}` for `j : Fin k`. -/
theorem mem_linearPath_edges_iff {k : ℕ} {e : Finset (Fin (1 + 2 * k))} :
    e ∈ (linearPath k).edges ↔
      ∃ j : Fin k, {⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩,
        ⟨2 * j.1 + 2, by omega⟩} = e := by
  rw [mem_edges_loosePath_iff]
  refine exists_congr fun j ↦ ?_
  have heq : loosePathEdge 3 k j =
      ({⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩, ⟨2 * j.1 + 2, by omega⟩} :
        Finset (Fin (1 + 2 * k))) := by
    ext v
    rw [mem_loosePathEdge_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [heq]

/-- Isomorphism between `starHypergraph 2` ($S_2$) and `linearPath 2` ($P_2$) via `Fin 5`
relabelling sending center `0 ↦ 2`. -/
def starTwoIsoLinearPathTwo : (starHypergraph 2).Iso (linearPath 2) where
  toEquiv :=
    { toFun := ![2, 0, 1, 3, 4]
      invFun := ![1, 2, 0, 3, 4]
      left_inv := by decide
      right_inv := by decide }
  mem_edges_iff e _ := by
    constructor
    · intro he
      rcases mem_starHypergraph_edges.mp he with ⟨i, hi⟩
      rw [← hi, mem_linearPath_edges_iff]
      fin_cases i
      · refine ⟨0, ?_⟩
        ext x; fin_cases x <;> decide
      · refine ⟨1, ?_⟩
        ext x; fin_cases x <;> decide
    · intro he
      rw [mem_linearPath_edges_iff] at he
      rcases he with ⟨j, hj⟩
      let φ : Fin 5 ≃ Fin 5 :=
        { toFun := ![2, 0, 1, 3, 4]
          invFun := ![1, 2, 0, 3, 4]
          left_inv := by decide
          right_inv := by decide }
      have he_eq : e = ({⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩,
          ⟨2 * j.1 + 2, by omega⟩} : Finset (Fin 5)).map φ.symm.toEmbedding := by
        calc
          e = (e.map φ.toEmbedding).map φ.symm.toEmbedding := by
            ext x
            simp only [Finset.mem_map, Equiv.toEmbedding_apply]
            exact ⟨fun hx ↦ ⟨φ x, ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩,
              fun ⟨y, ⟨z, hz, hy⟩, hyx⟩ ↦ by
                have : z = x := by rw [← hyx, ← hy, φ.symm_apply_apply]
                exact this ▸ hz⟩
          _ = ({⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩,
              ⟨2 * j.1 + 2, by omega⟩} : Finset (Fin 5)).map φ.symm.toEmbedding := by
            rw [show e.map φ.toEmbedding = {⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩,
              ⟨2 * j.1 + 2, by omega⟩} from hj.symm]
      rw [he_eq, mem_starHypergraph_edges]
      fin_cases j
      · refine ⟨0, ?_⟩
        ext x; fin_cases x <;> simp [φ]
      · refine ⟨1, ?_⟩
        ext x; fin_cases x <;> simp [φ]

/-- Covering by `starHypergraph 2` ($S_2$) agrees with covering by `linearPath 2` ($P_2$). -/
theorem hasCoveringAt_starTwo_iff_linearPathTwo {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u : V} :
    HasCoveringAt (starHypergraph 2) H u ↔ HasCoveringAt (linearPath 2) H u := by
  classical
  constructor
  · intro h
    rcases hasCoveringAt_iff.mp h with ⟨f, hfinj, hfhom, a, rfl⟩
    refine hasCoveringAt_iff.mpr ⟨f ∘ starTwoIsoLinearPathTwo.symm,
      hfinj.comp (EquivLike.injective _), fun e he ↦ ?_,
      starTwoIsoLinearPathTwo a, by simp [← Iso.coe_toEquiv]⟩
    have himg : e.image (f ∘ starTwoIsoLinearPathTwo.symm) =
        (e.map starTwoIsoLinearPathTwo.symm.toEquiv.toEmbedding).image f := by
      ext x
      simp only [Finset.mem_image, Finset.mem_map, Equiv.toEmbedding_apply,
        Function.comp_apply]
      exact ⟨fun ⟨b, hb, hx⟩ ↦ ⟨starTwoIsoLinearPathTwo.symm b, ⟨b, hb, rfl⟩, hx⟩,
        fun ⟨c, ⟨b, hb, hbc⟩, hx⟩ ↦ ⟨b, hb, hbc.symm ▸ hx⟩⟩
    rw [himg]
    exact hfhom _ (starTwoIsoLinearPathTwo.symm.map_mem_edges_iff.mpr he)
  · intro h
    rcases hasCoveringAt_iff.mp h with ⟨f, hfinj, hfhom, a, rfl⟩
    refine hasCoveringAt_iff.mpr ⟨f ∘ starTwoIsoLinearPathTwo,
      hfinj.comp (EquivLike.injective _), fun e he ↦ ?_,
      starTwoIsoLinearPathTwo.symm a, by simp [← Iso.coe_toEquiv]⟩
    have himg : e.image (f ∘ starTwoIsoLinearPathTwo) =
        (e.map starTwoIsoLinearPathTwo.toEquiv.toEmbedding).image f := by
      ext x
      simp only [Finset.mem_image, Finset.mem_map, Equiv.toEmbedding_apply,
        Function.comp_apply]
      exact ⟨fun ⟨b, hb, hx⟩ ↦ ⟨starTwoIsoLinearPathTwo b, ⟨b, hb, rfl⟩, hx⟩,
        fun ⟨c, ⟨b, hb, hbc⟩, hx⟩ ↦ ⟨b, hb, hbc.symm ▸ hx⟩⟩
    rw [himg]
    exact hfhom _ (starTwoIsoLinearPathTwo.map_mem_edges_iff.mpr he)

/-- Vertex `u` is covered by a `P_3` in the center-adjacent position (`Thm \ref{p32 position 2}`):
there exist pairwise distinct vertices `u, v₁, v₂, v₃, v₄, v₅, v₆` with edges
`{{u, v₁, v₂}, {u, v₃, v₄}, {v₄, v₅, v₆}}`. -/
def HasLinearPathPos2At {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (u : V) : Prop :=
  ∃ v₁ v₂ v₃ v₄ v₅ v₆ : V,
    ([u, v₁, v₂, v₃, v₄, v₅, v₆] : List V).Nodup ∧
      {u, v₁, v₂} ∈ H.edges ∧ {u, v₃, v₄} ∈ H.edges ∧ {v₄, v₅, v₆} ∈ H.edges

lemma hasLinearPathPos2At_def {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (u : V) :
    HasLinearPathPos2At H u ↔
      ∃ v₁ v₂ v₃ v₄ v₅ v₆ : V,
        ([u, v₁, v₂, v₃, v₄, v₅, v₆] : List V).Nodup ∧
          {u, v₁, v₂} ∈ H.edges ∧ {u, v₃, v₄} ∈ H.edges ∧ {v₄, v₅, v₆} ∈ H.edges := Iff.rfl

/-- `HasLinearPathPos2At H u` implies `HasCoveringAt (linearPath 3) H u`. -/
theorem HasLinearPathPos2At.hasCoveringAt {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u : V} (h : HasLinearPathPos2At H u) :
    HasCoveringAt (linearPath 3) H u := by
  classical
  rcases h with ⟨v₁, v₂, v₃, v₄, v₅, v₆, hnd, h1, h2, h3⟩
  let g : Fin 7 → V := ![v₁, v₂, u, v₃, v₄, v₅, v₆]
  have hg : Function.Injective g := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [g, List.nodup_cons]
  refine hasCoveringAt_iff.mpr ⟨g, hg, fun e he ↦ ?_, 2, rfl⟩
  rw [mem_linearPath_edges_iff] at he
  rcases he with ⟨j, hj⟩
  rw [← hj]
  fin_cases j
  · convert h1 using 1; ext w; simp [g]; tauto
  · convert h2 using 1; ext w; simp [g]
  · convert h3 using 1; ext w; simp [g]

end Patterns

/-! ### 3. Link Graph, `B_t^-`, and Degree / Matching Bridges -/

section LinkGraphAndBookMinus

/-- The **link graph** $G_u$ of a vertex `u` in a `3`-uniform hypergraph `H`: the simple graph
on `{x : V // x ≠ u}` where `x ~ y` iff `{u, x, y} ∈ H.edges` (and `x ≠ y`). -/
def linkGraph {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (u : V) :
    SimpleGraph {x : V // x ≠ u} where
  Adj x y := x ≠ y ∧ ({u, x.1, y.1} : Finset V) ∈ H.edges
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by convert h.2 using 1; ext w; simp; tauto⟩⟩
  loopless := ⟨fun x h ↦ h.1 rfl⟩

lemma linkGraph_adj_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {u : V}
    {x y : {x : V // x ≠ u}} :
    (linkGraph H u).Adj x y ↔ x ≠ y ∧ ({u, x.1, y.1} : Finset V) ∈ H.edges := Iff.rfl

instance instDecidableRelLinkGraphAdj {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (u : V) : DecidableRel (linkGraph H u).Adj :=
  fun _ _ ↦ decidable_of_iff' _ linkGraph_adj_iff

/-- Vertex degree in `linkGraph H u` equals pair codegree `H.codegree {u, x.1}`. -/
theorem degree_linkGraph_eq_codegree {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (u : V) (x : {x : V // x ≠ u}) :
    (linkGraph H u).degree x = H.codegree {u, x.1} := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← H.card_neighborhood_eq_codegree (by omega)
    (card_pair x.2.symm)]
  refine card_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset, linkGraph_adj_iff] at hy
    rw [mem_neighborhood_iff_insert (by omega) (card_pair x.2.symm)]
    refine ⟨?_, ?_⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨y.2, fun heq ↦ hy.1 (Subtype.ext heq.symm)⟩
    · convert hy.2 using 1; ext w; simp; tauto
  · intro y hy
    rw [mem_neighborhood_iff_insert (by omega) (card_pair x.2.symm),
      mem_insert, mem_singleton, not_or] at hy
    refine ⟨⟨y, hy.1.1⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, linkGraph_adj_iff]
    refine ⟨fun h ↦ hy.1.2 (congrArg Subtype.val h).symm, ?_⟩
    convert hy.2 using 1; ext w; simp; tauto

/-- Minimum codegree lower bound transfers to minimum degree of `linkGraph H u`. -/
theorem minCodegree_le_minDegree_linkGraph {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (u : V) (hcard : 2 ≤ Fintype.card V) :
    H.minCodegree ≤ (linkGraph H u).minDegree := by
  classical
  have hne : Nonempty {x : V // x ≠ u} := by
    by_contra hem
    have hall : ∀ v : V, v = u := fun v ↦ by_contra fun hv ↦ hem ⟨⟨v, hv⟩⟩
    have hsub : Subsingleton V := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun x ↦ ?_
  rw [degree_linkGraph_eq_codegree]
  exact H.minCodegree_le_codegree (card_pair x.2.symm)

/-- Edge count of `linkGraph H u` equals vertex degree `H.degree u`. -/
theorem card_edgeFinset_linkGraph_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (u : V) :
    #(linkGraph H u).edgeFinset = H.degree u := by
  classical
  rw [degree_def, incEdges_def]
  refine card_bij (fun e _ ↦ e.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩ |>.cons u
      (by simp)) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, linkGraph_adj_iff] at he
    have hto : (s(x, y) : Sym2 {z : V // z ≠ u}).toFinset = {x, y} := by
      ext z; simp [Sym2.mem_toFinset]
    simp only [mem_filter, hto, map_insert, map_singleton, Function.Embedding.coeFn_mk,
      cons_eq_insert]
    exact ⟨he.2, mem_insert_self u _⟩
  · intro e₁ he₁ e₂ he₂ hEq
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with | _ x₂ y₂ =>
    let emb : {z : V // z ≠ u} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hu₁ : u ∉ (s(x₁, y₁) : Sym2 {z : V // z ≠ u}).toFinset.map emb := by
      intro hmem
      rcases mem_map.mp hmem with ⟨z, _, hz⟩
      exact z.2 hz
    have hu₂ : u ∉ (s(x₂, y₂) : Sym2 {z : V // z ≠ u}).toFinset.map emb := by
      intro hmem
      rcases mem_map.mp hmem with ⟨z, _, hz⟩
      exact z.2 hz
    have hsub : (s(x₁, y₁) : Sym2 {z : V // z ≠ u}).toFinset.map emb =
        (s(x₂, y₂) : Sym2 {z : V // z ≠ u}).toFinset.map emb := by
      have her := congrArg (fun s : Finset V ↦ s.erase u) hEq
      have her1 : (insert u ((s(x₁, y₁) : Sym2 {z : V // z ≠ u}).toFinset.map emb)).erase u =
          (s(x₁, y₁) : Sym2 {z : V // z ≠ u}).toFinset.map emb := Finset.erase_insert hu₁
      have her2 : (insert u ((s(x₂, y₂) : Sym2 {z : V // z ≠ u}).toFinset.map emb)).erase u =
          (s(x₂, y₂) : Sym2 {z : V // z ≠ u}).toFinset.map emb := Finset.erase_insert hu₂
      simp only [cons_eq_insert] at her
      exact her1.symm.trans (her.trans her2)
    have hto : (s(x₁, y₁) : Sym2 {z : V // z ≠ u}).toFinset =
        (s(x₂, y₂) : Sym2 {z : V // z ≠ u}).toFinset :=
      Finset.map_injective emb hsub
    have hmem₁ : x₁ ∈ (s(x₂, y₂) : Sym2 {z : V // z ≠ u}).toFinset :=
      hto ▸ (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x₁ y₁))
    have hmem₂ : y₁ ∈ (s(x₂, y₂) : Sym2 {z : V // z ≠ u}).toFinset :=
      hto ▸ (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x₁ y₁))
    have hx₁ : x₁ = x₂ ∨ x₁ = y₂ := by simpa [Sym2.mem_toFinset] using hmem₁
    have hy₁ : y₁ = x₂ ∨ y₁ = y₂ := by simpa [Sym2.mem_toFinset] using hmem₂
    have hx₁₂ : x₁ ≠ y₁ := ((SimpleGraph.mem_edgeFinset.mp he₁).1)
    rcases hx₁ with rfl | rfl <;> rcases hy₁ with rfl | rfl
    · exact (hx₁₂ rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hx₁₂ rfl).elim
  · intro e he
    rcases mem_filter.mp he with ⟨heH, hue⟩
    have hcard_er : #(e.erase u) = 2 := by
      rw [card_erase_of_mem hue, H.edge_card e heH]
    rcases card_eq_two.mp hcard_er with ⟨a, b, hab, her⟩
    have hau : a ≠ u := (mem_erase.mp (her ▸ mem_insert_self a {b})).1
    have hbu : b ≠ u := (mem_erase.mp (her ▸ mem_insert_of_mem (mem_singleton_self b))).1
    let x : {z : V // z ≠ u} := ⟨a, hau⟩
    let y : {z : V // z ≠ u} := ⟨b, hbu⟩
    have hxy : x ≠ y := fun h ↦ hab (congrArg Subtype.val h)
    have hins : ({u, a, b} : Finset V) = e := by
      rw [← insert_erase hue, her]
    refine ⟨s(x, y), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, linkGraph_adj_iff]
      exact ⟨hxy, hins.symm ▸ heH⟩
    · rw [cons_eq_insert]
      ext w
      simp only [mem_insert, mem_map, Sym2.mem_toFinset, Sym2.mem_iff,
        Function.Embedding.coeFn_mk, exists_eq_or_imp, exists_eq_left]
      rw [← hins]
      simp only [mem_insert, mem_singleton, x, y]
      tauto

/-- A `k`-matching in `linkGraph H u` yields `HasStarCenterCoveringAt k H u`. -/
theorem hasStarCenterCoveringAt_of_hasMatchingOfSize_linkGraph {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u : V} {k : ℕ}
    (hm : SimpleGraph.HasMatchingOfSize (linkGraph H u) k) :
    HasStarCenterCoveringAt k H u := by
  classical
  rcases hm with ⟨M, hM, hMcard⟩
  let σ : Fin k ≃ M := (Fintype.equivFinOfCardEq (by simp [hMcard])).symm
  have hex : ∀ i : Fin k, ∃ p : {x : V // x ≠ u} × {x : V // x ≠ u},
      s(p.1, p.2) = (σ i).1 ∧ p.1 ≠ p.2 := fun i ↦ by
    obtain ⟨e, he⟩ := σ i
    induction e using Sym2.ind with | _ a b =>
    have hadj : (linkGraph H u).Adj a b := hM.1 he
    exact ⟨(a, b), rfl, hadj.1⟩
  let pick (i : Fin k) : {x : V // x ≠ u} × {x : V // x ≠ u} := Classical.choose (hex i)
  have hpick : ∀ i : Fin k, s((pick i).1, (pick i).2) = (σ i).1 ∧ (pick i).1 ≠ (pick i).2 :=
    fun i ↦ Classical.choose_spec (hex i)
  have hmem_pair : ∀ i : Fin k, (pick i).1 ∈ (σ i).1 ∧ (pick i).2 ∈ (σ i).1 := fun i ↦ by
    rw [← (hpick i).1]; exact ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
  let f : Fin (2 * k + 1) → V := fun m ↦
    if hm0 : m.1 = 0 then u
    else
      let q := (m.1 - 1) / 2
      have hqk : q < k := by omega
      if (m.1 - 1) % 2 = 0 then (pick ⟨q, hqk⟩).1.1 else (pick ⟨q, hqk⟩).2.1
  have hf0 : f 0 = u := by simp [f]
  have hfinj : Function.Injective f := fun m₁ m₂ hfeq ↦ by
    by_cases h1 : m₁.1 = 0 <;> by_cases h2 : m₂.1 = 0
    · exact Fin.ext (h1.trans h2.symm)
    · have hne : f m₂ ≠ u := by
        simp only [f, h2, ↓reduceDIte]
        split_ifs
        · exact (pick ⟨(m₂.1 - 1) / 2, by omega⟩).1.2
        · exact (pick ⟨(m₂.1 - 1) / 2, by omega⟩).2.2
      have hm1 : f m₁ = u := by dsimp only [f]; split_ifs; rfl
      exact absurd (hm1.symm.trans hfeq) hne.symm
    · have hne : f m₁ ≠ u := by
        simp only [f, h1, ↓reduceDIte]
        split_ifs
        · exact (pick ⟨(m₁.1 - 1) / 2, by omega⟩).1.2
        · exact (pick ⟨(m₁.1 - 1) / 2, by omega⟩).2.2
      have hm2 : f m₂ = u := by dsimp only [f]; split_ifs; rfl
      exact absurd (hfeq.trans hm2) hne
    · simp only [f, h1, h2, ↓reduceDIte] at hfeq
      let q₁ : Fin k := ⟨(m₁.1 - 1) / 2, by omega⟩
      let q₂ : Fin k := ⟨(m₂.1 - 1) / 2, by omega⟩
      let v₁ : {x : V // x ≠ u} :=
        if (m₁.1 - 1) % 2 = 0 then (pick q₁).1 else (pick q₁).2
      let v₂ : {x : V // x ≠ u} :=
        if (m₂.1 - 1) % 2 = 0 then (pick q₂).1 else (pick q₂).2
      have hv_eq : v₁ = v₂ := by
        refine Subtype.ext ?_
        dsimp only [v₁, v₂, q₁, q₂]
        split_ifs at hfeq ⊢ <;> exact hfeq
      have hv₁_mem : v₁ ∈ (σ q₁).1 := by
        dsimp only [v₁]; split_ifs
        · exact (hmem_pair q₁).1
        · exact (hmem_pair q₁).2
      have hv₂_mem : v₂ ∈ (σ q₂).1 := by
        dsimp only [v₂]; split_ifs
        · exact (hmem_pair q₂).1
        · exact (hmem_pair q₂).2
      have hσ_eq : (σ q₁).1 = (σ q₂).1 :=
        SimpleGraph.IsMatchingSet.eq_of_mem hM (σ q₁).2 (σ q₂).2 hv₁_mem (hv_eq ▸ hv₂_mem)
      have hq_eq : q₁ = q₂ := σ.injective (Subtype.ext hσ_eq)
      have hq_val : (m₁.1 - 1) / 2 = (m₂.1 - 1) / 2 := congrArg Fin.val hq_eq
      have hpar : (m₁.1 - 1) % 2 = (m₂.1 - 1) % 2 := by
        by_contra hne_par
        have hdiff := (hpick q₁).2
        dsimp only [v₁, v₂] at hv_eq
        rw [hq_eq] at hv_eq
        split_ifs at hv_eq with hp1 hp2 hp2
        · exact hne_par (hp1.trans hp2.symm)
        · exact hdiff (by simpa [hq_eq] using hv_eq)
        · exact hdiff (by simpa [hq_eq] using hv_eq.symm)
        · have hm1 : (m₁.1 - 1) % 2 = 1 := by omega
          have hm2 : (m₂.1 - 1) % 2 = 1 := by omega
          exact hne_par (hm1.trans hm2.symm)
      exact Fin.ext (by omega)
  refine ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩, hf0⟩
  rcases mem_starHypergraph_edges.mp he with ⟨i, rfl⟩
  have hf1 : f ⟨2 * i.1 + 1, by omega⟩ = (pick i).1.1 := by
    have hdiv : (2 * i.1) / 2 = i.1 := by omega
    have hmod : (2 * i.1) % 2 = 0 := by omega
    simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel, hdiv, hmod, ↓reduceIte]
  have hf2 : f ⟨2 * i.1 + 2, by omega⟩ = (pick i).2.1 := by
    have hdiv : (2 * i.1 + 1) / 2 = i.1 := by omega
    have hmod : (2 * i.1 + 1) % 2 = 1 := by omega
    simp only [f, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceDIte,
      show 2 * i.1 + 2 - 1 = 2 * i.1 + 1 by omega, hdiv, hmod, one_ne_zero, ↓reduceIte]
  rw [image_insert, image_insert, image_singleton, hf0, hf1, hf2]
  have hadj : (linkGraph H u).Adj (pick i).1 (pick i).2 := by
    have hs : s((pick i).1, (pick i).2) ∈ (linkGraph H u).edgeSet := by
      rw [(hpick i).1]; exact hM.1 (σ i).2
    exact hs
  exact (linkGraph_adj_iff.mp hadj).2

/-- The graph **$B_t^-$** obtained by deleting the spine edge `{inl 0, inl 1}` from `bookGraph t`
(equivalently the complete bipartite graph $K_{2, t}$ on `Fin 2 ⊕ Fin t`). -/
def bookGraphMinus (t : ℕ) : SimpleGraph (Fin 2 ⊕ Fin t) :=
  (SimpleGraph.bookGraph t).deleteEdges {s(Sum.inl 0, Sum.inl 1)}

lemma bookGraphMinus_def (t : ℕ) :
    bookGraphMinus t = (SimpleGraph.bookGraph t).deleteEdges {s(Sum.inl 0, Sum.inl 1)} := by rfl

instance instDecidableRelBookGraphMinusAdj (t : ℕ) :
    DecidableRel (bookGraphMinus t).Adj := fun x y ↦ by
  rw [bookGraphMinus_def, SimpleGraph.deleteEdges_adj]
  exact inferInstance

@[simp] lemma bookGraphMinus_adj_inl {t : ℕ} {u v : Fin 2} :
    (bookGraphMinus t).Adj (.inl u) (.inl v) ↔ False := by
  rw [bookGraphMinus, SimpleGraph.deleteEdges_adj, SimpleGraph.bookGraph_adj_inl]
  fin_cases u <;> fin_cases v <;> simp [Sym2.eq_swap]

@[simp] lemma bookGraphMinus_adj_inr {t : ℕ} {u v : Fin t} :
    (bookGraphMinus t).Adj (.inr u) (.inr v) ↔ False := by
  simp [bookGraphMinus]

@[simp] lemma bookGraphMinus_adj_inl_inr {t : ℕ} (u : Fin 2) (v : Fin t) :
    (bookGraphMinus t).Adj (.inl u) (.inr v) := by
  simp [bookGraphMinus]

@[simp] lemma bookGraphMinus_adj_inr_inl {t : ℕ} (v : Fin t) (u : Fin 2) :
    (bookGraphMinus t).Adj (.inr v) (.inl u) := by
  simp [bookGraphMinus]

end LinkGraphAndBookMinus

/-! ### 4. Extremal Constructions $G_1, \dots, G_9$ and Refutation Witnesses -/

section Constructions

/-- **Construction 1 / 7** ($G_1 = G_7$): for a fixed vertex `u : Fin n`, the `3`-graph whose
hyperedges are all `3`-subsets containing `u` (`{u} ∨ (V \ {u}).powersetCard 2`). -/
def constG1 (n : ℕ) (u : Fin n) : UniformHypergraph 3 (Fin n) where
  edges := (Finset.univ.powersetCard 3).filter (u ∈ ·)
  edge_card _e he := (mem_powersetCard.mp (mem_filter.mp he).1).2

@[simp] lemma mem_constG1_edges {n : ℕ} {u : Fin n} {e : Finset (Fin n)} :
    e ∈ (constG1 n u).edges ↔ e.card = 3 ∧ u ∈ e := by
  simp [constG1, mem_powersetCard, and_comm]

/-- **Construction 2** ($G_2$): for `k ≥ 4`, vertex set `Option (Fin k × Fin 3)` (size `3k + 1`,
`none` represents `u` and `some (i, j)` represents the `j`-th vertex of block `C_i`). Edges:
- Type 1: `K_4^3` on `{none} ∪ C_i` for every `i : Fin k`;
- Type 2: for distinct blocks `a, b, c : Fin k` and `j_a, j_b, j_c : Fin 3`, `{some (a, j_a),
  some (b, j_b), some (c, j_c)}` is an edge iff `j_a + j_b + j_c = 0` in `Fin 3`. -/
def constG2 (k : ℕ) : UniformHypergraph 3 (Option (Fin k × Fin 3)) where
  edges :=
    let type1 := Finset.univ.biUnion fun i : Fin k ↦
      (insert (none : Option (Fin k × Fin 3))
        (Finset.univ.image fun j : Fin 3 ↦ some (i, j))).powersetCard 3
    let type2 := Finset.univ.filter fun e : Finset (Option (Fin k × Fin 3)) ↦
      ∃ (a b c : Fin k) (ja jb jc : Fin 3),
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (ja + jb + jc : Fin 3) = 0 ∧
          e = {some (a, ja), some (b, jb), some (c, jc)}
    type1 ∪ type2
  edge_card e he := by
    rcases mem_union.mp he with h1 | h2
    · rcases mem_biUnion.mp h1 with ⟨i, _, hi⟩
      exact (mem_powersetCard.mp hi).2
    · rcases (mem_filter.mp h2).2 with ⟨a, b, c, ja, jb, jc, hab, hac, hbc, _, rfl⟩
      have h12 : (some (a, ja) : Option (Fin k × Fin 3)) ≠ some (b, jb) := by
        intro h; exact hab (congrArg Prod.fst (Option.some.inj h))
      have h13 : (some (a, ja) : Option (Fin k × Fin 3)) ≠ some (c, jc) := by
        intro h; exact hac (congrArg Prod.fst (Option.some.inj h))
      have h23 : (some (b, jb) : Option (Fin k × Fin 3)) ≠ some (c, jc) := by
        intro h; exact hbc (congrArg Prod.fst (Option.some.inj h))
      rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]

@[simp] lemma mem_constG2_edges {k : ℕ} {e : Finset (Option (Fin k × Fin 3))} :
    e ∈ (constG2 k).edges ↔
      (∃ i : Fin k, e.card = 3 ∧ ∀ v ∈ e, v = none ∨ ∃ j : Fin 3, v = some (i, j)) ∨
      (∃ (a b c : Fin k) (ja jb jc : Fin 3),
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (ja + jb + jc : Fin 3) = 0 ∧
          e = {some (a, ja), some (b, jb), some (c, jc)}) := by
  simp only [constG2, mem_union, mem_biUnion, mem_univ, true_and, mem_powersetCard,
    mem_filter, subset_iff, mem_insert, mem_image]
  refine or_congr (exists_congr fun i ↦ ?_) Iff.rfl
  rw [and_comm]
  exact and_congr Iff.rfl (forall₂_congr fun v _ ↦ by
    refine or_congr Iff.rfl ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩)

/-- General 4-part construction `G_3(n, m_1, m_2)` on `Fin n` (`0` = `u`, `1..m_1` = `A_1`,
`m_1+1..m_1+m_2` = `A_2`, `m_1+m_2+1..n-1` = `B`):
`E = ({u} ∨ A_1 ∨ A_2) ∪ (A_1 ∨ A_2 ∨ B) ∪ C(B, 3)`. -/
def constG3Part (n m₁ m₂ : ℕ) : UniformHypergraph 3 (Fin n) where
  edges :=
    let pU (v : Fin n) : Bool := decide (v.1 = 0)
    let p1 (v : Fin n) : Bool := decide (1 ≤ v.1 ∧ v.1 ≤ m₁)
    let p2 (v : Fin n) : Bool := decide (m₁ < v.1 ∧ v.1 ≤ m₁ + m₂)
    let pB (v : Fin n) : Bool := decide (m₁ + m₂ < v.1)
    (Finset.univ.powersetCard 3).filter fun e ↦
      ((e.filter (fun v ↦ pB v = true)).card == 3) ||
      ((e.filter (fun v ↦ p1 v = true)).card == 1 &&
       (e.filter (fun v ↦ p2 v = true)).card == 1 &&
       ((e.filter (fun v ↦ pU v = true)).card == 1 ||
        (e.filter (fun v ↦ pB v = true)).card == 1))
  edge_card _e he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Exact characterization of edges in `constG3Part n m₁ m₂`: either all 3 vertices lie in `B`,
or `e = {a₁, a₂, c}` with `a₁ ∈ A₁`, `a₂ ∈ A₂`, and `c = 0` or `c ∈ B`. -/
@[simp] theorem mem_constG3Part_edges_iff {n m₁ m₂ : ℕ} {e : Finset (Fin n)} :
    e ∈ (constG3Part n m₁ m₂).edges ↔
      (e.card = 3 ∧ ∀ v ∈ e, m₁ + m₂ < v.1) ∨
      (∃ a₁ a₂ c : Fin n,
        1 ≤ a₁.1 ∧ a₁.1 ≤ m₁ ∧
        m₁ < a₂.1 ∧ a₂.1 ≤ m₁ + m₂ ∧
        (c.1 = 0 ∨ m₁ + m₂ < c.1) ∧
        e = {a₁, a₂, c}) := by
  classical
  constructor
  · intro he
    rw [constG3Part, mem_filter, mem_powersetCard] at he
    rcases he with ⟨⟨_, hcard⟩, hor⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hor
    rcases hor with hc3 | ⟨⟨hc1, hc2⟩, hc0 | hc3⟩
    · left
      refine ⟨hcard, fun v hv ↦ ?_⟩
      have hf : (e.filter (fun w : Fin n ↦ decide (m₁ + m₂ < w.1) = true)) = e :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ e) (by rw [hc3, hcard])
      have hv' : v ∈ e.filter (fun w : Fin n ↦ decide (m₁ + m₂ < w.1) = true) := by
        rw [hf]; exact hv
      exact decide_eq_true_eq.mp (mem_filter.mp hv').2
    · right
      have h1pos : 0 < (e.filter (fun v : Fin n ↦ decide (1 ≤ v.1 ∧ v.1 ≤ m₁) = true)).card := by
        rw [hc1]; exact Nat.zero_lt_one
      have h2pos : 0 < (e.filter
          (fun v : Fin n ↦ decide (m₁ < v.1 ∧ v.1 ≤ m₁ + m₂) = true)).card := by
        rw [hc2]; exact Nat.zero_lt_one
      have h0pos : 0 < (e.filter (fun v : Fin n ↦ decide (v.1 = 0) = true)).card := by
        rw [hc0]; exact Nat.zero_lt_one
      have h1ne : (e.filter (fun v : Fin n ↦ decide (1 ≤ v.1 ∧ v.1 ≤ m₁) = true)).Nonempty :=
        Finset.card_pos.mp h1pos
      have h2ne : (e.filter
          (fun v : Fin n ↦ decide (m₁ < v.1 ∧ v.1 ≤ m₁ + m₂) = true)).Nonempty :=
        Finset.card_pos.mp h2pos
      have h0ne : (e.filter (fun v : Fin n ↦ decide (v.1 = 0) = true)).Nonempty :=
        Finset.card_pos.mp h0pos
      rcases h1ne with ⟨a1, ha1⟩
      rcases h2ne with ⟨a2, ha2⟩
      rcases h0ne with ⟨c, hc⟩
      simp only [mem_filter, decide_eq_true_eq] at ha1 ha2 hc
      have hsub : {a1, a2, c} ⊆ e :=
        insert_subset ha1.1 (insert_subset ha2.1 (singleton_subset_iff.mpr hc.1))
      have ha12 : a1 ≠ a2 := fun h ↦ by subst h; omega
      have ha1c : a1 ≠ c := fun h ↦ by subst h; omega
      have ha2c : a2 ≠ c := fun h ↦ by subst h; omega
      have hcard3 : ({a1, a2, c} : Finset (Fin n)).card = 3 := by
        rw [card_insert_of_notMem, card_pair ha2c]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨ha12, ha1c⟩
      exact ⟨a1, a2, c, ha1.2.1, ha1.2.2, ha2.2.1, ha2.2.2, Or.inl hc.2,
        (Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, hcard])).symm⟩
    · right
      have h1pos : 0 < (e.filter (fun v : Fin n ↦ decide (1 ≤ v.1 ∧ v.1 ≤ m₁) = true)).card := by
        rw [hc1]; exact Nat.zero_lt_one
      have h2pos : 0 < (e.filter
          (fun v : Fin n ↦ decide (m₁ < v.1 ∧ v.1 ≤ m₁ + m₂) = true)).card := by
        rw [hc2]; exact Nat.zero_lt_one
      have h3pos : 0 < (e.filter (fun v : Fin n ↦ decide (m₁ + m₂ < v.1) = true)).card := by
        rw [hc3]; exact Nat.zero_lt_one
      have h1ne : (e.filter (fun v : Fin n ↦ decide (1 ≤ v.1 ∧ v.1 ≤ m₁) = true)).Nonempty :=
        Finset.card_pos.mp h1pos
      have h2ne : (e.filter
          (fun v : Fin n ↦ decide (m₁ < v.1 ∧ v.1 ≤ m₁ + m₂) = true)).Nonempty :=
        Finset.card_pos.mp h2pos
      have h3ne : (e.filter (fun v : Fin n ↦ decide (m₁ + m₂ < v.1) = true)).Nonempty :=
        Finset.card_pos.mp h3pos
      rcases h1ne with ⟨a1, ha1⟩
      rcases h2ne with ⟨a2, ha2⟩
      rcases h3ne with ⟨c, hc⟩
      simp only [mem_filter, decide_eq_true_eq] at ha1 ha2 hc
      have hsub : {a1, a2, c} ⊆ e :=
        insert_subset ha1.1 (insert_subset ha2.1 (singleton_subset_iff.mpr hc.1))
      have ha12 : a1 ≠ a2 := fun h ↦ by subst h; omega
      have ha1c : a1 ≠ c := fun h ↦ by subst h; omega
      have ha2c : a2 ≠ c := fun h ↦ by subst h; omega
      have hcard3 : ({a1, a2, c} : Finset (Fin n)).card = 3 := by
        rw [card_insert_of_notMem, card_pair ha2c]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨ha12, ha1c⟩
      exact ⟨a1, a2, c, ha1.2.1, ha1.2.2, ha2.2.1, ha2.2.2, Or.inr hc.2,
        (Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, hcard])).symm⟩
  · rintro (⟨hcard, hallB⟩ | ⟨a1, a2, c, ha1l, ha1r, ha2l, ha2r, hc0B, rfl⟩)
    · rw [constG3Part, mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, hcard⟩, ?_⟩
      have hfeq : e.filter (fun v : Fin n ↦ decide (m₁ + m₂ < v.1) = true) = e :=
        Finset.filter_eq_self.mpr fun v hv ↦ by simp [hallB v hv]
      have hcardB : (e.filter (fun v : Fin n ↦ decide (m₁ + m₂ < v.1) = true)).card = 3 := by
        rw [hfeq, hcard]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact Or.inl (by simpa [decide_eq_true_eq] using hcardB)
    · have ha12 : a1 ≠ a2 := fun h ↦ by subst h; omega
      have ha1c : a1 ≠ c := fun h ↦ by subst h; rcases hc0B with hc0 | hcB <;> omega
      have ha2c : a2 ≠ c := fun h ↦ by subst h; rcases hc0B with hc0 | hcB <;> omega
      have hcard3 : ({a1, a2, c} : Finset (Fin n)).card = 3 := by
        rw [card_insert_of_notMem, card_pair ha2c]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨ha12, ha1c⟩
      rw [constG3Part, mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, hcard3⟩, ?_⟩
      have hf1 : ({a1, a2, c} : Finset (Fin n)).filter
          (fun v ↦ decide (1 ≤ v.1 ∧ v.1 ≤ m₁) = true) = {a1} := by
        ext v
        simp only [mem_filter, mem_insert, mem_singleton, decide_eq_true_eq]
        constructor
        · rintro ⟨rfl | rfl | rfl, hv⟩
          · rfl
          · omega
          · rcases hc0B with h0 | hB <;> omega
        · rintro rfl; exact ⟨Or.inl rfl, ha1l, ha1r⟩
      have hf2 : ({a1, a2, c} : Finset (Fin n)).filter
          (fun v ↦ decide (m₁ < v.1 ∧ v.1 ≤ m₁ + m₂) = true) = {a2} := by
        ext v
        simp only [mem_filter, mem_insert, mem_singleton, decide_eq_true_eq]
        constructor
        · rintro ⟨rfl | rfl | rfl, hv⟩
          · omega
          · rfl
          · rcases hc0B with h0 | hB <;> omega
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), ha2l, ha2r⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      right
      refine ⟨⟨by simpa [decide_eq_true_eq] using congrArg Finset.card hf1,
        by simpa [decide_eq_true_eq] using congrArg Finset.card hf2⟩, ?_⟩
      rcases hc0B with hc0 | hcB
      · left
        have hf0 : ({a1, a2, c} : Finset (Fin n)).filter
            (fun v ↦ decide (v.1 = 0) = true) = {c} := by
          ext v
          simp only [mem_filter, mem_insert, mem_singleton, decide_eq_true_eq]
          constructor
          · rintro ⟨rfl | rfl | rfl, hv⟩ <;> [omega; omega; rfl]
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hc0⟩
        simpa [decide_eq_true_eq] using congrArg Finset.card hf0
      · right
        have hf3 : ({a1, a2, c} : Finset (Fin n)).filter
            (fun v ↦ decide (m₁ + m₂ < v.1) = true) = {c} := by
          ext v
          simp only [mem_filter, mem_insert, mem_singleton, decide_eq_true_eq]
          constructor
          · rintro ⟨rfl | rfl | rfl, hv⟩ <;> [omega; omega; rfl]
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hcB⟩
        simpa [decide_eq_true_eq] using congrArg Finset.card hf3

/-- **Construction 3** ($G_3$ as literally compiled in `document.tex:480-482`): vertex set
`{0} ∪ A_1 ∪ A_2 ∪ B` with `|A_1| = |A_2| = ⌈n / 3⌉ = (n + 2) / 3`. -/
abbrev constG3 (n : ℕ) : UniformHypergraph 3 (Fin n) :=
  constG3Part n ((n + 2) / 3) ((n + 2) / 3)

/-- Balanced repair of Construction 3 (`constG3Balanced n`), using `|A_1| = ⌊n / 3⌋` and
`|A_2| = ⌊(n + 1) / 3⌋` so that `δ₁(constG3Balanced n) ≥ ⌊n / 3⌋^2` for all `n ≥ 5`. -/
abbrev constG3Balanced (n : ℕ) : UniformHypergraph 3 (Fin n) :=
  constG3Part n (n / 3) ((n + 1) / 3)

/-- **Construction 4** ($G_4$): disjoint union `K_4^3 ∪ K_{n-4}^3` on `Fin n` with
`A = {0, 1, 2, 3}` and `B = {4, ..., n - 1}`. -/
def constG4 (n : ℕ) : UniformHypergraph 3 (Fin n) where
  edges := (Finset.univ.powersetCard 3).filter fun e ↦
    (∀ v ∈ e, v.1 < 4) ∨ (∀ v ∈ e, 4 ≤ v.1)
  edge_card _e he := (mem_powersetCard.mp (mem_filter.mp he).1).2

@[simp] lemma mem_constG4_edges {n : ℕ} {e : Finset (Fin n)} :
    e ∈ (constG4 n).edges ↔ e.card = 3 ∧ ((∀ v ∈ e, v.1 < 4) ∨ (∀ v ∈ e, 4 ≤ v.1)) := by
  simp [constG4, mem_powersetCard]

/-- **Construction 5** ($G_5$): fix distinct `u, v₀ : Fin n`; edges are all `3`-subsets `e`
containing `v₀` (`({u, v₀} ∨ C(V', 1)) ∪ ({v₀} ∨ C(V', 2))`). -/
def constG5 (n : ℕ) (_u v₀ : Fin n) : UniformHypergraph 3 (Fin n) where
  edges := (Finset.univ.powersetCard 3).filter (v₀ ∈ ·)
  edge_card _e he := (mem_powersetCard.mp (mem_filter.mp he).1).2

@[simp] lemma mem_constG5_edges {n : ℕ} {u v₀ : Fin n} {e : Finset (Fin n)} :
    e ∈ (constG5 n u v₀).edges ↔ e.card = 3 ∧ v₀ ∈ e := by
  simp [constG5, mem_powersetCard, and_comm]

/-- **Construction 6** ($G_6$): fix distinct `u, a, b : Fin n`; edges are all `3`-subsets `e`
with `u ∉ e ∨ a ∈ e ∨ b ∈ e`. -/
def constG6 (n : ℕ) (u a b : Fin n) : UniformHypergraph 3 (Fin n) where
  edges := (Finset.univ.powersetCard 3).filter fun e ↦ u ∉ e ∨ a ∈ e ∨ b ∈ e
  edge_card _e he := (mem_powersetCard.mp (mem_filter.mp he).1).2

@[simp] lemma mem_constG6_edges {n : ℕ} {u a b : Fin n} {e : Finset (Fin n)} :
    e ∈ (constG6 n u a b).edges ↔ e.card = 3 ∧ (u ∉ e ∨ a ∈ e ∨ b ∈ e) := by
  simp [constG6, mem_powersetCard]

/-- **Construction 7** ($G_7 = G_1$): `constG1`. -/
abbrev constG7 (n : ℕ) (u : Fin n) : UniformHypergraph 3 (Fin n) := constG1 n u

/-- **Construction 8** ($G_8$ parameterized by `m = |A|`): complete bipartite `3`-graph between
`A = {v | v.1 < m}` and `B = {v | m ≤ v.1}` on `Fin n`. -/
def constG8Part (n m : ℕ) : UniformHypergraph 3 (Fin n) where
  edges := (Finset.univ.powersetCard 3).filter fun e ↦
    (∃ v ∈ e, v.1 < m) ∧ (∃ v ∈ e, m ≤ v.1)
  edge_card _e he := (mem_powersetCard.mp (mem_filter.mp he).1).2

@[simp] lemma mem_constG8Part_edges {n m : ℕ} {e : Finset (Fin n)} :
    e ∈ (constG8Part n m).edges ↔
      e.card = 3 ∧ (∃ v ∈ e, v.1 < m) ∧ (∃ v ∈ e, m ≤ v.1) := by
  simp [constG8Part, mem_powersetCard]

/-- Literal Construction 8 (`|A| = k - 2`). -/
abbrev constG8 (n k : ℕ) : UniformHypergraph 3 (Fin n) := constG8Part n (k - 2)

/-- Repaired Construction 8 (`|A| = ⌊(k - 1) / 2⌋`), yielding `⌊(k - 1) / 2⌋ ≤ c₂(n, P_k)`. -/
abbrev constG8Repaired (n k : ℕ) : UniformHypergraph 3 (Fin n) := constG8Part n ((k - 1) / 2)

/-- **Construction 9** ($G_9$): disjoint union `K_{2k}^3 ∪ K_{n-2k}^3` on `Fin n`. -/
def constG9 (n k : ℕ) : UniformHypergraph 3 (Fin n) where
  edges := (Finset.univ.powersetCard 3).filter fun e ↦
    (∀ v ∈ e, v.1 < 2 * k) ∨ (∀ v ∈ e, 2 * k ≤ v.1)
  edge_card _e he := (mem_powersetCard.mp (mem_filter.mp he).1).2

@[simp] lemma mem_constG9_edges {n k : ℕ} {e : Finset (Fin n)} :
    e ∈ (constG9 n k).edges ↔
      e.card = 3 ∧ ((∀ v ∈ e, v.1 < 2 * k) ∨ (∀ v ∈ e, 2 * k ≤ v.1)) := by
  simp [constG9, mem_powersetCard]

/-- Counterexample on `Fin 7` refuting `Thm \ref{s32}` and its corollary (`document.tex:304-310`) at
`n = 7`: `17` edges `{0} × C({1,2,3},2) ∪ C({1,2,3},3)` union `{0} × C({4,5,6},2) ∪ C({4,5,6},3)`
union `{ {a, b₁, b₂} | a ∈ {1,2,3}, b₁ ≠ b₂ ∈ {4,5,6} }`. It satisfies `δ₂ = 2`, yet has no `S_3`
subhypergraph at all (and in particular no `S_3` covering `0`). -/
def fin7S3Counterexample : UniformHypergraph 3 (Fin 7) where
  edges :=
    (Finset.univ.powersetCard 3).filter fun e : Finset (Fin 7) ↦
      (∀ v ∈ e, v.1 ∈ ({0, 1, 2, 3} : Finset ℕ)) ∨
      (∀ v ∈ e, v.1 ∈ ({0, 4, 5, 6} : Finset ℕ)) ∨
      ((e.filter (fun v : Fin 7 ↦ v.1 ∈ ({1, 2, 3} : Finset ℕ))).card = 1 ∧
        (e.filter (fun v : Fin 7 ↦ v.1 ∈ ({4, 5, 6} : Finset ℕ))).card = 2)
  edge_card _e he := (mem_powersetCard.mp (mem_filter.mp he).1).2

@[simp] lemma mem_fin7S3Counterexample_edges {e : Finset (Fin 7)} :
    e ∈ fin7S3Counterexample.edges ↔
      e.card = 3 ∧
        ((∀ v ∈ e, v.1 ∈ ({0, 1, 2, 3} : Finset ℕ)) ∨
         (∀ v ∈ e, v.1 ∈ ({0, 4, 5, 6} : Finset ℕ)) ∨
         ((e.filter (fun v : Fin 7 ↦ v.1 ∈ ({1, 2, 3} : Finset ℕ))).card = 1 ∧
          (e.filter (fun v : Fin 7 ↦ v.1 ∈ ({4, 5, 6} : Finset ℕ))).card = 2)) := by
  simp [fin7S3Counterexample, mem_powersetCard]

end Constructions

end Papers.arxiv_2307_01647
