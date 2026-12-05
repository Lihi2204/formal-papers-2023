module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lisa Sauermann and Dmitrii Zakharov, "A Sharp Ramsey Theorem for Ordered Hypergraph Matchings",
arXiv:2309.04813, https://arxiv.org/abs/2309.04813 (Advances in Combinatorics 2025:6,
DOI: 10.19086/aic.2025.6). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Ordered Hypergraph Matchings, $r$-Patterns, and $P$-Cliques

Core matching and pattern definitions for Lisa Sauermann and Dmitrii Zakharov,
*A Sharp Ramsey Theorem for Ordered Hypergraph Matchings* (`arXiv:2309.04813`,
`journal_version.tex`):

1. **Ordered $r$-uniform hypergraph matchings (`OrderedMatching`)**: a finite collection of
   pairwise disjoint $r$-element subsets of a linearly ordered type `V`, together with submatchings,
   order-embedding pushforwards (`OrderedMatching.map`), and integer realization
   (`OrderedMatching.exists_int_realization`).
2. **$r$-patterns (`Pattern r`)**: binary words `Fin (2 * r) → Bool` (`true` for `A`, `false` for
   `B`) starting with `A` (when `0 < r`) and containing exactly `r` occurrences of `A` and `r`
   occurrences of `B`.
3. **Relative pattern of two edges (`edgePairPattern`) and $P$-cliques (`IsPatternClique`,
   `maxCliqueSize`, `maxAnyCliqueSize`, `ramseyMatchingNumber`)**: for two disjoint $r$-element
   sets `e, f` in a linear order `V`, the canonical $r$-pattern obtained by sorting `e ∪ f` and
   recording membership in the edge containing `min (e ∪ f)`, together with symmetry,
   order-embedding invariance, maximum $P$-clique size $L_P(\mathcal{H})$, maximum homogeneous
   clique size $L(\mathcal{H})$, and the Ramsey function $L_r(n)$.

## Main declarations

- `OrderedMatching`, `OrderedMatching.size`, `OrderedMatching.submatching`,
  `OrderedMatching.vertexSet`, `OrderedMatching.map`, `OrderedMatching.exists_int_realization`,
  `OrderedMatching.exists_size_eq`.
- `Pattern`, `Pattern.count_B`, `firstEdge`, `firstEdge_eq_left`, `firstEdge_eq_right`,
  `edgePairPattern`, `edgePairPattern_letter`, `edgePairPattern_symm`, `edgePairPattern_image`,
  `edgePairPattern_map`, `IsPatternClique`, `maxCliqueSize`, `card_le_maxCliqueSize`,
  `exists_isPatternClique_card_eq_maxCliqueSize`, `maxCliqueSize_le_one_iff`,
  `maxAnyCliqueSize`, `ramseyMatchingNumber`.

## Source correspondence

All references are to `journal_version.tex`:
- Section 1 (Introduction, lines 158–181): `OrderedMatching`, `Pattern`, `edgePairPattern`,
  `IsPatternClique`, `maxAnyCliqueSize`, `ramseyMatchingNumber`.
- Section 3 (line 284): `OrderedMatching.exists_int_realization`.
- Section 4 (line 462): `maxCliqueSize`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_04813

open Finset

/-! ### Ordered $r$-uniform hypergraph matchings -/

section Matching

/-- An **ordered $r$-uniform hypergraph matching** on a linearly ordered vertex type `V`: a finite
`TauCeti.UniformHypergraph r V` whose hyperedges are pairwise disjoint. -/
structure OrderedMatching (r : ℕ) (V : Type*) [LinearOrder V]
    extends TauCeti.UniformHypergraph r V where
  /-- Distinct hyperedges are pairwise disjoint. -/
  pairwise_disjoint : (edges : Set (Finset V)).PairwiseDisjoint id

variable {r : ℕ} {V : Type*} [LinearOrder V]

/-- Two ordered matchings with equal edge finsets are equal. -/
@[ext]
theorem OrderedMatching.ext {H₁ H₂ : OrderedMatching r V} (h : H₁.edges = H₂.edges) :
    H₁ = H₂ := by
  cases H₁; cases H₂
  simp only [OrderedMatching.mk.injEq]
  exact TauCeti.UniformHypergraph.ext h

/-- Uniform cardinality of each edge in an ordered matching `H`. -/
theorem OrderedMatching.card_eq (H : OrderedMatching r V) (e : Finset V) (he : e ∈ H.edges) :
    e.card = r :=
  H.edge_card e he

/-- Number of edges in an ordered matching `H`. -/
def OrderedMatching.size (H : OrderedMatching r V) : ℕ := H.edges.card

/-- Definitional characterization of `OrderedMatching.size`. -/
theorem OrderedMatching.size_def (H : OrderedMatching r V) : H.size = H.edges.card := rfl

@[simp, grind =] lemma OrderedMatching.size_eq_card (H : OrderedMatching r V) :
    H.size = H.edges.card := rfl

/-- Restrict an ordered matching `H` to a subset `S ⊆ H.edges` of its edges. -/
def OrderedMatching.submatching (H : OrderedMatching r V) (S : Finset (Finset V))
    (hS : S ⊆ H.edges) : OrderedMatching r V where
  edges := S
  edge_card := fun e he ↦ H.card_eq e (hS he)
  pairwise_disjoint := H.pairwise_disjoint.subset (Finset.coe_subset.mpr hS)

@[simp, grind =] lemma OrderedMatching.submatching_edges (H : OrderedMatching r V)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) :
    (H.submatching S hS).edges = S := rfl

/-- Disjointness of two distinct edges in an ordered matching. -/
theorem OrderedMatching.disjoint_of_ne (H : OrderedMatching r V) {e f : Finset V}
    (he : e ∈ H.edges) (hf : f ∈ H.edges) (hne : e ≠ f) : Disjoint e f :=
  H.pairwise_disjoint he hf hne

/-- The vertex set of an ordered matching `H`, defined as the union of its edges. -/
def OrderedMatching.vertexSet (H : OrderedMatching r V) : Finset V :=
  H.edges.biUnion id

/-- Definitional characterization of `OrderedMatching.vertexSet`. -/
theorem OrderedMatching.vertexSet_def (H : OrderedMatching r V) :
    H.vertexSet = H.edges.biUnion id := rfl

@[simp, grind =] lemma OrderedMatching.mem_vertexSet (H : OrderedMatching r V) {v : V} :
    v ∈ H.vertexSet ↔ ∃ e ∈ H.edges, v ∈ e := by
  simp [OrderedMatching.vertexSet]

/-- Helper: mapping two disjoint finsets along an embedding yields disjoint finsets. -/
theorem disjoint_map_of_disjoint {α β : Type*} (f : α ↪ β) {s t : Finset α}
    (h : Disjoint s t) : Disjoint (s.map f) (t.map f) := by
  refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
  rcases Finset.mem_map.mp hy₁ with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hy₂ with ⟨b, hb, hab⟩
  exact Finset.disjoint_left.mp h ha (f.injective hab ▸ hb)

/-- Map an ordered matching along an order embedding `φ : V ↪o W`. -/
def OrderedMatching.map {W : Type*} [LinearOrder W] (H : OrderedMatching r V) (φ : V ↪o W) :
    OrderedMatching r W where
  edges := H.edges.image (fun e ↦ e.map φ.toEmbedding)
  edge_card := by
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    rw [Finset.card_map, H.card_eq e he]
  pairwise_disjoint := by
    intro e₁' he₁' e₂' he₂' hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁') with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂') with ⟨e₂, he₂, rfl⟩
    have h12 : e₁ ≠ e₂ := fun h ↦ hne (h ▸ rfl)
    exact disjoint_map_of_disjoint φ.toEmbedding (H.disjoint_of_ne he₁ he₂ h12)

/-- Mapping an ordered matching along an order embedding preserves its size. -/
theorem OrderedMatching.size_map {W : Type*} [LinearOrder W]
    (H : OrderedMatching r V) (φ : V ↪o W) :
    (H.map φ).size = H.size := by
  simp only [OrderedMatching.size, OrderedMatching.map]
  refine Finset.card_image_of_injective _ fun e₁ e₂ h ↦ ?_
  exact Finset.map_injective φ.toEmbedding h

end Matching

/-! ### $r$-patterns and relative edge patterns -/

section Patterns

/-- An **$r$-pattern**: a word of length `2 * r` over `{A, B}` (`true` for `A`, `false` for `B`)
containing exactly `r` occurrences of `A` and starting with `A` whenever `0 < r`. -/
@[ext]
structure Pattern (r : ℕ) where
  /-- The letter at each position (`true` = `A`, `false` = `B`). -/
  letter : Fin (2 * r) → Bool
  /-- For `0 < r`, the pattern begins with `A` (`true`). -/
  starts_with_A : ∀ h : 0 < 2 * r, letter ⟨0, h⟩ = true
  /-- Exactly `r` positions carry the letter `A` (`true`). -/
  count_A : (Finset.univ.filter (fun i : Fin (2 * r) ↦ letter i = true)).card = r
  deriving DecidableEq

noncomputable instance instFintypePattern (r : ℕ) : Fintype (Pattern r) := by
  classical
  let emb : Pattern r ↪ (Fin (2 * r) → Bool) :=
    ⟨Pattern.letter, fun _ _ h ↦ Pattern.ext h⟩
  exact Fintype.ofInjective emb emb.injective

/-- Every $r$-pattern has exactly `r` occurrences of `B` (`false`). -/
theorem Pattern.count_B {r : ℕ} (P : Pattern r) :
    (Finset.univ.filter (fun i : Fin (2 * r) ↦ P.letter i = false)).card = r := by
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (2 * r) ↦ P.letter i = true))
      (Finset.univ.filter (fun i : Fin (2 * r) ↦ P.letter i = false)) := by
    refine Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_
    have ht := (Finset.mem_filter.mp h1).2
    have hf := (Finset.mem_filter.mp h2).2
    rw [ht] at hf; exact Bool.noConfusion hf
  have hunion : Finset.univ.filter (fun i : Fin (2 * r) ↦ P.letter i = true) ∪
      Finset.univ.filter (fun i : Fin (2 * r) ↦ P.letter i = false) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases P.letter i <;> simp
  have hcard : (Finset.univ.filter (fun i : Fin (2 * r) ↦ P.letter i = true)).card +
      (Finset.univ.filter (fun i : Fin (2 * r) ↦ P.letter i = false)).card = 2 * r := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hA := P.count_A
  omega

/-- Auxiliary: given two disjoint `r`-element subsets `e, f` of a linear order `V`, return the
member of `{e, f}` containing the minimum element of `e ∪ f` (or `e` when `r = 0`). -/
noncomputable def firstEdge {r : ℕ} {V : Type*} [LinearOrder V]
    (e f : Finset V) (he : e.card = r) (hf : f.card = r) : Finset V :=
  if h : 0 < r then
    have hne_e : e.Nonempty := Finset.card_pos.mp (he ▸ h)
    have hne_f : f.Nonempty := Finset.card_pos.mp (hf ▸ h)
    if e.min' hne_e ≤ f.min' hne_f then e else f
  else e

/-- The canonical **$r$-pattern** formed by two disjoint `r`-element sets `e, f` in a linear order
`V`: sort `e ∪ f` increasingly into `Fin (2 * r)` and mark positions belonging to `firstEdge e f`
as `true` (`A`) and the remaining positions as `false` (`B`). -/
noncomputable def edgePairPattern {r : ℕ} {V : Type*} [LinearOrder V]
    (e f : Finset V) (he : e.card = r) (hf : f.card = r) (hdisj : Disjoint e f) :
    Pattern r := by
  classical
  have hcard : (e ∪ f).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj, he, hf]; omega
  let emb : Fin (2 * r) ↪o V := (e ∪ f).orderEmbOfFin hcard
  let A : Finset V := firstEdge e f he hf
  have hA_sub : A ⊆ e ∪ f := by
    dsimp only [A, firstEdge]
    split_ifs
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
    · exact Finset.subset_union_left
  have hA_card : A.card = r := by
    dsimp only [A, firstEdge]
    split_ifs <;> assumption
  refine ⟨fun i ↦ decide (emb i ∈ A), ?_, ?_⟩
  · intro hr2
    have hr : 0 < r := by omega
    have hne_e : e.Nonempty := Finset.card_pos.mp (he ▸ hr)
    have hne_f : f.Nonempty := Finset.card_pos.mp (hf ▸ hr)
    have hne_u : (e ∪ f).Nonempty := hne_e.mono Finset.subset_union_left
    have hmin_eq : emb ⟨0, hr2⟩ = (e ∪ f).min' hne_u := by
      apply le_antisymm
      · have hmem : (e ∪ f).min' hne_u ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr (Finset.min'_mem _ hne_u)
        rcases hmem with ⟨k, hk⟩
        rw [← hk]
        exact emb.monotone (Nat.zero_le _)
      · exact Finset.min'_le _ _ (Finset.orderEmbOfFin_mem _ hcard _)
    have hmin_mem : (e ∪ f).min' hne_u ∈ A := by
      dsimp only [A, firstEdge]
      rw [dite_eq_left hr]
      have hmin_u : (e ∪ f).min' hne_u = min (e.min' hne_e) (f.min' hne_f) := by
        apply le_antisymm
        · exact le_min
            (Finset.min'_le _ _ (Finset.mem_union_left f (Finset.min'_mem e hne_e)))
            (Finset.min'_le _ _ (Finset.mem_union_right e (Finset.min'_mem f hne_f)))
        · rcases Finset.mem_union.mp (Finset.min'_mem (e ∪ f) hne_u) with hm | hm
          · exact min_le_of_left_le (Finset.min'_le e _ hm)
          · exact min_le_of_right_le (Finset.min'_le f _ hm)
      rw [hmin_u]
      split_ifs with hle
      · rw [min_eq_left hle]; exact Finset.min'_mem e hne_e
      · rw [min_eq_right (le_of_not_ge hle)]; exact Finset.min'_mem f hne_f
    simp [hmin_eq, hmin_mem]
  · have himg : (Finset.univ.filter (fun i : Fin (2 * r) ↦ decide (emb i ∈ A) = true)).image
        emb = A := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hv
        have hmem : v ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr (hA_sub hv)
        rcases hmem with ⟨i, hi⟩
        exact ⟨i, hi.symm ▸ hv, hi⟩
    rw [← Finset.card_image_of_injective _ emb.injective, himg, hA_card]

/-- When `0 < r` and `e.min' ≤ f.min'`, `firstEdge e f he hf = e`. -/
theorem firstEdge_eq_left {r : ℕ} {V : Type*} [LinearOrder V]
    {e f : Finset V} (he : e.card = r) (hf : f.card = r) (hr : 0 < r)
    (hle : e.min' (Finset.card_pos.mp (he ▸ hr)) ≤
      f.min' (Finset.card_pos.mp (hf ▸ hr))) :
    firstEdge e f he hf = e := by
  dsimp only [firstEdge]
  rw [dite_eq_left hr, ite_eq_left hle]

/-- When `0 < r` and `f.min' < e.min'`, `firstEdge e f he hf = f`. -/
theorem firstEdge_eq_right {r : ℕ} {V : Type*} [LinearOrder V]
    {e f : Finset V} (he : e.card = r) (hf : f.card = r) (hr : 0 < r)
    (hlt : f.min' (Finset.card_pos.mp (hf ▸ hr)) <
      e.min' (Finset.card_pos.mp (he ▸ hr))) :
    firstEdge e f he hf = f := by
  dsimp only [firstEdge]
  rw [dite_eq_left hr, ite_eq_right (not_le_of_gt hlt)]

/-- Evaluation of the `k`-th letter of `edgePairPattern e f`. -/
theorem edgePairPattern_letter {r : ℕ} {V : Type*} [LinearOrder V]
    (e f : Finset V) (he : e.card = r) (hf : f.card = r) (hdisj : Disjoint e f)
    (hcard : (e ∪ f).card = 2 * r) (k : Fin (2 * r)) :
    (edgePairPattern e f he hf hdisj).letter k =
      decide ((e ∪ f).orderEmbOfFin hcard k ∈ firstEdge e f he hf) :=
  rfl

/-- Symmetry of `edgePairPattern`: swapping `e` and `f` yields the exact same $r$-pattern. -/
theorem edgePairPattern_symm {r : ℕ} {V : Type*} [LinearOrder V]
    (e f : Finset V) (he : e.card = r) (hf : f.card = r) (hdisj : Disjoint e f) :
    edgePairPattern f e hf he hdisj.symm = edgePairPattern e f he hf hdisj := by
  classical
  ext i
  simp only [edgePairPattern]
  have hunion : f ∪ e = e ∪ f := Finset.union_comm f e
  have hfirst : firstEdge f e hf he = firstEdge e f he hf := by
    dsimp only [firstEdge]
    by_cases hr : 0 < r
    · rw [dite_eq_left hr, dite_eq_left hr]
      have hne_e : e.Nonempty := Finset.card_pos.mp (he ▸ hr)
      have hne_f : f.Nonempty := Finset.card_pos.mp (hf ▸ hr)
      by_cases hfe : f.min' hne_f ≤ e.min' hne_e
      · rw [ite_eq_left hfe]
        have hef : ¬ e.min' hne_e ≤ f.min' hne_f := by
          intro hle
          have heq : f.min' hne_f = e.min' hne_e := le_antisymm hfe hle
          have hmem : e.min' hne_e ∈ f := heq ▸ Finset.min'_mem f hne_f
          exact Finset.disjoint_left.mp hdisj (Finset.min'_mem e hne_e) hmem
        rw [ite_eq_right hef]
      · rw [ite_eq_right hfe, ite_eq_left (le_of_not_ge hfe)]
    · rw [dite_eq_right hr, dite_eq_right hr]
      have hr0 : r = 0 := by omega
      have he0 : e = ∅ := Finset.card_eq_zero.mp (he.trans hr0)
      have hf0 : f = ∅ := Finset.card_eq_zero.mp (hf.trans hr0)
      rw [he0, hf0]
  have hcard1 : (f ∪ e).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj.symm, hf, he]; omega
  have hcard2 : (e ∪ f).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj, he, hf]; omega
  have hemb : ((f ∪ e).orderEmbOfFin hcard1 : Fin (2 * r) → V) =
      ((e ∪ f).orderEmbOfFin hcard2 : Fin (2 * r) → V) := by
    refine Finset.orderEmbOfFin_unique hcard2 (fun k ↦ ?_) ((f ∪ e).orderEmbOfFin hcard1).strictMono
    rw [← hunion]
    exact Finset.orderEmbOfFin_mem (f ∪ e) hcard1 k
  have hemb_i : (f ∪ e).orderEmbOfFin hcard1 i = (e ∪ f).orderEmbOfFin hcard2 i :=
    congr_fun hemb i
  simp only [hemb_i, hfirst]

/-- Pushing two disjoint `r`-element edges along a map `ψ : V → W` that is strictly monotone
on `e ∪ f` preserves their relative `edgePairPattern`. -/
theorem edgePairPattern_image {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    {e f : Finset V} (he : e.card = r) (hf : f.card = r) (hdisj : Disjoint e f)
    (ψ : V → W) (hψ : ∀ a ∈ e ∪ f, ∀ b ∈ e ∪ f, a < b → ψ a < ψ b)
    (he' : (e.image ψ).card = r) (hf' : (f.image ψ).card = r)
    (hdisj' : Disjoint (e.image ψ) (f.image ψ)) :
    edgePairPattern (e.image ψ) (f.image ψ) he' hf' hdisj' =
      edgePairPattern e f he hf hdisj := by
  classical
  have hinj_u : ∀ a ∈ e ∪ f, ∀ b ∈ e ∪ f, ψ a = ψ b → a = b := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact (ne_of_lt (hψ a ha b hb hlt) hab).elim
    · rfl
    · exact (ne_of_gt (hψ b hb a ha hgt) hab).elim
  ext i
  simp only [edgePairPattern]
  have hcard : (e ∪ f).card = 2 * r := by rw [Finset.card_union_of_disjoint hdisj, he, hf]; omega
  have hcard' : (e.image ψ ∪ f.image ψ).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj', he', hf']; omega
  have hunion : e.image ψ ∪ f.image ψ = (e ∪ f).image ψ := (Finset.image_union _ _).symm
  have hfun : (fun k : Fin (2 * r) ↦ ψ ((e ∪ f).orderEmbOfFin hcard k)) =
      ((e.image ψ ∪ f.image ψ).orderEmbOfFin hcard' : Fin (2 * r) → W) := by
    refine Finset.orderEmbOfFin_unique hcard' ?_ ?_
    · intro k
      rw [hunion]
      exact Finset.mem_image_of_mem ψ (Finset.orderEmbOfFin_mem _ hcard k)
    · intro a b hab
      have ha_mem := Finset.orderEmbOfFin_mem (e ∪ f) hcard a
      have hb_mem := Finset.orderEmbOfFin_mem (e ∪ f) hcard b
      exact hψ _ ha_mem _ hb_mem (((e ∪ f).orderEmbOfFin hcard).strictMono hab)
  have hemb_i : (e.image ψ ∪ f.image ψ).orderEmbOfFin hcard' i =
      ψ ((e ∪ f).orderEmbOfFin hcard i) := (congr_fun hfun i).symm
  have hmin_img : ∀ {s : Finset V} (hs : s.Nonempty) (hs_sub : s ⊆ e ∪ f),
      (s.image ψ).min' (hs.image ψ) = ψ (s.min' hs) := by
    intro s hs hs_sub
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem _ _))
    · rcases Finset.mem_image.mp (Finset.min'_mem (s.image ψ) (hs.image ψ)) with ⟨v, hv, hveq⟩
      rw [← hveq]
      rcases eq_or_lt_of_le (Finset.min'_le _ _ hv) with hmin_eq | hmin_lt
      · rw [hmin_eq]
      · exact le_of_lt (hψ _ (hs_sub (Finset.min'_mem _ _)) _ (hs_sub hv) hmin_lt)
  have hfirst : firstEdge (e.image ψ) (f.image ψ) he' hf' =
      (firstEdge e f he hf).image ψ := by
    dsimp only [firstEdge]
    by_cases hr : 0 < r
    · rw [dite_eq_left hr, dite_eq_left hr]
      have hne_e : e.Nonempty := Finset.card_pos.mp (he ▸ hr)
      have hne_f : f.Nonempty := Finset.card_pos.mp (hf ▸ hr)
      have hle_iff : (e.image ψ).min' (hne_e.image ψ) ≤
          (f.image ψ).min' (hne_f.image ψ) ↔ e.min' hne_e ≤ f.min' hne_f := by
        rw [hmin_img hne_e Finset.subset_union_left, hmin_img hne_f Finset.subset_union_right]
        constructor
        · intro hle
          by_contra hgt
          have hlt := not_le.mp hgt
          have := hψ _ (Finset.mem_union_right e (Finset.min'_mem f hne_f))
            _ (Finset.mem_union_left f (Finset.min'_mem e hne_e)) hlt
          exact not_lt_of_ge hle this
        · intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [heq]
          · exact le_of_lt (hψ _ (Finset.mem_union_left f (Finset.min'_mem e hne_e))
              _ (Finset.mem_union_right e (Finset.min'_mem f hne_f)) hlt)
      by_cases hle : e.min' hne_e ≤ f.min' hne_f
      · rw [ite_eq_left (hle_iff.mpr hle), ite_eq_left hle]
      · rw [ite_eq_right (fun h ↦ hle (hle_iff.mp h)), ite_eq_right hle]
    · rw [dite_eq_right hr, dite_eq_right hr]
  have hfirst_sub : firstEdge e f he hf ⊆ e ∪ f := by
    dsimp only [firstEdge]
    split_ifs
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
    · exact Finset.subset_union_left
  simp only [hemb_i, hfirst, Finset.mem_image]
  congr 1
  simp only [eq_iff_iff]
  constructor
  · rintro ⟨v, hv, hveq⟩
    have hv' := hinj_u v (hfirst_sub hv) _ (Finset.orderEmbOfFin_mem (e ∪ f) hcard i) hveq
    exact hv' ▸ hv
  · intro hv
    exact ⟨_, hv, rfl⟩

/-- Order-embedding invariance of `edgePairPattern`. -/
theorem edgePairPattern_map {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    (φ : V ↪o W) (e f : Finset V) (he : e.card = r) (hf : f.card = r) (hdisj : Disjoint e f) :
    edgePairPattern (e.map φ.toEmbedding) (f.map φ.toEmbedding)
      (by rw [Finset.card_map, he]) (by rw [Finset.card_map, hf])
      (disjoint_map_of_disjoint φ.toEmbedding hdisj) = edgePairPattern e f he hf hdisj := by
  have he_eq : e.map φ.toEmbedding = e.image φ := by
    ext w; simp only [Finset.mem_map, Finset.mem_image, RelEmbedding.coe_toEmbedding]
  have hf_eq : f.map φ.toEmbedding = f.image φ := by
    ext w; simp only [Finset.mem_map, Finset.mem_image, RelEmbedding.coe_toEmbedding]
  simp_rw [he_eq, hf_eq]
  exact edgePairPattern_image he hf hdisj φ
    (fun _ _ _ _ h ↦ φ.strictMono h)
    (by rw [← he_eq, Finset.card_map, he])
    (by rw [← hf_eq, Finset.card_map, hf])
    (by rw [← he_eq, ← hf_eq]; exact disjoint_map_of_disjoint φ.toEmbedding hdisj)

/-- A subcollection `S ⊆ H.edges` of an ordered matching `H` is a **$P$-clique** if every pair
of distinct edges `e, f ∈ S` forms the $r$-pattern `P`. -/
def IsPatternClique {r : ℕ} {V : Type*} [LinearOrder V] (H : OrderedMatching r V)
    (P : Pattern r) (S : Finset (Finset V)) : Prop :=
  S ⊆ H.edges ∧
    ∀ e (he : e ∈ S) f (hf : f ∈ S) (hne : e ≠ f),
      ∃ hsub : S ⊆ H.edges,
        edgePairPattern e f (H.card_eq e (hsub he)) (H.card_eq f (hsub hf))
          (H.disjoint_of_ne (hsub he) (hsub hf) hne) = P

/-- Definitional characterization of `IsPatternClique`. -/
theorem isPatternClique_def {r : ℕ} {V : Type*} [LinearOrder V] (H : OrderedMatching r V)
    (P : Pattern r) (S : Finset (Finset V)) :
    IsPatternClique H P S ↔
      S ⊆ H.edges ∧
        ∀ e (he : e ∈ S) f (hf : f ∈ S) (hne : e ≠ f),
          ∃ hsub : S ⊆ H.edges,
            edgePairPattern e f (H.card_eq e (hsub he)) (H.card_eq f (hsub hf))
              (H.disjoint_of_ne (hsub he) (hsub hf) hne) = P := Iff.rfl

/-- Extract the pairwise pattern equality from `IsPatternClique H P S`. -/
theorem IsPatternClique.pattern_eq {r : ℕ} {V : Type*} [LinearOrder V]
    {H : OrderedMatching r V} {P : Pattern r} {S : Finset (Finset V)}
    (hS : IsPatternClique H P S) {e f : Finset V} (he : e ∈ S) (hf : f ∈ S) (hne : e ≠ f) :
    edgePairPattern e f (H.card_eq e (hS.1 he)) (H.card_eq f (hS.1 hf))
      (H.disjoint_of_ne (hS.1 he) (hS.1 hf) hne) = P :=
  (hS.2 e he f hf hne).2

/-- Constructor for `IsPatternClique` avoiding redundant `S ⊆ H.edges` witnesses. -/
theorem isPatternClique_of_forall {r : ℕ} {V : Type*} [LinearOrder V]
    {H : OrderedMatching r V} {P : Pattern r} {S : Finset (Finset V)}
    (hsub : S ⊆ H.edges)
    (hpair : ∀ e (he : e ∈ S) f (hf : f ∈ S) (hne : e ≠ f),
      edgePairPattern e f (H.card_eq e (hsub he)) (H.card_eq f (hsub hf))
        (H.disjoint_of_ne (hsub he) (hsub hf) hne) = P) :
    IsPatternClique H P S :=
  ⟨hsub, fun e he f hf hne ↦ ⟨hsub, hpair e he f hf hne⟩⟩

/-- Any subset of a $P$-clique is a $P$-clique. -/
theorem IsPatternClique.subset {r : ℕ} {V : Type*} [LinearOrder V] {H : OrderedMatching r V}
    {P : Pattern r} {S T : Finset (Finset V)} (hT : IsPatternClique H P T) (hST : S ⊆ T) :
    IsPatternClique H P S :=
  isPatternClique_of_forall (hST.trans hT.1) fun _ he _ hf hne ↦
    hT.pattern_eq (hST he) (hST hf) hne

/-- A $P$-clique in a submatching is a $P$-clique in the ambient matching. -/
theorem IsPatternClique.of_submatching {r : ℕ} {V : Type*} [LinearOrder V]
    {H : OrderedMatching r V} {S T : Finset (Finset V)} (hT : T ⊆ H.edges) {P : Pattern r}
    (hS : IsPatternClique (H.submatching T hT) P S) :
    IsPatternClique H P S :=
  isPatternClique_of_forall (hS.1.trans hT) fun _ he _ hf hne ↦ hS.pattern_eq he hf hne

/-- The empty edge set is always a $P$-clique. -/
theorem isPatternClique_empty {r : ℕ} {V : Type*} [LinearOrder V] (H : OrderedMatching r V)
    (P : Pattern r) : IsPatternClique H P ∅ :=
  isPatternClique_of_forall (Finset.empty_subset _) fun _ he ↦ (Finset.notMem_empty _ he).elim

/-- Every singleton `{e}` with `e ∈ H.edges` is a $P$-clique. -/
theorem isPatternClique_singleton {r : ℕ} {V : Type*} [LinearOrder V] (H : OrderedMatching r V)
    (P : Pattern r) {e : Finset V} (he : e ∈ H.edges) : IsPatternClique H P {e} :=
  isPatternClique_of_forall (Finset.singleton_subset_iff.mpr he) fun _ hx _ hy hne ↦
    (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim

/-- Mapping a matching along an order embedding `φ : V ↪o W` preserves $P$-cliques. -/
theorem IsPatternClique.map {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    {H : OrderedMatching r V} {P : Pattern r} {S : Finset (Finset V)}
    (hS : IsPatternClique H P S) (φ : V ↪o W) :
    IsPatternClique (H.map φ) P (S.image (fun e ↦ e.map φ.toEmbedding)) := by
  refine isPatternClique_of_forall (Finset.image_subset_image hS.1) ?_
  intro e' he' f' hf' hne
  rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
  rcases Finset.mem_image.mp hf' with ⟨f, hf, rfl⟩
  have hef : e ≠ f := fun h ↦ hne (h ▸ rfl)
  rw [edgePairPattern_map φ e f (H.card_eq e (hS.1 he)) (H.card_eq f (hS.1 hf))
    (H.disjoint_of_ne (hS.1 he) (hS.1 hf) hef)]
  exact hS.pattern_eq he hf hef

/-- Pullback of a $P$-clique along `OrderedMatching.map`. -/
theorem exists_isPatternClique_of_map {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    {H : OrderedMatching r V} {P : Pattern r} {φ : V ↪o W} {S' : Finset (Finset W)}
    (hS' : IsPatternClique (H.map φ) P S') :
    ∃ S : Finset (Finset V), IsPatternClique H P S ∧ S.card = S'.card := by
  classical
  let S : Finset (Finset V) := H.edges.filter (fun e ↦ e.map φ.toEmbedding ∈ S')
  have himg : S.image (fun e ↦ e.map φ.toEmbedding) = S' := by
    ext e'
    simp only [Finset.mem_image, Finset.mem_filter, S]
    constructor
    · rintro ⟨e, ⟨_, hmem⟩, rfl⟩; exact hmem
    · intro he'
      rcases Finset.mem_image.mp (hS'.1 he') with ⟨e, heH, rfl⟩
      exact ⟨e, ⟨heH, he'⟩, rfl⟩
  refine ⟨S, isPatternClique_of_forall (Finset.filter_subset _ _) ?_, ?_⟩
  · intro e he f hf hne
    have heH : e ∈ H.edges := (Finset.mem_filter.mp he).1
    have hfH : f ∈ H.edges := (Finset.mem_filter.mp hf).1
    have he' : e.map φ.toEmbedding ∈ S' := (Finset.mem_filter.mp he).2
    have hf' : f.map φ.toEmbedding ∈ S' := (Finset.mem_filter.mp hf).2
    have hne' : e.map φ.toEmbedding ≠ f.map φ.toEmbedding :=
      fun h ↦ hne (Finset.map_injective φ.toEmbedding h)
    have := hS'.pattern_eq he' hf' hne'
    rwa [edgePairPattern_map φ e f (H.card_eq e heH) (H.card_eq f hfH)
      (H.disjoint_of_ne heH hfH hne)] at this
  · rw [← himg, Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.map_injective φ.toEmbedding h)]

/-- Equivalence of clique bounds under `OrderedMatching.map`. -/
theorem forall_clique_card_le_map_iff {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    (H : OrderedMatching r V) (φ : V ↪o W) (P : Pattern r) (m : ℕ) :
    (∀ S', IsPatternClique (H.map φ) P S' → S'.card ≤ m) ↔
    (∀ S, IsPatternClique H P S → S.card ≤ m) := by
  constructor
  · intro h S hS
    have := h _ (hS.map φ)
    rwa [Finset.card_image_of_injective _ (fun _ _ eq ↦ Finset.map_injective _ eq)] at this
  · intro h S' hS'
    obtain ⟨S, hS, hcard⟩ := exists_isPatternClique_of_map hS'
    rw [← hcard]; exact h S hS

/-- **Integer realization**: every ordered $r$-uniform hypergraph matching `H` on an arbitrary
linearly ordered vertex type `V` is order-isomorphic to an ordered matching `H'` on `ℤ` of the
same size and with identical $P$-clique bounds for every $r$-pattern `P`. -/
theorem OrderedMatching.exists_int_realization {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) :
    ∃ H' : OrderedMatching r ℤ,
      H'.size = H.size ∧
      ∀ (P : Pattern r) (m : ℕ),
        (∀ S, IsPatternClique H P S → S.card ≤ m) ↔
        (∀ S', IsPatternClique H' P S' → S'.card ≤ m) := by
  classical
  let embV : Fin H.vertexSet.card ↪o V := H.vertexSet.orderEmbOfFin rfl
  let embZ : Fin H.vertexSet.card ↪o ℤ :=
    OrderEmbedding.ofStrictMono (fun k : Fin H.vertexSet.card ↦ ((k : ℕ) : ℤ))
      (fun a b hab ↦ Int.ofNat_lt.mpr hab)
  let pullEdge (e : Finset V) : Finset (Fin H.vertexSet.card) :=
    Finset.univ.filter (fun k ↦ embV k ∈ e)
  have hmap_pull : ∀ e ∈ H.edges, (pullEdge e).map embV.toEmbedding = e := by
    intro e he
    ext v
    simp only [Finset.mem_map, pullEdge, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hv
      have hv_mem : v ∈ Set.range embV := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (H.mem_vertexSet.mpr ⟨e, he, hv⟩)
      rcases hv_mem with ⟨k, rfl⟩
      exact ⟨k, hv, rfl⟩
  let Hfin : OrderedMatching r (Fin H.vertexSet.card) :=
    { edges := H.edges.image pullEdge
      edge_card := by
        intro e' he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        have hc := hmap_pull e he
        have : ((pullEdge e).map embV.toEmbedding).card = (pullEdge e).card := Finset.card_map _
        rw [← this, hc, H.card_eq e he]
      pairwise_disjoint := by
        intro e₁' he₁' e₂' he₂' hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁') with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂') with ⟨e₂, he₂, rfl⟩
        have h12 : e₁ ≠ e₂ := fun h ↦ hne (h ▸ rfl)
        refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ ?_
        have h1 : embV k ∈ e₁ := (Finset.mem_filter.mp hk₁).2
        have h2 : embV k ∈ e₂ := (Finset.mem_filter.mp hk₂).2
        exact Finset.disjoint_left.mp (H.disjoint_of_ne he₁ he₂ h12) h1 h2 }
  have hHfin_map : Hfin.map embV = H := by
    ext e
    simp only [OrderedMatching.map, Hfin, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
      rw [hmap_pull e₀ he₀]; exact he₀
    · intro he
      exact ⟨pullEdge e, ⟨e, he, rfl⟩, hmap_pull e he⟩
  refine ⟨Hfin.map embZ, ?_, ?_⟩
  · rw [OrderedMatching.size_map]
    have := congr_arg OrderedMatching.size hHfin_map
    rw [OrderedMatching.size_map] at this
    exact this
  · intro P m
    have hV := forall_clique_card_le_map_iff Hfin embV P m
    have hZ := forall_clique_card_le_map_iff Hfin embZ P m
    rw [hHfin_map] at hV
    exact hV.trans hZ.symm

/-- The maximum size $L_P(\mathcal{H})$ of a $P$-clique contained in `H`. -/
noncomputable def maxCliqueSize {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) (P : Pattern r) : ℕ := by
  classical
  exact ((H.edges.powerset.filter (IsPatternClique H P)).image Finset.card).max'
    ⟨0, Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset _, isPatternClique_empty H P⟩, Finset.card_empty⟩⟩

/-- Every $P$-clique `S` in `H` satisfies `S.card ≤ maxCliqueSize H P`. -/
theorem card_le_maxCliqueSize {r : ℕ} {V : Type*} [LinearOrder V]
    {H : OrderedMatching r V} {P : Pattern r} {S : Finset (Finset V)}
    (hS : IsPatternClique H P S) :
    S.card ≤ maxCliqueSize H P := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_image.mpr
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS.1, hS⟩, rfl⟩)

/-- There exists a $P$-clique in `H` attaining `maxCliqueSize H P`. -/
theorem exists_isPatternClique_card_eq_maxCliqueSize {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) (P : Pattern r) :
    ∃ S, IsPatternClique H P S ∧ S.card = maxCliqueSize H P := by
  classical
  have hmem := Finset.max'_mem
    ((H.edges.powerset.filter (IsPatternClique H P)).image Finset.card)
    ⟨0, Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset _, isPatternClique_empty H P⟩, Finset.card_empty⟩⟩
  rcases Finset.mem_image.mp hmem with ⟨S, hS, hcard⟩
  exact ⟨S, (Finset.mem_filter.mp hS).2, hcard⟩

/-- Equivalent characterization of `maxCliqueSize H P ≤ m`. -/
@[simp, grind =] lemma maxCliqueSize_le_iff {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) (P : Pattern r) (m : ℕ) :
    maxCliqueSize H P ≤ m ↔ ∀ S, IsPatternClique H P S → S.card ≤ m := by
  constructor
  · intro h S hS; exact (card_le_maxCliqueSize hS).trans h
  · intro h
    obtain ⟨S, hS, hcard⟩ := exists_isPatternClique_card_eq_maxCliqueSize H P
    exact hcard ▸ h S hS

/-- If `H` is nonempty, `1 ≤ maxCliqueSize H P`. -/
theorem one_le_maxCliqueSize {r : ℕ} {V : Type*} [LinearOrder V]
    {H : OrderedMatching r V} (hne : H.edges.Nonempty) (P : Pattern r) :
    1 ≤ maxCliqueSize H P := by
  obtain ⟨e, he⟩ := hne
  simpa using card_le_maxCliqueSize (isPatternClique_singleton H P he)

/-- `maxCliqueSize H P ≤ 1` if and only if no pair of distinct edges in `H` forms pattern `P`. -/
theorem maxCliqueSize_le_one_iff {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) (P : Pattern r) :
    maxCliqueSize H P ≤ 1 ↔
      ∀ e (he : e ∈ H.edges) f (hf : f ∈ H.edges) (hne : e ≠ f),
        edgePairPattern e f (H.card_eq e he) (H.card_eq f hf)
          (H.disjoint_of_ne he hf hne) ≠ P := by
  rw [maxCliqueSize_le_iff]
  constructor
  · intro h e he f hf hne hpat
    have hsub : ({e, f} : Finset (Finset V)) ⊆ H.edges := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcl : IsPatternClique H P {e, f} := by
      refine isPatternClique_of_forall hsub ?_
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hpat
      · rw [edgePairPattern_symm]; exact hpat
      · exact (hxy rfl).elim
    have hcard := h {e, f} hcl
    rw [Finset.card_pair hne] at hcard
    omega
  · intro h S hS
    refine Finset.card_le_one.mpr fun e he f hf ↦ ?_
    by_contra hne
    exact h e (hS.1 he) f (hS.1 hf) hne (hS.pattern_eq he hf hne)

/-- For every `r : ℕ`, `Pattern r` is nonempty (witnessed by `A^r B^r`). -/
instance instNonemptyPattern (r : ℕ) : Nonempty (Pattern r) :=
  ⟨{ letter := fun i ↦ decide (i.1 < r)
     starts_with_A := fun hr2 ↦ by simp only [decide_eq_true_eq]; omega
     count_A := by
       have himg : (Finset.univ.filter (fun i : Fin (2 * r) ↦
           decide (i.1 < r) = true)).image Fin.val = Finset.range r := by
         ext n
         simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
           decide_eq_true_eq, Finset.mem_range]
         exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ hi, fun hn ↦ ⟨⟨n, by omega⟩, hn, rfl⟩⟩
       rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range] }⟩

/-- The maximum size $L(\mathcal{H})$ of a $P$-clique contained in `H`, over all $r$-patterns
`P : Pattern r`. -/
noncomputable def maxAnyCliqueSize {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) : ℕ :=
  Finset.univ.sup (maxCliqueSize H)

/-- Definitional characterization of `maxAnyCliqueSize`. -/
theorem maxAnyCliqueSize_def {r : ℕ} {V : Type*} [LinearOrder V] (H : OrderedMatching r V) :
    maxAnyCliqueSize H = Finset.univ.sup (maxCliqueSize H) := rfl

/-- For every pattern `P`, `maxCliqueSize H P ≤ maxAnyCliqueSize H`. -/
theorem maxCliqueSize_le_maxAnyCliqueSize {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) (P : Pattern r) :
    maxCliqueSize H P ≤ maxAnyCliqueSize H :=
  Finset.le_sup (Finset.mem_univ P)

/-- There exist a pattern `P` and a `P`-clique `S` in `H` attaining `maxAnyCliqueSize H`. -/
theorem exists_isPatternClique_card_eq_maxAnyCliqueSize {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) :
    ∃ P : Pattern r, ∃ S : Finset (Finset V),
      IsPatternClique H P S ∧ S.card = maxAnyCliqueSize H := by
  obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (maxCliqueSize H)
  obtain ⟨S, hS, hcard⟩ := exists_isPatternClique_card_eq_maxCliqueSize H P
  exact ⟨P, S, hS, hcard.trans hP.symm⟩

/-- Every `k ≤ maxAnyCliqueSize H` is attained by a `P`-clique in `H` for some `P`. -/
theorem exists_isPatternClique_card_eq_of_le {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) {k : ℕ} (hk : k ≤ maxAnyCliqueSize H) :
    ∃ P : Pattern r, ∃ S : Finset (Finset V), IsPatternClique H P S ∧ S.card = k := by
  obtain ⟨P, T, hT, hcard⟩ := exists_isPatternClique_card_eq_maxAnyCliqueSize H
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq (hcard ▸ hk)
  exact ⟨P, S, hT.subset hST, hScard⟩

/-- Equivalent characterization of `maxAnyCliqueSize H ≤ m`. -/
@[simp, grind =] lemma maxAnyCliqueSize_le_iff {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) (m : ℕ) :
    maxAnyCliqueSize H ≤ m ↔ ∀ (P : Pattern r) S, IsPatternClique H P S → S.card ≤ m := by
  simp only [maxAnyCliqueSize, Finset.sup_le_iff, Finset.mem_univ, forall_true_left,
    maxCliqueSize_le_iff]

/-- If `H` is nonempty, `1 ≤ maxAnyCliqueSize H`. -/
theorem one_le_maxAnyCliqueSize {r : ℕ} {V : Type*} [LinearOrder V]
    {H : OrderedMatching r V} (hne : H.edges.Nonempty) :
    1 ≤ maxAnyCliqueSize H := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Pattern r))
  exact (one_le_maxCliqueSize hne P).trans (maxCliqueSize_le_maxAnyCliqueSize H P)

/-- Restricting to a submatching cannot increase `maxAnyCliqueSize`. -/
theorem maxAnyCliqueSize_submatching_le {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) {S : Finset (Finset V)} (hS : S ⊆ H.edges) :
    maxAnyCliqueSize (H.submatching S hS) ≤ maxAnyCliqueSize H := by
  rw [maxAnyCliqueSize_le_iff]
  intro P T hT
  exact (card_le_maxCliqueSize (hT.of_submatching hS)).trans
    (maxCliqueSize_le_maxAnyCliqueSize H P)

/-- Mapping an ordered matching along an order embedding preserves `maxAnyCliqueSize`. -/
theorem maxAnyCliqueSize_map {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    (H : OrderedMatching r V) (φ : V ↪o W) :
    maxAnyCliqueSize (H.map φ) = maxAnyCliqueSize H := by
  apply le_antisymm
  · rw [maxAnyCliqueSize_le_iff]
    intro P S' hS'
    obtain ⟨S, hS, hcard⟩ := exists_isPatternClique_of_map hS'
    rw [← hcard]
    exact (card_le_maxCliqueSize hS).trans (maxCliqueSize_le_maxAnyCliqueSize H P)
  · rw [maxAnyCliqueSize_le_iff]
    intro P S hS
    have hcard : (S.image (fun e ↦ e.map φ.toEmbedding)).card = S.card :=
      Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.map_injective φ.toEmbedding h)
    rw [← hcard]
    exact (card_le_maxCliqueSize (hS.map φ)).trans (maxCliqueSize_le_maxAnyCliqueSize (H.map φ) P)

/-- For `0 < r` and any `n : ℕ`, there exists an ordered `r`-uniform matching on `ℤ` of size `n`. -/
theorem OrderedMatching.exists_size_eq {r : ℕ} (hr : 0 < r) (n : ℕ) :
    ∃ H : OrderedMatching r ℤ, H.size = n := by
  classical
  let block (k : ℕ) : Finset ℤ :=
    (Finset.range r).image (fun j ↦ ((k * r + j : ℕ) : ℤ))
  have hinj_block : Function.Injective block := by
    intro k₁ k₂ heq
    have h0 : ((k₁ * r : ℕ) : ℤ) ∈ block k₁ :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hr, by simp⟩
    rw [heq] at h0
    rcases Finset.mem_image.mp h0 with ⟨j, hj, hjeq⟩
    rw [Finset.mem_range] at hj
    have h1 : k₂ * r + j = k₁ * r := by omega
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · nlinarith
    · rfl
    · nlinarith
  refine ⟨{ edges := (Finset.range n).image block, edge_card := ?_, pairwise_disjoint := ?_ }, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  · intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨k₂, _, rfl⟩
    have hk : k₁ ≠ k₂ := fun h ↦ hne (h ▸ rfl)
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases Finset.mem_image.mp hz₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨j₂, hj₂, heq⟩
    rw [Finset.mem_range] at hj₁ hj₂
    have h1 : k₁ * r + j₁ = k₂ * r + j₂ := by omega
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · nlinarith
    · exact hk rfl
    · nlinarith
  · rw [OrderedMatching.size, Finset.card_image_of_injective _ hinj_block, Finset.card_range]

/-- The Ramsey function $L_r(n)$: the minimum of `maxAnyCliqueSize H` over all `r`-uniform ordered
hypergraph matchings `H` on `ℤ` with `n` edges. -/
noncomputable def ramseyMatchingNumber (r n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ H : OrderedMatching r ℤ, H.size = n ∧ maxAnyCliqueSize H = k}

/-- Every `r`-uniform ordered matching `H` of size `n` on an arbitrary linear order `V` satisfies
`ramseyMatchingNumber r n ≤ maxAnyCliqueSize H`. -/
theorem ramseyMatchingNumber_le_maxAnyCliqueSize {r n : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) (hsz : H.size = n) :
    ramseyMatchingNumber r n ≤ maxAnyCliqueSize H := by
  obtain ⟨H', hH'_sz, hH'_cliques⟩ := H.exists_int_realization
  have hL : maxAnyCliqueSize H' = maxAnyCliqueSize H := by
    apply le_antisymm
    · rw [maxAnyCliqueSize_le_iff]
      intro P S' hS'
      exact (hH'_cliques P (maxAnyCliqueSize H)).mp
        (fun S hS ↦ (card_le_maxCliqueSize hS).trans (maxCliqueSize_le_maxAnyCliqueSize H P)) S' hS'
    · rw [maxAnyCliqueSize_le_iff]
      intro P S hS
      exact (hH'_cliques P (maxAnyCliqueSize H')).mpr
        (fun S' hS' ↦ (card_le_maxCliqueSize hS').trans (maxCliqueSize_le_maxAnyCliqueSize H' P)) S
        hS
  rw [← hL]
  exact Nat.sInf_le ⟨H', hH'_sz.trans hsz, rfl⟩

/-- For `0 < r` and `n : ℕ`, `ramseyMatchingNumber r n` is attained by some `r`-uniform matching on
`ℤ` of size `n`. -/
theorem exists_orderedMatching_attains_ramseyMatchingNumber {r : ℕ} (hr : 0 < r) (n : ℕ) :
    ∃ H : OrderedMatching r ℤ, H.size = n ∧ maxAnyCliqueSize H = ramseyMatchingNumber r n := by
  obtain ⟨H₀, hsz₀⟩ := OrderedMatching.exists_size_eq hr n
  have hne : {k : ℕ | ∃ H : OrderedMatching r ℤ, H.size = n ∧ maxAnyCliqueSize H = k}.Nonempty :=
    ⟨maxAnyCliqueSize H₀, H₀, hsz₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Lower bound criterion for `ramseyMatchingNumber r n` (`0 < r`). -/
theorem le_ramseyMatchingNumber_iff {r : ℕ} (hr : 0 < r) (n m : ℕ) :
    m ≤ ramseyMatchingNumber r n ↔
      ∀ H : OrderedMatching r ℤ, H.size = n → m ≤ maxAnyCliqueSize H := by
  constructor
  · intro h H hsz
    exact h.trans (ramseyMatchingNumber_le_maxAnyCliqueSize H hsz)
  · intro h
    obtain ⟨H, hsz, hL⟩ := exists_orderedMatching_attains_ramseyMatchingNumber hr n
    rw [← hL]
    exact h H hsz

end Patterns

end Papers.arxiv_2309_04813
