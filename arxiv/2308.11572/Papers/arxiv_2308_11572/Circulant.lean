module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Jazaeri, "Neumaier Cayley graphs",
   arXiv:2308.11572v1, https://arxiv.org/abs/2308.11572. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2308_11572.DiameterTwo

import PaperLib.Combinatorics.DifferenceSet.CyclicPDS

/-!
# Strongly Regular Neumaier Circulant Graphs (`arXiv:2308.11572v1`)

This module formalizes Section 4.2 ("Strongly regular Neumaier circulant graphs") of Mojtaba
Jazaeri, "Neumaier Cayley graphs" (`arXiv:2308.11572v1`), proving under standard Lean axioms that
there is no non-trivial (`μ < k`) strongly regular Neumaier circulant graph or cyclic Cayley graph.

Rather than invoking an external classification of all non-trivial strongly regular circulant
graphs, the proof combines the integer-eigenvalue theorem for strongly regular Neumaier graphs
(`Papers.«arxiv-2308.11572».proposition_3_5`) with the Type II cyclic partial difference set
triviality theorem (`Finset.IsRegularPDS.not_isSquare_pdsDiscriminant_of_zmod`): any strongly
regular circulant graph gives a regular partial difference set `(n, k, l, μ)` in `ZMod n`, while
the Neumaier condition forces `0 < μ`, `k < n - 1`, and a square discriminant, which is impossible
when `μ < k`.

## Main declarations

- `Papers.«arxiv-2308.11572».circulantGraphIsoRightCayley`: graph isomorphism
  `SimpleGraph.circulantGraph S ≃g rightCayley (Multiplicative.ofAdd '' S)`
  for any additive group `G`.
- `Papers.«arxiv-2308.11572».card_commonNeighbors_rightCayley`,
  `Papers.«arxiv-2308.11572».isRegularMulPDS_of_rightCayley_isSRGWith`,
  `Papers.«arxiv-2308.11572».isSRGWith_rightCayley_of_isRegularMulPDS`,
  `Papers.«arxiv-2308.11572».isSRGWith_rightCayley_iff_isRegularMulPDS`: exact equivalence
  between strongly regular right-translation Cayley graphs and multiplicative regular partial
  difference sets.
- `Papers.«arxiv-2308.11572».card_commonNeighbors_circulantGraph`,
  `Papers.«arxiv-2308.11572».isRegularPDS_of_circulantGraph_isSRGWith`,
  `Papers.«arxiv-2308.11572».isSRGWith_circulantGraph_of_isRegularPDS`,
  `Papers.«arxiv-2308.11572».isSRGWith_circulantGraph_iff_isRegularPDS`: exact equivalence between
  strongly regular circulant graphs and additive regular partial difference sets.
- `Papers.«arxiv-2308.11572».isNeumaierWith_of_isNeumaier_of_isSRGWith`: parameter alignment when a
  graph is both `IsNeumaier` and `IsSRGWith n k l μ`.
- `Papers.«arxiv-2308.11572».no_nontrivial_srg_neumaier_circulant_zmod`,
  `Papers.«arxiv-2308.11572».no_nontrivial_srg_neumaier_circulant_isAddCyclic`,
  `Papers.«arxiv-2308.11572».no_nontrivial_srg_neumaier_cayley_isCyclic`: non-existence of
  strongly regular Neumaier circulant and cyclic Cayley graphs with `μ < k`.
- `Papers.«arxiv-2308.11572».not_isNeumaier_of_circulant_isSRGWith_lt`,
  `Papers.«arxiv-2308.11572».not_isNeumaier_of_circulant_isSRGWith_lt_isAddCyclic`,
  `Papers.«arxiv-2308.11572».not_isNeumaier_of_rightCayley_isSRGWith_lt`: connection-set
  unrestricted corollaries ruling out `IsNeumaier` for strongly regular circulant / cyclic Cayley
  graphs with `μ < k`.
- `Papers.«arxiv-2308.11572».witness_circulant_zmod_four`,
  `Papers.«arxiv-2308.11572».witness_circulant_zmod_six`,
  `Papers.«arxiv-2308.11572».witness_circulant_paley_five`: sharpness witnesses (`C_4` and
  `K_{2, 2, 2}` with `μ = k`) and the Paley `C_5` non-Neumaier strongly regular circulant witness.

## Source correspondence

From `Neumaier_Cayley_graphs-22-08-2023.tex` (`arXiv:2308.11572v1`,
Section 4.2, lines 304–305):
- Identification of circulant graphs on `n` vertices with Cayley graphs over `ZMod n`:
  `circulantGraphIsoRightCayley`.
- Strongly regular Cayley/circulant ↔ regular PDS bridge:
  `isRegularPDS_of_circulantGraph_isSRGWith`, `isSRGWith_circulantGraph_of_isRegularPDS`,
  `isRegularMulPDS_of_rightCayley_isSRGWith`, `isSRGWith_rightCayley_of_isRegularMulPDS`.
- Main non-existence result of Section 4.2:
  `no_nontrivial_srg_neumaier_circulant_zmod`, `no_nontrivial_srg_neumaier_circulant_isAddCyclic`,
  `no_nontrivial_srg_neumaier_cayley_isCyclic`, `not_isNeumaier_of_circulant_isSRGWith_lt`,
  `not_isNeumaier_of_rightCayley_isSRGWith_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2308_11572

open SimpleGraph

/-! ### 1. Circulant–Cayley Isomorphism and Regular PDS Bridges -/

section CirculantCayleyBridge

/-- Graph isomorphism between `SimpleGraph.circulantGraph S` on an additive group `G` and
`rightCayley (Multiplicative.ofAdd '' S)` via `Multiplicative.ofAdd`. -/
def circulantGraphIsoRightCayley {G : Type*} [AddGroup G] (S : Set G) :
    SimpleGraph.circulantGraph S ≃g
      rightCayley (Multiplicative.ofAdd '' S) where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' {x y} := by
    rw [rightCayley_adj_iff_mul_inv, circulantGraph_adj, ne_eq, Equiv.apply_eq_iff_eq]
    have hmem : ∀ a b : G,
        Multiplicative.ofAdd a * (Multiplicative.ofAdd b)⁻¹ ∈ Multiplicative.ofAdd '' S ↔
          a - b ∈ S := fun a b ↦ by
      rw [← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg, Set.mem_image]
      exact ⟨fun ⟨z, hz, hze⟩ ↦ Multiplicative.ofAdd.injective hze ▸ hz,
        fun h ↦ ⟨a - b, h, rfl⟩⟩
    rw [hmem y x, hmem x y, or_comm]

/-- Forward evaluation of `circulantGraphIsoRightCayley`. -/
@[simp, grind =]
theorem circulantGraphIsoRightCayley_apply {G : Type*} [AddGroup G] (S : Set G) (x : G) :
    circulantGraphIsoRightCayley S x = Multiplicative.ofAdd x :=
  rfl

/-- Inverse evaluation of `circulantGraphIsoRightCayley`. -/
@[simp, grind =]
theorem circulantGraphIsoRightCayley_symm_apply {G : Type*} [AddGroup G] (S : Set G)
    (x : Multiplicative G) :
    (circulantGraphIsoRightCayley S).symm x = Multiplicative.toAdd x :=
  rfl

end CirculantCayleyBridge

section RightCayleyPDSBridge

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S : Finset G}
  [DecidableRel (rightCayley (S : Set G)).Adj]

/-- When `1 ∉ S` and `S` is inverse-closed, the number of common neighbors of `u` and `v` in
`rightCayley (S : Set G)` equals `Finset.mulDiffCount S S (u * v⁻¹)`. -/
theorem card_commonNeighbors_rightCayley (h1 : (1 : G) ∉ S) (hS : S.IsInvClosed)
    (u v : G) :
    Fintype.card ((rightCayley (S : Set G)).commonNeighbors u v) =
      Finset.mulDiffCount S S (u * v⁻¹) := by
  let Gc := rightCayley (S : Set G)
  have h1S : (1 : G) ∉ (S : Set G) := h1
  have hSS : ∀ x ∈ (S : Set G), x⁻¹ ∈ (S : Set G) := fun _ hx ↦ hS hx
  have hshift := (rightCayleyMulRightIso (S : Set G) v⁻¹).card_commonNeighbors_eq u v
  simp only [rightCayleyMulRightIso_apply, mul_inv_cancel] at hshift
  rw [← hshift, ← Gc.card_neighborFinset_inter_eq_card_commonNeighbors, Finset.mulDiffCount_def]
  set g : G := u * v⁻¹
  refine Finset.card_bij (fun y _ ↦ (g * y⁻¹, y⁻¹)) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hy
    have hgy : g * y⁻¹ ∈ S := (rightCayley_adj_iff_mem h1S hSS g y).mp hy.1
    have h1y : y⁻¹ ∈ S := by
      simpa using (rightCayley_adj_iff_mem h1S hSS 1 y).mp hy.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hgy, h1y⟩, ?_⟩
    group
  · intro y₁ _ y₂ _ heq
    exact inv_injective (congrArg Prod.snd heq)
  · rintro ⟨a, b⟩ hab
    rw [Finset.mem_filter, Finset.mem_product] at hab
    have ha : g * (b⁻¹)⁻¹ ∈ S := by
      have hmul : g * b = a := by rw [← hab.2]; group
      simpa [hmul] using hab.1.1
    have hb : (b⁻¹)⁻¹ ∈ S := by simpa using hab.1.2
    refine ⟨b⁻¹, Finset.mem_inter.mpr ⟨?_, ?_⟩, Prod.ext (by simp [← hab.2, mul_assoc]) (inv_inv b)⟩
    · rw [mem_neighborFinset]
      exact (rightCayley_adj_iff_mem h1S hSS g b⁻¹).mpr ha
    · rw [mem_neighborFinset]
      exact (rightCayley_adj_iff_mem h1S hSS 1 b⁻¹).mpr (by simpa using hb)

/-- If `rightCayley (S : Set G)` is strongly regular with parameters `(n, k, l, μ)` for an
identity-free inverse-closed connection finset `S`, then `S` is a multiplicative regular
`(n, k, l, μ)`-partial difference set in `G`. -/
theorem isRegularMulPDS_of_rightCayley_isSRGWith (h1 : (1 : G) ∉ S) (hS : S.IsInvClosed)
    {n k l μ : ℕ} (hSRG : (rightCayley (S : Set G)).IsSRGWith n k l μ) :
    S.IsRegularMulPDS n k l μ := by
  let Gc := rightCayley (S : Set G)
  have h1S : (1 : G) ∉ (S : Set G) := h1
  have hSS : ∀ x ∈ (S : Set G), x⁻¹ ∈ (S : Set G) := fun _ hx ↦ hS hx
  have hcard : S.card = k := by
    have hreg1 := (isRegularOfDegree_rightCayley_finset S h1S hSS 1).symm
    exact hreg1.trans (hSRG.regular 1)
  refine ⟨⟨hSRG.card, hcard, fun g hg1 ↦ ⟨fun hgS ↦ ?_, fun hgS ↦ ?_⟩⟩, h1, hS⟩
  · have hadj : Gc.Adj g 1 := (rightCayley_adj_iff_mem h1S hSS g 1).mpr (by simpa using hgS)
    have hcn := card_commonNeighbors_rightCayley h1 hS g 1
    rw [inv_one, mul_one] at hcn
    exact hcn.symm.trans (hSRG.of_adj g 1 hadj)
  · have hnadj : ¬ Gc.Adj g 1 := fun h ↦
      hgS (by simpa using (rightCayley_adj_iff_mem h1S hSS g 1).mp h)
    have hcn := card_commonNeighbors_rightCayley h1 hS g 1
    rw [inv_one, mul_one] at hcn
    exact hcn.symm.trans (hSRG.of_not_adj hg1 hnadj)

/-- Conversely, if `S : Finset G` is a multiplicative regular `(n, k, l, μ)`-partial difference set,
then `rightCayley (S : Set G)` is strongly regular with parameters `(n, k, l, μ)`. -/
theorem isSRGWith_rightCayley_of_isRegularMulPDS {n k l μ : ℕ}
    (hPDS : S.IsRegularMulPDS n k l μ) :
    (rightCayley (S : Set G)).IsSRGWith n k l μ := by
  have h1S : (1 : G) ∉ (S : Set G) := hPDS.one_notMem
  have hSS : ∀ x ∈ (S : Set G), x⁻¹ ∈ (S : Set G) := fun _ hx ↦ hPDS.isInvClosed hx
  refine ⟨hPDS.1.card_group, ?_, fun u v huv ↦ ?_, fun u v hne hnadj ↦ ?_⟩
  · rw [← hPDS.1.card]
    exact isRegularOfDegree_rightCayley_finset S h1S hSS
  · have hne1 : u * v⁻¹ ≠ 1 := mul_inv_eq_one.not.mpr huv.ne
    have hmem : u * v⁻¹ ∈ S := (rightCayley_adj_iff_mem h1S hSS u v).mp huv
    rw [card_commonNeighbors_rightCayley hPDS.one_notMem hPDS.isInvClosed u v]
    exact hPDS.1.mulDiffCount_eq_of_mem hne1 hmem
  · have hne1 : u * v⁻¹ ≠ 1 := mul_inv_eq_one.not.mpr hne
    have hnmem : u * v⁻¹ ∉ S := fun h ↦
      hnadj ((rightCayley_adj_iff_mem h1S hSS u v).mpr h)
    rw [card_commonNeighbors_rightCayley hPDS.one_notMem hPDS.isInvClosed u v]
    exact hPDS.1.mulDiffCount_eq_of_notMem hne1 hnmem

/-- Equivalence between strong regularity of `rightCayley (S : Set G)` and `IsRegularMulPDS`
for an identity-free inverse-closed connection finset `S`. -/
theorem isSRGWith_rightCayley_iff_isRegularMulPDS (h1 : (1 : G) ∉ S) (hS : S.IsInvClosed)
    {n k l μ : ℕ} :
    (rightCayley (S : Set G)).IsSRGWith n k l μ ↔ S.IsRegularMulPDS n k l μ :=
  ⟨isRegularMulPDS_of_rightCayley_isSRGWith h1 hS, isSRGWith_rightCayley_of_isRegularMulPDS⟩

end RightCayleyPDSBridge

section CirculantPDSBridge

private def circulantFinsetIsoRightCayley {G : Type*} [AddGroup G] (S : Finset G) :
    SimpleGraph.circulantGraph (S : Set G) ≃g
      rightCayley
        ((S.map Multiplicative.ofAdd.toEmbedding : Finset (Multiplicative G)) :
          Set (Multiplicative G)) where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' {x y} := by
    have hcoe :
        ((S.map Multiplicative.ofAdd.toEmbedding : Finset (Multiplicative G)) :
          Set (Multiplicative G)) = Multiplicative.ofAdd '' (S : Set G) := by
      rw [Finset.coe_map]; rfl
    change (rightCayley _).Adj (Multiplicative.ofAdd x)
        (Multiplicative.ofAdd y) ↔ (SimpleGraph.circulantGraph (S : Set G)).Adj x y
    rw [hcoe]
    exact (circulantGraphIsoRightCayley (S : Set G)).map_rel_iff'

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
  [DecidableRel (SimpleGraph.circulantGraph (S : Set G)).Adj]

/-- When `0 ∉ S` and `S` is negation-closed, the number of common neighbors of `u` and `v` in
`SimpleGraph.circulantGraph (S : Set G)` equals `Finset.addDiffCount S S (u - v)`. -/
theorem card_commonNeighbors_circulantGraph (h0 : (0 : G) ∉ S) (hS : S.IsNegClosed)
    (u v : G) :
    Fintype.card ((SimpleGraph.circulantGraph (S : Set G)).commonNeighbors u v) =
      Finset.addDiffCount S S (u - v) := by
  classical
  let Sm := S.map Multiplicative.ofAdd.toEmbedding
  let φ := circulantFinsetIsoRightCayley S
  have h1 : (1 : Multiplicative G) ∉ Sm := by simpa [Sm] using h0
  have hSm : Sm.IsInvClosed := Finset.isInvClosed_map_ofAdd_iff.mpr hS
  have hcn := (φ.card_commonNeighbors_eq u v).symm
  rw [card_commonNeighbors_rightCayley h1 hSm (φ u) (φ v)] at hcn
  have hdiff : φ u * (φ v)⁻¹ = Multiplicative.ofAdd (u - v) := by
    change Multiplicative.ofAdd u * (Multiplicative.ofAdd v)⁻¹ = Multiplicative.ofAdd (u - v)
    rw [← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]
  rw [hdiff, Finset.mulDiffCount_map_ofAdd] at hcn
  exact hcn

/-- If `SimpleGraph.circulantGraph (S : Set G)` is strongly regular with parameters `(n, k, l, μ)`
for a zero-free negation-closed connection finset `S`, then `S` is a regular `(n, k, l, μ)`-partial
difference set in `G`. -/
theorem isRegularPDS_of_circulantGraph_isSRGWith (h0 : (0 : G) ∉ S) (hS : S.IsNegClosed)
    {n k l μ : ℕ} (hSRG : (SimpleGraph.circulantGraph (S : Set G)).IsSRGWith n k l μ) :
    S.IsRegularPDS n k l μ := by
  classical
  let Sm := S.map Multiplicative.ofAdd.toEmbedding
  have h1 : (1 : Multiplicative G) ∉ Sm := by simpa [Sm] using h0
  have hSm : Sm.IsInvClosed := Finset.isInvClosed_map_ofAdd_iff.mpr hS
  have hSRG' := (circulantFinsetIsoRightCayley S).isSRGWith_iff.mp hSRG
  exact Finset.isRegularMulPDS_map_ofAdd_iff.mp
    (isRegularMulPDS_of_rightCayley_isSRGWith h1 hSm hSRG')

/-- Conversely, if `S : Finset G` is a regular `(n, k, l, μ)`-partial difference set, then
`SimpleGraph.circulantGraph (S : Set G)` is strongly regular with parameters `(n, k, l, μ)`. -/
theorem isSRGWith_circulantGraph_of_isRegularPDS {n k l μ : ℕ} (hS : S.IsRegularPDS n k l μ) :
    (SimpleGraph.circulantGraph (S : Set G)).IsSRGWith n k l μ := by
  classical
  have hSm : (S.map Multiplicative.ofAdd.toEmbedding).IsRegularMulPDS n k l μ :=
    Finset.isRegularMulPDS_map_ofAdd_iff.mpr hS
  exact (circulantFinsetIsoRightCayley S).isSRGWith_iff.mpr
    (isSRGWith_rightCayley_of_isRegularMulPDS hSm)

/-- Equivalence between strong regularity of `SimpleGraph.circulantGraph (S : Set G)` and
`Finset.IsRegularPDS` for a zero-free negation-closed connection finset `S`. -/
theorem isSRGWith_circulantGraph_iff_isRegularPDS (h0 : (0 : G) ∉ S) (hS : S.IsNegClosed)
    {n k l μ : ℕ} :
    (SimpleGraph.circulantGraph (S : Set G)).IsSRGWith n k l μ ↔ S.IsRegularPDS n k l μ :=
  ⟨isRegularPDS_of_circulantGraph_isSRGWith h0 hS, isSRGWith_circulantGraph_of_isRegularPDS⟩

end CirculantPDSBridge

/-! ### 2. Non-Existence of Non-Trivial Strongly Regular Neumaier Circulant Graphs -/

section NonExistence

/-- Parameter alignment: if a finite simple graph `G` is `IsNeumaier` and satisfies
`G.IsSRGWith n k l μ`, then there exist clique parameters `(a, c)` witnessing
`IsNeumaierWith G n k l a c`. -/
theorem isNeumaierWith_of_isNeumaier_of_isSRGWith {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k l μ : ℕ}
    (hN : IsNeumaier G) (hSRG : G.IsSRGWith n k l μ) :
    ∃ a c, IsNeumaierWith G n k l a c := by
  obtain ⟨n', k', l', a, c, hN'⟩ := hN
  have hn : n' = n := hN'.card_eq.symm.trans hSRG.card
  obtain ⟨x⟩ := hN'.nonempty
  have hk : k' = k := (hN'.regular x).symm.trans (hSRG.regular x)
  obtain ⟨C, hC⟩ := hN'.exists_regularClique
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (hC.card_eq.symm ▸ hN'.two_le_c)
  have hadj : G.Adj u v := hC.isClique hu hv huv
  have hl : l' = l :=
    (hN'.isEdgeRegularWith.card_commonNeighbors_eq hadj).symm.trans (hSRG.of_adj u v hadj)
  subst hn hk hl
  exact ⟨a, c, hN'⟩

/-- Non-existence over `ZMod n`: there is no non-trivial (`μ < k`) strongly regular
Neumaier circulant graph on `ZMod n` with zero-free negation-closed connection finset `S`. -/
theorem no_nontrivial_srg_neumaier_circulant_zmod {n k l μ a c : ℕ} [NeZero n]
    {S : Finset (ZMod n)} [DecidableRel (SimpleGraph.circulantGraph (S : Set (ZMod n))).Adj]
    (h0 : (0 : ZMod n) ∉ S) (hS : S.IsNegClosed)
    (hN : IsNeumaierWith (SimpleGraph.circulantGraph (S : Set (ZMod n))) n k l a c)
    (hSRG : (SimpleGraph.circulantGraph (S : Set (ZMod n))).IsSRGWith n k l μ)
    (hμk : μ < k) : False := by
  have hPDS : S.IsRegularPDS n k l μ := isRegularPDS_of_circulantGraph_isSRGWith h0 hS hSRG
  obtain ⟨hμ0, _, _, _, _, _, _, _, _, hsq⟩ := proposition_3_5 hN hSRG
  have hkn : k < n - 1 := by
    have := hN.k_add_one_lt_n
    omega
  exact hPDS.not_isSquare_pdsDiscriminant_of_zmod hμ0 hμk hkn hsq

/-- Non-existence over finite additive cyclic groups: there is no non-trivial (`μ < k`)
strongly regular Neumaier circulant graph over any finite additive cyclic group `G` with zero-free
negation-closed connection finset `S`. -/
theorem no_nontrivial_srg_neumaier_circulant_isAddCyclic {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] [IsAddCyclic G] {S : Finset G}
    [DecidableRel (SimpleGraph.circulantGraph (S : Set G)).Adj]
    (h0 : (0 : G) ∉ S) (hS : S.IsNegClosed) {n k l μ a c : ℕ}
    (hN : IsNeumaierWith (SimpleGraph.circulantGraph (S : Set G)) n k l a c)
    (hSRG : (SimpleGraph.circulantGraph (S : Set G)).IsSRGWith n k l μ)
    (hμk : μ < k) : False := by
  have hPDS : S.IsRegularPDS n k l μ := isRegularPDS_of_circulantGraph_isSRGWith h0 hS hSRG
  obtain ⟨hμ0, _, _, _, _, _, _, _, _, hsq⟩ := proposition_3_5 hN hSRG
  have hkn : k < n - 1 := by
    have := hN.k_add_one_lt_n
    omega
  exact hPDS.not_isSquare_pdsDiscriminant_of_isAddCyclic hμ0 hμk hkn hsq

/-- Non-existence over finite cyclic groups: there is no non-trivial (`μ < k`)
strongly regular Neumaier Cayley graph `rightCayley (S : Set G)` over any finite cyclic group
`G` with identity-free inverse-closed connection finset `S`. -/
theorem no_nontrivial_srg_neumaier_cayley_isCyclic {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] [IsCyclic G] {S : Finset G}
    [DecidableRel (rightCayley (S : Set G)).Adj]
    (h1 : (1 : G) ∉ S) (hS : S.IsInvClosed) {n k l μ a c : ℕ}
    (hN : IsNeumaierWith (rightCayley (S : Set G)) n k l a c)
    (hSRG : (rightCayley (S : Set G)).IsSRGWith n k l μ)
    (hμk : μ < k) : False := by
  have hPDS : S.IsRegularMulPDS n k l μ := isRegularMulPDS_of_rightCayley_isSRGWith h1 hS hSRG
  obtain ⟨hμ0, _, _, _, _, _, _, _, _, hsq⟩ := proposition_3_5 hN hSRG
  have hkn : k < n - 1 := by
    have := hN.k_add_one_lt_n
    omega
  exact hPDS.not_isTypeIIMulPDS_of_isCyclic hμ0 hμk hkn ⟨hPDS, hsq⟩

private noncomputable def normalizeAddFinset {G : Type*} [AddGroup G] [Fintype G]
    (S : Set G) : Finset G := by
  classical
  exact Finset.univ.filter (fun x : G ↦ x ≠ 0 ∧ (x ∈ S ∨ -x ∈ S))

private lemma zero_notMem_normalizeAddFinset {G : Type*} [AddGroup G] [Fintype G] (S : Set G) :
    (0 : G) ∉ normalizeAddFinset S := by
  classical
  simp [normalizeAddFinset]

private lemma isNegClosed_normalizeAddFinset {G : Type*} [AddGroup G] [Fintype G] (S : Set G) :
    (normalizeAddFinset S).IsNegClosed := by
  classical
  intro x hx
  simp only [normalizeAddFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ⟨neg_ne_zero.mpr hx.1, by simpa using hx.2.symm⟩

private noncomputable def circulantNormalizeIso {G : Type*} [AddGroup G] [Fintype G]
    (S : Set G) :
    SimpleGraph.circulantGraph S ≃g
      SimpleGraph.circulantGraph (normalizeAddFinset S : Set G) where
  toEquiv := Equiv.refl G
  map_rel_iff' {u v} := by
    classical
    change (SimpleGraph.circulantGraph (normalizeAddFinset S : Set G)).Adj u v ↔
      (SimpleGraph.circulantGraph S).Adj u v
    simp only [circulantGraph_adj, ne_eq, Finset.mem_coe, normalizeAddFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, neg_sub]
    constructor
    · rintro ⟨huv, ⟨_, h⟩ | ⟨_, h⟩⟩
      · exact ⟨huv, h⟩
      · exact ⟨huv, h.symm⟩
    · rintro ⟨huv, h⟩
      exact ⟨huv, Or.inl ⟨sub_ne_zero.mpr huv, h⟩⟩

private noncomputable def normalizeMulFinset {G : Type*} [Group G] [Fintype G]
    (S : Set G) : Finset G := by
  classical
  exact Finset.univ.filter (fun x : G ↦ x ≠ 1 ∧ (x ∈ S ∨ x⁻¹ ∈ S))

private lemma one_notMem_normalizeMulFinset {G : Type*} [Group G] [Fintype G] (S : Set G) :
    (1 : G) ∉ normalizeMulFinset S := by
  classical
  simp [normalizeMulFinset]

private lemma isInvClosed_normalizeMulFinset {G : Type*} [Group G] [Fintype G] (S : Set G) :
    (normalizeMulFinset S).IsInvClosed := by
  classical
  intro x hx
  simp only [normalizeMulFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ⟨inv_ne_one.mpr hx.1, by simpa using hx.2.symm⟩

private noncomputable def rightCayleyNormalizeIso {G : Type*} [Group G] [Fintype G]
    (S : Set G) :
    rightCayley S ≃g rightCayley (normalizeMulFinset S : Set G) where
  toEquiv := Equiv.refl G
  map_rel_iff' {u v} := by
    classical
    change (rightCayley (normalizeMulFinset S : Set G)).Adj u v ↔
      (rightCayley S).Adj u v
    simp only [rightCayley_adj_iff_mul_inv, ne_eq, Finset.mem_coe, normalizeMulFinset,
      Finset.mem_filter,
      Finset.mem_univ, true_and, mul_inv_rev, inv_inv]
    constructor
    · rintro ⟨huv, ⟨_, h⟩ | ⟨_, h⟩⟩
      · exact ⟨huv, h⟩
      · exact ⟨huv, h.symm⟩
    · rintro ⟨huv, h⟩
      exact ⟨huv, Or.inr ⟨mul_inv_eq_one.not.mpr huv, h.symm⟩⟩

/-- No strongly regular circulant graph on `ZMod n` with `μ < k` (for any connection set
`S : Set (ZMod n)`) can be a Neumaier graph. -/
theorem not_isNeumaier_of_circulant_isSRGWith_lt {n k l μ : ℕ} [NeZero n]
    (S : Set (ZMod n)) [DecidableRel (SimpleGraph.circulantGraph S).Adj]
    (hSRG : (SimpleGraph.circulantGraph S).IsSRGWith n k l μ) (hμk : μ < k) :
    ¬ IsNeumaier (SimpleGraph.circulantGraph S) := by
  classical
  intro hN
  let D := normalizeAddFinset S
  let φ := circulantNormalizeIso S
  have hN' : IsNeumaier (SimpleGraph.circulantGraph (D : Set (ZMod n))) :=
    (iso_isNeumaier_iff φ).mp hN
  have hSRG' : (SimpleGraph.circulantGraph (D : Set (ZMod n))).IsSRGWith n k l μ :=
    φ.isSRGWith_iff.mp hSRG
  obtain ⟨a, c, hNWith⟩ := isNeumaierWith_of_isNeumaier_of_isSRGWith hN' hSRG'
  exact no_nontrivial_srg_neumaier_circulant_zmod
    (zero_notMem_normalizeAddFinset S) (isNegClosed_normalizeAddFinset S) hNWith hSRG' hμk

/-- No strongly regular circulant graph over a finite additive cyclic group `G` with `μ < k`
(for any connection set `S : Set G`) can be a Neumaier graph. -/
theorem not_isNeumaier_of_circulant_isSRGWith_lt_isAddCyclic {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] [IsAddCyclic G] (S : Set G) [DecidableRel (SimpleGraph.circulantGraph S).Adj]
    {n k l μ : ℕ} (hSRG : (SimpleGraph.circulantGraph S).IsSRGWith n k l μ) (hμk : μ < k) :
    ¬ IsNeumaier (SimpleGraph.circulantGraph S) := by
  classical
  intro hN
  let D := normalizeAddFinset S
  let φ := circulantNormalizeIso S
  have hN' : IsNeumaier (SimpleGraph.circulantGraph (D : Set G)) :=
    (iso_isNeumaier_iff φ).mp hN
  have hSRG' : (SimpleGraph.circulantGraph (D : Set G)).IsSRGWith n k l μ :=
    φ.isSRGWith_iff.mp hSRG
  obtain ⟨a, c, hNWith⟩ := isNeumaierWith_of_isNeumaier_of_isSRGWith hN' hSRG'
  exact no_nontrivial_srg_neumaier_circulant_isAddCyclic
    (zero_notMem_normalizeAddFinset S) (isNegClosed_normalizeAddFinset S) hNWith hSRG' hμk

/-- No strongly regular right-translation Cayley graph over a finite cyclic group `G` with `μ < k`
(for any connection set `S : Set G`) can be a Neumaier graph. -/
theorem not_isNeumaier_of_rightCayley_isSRGWith_lt {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] [IsCyclic G] (S : Set G) [DecidableRel (rightCayley S).Adj]
    {n k l μ : ℕ} (hSRG : (rightCayley S).IsSRGWith n k l μ) (hμk : μ < k) :
    ¬ IsNeumaier (rightCayley S) := by
  classical
  intro hN
  let D := normalizeMulFinset S
  let φ := rightCayleyNormalizeIso S
  have hN' : IsNeumaier (rightCayley (D : Set G)) := (iso_isNeumaier_iff φ).mp hN
  have hSRG' : (rightCayley (D : Set G)).IsSRGWith n k l μ := φ.isSRGWith_iff.mp hSRG
  obtain ⟨a, c, hNWith⟩ := isNeumaierWith_of_isNeumaier_of_isSRGWith hN' hSRG'
  exact no_nontrivial_srg_neumaier_cayley_isCyclic
    (one_notMem_normalizeMulFinset S) (isInvClosed_normalizeMulFinset S) hNWith hSRG' hμk

end NonExistence

/-! ### 3. Concrete Sharpness and Paley `C_5` Witnesses -/

section Witnesses

/-- Additive connection finset `{1, 3} ⊆ ZMod 4` for the $4$-cycle `C_4`. -/
def zmodFourAddFinset : Finset (ZMod 4) := {1, 3}

/-- Definitional unfolding of `zmodFourAddFinset`. -/
theorem zmodFourAddFinset_def : zmodFourAddFinset = ({1, 3} : Finset (ZMod 4)) := rfl

/-- Sharpness witness (`C_4` on `ZMod 4`): `SimpleGraph.circulantGraph {1, 3}` is a strongly
regular Neumaier circulant graph with parameters `(4, 2, 0, 2; 1, 2)` (so `μ = 2 = k`), showing
that `μ < k` cannot be dropped. -/
theorem witness_circulant_zmod_four :
    let Γ := SimpleGraph.circulantGraph (zmodFourAddFinset : Set (ZMod 4))
    IsNeumaierWith Γ 4 2 0 1 2 ∧ Γ.IsSRGWith 4 2 0 2 ∧
      (0 : ZMod 4) ∉ zmodFourAddFinset ∧ zmodFourAddFinset.IsNegClosed ∧
      zmodFourAddFinset.IsRegularPDS 4 2 0 2 := by
  have hcoe : Multiplicative.ofAdd '' (zmodFourAddFinset : Set (ZMod 4)) =
      (zmodFourFinset : Set (Multiplicative (ZMod 4))) := by
    ext x
    change (∃ a ∈ zmodFourAddFinset, Multiplicative.ofAdd a = x) ↔ x ∈ zmodFourFinset
    revert x
    decide
  let φ := hcoe ▸ circulantGraphIsoRightCayley (zmodFourAddFinset : Set (ZMod 4))
  obtain ⟨hN, hSRG, _, _, _⟩ := witness_zmod_four
  have hN' := (iso_isNeumaierWith_iff φ).mpr hN
  have hSRG' := φ.isSRGWith_iff.mpr hSRG
  have h0 : (0 : ZMod 4) ∉ zmodFourAddFinset := by decide
  have hneg : zmodFourAddFinset.IsNegClosed := by rw [Finset.isNegClosed_iff]; decide
  exact ⟨hN', hSRG', h0, hneg, isRegularPDS_of_circulantGraph_isSRGWith h0 hneg hSRG'⟩

/-- Additive connection finset `{1, 2, 4, 5} ⊆ ZMod 6` for `K_{2, 2, 2}`. -/
def zmodSixAddFinset : Finset (ZMod 6) := {1, 2, 4, 5}

/-- Definitional unfolding of `zmodSixAddFinset`. -/
theorem zmodSixAddFinset_def : zmodSixAddFinset = ({1, 2, 4, 5} : Finset (ZMod 6)) := rfl

/-- Sharpness witness (`K_{2, 2, 2}` on `ZMod 6`, composite order with `a = 2 > 1`, `c = 3 < k`):
`SimpleGraph.circulantGraph {1, 2, 4, 5}` is a strongly regular Neumaier circulant graph with
parameters `(6, 4, 2, 4; 2, 3)` (with `μ = 4 = k`). -/
theorem witness_circulant_zmod_six :
    let Γ := SimpleGraph.circulantGraph (zmodSixAddFinset : Set (ZMod 6))
    IsNeumaierWith Γ 6 4 2 2 3 ∧ Γ.IsSRGWith 6 4 2 4 ∧
      (0 : ZMod 6) ∉ zmodSixAddFinset ∧ zmodSixAddFinset.IsNegClosed ∧
      zmodSixAddFinset.IsRegularPDS 6 4 2 4 := by
  have hcoe : Multiplicative.ofAdd '' (zmodSixAddFinset : Set (ZMod 6)) =
      (zmodSixFinset : Set (Multiplicative (ZMod 6))) := by
    ext x
    change (∃ a ∈ zmodSixAddFinset, Multiplicative.ofAdd a = x) ↔ x ∈ zmodSixFinset
    revert x
    decide
  let φ := hcoe ▸ circulantGraphIsoRightCayley (zmodSixAddFinset : Set (ZMod 6))
  obtain ⟨hN, hSRG, _, _, _⟩ := witness_zmod_six
  have hN' := (iso_isNeumaierWith_iff φ).mpr hN
  have hSRG' := φ.isSRGWith_iff.mpr hSRG
  have h0 : (0 : ZMod 6) ∉ zmodSixAddFinset := by decide
  have hneg : zmodSixAddFinset.IsNegClosed := by rw [Finset.isNegClosed_iff]; decide
  exact ⟨hN', hSRG', h0, hneg, isRegularPDS_of_circulantGraph_isSRGWith h0 hneg hSRG'⟩

/-- Additive connection finset `{1, 4} ⊆ ZMod 5` for the Paley graph `C_5`. -/
def paleyFiveAddFinset : Finset (ZMod 5) := {1, 4}

/-- Definitional unfolding of `paleyFiveAddFinset`. -/
theorem paleyFiveAddFinset_def : paleyFiveAddFinset = ({1, 4} : Finset (ZMod 5)) := rfl

private lemma two_mul_add_one_sq_ne_five (z : ℤ) : (2 * z + 1) ^ 2 ≠ 5 := by
  intro h
  set a : ℕ := (2 * z + 1).natAbs
  have ha : a * a = 5 := by
    have hnat := congrArg Int.natAbs h
    simpa [a, sq, Int.natAbs_mul] using hnat
  have hle : a ≤ 2 := by nlinarith
  interval_cases a <;> simp at ha

/-- Paley `C_5` witness (`{1, 4} ⊆ ZMod 5`): `SimpleGraph.circulantGraph {1, 4}` is a non-trivial
strongly regular circulant graph with parameters `(5, 2, 0, 1)` (`μ = 1 < 2 = k`), non-square
discriminant (`pdsDiscriminant 2 0 1 = 5`), non-integer eigenvalues `srgEigPos 2 0 1` and
`srgEigNeg 2 0 1`, and is therefore not a Neumaier graph. -/
theorem witness_circulant_paley_five :
    let Γ := SimpleGraph.circulantGraph (paleyFiveAddFinset : Set (ZMod 5))
    Γ.IsSRGWith 5 2 0 1 ∧ 1 < 2 ∧ ¬ IsSquare (Finset.pdsDiscriminant 2 0 1) ∧
      (∀ z : ℤ, srgEigPos 2 0 1 ≠ (z : ℝ)) ∧ (∀ z : ℤ, srgEigNeg 2 0 1 ≠ (z : ℝ)) ∧
      ¬ IsNeumaier Γ := by
  let Γ := SimpleGraph.circulantGraph (paleyFiveAddFinset : Set (ZMod 5))
  have hSRG : Γ.IsSRGWith 5 2 0 1 :=
    isSRGWith_circulantGraph_of_isRegularPDS Finset.isRegularPDS_paleyFive
  have hnsq : ¬ IsSquare (Finset.pdsDiscriminant 2 0 1) := fun hsq ↦
    Finset.not_isTypeIIPDS_paleyFive ⟨Finset.isRegularPDS_paleyFive, hsq⟩
  have hΔ : srgDiscriminant 2 0 1 = 5 := by
    rw [srgDiscriminant_def]
    norm_num
  have hpos_ne : ∀ z : ℤ, srgEigPos 2 0 1 ≠ (z : ℝ) := fun z hz ↦ by
    rw [srgEigPos_def, hΔ] at hz
    have hsqrt : Real.sqrt 5 = 2 * (z : ℝ) + 1 := by linarith
    have hsqR : ((2 * z + 1 : ℤ) : ℝ) ^ 2 = (5 : ℝ) := by
      calc ((2 * z + 1 : ℤ) : ℝ) ^ 2
          = (Real.sqrt 5) ^ 2 := by push_cast; rw [hsqrt]
        _ = 5 := Real.sq_sqrt (by norm_num)
    exact two_mul_add_one_sq_ne_five z (by exact_mod_cast hsqR)
  have hneg_ne : ∀ z : ℤ, srgEigNeg 2 0 1 ≠ (z : ℝ) := fun z hz ↦ by
    rw [srgEigNeg_def, hΔ] at hz
    have hsqrt : Real.sqrt 5 = -(2 * (z : ℝ) + 1) := by linarith
    have hsqR : ((2 * z + 1 : ℤ) : ℝ) ^ 2 = (5 : ℝ) := by
      calc ((2 * z + 1 : ℤ) : ℝ) ^ 2
          = (-(2 * (z : ℝ) + 1)) ^ 2 := by push_cast; ring
        _ = (Real.sqrt 5) ^ 2 := by rw [hsqrt]
        _ = 5 := Real.sq_sqrt (by norm_num)
    exact two_mul_add_one_sq_ne_five z (by exact_mod_cast hsqR)
  have hnotN : ¬ IsNeumaier Γ :=
    not_isNeumaier_of_circulant_isSRGWith_lt (paleyFiveAddFinset : Set (ZMod 5)) hSRG (by decide)
  exact ⟨hSRG, by decide, hnsq, hpos_ne, hneg_ne, hnotN⟩

end Witnesses

end Papers.arxiv_2308_11572
