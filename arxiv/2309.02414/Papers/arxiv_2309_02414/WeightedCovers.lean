module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Wei, "Cohen-Macaulay weighted chordal
   graphs", arXiv:2309.02414, https://arxiv.org/abs/2309.02414. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02414.Defs
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import PaperLib.RingTheory.CohenMacaulay.Unmixed.Defs
public import PaperLib.RingTheory.CohenMacaulay.Equidimensional
public import PaperLib.RingTheory.StanleyReisner.ShellableCM
public import TauCeti.RingTheory.CohenMacaulay.Basic

import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.Basic
import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.KrullDimension
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Connected.Clopen
import TauCeti.RingTheory.SerreCondition.Basic

/-!
# Weighted Vertex Covers, Primary Decomposition, and Unmixedness

This module establishes the foundational weighted-vertex-cover results of Paulsen–Sather-Wagstaff
used in Shuai Wei, *Cohen-Macaulay Weighted Chordal Graphs* (`arXiv:2309.02414`), together with the
implication `(b) ⇒ (c)` of Theorem 3.1:

- `exists_minimal_weightedVertexCover_le` (Paulsen–Sather-Wagstaff, Prop. 1.12): every weighted
  vertex cover dominates a minimal weighted vertex cover.
- `isUnmixedGraph_of_isUnmixed` (Paulsen–Sather-Wagstaff, Prop. 1.14): every unmixed weighted graph
  has an unmixed underlying simple graph.
- `exists_not_isFreeVertex_of_subset_minimal_cover` (Paulsen–Sather-Wagstaff, Prop. 4.6): if a
  nonempty maximal clique is contained in a minimal weighted vertex cover, it contains a nonfree
  vertex.
- `WeightedVertexCover.coverIdeal`, `weightedEdgeIdeal_eq_iInf_minimal_coverIdeal`
  (Paulsen–Sather-Wagstaff, Thm. 3.5), and `associatedPrimes_weightedEdgeIdeal` (Prop. 3.13):
  irreducible pure-power decomposition and associated primes of `I(G_λ)`.
- `isUnmixed_of_isCohenMacaulayOver` (Theorem 3.1 `(b) ⇒ (c)`): every Cohen–Macaulay weighted
  graph over a field `K` is unmixed.
-/

namespace Papers.arxiv_2309_02414

public section

open MvPolynomial

/-! ### 1. Existence of minimal weighted vertex covers (Paulsen–Sather-Wagstaff Prop. 1.12) -/

section MinimalCovers

private noncomputable def maxEdgeWeight {V : Type*} [Fintype V] (G : WeightedGraph V) : ℕ :=
  (Finset.univ ×ˢ Finset.univ).sup fun p : V × V ↦ G.weight p.1 p.2

private lemma weight_le_maxEdgeWeight {V : Type*} [Fintype V] (G : WeightedGraph V) (u v : V) :
    G.weight u v ≤ maxEdgeWeight G := by
  have hmem : (u, v) ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ u, Finset.mem_univ v⟩
  exact Finset.le_sup (f := fun p : V × V ↦ G.weight p.1 p.2) hmem

private noncomputable def trimCover {V : Type*} [Fintype V] {G : WeightedGraph V}
    (c : WeightedVertexCover G) : WeightedVertexCover G where
  verts := by
    classical
    exact c.verts.filter fun v ↦ c.delta v ≤ maxEdgeWeight G
  delta := c.delta
  delta_pos := by
    classical
    intro v hv
    exact c.delta_pos v (Finset.mem_filter.mp hv).1
  covers := by
    classical
    intro u v huv
    have hw : G.weight u v ≤ maxEdgeWeight G := weight_le_maxEdgeWeight G u v
    rcases c.covers huv with ⟨hu, hdu⟩ | ⟨hv, hdv⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨hu, hdu.trans hw⟩, hdu⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨hv, hdv.trans hw⟩, hdv⟩

private lemma trimCover_le {V : Type*} [Fintype V] {G : WeightedGraph V}
    (c : WeightedVertexCover G) : (trimCover c).Le c := by
  classical
  rw [WeightedVertexCover.le_def]
  refine ⟨?_, fun _ _ ↦ Nat.le_refl _⟩
  intro v hv
  exact (Finset.mem_filter.mp hv).1

private lemma trimCover_delta_le {V : Type*} [Fintype V] {G : WeightedGraph V}
    (c : WeightedVertexCover G) :
    ∀ v ∈ (trimCover c).verts, (trimCover c).delta v ≤ maxEdgeWeight G := by
  classical
  intro v hv
  exact (Finset.mem_filter.mp hv).2

private lemma minimal_delta_le_maxEdgeWeight {V : Type*} [Fintype V] {G : WeightedGraph V}
    {c : WeightedVertexCover G} (hc : c.IsMinimal) :
    ∀ v ∈ c.verts, c.delta v ≤ maxEdgeWeight G := by
  have heq : (trimCover c).Equiv c :=
    (WeightedVertexCover.isMinimal_def c).mp hc (trimCover c) (trimCover_le c)
  obtain ⟨hveq, hdeq⟩ := (WeightedVertexCover.equiv_def _ _).mp heq
  intro v hv
  have hv' : v ∈ (trimCover c).verts := hveq.symm ▸ hv
  have hd : (trimCover c).delta v = c.delta v := hdeq v hv'
  exact hd ▸ trimCover_delta_le c v hv'

private noncomputable def coverMeasure {V : Type*} [Fintype V] {G : WeightedGraph V}
    (c : WeightedVertexCover G) : ℕ :=
  c.verts.card + ∑ v ∈ c.verts, (maxEdgeWeight G - c.delta v)

private lemma coverMeasure_lt_of_lt {V : Type*} [Fintype V] {G : WeightedGraph V}
    {c₁ c₂ : WeightedVertexCover G}
    (hbd₁ : ∀ v ∈ c₁.verts, c₁.delta v ≤ maxEdgeWeight G)
    (hlt : c₁.Lt c₂) :
    coverMeasure c₁ < coverMeasure c₂ := by
  obtain ⟨hle, hne_eq⟩ := (WeightedVertexCover.lt_def _ _).mp hlt
  obtain ⟨hsub, hdle⟩ := (WeightedVertexCover.le_def _ _).mp hle
  have hsum_le₁ :
      ∑ v ∈ c₁.verts, (maxEdgeWeight G - c₁.delta v) ≤
        ∑ v ∈ c₁.verts, (maxEdgeWeight G - c₂.delta v) :=
    Finset.sum_le_sum fun v hv ↦ Nat.sub_le_sub_left (hdle v hv) _
  have hsum_le₂ :
      ∑ v ∈ c₁.verts, (maxEdgeWeight G - c₂.delta v) ≤
        ∑ v ∈ c₂.verts, (maxEdgeWeight G - c₂.delta v) :=
    Finset.sum_le_sum_of_subset hsub
  by_cases hveq : c₁.verts = c₂.verts
  · have hne : ∃ v ∈ c₁.verts, c₁.delta v ≠ c₂.delta v := by
      by_contra hall
      push Not at hall
      exact hne_eq ((WeightedVertexCover.equiv_def _ _).mpr ⟨hveq, hall⟩)
    obtain ⟨v₀, hv₀, hv₀ne⟩ := hne
    have hlt_v₀ : maxEdgeWeight G - c₁.delta v₀ < maxEdgeWeight G - c₂.delta v₀ := by
      have h1 := hdle v₀ hv₀
      have h2 := hbd₁ v₀ hv₀
      omega
    have hsum_lt :
        ∑ v ∈ c₁.verts, (maxEdgeWeight G - c₁.delta v) <
          ∑ v ∈ c₁.verts, (maxEdgeWeight G - c₂.delta v) :=
      Finset.sum_lt_sum (fun v hv ↦ Nat.sub_le_sub_left (hdle v hv) _) ⟨v₀, hv₀, hlt_v₀⟩
    unfold coverMeasure
    rw [← hveq]
    omega
  · have hssub : c₁.verts ⊂ c₂.verts := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hveq⟩
    have hcard_lt : c₁.verts.card < c₂.verts.card := Finset.card_lt_card hssub
    unfold coverMeasure
    omega

private lemma trimCover_lt_of_lt {V : Type*} [Fintype V] {G : WeightedGraph V}
    {c₁ c : WeightedVertexCover G} (hc₁ : c₁.Lt c) :
    (trimCover c₁).Lt c := by
  obtain ⟨hle, hne⟩ := (WeightedVertexCover.lt_def _ _).mp hc₁
  have htrim_le := trimCover_le c₁
  rw [WeightedVertexCover.lt_def]
  refine ⟨WeightedVertexCover.le_trans htrim_le hle, fun heq ↦ hne ?_⟩
  obtain ⟨hveq, hdeq⟩ := (WeightedVertexCover.equiv_def _ _).mp heq
  have hsub₁ := ((WeightedVertexCover.le_def _ _).mp hle).1
  have hsub_trim := ((WeightedVertexCover.le_def _ _).mp htrim_le).1
  have hv_eq : c₁.verts = c.verts :=
    Finset.Subset.antisymm hsub₁ (hveq.symm.trans_subset hsub_trim)
  rw [WeightedVertexCover.equiv_def]
  refine ⟨hv_eq, fun v hv ↦ ?_⟩
  have hv' : v ∈ (trimCover c₁).verts := hveq.symm ▸ (hv_eq ▸ hv)
  exact hdeq v hv'

private lemma exists_minimal_of_bounded {V : Type*} [Fintype V] {G : WeightedGraph V} :
    ∀ n : ℕ, ∀ c : WeightedVertexCover G,
      (∀ v ∈ c.verts, c.delta v ≤ maxEdgeWeight G) →
      coverMeasure c ≤ n →
      ∃ c' : WeightedVertexCover G, c'.IsMinimal ∧ c'.Le c := by
  intro n
  induction n with
  | zero =>
    intro c hbd hmeas
    by_cases hmin : c.IsMinimal
    · exact ⟨c, hmin, c.le_refl⟩
    · rw [WeightedVertexCover.isMinimal_iff_not_exists_lt] at hmin
      push Not at hmin
      obtain ⟨c₁, hc₁⟩ := hmin
      have htrim_lt := trimCover_lt_of_lt hc₁
      have hlt := coverMeasure_lt_of_lt (trimCover_delta_le c₁) htrim_lt
      omega
  | succ n ih =>
    intro c hbd hmeas
    by_cases hmin : c.IsMinimal
    · exact ⟨c, hmin, c.le_refl⟩
    · rw [WeightedVertexCover.isMinimal_iff_not_exists_lt] at hmin
      push Not at hmin
      obtain ⟨c₁, hc₁⟩ := hmin
      have htrim_lt := trimCover_lt_of_lt hc₁
      have hlt := coverMeasure_lt_of_lt (trimCover_delta_le c₁) htrim_lt
      obtain ⟨c', hc'min, hc'le⟩ := ih (trimCover c₁) (trimCover_delta_le c₁) (by omega)
      have htrim_le : (trimCover c₁).Le c := ((WeightedVertexCover.lt_def _ _).mp htrim_lt).1
      exact ⟨c', hc'min, WeightedVertexCover.le_trans hc'le htrim_le⟩

/-- **Paulsen–Sather-Wagstaff [Prop. 1.12]**: every weighted vertex cover of a finite weighted
graph dominates a minimal weighted vertex cover in the Paulsen–Sather-Wagstaff partial order. -/
theorem exists_minimal_weightedVertexCover_le {V : Type*} [Finite V] {G : WeightedGraph V}
    (c : WeightedVertexCover G) :
    ∃ c' : WeightedVertexCover G, c'.IsMinimal ∧ c'.Le c := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨c', hc'min, hc'le⟩ :=
    exists_minimal_of_bounded (coverMeasure (trimCover c)) (trimCover c)
      (trimCover_delta_le c) (Nat.le_refl _)
  exact ⟨c', hc'min, WeightedVertexCover.le_trans hc'le (trimCover_le c)⟩

/-- If a weighted vertex cover `c` dominates no cover with strictly smaller support, then `c`
dominates a minimal weighted vertex cover with the same support `c.verts`. -/
theorem exists_minimal_weightedVertexCover_of_card_minimal {V : Type*} [Finite V]
    {G : WeightedGraph V} (c : WeightedVertexCover G)
    (hmin : ∀ c' : WeightedVertexCover G, c'.Le c → ¬ c'.verts.card < c.verts.card) :
    ∃ c' : WeightedVertexCover G, c'.IsMinimal ∧ c'.Le c ∧ c'.verts = c.verts := by
  obtain ⟨c', hc'min, hc'le⟩ := exists_minimal_weightedVertexCover_le c
  have hsub : c'.verts ⊆ c.verts := ((WeightedVertexCover.le_def _ _).mp hc'le).1
  have hcard : c.verts.card ≤ c'.verts.card := Nat.le_of_not_lt (hmin c' hc'le)
  exact ⟨c', hc'min, hc'le, Finset.eq_of_subset_of_card_le hsub hcard⟩

end MinimalCovers

/-! ### 2. Unmixedness of the underlying graph (Paulsen–Sather-Wagstaff Prop. 1.14) -/

/-- **Paulsen–Sather-Wagstaff [Prop. 1.14]**: if a finite weighted graph `G` is unmixed, then its
underlying simple graph `G.graph` is unmixed. -/
theorem isUnmixedGraph_of_isUnmixed {V : Type*} [Finite V] {G : WeightedGraph V}
    (hG : G.IsUnmixed) : IsUnmixedGraph G.graph := by
  rw [isUnmixedGraph_def]
  intro C₁ C₂ hC₁ hC₂
  have mkMin (C : Finset V)
      (hC : Minimal (fun S : Finset V ↦ G.graph.IsVertexCover (S : Set V)) C) :
      ∃ c : WeightedVertexCover G, c.IsMinimal ∧ c.verts = C := by
    let c₀ : WeightedVertexCover G :=
      { verts := C
        delta := fun _ ↦ 1
        delta_pos := fun _ _ ↦ Nat.one_pos
        covers := fun u v huv ↦ by
          rcases hC.1 huv with hu | hv
          · exact Or.inl ⟨hu, G.weight_pos huv⟩
          · exact Or.inr ⟨hv, G.weight_pos huv⟩ }
    obtain ⟨c, hcmin, hcle⟩ := exists_minimal_weightedVertexCover_le c₀
    have hsub : c.verts ⊆ C := ((WeightedVertexCover.le_def _ _).mp hcle).1
    have hCsub : C ⊆ c.verts := hC.2 c.isVertexCover_verts hsub
    exact ⟨c, hcmin, Finset.Subset.antisymm hsub hCsub⟩
  obtain ⟨c₁, hc₁min, hc₁v⟩ := mkMin C₁ hC₁
  obtain ⟨c₂, hc₂min, hc₂v⟩ := mkMin C₂ hC₂
  rw [← hc₁v, ← hc₂v]
  exact (WeightedGraph.isUnmixed_def G).mp hG c₁ c₂ hc₁min hc₂min

/-! ### 3. Maximal cliques inside minimal covers (Paulsen–Sather-Wagstaff Prop. 4.6) -/

/-- **Paulsen–Sather-Wagstaff [Prop. 4.6]**: if a nonempty maximal clique `F` of `G.graph` is
contained in the support of a minimal weighted vertex cover `c`, then `F` contains at least one
nonfree vertex of `G.graph`. -/
theorem exists_not_isFreeVertex_of_subset_minimal_cover {V : Type*} [Finite V]
    {G : WeightedGraph V} {F : Finset V} (hF : Maximal G.graph.IsClique (F : Set V))
    (hFne : F.Nonempty) {c : WeightedVertexCover G} (hc : c.IsMinimal) (hFc : F ⊆ c.verts) :
    ∃ v ∈ F, ¬ IsFreeVertex G.graph v := by
  classical
  by_contra hall
  push Not at hall
  obtain ⟨v, hvF, hvmax⟩ := Finset.exists_max_image F c.delta hFne
  let c' : WeightedVertexCover G :=
    { verts := c.verts.erase v
      delta := c.delta
      delta_pos := fun x hx ↦ c.delta_pos x (Finset.mem_of_mem_erase hx)
      covers := fun x y hxy ↦ by
        by_cases hxv : x = v
        · subst hxv
          have hyne : y ≠ x := hxy.ne.symm
          have hyF : y ∈ F := adj_mem_of_isFreeVertex hF hvF (hall x hvF) hxy
          have hy_mem : y ∈ c.verts.erase x := Finset.mem_erase.mpr ⟨hyne, hFc hyF⟩
          have hyd : c.delta y ≤ c.delta x := hvmax y hyF
          rcases c.covers hxy with ⟨_, hdx⟩ | ⟨_, hdy⟩
          · exact Or.inr ⟨hy_mem, hyd.trans hdx⟩
          · exact Or.inr ⟨hy_mem, hdy⟩
        · by_cases hyv : y = v
          · subst hyv
            have hxne : x ≠ y := hxy.ne
            have hxF : x ∈ F := adj_mem_of_isFreeVertex hF hvF (hall y hvF) hxy.symm
            have hx_mem : x ∈ c.verts.erase y := Finset.mem_erase.mpr ⟨hxne, hFc hxF⟩
            have hxd : c.delta x ≤ c.delta y := hvmax x hxF
            rcases c.covers hxy with ⟨_, hdx⟩ | ⟨_, hdy⟩
            · exact Or.inl ⟨hx_mem, hdx⟩
            · exact Or.inl ⟨hx_mem, hxd.trans hdy⟩
          · rcases c.covers hxy with ⟨hx, hdx⟩ | ⟨hy, hdy⟩
            · exact Or.inl ⟨Finset.mem_erase.mpr ⟨hxv, hx⟩, hdx⟩
            · exact Or.inr ⟨Finset.mem_erase.mpr ⟨hyv, hy⟩, hdy⟩ }
  have hle : c'.Le c :=
    (WeightedVertexCover.le_def _ _).mpr ⟨Finset.erase_subset v c.verts, fun _ _ ↦ Nat.le_refl _⟩
  have heq : c'.Equiv c := (WeightedVertexCover.isMinimal_def c).mp hc c' hle
  have hveq : c'.verts = c.verts := ((WeightedVertexCover.equiv_def _ _).mp heq).1
  have hv_mem : v ∈ c.verts.erase v := by
    change v ∈ c'.verts
    rw [hveq]
    exact hFc hvF
  exact (Finset.notMem_erase v c.verts) hv_mem

/-- Contrapositive of Paulsen–Sather-Wagstaff Prop. 4.6: if every vertex of a nonempty maximal
clique `F` is free, then `F` cannot be contained in any minimal weighted vertex cover. -/
theorem not_subset_minimal_cover_of_forall_isFreeVertex {V : Type*} [Finite V]
    {G : WeightedGraph V} {F : Finset V} (hF : Maximal G.graph.IsClique (F : Set V))
    (hFne : F.Nonempty) (hfree : ∀ v ∈ F, IsFreeVertex G.graph v)
    {c : WeightedVertexCover G} (hc : c.IsMinimal) : ¬ F ⊆ c.verts := by
  intro hFc
  obtain ⟨v, hvF, hvn⟩ := exists_not_isFreeVertex_of_subset_minimal_cover hF hFne hc hFc
  exact hvn (hfree v hvF)

/-! ### 4. Cover ideals, irreducible decomposition (Thm. 3.5), and associated primes (Prop. 3.13) -/

namespace WeightedVertexCover

variable {V : Type*} {G : WeightedGraph V}

/-- The pure-power monomial ideal `(X_v^{δ(v)} | v ∈ c.verts)` associated to a weighted vertex
cover `c` (Paulsen–Sather-Wagstaff Def. 3.3). -/
noncomputable def coverIdeal [DecidableEq V] (c : WeightedVertexCover G) (K : Type*) [CommRing K] :
    Ideal (MvPolynomial V K) :=
  MvPolynomial.purePowerIdeal K c.toFinsupp

/-- Definitional unfolding of `WeightedVertexCover.coverIdeal`. -/
theorem coverIdeal_def [DecidableEq V] (c : WeightedVertexCover G) (K : Type*) [CommRing K] :
    c.coverIdeal K = MvPolynomial.purePowerIdeal K c.toFinsupp := by
  rfl

/-- Every weighted vertex cover ideal is a monomial ideal. -/
theorem isMonomialIdeal_coverIdeal [DecidableEq V] (c : WeightedVertexCover G)
    (K : Type*) [CommRing K] :
    MvPolynomial.IsMonomialIdeal (c.coverIdeal K) :=
  MvPolynomial.isMonomialIdeal_purePowerIdeal K c.toFinsupp

/-- Monic monomial membership in `c.coverIdeal K`. -/
theorem monomial_one_mem_coverIdeal_iff [DecidableEq V] (c : WeightedVertexCover G)
    {K : Type*} [CommRing K] [Nontrivial K] {m : V →₀ ℕ} :
    MvPolynomial.monomial m (1 : K) ∈ c.coverIdeal K ↔ ∃ v ∈ c.verts, c.delta v ≤ m v := by
  rw [coverIdeal_def, MvPolynomial.monomial_one_mem_purePowerIdeal_iff, c.support_toFinsupp]
  refine exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
  simp [c.toFinsupp_apply, hv]

/-- Over a reduced ring `K`, the radical of `c.coverIdeal K` is the coordinate prime ideal of
`c.verts`. -/
theorem radical_coverIdeal [DecidableEq V] (c : WeightedVertexCover G)
    (K : Type*) [CommRing K] [IsReduced K] :
    (c.coverIdeal K).radical = MvPolynomial.coordVarIdeal K (c.verts : Set V) := by
  rw [coverIdeal_def, MvPolynomial.radical_purePowerIdeal, c.support_toFinsupp]

/-- Over an integral domain `K`, `c.coverIdeal K` is `(coordVarIdeal K c.verts)`-primary. -/
theorem isPPrimary_coverIdeal [DecidableEq V] (c : WeightedVertexCover G)
    (K : Type*) [CommRing K] [IsDomain K] :
    (c.coverIdeal K).IsPPrimary (MvPolynomial.coordVarIdeal K (c.verts : Set V)) := by
  rw [coverIdeal_def, ← c.support_toFinsupp]
  exact MvPolynomial.isPPrimary_purePowerIdeal K c.toFinsupp

end WeightedVertexCover

section MonomialDecomposition

private lemma weightedEdgeIdeal_eq_span_monomial {V : Type*} (G : WeightedGraph V)
    (K : Type*) [CommRing K] :
    G.weightedEdgeIdeal K =
      Ideal.span
        ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
          {α : V →₀ ℕ |
            ∃ u v : V, G.graph.Adj u v ∧
              α = Finsupp.single u (G.weight u v) + Finsupp.single v (G.weight u v)}) := by
  rw [WeightedGraph.weightedEdgeIdeal_def]
  congr 1
  ext f
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨Finsupp.single u (G.weight u v) + Finsupp.single v (G.weight u v),
      ⟨u, v, huv, rfl⟩, ?_⟩
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  · rintro ⟨α, ⟨u, v, huv, rfl⟩, rfl⟩
    refine ⟨u, v, huv, ?_⟩
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]

/-- The weighted edge ideal `G.weightedEdgeIdeal K` is a monomial ideal. -/
theorem WeightedGraph.isMonomialIdeal_weightedEdgeIdeal {V : Type*} (G : WeightedGraph V)
    (K : Type*) [CommRing K] :
    MvPolynomial.IsMonomialIdeal (G.weightedEdgeIdeal K) := by
  rw [weightedEdgeIdeal_eq_span_monomial]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- Monic monomial membership criterion for `G.weightedEdgeIdeal K`. -/
theorem WeightedGraph.monomial_one_mem_weightedEdgeIdeal_iff {V : Type*} (G : WeightedGraph V)
    {K : Type*} [CommRing K] [Nontrivial K] {m : V →₀ ℕ} :
    MvPolynomial.monomial m (1 : K) ∈ G.weightedEdgeIdeal K ↔
      ∃ u v : V, G.graph.Adj u v ∧ G.weight u v ≤ m u ∧ G.weight u v ≤ m v := by
  classical
  rw [weightedEdgeIdeal_eq_span_monomial, MvPolynomial.mem_ideal_span_monomial_image]
  have hsupp : (MvPolynomial.monomial m (1 : K)).support = {m} := by
    rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
  rw [hsupp]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨α, ⟨u, v, huv, rfl⟩, hle⟩
    refine ⟨u, v, huv, ?_, ?_⟩
    · have hu := hle u
      simpa [Finsupp.single_apply, huv.ne.symm] using hu
    · have hv := hle v
      simpa [Finsupp.single_apply, huv.ne] using hv
  · rintro ⟨u, v, huv, hmu, hmv⟩
    refine ⟨Finsupp.single u (G.weight u v) + Finsupp.single v (G.weight u v),
      ⟨u, v, huv, rfl⟩, fun x ↦ ?_⟩
    by_cases hxu : x = u
    · subst hxu
      simpa [Finsupp.single_apply, huv.ne.symm] using hmu
    · by_cases hxv : x = v
      · subst hxv
        simpa [Finsupp.single_apply, huv.ne] using hmv
      · simp [Ne.symm hxu, Ne.symm hxv]

/-- **Paulsen–Sather-Wagstaff [Thm. 3.5]**: the weighted edge ideal `I(G_λ)` equals the
intersection of the pure-power cover ideals `c.coverIdeal K` over all minimal weighted vertex
covers `c` of `G`. -/
theorem weightedEdgeIdeal_eq_iInf_minimal_coverIdeal {V : Type*} [Finite V] [DecidableEq V]
    {G : WeightedGraph V} (K : Type*) [CommRing K] [Nontrivial K] :
    G.weightedEdgeIdeal K =
      ⨅ (c : {c : WeightedVertexCover G // c.IsMinimal}), c.1.coverIdeal K := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hI : MvPolynomial.IsMonomialIdeal (G.weightedEdgeIdeal K) :=
    G.isMonomialIdeal_weightedEdgeIdeal K
  have hJ : MvPolynomial.IsMonomialIdeal
      (⨅ (c : {c : WeightedVertexCover G // c.IsMinimal}), c.1.coverIdeal K) :=
    MvPolynomial.isMonomialIdeal_iInf fun c ↦ c.1.isMonomialIdeal_coverIdeal K
  rw [hI.ext_iff hJ]
  intro m
  rw [G.monomial_one_mem_weightedEdgeIdeal_iff, Ideal.mem_iInf]
  constructor
  · rintro ⟨u, v, huv, hmu, hmv⟩ ⟨c, _⟩
    rw [c.monomial_one_mem_coverIdeal_iff]
    rcases c.covers huv with ⟨hu, hdu⟩ | ⟨hv, hdv⟩
    · exact ⟨u, hu, hdu.trans hmu⟩
    · exact ⟨v, hv, hdv.trans hmv⟩
  · intro hall
    by_contra hnot
    push Not at hnot
    let c₀ : WeightedVertexCover G :=
      { verts := Finset.univ.filter fun v ↦ ∃ u : V, G.graph.Adj v u ∧ m v < G.weight v u
        delta := fun v ↦ m v + 1
        delta_pos := fun _ _ ↦ Nat.succ_pos _
        covers := fun u v huv ↦ by
          by_cases hmu : G.weight u v ≤ m u
          · have hmv : m v < G.weight u v := hnot u v huv hmu
            have hmv' : m v < G.weight v u := G.weight_symm u v ▸ hmv
            exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, u, huv.symm, hmv'⟩, hmv⟩
          · have hmu' : m u < G.weight u v := Nat.lt_of_not_le hmu
            exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, v, huv, hmu'⟩, hmu'⟩ }
    obtain ⟨c', hc'min, hc'le⟩ := exists_minimal_weightedVertexCover_le c₀
    have hmem := (c'.monomial_one_mem_coverIdeal_iff).mp (hall ⟨c', hc'min⟩)
    obtain ⟨v, hv, hdv⟩ := hmem
    have hle_v : m v + 1 ≤ c'.delta v := ((WeightedVertexCover.le_def _ _).mp hc'le).2 v hv
    omega

/-- **Paulsen–Sather-Wagstaff [Prop. 3.13]**: the associated primes of `K[V] / I(G_λ)` are
precisely the coordinate prime ideals `coordVarIdeal K c.verts` corresponding to minimal weighted
vertex covers `c` of `G`. -/
theorem associatedPrimes_weightedEdgeIdeal {V : Type*} [Finite V] {G : WeightedGraph V}
    (K : Type*) [CommRing K] [IsDomain K] {p : Ideal (MvPolynomial V K)} :
    p ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ G.weightedEdgeIdeal K) ↔
      ∃ c : WeightedVertexCover G, c.IsMinimal ∧
        p = MvPolynomial.coordVarIdeal K (c.verts : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let M := maxEdgeWeight G
  let minExpSet : Set (V →₀ ℕ) :=
    {a : V →₀ ℕ | ∃ c : WeightedVertexCover G, c.IsMinimal ∧ c.toFinsupp = a}
  have hminExpFin : minExpSet.Finite := by
    let g : (V → Fin (M + 1)) → (V →₀ ℕ) :=
      fun f ↦ Finsupp.equivFunOnFinite.symm fun v ↦ (f v : ℕ)
    refine (Set.finite_range g).subset fun a ⟨c, hcmin, hca⟩ ↦ ?_
    refine ⟨fun v ↦ ⟨a v, ?_⟩, ?_⟩
    · rw [← hca, c.toFinsupp_apply]
      split_ifs with hv
      · exact Nat.lt_succ_of_le (minimal_delta_le_maxEdgeWeight hcmin v hv)
      · exact Nat.succ_pos M
    · ext v
      simp [g]
  let minExpFin : Finset (V →₀ ℕ) := hminExpFin.toFinset
  have hmem_minExpFin (a : V →₀ ℕ) :
      a ∈ minExpFin ↔ ∃ c : WeightedVertexCover G, c.IsMinimal ∧ c.toFinsupp = a :=
    Set.Finite.mem_toFinset hminExpFin
  let minSupp : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V ↦
      ∃ c : WeightedVertexCover G, c.IsMinimal ∧ c.verts = S
  have hmem_minSupp (S : Finset V) :
      S ∈ minSupp ↔ ∃ c : WeightedVertexCover G, c.IsMinimal ∧ c.verts = S := by
    simp [minSupp]
  let expFor (S : Finset V) : Finset (V →₀ ℕ) := minExpFin.filter fun a ↦ a.support = S
  let compIdeal (S : Finset V) : Ideal (MvPolynomial V K) :=
    (expFor S).inf (MvPolynomial.purePowerIdeal K)
  have hcomp_pPrimary {S : Finset V} (hS : S ∈ minSupp) :
      (compIdeal S).IsPPrimary (MvPolynomial.coordVarIdeal K (S : Set V)) := by
    obtain ⟨c, hcmin, hcv⟩ := (hmem_minSupp S).mp hS
    have hne : (expFor S).Nonempty := by
      refine ⟨c.toFinsupp, Finset.mem_filter.mpr ⟨(hmem_minExpFin _).mpr ⟨c, hcmin, rfl⟩, ?_⟩⟩
      rw [c.support_toFinsupp, hcv]
    refine Ideal.isPPrimary_finsetInf hne fun a ha ↦ ?_
    have hsupp : a.support = S := (Finset.mem_filter.mp ha).2
    rw [← hsupp]
    exact MvPolynomial.isPPrimary_purePowerIdeal K a
  let t : Finset (Ideal (MvPolynomial V K)) := minSupp.image compIdeal
  have ht_decomp : (G.weightedEdgeIdeal K).IsMinimalPrimaryDecomposition t := by
    rw [Ideal.isMinimalPrimaryDecomposition_iff_ideal]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [weightedEdgeIdeal_eq_iInf_minimal_coverIdeal K]
      refine le_antisymm ?_ ?_
      · refine le_iInf fun ⟨c, hcmin⟩ ↦ ?_
        have hSc : c.verts ∈ minSupp := (hmem_minSupp _).mpr ⟨c, hcmin, rfl⟩
        have hQmem : compIdeal c.verts ∈ t := Finset.mem_image_of_mem compIdeal hSc
        have hamem : c.toFinsupp ∈ expFor c.verts :=
          Finset.mem_filter.mpr ⟨(hmem_minExpFin _).mpr ⟨c, hcmin, rfl⟩, c.support_toFinsupp⟩
        exact (Finset.inf_le (f := id) hQmem).trans
          (Finset.inf_le (f := MvPolynomial.purePowerIdeal K) hamem)
      · refine Finset.le_inf fun Q hQ ↦ ?_
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hQ
        refine Finset.le_inf fun a ha ↦ ?_
        obtain ⟨c, hcmin, hca⟩ := (hmem_minExpFin a).mp (Finset.mem_filter.mp ha).1
        rw [← hca]
        exact iInf_le (fun x : {c : WeightedVertexCover G // c.IsMinimal} ↦ x.1.coverIdeal K)
          ⟨c, hcmin⟩
    · intro Q hQ
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hQ
      exact (hcomp_pPrimary hS).isPrimary
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hQ₁
      obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hQ₂
      have hSne : S₁ ≠ S₂ := fun h ↦ hne (congrArg compIdeal h)
      change (compIdeal S₁).radical ≠ (compIdeal S₂).radical
      rw [(hcomp_pPrimary hS₁).radical_eq, (hcomp_pPrimary hS₂).radical_eq]
      intro hrad
      have hset : (S₁ : Set V) = (S₂ : Set V) :=
        (PaperLib.MvPolynomial.coordVarIdeal_inj K).mp hrad
      exact hSne (Finset.coe_inj.mp hset)
    · intro Q hQ hle
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hQ
      obtain ⟨c, hcmin, hcv⟩ := (hmem_minSupp S).mp hS
      let m : V →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun v ↦ if v ∈ S then c.delta v - 1 else M + 1
      have hm_apply (v : V) : m v = if v ∈ S then c.delta v - 1 else M + 1 := by
        simp [m]
      have hm_not : MvPolynomial.monomial m (1 : K) ∉ compIdeal S := by
        intro hmem
        have hamem : c.toFinsupp ∈ expFor S :=
          Finset.mem_filter.mpr
            ⟨(hmem_minExpFin _).mpr ⟨c, hcmin, rfl⟩, by rw [c.support_toFinsupp, hcv]⟩
        have hmem_c : MvPolynomial.monomial m (1 : K) ∈ c.coverIdeal K :=
          Finset.inf_le (f := MvPolynomial.purePowerIdeal K) hamem hmem
        obtain ⟨v, hv, hdv⟩ := (c.monomial_one_mem_coverIdeal_iff).mp hmem_c
        have hvS : v ∈ S := hcv ▸ hv
        have hpos : 0 < c.delta v := c.delta_pos v hv
        rw [hm_apply, ite_eq_left hvS] at hdv
        omega
      have hm_in : MvPolynomial.monomial m (1 : K) ∈ (t.erase (compIdeal S)).inf id := by
        have hmem_finsetInf :
            ∀ (s : Finset (Ideal (MvPolynomial V K))),
              (∀ J ∈ s, MvPolynomial.monomial m (1 : K) ∈ J) →
              MvPolynomial.monomial m (1 : K) ∈ s.inf id := by
          intro s
          induction s using Finset.induction with
          | empty =>
            intro _
            simp
          | @insert J s hJs ih =>
            intro hall
            rw [Finset.inf_insert]
            exact ⟨hall J (Finset.mem_insert_self J s),
              ih fun J' hJ' ↦ hall J' (Finset.mem_insert_of_mem hJ')⟩
        refine hmem_finsetInf _ fun Q' hQ' ↦ ?_
        have hneQ : Q' ≠ compIdeal S := (Finset.mem_erase.mp hQ').1
        obtain ⟨S', hS', rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hQ').2
        have hSne : S' ≠ S := fun h ↦ hneQ (congrArg compIdeal h)
        have hmem_inf_exp :
            ∀ (s : Finset (V →₀ ℕ)),
              (∀ a ∈ s, MvPolynomial.monomial m (1 : K) ∈ MvPolynomial.purePowerIdeal K a) →
              MvPolynomial.monomial m (1 : K) ∈ s.inf (MvPolynomial.purePowerIdeal K) := by
          intro s
          induction s using Finset.induction with
          | empty =>
            intro _
            simp
          | @insert a s has ih =>
            intro hall
            rw [Finset.inf_insert]
            exact ⟨hall a (Finset.mem_insert_self a s),
              ih fun a' ha' ↦ hall a' (Finset.mem_insert_of_mem ha')⟩
        refine hmem_inf_exp (expFor S') fun a ha ↦ ?_
        obtain ⟨c', hc'min, hca'⟩ := (hmem_minExpFin a).mp (Finset.mem_filter.mp ha).1
        have hc'v : c'.verts = S' := by
          rw [← c'.support_toFinsupp, hca']
          exact (Finset.mem_filter.mp ha).2
        rw [← hca']
        change MvPolynomial.monomial m (1 : K) ∈ c'.coverIdeal K
        rw [c'.monomial_one_mem_coverIdeal_iff]
        by_cases hsub : S' ⊆ S
        · have hnotle : ¬ c'.Le c := by
            intro hcle
            have heq := (WeightedVertexCover.isMinimal_def c).mp hcmin c' hcle
            have hveq := ((WeightedVertexCover.equiv_def _ _).mp heq).1
            exact hSne (hc'v.symm.trans (hveq.trans hcv))
          have hnotd : ¬ ∀ v ∈ c'.verts, c.delta v ≤ c'.delta v := fun hd ↦
            hnotle ((WeightedVertexCover.le_def _ _).mpr ⟨by rw [hc'v, hcv]; exact hsub, hd⟩)
          push Not at hnotd
          obtain ⟨w, hw, hlt⟩ := hnotd
          refine ⟨w, hw, ?_⟩
          have hwS : w ∈ S := hsub (hc'v ▸ hw)
          rw [hm_apply, ite_eq_left hwS]
          omega
        · obtain ⟨w, hwS', hwS⟩ := Finset.not_subset.mp hsub
          have hwc' : w ∈ c'.verts := hc'v.symm ▸ hwS'
          refine ⟨w, hwc', ?_⟩
          rw [hm_apply, ite_eq_right hwS]
          have hbd := minimal_delta_le_maxEdgeWeight hc'min w hwc'
          omega
      exact hm_not (hle hm_in)
  have hassoc := Ideal.image_radical_eq_associatedPrimes_ideal ht_decomp
  rw [← Ideal.ideal_associatedPrimes_eq_quotient, ← hassoc]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨c, hcmin, hcv⟩ := (hmem_minSupp S).mp hS
    refine ⟨c, hcmin, ?_⟩
    rw [(hcomp_pPrimary hS).radical_eq, hcv]
  · rintro ⟨c, hcmin, rfl⟩
    have hSc : c.verts ∈ minSupp := (hmem_minSupp _).mpr ⟨c, hcmin, rfl⟩
    exact ⟨compIdeal c.verts, Finset.mem_image_of_mem compIdeal hSc,
      (hcomp_pPrimary hSc).radical_eq⟩

end MonomialDecomposition

/-! ### 5. Cohen–Macaulay implies unmixed (Theorem 3.1 `(b) ⇒ (c)`) -/

section CohenMacaulayUnmixed

private lemma weightedEdgeIdeal_le_coordVarIdeal_univ {V : Type*} (G : WeightedGraph V)
    (K : Type*) [CommRing K] :
    G.weightedEdgeIdeal K ≤ MvPolynomial.coordVarIdeal K (Set.univ : Set V) := by
  rw [WeightedGraph.weightedEdgeIdeal_def, Ideal.span_le]
  rintro _ ⟨u, v, huv, rfl⟩
  have hpos : 0 < G.weight u v := G.weight_pos huv
  have hXu : (MvPolynomial.X u : MvPolynomial V K) ∈
      MvPolynomial.coordVarIdeal K (Set.univ : Set V) := by
    rw [MvPolynomial.coordVarIdeal_def]
    exact Ideal.subset_span ⟨u, Set.mem_univ u, rfl⟩
  have hXupow : (MvPolynomial.X u : MvPolynomial V K) ^ G.weight u v ∈
      MvPolynomial.coordVarIdeal K (Set.univ : Set V) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk, pow_succ]
    exact Ideal.mul_mem_left _ _ hXu
  exact Ideal.mul_mem_right _ _ hXupow

private lemma comap_mem_minimalPrimes_of_mem_minimalPrimes_quotient {R : Type*} [CommRing R]
    {I : Ideal R} {q : Ideal (R ⧸ I)} (hq : q ∈ minimalPrimes (R ⧸ I)) :
    q.comap (Ideal.Quotient.mk I) ∈ I.minimalPrimes := by
  have : q.IsPrime := hq.1.1
  have hI_le : I ≤ q.comap (Ideal.Quotient.mk I) := by
    intro x hx
    change Ideal.Quotient.mk I x ∈ q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact q.zero_mem
  refine ⟨⟨Ideal.comap_isPrime (Ideal.Quotient.mk I) q, hI_le⟩, fun p ⟨hpPrime, hIp⟩ hple ↦ ?_⟩
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ p := by
    simpa [Ideal.mk_ker] using hIp
  have hq'Prime : (p.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hq'_le : p.map (Ideal.Quotient.mk I) ≤ q := by
    rw [Ideal.map_le_iff_le_comap]
    exact hple
  have hq_le : q ≤ p.map (Ideal.Quotient.mk I) := hq.2 ⟨hq'Prime, bot_le⟩ hq'_le
  intro x hx
  have hx' : Ideal.Quotient.mk I x ∈ p.map (Ideal.Quotient.mk I) := hq_le hx
  have hcomap_eq : (p.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = p :=
    (Ideal.comap_map_of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective p).trans
      (sup_eq_left.mpr hker)
  rw [← hcomap_eq]
  exact hx'

private lemma map_mem_associatedPrimes_self_of_mem_associatedPrimes_quotient
    {R : Type*} [CommRing R] {I p : Ideal R} (hp : p ∈ associatedPrimes R (R ⧸ I)) :
    I ≤ p ∧ p.map (Ideal.Quotient.mk I) ∈ associatedPrimes (R ⧸ I) (R ⧸ I) := by
  obtain ⟨hpPrime, x, hpx⟩ := hp
  have hI_le : I ≤ p := by
    intro r hr
    rw [hpx, Ideal.mem_radical_iff]
    refine ⟨1, ?_⟩
    rw [pow_one, Submodule.mem_colon_singleton, Submodule.mem_bot]
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    change r • Ideal.Quotient.mk I y = 0
    rw [Algebra.smul_def]
    change Ideal.Quotient.mk I r * Ideal.Quotient.mk I y = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ p := by
    simpa [Ideal.mk_ker] using hI_le
  have hQPrime : (p.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hcomap : (p.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = p :=
    (Ideal.comap_map_of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective p).trans
      (sup_eq_left.mpr hker)
  refine ⟨hI_le, hQPrime, x, ?_⟩
  ext q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hmem_map : Ideal.Quotient.mk I r ∈ p.map (Ideal.Quotient.mk I) ↔ r ∈ p := by
    change r ∈ (p.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) ↔ r ∈ p
    rw [hcomap]
  rw [hmem_map, hpx, Ideal.mem_radical_iff, Ideal.mem_radical_iff]
  refine exists_congr fun n ↦ ?_
  rw [Submodule.mem_colon_singleton, Submodule.mem_colon_singleton, Submodule.mem_bot,
    Submodule.mem_bot, ← map_pow]
  rfl

private lemma connectedSpace_primeSpectrum_quotient_weightedEdgeIdeal
    {V : Type*} [Finite V] {G : WeightedGraph V} (K : Type*) [Field K] :
    ConnectedSpace (PrimeSpectrum (MvPolynomial V K ⧸ G.weightedEdgeIdeal K)) := by
  classical
  let R := MvPolynomial V K
  let I := G.weightedEdgeIdeal K
  let A := R ⧸ I
  have : IsNoetherianRing R := MvPolynomial.isNoetherianRing
  have : (MvPolynomial.coordVarIdeal K (Set.univ : Set V)).IsPrime :=
    MvPolynomial.isPrime_coordVarIdeal K Set.univ
  have hI_le_max : I ≤ MvPolynomial.coordVarIdeal K (Set.univ : Set V) :=
    weightedEdgeIdeal_le_coordVarIdeal_univ G K
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ MvPolynomial.coordVarIdeal K (Set.univ : Set V) :=
    by simpa [Ideal.mk_ker] using hI_le_max
  have hmPrime :
      ((MvPolynomial.coordVarIdeal K (Set.univ : Set V)).map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  let mIdeal : Ideal A :=
    (MvPolynomial.coordVarIdeal K (Set.univ : Set V)).map (Ideal.Quotient.mk I)
  let x₀ : PrimeSpectrum A := ⟨mIdeal, hmPrime⟩
  have hmin_le : ∀ q ∈ minimalPrimes A, q ≤ mIdeal := by
    intro q hq
    have hcomap_min : q.comap (Ideal.Quotient.mk I) ∈ I.minimalPrimes :=
      comap_mem_minimalPrimes_of_mem_minimalPrimes_quotient hq
    have hcomap_assoc : q.comap (Ideal.Quotient.mk I) ∈ associatedPrimes R A := by
      have hsub := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R A
      rw [Ideal.annihilator_quotient] at hsub
      exact hsub hcomap_min
    obtain ⟨c, _, hceq⟩ := (associatedPrimes_weightedEdgeIdeal K).mp hcomap_assoc
    have hle_univ :
        q.comap (Ideal.Quotient.mk I) ≤ MvPolynomial.coordVarIdeal K (Set.univ : Set V) :=
      hceq ▸ MvPolynomial.coordVarIdeal_mono (R := K) (Set.subset_univ _)
    have hmap_comap : (q.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) = q :=
      Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q
    rw [← hmap_comap]
    exact Ideal.map_mono hle_univ
  have hclopen_univ : ∀ W : Set (PrimeSpectrum A), IsClopen W → x₀ ∈ W → W = Set.univ := by
    intro W hW hx₀
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨q, hqmin, hqle⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal A) ≤ x.asIdeal)
    let y : PrimeSpectrum A := ⟨q, hqmin.1.1⟩
    have hym : y ⤳ x₀ := (PrimeSpectrum.le_iff_specializes y x₀).mp (hmin_le q hqmin)
    have hyx : y ⤳ x := (PrimeSpectrum.le_iff_specializes y x).mp hqle
    have hyW : y ∈ W := (specializes_iff_forall_open.mp hym) W hW.isOpen hx₀
    exact (specializes_iff_forall_closed.mp hyx) W hW.isClosed hyW
  rw [connectedSpace_iff_clopen]
  refine ⟨⟨x₀⟩, fun U hU ↦ ?_⟩
  by_cases hx₀ : x₀ ∈ U
  · exact Or.inr (hclopen_univ U hU hx₀)
  · have hUc : Uᶜ = Set.univ := hclopen_univ Uᶜ hU.compl hx₀
    exact Or.inl (Set.compl_univ_iff.mp hUc)

/-- **Theorem 3.1 `(b) ⇒ (c)`**: if a finite weighted graph `G` is Cohen–Macaulay over a field `K`,
then `G` is unmixed (all minimal weighted vertex covers of `G` have the same cardinality). -/
theorem isUnmixed_of_isCohenMacaulayOver {V : Type*} [Finite V] {G : WeightedGraph V}
    (K : Type*) [Field K] (hCM : G.IsCohenMacaulayOver K) :
    G.IsUnmixed := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let R := MvPolynomial V K
  let I := G.weightedEdgeIdeal K
  let A := R ⧸ I
  have hCM' : TauCeti.Ring.IsCohenMacaulay A :=
    (WeightedGraph.isCohenMacaulayOver_def G K).mp hCM
  have : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ_surjective K I)
  have : ConnectedSpace (PrimeSpectrum A) :=
    connectedSpace_primeSpectrum_quotient_weightedEdgeIdeal K
  have hequi : Ring.IsEquidimensional A :=
    Ring.isEquidimensional_of_isCohenMacaulay_of_connectedSpace K A
  have hS1 : Module.SatisfiesSerreS 1 A A :=
    (TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp hCM') 1
  have hann : Module.annihilator A A = ⊥ := by
    refine le_antisymm (fun a ha ↦ ?_) bot_le
    have h1 : a • (1 : A) = 0 := Module.mem_annihilator.mp ha 1
    simpa using h1
  have hassoc_eq_min : associatedPrimes A A = minimalPrimes A := by
    rw [Module.satisfiesSerreS_one_iff, hann] at hS1
    exact hS1
  have hdim_cover (c : WeightedVertexCover G) (hc : c.IsMinimal) :
      ((Fintype.card V - c.verts.card : ℕ) : WithBot ℕ∞) = ringKrullDim A := by
    let P : Ideal R := MvPolynomial.coordVarIdeal K (c.verts : Set V)
    have hPassoc : P ∈ associatedPrimes R A :=
      (associatedPrimes_weightedEdgeIdeal K).mpr ⟨c, hc, rfl⟩
    obtain ⟨hIP, hQassoc⟩ :=
      map_mem_associatedPrimes_self_of_mem_associatedPrimes_quotient hPassoc
    have hQmin : P.map (Ideal.Quotient.mk I) ∈ minimalPrimes A := hassoc_eq_min ▸ hQassoc
    have hdim_eq : ringKrullDim (A ⧸ P.map (Ideal.Quotient.mk I)) = ringKrullDim A :=
      Ring.isEquidimensional_iff.mp hequi _ hQmin
    have heq_quot : ringKrullDim (A ⧸ P.map (Ideal.Quotient.mk I)) = ringKrullDim (R ⧸ P) :=
      ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hIP)
    have hdim_P : ringKrullDim (R ⧸ P) = ((Fintype.card V - c.verts.card : ℕ) : WithBot ℕ∞) := by
      have hcompl :=
        PaperLib.MvPolynomial.ringKrullDim_quotient_coordVarIdeal_compl K ((c.verts : Set V)ᶜ)
      rw [_root_.compl_compl, ringKrullDim_eq_zero_of_field, zero_add] at hcompl
      have hcard : Nat.card ↥((c.verts : Set V)ᶜ) = Fintype.card V - c.verts.card := by
        rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
      rw [hcard] at hcompl
      exact hcompl
    rw [← hdim_P, ← heq_quot, hdim_eq]
  rw [WeightedGraph.isUnmixed_def]
  intro c₁ c₂ hc₁ hc₂
  have heq :
      ((Fintype.card V - c₁.verts.card : ℕ) : WithBot ℕ∞) =
        ((Fintype.card V - c₂.verts.card : ℕ) : WithBot ℕ∞) :=
    (hdim_cover c₁ hc₁).trans (hdim_cover c₂ hc₂).symm
  have hnat : Fintype.card V - c₁.verts.card = Fintype.card V - c₂.verts.card := by
    exact_mod_cast heq
  have hle₁ : c₁.verts.card ≤ Fintype.card V := Finset.card_le_univ c₁.verts
  have hle₂ : c₂.verts.card ≤ Fintype.card V := Finset.card_le_univ c₂.verts
  omega

end CohenMacaulayUnmixed

end

end Papers.arxiv_2309_02414
