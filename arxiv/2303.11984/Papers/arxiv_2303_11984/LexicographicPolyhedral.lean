module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kengo Okura, "On the Homotopy Type of the
   Polyhedral Join over the Independence Complex of a Forest", arXiv:2303.11984,
   https://arxiv.org/abs/2303.11984. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import PaperLib.AlgebraicTopology.ToricTopology.PolyhedralJoin
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

/-!
# Independence Complex and Geometric Realization of Lexicographic Graph Products

Formalization of the simplicial and topological polyhedral join identifications for the
independence complex of the lexicographic product of two graphs from Section 5 (and the
introduction Eq. (1-1)) of Kengo Okura, *On the Homotopy Type of the
Polyhedral Join over the Independence Complex of a Forest* (`arXiv:2303.11984v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2303_11984.mem_lexProd_indepComplex_iff`: characterization of independent sets
  of `G.lexProd H` via first-coordinate projections and nonempty fibers.
- `Papers.arxiv_2303_11984.lexProdIndepComplexEquivPolyhedralJoin`: bundled simplicial
  equivalence between `(G.lexProd H).indepComplex` and
  `G.indepComplex.polyhedralJoin (fun _ ↦ H.indepComplex) (fun _ ↦ ⊥) (fun _ ↦ bot_le)`.
- `Papers.arxiv_2303_11984.prop_5_2_lexicographic_polyhedral_join`: equality of precomplexes
  between `(G.lexProd H).indepComplex` and the relabeled simplicial polyhedral join.
- `Papers.arxiv_2303_11984.prop_5_3_simplicial_topological_relation` and
  `Papers.arxiv_2303_11984.prop_5_3_simplicial_topological_relation_cw`: topological polyhedral
  join of a simplicial polyhedral join over compact Hausdorff spaces and finite CW complexes.
- `Papers.arxiv_2303_11984.theorem_5_4_realization` and
  `Papers.arxiv_2303_11984.theorem_5_4_realization_bot`: geometric realization homeomorphism for
  simplicial polyhedral joins, specialized to `L _ = ⊥`.
- `Papers.arxiv_2303_11984.lexicographic_polyhedral_join_realization`: homeomorphism
  `|I(G.lexProd H)| ≃ₜ Z(I(G); |I(H)|)` for finite simple graphs `G` and `H`.
- `Papers.arxiv_2303_11984.nontrivial_lexicographic_polyhedral_join_witness`: non-vacuity and
  `Nontrivial` realization witness on `SimpleGraph.pathGraph 2`.

## Source correspondence

- `main.tex` (`arXiv:2303.11984v1`):
  - Definition 5.1 (`L938–950`): reuses `SimpleGraph.lexProd` from
    `PaperLib.Combinatorics.FailedZeroForcing.Products`.
  - Proposition 5.2 (`L953–962`):
    `mem_lexProd_indepComplex_iff`, `lexProdIndepComplexEquivPolyhedralJoin`,
    `prop_5_2_lexicographic_polyhedral_join`.
  - Proposition 5.3 (`L964–989`):
    `prop_5_3_simplicial_topological_relation`, `prop_5_3_simplicial_topological_relation_cw`.
  - Theorem 5.4 (`L991–1010`):
    `theorem_5_4_realization`, `theorem_5_4_realization_bot`.
  - Eq. (1-1) (`L150–152`, `L1012–1015`):
    `lexicographic_polyhedral_join_realization`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_11984

open Set Topology
open scoped ContinuousMap

universe u w w'

/-! ### 1. Independence Complex of the Lexicographic Product -/

section LexicographicPolyhedralJoin

/-- A finite subset `σ : Finset (V × W)` is a face of `(G.lexProd H).indepComplex` if and only
if `σ` is nonempty, `σ.image Prod.fst` is a face of `G.indepComplex`, and every nonempty fiber
`σ.preimage (Prod.mk u) _` is a face of `H.indepComplex`. -/
theorem mem_lexProd_indepComplex_iff {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} {σ : Finset (V × W)} :
    σ ∈ (G.lexProd H).indepComplex ↔
      σ.Nonempty ∧ σ.image Prod.fst ∈ G.indepComplex ∧
        ∀ u : V,
          (σ.preimage (Prod.mk u) (Prod.mk_right_injective u).injOn).Nonempty →
            σ.preimage (Prod.mk u) (Prod.mk_right_injective u).injOn ∈ H.indepComplex := by
  rw [SimpleGraph.mem_indepComplex_iff]
  refine ⟨fun ⟨hσne, hind⟩ ↦ ⟨hσne, ?_, ?_⟩, fun ⟨hσne, hG, hH⟩ ↦ ⟨hσne, ?_⟩⟩
  · rw [SimpleGraph.mem_indepComplex_iff]
    refine ⟨hσne.image Prod.fst, fun u₁ hu₁ u₂ hu₂ hne hadj ↦ ?_⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Prod.exists] at hu₁ hu₂
    obtain ⟨a₁, b₁, h₁, rfl⟩ := hu₁
    obtain ⟨a₂, b₂, h₂, rfl⟩ := hu₂
    have hpair : (a₁, b₁) ≠ (a₂, b₂) := fun h ↦ hne (congrArg Prod.fst h)
    exact hind h₁ h₂ hpair (SimpleGraph.lexProd_adj.mpr (Or.inl hadj))
  · intro u hfib
    rw [SimpleGraph.mem_indepComplex_iff]
    refine ⟨hfib, fun w₁ hw₁ w₂ hw₂ hne hadj ↦ ?_⟩
    rw [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe] at hw₁ hw₂
    have hpair : (u, w₁) ≠ (u, w₂) := fun h ↦ hne (Prod.mk.inj h).2
    exact hind hw₁ hw₂ hpair (SimpleGraph.lexProd_adj.mpr (Or.inr ⟨rfl, hadj⟩))
  · intro p₁ hp₁ p₂ hp₂ _ hadj
    rcases p₁ with ⟨u₁, w₁⟩
    rcases p₂ with ⟨u₂, w₂⟩
    rcases SimpleGraph.lexProd_adj.mp hadj with hGadj | ⟨hu, hHadj⟩
    · have hu₁ : u₁ ∈ (σ.image Prod.fst : Set V) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst hp₁)
      have hu₂ : u₂ ∈ (σ.image Prod.fst : Set V) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst hp₂)
      exact (SimpleGraph.mem_indepComplex_iff.mp hG).2 hu₁ hu₂ hGadj.ne hGadj
    · dsimp only at hu hHadj
      subst hu
      let τ := σ.preimage (Prod.mk u₁) (Prod.mk_right_injective u₁).injOn
      have hτne : τ.Nonempty := ⟨w₁, Finset.mem_preimage.mpr hp₁⟩
      have hw₁ : w₁ ∈ (τ : Set W) := Finset.mem_coe.mpr (Finset.mem_preimage.mpr hp₁)
      have hw₂ : w₂ ∈ (τ : Set W) := Finset.mem_coe.mpr (Finset.mem_preimage.mpr hp₂)
      exact (SimpleGraph.mem_indepComplex_iff.mp (hH u₁ hτne)).2 hw₁ hw₂ hHadj.ne hHadj

private lemma sigmaFiber_map_sigmaEquivProd_symm {V W : Type*} (σ : Finset (V × W)) (u : V) :
    PreAbstractSimplicialComplex.sigmaFiber
        (σ.map (Equiv.sigmaEquivProd V W).symm.toEmbedding) u =
      σ.preimage (Prod.mk u) (Prod.mk_right_injective u).injOn := by
  ext w
  rw [PreAbstractSimplicialComplex.mem_sigmaFiber_iff, Finset.mem_preimage]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.sigmaEquivProd_symm_apply]
  refine ⟨fun ⟨p, hp, hpq⟩ ↦ ?_, fun h ↦ ⟨(u, w), h, rfl⟩⟩
  have hpeq : p = (u, w) := by
    simpa [Equiv.sigmaEquivProd_symm_apply] using congrArg (Equiv.sigmaEquivProd V W) hpq
  rwa [← hpeq]

private lemma image_fst_map_sigmaEquivProd_symm {V W : Type*} [DecidableEq V]
    (σ : Finset (V × W)) :
    (σ.map (Equiv.sigmaEquivProd V W).symm.toEmbedding).image Sigma.fst = σ.image Prod.fst := by
  ext u
  simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding,
    Equiv.sigmaEquivProd_symm_apply, Prod.exists]
  constructor
  · rintro ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩
    exact ⟨a, b, hab, rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨⟨a, b⟩, ⟨a, b, hab, rfl⟩, rfl⟩

/-- Canonical simplicial equivalence identifying `(G.lexProd H).indepComplex` with the
simplicial polyhedral join
`G.indepComplex.polyhedralJoin (fun _ ↦ H.indepComplex) (fun _ ↦ ⊥) (fun _ ↦ bot_le)`. -/
def lexProdIndepComplexEquivPolyhedralJoin {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    PreAbstractSimplicialComplex.SimplicialEquiv
      (G.lexProd H).indepComplex.toPreAbstractSimplicialComplex
      (G.indepComplex.polyhedralJoin (fun _ ↦ H.indepComplex) (fun _ ↦ ⊥)
        (fun _ ↦ bot_le)).toPreAbstractSimplicialComplex where
  toEquiv := (Equiv.sigmaEquivProd V W).symm
  map_mem_iff' σ := by
    classical
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_polyhedralJoin_iff,
      PreAbstractSimplicialComplex.mem_polyhedralJoin_iff,
      mem_lexProd_indepComplex_iff]
    let τ := σ.map (Equiv.sigmaEquivProd V W).symm.toEmbedding
    have hne : τ.Nonempty ↔ σ.Nonempty := Finset.map_nonempty
    simp only [τ, sigmaFiber_map_sigmaEquivProd_symm, image_fst_map_sigmaEquivProd_symm,
      hne, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
    refine and_congr_right fun hσne ↦ ?_
    have hfilt :
        {i ∈ σ.image Prod.fst |
          σ.preimage (Prod.mk i) (Prod.mk_right_injective i).injOn ∉
            (⊥ : PreAbstractSimplicialComplex W)} = σ.image Prod.fst :=
      Finset.filter_true_of_mem fun _ _ ↦ Set.notMem_empty _
    rw [hfilt, or_iff_right (hσne.image Prod.fst).ne_empty, and_comm]

/-- Forward evaluation of `lexProdIndepComplexEquivPolyhedralJoin` sends `(u, w)` to `⟨u, w⟩`.
-/
@[simp] theorem lexProdIndepComplexEquivPolyhedralJoin_apply {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) :
    lexProdIndepComplexEquivPolyhedralJoin G H p = ⟨p.1, p.2⟩ := by rfl

/-- Inverse evaluation of `lexProdIndepComplexEquivPolyhedralJoin` sends `⟨u, w⟩` to `(u, w)`.
-/
@[simp] theorem lexProdIndepComplexEquivPolyhedralJoin_symm_apply {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (p : Σ _ : V, W) :
    (lexProdIndepComplexEquivPolyhedralJoin G H).symm p = (p.1, p.2) := by rfl

/-- The independence complex of `G.lexProd H` equals the simplicial polyhedral join
`G.indepComplex.polyhedralJoin (fun _ ↦ H.indepComplex) (fun _ ↦ ⊥) (fun _ ↦ bot_le)`
relabeled along `(p : Σ _ : V, W) ↦ (p.1, p.2)`. -/
theorem prop_5_2_lexicographic_polyhedral_join {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    (G.lexProd H).indepComplex.toPreAbstractSimplicialComplex =
      ((G.indepComplex.polyhedralJoin (fun _ ↦ H.indepComplex) (fun _ ↦ ⊥)
        (fun _ ↦ bot_le)).toPreAbstractSimplicialComplex.map
          (fun p : Σ _ : V, W ↦ (p.1, p.2))) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff,
    ← (lexProdIndepComplexEquivPolyhedralJoin G H).map_mem_iff σ]
  refine ⟨fun h ↦ ⟨σ.map (Equiv.sigmaEquivProd V W).symm.toEmbedding, h, ?_⟩, ?_⟩
  · ext p
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, hp⟩ ↦ by simpa [← hp],
      fun hp ↦ ⟨⟨p.1, p.2⟩, ⟨p, hp, rfl⟩, rfl⟩⟩
  · rintro ⟨τ, hτ, rfl⟩
    have heq :
        (τ.image (fun p : Σ _ : V, W ↦ (p.1, p.2))).map
          (lexProdIndepComplexEquivPolyhedralJoin G H).toEquiv.toEmbedding = τ := by
      ext q
      simp only [Finset.mem_map, Finset.mem_image, Equiv.coe_toEmbedding,
        PreAbstractSimplicialComplex.SimplicialEquiv.coe_toEquiv,
        lexProdIndepComplexEquivPolyhedralJoin_apply]
      exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hpq⟩ ↦ by
          have : q = p := by simpa using hpq.symm
          rwa [this],
        fun hq ↦ ⟨(q.1, q.2), ⟨q, hq, rfl⟩, rfl⟩⟩
    rwa [heq]

end LexicographicPolyhedralJoin

/-! ### 2. Topological Polyhedral Join of a Simplicial Polyhedral Join -/

section SimplicialTopologicalRelation

/-- For finite `ι`, finite `V i`, and compact Hausdorff `X`, the empty-pair topological
polyhedral join of `M.polyhedralJoin K L hLK` is homeomorphic to the topological polyhedral join
of `M` over the pairs `(Z(K_i; X_i), Z(L_i; X_i))`. -/
noncomputable def prop53SimplicialTopologicalRelationHomeomorph {ι : Type w} {V : ι → Type w'}
    {X : (Σ i, V i) → Type u} [Finite ι] [∀ i, Finite (V i)] [∀ p, TopologicalSpace (X p)]
    [∀ p, CompactSpace (X p)] [∀ p, T2Space (X p)] (M : PreAbstractSimplicialComplex ι)
    (K L : ∀ i, PreAbstractSimplicialComplex (V i)) (hLK : ∀ i, L i ≤ K i) :
    ↥(IndexedTopJoin.polyhedralJoinEmpty (M.polyhedralJoin K L hLK) X) ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoin M (fun i ↦
        {y : ↥(IndexedTopJoin.polyhedralJoinEmpty (K i) fun v ↦ X ⟨i, v⟩) |
          (y : IndexedTopJoin fun v ↦ X ⟨i, v⟩) ∈
            IndexedTopJoin.polyhedralJoinEmpty (L i) fun v ↦ X ⟨i, v⟩})) :=
  AbstractSimplicialComplex.polyhedralJoinEmptyPolyhedralJoinHomeomorph M K L hLK

/-- Proposition 5.3 (existence form): existence of the homeomorphism
`Z(M^(K, L); X) ≃ₜ Z(M; (Z(K_i; X_i), Z(L_i; X_i)))`. -/
theorem prop_5_3_simplicial_topological_relation {ι : Type w} {V : ι → Type w'}
    {X : (Σ i, V i) → Type u} [Finite ι] [∀ i, Finite (V i)] [∀ p, TopologicalSpace (X p)]
    [∀ p, CompactSpace (X p)] [∀ p, T2Space (X p)] (M : PreAbstractSimplicialComplex ι)
    (K L : ∀ i, PreAbstractSimplicialComplex (V i)) (hLK : ∀ i, L i ≤ K i) :
    Nonempty (↥(IndexedTopJoin.polyhedralJoinEmpty (M.polyhedralJoin K L hLK) X) ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoin M (fun i ↦
        {y : ↥(IndexedTopJoin.polyhedralJoinEmpty (K i) fun v ↦ X ⟨i, v⟩) |
          (y : IndexedTopJoin fun v ↦ X ⟨i, v⟩) ∈
            IndexedTopJoin.polyhedralJoinEmpty (L i) fun v ↦ X ⟨i, v⟩}))) :=
  ⟨prop53SimplicialTopologicalRelationHomeomorph M K L hLK⟩

/-- Specialization of the simplicial-topological polyhedral join relation to families of finite
Hausdorff CW complexes `X`, expressed via `IndexedTopJoin.polyhedralJoinEmptySubcomplex`. -/
noncomputable def prop53SimplicialTopologicalRelationCWHomeomorph {ι : Type w} {V : ι → Type w'}
    {X : (Σ i, V i) → Type u} [Finite ι] [∀ i, Finite (V i)] [∀ p, TopologicalSpace (X p)]
    [∀ p, T2Space (X p)] [hCW : ∀ p, CWComplex (univ : Set (X p))]
    [hFin : ∀ p, RelCWComplex.Finite (univ : Set (X p))]
    (M : PreAbstractSimplicialComplex ι)
    (K L : ∀ i, PreAbstractSimplicialComplex (V i)) (hLK : ∀ i, L i ≤ K i) :
    ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (M.polyhedralJoin K L hLK) X) ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoin M (fun i ↦
        {y : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (K i) fun v ↦ X ⟨i, v⟩) |
          (y : IndexedTopJoin fun v ↦ X ⟨i, v⟩) ∈
            IndexedTopJoin.polyhedralJoinEmptySubcomplex (L i) fun v ↦ X ⟨i, v⟩})) := by
  have _ : ∀ p, CompactSpace (X p) := fun p ↦
    isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set (X p))))
  have _ : ∀ i, CompactSpace
      ↥(IndexedTopJoin.polyhedralJoinEmpty (K i) fun v ↦ X ⟨i, v⟩) := fun i ↦
    isCompact_iff_compactSpace.mp (IndexedTopJoin.isClosed_polyhedralJoinEmpty (K i)).isCompact
  let hBase := prop53SimplicialTopologicalRelationHomeomorph (X := X) M K L hLK
  let hLeft :
      ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (M.polyhedralJoin K L hLK) X) ≃ₜ
        ↥(IndexedTopJoin.polyhedralJoinEmpty (M.polyhedralJoin K L hLK) X) :=
    Homeomorph.setCongr (IndexedTopJoin.coe_polyhedralJoinEmptySubcomplex _)
  let e : ∀ i : ι,
      ↥(IndexedTopJoin.polyhedralJoinEmpty (K i) fun v ↦ X ⟨i, v⟩) ≃ₜ
        ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (K i) fun v ↦ X ⟨i, v⟩) :=
    fun i ↦ Homeomorph.setCongr (IndexedTopJoin.coe_polyhedralJoinEmptySubcomplex (K i)).symm
  let hc := IndexedTopJoin.congrHomeomorph e
  have hmem (z : IndexedTopJoin fun i ↦
      ↥(IndexedTopJoin.polyhedralJoinEmpty (K i) fun v ↦ X ⟨i, v⟩)) :
      hc z ∈ IndexedTopJoin.polyhedralJoin M (fun i ↦
        {y : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (K i) fun v ↦ X ⟨i, v⟩) |
          (y : IndexedTopJoin fun v ↦ X ⟨i, v⟩) ∈
            IndexedTopJoin.polyhedralJoinEmptySubcomplex (L i) fun v ↦ X ⟨i, v⟩}) ↔
        z ∈ IndexedTopJoin.polyhedralJoin M (fun i ↦
          {y : ↥(IndexedTopJoin.polyhedralJoinEmpty (K i) fun v ↦ X ⟨i, v⟩) |
            (y : IndexedTopJoin fun v ↦ X ⟨i, v⟩) ∈
              IndexedTopJoin.polyhedralJoinEmpty (L i) fun v ↦ X ⟨i, v⟩}) := by
    rw [IndexedTopJoin.congrHomeomorph_mem_polyhedralJoin_iff]
    refine iff_of_eq (congrArg (z ∈ IndexedTopJoin.polyhedralJoin M ·)
      (funext fun i ↦ Set.ext ?_))
    intro y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [← SetLike.mem_coe, IndexedTopJoin.coe_polyhedralJoinEmptySubcomplex]
    rfl
  let hRight :
      ↥(IndexedTopJoin.polyhedralJoin M (fun i ↦
        {y : ↥(IndexedTopJoin.polyhedralJoinEmpty (K i) fun v ↦ X ⟨i, v⟩) |
          (y : IndexedTopJoin fun v ↦ X ⟨i, v⟩) ∈
            IndexedTopJoin.polyhedralJoinEmpty (L i) fun v ↦ X ⟨i, v⟩})) ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoin M (fun i ↦
        {y : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (K i) fun v ↦ X ⟨i, v⟩) |
          (y : IndexedTopJoin fun v ↦ X ⟨i, v⟩) ∈
            IndexedTopJoin.polyhedralJoinEmptySubcomplex (L i) fun v ↦ X ⟨i, v⟩})) :=
    { toFun := fun z ↦ ⟨hc z.1, (hmem z.1).2 z.2⟩
      invFun := fun w ↦ ⟨hc.symm w.1, (hmem (hc.symm w.1)).1 (by simp)⟩
      left_inv := fun z ↦ Subtype.ext (hc.symm_apply_apply z.1)
      right_inv := fun w ↦ Subtype.ext (hc.apply_symm_apply w.1)
      continuous_toFun := (hc.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hc.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact hLeft.trans (hBase.trans hRight)

/-- Proposition 5.3 (CW subcomplex existence form): existence of the homeomorphism
`Z*(M^(K, L); X) ≃ₜ Z(M; (Z*(K_i; X_i), Z*(L_i; X_i)))`. -/
theorem prop_5_3_simplicial_topological_relation_cw {ι : Type w} {V : ι → Type w'}
    {X : (Σ i, V i) → Type u} [Finite ι] [∀ i, Finite (V i)] [∀ p, TopologicalSpace (X p)]
    [∀ p, T2Space (X p)] [hCW : ∀ p, CWComplex (univ : Set (X p))]
    [hFin : ∀ p, RelCWComplex.Finite (univ : Set (X p))]
    (M : PreAbstractSimplicialComplex ι)
    (K L : ∀ i, PreAbstractSimplicialComplex (V i)) (hLK : ∀ i, L i ≤ K i) :
    Nonempty (↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (M.polyhedralJoin K L hLK) X) ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoin M (fun i ↦
        {y : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (K i) fun v ↦ X ⟨i, v⟩) |
          (y : IndexedTopJoin fun v ↦ X ⟨i, v⟩) ∈
            IndexedTopJoin.polyhedralJoinEmptySubcomplex (L i) fun v ↦ X ⟨i, v⟩}))) :=
  ⟨prop53SimplicialTopologicalRelationCWHomeomorph M K L hLK⟩

end SimplicialTopologicalRelation

/-! ### 3. Geometric Realization of Simplicial Polyhedral Joins and Lexicographic Products -/

section RealizationTheorems

/-- For finite `ι`, finite `V i`, abstract simplicial complexes `M`, `K_i`, and subcomplexes
`L_i ≤ K_i`, the geometric realization `|M^(K, L)|` is homeomorphic to the topological polyhedral
join `Z(M; (|K|, |L|))`. -/
noncomputable def theorem54RealizationHomeomorph {ι : Type w} {V : ι → Type w'} [Finite ι]
    [∀ i, Finite (V i)] (M : AbstractSimplicialComplex ι)
    (K : ∀ i, AbstractSimplicialComplex (V i)) (L : ∀ i, PreAbstractSimplicialComplex (V i))
    (hLK : ∀ i, L i ≤ (K i).toPreAbstractSimplicialComplex) :
    AbstractSimplicialComplex.Realization (M.polyhedralJoin K L hLK) ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoin M.toPreAbstractSimplicialComplex
        (fun i ↦ {x : AbstractSimplicialComplex.Realization (K i) | x.1.support ∈ L i})) :=
  AbstractSimplicialComplex.realizationHomeomorphPolyhedralJoin M K L hLK

/-- Theorem 5.4 (existence form): `|M^(K, L)| ≃ₜ Z(M; (|K|, |L|))`. -/
theorem theorem_5_4_realization {ι : Type w} {V : ι → Type w'} [Finite ι]
    [∀ i, Finite (V i)] (M : AbstractSimplicialComplex ι)
    (K : ∀ i, AbstractSimplicialComplex (V i)) (L : ∀ i, PreAbstractSimplicialComplex (V i))
    (hLK : ∀ i, L i ≤ (K i).toPreAbstractSimplicialComplex) :
    Nonempty (AbstractSimplicialComplex.Realization (M.polyhedralJoin K L hLK) ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoin M.toPreAbstractSimplicialComplex
        (fun i ↦ {x : AbstractSimplicialComplex.Realization (K i) | x.1.support ∈ L i}))) :=
  ⟨theorem54RealizationHomeomorph M K L hLK⟩

/-- Empty-subcomplex specialization of the realization homeomorphism:
`|M^(K, ⊥)| ≃ₜ Z(M; |K|)`. -/
noncomputable def theorem54RealizationBotHomeomorph {ι : Type w} {V : ι → Type w'} [Finite ι]
    [∀ i, Finite (V i)] (M : AbstractSimplicialComplex ι)
    (K : ∀ i, AbstractSimplicialComplex (V i)) :
    AbstractSimplicialComplex.Realization
        (M.polyhedralJoin K (fun _ ↦ ⊥) (fun _ ↦ bot_le)) ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoinEmpty M.toPreAbstractSimplicialComplex
        (fun i ↦ AbstractSimplicialComplex.Realization (K i))) :=
  AbstractSimplicialComplex.realizationHomeomorphPolyhedralJoinEmptyOfBot M K

/-- Theorem 5.4 (empty-subcomplex existence form): `|M^(K, ⊥)| ≃ₜ Z(M; |K|)`. -/
theorem theorem_5_4_realization_bot {ι : Type w} {V : ι → Type w'} [Finite ι]
    [∀ i, Finite (V i)] (M : AbstractSimplicialComplex ι)
    (K : ∀ i, AbstractSimplicialComplex (V i)) :
    Nonempty (AbstractSimplicialComplex.Realization
        (M.polyhedralJoin K (fun _ ↦ ⊥) (fun _ ↦ bot_le)) ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoinEmpty M.toPreAbstractSimplicialComplex
        (fun i ↦ AbstractSimplicialComplex.Realization (K i)))) :=
  ⟨theorem54RealizationBotHomeomorph M K⟩

/-- Geometric realization homeomorphism `|I(G.lexProd H)| ≃ₜ Z(I(G); |I(H)|)` for finite
simple graphs `G` and `H`. -/
noncomputable def lexicographicPolyhedralJoinRealizationHomeomorph {V : Type w} {W : Type w'}
    [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} :
    AbstractSimplicialComplex.Realization (G.lexProd H).indepComplex ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoinEmpty G.indepComplex.toPreAbstractSimplicialComplex
        (fun _ : V ↦ AbstractSimplicialComplex.Realization H.indepComplex)) := by
  classical
  let e := lexProdIndepComplexEquivPolyhedralJoin G H
  let hSimp :
      AbstractSimplicialComplex.Realization (G.lexProd H).indepComplex ≃ₜ
        AbstractSimplicialComplex.Realization
          (G.indepComplex.polyhedralJoin (fun _ ↦ H.indepComplex) (fun _ ↦ ⊥)
            (fun _ ↦ bot_le)) :=
    e.toSimplicialMap.realizationHomeomorph e.symm.toSimplicialMap
      (by apply DFunLike.ext; intro x; simp)
      (by apply DFunLike.ext; intro x; simp)
  exact hSimp.trans (theorem54RealizationBotHomeomorph G.indepComplex (fun _ ↦ H.indepComplex))

/-- Eq. (1-1) (existence form): `|I(G.lexProd H)| ≃ₜ Z(I(G); |I(H)|)` for finite simple graphs
`G` and `H`. -/
theorem lexicographic_polyhedral_join_realization {V : Type w} {W : Type w'}
    [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} :
    Nonempty (AbstractSimplicialComplex.Realization (G.lexProd H).indepComplex ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoinEmpty G.indepComplex.toPreAbstractSimplicialComplex
        (fun _ : V ↦ AbstractSimplicialComplex.Realization H.indepComplex))) :=
  ⟨lexicographicPolyhedralJoinRealizationHomeomorph⟩

end RealizationTheorems

/-! ### 4. Non-Degenerate Witness on `SimpleGraph.pathGraph 2` -/

section Witnesses

/-- Non-degenerate joint non-vacuity and nontriviality witness on `SimpleGraph.pathGraph 2`:
both `|(pathGraph 2)[pathGraph 2]|` and its polyhedral join realization
`Z(I(pathGraph 2); |I(pathGraph 2)|)` are nontrivial, `(pathGraph 2).lexProd (pathGraph 2)` admits
faces and non-faces in its independence complex, and
`(pathGraph 2).lexProd (⊥ : SimpleGraph (Fin 2))` admits genuine 2-element independent faces and
nontrivial realizations on both sides. -/
theorem nontrivial_lexicographic_polyhedral_join_witness :
    let G := SimpleGraph.pathGraph 2
    let H₀ : SimpleGraph (Fin 2) := ⊥
    Nontrivial (AbstractSimplicialComplex.Realization (G.lexProd G).indepComplex) ∧
      Nontrivial ↥(IndexedTopJoin.polyhedralJoinEmpty
        G.indepComplex.toPreAbstractSimplicialComplex
        (fun _ : Fin 2 ↦ AbstractSimplicialComplex.Realization G.indepComplex)) ∧
      ({((0 : Fin 2), (0 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∈ (G.lexProd G).indepComplex ∧
      ({((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∉
        (G.lexProd G).indepComplex ∧
      Nontrivial (AbstractSimplicialComplex.Realization (G.lexProd H₀).indepComplex) ∧
      Nontrivial ↥(IndexedTopJoin.polyhedralJoinEmpty
        G.indepComplex.toPreAbstractSimplicialComplex
        (fun _ : Fin 2 ↦ AbstractSimplicialComplex.Realization H₀.indepComplex)) ∧
      ({((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∈
        (G.lexProd H₀).indepComplex ∧
      ({((0 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∉
        (G.lexProd H₀).indepComplex := by
  intro G H₀
  have hGG_nt : Nontrivial (AbstractSimplicialComplex.Realization (G.lexProd G).indepComplex) :=
    ⟨⟨AbstractSimplicialComplex.vertex _ (0, 0), AbstractSimplicialComplex.vertex _ (1, 0),
      fun h ↦ by cases AbstractSimplicialComplex.vertex_injective _ h⟩⟩
  have hGG_pj :
      Nontrivial ↥(IndexedTopJoin.polyhedralJoinEmpty
        G.indepComplex.toPreAbstractSimplicialComplex
        (fun _ : Fin 2 ↦ AbstractSimplicialComplex.Realization G.indepComplex)) := by
    let e := lexicographicPolyhedralJoinRealizationHomeomorph (G := G) (H := G)
    obtain ⟨x, y, hxy⟩ := hGG_nt
    exact ⟨⟨e x, e y, fun h ↦ hxy (e.injective h)⟩⟩
  have hGH₀_nt : Nontrivial (AbstractSimplicialComplex.Realization (G.lexProd H₀).indepComplex) :=
    ⟨⟨AbstractSimplicialComplex.vertex _ (0, 0), AbstractSimplicialComplex.vertex _ (0, 1),
      fun h ↦ by cases AbstractSimplicialComplex.vertex_injective _ h⟩⟩
  have hGH₀_pj :
      Nontrivial ↥(IndexedTopJoin.polyhedralJoinEmpty
        G.indepComplex.toPreAbstractSimplicialComplex
        (fun _ : Fin 2 ↦ AbstractSimplicialComplex.Realization H₀.indepComplex)) := by
    let e := lexicographicPolyhedralJoinRealizationHomeomorph (G := G) (H := H₀)
    obtain ⟨x, y, hxy⟩ := hGH₀_nt
    exact ⟨⟨e x, e y, fun h ↦ hxy (e.injective h)⟩⟩
  refine ⟨hGG_nt, hGG_pj, (G.lexProd G).indepComplex.singleton_mem (0, 0), fun h ↦ ?_,
    hGH₀_nt, hGH₀_pj, ?_, fun h ↦ ?_⟩
  · have hadj : G.Adj 0 1 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    exact (SimpleGraph.mem_indepComplex_iff.mp h).2 (x := (0, 0)) (y := (0, 1))
      (by simp) (by simp) (by decide) (SimpleGraph.lexProd_adj.mpr (Or.inr ⟨rfl, hadj⟩))
  · rw [SimpleGraph.mem_indepComplex_iff]
    refine ⟨Finset.insert_nonempty _ _, fun x hx y hy hne hadj ↦ ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hne rfl
    · dsimp only [H₀] at hadj
      simp only [SimpleGraph.lexProd_adj, SimpleGraph.bot_adj, and_false, or_false] at hadj
      exact G.loopless.irrefl 0 hadj
    · dsimp only [H₀] at hadj
      simp only [SimpleGraph.lexProd_adj, SimpleGraph.bot_adj, and_false, or_false] at hadj
      exact G.loopless.irrefl 0 hadj
    · exact hne rfl
  · have hadj : G.Adj 0 1 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    exact (SimpleGraph.mem_indepComplex_iff.mp h).2 (x := (0, 0)) (y := (1, 0))
      (by simp) (by simp) (by decide) (SimpleGraph.lexProd_adj.mpr (Or.inl hadj))

end Witnesses

end Papers.arxiv_2303_11984
