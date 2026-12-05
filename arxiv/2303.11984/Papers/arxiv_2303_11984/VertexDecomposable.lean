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

public import PaperLib.AlgebraicTopology.SimplicialComplex.Connectedness
public import PaperLib.AlgebraicTopology.SimplicialComplex.VertexDecomposable

/-!
# Nonpure Björner--Wachs Vertex-Decomposable Simplicial Complexes

Formalization of the nonpure Björner--Wachs vertex-decomposability definition (`L477-485`) cited
in Section 3 and Remark 4.6 of Kengo Okura, *On the Homotopy Type of the Polyhedral Join over the
Independence Complex of a Forest* (`arXiv:2303.11984v1`).

## Main declarations

- `Papers.arxiv_2303_11984.IsVertexDecomposable`: Björner--Wachs nonpure vertex-decomposability
  for `PreAbstractSimplicialComplex`.
- `Papers.arxiv_2303_11984.isVertexDecomposable_iff`: unfolding equivalence.
- `Papers.arxiv_2303_11984.isVertexDecomposable_iff_paperLib`: exact equivalence with
  `PreAbstractSimplicialComplex.IsVertexDecomposable` from `PaperLib`.
- `Papers.arxiv_2303_11984.IsVertexDecomposable.isFinite`,
  `Papers.arxiv_2303_11984.IsVertexDecomposable.finite_faces`: finiteness of vertices and faces.
- `Papers.arxiv_2303_11984.AbstractSimplicialComplex.IsVertexDecomposable`,
  `Papers.arxiv_2303_11984.AbstractSimplicialComplex.isVertexDecomposable_def`,
  `Papers.arxiv_2303_11984.AbstractSimplicialComplex.isVertexDecomposable_iff`,
  `Papers.arxiv_2303_11984.AbstractSimplicialComplex.isVertexDecomposable_iff_paperLib`:
  abstract simplicial complex wrapper and `PaperLib` bridge.

## Source correspondence

- `main.tex` (`arXiv:2303.11984v1`, Section 3, `L477-485`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_11984

open PreAbstractSimplicialComplex

section VertexDecomposable

variable {ι : Type*} [DecidableEq ι]

/-- Nonpure Björner--Wachs **vertex-decomposability** (`L477-485`): `K` is vertex-decomposable if
`K = ⊥`, `K = simplex V`, or `K` has a shedding vertex `v ∈ K.vertices` such that `K.deletion {v}`
and `K.link {v}` are vertex-decomposable and no maximal simplex of `K.link {v}` is maximal in
`K.deletion {v}`. -/
inductive IsVertexDecomposable : PreAbstractSimplicialComplex ι → Prop
  | bot : IsVertexDecomposable ⊥
  | simplex (V : Finset ι) : IsVertexDecomposable (simplex V)
  | shed {K : PreAbstractSimplicialComplex ι} (v : ι) (hv : v ∈ K.vertices)
      (hdl : IsVertexDecomposable (K.deletion {v}))
      (hlk : IsVertexDecomposable (K.link {v}))
      (hmax : ∀ σ, (K.link {v}).IsMaximalSimplex σ → ¬ (K.deletion {v}).IsMaximalSimplex σ) :
      IsVertexDecomposable K

/-- Unfolding equivalence for `IsVertexDecomposable`. -/
theorem isVertexDecomposable_iff {K : PreAbstractSimplicialComplex ι} :
    IsVertexDecomposable K ↔
      K = ⊥ ∨ (∃ V : Finset ι, K = simplex V) ∨
        ∃ v ∈ K.vertices, IsVertexDecomposable (K.deletion {v}) ∧
          IsVertexDecomposable (K.link {v}) ∧
          ∀ σ, (K.link {v}).IsMaximalSimplex σ → ¬ (K.deletion {v}).IsMaximalSimplex σ := by
  constructor
  · intro h
    cases h with
    | bot => exact Or.inl rfl
    | simplex V => exact Or.inr (Or.inl ⟨V, rfl⟩)
    | shed v hv hd hl hm => exact Or.inr (Or.inr ⟨v, hv, hd, hl, hm⟩)
  · rintro (rfl | ⟨V, rfl⟩ | ⟨v, hv, hd, hl, hm⟩)
    · exact .bot
    · exact .simplex V
    · exact .shed v hv hd hl hm

private lemma shedding_no_maximal_link_in_deletion {K : PreAbstractSimplicialComplex ι} {v : ι}
    (hv : v ∈ K.vertices) (hdel_ne : K.deletion {v} ≠ ⊥) :
    (∀ σ, (K.link {v}).IsMaximalSimplex σ → ¬ (K.deletion {v}).IsMaximalSimplex σ) ↔
      K.IsSheddingVertex v := by
  rw [isSheddingVertex_iff, and_iff_right hv, and_iff_right hdel_ne]
  constructor
  · intro hnomax F hFmax
    rw [← isMaximalSimplex_iff_maximal] at hFmax ⊢
    rw [isMaximalSimplex_iff]
    refine ⟨deletion_le hFmax.mem, fun τ hτK hFτ ↦ ?_⟩
    by_cases hvτ : v ∈ τ
    · have hvF : v ∉ F := fun hmem ↦
        (mem_deletion.1 hFmax.mem).2 (Finset.singleton_subset_iff.2 hmem)
      have hsub : F ⊆ τ.erase v := Finset.subset_erase.2 ⟨hFτ, hvF⟩
      have hτer_ne : (τ.erase v).Nonempty := hFmax.nonempty.mono hsub
      have hτer_lk : τ.erase v ∈ K.link {v} := by
        refine mem_link_nonempty.2 ⟨hτer_ne, Finset.disjoint_singleton_right.2
          (Finset.notMem_erase v τ), ?_⟩
        have heq_u : τ.erase v ∪ {v} = τ := by
          rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hvτ]
        rwa [heq_u]
      have hτer_del : τ.erase v ∈ K.deletion {v} := mem_deletion.2
        ⟨(K.isRelLowerSet_faces hτK).2 (Finset.erase_subset v τ) hτer_ne,
          Finset.singleton_subset_iff.not.2 (Finset.notMem_erase v τ)⟩
      have hFeq : τ.erase v = F := hFmax.eq_of_subset hτer_del hsub
      have hF_lk : F ∈ K.link {v} := hFeq ▸ hτer_lk
      have hF_lk_max : (K.link {v}).IsMaximalSimplex F := isMaximalSimplex_iff.2
        ⟨hF_lk, fun ω hω hFω ↦ hFmax.eq_of_subset
          (link_le_deletion_of_nonempty (Finset.singleton_nonempty v) hω) hFω⟩
      exact (hnomax F hF_lk_max hFmax).elim
    · have hτdel : τ ∈ K.deletion {v} :=
        mem_deletion.2 ⟨hτK, Finset.singleton_subset_iff.not.2 hvτ⟩
      exact hFmax.eq_of_subset hτdel hFτ
  · intro hshed σ hσlk hσdel
    have hσK : Maximal (· ∈ K) σ := hshed σ (isMaximalSimplex_iff_maximal.1 hσdel)
    obtain ⟨_, hdis, hσv⟩ := mem_link_nonempty.1 hσlk.mem
    have hsub : σ ⊆ insert v σ := Finset.subset_insert v σ
    have hmem_ins : insert v σ ∈ K := by
      rwa [Finset.insert_eq, Finset.union_comm]
    have heq := (isMaximalSimplex_iff_maximal.2 hσK).eq_of_subset hmem_ins hsub
    exact Finset.disjoint_singleton_right.1 hdis (heq ▸ Finset.mem_insert_self v σ)

/-- Exact equivalence between `Papers.arxiv_2303_11984.IsVertexDecomposable` and
`PreAbstractSimplicialComplex.IsVertexDecomposable` from `PaperLib`. -/
theorem isVertexDecomposable_iff_paperLib {K : PreAbstractSimplicialComplex ι} :
    IsVertexDecomposable K ↔ PreAbstractSimplicialComplex.IsVertexDecomposable K := by
  constructor
  · intro hK
    induction hK with
    | bot => exact PreAbstractSimplicialComplex.isVertexDecomposable_bot
    | simplex V => exact PreAbstractSimplicialComplex.IsVertexDecomposable.simplex V
    | @shed K v hv hdl hlk hmax ihdl ihlk =>
      by_cases hdel : K.deletion {v} = ⊥
      · by_cases hlk_bot : K.link {v} = ⊥
        · have hK_eq : K = simplex {v} := by
            refine SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩
            · have hσ_mem : σ ∈ K.closedStar {v} ⊔ K.deletion {v} := by
                rw [closedStar_sup_deletion]; exact hσ
              rw [hdel, sup_bot_eq] at hσ_mem
              have hσv : σ ∪ {v} ∈ K := (mem_closedStar.1 hσ_mem).2
              by_cases hσne : (σ.erase v).Nonempty
              · exfalso
                have heq_u : σ.erase v ∪ {v} = σ ∪ {v} := by
                  ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
                  tauto
                have h_lk : σ.erase v ∈ K.link {v} := mem_link_nonempty.2
                  ⟨hσne, Finset.disjoint_singleton_right.2 (Finset.notMem_erase v σ),
                    heq_u ▸ hσv⟩
                rw [hlk_bot] at h_lk
                exact h_lk
              · rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hσne
                rcases hσne with rfl | rfl
                · exact ((K.isRelLowerSet_faces hσ).1.ne_empty rfl).elim
                · exact self_mem_simplex.2 (Finset.singleton_nonempty v)
            · obtain ⟨hσne, hσsub⟩ := mem_simplex.1 hσ
              rw [hσne.subset_singleton_iff.1 hσsub]
              exact mem_vertices.1 hv
          rw [hK_eq]
          exact PreAbstractSimplicialComplex.IsVertexDecomposable.simplex {v}
        · obtain ⟨σ, hσlk, _⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.2 hlk_bot)
          exfalso
          have hσ_del : σ ∈ K.deletion {v} :=
            link_le_deletion_of_nonempty (Finset.singleton_nonempty v) hσlk
          rw [hdel] at hσ_del
          exact hσ_del
      · refine PreAbstractSimplicialComplex.IsVertexDecomposable.step K v ?_ ihdl ihlk
        exact (shedding_no_maximal_link_in_deletion hv hdel).1 hmax
  · intro hK
    induction hK with
    | simplex V => exact .simplex V
    | step K v hv hdl hlk ihdl ihlk =>
      exact .shed v hv.mem_vertices ihdl ihlk
        ((shedding_no_maximal_link_in_deletion hv.mem_vertices hv.deletion_ne_bot).2 hv)

/-- Every vertex-decomposable simplicial precomplex has a finite active vertex set. -/
theorem IsVertexDecomposable.isFinite {K : PreAbstractSimplicialComplex ι}
    (hK : IsVertexDecomposable K) : K.IsFinite := by
  induction hK with
  | bot => exact isFinite_bot
  | simplex V => rw [isFinite_def, vertices_simplex]; exact V.finite_toSet
  | @shed K v _ _ _ _ ihdl _ =>
    rw [isFinite_def] at ihdl ⊢
    refine (ihdl.insert v).subset fun w hw ↦ ?_
    by_cases hvw : w = v
    · subst hvw; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem v
        ((vertices_deletion_singleton K v).symm ▸ Set.mem_sdiff_singleton.mpr ⟨hw, hvw⟩)

/-- Every vertex-decomposable simplicial precomplex has finitely many faces. -/
theorem IsVertexDecomposable.finite_faces {K : PreAbstractSimplicialComplex ι}
    (hK : IsVertexDecomposable K) : K.faces.Finite :=
  isFinite_iff_faces_finite.mp hK.isFinite

/-- An abstract simplicial complex `K` is **vertex-decomposable** when its underlying precomplex
is vertex-decomposable in the nonpure Björner--Wachs sense. -/
def AbstractSimplicialComplex.IsVertexDecomposable (K : AbstractSimplicialComplex ι) : Prop :=
  Papers.arxiv_2303_11984.IsVertexDecomposable K.toPreAbstractSimplicialComplex

/-- Definitional bridge from `AbstractSimplicialComplex.IsVertexDecomposable` to
`IsVertexDecomposable`. -/
theorem AbstractSimplicialComplex.isVertexDecomposable_def (K : AbstractSimplicialComplex ι) :
    AbstractSimplicialComplex.IsVertexDecomposable K ↔
      Papers.arxiv_2303_11984.IsVertexDecomposable K.toPreAbstractSimplicialComplex := Iff.rfl

/-- Unfolding characterization of `AbstractSimplicialComplex.IsVertexDecomposable`. -/
theorem AbstractSimplicialComplex.isVertexDecomposable_iff {K : AbstractSimplicialComplex ι} :
    AbstractSimplicialComplex.IsVertexDecomposable K ↔
      K.toPreAbstractSimplicialComplex = ⊥ ∨
        (∃ V : Finset ι,
          K.toPreAbstractSimplicialComplex = PreAbstractSimplicialComplex.simplex V) ∨
        ∃ v ∈ K.toPreAbstractSimplicialComplex.vertices,
          Papers.arxiv_2303_11984.IsVertexDecomposable
            (K.toPreAbstractSimplicialComplex.deletion {v}) ∧
          Papers.arxiv_2303_11984.IsVertexDecomposable
            (K.toPreAbstractSimplicialComplex.link {v}) ∧
          ∀ σ, (K.toPreAbstractSimplicialComplex.link {v}).IsMaximalSimplex σ →
            ¬ (K.toPreAbstractSimplicialComplex.deletion {v}).IsMaximalSimplex σ :=
  Papers.arxiv_2303_11984.isVertexDecomposable_iff

/-- Exact equivalence between
`Papers.arxiv_2303_11984.AbstractSimplicialComplex.IsVertexDecomposable` and
`AbstractSimplicialComplex.IsVertexDecomposable` from `PaperLib`. -/
theorem AbstractSimplicialComplex.isVertexDecomposable_iff_paperLib
    {K : AbstractSimplicialComplex ι} :
    Papers.arxiv_2303_11984.AbstractSimplicialComplex.IsVertexDecomposable K ↔
      _root_.AbstractSimplicialComplex.IsVertexDecomposable K :=
  (Papers.arxiv_2303_11984.isVertexDecomposable_iff_paperLib).trans
    (_root_.AbstractSimplicialComplex.toPreAbstractSimplicialComplex_isVertexDecomposable K)

/-- The underlying precomplex of `K` is vertex-decomposable iff `K` is. -/
@[simp, grind =] theorem toPreAbstractSimplicialComplex_isVertexDecomposable
    (K : AbstractSimplicialComplex ι) :
    Papers.arxiv_2303_11984.IsVertexDecomposable K.toPreAbstractSimplicialComplex ↔
      AbstractSimplicialComplex.IsVertexDecomposable K := Iff.rfl

end VertexDecomposable

end Papers.arxiv_2303_11984
