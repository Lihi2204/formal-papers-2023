module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, "The
   Dijkgraaf-Witten invariant is a partial case of the photography method", arXiv:2309.01735,
   https://arxiv.org/abs/2309.01735. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01735.Pachner23Coloring

/-!
# Invariance of Dijkgraaf--Witten State Sums under Pachner 2-3 Moves

This module formalizes the Pachner 2-3 move invariance of the 3-dimensional Dijkgraaf--Witten
state sum from Section 3 of Vassily Olegovich
Manturov, *"The Dijkgraaf-Witten invariant is a partial case of the photography method"*
(`arXiv:2309.01735`).

## Main declarations

- `Papers.arxiv_2309_01735.boltzmannWeight_pachner23_eq`:
  term-by-term Boltzmann weight invariance under restriction along a Pachner 2-3 move.
- `Papers.arxiv_2309_01735.dijkgraafWittenStateSum_eq_of_isPachner23Move`:
  invariance of `dijkgraafWittenStateSum` under Pachner 2-3 moves.

## Source correspondence

- `\label{sec:main}`, `\label{fig:Pachner}`
  (`DW-photography-3.tex`, lines 569--616):
  `boltzmannWeight_pachner23_eq`, `dijkgraafWittenStateSum_eq_of_isPachner23Move`.

## Formalization Notes

None.
-/

public section

open AbstractSimplicialComplex Finset

namespace Papers.arxiv_2309_01735

section Pachner23Invariance

universe u v w r

private lemma fin5_mem_134_of_not_avoid (a b d : Fin 5)
    (h1 : ¬(a ≠ 1 ∧ b ≠ 1 ∧ d ≠ 1)) (h3 : ¬(a ≠ 3 ∧ b ≠ 3 ∧ d ≠ 3))
    (h4 : ¬(a ≠ 4 ∧ b ≠ 4 ∧ d ≠ 4)) :
    a ∈ ({1, 3, 4} : Finset (Fin 5)) ∧ b ∈ ({1, 3, 4} : Finset (Fin 5)) ∧
      d ∈ ({1, 3, 4} : Finset (Fin 5)) := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all

private def pullbackFiveVertexColoring {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₂ G) : FlatColoring (⊤ : AbstractSimplicialComplex (Fin 5)) G where
  toFun e := φ.eval (fiveVertex_edge_mem_right hm e.1.1 e.1.2)
  isFlat := by
    rw [isFlatEdgeColoring_def]
    refine ⟨fun {a} {b} {d} _ _ _ _ ↦ ?_, fun _ _ ↦ φ.eval_symm _ _⟩
    by_cases h1 : a ≠ 1 ∧ b ≠ 1 ∧ d ≠ 1
    · exact φ.eval_triangle _ _ _ (fiveVertex_tri_mem_right hm 1 (by decide) h1)
    by_cases h3 : a ≠ 3 ∧ b ≠ 3 ∧ d ≠ 3
    · exact φ.eval_triangle _ _ _ (fiveVertex_tri_mem_right hm 3 (by decide) h3)
    by_cases h4 : a ≠ 4 ∧ b ≠ 4 ∧ d ≠ 4
    · exact φ.eval_triangle _ _ _ (fiveVertex_tri_mem_right hm 4 (by decide) h4)
    have h013 := φ.eval_triangle
      (fiveVertex_edge_mem_right hm 0 1) (fiveVertex_edge_mem_right hm 1 3)
      (fiveVertex_edge_mem_right hm 0 3) (fiveVertex_tri_mem_right hm 4 (by decide) (by decide))
    have h014 := φ.eval_triangle
      (fiveVertex_edge_mem_right hm 0 1) (fiveVertex_edge_mem_right hm 1 4)
      (fiveVertex_edge_mem_right hm 0 4) (fiveVertex_tri_mem_right hm 3 (by decide) (by decide))
    have h034 := φ.eval_triangle
      (fiveVertex_edge_mem_right hm 0 3) (fiveVertex_edge_mem_right hm 3 4)
      (fiveVertex_edge_mem_right hm 0 4) (fiveVertex_tri_mem_right hm 1 (by decide) (by decide))
    have h134_rel : φ.eval (fiveVertex_edge_mem_right hm 1 4) =
        φ.eval (fiveVertex_edge_mem_right hm 1 3) *
          φ.eval (fiveVertex_edge_mem_right hm 3 4) := by
      have heq : φ.eval (fiveVertex_edge_mem_right hm 0 1) *
          φ.eval (fiveVertex_edge_mem_right hm 1 4) =
          φ.eval (fiveVertex_edge_mem_right hm 0 1) *
            (φ.eval (fiveVertex_edge_mem_right hm 1 3) *
              φ.eval (fiveVertex_edge_mem_right hm 3 4)) := by
        rw [← mul_assoc, ← h013, ← h034, ← h014]
      exact mul_left_cancel heq
    obtain ⟨ha, hb, hd⟩ := fin5_mem_134_of_not_avoid a b d h1 h3 h4
    exact flat_on_three_vertices (fun p q ↦ φ.eval (fiveVertex_edge_mem_right hm p q)) 1 3 4
      (φ.eval_self (v 1) _) (φ.eval_self (v 3) _) (φ.eval_self (v 4) _)
      (φ.eval_symm _ _) (φ.eval_symm _ _) (φ.eval_symm _ _) h134_rel ha hb hd

private lemma pullbackFiveVertexColoring_eval {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₂ G) {a b : Fin 5}
    (hab : ({a, b} : Finset (Fin 5)) ∈ (⊤ : AbstractSimplicialComplex (Fin 5))) :
    (pullbackFiveVertexColoring hm φ).eval hab =
      φ.eval (fiveVertex_edge_mem_right hm a b) := by
  rw [FlatColoring.eval_def]
  rfl

private def topSimplexCell5 : RealizationCell (⊤ : AbstractSimplicialComplex (Fin 5)) 4 :=
  ⟨⟨Finset.univ, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty⟩,
    Finset.card_fin 5⟩

private lemma topSimplexCell5_vertexEmbedding (k : Fin 5) :
    topSimplexCell5.vertexEmbedding k = k :=
  congrFun (vertexEmbedding_eq_of_strictMono_mem topSimplexCell5 strictMono_id
    (fun _ ↦ Finset.mem_univ _)) k

private lemma topSimplexCell5_face_vertexEmbedding (k : Fin 5) :
    ⇑(topSimplexCell5.face k).vertexEmbedding = ⇑(Fin.succAboveOrderEmb k) := by
  apply vertexEmbedding_eq_comp_of_set_eq
  rw [RealizationCell.face_val]
  ext x
  change x ∈ Finset.univ.erase (topSimplexCell5.vertexEmbedding k) ↔ _
  rw [topSimplexCell5_vertexEmbedding k]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
  exact ⟨fun h ↦ Fin.exists_succAbove_eq h, fun ⟨j, hj⟩ ↦ hj ▸ k.succAbove_ne j⟩

private lemma simplexWeight_fiveVertex_eq {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} {A : Type w} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (α : (Fin 3 → G) → A) (φ : FlatColoring K₂ G) (k : Fin 5)
    (σ : RealizationCell K₂ 3) (hσ : σ.1.1 = fiveVertexFaceSet v k) :
    simplexWeight α σ φ =
      simplexWeight α (topSimplexCell5.face k) (pullbackFiveVertexColoring hm φ) := by
  have hσ_emb : ⇑σ.vertexEmbedding = ⇑((Fin.succAboveOrderEmb k).trans v) :=
    vertexEmbedding_eq_comp_of_set_eq σ _ (hσ.trans (fiveVertexFaceSet_eq_image_succAbove v k))
  rw [simplexWeight_def, simplexWeight_def]
  congr 1
  ext i
  simp only [simplexEdgeTuple_apply, pullbackFiveVertexColoring_eval]
  have hv0 : σ.vertexEmbedding i.castSucc =
      v ((topSimplexCell5.face k).vertexEmbedding i.castSucc) := by
    rw [congrFun hσ_emb i.castSucc, congrFun (topSimplexCell5_face_vertexEmbedding k) i.castSucc]
    rfl
  have hv1 : σ.vertexEmbedding i.succ =
      v ((topSimplexCell5.face k).vertexEmbedding i.succ) := by
    rw [congrFun hσ_emb i.succ, congrFun (topSimplexCell5_face_vertexEmbedding k) i.succ]
    rfl
  exact φ.eval_congr hv0 hv1 _ _

private lemma simplexWeight_fiveVertex_left_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} {A : Type w} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (α : (Fin 3 → G) → A) (φ : FlatColoring K₂ G) (k : Fin 5)
    (σ : RealizationCell K₁ 3) (hσ : σ.1.1 = fiveVertexFaceSet v k) :
    simplexWeight α σ (pachner23Restrict hm φ) =
      simplexWeight α (topSimplexCell5.face k) (pullbackFiveVertexColoring hm φ) := by
  have hσ_emb : ⇑σ.vertexEmbedding = ⇑((Fin.succAboveOrderEmb k).trans v) :=
    vertexEmbedding_eq_comp_of_set_eq σ _ (hσ.trans (fiveVertexFaceSet_eq_image_succAbove v k))
  rw [simplexWeight_def, simplexWeight_def]
  congr 1
  ext i
  simp only [simplexEdgeTuple_apply, pachner23Restrict_eval, pullbackFiveVertexColoring_eval]
  have hv0 : σ.vertexEmbedding i.castSucc =
      v ((topSimplexCell5.face k).vertexEmbedding i.castSucc) := by
    rw [congrFun hσ_emb i.castSucc, congrFun (topSimplexCell5_face_vertexEmbedding k) i.castSucc]
    rfl
  have hv1 : σ.vertexEmbedding i.succ =
      v ((topSimplexCell5.face k).vertexEmbedding i.succ) := by
    rw [congrFun hσ_emb i.succ, congrFun (topSimplexCell5_face_vertexEmbedding k) i.succ]
    rfl
  exact φ.eval_congr hv0 hv1 _ _

/-- **Boltzmann weight invariance under a Pachner 2-3 move**: restricting a flat $G$-coloring
$\phi_2$ on $K_2$ to $K_1$ preserves the Boltzmann weight whenever $\alpha$ is a group $3$-cocycle.
-/
theorem boltzmannWeight_pachner23_eq {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} {A : Type w} [Group G] [CommGroup A]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    {α : (Fin 3 → G) → A} (hα : IsGroupCocycle 3 α) (φ : FlatColoring K₂ G) :
    boltzmannWeight K₁ c₁ α (pachner23Restrict hm φ) = boltzmannWeight K₂ c₂ α φ := by
  classical
  rw [boltzmannWeight_def, boltzmannWeight_def]
  let S₁ : Finset (Finset ι) := {fiveVertexFaceSet v 0, fiveVertexFaceSet v 2}
  let S₂ : Finset (Finset ι) :=
    {fiveVertexFaceSet v 1, fiveVertexFaceSet v 3, fiveVertexFaceSet v 4}
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun σ : RealizationCell K₁ 3 ↦ σ.1.1 ∈ S₁),
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun σ : RealizationCell K₂ 3 ↦ σ.1.1 ∈ S₂)]
  congr 1
  · let cell₁ : Fin 5 → RealizationCell K₁ 3 := fun k ↦
      if hk : k ∈ ({0, 2} : Finset (Fin 5)) then
        ⟨⟨fiveVertexFaceSet v k, hm.left_mem k hk⟩, fiveVertexFaceSet_card v k⟩
      else ⟨⟨fiveVertexFaceSet v 0, hm.left_mem 0 (by decide)⟩, fiveVertexFaceSet_card v 0⟩
    let cell₂ : Fin 5 → RealizationCell K₂ 3 := fun k ↦
      if hk : k ∈ ({1, 3, 4} : Finset (Fin 5)) then
        ⟨⟨fiveVertexFaceSet v k, hm.right_mem k hk⟩, fiveVertexFaceSet_card v k⟩
      else ⟨⟨fiveVertexFaceSet v 1, hm.right_mem 1 (by decide)⟩, fiveVertexFaceSet_card v 1⟩
    have hL : (∏ σ ∈ Finset.univ.filter (fun σ : RealizationCell K₁ 3 ↦ σ.1.1 ∈ S₁),
        simplexWeight α σ (pachner23Restrict hm φ) ^ c₁ σ) =
        simplexWeight α (cell₁ 0) (pachner23Restrict hm φ) ^ ε *
          simplexWeight α (cell₁ 2) (pachner23Restrict hm φ) ^ ε := by
      have hbij : (∏ σ ∈ Finset.univ.filter (fun σ : RealizationCell K₁ 3 ↦ σ.1.1 ∈ S₁),
          simplexWeight α σ (pachner23Restrict hm φ) ^ c₁ σ) =
          ∏ k ∈ ({0, 2} : Finset (Fin 5)),
            simplexWeight α (cell₁ k) (pachner23Restrict hm φ) ^ c₁ (cell₁ k) := by
        refine Finset.prod_bij (fun σ _ ↦ if σ.1.1 = fiveVertexFaceSet v 0 then (0 : Fin 5) else 2)
          ?_ ?_ ?_ ?_
        · intro σ hσ
          have hmS : σ.1.1 ∈ S₁ := (Finset.mem_filter.mp hσ).2
          simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hmS
          rcases hmS with h | h <;> simp [h, (fiveVertexFaceSet_injective v).ne]
        · intro σ₁ hσ₁ σ₂ hσ₂ heq
          have hm₁ : σ₁.1.1 ∈ S₁ := (Finset.mem_filter.mp hσ₁).2
          have hm₂ : σ₂.1.1 ∈ S₁ := (Finset.mem_filter.mp hσ₂).2
          simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
          apply RealizationCell.ext
          rcases hm₁ with h₁ | h₁ <;> rcases hm₂ with h₂ | h₂
          · exact h₁.trans h₂.symm
          · exfalso; simp [h₁, h₂, (fiveVertexFaceSet_injective v).ne] at heq
          · exfalso; simp [h₁, h₂, (fiveVertexFaceSet_injective v).ne] at heq
          · exact h₁.trans h₂.symm
        · intro k hk
          refine ⟨cell₁ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> simp [cell₁, S₁]
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> simp [cell₁, (fiveVertexFaceSet_injective v).ne]
        · intro σ hσ
          have hmS : σ.1.1 ∈ S₁ := (Finset.mem_filter.mp hσ).2
          simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hmS
          have hcell : σ = cell₁ (if σ.1.1 = fiveVertexFaceSet v 0 then (0 : Fin 5) else 2) := by
            apply RealizationCell.ext
            rcases hmS with h | h <;> simp [h, cell₁, (fiveVertexFaceSet_injective v).ne]
          rw [← hcell]
      rw [hbij, Finset.prod_pair (by decide : (0 : Fin 5) ≠ 2),
        hm.chain_left (cell₁ 0) 0 (by decide) (by simp [cell₁]),
        hm.chain_left (cell₁ 2) 2 (by decide) (by simp [cell₁])]
    have hR : (∏ σ ∈ Finset.univ.filter (fun σ : RealizationCell K₂ 3 ↦ σ.1.1 ∈ S₂),
        simplexWeight α σ φ ^ c₂ σ) =
        simplexWeight α (cell₂ 1) φ ^ ε * simplexWeight α (cell₂ 3) φ ^ ε *
          simplexWeight α (cell₂ 4) φ ^ (-ε) := by
      have hbij : (∏ σ ∈ Finset.univ.filter (fun σ : RealizationCell K₂ 3 ↦ σ.1.1 ∈ S₂),
          simplexWeight α σ φ ^ c₂ σ) =
          ∏ k ∈ ({1, 3, 4} : Finset (Fin 5)),
            simplexWeight α (cell₂ k) φ ^ c₂ (cell₂ k) := by
        refine Finset.prod_bij (fun σ _ ↦
            if σ.1.1 = fiveVertexFaceSet v 1 then (1 : Fin 5)
            else if σ.1.1 = fiveVertexFaceSet v 3 then 3 else 4) ?_ ?_ ?_ ?_
        · intro σ hσ
          have hmS : σ.1.1 ∈ S₂ := (Finset.mem_filter.mp hσ).2
          simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hmS
          rcases hmS with h | h | h <;> simp [h, (fiveVertexFaceSet_injective v).ne]
        · intro σ₁ hσ₁ σ₂ hσ₂ heq
          have hm₁ : σ₁.1.1 ∈ S₂ := (Finset.mem_filter.mp hσ₁).2
          have hm₂ : σ₂.1.1 ∈ S₂ := (Finset.mem_filter.mp hσ₂).2
          simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
          apply RealizationCell.ext
          rcases hm₁ with h₁ | h₁ | h₁ <;> rcases hm₂ with h₂ | h₂ | h₂
          all_goals
            first
            | exact h₁.trans h₂.symm
            | (exfalso; simp [h₁, h₂, (fiveVertexFaceSet_injective v).ne] at heq)
        · intro k hk
          refine ⟨cell₂ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl | rfl <;> simp [cell₂, S₂]
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl | rfl <;> simp [cell₂, (fiveVertexFaceSet_injective v).ne]
        · intro σ hσ
          have hmS : σ.1.1 ∈ S₂ := (Finset.mem_filter.mp hσ).2
          simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hmS
          have hcell : σ = cell₂ (if σ.1.1 = fiveVertexFaceSet v 1 then (1 : Fin 5)
              else if σ.1.1 = fiveVertexFaceSet v 3 then 3 else 4) := by
            apply RealizationCell.ext
            rcases hmS with h | h | h <;>
              simp [h, cell₂, (fiveVertexFaceSet_injective v).ne]
          rw [← hcell]
      rw [hbij, Finset.prod_insert (by decide : (1 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
        Finset.prod_pair (by decide : (3 : Fin 5) ≠ 4),
        hm.chain_right (cell₂ 1) 1 (by decide) (by simp [cell₂]),
        hm.chain_right (cell₂ 3) 3 (by decide) (by simp [cell₂]),
        hm.chain_right (cell₂ 4) 4 (by decide) (by simp [cell₂])]
      norm_num [mul_assoc]
    rw [hL, hR,
      simplexWeight_fiveVertex_left_eq hm α φ 0 (cell₁ 0) (by simp [cell₁]),
      simplexWeight_fiveVertex_left_eq hm α φ 2 (cell₁ 2) (by simp [cell₁]),
      simplexWeight_fiveVertex_eq hm α φ 1 (cell₂ 1) (by simp [cell₂]),
      simplexWeight_fiveVertex_eq hm α φ 3 (cell₂ 3) (by simp [cell₂]),
      simplexWeight_fiveVertex_eq hm α φ 4 (cell₂ 4) (by simp [cell₂])]
    have hcoc := prod_face_simplexWeight_eq_one hα topSimplexCell5
      (pullbackFiveVertexColoring hm φ)
    rw [Fin.prod_univ_five] at hcoc
    have hcoc' :
        simplexWeight α (topSimplexCell5.face 0) (pullbackFiveVertexColoring hm φ) *
          (simplexWeight α (topSimplexCell5.face 1) (pullbackFiveVertexColoring hm φ))⁻¹ *
          simplexWeight α (topSimplexCell5.face 2) (pullbackFiveVertexColoring hm φ) *
          (simplexWeight α (topSimplexCell5.face 3) (pullbackFiveVertexColoring hm φ))⁻¹ *
          simplexWeight α (topSimplexCell5.face 4) (pullbackFiveVertexColoring hm φ) = 1 := by
      simpa [show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
        show (-1 : ℤ) ^ 2 = 1 by decide, show (-1 : ℤ) ^ 3 = -1 by decide,
        show (-1 : ℤ) ^ 4 = 1 by decide, mul_assoc] using hcoc
    have hpow := congrArg (fun x : A ↦ x ^ ε) hcoc'
    simp only [one_zpow, mul_zpow, inv_zpow] at hpow
    calc
      simplexWeight α (topSimplexCell5.face 0) (pullbackFiveVertexColoring hm φ) ^ ε *
          simplexWeight α (topSimplexCell5.face 2) (pullbackFiveVertexColoring hm φ) ^ ε
        = simplexWeight α (topSimplexCell5.face 0) (pullbackFiveVertexColoring hm φ) ^ ε *
            simplexWeight α (topSimplexCell5.face 2) (pullbackFiveVertexColoring hm φ) ^ ε *
            1 := (mul_one _).symm
      _ = simplexWeight α (topSimplexCell5.face 0) (pullbackFiveVertexColoring hm φ) ^ ε *
            simplexWeight α (topSimplexCell5.face 2) (pullbackFiveVertexColoring hm φ) ^ ε *
            (simplexWeight α (topSimplexCell5.face 1) (pullbackFiveVertexColoring hm φ) ^ ε *
              (simplexWeight α (topSimplexCell5.face 1) (pullbackFiveVertexColoring hm φ) ^ ε)⁻¹ *
              (simplexWeight α (topSimplexCell5.face 3) (pullbackFiveVertexColoring hm φ) ^ ε *
                (simplexWeight α (topSimplexCell5.face 3)
                  (pullbackFiveVertexColoring hm φ) ^ ε)⁻¹) *
              (simplexWeight α (topSimplexCell5.face 4) (pullbackFiveVertexColoring hm φ) ^ ε *
                (simplexWeight α (topSimplexCell5.face 4)
                  (pullbackFiveVertexColoring hm φ) ^ ε)⁻¹)) := by
          simp
      _ = (simplexWeight α (topSimplexCell5.face 0) (pullbackFiveVertexColoring hm φ) ^ ε *
            (simplexWeight α (topSimplexCell5.face 1) (pullbackFiveVertexColoring hm φ) ^ ε)⁻¹ *
            simplexWeight α (topSimplexCell5.face 2) (pullbackFiveVertexColoring hm φ) ^ ε *
            (simplexWeight α (topSimplexCell5.face 3) (pullbackFiveVertexColoring hm φ) ^ ε)⁻¹ *
            simplexWeight α (topSimplexCell5.face 4) (pullbackFiveVertexColoring hm φ) ^ ε) *
            (simplexWeight α (topSimplexCell5.face 1) (pullbackFiveVertexColoring hm φ) ^ ε *
              simplexWeight α (topSimplexCell5.face 3) (pullbackFiveVertexColoring hm φ) ^ ε *
              (simplexWeight α (topSimplexCell5.face 4)
                (pullbackFiveVertexColoring hm φ) ^ ε)⁻¹) := by
          ac_rfl
      _ = simplexWeight α (topSimplexCell5.face 1) (pullbackFiveVertexColoring hm φ) ^ ε *
            simplexWeight α (topSimplexCell5.face 3) (pullbackFiveVertexColoring hm φ) ^ ε *
            (simplexWeight α (topSimplexCell5.face 4) (pullbackFiveVertexColoring hm φ) ^ ε)⁻¹ := by
          rw [hpow, one_mul]
      _ = simplexWeight α (topSimplexCell5.face 1) (pullbackFiveVertexColoring hm φ) ^ ε *
            simplexWeight α (topSimplexCell5.face 3) (pullbackFiveVertexColoring hm φ) ^ ε *
            simplexWeight α (topSimplexCell5.face 4) (pullbackFiveVertexColoring hm φ) ^ (-ε) := by
          rw [← zpow_neg]
  · refine Finset.prod_bij
      (fun (σ : RealizationCell K₁ 3)
          (hσ : σ ∈ Finset.univ.filter (fun σ : RealizationCell K₁ 3 ↦ σ.1.1 ∉ S₁)) ↦
        (⟨⟨σ.1.1, ((hm.cells_iff σ.1.1 σ.2).mp ⟨σ.1.2, (Finset.mem_filter.mp hσ).2⟩).1⟩, σ.2⟩ :
          RealizationCell K₂ 3)) ?_ ?_ ?_ ?_
    · intro σ hσ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((hm.cells_iff σ.1.1 σ.2).mp ⟨σ.1.2, (Finset.mem_filter.mp hσ).2⟩).2⟩
    · intro σ₁ _ σ₂ _ heq
      apply RealizationCell.ext
      exact congrArg (fun x ↦ x.1.1) heq
    · intro σ₂ hσ₂
      have hm₂ := (Finset.mem_filter.mp hσ₂).2
      have hm₁ := ((hm.cells_iff σ₂.1.1 σ₂.2).mpr ⟨σ₂.1.2, hm₂⟩)
      refine ⟨⟨⟨σ₂.1.1, hm₁.1⟩, σ₂.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₁.2⟩, ?_⟩
      exact RealizationCell.ext rfl
    · intro σ hσ
      let σ₂ : RealizationCell K₂ 3 :=
        ⟨⟨σ.1.1, ((hm.cells_iff σ.1.1 σ.2).mp ⟨σ.1.2, (Finset.mem_filter.mp hσ).2⟩).1⟩, σ.2⟩
      have hc : c₁ σ = c₂ σ₂ := hm.chain_ext σ σ₂ rfl (Finset.mem_filter.mp hσ).2
      have hw : simplexWeight α σ (pachner23Restrict hm φ) = simplexWeight α σ₂ φ := by
        rw [simplexWeight_def, simplexWeight_def]
        congr 1
        ext i
        simp only [simplexEdgeTuple_apply, pachner23Restrict_eval]
        have hv_eq : ⇑σ.vertexEmbedding = ⇑σ₂.vertexEmbedding :=
          vertexEmbedding_eq_of_set_eq σ σ₂ rfl
        exact φ.eval_congr (congrFun hv_eq i.castSucc) (congrFun hv_eq i.succ) _ _
      rw [hc, hw]

/-- **Invariance of the 3-dimensional Dijkgraaf--Witten state sum under Pachner 2-3 moves**:
the vertex count is unchanged and the flat-coloring bijection preserves each Boltzmann weight via
the 3-cocycle identity. -/
theorem dijkgraafWittenStateSum_eq_of_isPachner23Move {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} {A : Type w} {R : Type r}
    [Group G] [Fintype G] [CommGroup A] [Field R]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    {α : (Fin 3 → G) → A} (hα : IsGroupCocycle 3 α) (χ : A →* R) :
    dijkgraafWittenStateSum K₁ c₁ α χ = dijkgraafWittenStateSum K₂ c₂ α χ := by
  classical
  rw [dijkgraafWittenStateSum_def, dijkgraafWittenStateSum_def,
    dijkgraafWittenUnnormalized_def, dijkgraafWittenUnnormalized_def]
  simp only [vertexCount_eq_card]
  congr 1
  rw [← Equiv.sum_comp (pachner23FlatColoringEquiv hm)]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  have hrestr : pachner23Restrict hm (pachner23FlatColoringEquiv hm φ) = φ := by
    rw [← pachner23FlatColoringEquiv_symm_apply]
    exact (pachner23FlatColoringEquiv hm).left_inv φ
  rw [← boltzmannWeight_pachner23_eq hm hα (pachner23FlatColoringEquiv hm φ), hrestr]

end Pachner23Invariance

end Papers.arxiv_2309_01735
