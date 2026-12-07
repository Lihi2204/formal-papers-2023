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

- Section 3 / Figure 1 (`DW-photography-3.tex`, lines 569--616):
  `boltzmannWeight_pachner23_eq`, `dijkgraafWittenStateSum_eq_of_isPachner23Move`.

## Formalization Notes

None.
-/

public section

open AbstractSimplicialComplex Finset

namespace Papers.arxiv_2309_01735

section Pachner23Invariance

universe u v w r

private lemma exists_equator_avoiding_pair' (p q a b : Fin 5) :
    ∃ k : Fin 5, k ∉ ({p, q} : Finset (Fin 5)) ∧ a ≠ k ∧ b ≠ k := by
  have hne : ((Finset.univ \ ({p, q} : Finset (Fin 5))) \ ({a, b} : Finset (Fin 5))).Nonempty := by
    rw [← Finset.card_pos]
    have h1 : (Finset.univ \ ({p, q} : Finset (Fin 5))).card ≥ 3 := by
      have hcard := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 5)) {p, q}
      have hinter : (Finset.univ ∩ ({p, q} : Finset (Fin 5))).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
      have huniv : (Finset.univ : Finset (Fin 5)).card = 5 := Finset.card_fin 5
      omega
    have h2 : (((Finset.univ \ ({p, q} : Finset (Fin 5))) ∩ ({a, b} : Finset (Fin 5)))).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    have hcard := Finset.card_sdiff_add_card_inter
      (Finset.univ \ ({p, q} : Finset (Fin 5))) ({a, b} : Finset (Fin 5))
    omega
  obtain ⟨k, hk⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, (Finset.mem_sdiff.mp hk.1).2, Ne.symm hk.2.1, Ne.symm hk.2.2⟩

private def pullbackFiveVertexColoring {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    (φ : FlatColoring K₂ G) : FlatColoring (⊤ : AbstractSimplicialComplex (Fin 5)) G where
  toFun e := φ.eval (fiveVertex_edge_mem_right hm e.1.1 e.1.2)
  isFlat := by
    rw [isFlatEdgeColoring_def]
    refine ⟨fun {a} {b} {d} _ _ _ _ ↦ ?_, fun _ _ ↦ φ.eval_symm _ _⟩
    by_cases hex : ∃ k : Fin 5, k ∉ ({p, q} : Finset (Fin 5)) ∧ a ≠ k ∧ b ≠ k ∧ d ≠ k
    · obtain ⟨k, hk, hak, hbk, hdk⟩ := hex
      exact φ.eval_triangle _ _ _ (fiveVertex_tri_mem_right hm k hk ⟨hak, hbk, hdk⟩)
    · have ha : a ∉ ({p, q} : Finset (Fin 5)) := by
        intro hapq
        have ⟨k, hk, hbk, hdk⟩ := exists_equator_avoiding_pair' p q b d
        exact hex ⟨k, hk, fun h ↦ hk (h ▸ hapq), hbk, hdk⟩
      have hb : b ∉ ({p, q} : Finset (Fin 5)) := by
        intro hbpq
        have ⟨k, hk, hak, hdk⟩ := exists_equator_avoiding_pair' p q a d
        exact hex ⟨k, hk, hak, fun h ↦ hk (h ▸ hbpq), hdk⟩
      have hd : d ∉ ({p, q} : Finset (Fin 5)) := by
        intro hdpq
        have ⟨k, hk, hak, hbk⟩ := exists_equator_avoiding_pair' p q a b
        exact hex ⟨k, hk, hak, hbk, fun h ↦ hk (h ▸ hdpq)⟩
      obtain ⟨k₁, hk₁, ha1, hb1⟩ := exists_equator_avoiding_pair' p q a b
      obtain ⟨k₂, hk₂, hb2, hd2⟩ := exists_equator_avoiding_pair' p q b d
      obtain ⟨k₃, hk₃, ha3, hd3⟩ := exists_equator_avoiding_pair' p q a d
      have hp1 : p ≠ k₁ := fun h ↦ hk₁ (h ▸ by simp)
      have hp2 : p ≠ k₂ := fun h ↦ hk₂ (h ▸ by simp)
      have hp3 : p ≠ k₃ := fun h ↦ hk₃ (h ▸ by simp)
      have tpab := φ.eval_triangle (fiveVertex_edge_mem_right hm p a)
        (fiveVertex_edge_mem_right hm a b) (fiveVertex_edge_mem_right hm p b)
        (fiveVertex_tri_mem_right hm k₁ hk₁ ⟨hp1, ha1, hb1⟩)
      have tpbd := φ.eval_triangle (fiveVertex_edge_mem_right hm p b)
        (fiveVertex_edge_mem_right hm b d) (fiveVertex_edge_mem_right hm p d)
        (fiveVertex_tri_mem_right hm k₂ hk₂ ⟨hp2, hb2, hd2⟩)
      have tpad := φ.eval_triangle (fiveVertex_edge_mem_right hm p a)
        (fiveVertex_edge_mem_right hm a d) (fiveVertex_edge_mem_right hm p d)
        (fiveVertex_tri_mem_right hm k₃ hk₃ ⟨hp3, ha3, hd3⟩)
      have hmul : φ.eval (fiveVertex_edge_mem_right hm p a) *
            φ.eval (fiveVertex_edge_mem_right hm a d) =
          φ.eval (fiveVertex_edge_mem_right hm p a) *
            (φ.eval (fiveVertex_edge_mem_right hm a b) *
              φ.eval (fiveVertex_edge_mem_right hm b d)) := by
        rw [← mul_assoc, ← tpab, ← tpbd, ← tpad]
      exact mul_left_cancel hmul

private lemma pullbackFiveVertexColoring_eval {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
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
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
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
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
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
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    {α : (Fin 3 → G) → A} (hα : IsGroupCocycle 3 α) (φ : FlatColoring K₂ G) :
    boltzmannWeight K₁ c₁ α (pachner23Restrict hm φ) = boltzmannWeight K₂ c₂ α φ := by
  classical
  rw [boltzmannWeight_def, boltzmannWeight_def]
  let S₁ : Finset (Finset ι) := {fiveVertexFaceSet v p, fiveVertexFaceSet v q}
  let S₂ : Finset (Finset ι) :=
    (Finset.univ \ ({p, q} : Finset (Fin 5))).image (fiveVertexFaceSet v)
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun σ : RealizationCell K₁ 3 ↦ σ.1.1 ∈ S₁),
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun σ : RealizationCell K₂ 3 ↦ σ.1.1 ∈ S₂)]
  congr 1
  · let cell₁ : ∀ k ∈ ({p, q} : Finset (Fin 5)), RealizationCell K₁ 3 := fun k hk ↦
      ⟨⟨fiveVertexFaceSet v k, hm.left_mem k hk⟩, fiveVertexFaceSet_card v k⟩
    let cell₂ : ∀ k ∈ Finset.univ \ ({p, q} : Finset (Fin 5)), RealizationCell K₂ 3 :=
      fun k hk ↦ ⟨⟨fiveVertexFaceSet v k, hm.right_mem k (Finset.mem_sdiff.mp hk).2⟩,
        fiveVertexFaceSet_card v k⟩
    have hL : (∏ σ ∈ Finset.univ.filter (fun σ : RealizationCell K₁ 3 ↦ σ.1.1 ∈ S₁),
        simplexWeight α σ (pachner23Restrict hm φ) ^ c₁ σ) =
        ∏ k ∈ ({p, q} : Finset (Fin 5)),
          simplexWeight α (topSimplexCell5.face k) (pullbackFiveVertexColoring hm φ) ^
            ((-1 : ℤ) ^ (k : ℕ) * ε) := by
      symm
      refine Finset.prod_bij (fun k hk ↦ cell₁ k hk) ?_ ?_ ?_ ?_
      · intro k hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
        rcases hk with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
      · intro k₁ hk₁ k₂ hk₂ heq
        exact fiveVertexFaceSet_injective v (congrArg (fun x ↦ x.1.1) heq)
      · intro σ hσ
        have hmS : σ.1.1 ∈ S₁ := (Finset.mem_filter.mp hσ).2
        simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hmS
        rcases hmS with h | h
        · exact ⟨p, by simp, RealizationCell.ext h.symm⟩
        · exact ⟨q, by simp, RealizationCell.ext h.symm⟩
      · intro k hk
        rw [hm.chain_left (cell₁ k hk) k hk rfl,
          simplexWeight_fiveVertex_left_eq hm α φ k (cell₁ k hk) rfl]
    have hR : (∏ σ ∈ Finset.univ.filter (fun σ : RealizationCell K₂ 3 ↦ σ.1.1 ∈ S₂),
        simplexWeight α σ φ ^ c₂ σ) =
        ∏ k ∈ Finset.univ \ ({p, q} : Finset (Fin 5)),
          simplexWeight α (topSimplexCell5.face k) (pullbackFiveVertexColoring hm φ) ^
            (-((-1 : ℤ) ^ (k : ℕ)) * ε) := by
      symm
      refine Finset.prod_bij (fun k hk ↦ cell₂ k hk) ?_ ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hk⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        exact fiveVertexFaceSet_injective v (congrArg (fun x ↦ x.1.1) heq)
      · intro σ hσ
        obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hσ).2
        exact ⟨k, hk, RealizationCell.ext hkeq⟩
      · intro k hk
        rw [hm.chain_right (cell₂ k hk) k (Finset.mem_sdiff.mp hk).2 rfl,
          simplexWeight_fiveVertex_eq hm α φ k (cell₂ k hk) rfl]
    rw [hL, hR]
    apply eq_of_mul_inv_eq_one
    rw [← Finset.prod_inv_distrib]
    have hinv : ∀ k : Fin 5,
        (simplexWeight α (topSimplexCell5.face k) (pullbackFiveVertexColoring hm φ) ^
          (-((-1 : ℤ) ^ (k : ℕ)) * ε))⁻¹ =
        simplexWeight α (topSimplexCell5.face k) (pullbackFiveVertexColoring hm φ) ^
          ((-1 : ℤ) ^ (k : ℕ) * ε) := fun k ↦ by
      rw [← zpow_neg, neg_mul, neg_neg]
    simp_rw [hinv]
    rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ ({p, q} : Finset (Fin 5)))]
    have hcoc := prod_face_simplexWeight_eq_one hα topSimplexCell5
      (pullbackFiveVertexColoring hm φ)
    have hpow := congrArg (fun x : A ↦ x ^ ε) hcoc
    rw [one_zpow, ← Finset.prod_zpow] at hpow
    simpa [zpow_mul] using hpow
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
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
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

section BoundaryPreservation

private def inclTop {ι : Type u} {K : AbstractSimplicialComplex ι} {d : ℕ}
    (σ : RealizationCell K d) : RealizationCell (⊤ : AbstractSimplicialComplex ι) d :=
  ⟨⟨σ.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (Finset.card_pos.mp (by rw [σ.2]; omega))⟩, σ.2⟩

private lemma inclTop_injective {ι : Type u} {K : AbstractSimplicialComplex ι} {d : ℕ} :
    Function.Injective (inclTop (K := K) (d := d)) :=
  fun _ _ h ↦ RealizationCell.ext (congrArg (fun x ↦ x.1.1) h)

private lemma inclTop_face {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (σ : RealizationCell K (d + 1)) (j : Fin (d + 2)) :
    (inclTop σ).face j = inclTop (σ.face j) := by
  apply RealizationCell.ext
  have hemb : ⇑(inclTop σ).vertexEmbedding = ⇑σ.vertexEmbedding :=
    vertexEmbedding_eq_of_set_eq (inclTop σ) σ rfl
  change ((inclTop σ).face j).1.1 = (σ.face j).1.1
  rw [RealizationCell.face_val, RealizationCell.face_val, hemb]
  rfl

private noncomputable def pushTop {ι : Type u} (K : AbstractSimplicialComplex ι) (d : ℕ) :
    TauCeti.OrderedSimplicialChain K ℤ d →ₗ[ℤ]
      TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex ι) ℤ d :=
  Finsupp.linearCombination ℤ (fun σ ↦ Finsupp.single (inclTop σ) (1 : ℤ))

private lemma pushTop_apply {ι : Type u} (K : AbstractSimplicialComplex ι) (d : ℕ)
    (c : TauCeti.OrderedSimplicialChain K ℤ d) (σ : RealizationCell K d) :
    pushTop K d c (inclTop σ) = c σ := by
  classical
  change (Finsupp.linearCombination ℤ (fun τ ↦ Finsupp.single (inclTop τ) (1 : ℤ)) c)
      (inclTop σ) = c σ
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hne
    simp [inclTop_injective.ne hne]
  · intro hnot
    simp [Finsupp.notMem_support_iff.mp hnot]

private lemma pushTop_apply_of_notMem {ι : Type u} (K : AbstractSimplicialComplex ι) (d : ℕ)
    (c : TauCeti.OrderedSimplicialChain K ℤ d)
    (τ : RealizationCell (⊤ : AbstractSimplicialComplex ι) d) (hnot : τ.1.1 ∉ K) :
    pushTop K d c τ = 0 := by
  classical
  change (Finsupp.linearCombination ℤ (fun σ ↦ Finsupp.single (inclTop σ) (1 : ℤ)) c) τ = 0
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  have hne : inclTop σ ≠ τ := fun heq ↦ hnot (heq ▸ σ.1.2)
  simp [hne]

private lemma pushTop_injective {ι : Type u} (K : AbstractSimplicialComplex ι) (d : ℕ) :
    Function.Injective (pushTop K d) := by
  intro c₁ c₂ heq
  ext σ
  rw [← pushTop_apply K d c₁ σ, ← pushTop_apply K d c₂ σ, heq]

private lemma pushTop_boundary {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (d : ℕ) (c : TauCeti.OrderedSimplicialChain K ℤ (d + 1)) :
    pushTop K d (TauCeti.OrderedSimplicialChain.boundary ℤ d c) =
      TauCeti.OrderedSimplicialChain.boundary ℤ d (pushTop K (d + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single σ a =>
    simp only [pushTop, Finsupp.linearCombination_single, map_smul,
      TauCeti.OrderedSimplicialChain.boundary_single, map_sum, inclTop_face,
      smul_comm _ a, ← Finset.smul_sum]

/-- A Pachner 2-3 move preserves closedness of the oriented 3-chain:
`K₁.outBoundary ℤ 3 c₁ = 0 ↔ K₂.outBoundary ℤ 3 c₂ = 0`. -/
theorem outBoundary_eq_zero_iff_of_isPachner23Move {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε) :
    K₁.outBoundary ℤ 3 c₁ = 0 ↔ K₂.outBoundary ℤ 3 c₂ = 0 := by
  have heq : pushTop K₁ 3 c₁ - pushTop K₂ 3 c₂ =
      ε • TauCeti.OrderedSimplicialChain.boundary ℤ 3
        (Finsupp.single (fourSimplexTopCell v) 1) := by
    ext σ
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
      TauCeti.OrderedSimplicialChain.boundary_single, Finsupp.finsetSum_apply,
      Finsupp.single_apply]
    by_cases hfive : ∃ k : Fin 5, σ.1.1 = fiveVertexFaceSet v k
    · obtain ⟨k, hkeq⟩ := hfive
      have hσ_face : (fourSimplexTopCell v).face k = σ := by
        apply RealizationCell.ext
        have hemb := vertexEmbedding_eq_comp_of_set_eq (fourSimplexTopCell v) v
          (fourSimplexTopCell_val v)
        rw [RealizationCell.face_val, fourSimplexTopCell_val, congrFun hemb k, hkeq,
          fiveVertexFaceSet_def]
        ext x
        simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
        constructor
        · rintro ⟨hxne, i, rfl⟩
          exact ⟨i, fun hik ↦ hxne (congrArg v hik), rfl⟩
        · rintro ⟨i, hine, rfl⟩
          exact ⟨v.injective.ne hine, i, rfl⟩
      have hrhs : (∑ j : Fin 5, if (fourSimplexTopCell v).face j = σ then
          (-1 : ℤ) ^ (j : ℕ) else 0) = (-1 : ℤ) ^ (k : ℕ) := by
        rw [Finset.sum_eq_single k]
        · simp [hσ_face]
        · intro j _ hj
          simp only [ite_eq_right_iff]
          intro heqj
          exact absurd ((fourSimplexTopCell v).face_injective (heqj.trans hσ_face.symm)) hj
        · intro hk; exact absurd (Finset.mem_univ k) hk
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [hrhs]
      by_cases hpq : k ∈ ({p, q} : Finset (Fin 5))
      · let σ₁ : RealizationCell K₁ 3 := ⟨⟨σ.1.1, hkeq ▸ hm.left_mem k hpq⟩, σ.2⟩
        have h1 : pushTop K₁ 3 c₁ σ = (-1 : ℤ) ^ (k : ℕ) * ε := by
          have : inclTop σ₁ = σ := RealizationCell.ext rfl
          rw [← this, pushTop_apply, hm.chain_left σ₁ k hpq hkeq]
        have hnot2 : σ.1.1 ∉ K₂ := by
          intro hm2
          have hmem2 : σ.1.1 ∈ K₂ ∧
              σ.1.1 ∉ (Finset.univ \ ({p, q} : Finset (Fin 5))).image (fiveVertexFaceSet v) := by
            refine ⟨hm2, fun hmem ↦ ?_⟩
            obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
            exact (Finset.mem_sdiff.mp hj).2
              (fiveVertexFaceSet_injective v (hjeq.trans hkeq) ▸ hpq)
          have hmem1 := ((hm.cells_iff σ.1.1 σ.2).mpr hmem2).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem1
          rcases Finset.mem_insert.mp hpq with rfl | hq
          · exact hmem1.1 hkeq
          · rw [Finset.mem_singleton] at hq; subst hq; exact hmem1.2 hkeq
        rw [h1, pushTop_apply_of_notMem K₂ 3 c₂ σ hnot2, sub_zero, mul_comm]
      · let σ₂ : RealizationCell K₂ 3 := ⟨⟨σ.1.1, hkeq ▸ hm.right_mem k hpq⟩, σ.2⟩
        have h2 : pushTop K₂ 3 c₂ σ = -((-1 : ℤ) ^ (k : ℕ)) * ε := by
          have : inclTop σ₂ = σ := RealizationCell.ext rfl
          rw [← this, pushTop_apply, hm.chain_right σ₂ k hpq hkeq]
        have hnot1 : σ.1.1 ∉ K₁ := by
          intro hm1
          have hmem1 : σ.1.1 ∈ K₁ ∧
              σ.1.1 ∉ ({fiveVertexFaceSet v p, fiveVertexFaceSet v q} : Finset (Finset ι)) := by
            refine ⟨hm1, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h ↦ hpq ?_, fun h ↦ hpq ?_⟩
            · exact (fiveVertexFaceSet_injective v (hkeq.symm.trans h)) ▸ by simp
            · exact (fiveVertexFaceSet_injective v (hkeq.symm.trans h)) ▸ by simp
          have hmem2 := ((hm.cells_iff σ.1.1 σ.2).mp hmem1).2
          exact hmem2 (Finset.mem_image.mpr ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpq⟩,
            hkeq.symm⟩)
        rw [pushTop_apply_of_notMem K₁ 3 c₁ σ hnot1, h2, zero_sub, neg_mul, neg_neg, mul_comm]
    · have hrhs : (∑ j : Fin 5, if (fourSimplexTopCell v).face j = σ then
          (-1 : ℤ) ^ (j : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp only [ite_eq_right_iff]
        intro hfj
        apply absurd _ hfive
        refine ⟨j, ?_⟩
        have hemb := vertexEmbedding_eq_comp_of_set_eq (fourSimplexTopCell v) v
          (fourSimplexTopCell_val v)
        rw [← hfj, RealizationCell.face_val, fourSimplexTopCell_val, congrFun hemb j,
          fiveVertexFaceSet_def]
        ext x
        simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
        constructor
        · rintro ⟨hxne, i, rfl⟩
          exact ⟨i, fun hij ↦ hxne (congrArg v hij), rfl⟩
        · rintro ⟨i, hine, rfl⟩
          exact ⟨v.injective.ne hine, i, rfl⟩
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [hrhs, mul_zero]
      have hnotS1 :
          σ.1.1 ∉ ({fiveVertexFaceSet v p, fiveVertexFaceSet v q} : Finset (Finset ι)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hfive ⟨p, h⟩, fun h ↦ hfive ⟨q, h⟩⟩
      have hnotS2 : σ.1.1 ∉
          (Finset.univ \ ({p, q} : Finset (Fin 5))).image (fiveVertexFaceSet v) := by
        intro hmem
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
        exact hfive ⟨k, hk.symm⟩
      by_cases h1 : σ.1.1 ∈ K₁
      · have h2 := ((hm.cells_iff σ.1.1 σ.2).mp ⟨h1, hnotS1⟩).1
        let σ₁ : RealizationCell K₁ 3 := ⟨⟨σ.1.1, h1⟩, σ.2⟩
        let σ₂ : RealizationCell K₂ 3 := ⟨⟨σ.1.1, h2⟩, σ.2⟩
        have h1eq : inclTop σ₁ = σ := RealizationCell.ext rfl
        have h2eq : inclTop σ₂ = σ := RealizationCell.ext rfl
        rw [← h1eq, pushTop_apply, h1eq, ← h2eq, pushTop_apply, hm.chain_ext σ₁ σ₂ rfl hnotS1,
          sub_self]
      · have h2 : σ.1.1 ∉ K₂ := fun hm2 ↦ h1 ((hm.cells_iff σ.1.1 σ.2).mpr ⟨hm2, hnotS2⟩).1
        rw [pushTop_apply_of_notMem K₁ 3 c₁ σ h1, pushTop_apply_of_notMem K₂ 3 c₂ σ h2, sub_self]
  have hbdry : pushTop K₁ 2 (TauCeti.OrderedSimplicialChain.boundary ℤ 2 c₁) -
      pushTop K₂ 2 (TauCeti.OrderedSimplicialChain.boundary ℤ 2 c₂) = 0 := by
    rw [pushTop_boundary, pushTop_boundary, ← map_sub, heq, map_smul]
    have hbb := LinearMap.congr_fun
      (TauCeti.OrderedSimplicialChain.boundary_boundary
        (K := (⊤ : AbstractSimplicialComplex ι)) ℤ 2)
      (Finsupp.single (fourSimplexTopCell v) 1)
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at hbb
    rw [hbb, smul_zero]
  have hpush_eq : pushTop K₁ 2 (TauCeti.OrderedSimplicialChain.boundary ℤ 2 c₁) =
      pushTop K₂ 2 (TauCeti.OrderedSimplicialChain.boundary ℤ 2 c₂) :=
    sub_eq_zero.mp hbdry
  simp only [AbstractSimplicialComplex.outBoundary_succ]
  constructor
  · intro h1
    apply pushTop_injective K₂ 2
    rw [← hpush_eq, h1, map_zero, map_zero]
  · intro h2
    apply pushTop_injective K₁ 2
    rw [hpush_eq, h2, map_zero, map_zero]

end BoundaryPreservation

end Pachner23Invariance

end Papers.arxiv_2309_01735
