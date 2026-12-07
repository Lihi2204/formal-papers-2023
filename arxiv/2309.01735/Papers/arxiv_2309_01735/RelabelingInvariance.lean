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

import Mathlib.GroupTheory.Perm.Sign

/-!
# Vertex Relabeling Invariance of the Dijkgraaf--Witten State Sum

This module formalizes order-preserving (`IsOrderRelabeled`) and arbitrary bijective
(`IsRelabeled`) vertex-relabeling invariance of flat $G$-colorings, Boltzmann weights, closedness
of oriented 3-chains, and the 3-dimensional Dijkgraaf--Witten state sum for Section 2 and Section 3
of Vassily Olegovich Manturov, *"The Dijkgraaf-Witten invariant is a partial case of the
photography method"* (`arXiv:2309.01735`).

## Main declarations

- `Papers.arxiv_2309_01735.IsOrderRelabeled`,
  `Papers.arxiv_2309_01735.relabelFlatColoringEquiv`,
  `Papers.arxiv_2309_01735.boltzmannWeight_relabel_eq`,
  `Papers.arxiv_2309_01735.dijkgraafWittenStateSum_eq_of_isOrderRelabeled`:
  order-isomorphic vertex relabeling and state-sum invariance.
- `Papers.arxiv_2309_01735.relabelCellPerm`,
  `Papers.arxiv_2309_01735.IsRelabeled`,
  `Papers.arxiv_2309_01735.relabelAnyFlatColoringEquiv`,
  `Papers.arxiv_2309_01735.outBoundary_eq_zero_iff_of_isRelabeled`,
  `Papers.arxiv_2309_01735.boltzmannWeight_eq_of_isRelabeled`,
  `Papers.arxiv_2309_01735.dijkgraafWittenStateSum_eq_of_isRelabeled`:
  arbitrary vertex bijection relabeling (transforming cell orientations by the permutation sign of
  the induced vertex-order permutation), closedness preservation, and state-sum invariance for
  closed oriented 3-chains (`K₁.outBoundary ℤ 3 c₁ = 0`).

## Source correspondence

- Section 2 (`DW-photography-3.tex`, lines 537--556) and Section 3 (`DW-photography-3.tex`,
  lines 562--616).

## Formalization Notes

None.
-/

public section

open AbstractSimplicialComplex Finset

namespace Papers.arxiv_2309_01735

section OrderRelabeling

universe u₁ u₂ u₃ v w r

/-- Equivalence of two oriented `d`-dimensional simplicial complexes `(K₁, c₁)` and `(K₂, c₂)`
via an order isomorphism `e : ι₁ ≃o ι₂` of vertex types. -/
structure IsOrderRelabeled {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁] [LinearOrder ι₁]
    [DecidableEq ι₂] [LinearOrder ι₂] {d : ℕ}
    (K₁ : AbstractSimplicialComplex ι₁) (c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d)
    (K₂ : AbstractSimplicialComplex ι₂) (c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ d)
    (e : ι₁ ≃o ι₂) : Prop where
  /-- Faces of `K₂` are exact `e`-images of faces of `K₁`. -/
  faces_iff : ∀ σ : Finset ι₁, σ.image e ∈ K₂ ↔ σ ∈ K₁
  /-- Orientation coefficients agree along matching cells. -/
  chain_eq : ∀ (σ₁ : RealizationCell K₁ d) (σ₂ : RealizationCell K₂ d),
    σ₂.1.1 = σ₁.1.1.image e → c₁ σ₁ = c₂ σ₂

private lemma image_symm_image_equiv {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁]
    [DecidableEq ι₂] (e : ι₁ ≃ ι₂) (τ : Finset ι₂) : (τ.image e.symm).image e = τ := by
  ext x
  simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ h ▸ by simpa using hz,
    fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩

private lemma image_pair_fn {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (a b : α) : ({a, b} : Finset α).image f = {f a, f b} := by simp

private lemma isOrderRelabeled_mem_symm {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁]
    [LinearOrder ι₁] [DecidableEq ι₂] [LinearOrder ι₂] {d : ℕ}
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ d}
    {e : ι₁ ≃o ι₂} (h : IsOrderRelabeled K₁ c₁ K₂ c₂ e) {τ : Finset ι₂} :
    τ ∈ K₂ → τ.image e.symm ∈ K₁ := fun hτ ↦ by
  have heq : (τ.image e.symm).image e = τ := image_symm_image_equiv e.toEquiv τ
  exact (h.faces_iff (τ.image e.symm)).mp (by rwa [heq])

/-- Transport of flat `G`-colorings along an order-preserving relabeling `IsOrderRelabeled`. -/
noncomputable def relabelFlatColoringEquiv {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁]
    [LinearOrder ι₁] [DecidableEq ι₂] [LinearOrder ι₂] {G : Type v} [Group G] {d : ℕ}
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ d}
    {e : ι₁ ≃o ι₂} (h : IsOrderRelabeled K₁ c₁ K₂ c₂ e) :
    FlatColoring K₁ G ≃ FlatColoring K₂ G where
  toFun φ :=
    { toFun := fun edge ↦ φ.eval (by
        have himg := isOrderRelabeled_mem_symm h edge.2
        simpa [image_pair_fn] using himg)
      isFlat := (isFlatEdgeColoring_def _ _).mpr <| by
        refine ⟨fun {a b c} _ _ _ habc ↦ ?_, fun {u v} _ _ ↦ φ.eval_symm _ _⟩
        have htri := isOrderRelabeled_mem_symm h habc
        rw [Finset.image_insert, image_pair_fn] at htri
        exact φ.eval_triangle _ _ _ htri }
  invFun ψ :=
    { toFun := fun edge ↦ ψ.eval (by
        have himg := (h.faces_iff ({edge.1.1, edge.1.2} : Finset ι₁)).mpr edge.2
        simpa [image_pair_fn] using himg)
      isFlat := (isFlatEdgeColoring_def _ _).mpr <| by
        refine ⟨fun {a b c} _ _ _ habc ↦ ?_, fun {u v} _ _ ↦ ψ.eval_symm _ _⟩
        have htri := (h.faces_iff ({a, b, c} : Finset ι₁)).mpr habc
        rw [Finset.image_insert, image_pair_fn] at htri
        exact ψ.eval_triangle _ _ _ htri }
  left_inv φ := by
    ext a b hab; rw [FlatColoring.eval_def]; dsimp only; rw [FlatColoring.eval_def]; dsimp only
    exact φ.eval_congr (e.symm_apply_apply a) (e.symm_apply_apply b) _ _
  right_inv ψ := by
    ext a b hab; rw [FlatColoring.eval_def]; dsimp only; rw [FlatColoring.eval_def]; dsimp only
    exact ψ.eval_congr (e.apply_symm_apply a) (e.apply_symm_apply b) _ _

/-- Evaluation of the transported flat coloring `relabelFlatColoringEquiv`. -/
@[simp]
theorem relabelFlatColoringEquiv_eval {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁]
    [LinearOrder ι₁] [DecidableEq ι₂] [LinearOrder ι₂] {G : Type v} [Group G] {d : ℕ}
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ d}
    {e : ι₁ ≃o ι₂} (h : IsOrderRelabeled K₁ c₁ K₂ c₂ e) (φ : FlatColoring K₁ G)
    {u v : ι₁} (h₁ : ({u, v} : Finset ι₁) ∈ K₁) (h₂ : ({e u, e v} : Finset ι₂) ∈ K₂) :
    (relabelFlatColoringEquiv h φ).eval h₂ = φ.eval h₁ := by
  calc (relabelFlatColoringEquiv h φ).eval h₂
      = φ.eval h₁ := by
        dsimp only [relabelFlatColoringEquiv]; rw [FlatColoring.eval_def]
        exact φ.eval_congr (e.symm_apply_apply u) (e.symm_apply_apply v) _ _

/-- Boltzmann weight invariance under order-preserving vertex relabeling. -/
theorem boltzmannWeight_relabel_eq {ι₁ : Type u₁} {ι₂ : Type u₂} [Fintype ι₁] [DecidableEq ι₁]
    [LinearOrder ι₁] [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂] {G : Type v} {A : Type w}
    [Group G] [CommGroup A] {d : ℕ}
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ d}
    {e : ι₁ ≃o ι₂} (h : IsOrderRelabeled K₁ c₁ K₂ c₂ e)
    (α : (Fin d → G) → A) (φ : FlatColoring K₁ G) :
    boltzmannWeight K₁ c₁ α φ = boltzmannWeight K₂ c₂ α (relabelFlatColoringEquiv h φ) := by
  classical
  rw [boltzmannWeight_def, boltzmannWeight_def]
  let f : RealizationCell K₁ d → RealizationCell K₂ d := fun σ₁ ↦
    ⟨⟨σ₁.1.1.image e, (h.faces_iff σ₁.1.1).mpr σ₁.1.2⟩,
      (Finset.card_image_of_injective _ e.injective).trans σ₁.2⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun σ₁ σ₂ heq ↦ ?_, fun σ₂ ↦ ?_⟩
    · apply RealizationCell.ext
      exact Finset.image_injective e.injective (congrArg (fun x ↦ x.1.1) heq)
    · refine ⟨⟨⟨σ₂.1.1.image e.symm, isOrderRelabeled_mem_symm h σ₂.1.2⟩,
        (Finset.card_image_of_injective _ e.symm.injective).trans σ₂.2⟩, ?_⟩
      exact RealizationCell.ext (image_symm_image_equiv e.toEquiv σ₂.1.1)
  rw [← Equiv.prod_comp (Equiv.ofBijective f hf_bij)]
  refine Finset.prod_congr rfl fun σ₁ _ ↦ ?_
  let σ₂ := Equiv.ofBijective f hf_bij σ₁
  have hσ_emb : ⇑σ₂.vertexEmbedding = e ∘ ⇑σ₁.vertexEmbedding := by
    apply vertexEmbedding_eq_of_strictMono_mem
    · exact e.strictMono.comp σ₁.strictMono_vertexEmbedding
    · intro i
      exact Finset.mem_image_of_mem e (σ₁.vertexEmbedding_mem i)
  have hw : simplexWeight α σ₁ φ = simplexWeight α σ₂ (relabelFlatColoringEquiv h φ) := by
    rw [simplexWeight_def, simplexWeight_def]
    congr 1; ext i
    simp only [simplexEdgeTuple_apply]
    have hev := (relabelFlatColoringEquiv_eval h φ
      (pair_mem_of_cell σ₁ i.castSucc i.succ) (by
        have hm := (h.faces_iff _).mpr (pair_mem_of_cell σ₁ i.castSucc i.succ)
        rwa [image_pair_fn] at hm)).symm
    refine hev.trans ?_
    exact (relabelFlatColoringEquiv h φ).eval_congr
      (congrFun hσ_emb i.castSucc).symm (congrFun hσ_emb i.succ).symm _ _
  have hc : c₁ σ₁ = c₂ σ₂ := h.chain_eq σ₁ σ₂ rfl
  rw [hw, hc]

/-- Dijkgraaf--Witten state-sum invariance under order-preserving vertex relabeling. -/
theorem dijkgraafWittenStateSum_eq_of_isOrderRelabeled {ι₁ : Type u₁} {ι₂ : Type u₂}
    [Fintype ι₁] [DecidableEq ι₁] [LinearOrder ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂]
    {G : Type v} {A : Type w} {R : Type r} [Group G] [Fintype G] [CommGroup A] [Field R] {d : ℕ}
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ d}
    {e : ι₁ ≃o ι₂} (h : IsOrderRelabeled K₁ c₁ K₂ c₂ e)
    (α : (Fin d → G) → A) (χ : A →* R) :
    dijkgraafWittenStateSum K₁ c₁ α χ = dijkgraafWittenStateSum K₂ c₂ α χ := by
  classical
  rw [dijkgraafWittenStateSum_def, dijkgraafWittenStateSum_def,
    dijkgraafWittenUnnormalized_def, dijkgraafWittenUnnormalized_def]
  simp only [vertexCount_eq_card, Fintype.card_congr e.toEquiv]
  congr 1
  rw [← Equiv.sum_comp (relabelFlatColoringEquiv h)]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [boltzmannWeight_relabel_eq h α φ]

end OrderRelabeling

section ArbitraryRelabeling

universe u₁ u₂ u₃ v w r

private lemma perm_eq_one_of_strictMono :
    ∀ {n : ℕ} (p : Equiv.Perm (Fin n)), StrictMono p → p = 1
  | 0, p, _ => Subsingleton.elim p 1
  | m + 1, p, hp => by
    have hle : ∀ (q : Equiv.Perm (Fin (m + 1))), StrictMono q →
        ∀ i : Fin (m + 1), (i : ℕ) ≤ (q i : ℕ) := by
      intro q hq i
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hk : q k.castSucc < q k.succ := hq (Fin.castSucc_lt_succ (i := k))
        have ih' : (k : ℕ) ≤ (q k.castSucc : ℕ) := ih
        have hlt : (q k.castSucc : ℕ) < (q k.succ : ℕ) := hk
        change (k : ℕ) + 1 ≤ (q k.succ : ℕ)
        omega
    have hsymm : StrictMono p.symm := fun i j hij ↦ by
      by_contra h
      exact hij.not_ge (by simpa using hp.monotone (not_lt.mp h))
    ext i
    have h1 := hle p hp i
    have h2 := hle p.symm hsymm (p i)
    simp only [Equiv.symm_apply_apply] at h2
    rw [Equiv.Perm.one_apply]
    exact le_antisymm h2 h1

private lemma exists_relabeled_cell_idx {ι₁ : Type u₁} {ι₂ : Type u₂} [LinearOrder ι₁]
    [DecidableEq ι₂] [LinearOrder ι₂] {K₁ : AbstractSimplicialComplex ι₁}
    {K₂ : AbstractSimplicialComplex ι₂} {d : ℕ} (e : ι₁ ≃ ι₂)
    (σ₁ : RealizationCell K₁ d) (σ₂ : RealizationCell K₂ d) (h : σ₂.1.1 = σ₁.1.1.image e)
    (j : Fin (d + 1)) : ∃ k : Fin (d + 1), σ₂.vertexEmbedding k = e (σ₁.vertexEmbedding j) := by
  have hmem : e (σ₁.vertexEmbedding j) ∈ σ₂.1.1 := by
    rw [h]; exact Finset.mem_image_of_mem e (σ₁.vertexEmbedding_mem j)
  rw [← σ₂.image_vertexEmbedding] at hmem
  obtain ⟨k, -, hk⟩ := (@Finset.mem_image _ _ LinearOrder.toDecidableEq _ _ _).mp hmem
  exact ⟨k, hk⟩

private lemma exists_relabeled_cell_idx_symm {ι₁ : Type u₁} {ι₂ : Type u₂} [LinearOrder ι₁]
    [DecidableEq ι₂] [LinearOrder ι₂] {K₁ : AbstractSimplicialComplex ι₁}
    {K₂ : AbstractSimplicialComplex ι₂} {d : ℕ} (e : ι₁ ≃ ι₂)
    (σ₁ : RealizationCell K₁ d) (σ₂ : RealizationCell K₂ d) (h : σ₂.1.1 = σ₁.1.1.image e)
    (k : Fin (d + 1)) :
    ∃ j : Fin (d + 1), σ₁.vertexEmbedding j = e.symm (σ₂.vertexEmbedding k) := by
  have hmem : e.symm (σ₂.vertexEmbedding k) ∈ σ₁.1.1 := by
    have hk := σ₂.vertexEmbedding_mem k
    rw [h] at hk
    obtain ⟨y, hy, hyk⟩ := Finset.mem_image.mp hk
    simpa [← hyk] using hy
  rw [← σ₁.image_vertexEmbedding] at hmem
  obtain ⟨j, -, hj⟩ := (@Finset.mem_image _ _ LinearOrder.toDecidableEq _ _ _).mp hmem
  exact ⟨j, hj⟩

/-- Induced vertex-index permutation on `Fin (d + 1)` comparing the increasing vertex enumerations
of matching `d`-cells `σ₁ : RealizationCell K₁ d` and `σ₂ : RealizationCell K₂ d` along any
vertex bijection `e : ι₁ ≃ ι₂`. -/
noncomputable def relabelCellPerm {ι₁ : Type u₁} {ι₂ : Type u₂} [LinearOrder ι₁]
    [DecidableEq ι₂] [LinearOrder ι₂] {K₁ : AbstractSimplicialComplex ι₁}
    {K₂ : AbstractSimplicialComplex ι₂} {d : ℕ} (e : ι₁ ≃ ι₂)
    (σ₁ : RealizationCell K₁ d) (σ₂ : RealizationCell K₂ d) (h : σ₂.1.1 = σ₁.1.1.image e) :
    Equiv.Perm (Fin (d + 1)) where
  toFun j := Classical.choose (exists_relabeled_cell_idx e σ₁ σ₂ h j)
  invFun k := Classical.choose (exists_relabeled_cell_idx_symm e σ₁ σ₂ h k)
  left_inv j := by
    have hf := Classical.choose_spec (exists_relabeled_cell_idx e σ₁ σ₂ h j)
    have hg := Classical.choose_spec
      (exists_relabeled_cell_idx_symm e σ₁ σ₂ h
        (Classical.choose (exists_relabeled_cell_idx e σ₁ σ₂ h j)))
    exact σ₁.strictMono_vertexEmbedding.injective (by simp [hf])
  right_inv k := by
    have hg := Classical.choose_spec (exists_relabeled_cell_idx_symm e σ₁ σ₂ h k)
    have hf := Classical.choose_spec
      (exists_relabeled_cell_idx e σ₁ σ₂ h
        (Classical.choose (exists_relabeled_cell_idx_symm e σ₁ σ₂ h k)))
    exact σ₂.strictMono_vertexEmbedding.injective (by simp [hg])

/-- Characterization of `relabelCellPerm`: applying `σ₂.vertexEmbedding` to `relabelCellPerm ... j`
yields `e (σ₁.vertexEmbedding j)`. -/
theorem relabelCellPerm_apply {ι₁ : Type u₁} {ι₂ : Type u₂} [LinearOrder ι₁]
    [DecidableEq ι₂] [LinearOrder ι₂] {K₁ : AbstractSimplicialComplex ι₁}
    {K₂ : AbstractSimplicialComplex ι₂} {d : ℕ} (e : ι₁ ≃ ι₂)
    (σ₁ : RealizationCell K₁ d) (σ₂ : RealizationCell K₂ d) (h : σ₂.1.1 = σ₁.1.1.image e)
    (j : Fin (d + 1)) :
    σ₂.vertexEmbedding (relabelCellPerm e σ₁ σ₂ h j) = e (σ₁.vertexEmbedding j) :=
  Classical.choose_spec (exists_relabeled_cell_idx e σ₁ σ₂ h j)

/-- Inverse characterization of `relabelCellPerm`. -/
theorem relabelCellPerm_symm_apply {ι₁ : Type u₁} {ι₂ : Type u₂} [LinearOrder ι₁]
    [DecidableEq ι₂] [LinearOrder ι₂] {K₁ : AbstractSimplicialComplex ι₁}
    {K₂ : AbstractSimplicialComplex ι₂} {d : ℕ} (e : ι₁ ≃ ι₂)
    (σ₁ : RealizationCell K₁ d) (σ₂ : RealizationCell K₂ d) (h : σ₂.1.1 = σ₁.1.1.image e)
    (k : Fin (d + 1)) :
    σ₁.vertexEmbedding ((relabelCellPerm e σ₁ σ₂ h).symm k) = e.symm (σ₂.vertexEmbedding k) := by
  apply e.injective
  rw [← relabelCellPerm_apply e σ₁ σ₂ h, Equiv.apply_symm_apply, e.apply_symm_apply]

private lemma relabelCellPerm_orderIso {ι₁ : Type u₁} {ι₂ : Type u₂}
    [LinearOrder ι₁] [DecidableEq ι₂] [LinearOrder ι₂] {K₁ : AbstractSimplicialComplex ι₁}
    {K₂ : AbstractSimplicialComplex ι₂} {d : ℕ} (e : ι₁ ≃o ι₂)
    (σ₁ : RealizationCell K₁ d) (σ₂ : RealizationCell K₂ d)
    (h : σ₂.1.1 = σ₁.1.1.image e.toEquiv) :
    relabelCellPerm e.toEquiv σ₁ σ₂ h = 1 := by
  refine perm_eq_one_of_strictMono _ fun i j hij ↦ ?_
  by_contra hle
  have hge := σ₂.strictMono_vertexEmbedding.monotone (not_lt.mp hle)
  rw [relabelCellPerm_apply, relabelCellPerm_apply] at hge
  exact hij.not_ge (σ₁.strictMono_vertexEmbedding.le_iff_le.mp (e.le_iff_le.mp hge))

private lemma relabelCellPerm_trans {ι₁ : Type u₁} {ι₂ : Type u₂} {ι₃ : Type u₃}
    [LinearOrder ι₁] [DecidableEq ι₂] [LinearOrder ι₂]
    [DecidableEq ι₃] [LinearOrder ι₃] {K₁ : AbstractSimplicialComplex ι₁}
    {K₂ : AbstractSimplicialComplex ι₂} {K₃ : AbstractSimplicialComplex ι₃} {d : ℕ}
    (e₁ : ι₁ ≃ ι₂) (e₂ : ι₂ ≃ ι₃)
    (σ₁ : RealizationCell K₁ d) (σ₂ : RealizationCell K₂ d) (σ₃ : RealizationCell K₃ d)
    (h₁₂ : σ₂.1.1 = σ₁.1.1.image e₁) (h₂₃ : σ₃.1.1 = σ₂.1.1.image e₂)
    (h₁₃ : σ₃.1.1 = σ₁.1.1.image (e₁.trans e₂)) :
    relabelCellPerm (e₁.trans e₂) σ₁ σ₃ h₁₃ =
      (relabelCellPerm e₁ σ₁ σ₂ h₁₂).trans (relabelCellPerm e₂ σ₂ σ₃ h₂₃) := by
  ext j
  apply congrArg Fin.val
  apply σ₃.strictMono_vertexEmbedding.injective
  simp only [Equiv.trans_apply, relabelCellPerm_apply]

private lemma relabelCellPerm_symm {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁]
    [LinearOrder ι₁] [DecidableEq ι₂] [LinearOrder ι₂] {K₁ : AbstractSimplicialComplex ι₁}
    {K₂ : AbstractSimplicialComplex ι₂} {d : ℕ} (e : ι₁ ≃ ι₂)
    (σ₁ : RealizationCell K₁ d) (σ₂ : RealizationCell K₂ d)
    (h : σ₂.1.1 = σ₁.1.1.image e) (h' : σ₁.1.1 = σ₂.1.1.image e.symm) :
    relabelCellPerm e.symm σ₂ σ₁ h' = (relabelCellPerm e σ₁ σ₂ h).symm := by
  ext k
  apply congrArg Fin.val
  apply σ₁.strictMono_vertexEmbedding.injective
  rw [relabelCellPerm_apply, relabelCellPerm_symm_apply]

/-- Equivalence of two oriented `d`-dimensional simplicial complexes `(K₁, c₁)` and `(K₂, c₂)`
via an arbitrary vertex bijection `e : ι₁ ≃ ι₂`, where orientation coefficients transform by the
sign of the induced vertex-order permutation `relabelCellPerm`. -/
structure IsRelabeled {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁] [LinearOrder ι₁]
    [DecidableEq ι₂] [LinearOrder ι₂] {d : ℕ}
    (K₁ : AbstractSimplicialComplex ι₁) (c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d)
    (K₂ : AbstractSimplicialComplex ι₂) (c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ d)
    (e : ι₁ ≃ ι₂) : Prop where
  /-- Faces of `K₂` are exact `e`-images of faces of `K₁`. -/
  faces_iff : ∀ σ : Finset ι₁, σ.image e ∈ K₂ ↔ σ ∈ K₁
  /-- Orientation coefficients transform by the sign of `relabelCellPerm`. -/
  chain_eq : ∀ (σ₁ : RealizationCell K₁ d) (σ₂ : RealizationCell K₂ d)
    (h : σ₂.1.1 = σ₁.1.1.image e),
    c₂ σ₂ = ((Equiv.Perm.sign (relabelCellPerm e σ₁ σ₂ h) : ℤˣ) : ℤ) * c₁ σ₁

private lemma image_image_symm_equiv {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁]
    [DecidableEq ι₂] (e : ι₁ ≃ ι₂) (σ : Finset ι₁) : (σ.image e).image e.symm = σ := by
  ext x
  simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ h ▸ by simpa using hz,
    fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩

private lemma isOrderRelabeled_toIsRelabeled {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁]
    [LinearOrder ι₁] [DecidableEq ι₂] [LinearOrder ι₂] {d : ℕ}
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ d}
    {e : ι₁ ≃o ι₂} (h : IsOrderRelabeled K₁ c₁ K₂ c₂ e) :
    IsRelabeled K₁ c₁ K₂ c₂ e.toEquiv where
  faces_iff := h.faces_iff
  chain_eq σ₁ σ₂ hσ := by
    rw [relabelCellPerm_orderIso, map_one, Units.val_one, one_mul, h.chain_eq σ₁ σ₂ hσ]

private lemma isRelabeled_mem_symm {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁]
    [LinearOrder ι₁] [DecidableEq ι₂] [LinearOrder ι₂] {d : ℕ}
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ d}
    {e : ι₁ ≃ ι₂} (h : IsRelabeled K₁ c₁ K₂ c₂ e) {τ : Finset ι₂} :
    τ ∈ K₂ → τ.image e.symm ∈ K₁ := fun hτ ↦
  (h.faces_iff (τ.image e.symm)).mp (by rwa [image_symm_image_equiv])

private lemma isRelabeled_congr {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁]
    [LinearOrder ι₁] [DecidableEq ι₂] [LinearOrder ι₂] {d : ℕ}
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ d}
    {e₁ e₂ : ι₁ ≃ ι₂} (he : e₁ = e₂) (h : IsRelabeled K₁ c₁ K₂ c₂ e₁) :
    IsRelabeled K₁ c₁ K₂ c₂ e₂ := he ▸ h

private lemma isRelabeled_trans {ι₁ : Type u₁} {ι₂ : Type u₂} {ι₃ : Type u₃}
    [DecidableEq ι₁] [LinearOrder ι₁] [DecidableEq ι₂] [LinearOrder ι₂]
    [DecidableEq ι₃] [LinearOrder ι₃] {d : ℕ}
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ d}
    {K₃ : AbstractSimplicialComplex ι₃} {c₃ : TauCeti.OrderedSimplicialChain K₃ ℤ d}
    {e₁ : ι₁ ≃ ι₂} {e₂ : ι₂ ≃ ι₃}
    (h₁₂ : IsRelabeled K₁ c₁ K₂ c₂ e₁) (h₂₃ : IsRelabeled K₂ c₂ K₃ c₃ e₂) :
    IsRelabeled K₁ c₁ K₃ c₃ (e₁.trans e₂) where
  faces_iff σ := by
    have hcomp : σ.image (e₁.trans e₂) = (σ.image e₁).image e₂ := by
      rw [Finset.image_image]; rfl
    rw [hcomp, h₂₃.faces_iff, h₁₂.faces_iff]
  chain_eq σ₁ σ₃ h₁₃ := by
    have hmem₂ : σ₁.1.1.image e₁ ∈ K₂ := (h₁₂.faces_iff _).mpr σ₁.1.2
    let σ₂ : RealizationCell K₂ d :=
      ⟨⟨σ₁.1.1.image e₁, hmem₂⟩, (Finset.card_image_of_injective _ e₁.injective).trans σ₁.2⟩
    have h₁₂' : σ₂.1.1 = σ₁.1.1.image e₁ := rfl
    have h₂₃' : σ₃.1.1 = σ₂.1.1.image e₂ := by
      rw [h₁₃]; change σ₁.1.1.image (e₁.trans e₂) = (σ₁.1.1.image e₁).image e₂
      rw [Finset.image_image]; rfl
    rw [relabelCellPerm_trans e₁ e₂ σ₁ σ₂ σ₃ h₁₂' h₂₃' h₁₃]
    have hc₂ := h₁₂.chain_eq σ₁ σ₂ h₁₂'
    have hc₃ := h₂₃.chain_eq σ₂ σ₃ h₂₃'
    rw [hc₃, hc₂, ← mul_assoc]
    congr 1
    have hs : Equiv.Perm.sign ((relabelCellPerm e₁ σ₁ σ₂ h₁₂').trans
        (relabelCellPerm e₂ σ₂ σ₃ h₂₃')) =
        Equiv.Perm.sign (relabelCellPerm e₂ σ₂ σ₃ h₂₃') *
          Equiv.Perm.sign (relabelCellPerm e₁ σ₁ σ₂ h₁₂') := by
      rw [← Equiv.Perm.mul_def]; exact map_mul _ _ _
    rw [hs, Units.val_mul]

private lemma isRelabeled_symm {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁]
    [LinearOrder ι₁] [DecidableEq ι₂] [LinearOrder ι₂] {d : ℕ}
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ d}
    {e : ι₁ ≃ ι₂} (h : IsRelabeled K₁ c₁ K₂ c₂ e) :
    IsRelabeled K₂ c₂ K₁ c₁ e.symm where
  faces_iff τ := ⟨fun hτ ↦ by rwa [← image_symm_image_equiv e τ, h.faces_iff],
    isRelabeled_mem_symm h⟩
  chain_eq σ₂ σ₁ h' := by
    have h'' : σ₂.1.1 = σ₁.1.1.image e := by rw [h', image_symm_image_equiv]
    rw [relabelCellPerm_symm e σ₁ σ₂ h'' h', ← Equiv.Perm.inv_def, map_inv]
    have hc := h.chain_eq σ₁ σ₂ h''
    have hinv : ((Equiv.Perm.sign (relabelCellPerm e σ₁ σ₂ h'') : ℤˣ)⁻¹ : ℤˣ) =
        Equiv.Perm.sign (relabelCellPerm e σ₁ σ₂ h'') := Int.units_inv_eq_self _
    rw [hinv, hc, ← mul_assoc]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (relabelCellPerm e σ₁ σ₂ h'')) with hs | hs <;>
      simp [hs]

/-- Transport of flat `G`-colorings along an arbitrary vertex relabeling `IsRelabeled`. -/
noncomputable def relabelAnyFlatColoringEquiv {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁]
    [LinearOrder ι₁] [DecidableEq ι₂] [LinearOrder ι₂] {G : Type v} [Group G] {d : ℕ}
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ d}
    {e : ι₁ ≃ ι₂} (h : IsRelabeled K₁ c₁ K₂ c₂ e) :
    FlatColoring K₁ G ≃ FlatColoring K₂ G where
  toFun φ :=
    { toFun := fun edge ↦ φ.eval (by
        have himg := isRelabeled_mem_symm h edge.2
        simpa [image_pair_fn] using himg)
      isFlat := (isFlatEdgeColoring_def _ _).mpr <| by
        refine ⟨fun {a b c} _ _ _ habc ↦ ?_, fun {u v} _ _ ↦ φ.eval_symm _ _⟩
        have htri := isRelabeled_mem_symm h habc
        rw [Finset.image_insert, image_pair_fn] at htri
        exact φ.eval_triangle _ _ _ htri }
  invFun ψ :=
    { toFun := fun edge ↦ ψ.eval (by
        have himg := (h.faces_iff ({edge.1.1, edge.1.2} : Finset ι₁)).mpr edge.2
        simpa [image_pair_fn] using himg)
      isFlat := (isFlatEdgeColoring_def _ _).mpr <| by
        refine ⟨fun {a b c} _ _ _ habc ↦ ?_, fun {u v} _ _ ↦ ψ.eval_symm _ _⟩
        have htri := (h.faces_iff ({a, b, c} : Finset ι₁)).mpr habc
        rw [Finset.image_insert, image_pair_fn] at htri
        exact ψ.eval_triangle _ _ _ htri }
  left_inv φ := by
    ext a b hab; rw [FlatColoring.eval_def]; dsimp only; rw [FlatColoring.eval_def]; dsimp only
    exact φ.eval_congr (e.symm_apply_apply a) (e.symm_apply_apply b) _ _
  right_inv ψ := by
    ext a b hab; rw [FlatColoring.eval_def]; dsimp only; rw [FlatColoring.eval_def]; dsimp only
    exact ψ.eval_congr (e.apply_symm_apply a) (e.apply_symm_apply b) _ _

/-- Evaluation of `relabelAnyFlatColoringEquiv`. -/
@[simp]
theorem relabelAnyFlatColoringEquiv_eval {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁]
    [LinearOrder ι₁] [DecidableEq ι₂] [LinearOrder ι₂] {G : Type v} [Group G] {d : ℕ}
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ d}
    {e : ι₁ ≃ ι₂} (h : IsRelabeled K₁ c₁ K₂ c₂ e) (φ : FlatColoring K₁ G)
    {u v : ι₁} (h₁ : ({u, v} : Finset ι₁) ∈ K₁) (h₂ : ({e u, e v} : Finset ι₂) ∈ K₂) :
    (relabelAnyFlatColoringEquiv h φ).eval h₂ = φ.eval h₁ := by
  calc (relabelAnyFlatColoringEquiv h φ).eval h₂
      = φ.eval h₁ := by
        dsimp only [relabelAnyFlatColoringEquiv]; rw [FlatColoring.eval_def]
        exact φ.eval_congr (e.symm_apply_apply u) (e.symm_apply_apply v) _ _

private def relabelComplex {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁]
    (K : AbstractSimplicialComplex ι₁) (e : ι₁ ≃ ι₂) : AbstractSimplicialComplex ι₂ where
  faces := {τ : Finset ι₂ | τ.image e.symm ∈ K}
  isRelLowerSet_faces := fun {_} hmem ↦
    ⟨Finset.image_nonempty.mp (K.isRelLowerSet_faces hmem).1, fun _ hle hne ↦
      K.isRelLowerSet_faces.mem_of_le hmem (Finset.image_subset_image hle) (hne.image e.symm)⟩
  singleton_mem x := by
    change ({x} : Finset ι₂).image e.symm ∈ K
    have hx : ({e.symm x} : Finset ι₁) ∈ K := K.singleton_mem (e.symm x)
    simpa using hx

private lemma mem_relabelComplex_iff {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁]
    (K : AbstractSimplicialComplex ι₁) (e : ι₁ ≃ ι₂) (τ : Finset ι₂) :
    τ ∈ relabelComplex K e ↔ τ.image e.symm ∈ K := Iff.rfl

private def relabelCell {ι₁ : Type u₁} {ι₂ : Type u₂}
    [DecidableEq ι₂] {d : ℕ} {K₁ : AbstractSimplicialComplex ι₁}
    {K₂ : AbstractSimplicialComplex ι₂} {e : ι₁ ≃ ι₂}
    (hf : ∀ σ : Finset ι₁, σ.image e ∈ K₂ ↔ σ ∈ K₁) (σ₁ : RealizationCell K₁ d) :
    RealizationCell K₂ d :=
  ⟨⟨σ₁.1.1.image e, (hf σ₁.1.1).mpr σ₁.1.2⟩,
    (Finset.card_image_of_injective _ e.injective).trans σ₁.2⟩

private lemma relabelCell_val {ι₁ : Type u₁} {ι₂ : Type u₂}
    [DecidableEq ι₂] {d : ℕ} {K₁ : AbstractSimplicialComplex ι₁}
    {K₂ : AbstractSimplicialComplex ι₂} {e : ι₁ ≃ ι₂}
    (hf : ∀ σ : Finset ι₁, σ.image e ∈ K₂ ↔ σ ∈ K₁) (σ₁ : RealizationCell K₁ d) :
    (relabelCell hf σ₁).1.1 = σ₁.1.1.image e := rfl

private lemma relabelCell_bijective {ι₁ : Type u₁} {ι₂ : Type u₂}
    [DecidableEq ι₂] {d : ℕ}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂} {e : ι₁ ≃ ι₂}
    (hf : ∀ σ : Finset ι₁, σ.image e ∈ K₂ ↔ σ ∈ K₁) :
    Function.Bijective (relabelCell hf (d := d)) := by
  classical
  refine ⟨fun σ₁ σ₂ heq ↦ RealizationCell.ext
    (Finset.image_injective e.injective (congrArg (fun x ↦ x.1.1) heq)), fun σ₂ ↦ ?_⟩
  have hmem₁ : σ₂.1.1.image e.symm ∈ K₁ :=
    (hf (σ₂.1.1.image e.symm)).mp (by rw [image_symm_image_equiv]; exact σ₂.1.2)
  refine ⟨⟨⟨σ₂.1.1.image e.symm, hmem₁⟩,
    (Finset.card_image_of_injective _ e.symm.injective).trans σ₂.2⟩,
    RealizationCell.ext (image_symm_image_equiv e σ₂.1.1)⟩

private def relabelComplexCellInv {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁]
    {K₁ : AbstractSimplicialComplex ι₁} (e : ι₁ ≃ ι₂) {d : ℕ}
    (σ₂ : RealizationCell (relabelComplex K₁ e) d) : RealizationCell K₁ d :=
  ⟨⟨σ₂.1.1.image e.symm, (mem_relabelComplex_iff K₁ e _).mp σ₂.1.2⟩,
    (Finset.card_image_of_injective _ e.symm.injective).trans σ₂.2⟩

private noncomputable def relabelChain {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁]
    [LinearOrder ι₁] [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂]
    {K₁ : AbstractSimplicialComplex ι₁} {d : ℕ}
    (c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d) (e : ι₁ ≃ ι₂) :
    TauCeti.OrderedSimplicialChain (relabelComplex K₁ e) ℤ d :=
  Finsupp.equivFunOnFinite.symm fun σ₂ ↦
    ((Equiv.Perm.sign (relabelCellPerm e (relabelComplexCellInv e σ₂) σ₂
      (image_symm_image_equiv e σ₂.1.1).symm) : ℤˣ) : ℤ) * c₁ (relabelComplexCellInv e σ₂)

private lemma isRelabeled_relabelComplex {ι₁ : Type u₁} {ι₂ : Type u₂}
    [DecidableEq ι₁] [LinearOrder ι₁] [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂]
    (K₁ : AbstractSimplicialComplex ι₁) {d : ℕ}
    (c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d) (e : ι₁ ≃ ι₂) :
    IsRelabeled K₁ c₁ (relabelComplex K₁ e) (relabelChain c₁ e) e where
  faces_iff σ := by rw [mem_relabelComplex_iff, image_image_symm_equiv]
  chain_eq σ₁ σ₂ h := by
    have hinv : relabelComplexCellInv e σ₂ = σ₁ :=
      RealizationCell.ext (by
        change σ₂.1.1.image e.symm = σ₁.1.1
        rw [h, image_image_symm_equiv])
    change (Finsupp.equivFunOnFinite (relabelChain c₁ e)) σ₂ = _
    dsimp only [relabelChain]
    rw [Finsupp.equivFunOnFinite.apply_symm_apply]
    subst hinv; rfl

private lemma isOrderRelabeled_relabelComplex {ι₁ : Type u₁} {ι₂ : Type u₂}
    [DecidableEq ι₁] [LinearOrder ι₁] [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂]
    (K₁ : AbstractSimplicialComplex ι₁) {d : ℕ}
    (c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d) (e : ι₁ ≃o ι₂) :
    IsOrderRelabeled K₁ c₁ (relabelComplex K₁ e.toEquiv) (relabelChain c₁ e.toEquiv) e where
  faces_iff σ := by
    rw [mem_relabelComplex_iff]
    exact (isRelabeled_relabelComplex K₁ c₁ e.toEquiv).faces_iff σ
  chain_eq σ₁ σ₂ h := by
    have hr := (isRelabeled_relabelComplex K₁ c₁ e.toEquiv).chain_eq σ₁ σ₂ h
    rw [relabelCellPerm_orderIso, map_one, Units.val_one, one_mul] at hr
    exact hr.symm

private lemma boundary_eq_sum_face {ι : Type u₁} [DecidableEq ι] [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Fintype (RealizationCell K 3)]
    (c : TauCeti.OrderedSimplicialChain K ℤ 3) (ρ : RealizationCell K 2) :
    TauCeti.OrderedSimplicialChain.boundary ℤ 2 c ρ =
      ∑ σ : RealizationCell K 3, c σ *
        (∑ m : Fin 4, if σ.face m = ρ then (-1 : ℤ) ^ (m : ℕ) else 0) := by
  classical
  have hc : c = ∑ σ : RealizationCell K 3, Finsupp.single σ (c σ) := by
    ext x; simp
  conv_lhs => rw [hc, map_sum]
  simp only [TauCeti.OrderedSimplicialChain.boundary_single, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> ring

private lemma outBoundary_eq_zero_iff_of_isOrderRelabeled {ι₁ : Type u₁} {ι₂ : Type u₂} [Finite ι₁]
    [DecidableEq ι₁] [LinearOrder ι₁] [Finite ι₂] [DecidableEq ι₂] [LinearOrder ι₂]
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {e : ι₁ ≃o ι₂} (h : IsOrderRelabeled K₁ c₁ K₂ c₂ e) :
    K₁.outBoundary ℤ 3 c₁ = 0 ↔ K₂.outBoundary ℤ 3 c₂ = 0 := by
  classical
  let _ : Fintype ι₁ := Fintype.ofFinite ι₁
  let _ : Fintype ι₂ := Fintype.ofFinite ι₂
  let _ : Fintype (RealizationCell K₁ 3) := Fintype.ofFinite _
  let _ : Fintype (RealizationCell K₂ 3) := Fintype.ofFinite _
  have hcell : ∀ {d : ℕ} (σ₁ : RealizationCell K₁ d),
      ⇑(relabelCell h.faces_iff σ₁).vertexEmbedding = ⇑e ∘ ⇑σ₁.vertexEmbedding := fun σ₁ ↦
    vertexEmbedding_eq_of_strictMono_mem (relabelCell h.faces_iff σ₁)
      (e.strictMono.comp σ₁.strictMono_vertexEmbedding)
      (fun i ↦ Finset.mem_image_of_mem e (σ₁.vertexEmbedding_mem i))
  have hface : ∀ (σ₁ : RealizationCell K₁ 3) (m : Fin 4),
      (relabelCell h.faces_iff σ₁).face m = relabelCell h.faces_iff (σ₁.face m) := fun σ₁ m ↦ by
    apply RealizationCell.ext
    rw [RealizationCell.face_val, relabelCell_val, relabelCell_val, RealizationCell.face_val,
      congrFun (hcell σ₁) m, Function.comp_apply]
    ext x; simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, y, hy, rfl⟩; exact ⟨y, ⟨fun hy' ↦ hne (congrArg e hy'), hy⟩, rfl⟩
    · rintro ⟨y, ⟨hyne, hy⟩, rfl⟩; exact ⟨e.injective.ne hyne, y, hy, rfl⟩
  have hbdry : ∀ ρ₁ : RealizationCell K₁ 2,
      TauCeti.OrderedSimplicialChain.boundary ℤ 2 c₂ (relabelCell h.faces_iff ρ₁) =
        TauCeti.OrderedSimplicialChain.boundary ℤ 2 c₁ ρ₁ := fun ρ₁ ↦ by
    rw [boundary_eq_sum_face c₂, boundary_eq_sum_face c₁,
      ← Equiv.sum_comp (Equiv.ofBijective _ (relabelCell_bijective h.faces_iff))]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    change c₂ (relabelCell h.faces_iff σ₁) * _ = c₁ σ₁ * _
    rw [← h.chain_eq σ₁ (relabelCell h.faces_iff σ₁) rfl]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [Equiv.ofBijective_apply]
    simp only [hface σ₁ m, (relabelCell_bijective h.faces_iff).1.eq_iff]
  simp only [AbstractSimplicialComplex.outBoundary_succ, Finsupp.ext_iff, Finsupp.zero_apply]
  constructor
  · intro h1 ρ₂
    obtain ⟨ρ₁, rfl⟩ := (relabelCell_bijective h.faces_iff).2 ρ₂
    rw [hbdry ρ₁, h1 ρ₁]
  · intro h2 ρ₁
    rw [← hbdry ρ₁, h2 (relabelCell h.faces_iff ρ₁)]

private lemma swap_lt_swap_iff {ι : Type u₁} [DecidableEq ι] [LinearOrder ι]
    {u v : ι} (huv : u < v) (hadj : ∀ x : ι, x ≤ u ∨ v ≤ x) (x y : ι) :
    Equiv.swap u v x < Equiv.swap u v y ↔
      (x < y ∧ ¬ (x = u ∧ y = v)) ∨ (x = v ∧ y = u) := by
  rcases eq_or_ne x u with rfl | hxu
  · rcases eq_or_ne y v with rfl | hyv
    · simp [huv.not_gt, huv.ne]
    · rcases eq_or_ne y x with rfl | hyx
      · simp [huv.ne]
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyx hyv]
        rcases hadj y with hyu | hvy
        · have hylt : y < x := lt_of_le_of_ne hyu hyx
          simp [hylt.not_gt, (hylt.trans huv).not_gt, huv.ne]
        · have hygt : v < y := lt_of_le_of_ne hvy hyv.symm
          simp [hygt, huv.trans hygt, hyv, huv.ne]
  · rcases eq_or_ne x v with rfl | hxv
    · rcases eq_or_ne y u with rfl | hyu
      · simp [huv]
      · rcases eq_or_ne y x with rfl | hyx
        · simp [huv.ne.symm]
        · rcases hadj y with hyu_le | hvy
          · have hylt : y < u := lt_of_le_of_ne hyu_le hyu
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyu hyx]
            simp [hylt.not_gt, (hylt.trans huv).not_gt, hyu]
          · have hygt : x < y := lt_of_le_of_ne hvy hyx.symm
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyu hyx]
            simp [huv.trans hygt, hygt, huv.ne.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
      rcases eq_or_ne y u with rfl | hyu
      · rcases hadj x with hxu_le | hvx
        · have hxlt : x < y := lt_of_le_of_ne hxu_le hxu
          rw [Equiv.swap_apply_left]; simp [hxlt.trans huv, hxlt, huv.ne, hxv]
        · have hxgt : v < x := lt_of_le_of_ne hvx hxv.symm
          rw [Equiv.swap_apply_left]; simp [hxgt.not_gt, (huv.trans hxgt).not_gt, hxv]
      · rcases eq_or_ne y v with rfl | hyv
        · rcases hadj x with hxu_le | hvx
          · have hxlt : x < u := lt_of_le_of_ne hxu_le hxu
            rw [Equiv.swap_apply_right]; simp [hxlt, hxlt.trans huv, hxu]
          · have hxgt : y < x := lt_of_le_of_ne hvx hxv.symm
            rw [Equiv.swap_apply_right]
            simp [(huv.trans hxgt).not_gt, hxgt.not_gt, hxu, huv.ne.symm, hxv]
        · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; simp [hxu, hxv]

private lemma relabelCellPerm_swap_eq_one {ι : Type u₁} [DecidableEq ι] [LinearOrder ι]
    {K₁ K₂ : AbstractSimplicialComplex ι} {d : ℕ} {u v : ι} (huv : u < v)
    (hadj : ∀ x : ι, x ≤ u ∨ v ≤ x) (σ₁ : RealizationCell K₁ d) (σ₂ : RealizationCell K₂ d)
    (h : σ₂.1.1 = σ₁.1.1.image (Equiv.swap u v)) (hnot : ¬ (u ∈ σ₁.1.1 ∧ v ∈ σ₁.1.1)) :
    relabelCellPerm (Equiv.swap u v) σ₁ σ₂ h = 1 := by
  refine perm_eq_one_of_strictMono _ fun i j hij ↦ ?_
  by_contra hle
  have hge := σ₂.strictMono_vertexEmbedding.monotone (not_lt.mp hle)
  rw [relabelCellPerm_apply, relabelCellPerm_apply] at hge
  have hlt_s : Equiv.swap u v (σ₁.vertexEmbedding i) < Equiv.swap u v (σ₁.vertexEmbedding j) := by
    rw [swap_lt_swap_iff huv hadj]
    refine Or.inl ⟨σ₁.strictMono_vertexEmbedding hij, ?_⟩
    rintro ⟨hiu, hjv⟩
    exact hnot ⟨hiu ▸ σ₁.vertexEmbedding_mem i, hjv ▸ σ₁.vertexEmbedding_mem j⟩
  exact hlt_s.not_ge hge

private lemma image_swap_eq_of_mem_both {ι : Type u₁} [DecidableEq ι] {u v : ι}
    (s : Finset ι) (hu : u ∈ s) (hv : v ∈ s) : s.image (Equiv.swap u v) = s := by
  have hmem : ∀ z ∈ s, Equiv.swap u v z ∈ s := fun z hz ↦ by
    by_cases h1 : z = u
    · simpa [h1] using hv
    · by_cases h2 : z = v
      · simpa [h2] using hu
      · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hz
  ext x; exact ⟨fun h ↦ let ⟨y, hy, hyx⟩ := Finset.mem_image.mp h; hyx ▸ hmem y hy,
    fun hx ↦ Finset.mem_image.mpr ⟨Equiv.swap u v x, hmem x hx, by simp⟩⟩

private lemma relabelCellPerm_swap_adj {ι : Type u₁} [DecidableEq ι] [LinearOrder ι]
    {K₁ K₂ : AbstractSimplicialComplex ι} {m : ℕ} {u v : ι} (huv : u < v)
    (hadj : ∀ x : ι, x ≤ u ∨ v ≤ x) (σ₁ : RealizationCell K₁ (m + 1))
    (σ₂ : RealizationCell K₂ (m + 1)) (h : σ₂.1.1 = σ₁.1.1.image (Equiv.swap u v))
    (hu : u ∈ σ₁.1.1) (hv : v ∈ σ₁.1.1) :
    ∃ p : Fin (m + 1), σ₁.vertexEmbedding p.castSucc = u ∧ σ₁.vertexEmbedding p.succ = v ∧
      σ₂.1.1 = σ₁.1.1 ∧
      relabelCellPerm (Equiv.swap u v) σ₁ σ₂ h = Equiv.swap p.castSucc p.succ := by
  have heq_set : σ₂.1.1 = σ₁.1.1 := h.trans (image_swap_eq_of_mem_both σ₁.1.1 hu hv)
  have hu' := hu
  have hv' := hv
  rw [← σ₁.image_vertexEmbedding] at hu' hv'
  obtain ⟨i, -, hi⟩ := (@Finset.mem_image _ _ LinearOrder.toDecidableEq _ _ _).mp hu'
  obtain ⟨j, -, hj⟩ := (@Finset.mem_image _ _ LinearOrder.toDecidableEq _ _ _).mp hv'
  have hij : i < j := σ₁.strictMono_vertexEmbedding.lt_iff_lt.mp (by rw [hi, hj]; exact huv)
  have hi_lt : (i : ℕ) < m + 1 := Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)
  let p : Fin (m + 1) := ⟨i, hi_lt⟩
  have hpu : σ₁.vertexEmbedding p.castSucc = u := hi
  have hpsucc : p.succ ≤ j := by change (i : ℕ) + 1 ≤ (j : ℕ); exact hij
  have hv_lt_succ : u < σ₁.vertexEmbedding p.succ := by
    rw [← hpu]; exact σ₁.strictMono_vertexEmbedding (@Fin.castSucc_lt_succ _ p)
  have hsucc_le : σ₁.vertexEmbedding p.succ ≤ v := by
    rw [← hj]; exact σ₁.strictMono_vertexEmbedding.monotone hpsucc
  have hp_succ : σ₁.vertexEmbedding p.succ = v := by
    rcases hadj (σ₁.vertexEmbedding p.succ) with hle | hge
    · exact absurd hv_lt_succ hle.not_gt
    · exact le_antisymm hsucc_le hge
  refine ⟨p, hpu, hp_succ, heq_set, ?_⟩
  have hemb := vertexEmbedding_eq_of_set_eq σ₂ σ₁ heq_set
  ext k
  apply congrArg Fin.val
  apply σ₂.strictMono_vertexEmbedding.injective
  rw [relabelCellPerm_apply, congrFun hemb]
  by_cases hkp : k = p.castSucc
  · subst hkp; simp [hpu, hp_succ]
  · by_cases hkps : k = p.succ
    · subst hkps; simp [hpu, hp_succ]
    · have hne_u : σ₁.vertexEmbedding k ≠ u := fun hku ↦
        hkp (σ₁.strictMono_vertexEmbedding.injective (hku.trans hpu.symm))
      have hne_v : σ₁.vertexEmbedding k ≠ v := fun hkv ↦
        hkps (σ₁.strictMono_vertexEmbedding.injective (hkv.trans hp_succ.symm))
      rw [Equiv.swap_apply_of_ne_of_ne hkp hkps, Equiv.swap_apply_of_ne_of_ne hne_u hne_v]

private lemma outBoundary_eq_zero_iff_of_swap {ι : Type u₁} [Finite ι] [DecidableEq ι]
    [LinearOrder ι] {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {u v : ι} (huv : u < v) (hadj : ∀ x : ι, x ≤ u ∨ v ≤ x)
    (h : IsRelabeled K₁ c₁ K₂ c₂ (Equiv.swap u v)) :
    K₁.outBoundary ℤ 3 c₁ = 0 ↔ K₂.outBoundary ℤ 3 c₂ = 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype (RealizationCell K₁ 3) := Fintype.ofFinite _
  let _ : Fintype (RealizationCell K₂ 3) := Fintype.ofFinite _
  have hbdry : ∀ ρ₁ : RealizationCell K₁ 2,
      TauCeti.OrderedSimplicialChain.boundary ℤ 2 c₂ (relabelCell h.faces_iff ρ₁) =
        ((Equiv.Perm.sign (relabelCellPerm (Equiv.swap u v) ρ₁ (relabelCell h.faces_iff ρ₁)
          (relabelCell_val h.faces_iff ρ₁)) : ℤˣ) : ℤ) *
          TauCeti.OrderedSimplicialChain.boundary ℤ 2 c₁ ρ₁ := fun ρ₁ ↦ by
    let ρ₂ := relabelCell h.faces_iff ρ₁
    let ε_ρ : ℤ :=
      ((Equiv.Perm.sign (relabelCellPerm (Equiv.swap u v) ρ₁ ρ₂ (relabelCell_val h.faces_iff ρ₁)) :
        ℤˣ) : ℤ)
    rw [boundary_eq_sum_face c₂ ρ₂, boundary_eq_sum_face c₁ ρ₁,
      ← Equiv.sum_comp (Equiv.ofBijective _ (relabelCell_bijective h.faces_iff)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    let σ₂ := relabelCell h.faces_iff σ₁
    let π_σ := relabelCellPerm (Equiv.swap u v) σ₁ σ₂ rfl
    let ε_σ : ℤ := ((Equiv.Perm.sign π_σ : ℤˣ) : ℤ)
    change c₂ σ₂ * (∑ m : Fin 4, if σ₂.face m = ρ₂ then (-1 : ℤ) ^ (m : ℕ) else 0) =
      ε_ρ * (c₁ σ₁ * (∑ m : Fin 4, if σ₁.face m = ρ₁ then (-1 : ℤ) ^ (m : ℕ) else 0))
    rw [h.chain_eq σ₁ σ₂ rfl]
    change (ε_σ * c₁ σ₁) * _ = _
    rw [mul_assoc, mul_left_comm ε_σ (c₁ σ₁), mul_left_comm ε_ρ (c₁ σ₁)]
    congr 1
    rw [← Equiv.sum_comp π_σ]
    have hface_iff : ∀ k : Fin 4, σ₂.face (π_σ k) = ρ₂ ↔ σ₁.face k = ρ₁ := fun k ↦ by
      have hset : (σ₂.face (π_σ k)).1.1 = ((σ₁.face k).1.1).image (Equiv.swap u v) := by
        have hperm_k : σ₂.vertexEmbedding (π_σ k) = Equiv.swap u v (σ₁.vertexEmbedding k) :=
          relabelCellPerm_apply (Equiv.swap u v) σ₁ σ₂ rfl k
        have hσ₂_val : σ₂.1.1 = σ₁.1.1.image (Equiv.swap u v) := relabelCell_val h.faces_iff σ₁
        rw [RealizationCell.face_val, hperm_k, RealizationCell.face_val, hσ₂_val]
        ext x; simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, y, hy, rfl⟩
          exact ⟨y, ⟨fun hy' ↦ hne (congrArg (Equiv.swap u v) hy'), hy⟩, rfl⟩
        · rintro ⟨y, ⟨hyne, hy⟩, rfl⟩
          exact ⟨(Equiv.swap u v).injective.ne hyne, y, hy, rfl⟩
      exact ⟨fun hf ↦ RealizationCell.ext (Finset.image_injective (Equiv.swap u v).injective
        (by rw [← hset, hf]; rfl)), fun hf ↦ RealizationCell.ext (by rw [hset, hf]; rfl)⟩
    have hsum_eq :
        (∑ k : Fin 4, if σ₂.face (π_σ k) = ρ₂ then (-1 : ℤ) ^ (π_σ k : ℕ) else 0) =
          ∑ k : Fin 4, if σ₁.face k = ρ₁ then (-1 : ℤ) ^ (π_σ k : ℕ) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by simp only [hface_iff k]
    rw [hsum_eq]
    by_cases hex : ∃ k : Fin 4, σ₁.face k = ρ₁
    · obtain ⟨k, rfl⟩ := hex
      have hsingle₁ :
          (∑ j : Fin 4, if σ₁.face j = σ₁.face k then (-1 : ℤ) ^ (π_σ j : ℕ) else 0) =
            (-1 : ℤ) ^ (π_σ k : ℕ) := by
        rw [Finset.sum_eq_single k] <;> simp [σ₁.face_injective.eq_iff]
      have hsingle₂ :
          (∑ j : Fin 4, if σ₁.face j = σ₁.face k then (-1 : ℤ) ^ (j : ℕ) else 0) =
            (-1 : ℤ) ^ (k : ℕ) := by
        rw [Finset.sum_eq_single k] <;> simp [σ₁.face_injective.eq_iff]
      rw [hsingle₁, hsingle₂]
      by_cases hboth : u ∈ σ₁.1.1 ∧ v ∈ σ₁.1.1
      · obtain ⟨p, hpu, hpv, _, hp_perm⟩ :=
          relabelCellPerm_swap_adj huv hadj σ₁ σ₂ rfl hboth.1 hboth.2
        have hε_σ : ε_σ = -1 := by
          dsimp only [ε_σ, π_σ]
          rw [hp_perm, Equiv.Perm.sign_swap (@Fin.castSucc_lt_succ _ p).ne]; rfl
        by_cases hk1 : k = p.castSucc
        · have hnot : ¬ (u ∈ (σ₁.face k).1.1 ∧ v ∈ (σ₁.face k).1.1) := by
            rintro ⟨hu_mem, -⟩; simp [RealizationCell.face_val, hk1, hpu] at hu_mem
          have hε_ρ : ε_ρ = 1 := by
            dsimp only [ε_ρ]
            rw [relabelCellPerm_swap_eq_one huv hadj _ _ rfl hnot, map_one, Units.val_one]
          have hπk : π_σ k = p.succ := by
            dsimp only [π_σ]; rw [hp_perm, hk1, Equiv.swap_apply_left]
          rw [hε_σ, hε_ρ, hπk, hk1, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
        · by_cases hk2 : k = p.succ
          · have hnot : ¬ (u ∈ (σ₁.face k).1.1 ∧ v ∈ (σ₁.face k).1.1) := by
              rintro ⟨-, hv_mem⟩; simp [RealizationCell.face_val, hk2, hpv] at hv_mem
            have hε_ρ : ε_ρ = 1 := by
              dsimp only [ε_ρ]
              rw [relabelCellPerm_swap_eq_one huv hadj _ _ rfl hnot, map_one, Units.val_one]
            have hπk : π_σ k = p.castSucc := by
              dsimp only [π_σ]; rw [hp_perm, hk2, Equiv.swap_apply_right]
            rw [hε_σ, hε_ρ, hπk, hk2, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
          · have hπk : π_σ k = k := by
              dsimp only [π_σ]; rw [hp_perm, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
            have hu_mem : u ∈ (σ₁.face k).1.1 := by
              simp only [RealizationCell.face_val, Finset.mem_erase]
              refine ⟨fun huk ↦ hk1 (σ₁.strictMono_vertexEmbedding.injective
                (huk.symm.trans hpu.symm)), hboth.1⟩
            have hv_mem : v ∈ (σ₁.face k).1.1 := by
              simp only [RealizationCell.face_val, Finset.mem_erase]
              refine ⟨fun hvk ↦ hk2 (σ₁.strictMono_vertexEmbedding.injective
                (hvk.symm.trans hpv.symm)), hboth.2⟩
            obtain ⟨q, -, -, -, hq_perm⟩ :=
              relabelCellPerm_swap_adj huv hadj (σ₁.face k) ρ₂ rfl hu_mem hv_mem
            have hε_ρ : ε_ρ = -1 := by
              dsimp only [ε_ρ]
              rw [hq_perm, Equiv.Perm.sign_swap (@Fin.castSucc_lt_succ _ q).ne]; rfl
            rw [hε_σ, hε_ρ, hπk]
      · have hε_σ : ε_σ = 1 := by
          dsimp only [ε_σ, π_σ]
          rw [relabelCellPerm_swap_eq_one huv hadj _ _ rfl hboth, map_one, Units.val_one]
        have hnot_ρ : ¬ (u ∈ (σ₁.face k).1.1 ∧ v ∈ (σ₁.face k).1.1) := fun ⟨hu', hv'⟩ ↦
          hboth ⟨RealizationCell.face_val_subset σ₁ k hu', RealizationCell.face_val_subset σ₁ k hv'⟩
        have hε_ρ : ε_ρ = 1 := by
          dsimp only [ε_ρ]
          rw [relabelCellPerm_swap_eq_one huv hadj _ _ rfl hnot_ρ, map_one, Units.val_one]
        have hπk : π_σ k = k := by
          dsimp only [π_σ]; rw [relabelCellPerm_swap_eq_one huv hadj _ _ rfl hboth]; rfl
        rw [hε_σ, hε_ρ, hπk]
    · push Not at hex
      have hs1 : (∑ j : Fin 4, if σ₁.face j = ρ₁ then (-1 : ℤ) ^ (π_σ j : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [hex j]
      have hs2 : (∑ j : Fin 4, if σ₁.face j = ρ₁ then (-1 : ℤ) ^ (j : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [hex j]
      rw [hs1, hs2, mul_zero, mul_zero]
  simp only [AbstractSimplicialComplex.outBoundary_succ, Finsupp.ext_iff, Finsupp.zero_apply]
  constructor
  · intro h1 ρ₂
    obtain ⟨ρ₁, rfl⟩ := (relabelCell_bijective h.faces_iff).2 ρ₂
    rw [hbdry ρ₁, h1 ρ₁, mul_zero]
  · intro h2 ρ₁
    have hmul := h2 (relabelCell h.faces_iff ρ₁)
    rw [hbdry ρ₁] at hmul
    have hne : ((Equiv.Perm.sign (relabelCellPerm (Equiv.swap u v) ρ₁
        (relabelCell h.faces_iff ρ₁) (relabelCell_val h.faces_iff ρ₁)) : ℤˣ) : ℤ) ≠ 0 :=
      Units.ne_zero _
    exact (mul_eq_zero.mp hmul).resolve_left hne

private noncomputable def swap2Cochain {ι : Type u₁} [DecidableEq ι] [LinearOrder ι]
    {G : Type v} {A : Type w} [Group G] [CommGroup A]
    {K₁ : AbstractSimplicialComplex ι} (u v : ι) (α : (Fin 3 → G) → A)
    (φ₁ : FlatColoring K₁ G) (ρ : RealizationCell K₁ 2) : A :=
  if ρ.vertexEmbedding 0 = u ∧ ρ.vertexEmbedding 1 = v then
    α ![1, 1, φ₁.eval (pair_mem_of_cell ρ 0 2)] *
      α ![φ₁.eval (pair_mem_of_cell ρ 0 1), φ₁.eval (pair_mem_of_cell ρ 1 0),
        φ₁.eval (pair_mem_of_cell ρ 0 2)]
  else if ρ.vertexEmbedding 1 = u ∧ ρ.vertexEmbedding 2 = v then
    (α ![φ₁.eval (pair_mem_of_cell ρ 0 1), 1, 1] *
      α ![φ₁.eval (pair_mem_of_cell ρ 0 1), φ₁.eval (pair_mem_of_cell ρ 1 2),
        φ₁.eval (pair_mem_of_cell ρ 2 1)])⁻¹
  else 1

private lemma addGroupCocycle_three_eq {G : Type v} {A : Type w} [Group G] [CommGroup A]
    {α : (Fin 3 → G) → A} (hα : IsGroupCocycle 3 α) (a b c d : G) :
    Additive.ofMul (α ![b, c, d]) + -Additive.ofMul (α ![a * b, c, d]) +
      Additive.ofMul (α ![a, b * c, d]) + -Additive.ofMul (α ![a, b, c * d]) +
      Additive.ofMul (α ![a, b, c]) = 0 := by
  have h := congrArg Additive.ofMul ((isGroupCocycle_three_iff α).mp hα a b c d)
  simpa [ofMul_mul, ofMul_inv, ofMul_one] using h

private lemma cocycle_swap_of_two_eq {M : Type w} [CommGroup M] {lhs rhs : M}
    {x y : Additive M} (hx : x = 0) (hy : y = 0)
    (h : Additive.ofMul lhs - Additive.ofMul rhs = x + y) : lhs = rhs := by
  apply Additive.ofMul.injective
  rw [← sub_eq_zero, h, hx, hy, zero_add]

private lemma cocycle_swap_zero {G : Type v} {A : Type w} [Group G] [CommGroup A]
    {α : (Fin 3 → G) → A} (hα : IsGroupCocycle 3 α) (g h k : G) :
    α ![g, h, k] * α ![g⁻¹, g * h, k] =
      (α ![1, 1, g * (h * k)] * α ![g, g⁻¹, g * (h * k)]) *
        (α ![1, 1, g * h] * α ![g, g⁻¹, g * h])⁻¹ :=
  cocycle_swap_of_two_eq (addGroupCocycle_three_eq hα g g⁻¹ (g * h) k)
    (addGroupCocycle_three_eq hα 1 1 (g * h) k) <| by
    simp only [inv_mul_cancel_left, mul_inv_cancel, one_mul, mul_assoc, ofMul_mul, ofMul_inv]
    abel

private lemma cocycle_swap_one {G : Type v} {A : Type w} [Group G] [CommGroup A]
    {α : (Fin 3 → G) → A} (hα : IsGroupCocycle 3 α) (g h k : G) :
    α ![g, h, k] * α ![g * h, h⁻¹, h * k] =
      (α ![1, 1, h * k] * α ![h, h⁻¹, h * k]) * (α ![g, 1, 1] * α ![g, h, h⁻¹]) :=
  cocycle_swap_of_two_eq (neg_eq_zero.mpr (addGroupCocycle_three_eq hα g h h⁻¹ (h * k)))
    (neg_eq_zero.mpr (addGroupCocycle_three_eq hα g 1 1 (h * k))) <| by
    simp only [one_mul, mul_one, mul_inv_cancel, inv_mul_cancel_left, ofMul_mul]
    abel

private lemma cocycle_swap_two {G : Type v} {A : Type w} [Group G] [CommGroup A]
    {α : (Fin 3 → G) → A} (hα : IsGroupCocycle 3 α) (g h k : G) :
    α ![g, h, k] * α ![g, h * k, k⁻¹] =
      (α ![h, 1, 1] * α ![h, k, k⁻¹])⁻¹ * (α ![g * h, 1, 1] * α ![g * h, k, k⁻¹]) :=
  cocycle_swap_of_two_eq (addGroupCocycle_three_eq hα g h k k⁻¹)
    (addGroupCocycle_three_eq hα g h 1 1) <| by
    simp only [mul_inv_cancel, mul_one, ofMul_mul, ofMul_inv]
    abel

private lemma zpow_finset_sum {ι : Type*} {A : Type*} [CommGroup A]
    (a : A) (s : Finset ι) (f : ι → ℤ) : a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

private lemma finset_prod_zpow {ι : Type*} {A : Type*} [CommGroup A]
    (s : Finset ι) (f : ι → A) (n : ℤ) : (∏ i ∈ s, f i) ^ n = ∏ i ∈ s, f i ^ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.prod_insert hi, mul_zpow, ih]

private lemma prod_boundary_swap2Cochain_eq_one {ι : Type u₁}
    [LinearOrder ι] {A : Type w} [CommGroup A] {K₁ : AbstractSimplicialComplex ι}
    [Finite (RealizationCell K₁ 2)] [Fintype (RealizationCell K₁ 3)]
    (c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3)
    (hc₁ : K₁.outBoundary ℤ 3 c₁ = 0) (γ : RealizationCell K₁ 2 → A) :
    ∏ σ₁ : RealizationCell K₁ 3,
      (∏ m : Fin 4, γ (σ₁.face m) ^ ((-1 : ℤ) ^ (m : ℕ))) ^ (c₁ σ₁) = 1 := by
  classical
  let _ : Fintype (RealizationCell K₁ 2) := Fintype.ofFinite _
  have hsum : ∀ ρ : RealizationCell K₁ 2,
      ∑ σ₁ : RealizationCell K₁ 3, c₁ σ₁ *
        (∑ m : Fin 4, if σ₁.face m = ρ then (-1 : ℤ) ^ (m : ℕ) else 0) = 0 := fun ρ ↦ by
    rw [← boundary_eq_sum_face c₁ ρ, ← AbstractSimplicialComplex.outBoundary_succ K₁ ℤ 2, hc₁]
    rfl
  have hid : ∏ ρ : RealizationCell K₁ 2, γ ρ ^ (∑ σ₁ : RealizationCell K₁ 3, c₁ σ₁ *
      (∑ m : Fin 4, if σ₁.face m = ρ then (-1 : ℤ) ^ (m : ℕ) else 0)) = 1 :=
    Finset.prod_eq_one fun ρ _ ↦ by rw [hsum ρ, zpow_zero]
  rw [← hid]
  have h1 :
      (∏ ρ : RealizationCell K₁ 2, γ ρ ^ (∑ σ₁ : RealizationCell K₁ 3, c₁ σ₁ *
          (∑ m : Fin 4, if σ₁.face m = ρ then (-1 : ℤ) ^ (m : ℕ) else 0))) =
        ∏ σ₁ : RealizationCell K₁ 3, ∏ m : Fin 4, ∏ ρ : RealizationCell K₁ 2,
          if σ₁.face m = ρ then γ ρ ^ (c₁ σ₁ * (-1 : ℤ) ^ (m : ℕ)) else 1 := by
    simp_rw [Finset.mul_sum, zpow_finset_sum]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun σ₁ _ ↦ ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun m _ ↦ Finset.prod_congr rfl fun ρ _ ↦ ?_
    split_ifs <;> simp_all
  rw [h1]
  refine Finset.prod_congr rfl fun σ₁ _ ↦ ?_
  rw [finset_prod_zpow]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  simp_rw [eq_comm (a := σ₁.face m)]
  rw [Finset.prod_ite_eq']
  simp [← zpow_mul, mul_comm]

private lemma boltzmannWeight_swap_eq {ι : Type u₁} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} {A : Type w} [Group G] [CommGroup A]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {u v : ι} (huv : u < v) (hadj : ∀ x : ι, x ≤ u ∨ v ≤ x)
    (h : IsRelabeled K₁ c₁ K₂ c₂ (Equiv.swap u v)) (hc₁ : K₁.outBoundary ℤ 3 c₁ = 0)
    {α : (Fin 3 → G) → A} (hα : IsGroupCocycle 3 α) (φ₁ : FlatColoring K₁ G) :
    boltzmannWeight K₁ c₁ α φ₁ =
      boltzmannWeight K₂ c₂ α (relabelAnyFlatColoringEquiv h φ₁) := by
  classical
  let φ₂ := relabelAnyFlatColoringEquiv h φ₁
  let γ := swap2Cochain u v α φ₁
  have hbw_eq : boltzmannWeight K₁ c₁ α φ₁ * (boltzmannWeight K₂ c₂ α φ₂)⁻¹ =
      ∏ σ₁ : RealizationCell K₁ 3,
        (∏ m : Fin 4, γ (σ₁.face m) ^ ((-1 : ℤ) ^ (m : ℕ))) ^ (c₁ σ₁) := by
    rw [boltzmannWeight_def, boltzmannWeight_def,
      ← Equiv.prod_comp (Equiv.ofBijective _ (relabelCell_bijective h.faces_iff)),
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ₁ _ ↦ ?_
    let σ₂ := relabelCell h.faces_iff σ₁
    change simplexWeight α σ₁ φ₁ ^ c₁ σ₁ * (simplexWeight α σ₂ φ₂ ^ c₂ σ₂)⁻¹ = _
    by_cases hboth : u ∈ σ₁.1.1 ∧ v ∈ σ₁.1.1
    · obtain ⟨p, hpu, hpv, heq_set, hp_perm⟩ :=
        relabelCellPerm_swap_adj huv hadj σ₁ σ₂ rfl hboth.1 hboth.2
      have hσ₂_emb : ⇑σ₂.vertexEmbedding = ⇑σ₁.vertexEmbedding :=
        vertexEmbedding_eq_of_set_eq σ₂ σ₁ heq_set
      have hc₂ : c₂ σ₂ = -c₁ σ₁ := by
        rw [h.chain_eq σ₁ σ₂ rfl, hp_perm, Equiv.Perm.sign_swap (@Fin.castSucc_lt_succ _ p).ne]
        norm_num
      rw [hc₂, zpow_neg, inv_inv, ← mul_zpow]; congr 1
      have hsw : ∀ x : ι, Equiv.swap u v (Equiv.swap u v x) = x := fun x ↦ by simp
      have heval₂ : ∀ i j : Fin 4, φ₂.eval (pair_mem_of_cell σ₂ i j) =
          φ₁.eval (by
            have hm := isRelabeled_mem_symm h (pair_mem_of_cell σ₂ i j)
            rwa [Finset.image_insert, Finset.image_singleton, Equiv.symm_swap] at hm) := by
        intro i j
        have hm₁ : ({Equiv.swap u v (σ₂.vertexEmbedding i),
            Equiv.swap u v (σ₂.vertexEmbedding j)} : Finset ι) ∈ K₁ := by
          have hm := isRelabeled_mem_symm h (pair_mem_of_cell σ₂ i j)
          rwa [Finset.image_insert, Finset.image_singleton, Equiv.symm_swap] at hm
        have hm₂ : ({Equiv.swap u v (Equiv.swap u v (σ₂.vertexEmbedding i)),
            Equiv.swap u v (Equiv.swap u v (σ₂.vertexEmbedding j))} : Finset ι) ∈ K₂ := by
          simpa [hsw] using pair_mem_of_cell σ₂ i j
        exact (φ₂.eval_congr (hsw _).symm (hsw _).symm (pair_mem_of_cell σ₂ i j) hm₂).trans
          (relabelAnyFlatColoringEquiv_eval h φ₁ hm₁ hm₂)
      have hcell_face_emb : ∀ (m : Fin 4) (i : Fin 3),
          (σ₁.face m).vertexEmbedding i = σ₁.vertexEmbedding (m.succAbove i) := fun m i ↦ by
        simp [RealizationCell.vertexEmbedding_face]
      let g := φ₁.eval (pair_mem_of_cell σ₁ 0 1)
      let h' := φ₁.eval (pair_mem_of_cell σ₁ 1 2)
      let k := φ₁.eval (pair_mem_of_cell σ₁ 2 3)
      have hw₁ : simplexWeight α σ₁ φ₁ = α ![g, h', k] := by
        rw [simplexWeight_def]; congr 1; ext i
        fin_cases i <;> simp [simplexEdgeTuple_apply, g, h', k]
      fin_cases p <;> dsimp at hpu hpv hp_perm
      · set a₂ := σ₁.vertexEmbedding 2
        set a₃ := σ₁.vertexEmbedding 3
        have hua2 : u < a₂ := hpu ▸ σ₁.strictMono_vertexEmbedding (by decide : (0 : Fin 4) < 2)
        have hva2 : v < a₂ := hpv ▸ σ₁.strictMono_vertexEmbedding (by decide : (1 : Fin 4) < 2)
        have ha23 : a₂ < a₃ := σ₁.strictMono_vertexEmbedding (by decide : (2 : Fin 4) < 3)
        have hva3 : v < a₃ := hva2.trans ha23
        have hua3 : u < a₃ := hua2.trans ha23
        have hw₂ : simplexWeight α σ₂ φ₂ = α ![g⁻¹, g * h', k] := by
          rw [simplexWeight_def]; congr 1; ext i
          simp only [simplexEdgeTuple_apply, heval₂]; fin_cases i <;> dsimp
          · rw [φ₁.eval_congr (by rw [congrFun hσ₂_emb 0, hpu, Equiv.swap_apply_left, ← hpv])
              (by rw [congrFun hσ₂_emb 1, hpv, Equiv.swap_apply_right, ← hpu]) _
              (pair_mem_of_cell σ₁ 1 0), φ₁.eval_symm]
          · rw [φ₁.eval_congr (by rw [congrFun hσ₂_emb 1, hpv, Equiv.swap_apply_right, ← hpu])
              (by rw [congrFun hσ₂_emb 2]; exact Equiv.swap_apply_of_ne_of_ne hua2.ne' hva2.ne')
              _ (pair_mem_of_cell σ₁ 0 2)]
            exact φ₁.eval_triangle _ _ _ (triple_mem_of_cell σ₁ 0 1 2)
          · exact φ₁.eval_congr
              (by rw [congrFun hσ₂_emb 2]; exact Equiv.swap_apply_of_ne_of_ne hua2.ne' hva2.ne')
              (by rw [congrFun hσ₂_emb 3]; exact Equiv.swap_apply_of_ne_of_ne hua3.ne' hva3.ne') _ _
        have hγ : ∏ m : Fin 4, γ (σ₁.face m) ^ ((-1 : ℤ) ^ (m : ℕ)) =
            (α ![1, 1, g * (h' * k)] * α ![g, g⁻¹, g * (h' * k)]) *
              (α ![1, 1, g * h'] * α ![g, g⁻¹, g * h'])⁻¹ := by
          rw [Fin.prod_univ_four]
          have h0 : γ (σ₁.face 0) = 1 := by
            dsimp only [γ, swap2Cochain]
            split_ifs with c1 c2
            · simp only [hcell_face_emb] at c1; exact absurd (c1.1.symm.trans hpv) huv.ne
            · simp only [hcell_face_emb] at c2; exact absurd c2.1 hua2.ne'
            · rfl
          have h1 : γ (σ₁.face 1) = 1 := by
            dsimp only [γ, swap2Cochain]
            split_ifs with c1 c2
            · simp only [hcell_face_emb] at c1; exact absurd c1.2 hva2.ne'
            · simp only [hcell_face_emb] at c2; exact absurd c2.1 hua2.ne'
            · rfl
          have h2 : γ (σ₁.face 2) = α ![1, 1, g * (h' * k)] * α ![g, g⁻¹, g * (h' * k)] := by
            dsimp only [γ, swap2Cochain]; split_ifs with c1 c2
            · have h01 : φ₁.eval (pair_mem_of_cell (σ₁.face 2) 0 1) = g :=
                φ₁.eval_congr (hcell_face_emb 2 0) (hcell_face_emb 2 1) _ _
              have h10 : φ₁.eval (pair_mem_of_cell (σ₁.face 2) 1 0) = g⁻¹ := by
                rw [← h01]; exact φ₁.eval_symm _ _
              have h03 : φ₁.eval (pair_mem_of_cell (σ₁.face 2) 0 2) = g * (h' * k) := by
                rw [φ₁.eval_congr ((hcell_face_emb 2 0).trans (congrArg σ₁.vertexEmbedding
                    (by decide)))
                  ((hcell_face_emb 2 2).trans (congrArg σ₁.vertexEmbedding (by decide))) _
                  (pair_mem_of_cell σ₁ 0 3), φ₁.eval_triangle (pair_mem_of_cell σ₁ 0 1)
                  (pair_mem_of_cell σ₁ 1 3) _ (triple_mem_of_cell σ₁ 0 1 3)]
                congr 1; exact φ₁.eval_triangle _ _ _ (triple_mem_of_cell σ₁ 1 2 3)
              rw [h03, h01, h10]
            · exact absurd ⟨(hcell_face_emb 2 0).trans hpu, (hcell_face_emb 2 1).trans hpv⟩ c1
            · exact absurd ⟨(hcell_face_emb 2 0).trans hpu, (hcell_face_emb 2 1).trans hpv⟩ c1
          have h3 : γ (σ₁.face 3) = α ![1, 1, g * h'] * α ![g, g⁻¹, g * h'] := by
            dsimp only [γ, swap2Cochain]; split_ifs with c1 c2
            · have h01 : φ₁.eval (pair_mem_of_cell (σ₁.face 3) 0 1) = g :=
                φ₁.eval_congr (hcell_face_emb 3 0) (hcell_face_emb 3 1) _ _
              have h10 : φ₁.eval (pair_mem_of_cell (σ₁.face 3) 1 0) = g⁻¹ := by
                rw [← h01]; exact φ₁.eval_symm _ _
              have h02 : φ₁.eval (pair_mem_of_cell (σ₁.face 3) 0 2) = g * h' := by
                rw [φ₁.eval_congr (hcell_face_emb 3 0) (hcell_face_emb 3 2) _
                  (pair_mem_of_cell σ₁ 0 2)]
                exact φ₁.eval_triangle _ _ _ (triple_mem_of_cell σ₁ 0 1 2)
              rw [h02, h01, h10]
            · exact absurd ⟨(hcell_face_emb 3 0).trans hpu, (hcell_face_emb 3 1).trans hpv⟩ c1
            · exact absurd ⟨(hcell_face_emb 3 0).trans hpu, (hcell_face_emb 3 1).trans hpv⟩ c1
          rw [h0, h1, h2, h3]; simp
        rw [hw₁, hw₂, hγ]; exact cocycle_swap_zero hα g h' k
      · set a₀ := σ₁.vertexEmbedding 0
        set a₃ := σ₁.vertexEmbedding 3
        have ha0u : a₀ < u := hpu ▸ σ₁.strictMono_vertexEmbedding (by decide : (0 : Fin 4) < 1)
        have ha0v : a₀ < v := ha0u.trans huv
        have hva3 : v < a₃ := hpv ▸ σ₁.strictMono_vertexEmbedding (by decide : (2 : Fin 4) < 3)
        have hua3 : u < a₃ := huv.trans hva3
        have hw₂ : simplexWeight α σ₂ φ₂ = α ![g * h', h'⁻¹, h' * k] := by
          rw [simplexWeight_def]; congr 1; ext i
          simp only [simplexEdgeTuple_apply, heval₂]; fin_cases i <;> dsimp
          · rw [φ₁.eval_congr
              (by rw [congrFun hσ₂_emb 0]; exact Equiv.swap_apply_of_ne_of_ne ha0u.ne ha0v.ne)
              (by rw [congrFun hσ₂_emb 1, hpu, Equiv.swap_apply_left, ← hpv]) _
              (pair_mem_of_cell σ₁ 0 2)]
            exact φ₁.eval_triangle _ _ _ (triple_mem_of_cell σ₁ 0 1 2)
          · rw [φ₁.eval_congr (by rw [congrFun hσ₂_emb 1, hpu, Equiv.swap_apply_left, ← hpv])
              (by rw [congrFun hσ₂_emb 2, hpv, Equiv.swap_apply_right, ← hpu]) _
              (pair_mem_of_cell σ₁ 2 1), φ₁.eval_symm]
          · rw [φ₁.eval_congr (by rw [congrFun hσ₂_emb 2, hpv, Equiv.swap_apply_right, ← hpu])
              (by rw [congrFun hσ₂_emb 3]; exact Equiv.swap_apply_of_ne_of_ne hua3.ne' hva3.ne')
              _ (pair_mem_of_cell σ₁ 1 3)]
            exact φ₁.eval_triangle _ _ _ (triple_mem_of_cell σ₁ 1 2 3)
        have hγ : ∏ m : Fin 4, γ (σ₁.face m) ^ ((-1 : ℤ) ^ (m : ℕ)) =
            (α ![1, 1, h' * k] * α ![h', h'⁻¹, h' * k]) * (α ![g, 1, 1] * α ![g, h', h'⁻¹]) := by
          rw [Fin.prod_univ_four]
          have h0 : γ (σ₁.face 0) = α ![1, 1, h' * k] * α ![h', h'⁻¹, h' * k] := by
            dsimp only [γ, swap2Cochain]; split_ifs with c1 c2
            · have h12 : φ₁.eval (pair_mem_of_cell (σ₁.face 0) 0 1) = h' :=
                φ₁.eval_congr (hcell_face_emb 0 0) (hcell_face_emb 0 1) _ _
              have h21 : φ₁.eval (pair_mem_of_cell (σ₁.face 0) 1 0) = h'⁻¹ := by
                rw [← h12]; exact φ₁.eval_symm _ _
              have h13 : φ₁.eval (pair_mem_of_cell (σ₁.face 0) 0 2) = h' * k := by
                rw [φ₁.eval_congr (hcell_face_emb 0 0) (hcell_face_emb 0 2) _
                  (pair_mem_of_cell σ₁ 1 3)]
                exact φ₁.eval_triangle _ _ _ (triple_mem_of_cell σ₁ 1 2 3)
              rw [h13, h12, h21]
            · exact absurd ⟨(hcell_face_emb 0 0).trans hpu, (hcell_face_emb 0 1).trans hpv⟩ c1
            · exact absurd ⟨(hcell_face_emb 0 0).trans hpu, (hcell_face_emb 0 1).trans hpv⟩ c1
          have h1 : γ (σ₁.face 1) = 1 := by
            dsimp only [γ, swap2Cochain]
            split_ifs with c1 c2
            · simp only [hcell_face_emb] at c1; exact absurd c1.1 ha0u.ne
            · simp only [hcell_face_emb] at c2; exact absurd (c2.1.symm.trans hpv) huv.ne
            · rfl
          have h2 : γ (σ₁.face 2) = 1 := by
            dsimp only [γ, swap2Cochain]
            split_ifs with c1 c2
            · simp only [hcell_face_emb] at c1; exact absurd c1.1 ha0u.ne
            · simp only [hcell_face_emb] at c2; exact absurd c2.2 hva3.ne'
            · rfl
          have h3 : γ (σ₁.face 3) = (α ![g, 1, 1] * α ![g, h', h'⁻¹])⁻¹ := by
            dsimp only [γ, swap2Cochain]
            split_ifs with c1 c2
            · simp only [hcell_face_emb] at c1; exact absurd c1.1 ha0u.ne
            · have h01 : φ₁.eval (pair_mem_of_cell (σ₁.face 3) 0 1) = g :=
                φ₁.eval_congr (hcell_face_emb 3 0) (hcell_face_emb 3 1) _ _
              have h12 : φ₁.eval (pair_mem_of_cell (σ₁.face 3) 1 2) = h' :=
                φ₁.eval_congr (hcell_face_emb 3 1) (hcell_face_emb 3 2) _ _
              have h21 : φ₁.eval (pair_mem_of_cell (σ₁.face 3) 2 1) = h'⁻¹ := by
                rw [← h12]; exact φ₁.eval_symm _ _
              rw [h01, h12, h21]
            · exact absurd ⟨(hcell_face_emb 3 1).trans (by rw [show (3 : Fin 4).succAbove 1 = 1 by
                decide, hpu]), (hcell_face_emb 3 2).trans (by rw [show (3 : Fin 4).succAbove 2 = 2
                by decide, hpv])⟩ c2
          rw [h0, h1, h2, h3]; simp
        rw [hw₁, hw₂, hγ]; exact cocycle_swap_one hα g h' k
      · set a₀ := σ₁.vertexEmbedding 0
        set a₁ := σ₁.vertexEmbedding 1
        have ha1u : a₁ < u := hpu ▸ σ₁.strictMono_vertexEmbedding (by decide : (1 : Fin 4) < 2)
        have ha0u : a₀ < u :=
          (σ₁.strictMono_vertexEmbedding (by decide : (0 : Fin 4) < 1)).trans ha1u
        have ha0v : a₀ < v := ha0u.trans huv
        have ha1v : a₁ < v := ha1u.trans huv
        have hw₂ : simplexWeight α σ₂ φ₂ = α ![g, h' * k, k⁻¹] := by
          rw [simplexWeight_def]; congr 1; ext i
          simp only [simplexEdgeTuple_apply, heval₂]; fin_cases i <;> dsimp
          · exact φ₁.eval_congr
              (by rw [congrFun hσ₂_emb 0]; exact Equiv.swap_apply_of_ne_of_ne ha0u.ne ha0v.ne)
              (by rw [congrFun hσ₂_emb 1]; exact Equiv.swap_apply_of_ne_of_ne ha1u.ne ha1v.ne) _ _
          · rw [φ₁.eval_congr
              (by rw [congrFun hσ₂_emb 1]; exact Equiv.swap_apply_of_ne_of_ne ha1u.ne ha1v.ne)
              (by rw [congrFun hσ₂_emb 2, hpu, Equiv.swap_apply_left, ← hpv]) _
              (pair_mem_of_cell σ₁ 1 3)]
            exact φ₁.eval_triangle _ _ _ (triple_mem_of_cell σ₁ 1 2 3)
          · rw [φ₁.eval_congr (by rw [congrFun hσ₂_emb 2, hpu, Equiv.swap_apply_left, ← hpv])
              (by rw [congrFun hσ₂_emb 3, hpv, Equiv.swap_apply_right, ← hpu]) _
              (pair_mem_of_cell σ₁ 3 2), φ₁.eval_symm]
        have hγ : ∏ m : Fin 4, γ (σ₁.face m) ^ ((-1 : ℤ) ^ (m : ℕ)) =
            (α ![h', 1, 1] * α ![h', k, k⁻¹])⁻¹ * (α ![g * h', 1, 1] * α ![g * h', k, k⁻¹]) := by
          rw [Fin.prod_univ_four]
          have h0 : γ (σ₁.face 0) = (α ![h', 1, 1] * α ![h', k, k⁻¹])⁻¹ := by
            dsimp only [γ, swap2Cochain]
            split_ifs with c1 c2
            · simp only [hcell_face_emb] at c1; exact absurd c1.1 ha1u.ne
            · have h12 : φ₁.eval (pair_mem_of_cell (σ₁.face 0) 0 1) = h' :=
                φ₁.eval_congr (hcell_face_emb 0 0) (hcell_face_emb 0 1) _ _
              have h23 : φ₁.eval (pair_mem_of_cell (σ₁.face 0) 1 2) = k :=
                φ₁.eval_congr (hcell_face_emb 0 1) (hcell_face_emb 0 2) _ _
              have h32 : φ₁.eval (pair_mem_of_cell (σ₁.face 0) 2 1) = k⁻¹ := by
                rw [← h23]; exact φ₁.eval_symm _ _
              rw [h12, h23, h32]
            · exact absurd ⟨(hcell_face_emb 0 1).trans hpu, (hcell_face_emb 0 2).trans hpv⟩ c2
          have h1 : γ (σ₁.face 1) = (α ![g * h', 1, 1] * α ![g * h', k, k⁻¹])⁻¹ := by
            dsimp only [γ, swap2Cochain]
            split_ifs with c1 c2
            · simp only [hcell_face_emb] at c1; exact absurd c1.1 ha0u.ne
            · have h02 : φ₁.eval (pair_mem_of_cell (σ₁.face 1) 0 1) = g * h' := by
                rw [φ₁.eval_congr (hcell_face_emb 1 0) (hcell_face_emb 1 1) _
                  (pair_mem_of_cell σ₁ 0 2)]
                exact φ₁.eval_triangle _ _ _ (triple_mem_of_cell σ₁ 0 1 2)
              have h23 : φ₁.eval (pair_mem_of_cell (σ₁.face 1) 1 2) = k :=
                φ₁.eval_congr (hcell_face_emb 1 1) ((hcell_face_emb 1 2).trans
                  (congrArg σ₁.vertexEmbedding (by decide))) _ (pair_mem_of_cell σ₁ 2 3)
              have h32 : φ₁.eval (pair_mem_of_cell (σ₁.face 1) 2 1) = k⁻¹ := by
                rw [← h23]; exact φ₁.eval_symm _ _
              rw [h02, h23, h32]
            · exact absurd ⟨(hcell_face_emb 1 1).trans hpu, (hcell_face_emb 1 2).trans
                (by rw [show (1 : Fin 4).succAbove 2 = 3 by decide, hpv])⟩ c2
          have h2 : γ (σ₁.face 2) = 1 := by
            dsimp only [γ, swap2Cochain]; split_ifs with c1 c2
            · simp only [hcell_face_emb] at c1; exact absurd c1.1 ha0u.ne
            · simp only [hcell_face_emb] at c2
              rw [show (2 : Fin 4).succAbove 1 = 1 by decide] at c2; exact absurd c2.1 ha1u.ne
            · rfl
          have h3 : γ (σ₁.face 3) = 1 := by
            dsimp only [γ, swap2Cochain]; split_ifs with c1 c2
            · simp only [hcell_face_emb] at c1; exact absurd c1.1 ha0u.ne
            · simp only [hcell_face_emb] at c2
              rw [show (3 : Fin 4).succAbove 1 = 1 by decide] at c2; exact absurd c2.1 ha1u.ne
            · rfl
          rw [h0, h1, h2, h3]; simp
        rw [hw₁, hw₂, hγ]; exact cocycle_swap_two hα g h' k
    · have hperm := relabelCellPerm_swap_eq_one huv hadj σ₁ σ₂ rfl hboth
      have hc₂ : c₂ σ₂ = c₁ σ₁ := by
        rw [h.chain_eq σ₁ σ₂ rfl, hperm, map_one, Units.val_one, one_mul]
      have hσ_emb : ⇑σ₂.vertexEmbedding = Equiv.swap u v ∘ ⇑σ₁.vertexEmbedding := by
        ext i; have he := relabelCellPerm_apply (Equiv.swap u v) σ₁ σ₂ rfl i
        rwa [hperm, Equiv.Perm.one_apply] at he
      have hw : simplexWeight α σ₁ φ₁ = simplexWeight α σ₂ φ₂ := by
        rw [simplexWeight_def, simplexWeight_def]; congr 1; ext i
        simp only [simplexEdgeTuple_apply]
        have hev := (relabelAnyFlatColoringEquiv_eval h φ₁
          (pair_mem_of_cell σ₁ i.castSucc i.succ) (by
            have hm := (h.faces_iff _).mpr (pair_mem_of_cell σ₁ i.castSucc i.succ)
            rwa [image_pair_fn] at hm)).symm
        exact hev.trans (φ₂.eval_congr
          (congrFun hσ_emb i.castSucc).symm (congrFun hσ_emb i.succ).symm _ _)
      have hγ : ∏ m : Fin 4, γ (σ₁.face m) ^ ((-1 : ℤ) ^ (m : ℕ)) = 1 := by
        refine Finset.prod_eq_one fun m _ ↦ ?_
        have hnot_m : ¬ (u ∈ (σ₁.face m).1.1 ∧ v ∈ (σ₁.face m).1.1) := fun ⟨hu', hv'⟩ ↦
          hboth ⟨RealizationCell.face_val_subset σ₁ m hu', RealizationCell.face_val_subset σ₁ m hv'⟩
        have hm1 : γ (σ₁.face m) = 1 := by
          dsimp only [γ, swap2Cochain]; split_ifs with c1 c2
          · exact absurd ⟨c1.1 ▸ (σ₁.face m).vertexEmbedding_mem 0,
              c1.2 ▸ (σ₁.face m).vertexEmbedding_mem 1⟩ hnot_m
          · exact absurd ⟨c2.1 ▸ (σ₁.face m).vertexEmbedding_mem 1,
              c2.2 ▸ (σ₁.face m).vertexEmbedding_mem 2⟩ hnot_m
          · rfl
        rw [hm1, one_zpow]
      rw [hw, hc₂, mul_inv_cancel, hγ, one_zpow]
  have hprod := prod_boundary_swap2Cochain_eq_one c₁ hc₁ γ
  rw [hprod] at hbw_eq; exact eq_of_mul_inv_eq_one hbw_eq

private lemma flatColoring_toFun_congr {ι : Type u₁} [DecidableEq ι] {G : Type v} [Group G]
    {K : AbstractSimplicialComplex ι} (φ : FlatColoring K G) {u₁ v₁ u₂ v₂ : ι}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (h₁ : ({u₁, v₁} : Finset ι) ∈ K)
    (h₂ : ({u₂, v₂} : Finset ι) ∈ K) :
    φ.toFun ⟨(u₁, v₁), h₁⟩ = φ.toFun ⟨(u₂, v₂), h₂⟩ := by
  rw [← FlatColoring.eval_def, ← FlatColoring.eval_def]
  exact φ.eval_congr hu hv h₁ h₂

private lemma relabelAny_comp {ι₁ : Type u₁} {ι₂ : Type u₂} {ι₃ : Type u₃}
    [DecidableEq ι₁] [LinearOrder ι₁] [DecidableEq ι₂] [LinearOrder ι₂]
    [DecidableEq ι₃] [LinearOrder ι₃] {G : Type v} [Group G] {d : ℕ}
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ d}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ d}
    {K₃ : AbstractSimplicialComplex ι₃} {c₃ : TauCeti.OrderedSimplicialChain K₃ ℤ d}
    {e₁ : ι₁ ≃ ι₂} {e₂ : ι₂ ≃ ι₃}
    (h₁₂ : IsRelabeled K₁ c₁ K₂ c₂ e₁) (h₂₃ : IsRelabeled K₂ c₂ K₃ c₃ e₂)
    (φ₁ : FlatColoring K₁ G) :
    relabelAnyFlatColoringEquiv h₂₃ (relabelAnyFlatColoringEquiv h₁₂ φ₁) =
      relabelAnyFlatColoringEquiv (isRelabeled_trans h₁₂ h₂₃) φ₁ := by
  ext a b hab
  simp only [relabelAnyFlatColoringEquiv, FlatColoring.eval_def]
  exact flatColoring_toFun_congr φ₁ rfl rfl _ _

private lemma fin_perm_relabeled_aux : ∀ (n : ℕ) (π : Equiv.Perm (Fin n))
    {K₁ : AbstractSimplicialComplex (Fin n)} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex (Fin n)} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    (h : IsRelabeled K₁ c₁ K₂ c₂ π),
    (K₁.outBoundary ℤ 3 c₁ = 0 ↔ K₂.outBoundary ℤ 3 c₂ = 0) ∧
    (K₁.outBoundary ℤ 3 c₁ = 0 → ∀ {G : Type v} {A : Type w} [Group G] [CommGroup A]
      {α : (Fin 3 → G) → A} (_hα : IsGroupCocycle 3 α) (φ₁ : FlatColoring K₁ G),
      boltzmannWeight K₁ c₁ α φ₁ =
        boltzmannWeight K₂ c₂ α (relabelAnyFlatColoringEquiv h φ₁)) := by
  intro n π
  cases n with
  | zero =>
    intro K₁ c₁ K₂ c₂ h
    have hπ : π = 1 := Subsingleton.elim π 1; subst hπ
    have ho : IsOrderRelabeled K₁ c₁ K₂ c₂ (OrderIso.refl (Fin 0)) :=
      ⟨h.faces_iff, fun σ₁ σ₂ hσ ↦ by
        have hc := h.chain_eq σ₁ σ₂ hσ
        change c₂ σ₂ = ((Equiv.Perm.sign (relabelCellPerm (OrderIso.refl (Fin 0)).toEquiv
          σ₁ σ₂ hσ) : ℤˣ) : ℤ) * c₁ σ₁ at hc
        rw [relabelCellPerm_orderIso (OrderIso.refl _), map_one, Units.val_one, one_mul] at hc
        exact hc.symm⟩
    refine ⟨outBoundary_eq_zero_iff_of_isOrderRelabeled ho, fun _ {G} {A} _ _ {α} _ φ₁ ↦ ?_⟩
    have heqv : relabelAnyFlatColoringEquiv h φ₁ = relabelFlatColoringEquiv ho φ₁ := by
      ext a; exact Fin.elim0 a
    rw [heqv]; exact boltzmannWeight_relabel_eq ho α φ₁
  | succ m =>
    have hmem : π ∈ Submonoid.closure (Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ m]; exact Submonoid.mem_top π
    induction hmem using Submonoid.closure_induction with
    | one =>
      intro K₁ c₁ K₂ c₂ h
      have ho : IsOrderRelabeled K₁ c₁ K₂ c₂ (OrderIso.refl (Fin (m + 1))) :=
        ⟨h.faces_iff, fun σ₁ σ₂ hσ ↦ by
          have hc := h.chain_eq σ₁ σ₂ hσ
          change c₂ σ₂ = ((Equiv.Perm.sign (relabelCellPerm (OrderIso.refl (Fin (m + 1))).toEquiv
            σ₁ σ₂ hσ) : ℤˣ) : ℤ) * c₁ σ₁ at hc
          rw [relabelCellPerm_orderIso (OrderIso.refl _), map_one, Units.val_one, one_mul] at hc
          exact hc.symm⟩
      refine ⟨outBoundary_eq_zero_iff_of_isOrderRelabeled ho, fun _ {G} {A} _ _ {α} _ φ₁ ↦ ?_⟩
      have heqv : relabelAnyFlatColoringEquiv h φ₁ = relabelFlatColoringEquiv ho φ₁ := by
        ext a b hab; rw [FlatColoring.eval_def, FlatColoring.eval_def]; rfl
      rw [heqv]; exact boltzmannWeight_relabel_eq ho α φ₁
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx; intro K₁ c₁ K₂ c₂ h
      have hadj : ∀ z : Fin (m + 1), z ≤ i.castSucc ∨ i.succ ≤ z := fun z ↦ by
        rw [Fin.le_def, Fin.le_def]; change (z : ℕ) ≤ (i : ℕ) ∨ (i : ℕ) + 1 ≤ (z : ℕ); omega
      exact ⟨outBoundary_eq_zero_iff_of_swap (@Fin.castSucc_lt_succ _ i) hadj h,
        fun hc₁ {G} {A} _ _ {α} hα φ₁ ↦
          boltzmannWeight_swap_eq (@Fin.castSucc_lt_succ _ i) hadj h hc₁ hα φ₁⟩
    | mul f g _ _ ihf ihg =>
      intro K₁ c₁ K₂ c₂ h
      let K_mid := relabelComplex K₁ g; let c_mid := relabelChain c₁ g
      have hg : IsRelabeled K₁ c₁ K_mid c_mid g := isRelabeled_relabelComplex K₁ c₁ g
      have hf : IsRelabeled K_mid c_mid K₂ c₂ f := isRelabeled_congr
        (by ext z; simp [Equiv.Perm.mul_def]) (isRelabeled_trans (isRelabeled_symm hg) h)
      have rg := ihg hg; have rf := ihf hf
      refine ⟨rg.1.trans rf.1, fun hc₁ {G} {A} _ _ {α} hα φ₁ ↦ ?_⟩
      have heqv : relabelAnyFlatColoringEquiv h φ₁ =
          relabelAnyFlatColoringEquiv hf (relabelAnyFlatColoringEquiv hg φ₁) := by
        rw [relabelAny_comp hg hf φ₁]
      exact (rg.2 hc₁ hα φ₁).trans (by rw [heqv]; exact rf.2 (rg.1.mp hc₁) hα _)

/-- Arbitrary vertex relabeling `IsRelabeled` preserves closedness of oriented 3-chains:
`K₁.outBoundary ℤ 3 c₁ = 0 ↔ K₂.outBoundary ℤ 3 c₂ = 0`. -/
theorem outBoundary_eq_zero_iff_of_isRelabeled {ι₁ : Type u₁} {ι₂ : Type u₂} [Finite ι₁]
    [DecidableEq ι₁] [LinearOrder ι₁] [Finite ι₂] [DecidableEq ι₂] [LinearOrder ι₂]
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {e : ι₁ ≃ ι₂} (h : IsRelabeled K₁ c₁ K₂ c₂ e) :
    K₁.outBoundary ℤ 3 c₁ = 0 ↔ K₂.outBoundary ℤ 3 c₂ = 0 := by
  let _ : Fintype ι₁ := Fintype.ofFinite ι₁; let _ : Fintype ι₂ := Fintype.ofFinite ι₂
  let n := Fintype.card ι₁
  let e₁ : ι₁ ≃o Fin n := (Fintype.orderIsoFinOfCardEq ι₁ rfl).symm
  let e₂ : ι₂ ≃o Fin n := (Fintype.orderIsoFinOfCardEq ι₂ (Fintype.card_congr e).symm).symm
  let π : Equiv.Perm (Fin n) := (e₁.toEquiv.symm.trans e).trans e₂.toEquiv
  have hab : IsRelabeled (relabelComplex K₁ e₁.toEquiv) (relabelChain c₁ e₁.toEquiv)
      (relabelComplex K₂ e₂.toEquiv) (relabelChain c₂ e₂.toEquiv) π :=
    isRelabeled_congr (by ext x; rfl) <|
      isRelabeled_trans (isRelabeled_trans (isRelabeled_symm
        (isRelabeled_relabelComplex K₁ c₁ e₁.toEquiv)) h)
        (isRelabeled_relabelComplex K₂ c₂ e₂.toEquiv)
  exact (outBoundary_eq_zero_iff_of_isOrderRelabeled
      (isOrderRelabeled_relabelComplex K₁ c₁ e₁)).trans
    ((fin_perm_relabeled_aux.{0, 0} n π hab).1.trans
      (outBoundary_eq_zero_iff_of_isOrderRelabeled
        (isOrderRelabeled_relabelComplex K₂ c₂ e₂)).symm)

/-- **Boltzmann weight invariance under arbitrary vertex relabeling**: for any closed 3-chain
(`K₁.outBoundary ℤ 3 c₁ = 0`), any group 3-cocycle `α`, and any vertex relabeling `IsRelabeled`
along `e : ι₁ ≃ ι₂`, the Boltzmann weight is invariant. -/
theorem boltzmannWeight_eq_of_isRelabeled {ι₁ : Type u₁} {ι₂ : Type u₂} [Fintype ι₁]
    [DecidableEq ι₁] [LinearOrder ι₁] [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂]
    {G : Type v} {A : Type w} [Group G] [CommGroup A]
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {e : ι₁ ≃ ι₂} (h : IsRelabeled K₁ c₁ K₂ c₂ e) (hc₁ : K₁.outBoundary ℤ 3 c₁ = 0)
    {α : (Fin 3 → G) → A} (hα : IsGroupCocycle 3 α) (φ₁ : FlatColoring K₁ G) :
    boltzmannWeight K₁ c₁ α φ₁ =
      boltzmannWeight K₂ c₂ α (relabelAnyFlatColoringEquiv h φ₁) := by
  let n := Fintype.card ι₁
  let e₁ : ι₁ ≃o Fin n := (Fintype.orderIsoFinOfCardEq ι₁ rfl).symm
  let e₂ : ι₂ ≃o Fin n := (Fintype.orderIsoFinOfCardEq ι₂ (Fintype.card_congr e).symm).symm
  let π : Equiv.Perm (Fin n) := (e₁.toEquiv.symm.trans e).trans e₂.toEquiv
  have haO := isOrderRelabeled_relabelComplex K₁ c₁ e₁
  have hbO := isOrderRelabeled_relabelComplex K₂ c₂ e₂
  have haR := isRelabeled_relabelComplex K₁ c₁ e₁.toEquiv
  have hbR := isRelabeled_relabelComplex K₂ c₂ e₂.toEquiv
  have hab : IsRelabeled (relabelComplex K₁ e₁.toEquiv) (relabelChain c₁ e₁.toEquiv)
      (relabelComplex K₂ e₂.toEquiv) (relabelChain c₂ e₂.toEquiv) π :=
    isRelabeled_congr (by ext x; rfl)
      (isRelabeled_trans (isRelabeled_trans (isRelabeled_symm haR) h) hbR)
  have hwa : boltzmannWeight K₁ c₁ α φ₁ = boltzmannWeight (relabelComplex K₁ e₁.toEquiv)
      (relabelChain c₁ e₁.toEquiv) α (relabelAnyFlatColoringEquiv haR φ₁) := by
    have heqv : relabelAnyFlatColoringEquiv haR φ₁ = relabelFlatColoringEquiv haO φ₁ := by
      ext a b hab'; rw [FlatColoring.eval_def, FlatColoring.eval_def]; rfl
    rw [heqv]; exact boltzmannWeight_relabel_eq haO α φ₁
  have hwab := (fin_perm_relabeled_aux n π hab).2
    ((outBoundary_eq_zero_iff_of_isOrderRelabeled haO).mp hc₁) hα
    (relabelAnyFlatColoringEquiv haR φ₁)
  have hwb : boltzmannWeight K₂ c₂ α (relabelAnyFlatColoringEquiv h φ₁) =
      boltzmannWeight (relabelComplex K₂ e₂.toEquiv) (relabelChain c₂ e₂.toEquiv) α
        (relabelAnyFlatColoringEquiv hbR (relabelAnyFlatColoringEquiv h φ₁)) := by
    have heqv : relabelAnyFlatColoringEquiv hbR (relabelAnyFlatColoringEquiv h φ₁) =
        relabelFlatColoringEquiv hbO (relabelAnyFlatColoringEquiv h φ₁) := by
      ext a b hab'; rw [FlatColoring.eval_def, FlatColoring.eval_def]; rfl
    rw [heqv]; exact boltzmannWeight_relabel_eq hbO α (relabelAnyFlatColoringEquiv h φ₁)
  have heqv_ab : relabelAnyFlatColoringEquiv hab (relabelAnyFlatColoringEquiv haR φ₁) =
      relabelAnyFlatColoringEquiv hbR (relabelAnyFlatColoringEquiv h φ₁) := by
    rw [relabelAny_comp haR hab φ₁, relabelAny_comp h hbR φ₁]
    ext a b hab'
    simp only [relabelAnyFlatColoringEquiv, FlatColoring.eval_def]
    exact flatColoring_toFun_congr φ₁ (by simp [π]) (by simp [π]) _ _
  rw [hwa, hwab, heqv_ab, ← hwb]

/-- **Dijkgraaf--Witten state-sum invariance under arbitrary vertex relabeling**: for any closed
3-chain (`K₁.outBoundary ℤ 3 c₁ = 0`) and any group 3-cocycle `α`, `dijkgraafWittenStateSum` is
invariant under `IsRelabeled` along any vertex bijection `e : ι₁ ≃ ι₂`. -/
theorem dijkgraafWittenStateSum_eq_of_isRelabeled {ι₁ : Type u₁} {ι₂ : Type u₂} [Fintype ι₁]
    [DecidableEq ι₁] [LinearOrder ι₁] [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂]
    {G : Type v} {A : Type w} {R : Type r} [Group G] [Fintype G] [CommGroup A] [Field R]
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {e : ι₁ ≃ ι₂} (h : IsRelabeled K₁ c₁ K₂ c₂ e) (hc₁ : K₁.outBoundary ℤ 3 c₁ = 0)
    {α : (Fin 3 → G) → A} (hα : IsGroupCocycle 3 α) (χ : A →* R) :
    dijkgraafWittenStateSum K₁ c₁ α χ = dijkgraafWittenStateSum K₂ c₂ α χ := by
  classical
  rw [dijkgraafWittenStateSum_def, dijkgraafWittenStateSum_def,
    dijkgraafWittenUnnormalized_def, dijkgraafWittenUnnormalized_def]
  simp only [vertexCount_eq_card, Fintype.card_congr e]
  congr 1
  rw [← Equiv.sum_comp (relabelAnyFlatColoringEquiv h)]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [boltzmannWeight_eq_of_isRelabeled h hc₁ hα φ]

end ArbitraryRelabeling

end Papers.arxiv_2309_01735
