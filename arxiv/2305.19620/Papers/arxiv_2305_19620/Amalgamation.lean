module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Sandi Klavžar, Mostafa
   Tavakoli, "Graphs whose mixed metric dimension is equal to their order", arXiv:2305.19620,
   https://arxiv.org/abs/2305.19620v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19620.Defs

/-!
# Edge Amalgamation of Simple Graphs and Preservation of Max-mdim (`arXiv:2305.19620`, §2)

This module formalizes the edge-amalgamation construction $A(G, e_G; H, e_H)$ and the preservation
of the max-mdim property under edge amalgamation from Section 2 of
Ali Ghalavand, Sandi Klavžar, and Mostafa Tavakoli, *Graphs whose mixed metric dimension is equal
to their order* (`arXiv:2305.19620`):

1. **Edge amalgamation (`EdgeAmalgVert`, `edgeAmalg`)**: quotient of the disjoint union of two
   simple graphs identifying two chosen edges endpoint-for-endpoint, together with canonical graph
   embeddings (`edgeAmalgInlEmb`, `edgeAmalgInrEmb`), vertex-count formula
   (`Fintype.card V + Fintype.card W - 2`), connectivity (`Connected.edgeAmalg`), and exact vertex
   degree formulas (`degree_edgeAmalg_inl_of_ne`, `degree_edgeAmalg_inr_of_ne`,
   `degree_edgeAmalg_inl_fst`, `degree_edgeAmalg_inl_snd`).
2. **Preservation of max-mdim (`isMaxMdim_edgeAmalg`)**: if `G` and `H` are
   finite max-mdim graphs and `{g, g'}` in `G` and `{h, h'}` in `H` are edges whose endpoints are
   maximal neighbors of each other, then `edgeAmalg hg hh` is a max-mdim graph.

## Main declarations

* `Papers.arxiv_2305_19620.EdgeAmalgVert`, `Papers.arxiv_2305_19620.edgeAmalg`
* `Papers.arxiv_2305_19620.edgeAmalgInl`, `Papers.arxiv_2305_19620.edgeAmalgInr`
* `Papers.arxiv_2305_19620.edgeAmalgEquiv`
* `Papers.arxiv_2305_19620.card_edgeAmalgVert`
* `Papers.arxiv_2305_19620.Connected.edgeAmalg`
* `Papers.arxiv_2305_19620.degree_edgeAmalg_inl_of_ne`,
  `Papers.arxiv_2305_19620.degree_edgeAmalg_inr_of_ne`,
  `Papers.arxiv_2305_19620.degree_edgeAmalg_inl_fst`,
  `Papers.arxiv_2305_19620.degree_edgeAmalg_inl_snd`
* `Papers.arxiv_2305_19620.isMaxMdim_edgeAmalg`

## Source correspondence

* `main.tex` (`arXiv:2305.19620`):
  * Line 223: `EdgeAmalgVert`, `edgeAmalg`, `card_edgeAmalgVert`, `Connected.edgeAmalg`,
    `degree_edgeAmalg_inl_of_ne`, `degree_edgeAmalg_inr_of_ne`, `degree_edgeAmalg_inl_fst`,
    `degree_edgeAmalg_inl_snd`.
  * Lines 225–232, `\label{prop:amalg}`: `isMaxMdim_edgeAmalg`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2305_19620

open SimpleGraph

/-! ### 1. Edge Amalgamation of Simple Graphs and Preservation of Max-mdim -/

section EdgeAmalgamation

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {g g' : V} {h h' : W}

private def EdgeAmalgRel (g g' : V) (h h' : W) (p q : V ⊕ W) : Prop :=
  p = q ∨
  (p = .inl g ∧ q = .inr h) ∨ (p = .inr h ∧ q = .inl g) ∨
  (p = .inl g' ∧ q = .inr h') ∨ (p = .inr h' ∧ q = .inl g')

private lemma edgeAmalgRel_symm {p q : V ⊕ W}
    (hpq : EdgeAmalgRel g g' h h' p q) : EdgeAmalgRel g g' h h' q p := by
  rcases hpq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

private lemma edgeAmalgRel_trans (hg : g ≠ g') (hh : h ≠ h') {p q r : V ⊕ W}
    (hpq : EdgeAmalgRel g g' h h' p q) (hqr : EdgeAmalgRel g g' h h' q r) :
    EdgeAmalgRel g g' h h' p r := by
  rcases hpq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hqr
  · rcases hqr with rfl | ⟨⟨⟩, _⟩ | ⟨_, rfl⟩ | ⟨⟨⟩, _⟩ | ⟨h1, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact absurd (Sum.inr.inj h1) hh
  · rcases hqr with rfl | ⟨_, rfl⟩ | ⟨⟨⟩, _⟩ | ⟨h1, rfl⟩ | ⟨⟨⟩, _⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inl rfl
    · exact absurd (Sum.inl.inj h1) hg
  · rcases hqr with rfl | ⟨⟨⟩, _⟩ | ⟨h1, rfl⟩ | ⟨⟨⟩, _⟩ | ⟨_, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact absurd (Sum.inr.inj h1) hh.symm
    · exact Or.inl rfl
  · rcases hqr with rfl | ⟨h1, rfl⟩ | ⟨⟨⟩, _⟩ | ⟨_, rfl⟩ | ⟨⟨⟩, _⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · exact absurd (Sum.inl.inj h1) hg.symm
    · exact Or.inl rfl

private def edgeAmalgSetoid (hg : g ≠ g') (hh : h ≠ h') : Setoid (V ⊕ W) where
  r := EdgeAmalgRel g g' h h'
  iseqv := ⟨fun _ ↦ Or.inl rfl, edgeAmalgRel_symm, edgeAmalgRel_trans hg hh⟩

/-- Vertex type of the edge amalgamation $A(G, e_G; H, e_H)$ of `G` along `(g, g')` and `H`
along `(h, h')`, obtained as the quotient of `V ⊕ W` identifying `g` with `h` and `g'` with `h'`. -/
def EdgeAmalgVert (hg : G.Adj g g') (hh : H.Adj h h') : Type _ :=
  Quotient (edgeAmalgSetoid hg.ne hh.ne)

/-- Left vertex inclusion `V → EdgeAmalgVert hg hh` into the edge amalgamation. -/
def edgeAmalgInl (hg : G.Adj g g') (hh : H.Adj h h') (v : V) : EdgeAmalgVert hg hh :=
  Quotient.mk (edgeAmalgSetoid hg.ne hh.ne) (.inl v)

/-- Right vertex inclusion `W → EdgeAmalgVert hg hh` into the edge amalgamation. -/
def edgeAmalgInr (hg : G.Adj g g') (hh : H.Adj h h') (w : W) : EdgeAmalgVert hg hh :=
  Quotient.mk (edgeAmalgSetoid hg.ne hh.ne) (.inr w)

/-- `EdgeAmalgVert hg hh` is nonempty since `g` is a vertex of `G`. -/
instance instNonemptyEdgeAmalgVert (hg : G.Adj g g') (hh : H.Adj h h') :
    Nonempty (EdgeAmalgVert hg hh) :=
  ⟨edgeAmalgInl hg hh g⟩

/-- The left inclusion `edgeAmalgInl` is injective. -/
theorem edgeAmalgInl_injective (hg : G.Adj g g') (hh : H.Adj h h') :
    Function.Injective (edgeAmalgInl hg hh) := by
  intro u₁ u₂ h_eq
  rcases (Quotient.exact h_eq : EdgeAmalgRel g g' h h' (.inl u₁) (.inl u₂)) with
    h1 | ⟨_, ⟨⟩⟩ | ⟨⟨⟩, _⟩ | ⟨_, ⟨⟩⟩ | ⟨⟨⟩, _⟩
  exact Sum.inl.inj h1

/-- The right inclusion `edgeAmalgInr` is injective. -/
theorem edgeAmalgInr_injective (hg : G.Adj g g') (hh : H.Adj h h') :
    Function.Injective (edgeAmalgInr hg hh) := by
  intro w₁ w₂ h_eq
  rcases (Quotient.exact h_eq : EdgeAmalgRel g g' h h' (.inr w₁) (.inr w₂)) with
    h1 | ⟨⟨⟩, _⟩ | ⟨_, ⟨⟩⟩ | ⟨⟨⟩, _⟩ | ⟨_, ⟨⟩⟩
  exact Sum.inr.inj h1

/-- Injectivity characterization of `edgeAmalgInl`. -/
@[simp, grind =]
theorem edgeAmalgInl_inj {hg : G.Adj g g'} {hh : H.Adj h h'} {u₁ u₂ : V} :
    edgeAmalgInl hg hh u₁ = edgeAmalgInl hg hh u₂ ↔ u₁ = u₂ :=
  (edgeAmalgInl_injective hg hh).eq_iff

/-- Injectivity characterization of `edgeAmalgInr`. -/
@[simp, grind =]
theorem edgeAmalgInr_inj {hg : G.Adj g g'} {hh : H.Adj h h'} {w₁ w₂ : W} :
    edgeAmalgInr hg hh w₁ = edgeAmalgInr hg hh w₂ ↔ w₁ = w₂ :=
  (edgeAmalgInr_injective hg hh).eq_iff

/-- A left vertex `u : V` and right vertex `w : W` become equal in `EdgeAmalgVert hg hh` if and
only if `(u, w) = (g, h)` or `(u, w) = (g', h')`. -/
theorem edgeAmalgInl_eq_inr_iff {hg : G.Adj g g'} {hh : H.Adj h h'} {u : V} {w : W} :
    edgeAmalgInl hg hh u = edgeAmalgInr hg hh w ↔ (u = g ∧ w = h) ∨ (u = g' ∧ w = h') := by
  constructor
  · intro h_eq
    rcases (Quotient.exact h_eq : EdgeAmalgRel g g' h h' (.inl u) (.inr w)) with
      h0 | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
    · cases h0
    · exact Or.inl ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩
    · cases h1
    · exact Or.inr ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩
    · cases h1
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Quotient.sound (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

/-- First endpoint identification `g = h` in `EdgeAmalgVert hg hh`. -/
theorem edgeAmalgInl_fst_eq (hg : G.Adj g g') (hh : H.Adj h h') :
    edgeAmalgInl hg hh g = edgeAmalgInr hg hh h :=
  edgeAmalgInl_eq_inr_iff.mpr (Or.inl ⟨rfl, rfl⟩)

/-- Second endpoint identification `g' = h'` in `EdgeAmalgVert hg hh`. -/
theorem edgeAmalgInl_snd_eq (hg : G.Adj g g') (hh : H.Adj h h') :
    edgeAmalgInl hg hh g' = edgeAmalgInr hg hh h' :=
  edgeAmalgInl_eq_inr_iff.mpr (Or.inr ⟨rfl, rfl⟩)

/-- Every vertex of `EdgeAmalgVert hg hh` is either of the form `edgeAmalgInl hg hh u` for some
`u : V` or of the form `edgeAmalgInr hg hh w` for an un-amalgamated `w : W` (`w ≠ h`, `w ≠ h'`). -/
theorem edgeAmalgVert_cases (hg : G.Adj g g') (hh : H.Adj h h') (p : EdgeAmalgVert hg hh) :
    (∃ u : V, p = edgeAmalgInl hg hh u) ∨
    (∃ w : W, w ≠ h ∧ w ≠ h' ∧ p = edgeAmalgInr hg hh w) := by
  classical
  refine @Quotient.ind _ (edgeAmalgSetoid hg.ne hh.ne)
    (fun q ↦ (∃ u : V, q = edgeAmalgInl hg hh u) ∨
      (∃ w : W, w ≠ h ∧ w ≠ h' ∧ q = edgeAmalgInr hg hh w)) (fun s ↦ ?_) p
  rcases s with u | w
  · exact Or.inl ⟨u, rfl⟩
  · by_cases hw : w = h
    · subst hw; exact Or.inl ⟨g, (edgeAmalgInl_fst_eq hg hh).symm⟩
    · by_cases hw' : w = h'
      · subst hw'; exact Or.inl ⟨g', (edgeAmalgInl_snd_eq hg hh).symm⟩
      · exact Or.inr ⟨w, hw, hw', rfl⟩

/-- Canonical equivalence between `EdgeAmalgVert hg hh` and `V ⊕ {w : W // w ≠ h ∧ w ≠ h'}`. -/
def edgeAmalgEquiv [DecidableEq W] (hg : G.Adj g g') (hh : H.Adj h h') :
    EdgeAmalgVert hg hh ≃ V ⊕ {w : W // w ≠ h ∧ w ≠ h'} where
  toFun := Quotient.lift
    (fun s ↦ match s with
      | .inl v => .inl v
      | .inr w =>
        if hw : w = h then .inl g
        else if hw' : w = h' then .inl g'
        else .inr ⟨w, hw, hw'⟩)
    (by
      rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · simp
      · simp
      · simp [hh.ne.symm]
      · simp [hh.ne.symm])
  invFun
    | .inl v => edgeAmalgInl hg hh v
    | .inr w => edgeAmalgInr hg hh w.val
  left_inv p := by
    rcases edgeAmalgVert_cases hg hh p with ⟨v, rfl⟩ | ⟨w, hw, hw', rfl⟩
    · rfl
    · change (match
          (if h1 : w = h then Sum.inl g
           else if h2 : w = h' then Sum.inl g'
           else Sum.inr (⟨w, h1, h2⟩ : {z : W // z ≠ h ∧ z ≠ h'})) with
        | .inl v => edgeAmalgInl hg hh v
        | .inr z => edgeAmalgInr hg hh z.val) = edgeAmalgInr hg hh w
      simp [hw, hw']
  right_inv := by
    rintro (v | ⟨w, hw, hw'⟩)
    · rfl
    · change (if h1 : w = h then (Sum.inl g : V ⊕ {z : W // z ≠ h ∧ z ≠ h'})
        else if h2 : w = h' then Sum.inl g'
        else Sum.inr ⟨w, h1, h2⟩) = Sum.inr ⟨w, hw, hw'⟩
      simp [hw, hw']

/-- Evaluation of `edgeAmalgEquiv` on a left vertex `edgeAmalgInl hg hh v`. -/
@[simp]
theorem edgeAmalgEquiv_inl [DecidableEq W] (hg : G.Adj g g') (hh : H.Adj h h') (v : V) :
    edgeAmalgEquiv hg hh (edgeAmalgInl hg hh v) = .inl v := by
  rfl

/-- Evaluation of `edgeAmalgEquiv` on an un-amalgamated right vertex `w ∉ {h, h'}`. -/
theorem edgeAmalgEquiv_inr_of_ne [DecidableEq W] (hg : G.Adj g g') (hh : H.Adj h h') {w : W}
    (hw : w ≠ h) (hw' : w ≠ h') :
    edgeAmalgEquiv hg hh (edgeAmalgInr hg hh w) = .inr ⟨w, hw, hw'⟩ := by
  change (if h1 : w = h then (Sum.inl g : V ⊕ {z : W // z ≠ h ∧ z ≠ h'})
    else if h2 : w = h' then Sum.inl g'
    else Sum.inr ⟨w, h1, h2⟩) = Sum.inr ⟨w, hw, hw'⟩
  simp [hw, hw']

/-- Evaluation of `(edgeAmalgEquiv hg hh).symm` on `.inl v`. -/
@[simp]
theorem edgeAmalgEquiv_symm_inl [DecidableEq W] (hg : G.Adj g g') (hh : H.Adj h h') (v : V) :
    (edgeAmalgEquiv hg hh).symm (.inl v) = edgeAmalgInl hg hh v := by
  rfl

/-- Evaluation of `(edgeAmalgEquiv hg hh).symm` on `.inr w`. -/
@[simp]
theorem edgeAmalgEquiv_symm_inr [DecidableEq W] (hg : G.Adj g g') (hh : H.Adj h h')
    (w : {w : W // w ≠ h ∧ w ≠ h'}) :
    (edgeAmalgEquiv hg hh).symm (.inr w) = edgeAmalgInr hg hh w.val := by
  rfl

/-- Decidable equality on `EdgeAmalgVert hg hh` when `V` and `W` have decidable equality. -/
instance instDecidableEqEdgeAmalgVert [DecidableEq V] [DecidableEq W]
    (hg : G.Adj g g') (hh : H.Adj h h') : DecidableEq (EdgeAmalgVert hg hh) :=
  (edgeAmalgEquiv hg hh).injective.decidableEq

/-- Finite vertex-type instance on `EdgeAmalgVert hg hh` when `V` and `W` are finite. -/
noncomputable instance instFintypeEdgeAmalgVert [Fintype V] [Fintype W]
    (hg : G.Adj g g') (hh : H.Adj h h') : Fintype (EdgeAmalgVert hg hh) := by
  classical
  exact Fintype.ofEquiv (V ⊕ {w : W // w ≠ h ∧ w ≠ h'}) (edgeAmalgEquiv hg hh).symm

/-- Order formula for the edge amalgamation: identifying an edge of `G` with an edge of `H` yields
`Fintype.card V + Fintype.card W - 2` vertices. -/
theorem card_edgeAmalgVert [Fintype V] [Fintype W] (hg : G.Adj g g') (hh : H.Adj h h') :
    Fintype.card (EdgeAmalgVert hg hh) = Fintype.card V + Fintype.card W - 2 := by
  classical
  rw [Fintype.card_congr (edgeAmalgEquiv hg hh), Fintype.card_sum]
  have hsub : Fintype.card {w : W // w ≠ h ∧ w ≠ h'} = Fintype.card W - 2 := by
    have heq : ({w : W // w ≠ h ∧ w ≠ h'}) ≃ {w : W // w ∉ ({h, h'} : Finset W)} :=
      Equiv.subtypeEquivRight fun w ↦ by simp [not_or]
    rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_coe,
      Finset.card_pair hh.ne]
  have hle : 2 ≤ Fintype.card W := by
    have hpair : ({h, h'} : Finset W).card ≤ Fintype.card W := Finset.card_le_univ _
    rwa [Finset.card_pair hh.ne] at hpair
  omega

/-- The edge amalgamation $A(G, e_G; H, e_H)$ of `G` along `{g, g'}` and `H` along `{h, h'}`,
obtained from the disjoint union of `G` and `H` by identifying `g` with `h` and `g'` with `h'`. -/
def edgeAmalg (hg : G.Adj g g') (hh : H.Adj h h') : SimpleGraph (EdgeAmalgVert hg hh) where
  Adj p q :=
    (∃ u₁ u₂ : V, p = edgeAmalgInl hg hh u₁ ∧ q = edgeAmalgInl hg hh u₂ ∧ G.Adj u₁ u₂) ∨
    (∃ w₁ w₂ : W, p = edgeAmalgInr hg hh w₁ ∧ q = edgeAmalgInr hg hh w₂ ∧ H.Adj w₁ w₂)
  symm := ⟨by
    rintro p q (⟨u₁, u₂, rfl, rfl, hadj⟩ | ⟨w₁, w₂, rfl, rfl, hadj⟩)
    · exact Or.inl ⟨u₂, u₁, rfl, rfl, hadj.symm⟩
    · exact Or.inr ⟨w₂, w₁, rfl, rfl, hadj.symm⟩⟩
  loopless := ⟨by
    rintro p (⟨u₁, u₂, hp₁, hp₂, hadj⟩ | ⟨w₁, w₂, hp₁, hp₂, hadj⟩)
    · exact G.loopless.irrefl u₁ (edgeAmalgInl_inj.mp (hp₁.symm.trans hp₂) ▸ hadj)
    · exact H.loopless.irrefl w₁ (edgeAmalgInr_inj.mp (hp₁.symm.trans hp₂) ▸ hadj)⟩

/-- Definitional expansion of adjacency in `edgeAmalg hg hh`. -/
theorem edgeAmalg_adj_def (hg : G.Adj g g') (hh : H.Adj h h') (p q : EdgeAmalgVert hg hh) :
    (edgeAmalg hg hh).Adj p q =
      ((∃ u₁ u₂ : V, p = edgeAmalgInl hg hh u₁ ∧ q = edgeAmalgInl hg hh u₂ ∧ G.Adj u₁ u₂) ∨
       (∃ w₁ w₂ : W, p = edgeAmalgInr hg hh w₁ ∧ q = edgeAmalgInr hg hh w₂ ∧ H.Adj w₁ w₂)) := by
  rfl

/-- Two left vertices are adjacent in `edgeAmalg hg hh` if and only if they are adjacent in `G`. -/
@[simp, grind =]
theorem edgeAmalg_adj_inl_inl {hg : G.Adj g g'} {hh : H.Adj h h'} {u₁ u₂ : V} :
    (edgeAmalg hg hh).Adj (edgeAmalgInl hg hh u₁) (edgeAmalgInl hg hh u₂) ↔ G.Adj u₁ u₂ := by
  constructor
  · rintro (⟨v₁, v₂, h₁, h₂, hadj⟩ | ⟨w₁, w₂, h₁, h₂, hadj⟩)
    · rwa [edgeAmalgInl_inj.mp h₁, edgeAmalgInl_inj.mp h₂]
    · rcases edgeAmalgInl_eq_inr_iff.mp h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases edgeAmalgInl_eq_inr_iff.mp h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hadj.ne
      · exact hg
      · exact hg.symm
      · exact absurd rfl hadj.ne
  · exact fun hadj ↦ Or.inl ⟨u₁, u₂, rfl, rfl, hadj⟩

/-- Two right vertices are adjacent in `edgeAmalg hg hh` if and only if they are adjacent in `H`. -/
@[simp, grind =]
theorem edgeAmalg_adj_inr_inr {hg : G.Adj g g'} {hh : H.Adj h h'} {w₁ w₂ : W} :
    (edgeAmalg hg hh).Adj (edgeAmalgInr hg hh w₁) (edgeAmalgInr hg hh w₂) ↔ H.Adj w₁ w₂ := by
  constructor
  · rintro (⟨u₁, u₂, h₁, h₂, hadj⟩ | ⟨z₁, z₂, h₁, h₂, hadj⟩)
    · rcases edgeAmalgInl_eq_inr_iff.mp h₁.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases edgeAmalgInl_eq_inr_iff.mp h₂.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hadj.ne
      · exact hh
      · exact hh.symm
      · exact absurd rfl hadj.ne
    · rwa [edgeAmalgInr_inj.mp h₁, edgeAmalgInr_inj.mp h₂]
  · exact fun hadj ↦ Or.inr ⟨w₁, w₂, rfl, rfl, hadj⟩

/-- Cross-component adjacency in `edgeAmalg hg hh`: for `w ∉ {h, h'}`, `edgeAmalgInl u` is adjacent
to `edgeAmalgInr w` if and only if `u = g` and `H.Adj h w`, or `u = g'` and `H.Adj h' w`. -/
theorem edgeAmalg_adj_inl_inr_of_ne {hg : G.Adj g g'} {hh : H.Adj h h'} {u : V} {w : W}
    (hw : w ≠ h) (hw' : w ≠ h') :
    (edgeAmalg hg hh).Adj (edgeAmalgInl hg hh u) (edgeAmalgInr hg hh w) ↔
      (u = g ∧ H.Adj h w) ∨ (u = g' ∧ H.Adj h' w) := by
  constructor
  · rintro (⟨u₁, u₂, _, h₂, _⟩ | ⟨w₁, w₂, h₁, h₂, hadj⟩)
    · rcases edgeAmalgInl_eq_inr_iff.mp h₂.symm with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact absurd rfl hw
      · exact absurd rfl hw'
    · have hw₂ : w = w₂ := edgeAmalgInr_inj.mp h₂
      subst hw₂
      rcases edgeAmalgInl_eq_inr_iff.mp h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, hadj⟩
      · exact Or.inr ⟨rfl, hadj⟩
  · rintro (⟨rfl, hadj⟩ | ⟨rfl, hadj⟩)
    · rw [edgeAmalgInl_fst_eq]; exact edgeAmalg_adj_inr_inr.mpr hadj
    · rw [edgeAmalgInl_snd_eq]; exact edgeAmalg_adj_inr_inr.mpr hadj

/-- Canonical induced graph embedding `G ↪g edgeAmalg hg hh`. -/
def edgeAmalgInlEmb (hg : G.Adj g g') (hh : H.Adj h h') : G ↪g edgeAmalg hg hh where
  toFun := edgeAmalgInl hg hh
  inj' := edgeAmalgInl_injective hg hh
  map_rel_iff' := edgeAmalg_adj_inl_inl

/-- Canonical induced graph embedding `H ↪g edgeAmalg hg hh`. -/
def edgeAmalgInrEmb (hg : G.Adj g g') (hh : H.Adj h h') : H ↪g edgeAmalg hg hh where
  toFun := edgeAmalgInr hg hh
  inj' := edgeAmalgInr_injective hg hh
  map_rel_iff' := edgeAmalg_adj_inr_inr

/-- Decidable adjacency on `edgeAmalg hg hh` when both factor graphs have decidable equality and
decidable adjacency. -/
instance instDecidableRelEdgeAmalgAdj [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hg : G.Adj g g') (hh : H.Adj h h') :
    DecidableRel (edgeAmalg hg hh).Adj := fun p q ↦ by
  let e := edgeAmalgEquiv hg hh
  suffices Decidable ((edgeAmalg hg hh).Adj (e.symm (e p)) (e.symm (e q))) by
    simpa only [Equiv.symm_apply_apply] using this
  rcases e p with u₁ | ⟨w₁, hw₁, hw₁'⟩ <;> rcases e q with u₂ | ⟨w₂, hw₂, hw₂'⟩
  · rw [edgeAmalgEquiv_symm_inl, edgeAmalgEquiv_symm_inl]
    exact decidable_of_iff (G.Adj u₁ u₂) edgeAmalg_adj_inl_inl.symm
  · rw [edgeAmalgEquiv_symm_inl, edgeAmalgEquiv_symm_inr]
    exact decidable_of_iff ((u₁ = g ∧ H.Adj h w₂) ∨ (u₁ = g' ∧ H.Adj h' w₂))
      (edgeAmalg_adj_inl_inr_of_ne hw₂ hw₂').symm
  · rw [edgeAmalgEquiv_symm_inr, edgeAmalgEquiv_symm_inl, (edgeAmalg hg hh).adj_comm]
    exact decidable_of_iff ((u₂ = g ∧ H.Adj h w₁) ∨ (u₂ = g' ∧ H.Adj h' w₁))
      (edgeAmalg_adj_inl_inr_of_ne hw₁ hw₁').symm
  · rw [edgeAmalgEquiv_symm_inr, edgeAmalgEquiv_symm_inr]
    exact decidable_of_iff (H.Adj w₁ w₂) edgeAmalg_adj_inr_inr.symm

/-- If `G` and `H` are connected, then their edge amalgamation `edgeAmalg hg hh` is connected. -/
theorem Connected.edgeAmalg (hg : G.Adj g g') (hh : H.Adj h h')
    (hG : G.Connected) (hH : H.Connected) :
    (Papers.arxiv_2305_19620.edgeAmalg hg hh).Connected := by
  have hreach : ∀ p : EdgeAmalgVert hg hh,
      (Papers.arxiv_2305_19620.edgeAmalg hg hh).Reachable (edgeAmalgInl hg hh g) p := by
    intro p
    rcases edgeAmalgVert_cases hg hh p with ⟨u, rfl⟩ | ⟨w, _, _, rfl⟩
    · exact (hG g u).map (edgeAmalgInlEmb hg hh).toHom
    · rw [edgeAmalgInl_fst_eq]
      exact (hH h w).map (edgeAmalgInrEmb hg hh).toHom
  exact Connected.mk fun p q ↦ (hreach p).symm.trans (hreach q)

private lemma neighborSet_edgeAmalg_inl_of_ne (hg : G.Adj g g') (hh : H.Adj h h') {x : V}
    (hx : x ≠ g) (hx' : x ≠ g') :
    (edgeAmalg hg hh).neighborSet (edgeAmalgInl hg hh x) =
      edgeAmalgInl hg hh '' G.neighborSet x := by
  ext q
  constructor
  · intro hq
    rcases edgeAmalgVert_cases hg hh q with ⟨u, rfl⟩ | ⟨w, hw, hw', rfl⟩
    · exact ⟨u, edgeAmalg_adj_inl_inl.mp hq, rfl⟩
    · rcases (edgeAmalg_adj_inl_inr_of_ne hw hw').mp hq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd rfl hx
      · exact absurd rfl hx'
  · rintro ⟨u, hu, rfl⟩
    exact edgeAmalg_adj_inl_inl.mpr hu

private lemma neighborSet_edgeAmalg_inr_of_ne (hg : G.Adj g g') (hh : H.Adj h h') {y : W}
    (hy : y ≠ h) (hy' : y ≠ h') :
    (edgeAmalg hg hh).neighborSet (edgeAmalgInr hg hh y) =
      edgeAmalgInr hg hh '' H.neighborSet y := by
  ext q
  constructor
  · intro hq
    rcases edgeAmalgVert_cases hg hh q with ⟨u, rfl⟩ | ⟨w, _, _, rfl⟩
    · rcases (edgeAmalg_adj_inl_inr_of_ne hy hy').mp hq.symm with ⟨rfl, hadj⟩ | ⟨rfl, hadj⟩
      · exact ⟨h, hadj.symm, (edgeAmalgInl_fst_eq hg hh).symm⟩
      · exact ⟨h', hadj.symm, (edgeAmalgInl_snd_eq hg hh).symm⟩
    · exact ⟨w, edgeAmalg_adj_inr_inr.mp hq, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact edgeAmalg_adj_inr_inr.mpr hw

private lemma neighborSet_edgeAmalg_inl_endpoint (hg : G.Adj g g') (hh : H.Adj h h')
    {u₀ : V} {w₀ : W} (heq : edgeAmalgInl hg hh u₀ = edgeAmalgInr hg hh w₀) :
    (edgeAmalg hg hh).neighborSet (edgeAmalgInl hg hh u₀) =
      edgeAmalgInl hg hh '' G.neighborSet u₀ ∪ edgeAmalgInr hg hh '' H.neighborSet w₀ := by
  ext q
  constructor
  · intro hq
    rcases edgeAmalgVert_cases hg hh q with ⟨u, rfl⟩ | ⟨w, _, _, rfl⟩
    · exact Or.inl ⟨u, edgeAmalg_adj_inl_inl.mp hq, rfl⟩
    · have hq' : (edgeAmalg hg hh).Adj (edgeAmalgInr hg hh w₀) (edgeAmalgInr hg hh w) :=
        heq ▸ hq
      exact Or.inr ⟨w, edgeAmalg_adj_inr_inr.mp hq', rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact edgeAmalg_adj_inl_inl.mpr hu
    · change (edgeAmalg hg hh).Adj (edgeAmalgInl hg hh u₀) (edgeAmalgInr hg hh w)
      rw [heq]; exact edgeAmalg_adj_inr_inr.mpr hw

/-- Degree of an un-amalgamated left vertex `x ∉ {g, g'}` in `edgeAmalg hg hh`. -/
theorem degree_edgeAmalg_inl_of_ne [Fintype V] [Fintype W] [DecidableRel G.Adj]
    (hg : G.Adj g g') (hh : H.Adj h h') [DecidableRel (edgeAmalg hg hh).Adj] {x : V}
    (hx : x ≠ g) (hx' : x ≠ g') :
    (edgeAmalg hg hh).degree (edgeAmalgInl hg hh x) = G.degree x := by
  rw [← ncard_neighborSet, ← ncard_neighborSet, neighborSet_edgeAmalg_inl_of_ne hg hh hx hx',
    Set.ncard_image_of_injective _ (edgeAmalgInl_injective hg hh)]

/-- Degree of an un-amalgamated right vertex `y ∉ {h, h'}` in `edgeAmalg hg hh`. -/
theorem degree_edgeAmalg_inr_of_ne [Fintype V] [Fintype W] [DecidableRel H.Adj]
    (hg : G.Adj g g') (hh : H.Adj h h') [DecidableRel (edgeAmalg hg hh).Adj] {y : W}
    (hy : y ≠ h) (hy' : y ≠ h') :
    (edgeAmalg hg hh).degree (edgeAmalgInr hg hh y) = H.degree y := by
  rw [← ncard_neighborSet, ← ncard_neighborSet, neighborSet_edgeAmalg_inr_of_ne hg hh hy hy',
    Set.ncard_image_of_injective _ (edgeAmalgInr_injective hg hh)]

/-- Degree of the first amalgamated endpoint `g = h` in `edgeAmalg hg hh`: the shared edge `{g, g'}`
is counted once, giving `G.degree g + H.degree h - 1`. -/
theorem degree_edgeAmalg_inl_fst [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hg : G.Adj g g') (hh : H.Adj h h') [DecidableRel (edgeAmalg hg hh).Adj] :
    (edgeAmalg hg hh).degree (edgeAmalgInl hg hh g) = G.degree g + H.degree h - 1 := by
  rw [← ncard_neighborSet, ← ncard_neighborSet, ← ncard_neighborSet,
    neighborSet_edgeAmalg_inl_endpoint hg hh (edgeAmalgInl_fst_eq hg hh)]
  have hinter : (edgeAmalgInl hg hh '' G.neighborSet g) ∩
      (edgeAmalgInr hg hh '' H.neighborSet h) = {edgeAmalgInl hg hh g'} := by
    ext q; constructor
    · rintro ⟨⟨u, hu, rfl⟩, ⟨w, _, heq⟩⟩
      rcases edgeAmalgInl_eq_inr_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hu (G.loopless.irrefl _)
      · rfl
    · rintro rfl
      exact ⟨⟨g', hg, rfl⟩, ⟨h', hh, (edgeAmalgInl_snd_eq hg hh).symm⟩⟩
  have hcard := Set.ncard_union_add_ncard_inter
    (edgeAmalgInl hg hh '' G.neighborSet g) (edgeAmalgInr hg hh '' H.neighborSet h)
    (Set.toFinite _) (Set.toFinite _)
  rw [hinter, Set.ncard_singleton,
    Set.ncard_image_of_injective _ (edgeAmalgInl_injective hg hh),
    Set.ncard_image_of_injective _ (edgeAmalgInr_injective hg hh)] at hcard
  omega

/-- Degree of the second amalgamated endpoint `g' = h'` in `edgeAmalg hg hh`: the shared edge
`{g, g'}` is counted once, giving `G.degree g' + H.degree h' - 1`. -/
theorem degree_edgeAmalg_inl_snd [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hg : G.Adj g g') (hh : H.Adj h h') [DecidableRel (edgeAmalg hg hh).Adj] :
    (edgeAmalg hg hh).degree (edgeAmalgInl hg hh g') = G.degree g' + H.degree h' - 1 := by
  rw [← ncard_neighborSet, ← ncard_neighborSet, ← ncard_neighborSet,
    neighborSet_edgeAmalg_inl_endpoint hg hh (edgeAmalgInl_snd_eq hg hh)]
  have hinter : (edgeAmalgInl hg hh '' G.neighborSet g') ∩
      (edgeAmalgInr hg hh '' H.neighborSet h') = {edgeAmalgInl hg hh g} := by
    ext q; constructor
    · rintro ⟨⟨u, hu, rfl⟩, ⟨w, _, heq⟩⟩
      rcases edgeAmalgInl_eq_inr_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hu (G.loopless.irrefl _)
    · rintro rfl
      exact ⟨⟨g, hg.symm, rfl⟩, ⟨h, hh.symm, (edgeAmalgInl_fst_eq hg hh).symm⟩⟩
  have hcard := Set.ncard_union_add_ncard_inter
    (edgeAmalgInl hg hh '' G.neighborSet g') (edgeAmalgInr hg hh '' H.neighborSet h')
    (Set.toFinite _) (Set.toFinite _)
  rw [hinter, Set.ncard_singleton,
    Set.ncard_image_of_injective _ (edgeAmalgInl_injective hg hh),
    Set.ncard_image_of_injective _ (edgeAmalgInr_injective hg hh)] at hcard
  omega

private lemma isMaximalNeighbor_edgeAmalg_endpoint (hg : G.Adj g g') (hh : H.Adj h h')
    {u₀ u₁ : V} {w₀ w₁ : W}
    (heq₀ : edgeAmalgInl hg hh u₀ = edgeAmalgInr hg hh w₀)
    (heq₁ : edgeAmalgInl hg hh u₁ = edgeAmalgInr hg hh w₁)
    (hGu : PaperLib.SimpleGraph.IsMaximalNeighbor G u₀ u₁)
    (hHw : PaperLib.SimpleGraph.IsMaximalNeighbor H w₀ w₁) :
    PaperLib.SimpleGraph.IsMaximalNeighbor (edgeAmalg hg hh)
      (edgeAmalgInl hg hh u₀) (edgeAmalgInl hg hh u₁) := by
  refine ⟨edgeAmalg_adj_inl_inl.mpr hGu.adj, fun z hz hzne ↦ ?_⟩
  have hmem : z ∈ (edgeAmalg hg hh).neighborSet (edgeAmalgInl hg hh u₀) := hz
  rw [neighborSet_edgeAmalg_inl_endpoint hg hh heq₀] at hmem
  rcases hmem with ⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩
  · exact edgeAmalg_adj_inl_inl.mpr (hGu.adj_of_adj_ne hu fun hu' ↦ hzne (congrArg _ hu'))
  · rw [heq₁] at hzne ⊢
    exact edgeAmalg_adj_inr_inr.mpr (hHw.adj_of_adj_ne hw fun hw' ↦ hzne (congrArg _ hw'))

/-- If `G` and `H` are finite max-mdim graphs and `{g, g'}` in `G` and `{h, h'}` in `H` are edges
whose endpoints are maximal neighbors of each other, then the edge amalgamation `edgeAmalg hg hh`
is a max-mdim graph. -/
theorem isMaxMdim_edgeAmalg [Fintype V] [Fintype W] (hg : G.Adj g g') (hh : H.Adj h h')
    (hG : IsMaxMdim G) (hH : IsMaxMdim H)
    (hgg' : PaperLib.SimpleGraph.IsMaximalNeighbor G g g')
    (hg'g : PaperLib.SimpleGraph.IsMaximalNeighbor G g' g)
    (hhh' : PaperLib.SimpleGraph.IsMaximalNeighbor H h h')
    (hh'h : PaperLib.SimpleGraph.IsMaximalNeighbor H h' h) :
    IsMaxMdim (edgeAmalg hg hh) := by
  refine IsMaxMdim.of_forall_hasMaximalNeighbor fun p ↦ ?_
  rcases edgeAmalgVert_cases hg hh p with ⟨x, rfl⟩ | ⟨y, hy, hy', rfl⟩
  · by_cases hxg : x = g
    · subst x
      exact ⟨edgeAmalgInl hg hh g', isMaximalNeighbor_edgeAmalg_endpoint hg hh
        (edgeAmalgInl_fst_eq hg hh) (edgeAmalgInl_snd_eq hg hh) hgg' hhh'⟩
    · by_cases hxg' : x = g'
      · subst x
        exact ⟨edgeAmalgInl hg hh g, isMaximalNeighbor_edgeAmalg_endpoint hg hh
          (edgeAmalgInl_snd_eq hg hh) (edgeAmalgInl_fst_eq hg hh) hg'g hh'h⟩
      · rcases hG.hasMaximalNeighbor x with ⟨u, hxu⟩
        refine ⟨edgeAmalgInl hg hh u, edgeAmalg_adj_inl_inl.mpr hxu.adj, fun z hz hzne ↦ ?_⟩
        have hmem : z ∈ (edgeAmalg hg hh).neighborSet (edgeAmalgInl hg hh x) := hz
        rw [neighborSet_edgeAmalg_inl_of_ne hg hh hxg hxg'] at hmem
        rcases hmem with ⟨v, hv, rfl⟩
        exact edgeAmalg_adj_inl_inl.mpr
          (hxu.adj_of_adj_ne hv fun hv' ↦ hzne (congrArg _ hv'))
  · rcases hH.hasMaximalNeighbor y with ⟨w, hyw⟩
    refine ⟨edgeAmalgInr hg hh w, edgeAmalg_adj_inr_inr.mpr hyw.adj, fun z hz hzne ↦ ?_⟩
    have hmem : z ∈ (edgeAmalg hg hh).neighborSet (edgeAmalgInr hg hh y) := hz
    rw [neighborSet_edgeAmalg_inr_of_ne hg hh hy hy'] at hmem
    rcases hmem with ⟨w', hw', rfl⟩
    exact edgeAmalg_adj_inr_inr.mpr
      (hyw.adj_of_adj_ne hw' fun hw'' ↦ hzne (congrArg _ hw''))

end EdgeAmalgamation

end Papers.arxiv_2305_19620
