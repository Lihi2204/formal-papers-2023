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

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Order.WithBot
public import Papers.arxiv_2309_01735.StateSum

/-!
# Invariance of Dijkgraaf--Witten State Sums under Stellar Pachner `(1, n + 1)` and `1-4` Moves

This module formalizes the invariance of the $n$-dimensional Dijkgraaf--Witten state sum
($n = m + 1 \ge 2$) under stellar Pachner $(1, m + 2)$ subdivisions—and in particular the
3-dimensional Pachner 1-4 move—with arbitrary vertex ordering placement of the inserted interior
vertex, from Section 3 of Vassily Olegovich Manturov, *"The Dijkgraaf-Witten invariant is a
partial case of the photography method"* (`arXiv:2309.01735`).

## Main declarations

- `Papers.arxiv_2309_01735.stellarOldSimplexSet`,
  `Papers.arxiv_2309_01735.stellarSubSimplexSet`:
  the unsubdivided `(m + 1)`-simplex and the `m + 2` stellar subsimplices obtained by starring
  from `⊤ : WithTop ι`.
- `Papers.arxiv_2309_01735.stellarOldSimplexSetIn`,
  `Papers.arxiv_2309_01735.stellarSubSimplexSetIn`,
  `Papers.arxiv_2309_01735.stellarNewVertexRank`:
  the unsubdivided `(m + 1)`-simplex, the `m + 2` stellar subsimplices obtained by starring from an
  arbitrary fresh vertex `w : ι₂` along `e : ι₁ ↪o ι₂`, and the rank of `w` in the induced order.
- `Papers.arxiv_2309_01735.IsPachnerOneSuccMove`,
  `Papers.arxiv_2309_01735.IsPachner14Move`:
  stellar `(1, m + 2)` Pachner moves in general dimension `m + 1 ≥ 2` and 3-dimensional Pachner
  1-4 moves.
- `Papers.arxiv_2309_01735.pachnerOneSuccColoringEquiv`:
  canonical `|G|`-to-1 fiber bijection `FlatColoring K₂ G ≃ FlatColoring K₁ G × G`.
- `Papers.arxiv_2309_01735.boltzmannWeight_pachnerOneSucc_eq`,
  `Papers.arxiv_2309_01735.dijkgraafWittenStateSum_eq_of_isPachnerOneSuccMove`,
  `Papers.arxiv_2309_01735.dijkgraafWittenStateSum_eq_of_isPachner14Move`:
  Boltzmann weight invariance and invariance of `dijkgraafWittenStateSum` under stellar
  `(1, m + 2)` and 3-dimensional 1-4 Pachner moves.
- `Papers.arxiv_2309_01735.outBoundary_eq_zero_iff_of_isPachnerOneSuccMove`,
  `Papers.arxiv_2309_01735.outBoundary_eq_zero_iff_of_isPachner14Move`:
  preservation of closedness (`K.outBoundary ℤ _ c = 0`) across stellar `(1, m + 2)` and 1-4 moves.

## Source correspondence

- Section 3, Fig. 2 (`DW-photography-3.tex`, lines 574--616):
  `IsPachnerOneSuccMove`, `IsPachner14Move`, `pachnerOneSuccColoringEquiv`,
  `dijkgraafWittenStateSum_eq_of_isPachnerOneSuccMove`,
  `dijkgraafWittenStateSum_eq_of_isPachner14Move`.

## Formalization Notes

None.
-/

public section

open AbstractSimplicialComplex Finset

namespace Papers.arxiv_2309_01735

section PachnerOneSucc

universe u v w r

/-- The unsubdivided `(m + 1)`-simplex `{v 0, ..., v (m + 1)}` embedded in `WithTop ι`. -/
def stellarOldSimplexSet {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (v : Fin (m + 2) ↪o ι) : Finset (WithTop ι) :=
  Finset.univ.image (fun i ↦ (v i : WithTop ι))

/-- Definitional characterization of `stellarOldSimplexSet`. -/
theorem stellarOldSimplexSet_def {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (v : Fin (m + 2) ↪o ι) :
    stellarOldSimplexSet v = Finset.univ.image (fun i ↦ (v i : WithTop ι)) := by rfl

/-- The `k`-th subdivided `(m + 1)`-simplex obtained by replacing `v k` with the new interior
vertex `⊤ : WithTop ι`. -/
def stellarSubSimplexSet {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (v : Fin (m + 2) ↪o ι) (k : Fin (m + 2)) : Finset (WithTop ι) :=
  insert (⊤ : WithTop ι) ((Finset.univ.erase k).image (fun i ↦ (v i : WithTop ι)))

/-- Definitional characterization of `stellarSubSimplexSet`. -/
theorem stellarSubSimplexSet_def {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (v : Fin (m + 2) ↪o ι) (k : Fin (m + 2)) :
    stellarSubSimplexSet v k =
      insert (⊤ : WithTop ι) ((Finset.univ.erase k).image (fun i ↦ (v i : WithTop ι))) := by rfl

/-- Every unsubdivided `(m + 1)`-simplex set `stellarOldSimplexSet v` has cardinality `m + 2`. -/
lemma stellarOldSimplexSet_card {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (v : Fin (m + 2) ↪o ι) : (stellarOldSimplexSet v).card = m + 2 := by
  rw [stellarOldSimplexSet_def,
    Finset.card_image_of_injective _ (fun _ _ h ↦ v.injective (WithTop.coe_injective h)),
    Finset.card_fin]

/-- Every subdivided cone `(m + 1)`-simplex set `stellarSubSimplexSet v k` has cardinality
`m + 2`. -/
lemma stellarSubSimplexSet_card {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (v : Fin (m + 2) ↪o ι) (k : Fin (m + 2)) : (stellarSubSimplexSet v k).card = m + 2 := by
  rw [stellarSubSimplexSet_def, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h ↦ v.injective (WithTop.coe_injective h)),
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
  omega

/-- Distinct erased indices produce distinct stellar subsimplices `stellarSubSimplexSet v k`. -/
lemma stellarSubSimplexSet_injective {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (v : Fin (m + 2) ↪o ι) : Function.Injective (stellarSubSimplexSet v) := by
  intro j₁ j₂ hij
  by_contra hne
  have hmem : (v j₂ : WithTop ι) ∈ stellarSubSimplexSet v j₁ := by
    simp [stellarSubSimplexSet_def, Ne.symm hne]
  rw [hij, stellarSubSimplexSet_def] at hmem
  simp only [Finset.mem_insert, WithTop.coe_ne_top, Finset.mem_image, Finset.mem_erase,
    Finset.mem_univ, and_true, WithTop.coe_inj, false_or] at hmem
  obtain ⟨i, hi, hvi⟩ := hmem
  exact hi (v.injective hvi)

/-- The unsubdivided `(m + 1)`-simplex `{e (v 0), ..., e (v (m + 1))}` embedded in `ι₂`
along `e : ι₁ ↪o ι₂`. -/
def stellarOldSimplexSetIn {ι₁ ι₂ : Type u} [DecidableEq ι₂] [LE ι₁] [LE ι₂] {m : ℕ}
    (e : ι₁ ↪o ι₂) (v : Fin (m + 2) ↪o ι₁) : Finset ι₂ :=
  Finset.univ.image (fun i ↦ e (v i))

/-- Definitional characterization of `stellarOldSimplexSetIn`. -/
theorem stellarOldSimplexSetIn_def {ι₁ ι₂ : Type u} [DecidableEq ι₂] [LE ι₁] [LE ι₂] {m : ℕ}
    (e : ι₁ ↪o ι₂) (v : Fin (m + 2) ↪o ι₁) :
    stellarOldSimplexSetIn e v = Finset.univ.image (fun i ↦ e (v i)) := by rfl

/-- The `k`-th subdivided `(m + 1)`-simplex in `ι₂` obtained by replacing `e (v k)` with the
new interior vertex `w : ι₂`. -/
def stellarSubSimplexSetIn {ι₁ ι₂ : Type u} [DecidableEq ι₂] [LE ι₁] [LE ι₂] {m : ℕ}
    (e : ι₁ ↪o ι₂) (v : Fin (m + 2) ↪o ι₁) (w : ι₂) (k : Fin (m + 2)) : Finset ι₂ :=
  insert w ((Finset.univ.erase k).image (fun i ↦ e (v i)))

/-- Definitional characterization of `stellarSubSimplexSetIn`. -/
theorem stellarSubSimplexSetIn_def {ι₁ ι₂ : Type u} [DecidableEq ι₂] [LE ι₁] [LE ι₂] {m : ℕ}
    (e : ι₁ ↪o ι₂) (v : Fin (m + 2) ↪o ι₁) (w : ι₂) (k : Fin (m + 2)) :
    stellarSubSimplexSetIn e v w k =
      insert w ((Finset.univ.erase k).image (fun i ↦ e (v i))) := by rfl

/-- Every unsubdivided `(m + 1)`-simplex set `stellarOldSimplexSetIn e v` has cardinality
`m + 2`. -/
lemma stellarOldSimplexSetIn_card {ι₁ ι₂ : Type u} [DecidableEq ι₂] [LE ι₁] [LE ι₂] {m : ℕ}
    (e : ι₁ ↪o ι₂) (v : Fin (m + 2) ↪o ι₁) : (stellarOldSimplexSetIn e v).card = m + 2 := by
  rw [stellarOldSimplexSetIn_def,
    Finset.card_image_of_injective _ (fun _ _ h ↦ v.injective (e.injective h)), Finset.card_fin]

/-- Every subdivided cone `(m + 1)`-simplex set `stellarSubSimplexSetIn e v w k` has cardinality
`m + 2` when `w ∉ Set.range e`. -/
lemma stellarSubSimplexSetIn_card {ι₁ ι₂ : Type u} [DecidableEq ι₂] [LE ι₁] [LE ι₂] {m : ℕ}
    {e : ι₁ ↪o ι₂} {v : Fin (m + 2) ↪o ι₁} {w : ι₂} (hw : w ∉ Set.range e)
    (k : Fin (m + 2)) : (stellarSubSimplexSetIn e v w k).card = m + 2 := by
  have hnot : w ∉ (Finset.univ.erase k).image (fun i ↦ e (v i)) := by
    intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact hw ⟨v i, hi⟩
  rw [stellarSubSimplexSetIn_def, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (fun _ _ h ↦ v.injective (e.injective h)),
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
  omega

/-- Distinct erased indices produce distinct stellar subsimplices `stellarSubSimplexSetIn e v w k`
when `w ∉ Set.range e`. -/
lemma stellarSubSimplexSetIn_injective {ι₁ ι₂ : Type u} [DecidableEq ι₂] [LE ι₁] [LE ι₂] {m : ℕ}
    {e : ι₁ ↪o ι₂} {v : Fin (m + 2) ↪o ι₁} {w : ι₂} (hw : w ∉ Set.range e) :
    Function.Injective (stellarSubSimplexSetIn e v w) := by
  intro j₁ j₂ hij
  by_contra hne
  have hmem : e (v j₂) ∈ stellarSubSimplexSetIn e v w j₁ := by
    rw [stellarSubSimplexSetIn_def]
    exact Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j₂, Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩, rfl⟩)
  rw [hij, stellarSubSimplexSetIn_def, Finset.mem_insert] at hmem
  rcases hmem with heq | hmem
  · exact hw ⟨v j₂, heq⟩
  · obtain ⟨i, hi, hvi⟩ := Finset.mem_image.mp hmem
    exact (Finset.mem_erase.mp hi).1 (v.injective (e.injective hvi))

/-- Position of the new interior vertex `w : ι₂` in the sorted vertex list of
`insert w (stellarOldSimplexSetIn e v)`, given by the number of vertices `e (v i) < w`. -/
def stellarNewVertexRank {ι₁ ι₂ : Type u} [LinearOrder ι₁] [LinearOrder ι₂] {m : ℕ}
    (e : ι₁ ↪o ι₂) (v : Fin (m + 2) ↪o ι₁) (w : ι₂) : Fin (m + 3) :=
  ⟨(Finset.univ.filter (fun i : Fin (m + 2) ↦ e (v i) < w)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (le_of_eq (Finset.card_fin (m + 2))))⟩

/-- Specialization of `stellarNewVertexRank` when starring at `⊤ : WithTop ι₁`: the new vertex
has the last rank `Fin.last (m + 2)`. -/
lemma stellarNewVertexRank_withTop {ι : Type u} [LinearOrder ι] {m : ℕ}
    (e : ι ↪o WithTop ι) (he : ∀ x : ι, e x = (x : WithTop ι)) (v : Fin (m + 2) ↪o ι) :
    stellarNewVertexRank e v (⊤ : WithTop ι) = Fin.last (m + 2) := by
  ext
  simp [stellarNewVertexRank, he]

/-- A stellar `(1, m + 2)` Pachner subdivision in dimension `n = m + 1 ≥ 2`: along an order
embedding `e : ι₁ ↪o ι₂` identifying `ι₂` with `ι₁` plus one fresh vertex `w ∉ Set.range e`, an
`(m + 1)`-simplex `v : Fin (m + 2) ↪o ι₁` in `K₁` (with orientation coefficient `ε`) is subdivided
in `K₂` by starring from `w`, replacing `Finset.univ.image (e ∘ v)` with the `m + 2` simplices
`stellarSubSimplexSetIn e v w k` carrying the induced boundary orientation signs. -/
structure IsPachnerOneSuccMove {ι₁ ι₂ : Type u} [Fintype ι₁] [DecidableEq ι₁] [LinearOrder ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂] {m : ℕ}
    (K₁ : AbstractSimplicialComplex ι₁) (c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1))
    (K₂ : AbstractSimplicialComplex ι₂) (c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ (m + 1))
    (e : ι₁ ↪o ι₂) (w : ι₂) (v : Fin (m + 2) ↪o ι₁) (ε : ℤ) : Prop where
  /-- Dimension `m + 1 ≥ 2` (`m ≥ 1`), ensuring `{w, e (v i), e (v j)}` is a face of a
  subsimplex. -/
  one_le_m : 1 ≤ m
  /-- Valid orientation sign `ε ∈ {1, -1}`. -/
  eps_sq : ε ^ 2 = 1
  /-- The newly inserted interior vertex `w` is not in the image of `e`. -/
  new_notMem_range : w ∉ Set.range e
  /-- Every vertex of `ι₂` is either `w` or `e x` for some `x : ι₁`. -/
  univ_eq_insert_new : ∀ y : ι₂, y = w ∨ ∃ x : ι₁, e x = y
  /-- The subdivided `(m + 1)`-simplex belongs to `K₁`. -/
  old_mem : (Finset.univ.image v : Finset ι₁) ∈ K₁
  /-- The `m + 2` stellar subsimplices belong to `K₂`. -/
  sub_mem : ∀ k : Fin (m + 2), stellarSubSimplexSetIn e v w k ∈ K₂
  /-- Exact `(m + 1)`-cell correspondence between `K₁` (excluding the subdivided cell) and `K₂`
  (excluding the `m + 2` stellar subcells). -/
  cells_iff : ∀ σ : Finset ι₂, σ.card = m + 2 →
    ((∃ σ₀ : Finset ι₁, σ₀ ∈ K₁ ∧ σ₀ ≠ Finset.univ.image v ∧ σ = σ₀.image e) ↔
      σ ∈ K₂ ∧ σ ∉ Finset.univ.image (stellarSubSimplexSetIn e v w))
  /-- Orientation coefficients agree on all exterior `(m + 1)`-cells. -/
  chain_ext : ∀ (σ₁ : RealizationCell K₁ (m + 1)) (σ₂ : RealizationCell K₂ (m + 1)),
    σ₂.1.1 = σ₁.1.1.image e → σ₁.1.1 ≠ Finset.univ.image v → c₁ σ₁ = c₂ σ₂
  /-- Orientation coefficient of the subdivided cell in `K₁` is `ε`. -/
  chain_old : ∀ σ : RealizationCell K₁ (m + 1), σ.1.1 = Finset.univ.image v → c₁ σ = ε
  /-- Induced boundary orientation coefficients on the `m + 2` stellar subcells in `K₂`. -/
  chain_sub : ∀ (σ : RealizationCell K₂ (m + 1)) (k : Fin (m + 2)),
    σ.1.1 = stellarSubSimplexSetIn e v w k →
      c₂ σ = -((-1 : ℤ) ^ ((stellarNewVertexRank e v w : ℕ) +
        ((stellarNewVertexRank e v w).succAbove k : ℕ))) * ε
  /-- Edges of `K₂` are old edges of `K₁` together with `{w, e (v i)}` (and `{w}`). -/
  edges_iff : ∀ x y : ι₂,
    ({x, y} : Finset ι₂) ∈ K₂ ↔
      (∃ a b : ι₁, ({a, b} : Finset ι₁) ∈ K₁ ∧ x = e a ∧ y = e b) ∨
      (∃ i : Fin (m + 2), (x = e (v i) ∧ y = w) ∨ (x = w ∧ y = e (v i))) ∨
      (x = w ∧ y = w)
  /-- Triangles of `K₂` are old triangles of `K₁` (excluding `Finset.univ.image v`) together with
  triangles spanned by `{w, e (v i), e (v j)}`. -/
  tri_iff : ∀ x y z : ι₂,
    ({x, y, z} : Finset ι₂) ∈ K₂ ↔
      (∃ a b d : ι₁, ({a, b, d} : Finset ι₁) ∈ K₁ ∧
        ({a, b, d} : Finset ι₁) ≠ Finset.univ.image v ∧
        x = e a ∧ y = e b ∧ z = e d) ∨
      (∃ i j : Fin (m + 2),
        ({x, y, z} : Finset ι₂) ⊆ ({w, e (v i), e (v j)} : Finset ι₂))

/-- A 3-dimensional Pachner 1-4 move (`arXiv:2309.01735`, Section 3, Fig. 2) is the `m = 2`
specialization of `IsPachnerOneSuccMove`. -/
abbrev IsPachner14Move {ι₁ ι₂ : Type u} [Fintype ι₁] [DecidableEq ι₁] [LinearOrder ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂]
    (K₁ : AbstractSimplicialComplex ι₁) (c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3)
    (K₂ : AbstractSimplicialComplex ι₂) (c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3)
    (e : ι₁ ↪o ι₂) (w : ι₂) (v : Fin 4 ↪o ι₁) (ε : ℤ) : Prop :=
  IsPachnerOneSuccMove (m := 2) K₁ c₁ K₂ c₂ e w v ε

private lemma vertexEmbedding_eq_comp_of_set_eq {ι : Type*} [DecidableEq ι] [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {m : ℕ}
    (σ : RealizationCell K m) (f : Fin (m + 1) ↪o ι) (h : σ.1.1 = Finset.univ.image f) :
    ⇑σ.vertexEmbedding = ⇑f :=
  (Finset.orderEmbOfFin_unique σ.2 (fun i ↦ σ.vertexEmbedding_mem i)
    σ.strictMono_vertexEmbedding).trans
    (Finset.orderEmbOfFin_unique σ.2
      (fun i ↦ h ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)) f.strictMono).symm

private lemma triangle_cone_flat {G : Type v} [Group G]
    {gi0 gj0 gij l : G} (hrel : gi0 = gij * gj0) (p q r : Fin 3) :
    (let f : Fin 3 → Fin 3 → G := fun a b ↦
      match a, b with
      | 0, 0 => 1 | 0, 1 => (gi0 * l)⁻¹ | 0, 2 => (gj0 * l)⁻¹
      | 1, 0 => gi0 * l | 1, 1 => 1 | 1, 2 => gij
      | 2, 0 => gj0 * l | 2, 1 => gij⁻¹ | 2, 2 => 1
    f p r = f p q * f q r) := by
  fin_cases p <;> fin_cases q <;> fin_cases r <;> (dsimp only; (try rw [hrel]); group)

private lemma simplexWeight_eq_of_eval_eq {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    [LinearOrder ι₁] [LinearOrder ι₂] {G A : Type*} [Group G]
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂} {n : ℕ}
    (α : (Fin n → G) → A) (σ₁ : RealizationCell K₁ n) (φ₁ : FlatColoring K₁ G)
    (σ₂ : RealizationCell K₂ n) (φ₂ : FlatColoring K₂ G)
    (h : ∀ i : Fin n,
      φ₁.eval (pair_mem_of_cell σ₁ i.castSucc i.succ) =
        φ₂.eval (pair_mem_of_cell σ₂ i.castSucc i.succ)) :
    simplexWeight α σ₁ φ₁ = simplexWeight α σ₂ φ₂ := by
  rw [simplexWeight_def, simplexWeight_def]
  congr 1; ext i
  rw [simplexEdgeTuple_apply, simplexEdgeTuple_apply]
  exact h i

private noncomputable def topConeSimplexCell {m : ℕ} :
    RealizationCell (⊤ : AbstractSimplicialComplex (Fin (m + 3))) (m + 2) :=
  ⟨⟨Finset.univ, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty⟩,
    Finset.card_fin (m + 3)⟩

private lemma topConeSimplexCell_vertexEmbedding {m : ℕ} (k : Fin (m + 3)) :
    (topConeSimplexCell (m := m)).vertexEmbedding k = k :=
  congrFun (vertexEmbedding_eq_comp_of_set_eq topConeSimplexCell
    (OrderEmbedding.ofStrictMono id strictMono_id)
    (by ext x; simp [topConeSimplexCell, OrderEmbedding.coe_ofStrictMono])) k

private lemma stellarNewVertexRank_lt_iff {ι₁ ι₂ : Type u} [LinearOrder ι₁] [LinearOrder ι₂]
    {m : ℕ} (e : ι₁ ↪o ι₂) (v : Fin (m + 2) ↪o ι₁) (w : ι₂) (i : Fin (m + 2)) :
    (i : ℕ) < (stellarNewVertexRank e v w : ℕ) ↔ e (v i) < w := by
  let S := Finset.univ.filter (fun j : Fin (m + 2) ↦ e (v j) < w)
  change (i : ℕ) < S.card ↔ e (v i) < w
  have hmono : StrictMono (fun j : Fin (m + 2) ↦ e (v j)) := e.strictMono.comp v.strictMono
  constructor
  · intro hi
    by_contra hnot
    have hle : w ≤ e (v i) := not_lt.mp hnot
    have hsub : S ⊆ Finset.Iio i := fun j hj ↦ by
      rw [Finset.mem_Iio]
      exact hmono.lt_iff_lt.mp ((Finset.mem_filter.mp hj).2.trans_le hle)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega
  · intro hlt
    have hsub : Finset.Iic i ⊆ S := fun j hj ↦ by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ j, (hmono.monotone (Finset.mem_Iic.mp hj)).trans_lt hlt⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega

private lemma coneEmbed_strictMono {ι₁ ι₂ : Type u} [LinearOrder ι₁] [LinearOrder ι₂] {m : ℕ}
    (e : ι₁ ↪o ι₂) (v : Fin (m + 2) ↪o ι₁) (w : ι₂) (hw : w ∉ Set.range e) :
    StrictMono ((stellarNewVertexRank e v w).insertNth w (fun i ↦ e (v i))) := by
  let r := stellarNewVertexRank e v w
  have hmono : StrictMono (fun i : Fin (m + 2) ↦ e (v i)) := e.strictMono.comp v.strictMono
  have hne : ∀ i : Fin (m + 2), e (v i) ≠ w := fun i heq ↦ hw ⟨v i, heq⟩
  intro a b hab
  induction a using r.succAboveCases with
  | x =>
    induction b using r.succAboveCases with
    | x => exact absurd hab (lt_irrefl _)
    | p j =>
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      have hnotlt : ¬ j.castSucc < r := by
        intro hlt
        have hlt' : r.succAbove j < r := by
          simpa [Fin.succAbove_of_castSucc_lt _ _ hlt] using hlt
        exact absurd (hab.trans hlt') (lt_irrefl _)
      have hnot : ¬ e (v j) < w := fun hlt ↦
        hnotlt ((stellarNewVertexRank_lt_iff e v w j).mpr hlt)
      exact lt_of_le_of_ne (not_lt.mp hnot) (hne j).symm
  | p i =>
    induction b using r.succAboveCases with
    | x =>
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      have hlt : i.castSucc < r := by
        by_contra hnot
        have hle : r ≤ r.succAbove i := by
          rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hnot)]
          exact (not_lt.mp hnot).trans (Fin.castSucc_le_succ i)
        exact absurd (hab.trans_le hle) (lt_irrefl _)
      exact (stellarNewVertexRank_lt_iff e v w i).mp hlt
    | p j =>
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact hmono (r.strictMono_succAbove.lt_iff_lt.mp hab)

private def coneEmbed {ι₁ ι₂ : Type u} [LinearOrder ι₁] [LinearOrder ι₂] {m : ℕ}
    (e : ι₁ ↪o ι₂) (v : Fin (m + 2) ↪o ι₁) (w : ι₂) (hw : w ∉ Set.range e) :
    Fin (m + 3) ↪o ι₂ :=
  OrderEmbedding.ofStrictMono ((stellarNewVertexRank e v w).insertNth w (fun i ↦ e (v i)))
    (coneEmbed_strictMono e v w hw)

private lemma coneEmbed_at_rank {ι₁ ι₂ : Type u} [LinearOrder ι₁] [LinearOrder ι₂] {m : ℕ}
    (e : ι₁ ↪o ι₂) (v : Fin (m + 2) ↪o ι₁) (w : ι₂) (hw : w ∉ Set.range e) :
    coneEmbed e v w hw (stellarNewVertexRank e v w) = w :=
  (congrFun (OrderEmbedding.coe_ofStrictMono (coneEmbed_strictMono e v w hw)) _).trans
    (Fin.insertNth_apply_same _ _ _)

private lemma coneEmbed_succAbove {ι₁ ι₂ : Type u} [LinearOrder ι₁] [LinearOrder ι₂] {m : ℕ}
    (e : ι₁ ↪o ι₂) (v : Fin (m + 2) ↪o ι₁) (w : ι₂) (hw : w ∉ Set.range e)
    (i : Fin (m + 2)) :
    coneEmbed e v w hw ((stellarNewVertexRank e v w).succAbove i) = e (v i) :=
  (congrFun (OrderEmbedding.coe_ofStrictMono (coneEmbed_strictMono e v w hw)) _).trans
    (Fin.insertNth_apply_succAbove _ _ _ i)

section PrivateHelpers

variable {ι₁ ι₂ : Type u} [Fintype ι₁] [DecidableEq ι₁] [LinearOrder ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂] {G : Type v} [Group G] {m : ℕ}
  {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1)}
  {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ (m + 1)}
  {e : ι₁ ↪o ι₂} {w : ι₂} {v : Fin (m + 2) ↪o ι₁} {ε : ℤ}

private lemma old_edge_mem_right (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    {a b : ι₁} (hab : ({a, b} : Finset ι₁) ∈ K₁) :
    ({e a, e b} : Finset ι₂) ∈ K₂ :=
  (hm.edges_iff _ _).mpr (Or.inl ⟨a, b, hab, rfl, rfl⟩)

private lemma cone_edge_mem_right (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    (i : Fin (m + 2)) : ({e (v i), w} : Finset ι₂) ∈ K₂ :=
  (hm.edges_iff _ _).mpr (Or.inr (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩))

private lemma top_cone_edge_mem_right (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    (i : Fin (m + 2)) : ({w, e (v i)} : Finset ι₂) ∈ K₂ :=
  (hm.edges_iff _ _).mpr (Or.inr (Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩⟩))

private lemma old_sim_edge_mem_left (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    (i j : Fin (m + 2)) : ({v i, v j} : Finset ι₁) ∈ K₁ := by
  refine K₁.isRelLowerSet_faces.mem_of_le hm.old_mem ?_ (Finset.insert_nonempty _ _)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem v (Finset.mem_univ _)

private lemma eval_coe_triangle_via_new (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    (φ₂ : FlatColoring K₂ G) (i j k : Fin (m + 2))
    (hij : ({e (v i), e (v j)} : Finset ι₂) ∈ K₂)
    (hjk : ({e (v j), e (v k)} : Finset ι₂) ∈ K₂)
    (hik : ({e (v i), e (v k)} : Finset ι₂) ∈ K₂) :
    φ₂.eval hik = φ₂.eval hij * φ₂.eval hjk := by
  have htik := φ₂.eval_triangle (cone_edge_mem_right hm i) (top_cone_edge_mem_right hm k) hik
    ((hm.tri_iff _ _ _).mpr (Or.inr ⟨i, k, by intro z hz; simp at hz ⊢; tauto⟩))
  have htij := φ₂.eval_triangle (cone_edge_mem_right hm i) (top_cone_edge_mem_right hm j) hij
    ((hm.tri_iff _ _ _).mpr (Or.inr ⟨i, j, by intro z hz; simp at hz ⊢; tauto⟩))
  have htjk := φ₂.eval_triangle (cone_edge_mem_right hm j) (top_cone_edge_mem_right hm k) hjk
    ((hm.tri_iff _ _ _).mpr (Or.inr ⟨j, k, by intro z hz; simp at hz ⊢; tauto⟩))
  rw [htik, htij, htjk, φ₂.eval_symm (cone_edge_mem_right hm j) (top_cone_edge_mem_right hm j)]
  group

private noncomputable def pachnerOneSuccEdgeVal (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    (φ : FlatColoring K₁ G) (l : G) (x y : ι₂) : G := by
  classical
  exact
    if h : ∃ a b : ι₁, ({a, b} : Finset ι₁) ∈ K₁ ∧ x = e a ∧ y = e b then
      φ.eval h.choose_spec.choose_spec.1
    else if hx : ∃ i : Fin (m + 2), x = e (v i) then
      if y = w then φ.eval (old_sim_edge_mem_left hm hx.choose 0) * l else 1
    else if hy : ∃ j : Fin (m + 2), y = e (v j) then
      if x = w then l⁻¹ * φ.eval (old_sim_edge_mem_left hm 0 hy.choose) else 1
    else 1

private lemma pachnerOneSuccEdgeVal_old (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    (φ : FlatColoring K₁ G) (l : G) {a b : ι₁} (hab : ({a, b} : Finset ι₁) ∈ K₁) :
    pachnerOneSuccEdgeVal hm φ l (e a) (e b) = φ.eval hab := by
  classical
  unfold pachnerOneSuccEdgeVal
  have hex : ∃ a' b' : ι₁, ({a', b'} : Finset ι₁) ∈ K₁ ∧ e a = e a' ∧ e b = e b' :=
    ⟨a, b, hab, rfl, rfl⟩
  rw [dite_eq_left hex]
  exact φ.eval_congr (e.injective hex.choose_spec.choose_spec.2.1).symm
    (e.injective hex.choose_spec.choose_spec.2.2).symm _ hab

private lemma pachnerOneSuccEdgeVal_new_right (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    (φ : FlatColoring K₁ G) (l : G) (i : Fin (m + 2)) :
    pachnerOneSuccEdgeVal hm φ l (e (v i)) w =
      φ.eval (old_sim_edge_mem_left hm i 0) * l := by
  classical
  unfold pachnerOneSuccEdgeVal
  have hex : ∃ i' : Fin (m + 2), e (v i) = e (v i') := ⟨i, rfl⟩
  rw [dite_eq_right (by rintro ⟨_, b, _, _, hb⟩; exact hm.new_notMem_range ⟨b, hb.symm⟩),
    dite_eq_left hex, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  congr 1
  exact φ.eval_congr
    (congrArg v (v.injective (e.injective hex.choose_spec).symm)) rfl _ _

private lemma pachnerOneSuccEdgeVal_new_left (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    (φ : FlatColoring K₁ G) (l : G) (j : Fin (m + 2)) :
    pachnerOneSuccEdgeVal hm φ l w (e (v j)) =
      l⁻¹ * φ.eval (old_sim_edge_mem_left hm 0 j) := by
  classical
  unfold pachnerOneSuccEdgeVal
  have hex : ∃ j' : Fin (m + 2), e (v j) = e (v j') := ⟨j, rfl⟩
  rw [dite_eq_right (by rintro ⟨a, _, _, ha, _⟩; exact hm.new_notMem_range ⟨a, ha.symm⟩),
    dite_eq_right (by rintro ⟨i, hi⟩; exact hm.new_notMem_range ⟨v i, hi.symm⟩),
    dite_eq_left hex, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  congr 1
  exact φ.eval_congr rfl
    (congrArg v (v.injective (e.injective hex.choose_spec).symm)) _ _

private lemma pachnerOneSuccEdgeVal_new_new (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    (φ : FlatColoring K₁ G) (l : G) : pachnerOneSuccEdgeVal hm φ l w w = 1 := by
  classical
  unfold pachnerOneSuccEdgeVal
  have hno : ¬ ∃ i : Fin (m + 2), w = e (v i) := by
    rintro ⟨i, hi⟩; exact hm.new_notMem_range ⟨v i, hi.symm⟩
  rw [dite_eq_right (by rintro ⟨a, _, _, ha, _⟩; exact hm.new_notMem_range ⟨a, ha.symm⟩),
    dite_eq_right hno, dite_eq_right hno]

private lemma coneEmbed_edge_mem (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    (a b : Fin (m + 3)) :
    ({coneEmbed e v w hm.new_notMem_range a, coneEmbed e v w hm.new_notMem_range b} :
      Finset ι₂) ∈ K₂ := by
  let r := stellarNewVertexRank e v w
  induction a using r.succAboveCases <;> induction b using r.succAboveCases
  · rw [coneEmbed_at_rank]; exact (hm.edges_iff _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · rw [coneEmbed_at_rank, coneEmbed_succAbove]; exact top_cone_edge_mem_right hm _
  · rw [coneEmbed_at_rank, coneEmbed_succAbove]; exact cone_edge_mem_right hm _
  · rw [coneEmbed_succAbove, coneEmbed_succAbove]
    exact old_edge_mem_right hm (old_sim_edge_mem_left hm _ _)

private lemma pullbackConeColoring_tri (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    (φ₂ : FlatColoring K₂ G) (a b c : Fin (m + 3)) :
    φ₂.eval (coneEmbed_edge_mem hm a c) =
      φ₂.eval (coneEmbed_edge_mem hm a b) * φ₂.eval (coneEmbed_edge_mem hm b c) := by
  let r := stellarNewVertexRank e v w
  induction a using r.succAboveCases <;>
    induction b using r.succAboveCases <;>
    induction c using r.succAboveCases
  case p.p.p i j k =>
    have hij := coneEmbed_edge_mem hm (r.succAbove i) (r.succAbove j)
    have hjk := coneEmbed_edge_mem hm (r.succAbove j) (r.succAbove k)
    have hik := coneEmbed_edge_mem hm (r.succAbove i) (r.succAbove k)
    dsimp only [r] at hij hjk hik ⊢
    rw [coneEmbed_succAbove, coneEmbed_succAbove] at hij hjk hik
    simpa only [coneEmbed_succAbove] using
      eval_coe_triangle_via_new hm φ₂ i j k hij hjk hik
  case x.x.x =>
    exact φ₂.eval_triangle _ _ _ ((hm.tri_iff _ _ _).mpr
      (Or.inr ⟨0, 0, by
        intro z hz; dsimp only [r] at hz ⊢; simp [coneEmbed_at_rank] at hz ⊢; tauto⟩))
  case x.x.p k =>
    exact φ₂.eval_triangle _ _ _ ((hm.tri_iff _ _ _).mpr
      (Or.inr ⟨k, 0, by
        intro z hz; dsimp only [r] at hz ⊢
        simp [coneEmbed_at_rank, coneEmbed_succAbove] at hz ⊢; tauto⟩))
  case x.p.x j =>
    exact φ₂.eval_triangle _ _ _ ((hm.tri_iff _ _ _).mpr
      (Or.inr ⟨j, 0, by
        intro z hz; dsimp only [r] at hz ⊢
        simp [coneEmbed_at_rank, coneEmbed_succAbove] at hz ⊢; tauto⟩))
  case p.x.x i =>
    exact φ₂.eval_triangle _ _ _ ((hm.tri_iff _ _ _).mpr
      (Or.inr ⟨i, 0, by
        intro z hz; dsimp only [r] at hz ⊢
        simp [coneEmbed_at_rank, coneEmbed_succAbove] at hz ⊢; tauto⟩))
  all_goals
    exact φ₂.eval_triangle _ _ _ ((hm.tri_iff _ _ _).mpr
      (Or.inr ⟨_, _, by
        intro z hz; dsimp only [r] at hz ⊢
        simp [coneEmbed_at_rank, coneEmbed_succAbove] at hz ⊢; tauto⟩))

private def pullbackConeColoring (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    (φ₂ : FlatColoring K₂ G) : FlatColoring (⊤ : AbstractSimplicialComplex (Fin (m + 3))) G where
  toFun edge := φ₂.eval (coneEmbed_edge_mem hm edge.1.1 edge.1.2)
  isFlat := (isFlatEdgeColoring_def _ _).mpr
    ⟨fun {a b c} _ _ _ _ ↦ pullbackConeColoring_tri hm φ₂ a b c, fun _ _ ↦ φ₂.eval_symm _ _⟩

private lemma pullbackConeColoring_eval (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    (φ₂ : FlatColoring K₂ G) (a b : Fin (m + 3))
    (hab : ({a, b} : Finset (Fin (m + 3))) ∈ (⊤ : AbstractSimplicialComplex (Fin (m + 3)))) :
    (pullbackConeColoring hm φ₂).eval hab = φ₂.eval (coneEmbed_edge_mem hm a b) := by
  rw [FlatColoring.eval_def]; rfl

end PrivateHelpers

/-- **Canonical `|G|`-to-1 fiber bijection on flat colorings under a stellar `(1, m + 2)` move**
(`arXiv:2309.01735`, Section 3): each flat coloring `φ₂` on `K₂` is uniquely determined by its
restriction `φ₁` to `K₁` together with the gauge element `l = φ₂(e (v 0), w) ∈ G` on the new
edge. -/
noncomputable def pachnerOneSuccColoringEquiv {ι₁ ι₂ : Type u} [Fintype ι₁] [DecidableEq ι₁]
    [LinearOrder ι₁] [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂] {G : Type v} [Group G]
    {m : ℕ} {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1)}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ (m + 1)}
    {e : ι₁ ↪o ι₂} {w : ι₂} {v : Fin (m + 2) ↪o ι₁} {ε : ℤ}
    (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε) :
    FlatColoring K₂ G ≃ FlatColoring K₁ G × G where
  toFun φ₂ :=
    ( { toFun := fun edge ↦ φ₂.eval (old_edge_mem_right hm edge.2)
        isFlat := (isFlatEdgeColoring_def K₁ _).mpr
          ⟨fun {a b d} _ _ _ habd ↦ by
            by_cases hne : ({a, b, d} : Finset ι₁) = Finset.univ.image v
            · obtain ⟨ia, -, rfl⟩ :=
                Finset.mem_image.mp (hne ▸ by simp : a ∈ Finset.univ.image v)
              obtain ⟨ib, -, rfl⟩ :=
                Finset.mem_image.mp (hne ▸ by simp : b ∈ Finset.univ.image v)
              obtain ⟨id_, -, rfl⟩ :=
                Finset.mem_image.mp (hne ▸ by simp : d ∈ Finset.univ.image v)
              exact eval_coe_triangle_via_new hm φ₂ ia ib id_ _ _ _
            · exact φ₂.eval_triangle _ _ _
                ((hm.tri_iff _ _ _).mpr (Or.inl ⟨a, b, d, habd, hne, rfl, rfl, rfl⟩)),
           fun _ _ ↦ φ₂.eval_symm _ _⟩ },
      φ₂.eval (cone_edge_mem_right hm 0) )
  invFun p :=
    { toFun := fun edge ↦ pachnerOneSuccEdgeVal hm p.1 p.2 edge.1.1 edge.1.2
      isFlat := (isFlatEdgeColoring_def K₂ _).mpr (by
        refine ⟨?_, ?_⟩
        · intro v₀ v₁ v₂ _ _ _ hxyz
          rcases (hm.tri_iff _ _ _).mp hxyz with ⟨a, b, d, habd, -, rfl, rfl, rfl⟩ | ⟨i, j, hsub⟩
          · have hedge : ∀ x y : ι₁, x ∈ ({a, b, d} : Finset ι₁) → y ∈ ({a, b, d} : Finset ι₁) →
                ({x, y} : Finset ι₁) ∈ K₁ := fun x y hx hy ↦
              K₁.isRelLowerSet_faces.mem_of_le habd
                (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩)
                (Finset.insert_nonempty _ _)
            have hab := hedge a b (by simp) (by simp)
            have hbd := hedge b d (by simp) (by simp)
            have had := hedge a d (by simp) (by simp)
            dsimp only
            rw [pachnerOneSuccEdgeVal_old hm p.1 p.2 had,
              pachnerOneSuccEdgeVal_old hm p.1 p.2 hab,
              pachnerOneSuccEdgeVal_old hm p.1 p.2 hbd]
            exact p.1.eval_triangle hab hbd had habd
          · let idx : Fin 3 → ι₂ := fun
              | 0 => w | 1 => e (v i) | 2 => e (v j)
            have hex : ∀ z ∈ ({w, e (v i), e (v j)} : Finset ι₂), ∃ r : Fin 3, z = idx r := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
            obtain ⟨ix, hix⟩ := hex _ (hsub (by simp : v₀ ∈ _))
            obtain ⟨iy, hiy⟩ := hex _ (hsub (by simp : v₁ ∈ _))
            obtain ⟨iz, hiz⟩ := hex _ (hsub (by simp : v₂ ∈ _))
            have htri_ij0 : ({v i, v j, v 0} : Finset ι₁) ∈ K₁ :=
              K₁.isRelLowerSet_faces.mem_of_le hm.old_mem (fun x hx ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;>
                  exact Finset.mem_image_of_mem v (Finset.mem_univ _))
                (Finset.insert_nonempty _ _)
            have hrel :
                p.1.eval (old_sim_edge_mem_left hm i 0) =
                  p.1.eval (old_sim_edge_mem_left hm i j) *
                    p.1.eval (old_sim_edge_mem_left hm j 0) :=
              p.1.eval_triangle _ _ _ htri_ij0
            have hval_eq : ∀ a b : Fin 3,
                pachnerOneSuccEdgeVal hm p.1 p.2 (idx a) (idx b) =
                (match a, b with
                | 0, 0 => 1
                | 0, 1 => (p.1.eval (old_sim_edge_mem_left hm i 0) * p.2)⁻¹
                | 0, 2 => (p.1.eval (old_sim_edge_mem_left hm j 0) * p.2)⁻¹
                | 1, 0 => p.1.eval (old_sim_edge_mem_left hm i 0) * p.2 | 1, 1 => 1
                | 1, 2 => p.1.eval (old_sim_edge_mem_left hm i j)
                | 2, 0 => p.1.eval (old_sim_edge_mem_left hm j 0) * p.2
                | 2, 1 => (p.1.eval (old_sim_edge_mem_left hm i j))⁻¹ | 2, 2 => 1) := by
              intro a b
              fin_cases a <;> fin_cases b <;> dsimp only [idx]
              · exact pachnerOneSuccEdgeVal_new_new hm p.1 p.2
              · rw [pachnerOneSuccEdgeVal_new_left,
                  p.1.eval_symm (old_sim_edge_mem_left hm 0 i) (old_sim_edge_mem_left hm i 0)]
                group
              · rw [pachnerOneSuccEdgeVal_new_left,
                  p.1.eval_symm (old_sim_edge_mem_left hm 0 j) (old_sim_edge_mem_left hm j 0)]
                group
              · exact pachnerOneSuccEdgeVal_new_right hm p.1 p.2 i
              · rw [pachnerOneSuccEdgeVal_old hm p.1 p.2 (old_sim_edge_mem_left hm i i),
                  p.1.eval_self]
              · exact pachnerOneSuccEdgeVal_old hm p.1 p.2 (old_sim_edge_mem_left hm i j)
              · exact pachnerOneSuccEdgeVal_new_right hm p.1 p.2 j
              · exact (pachnerOneSuccEdgeVal_old hm p.1 p.2 (old_sim_edge_mem_left hm j i)).trans
                  (p.1.eval_symm (old_sim_edge_mem_left hm i j) (old_sim_edge_mem_left hm j i))
              · rw [pachnerOneSuccEdgeVal_old hm p.1 p.2 (old_sim_edge_mem_left hm j j),
                  p.1.eval_self]
            dsimp only
            rw [hix, hiy, hiz, hval_eq ix iz, hval_eq ix iy, hval_eq iy iz]
            exact triangle_cone_flat hrel ix iy iz
        · intro x y hxy _
          dsimp only
          rcases (hm.edges_iff x y).mp hxy with
            ⟨a, b, hab, rfl, rfl⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩
          · have hba : ({b, a} : Finset ι₁) ∈ K₁ := by simpa [Finset.pair_comm] using hab
            rw [pachnerOneSuccEdgeVal_old hm p.1 p.2 hab,
              pachnerOneSuccEdgeVal_old hm p.1 p.2 hba]
            exact p.1.eval_symm hab hba
          · rw [pachnerOneSuccEdgeVal_new_right, pachnerOneSuccEdgeVal_new_left,
              p.1.eval_symm (old_sim_edge_mem_left hm i 0) (old_sim_edge_mem_left hm 0 i)]; group
          · rw [pachnerOneSuccEdgeVal_new_left, pachnerOneSuccEdgeVal_new_right,
              p.1.eval_symm (old_sim_edge_mem_left hm 0 i) (old_sim_edge_mem_left hm i 0)]; group
          · rw [pachnerOneSuccEdgeVal_new_new, inv_one]) }
  left_inv φ₂ := by
    ext x y hxy
    rw [FlatColoring.eval_def]
    dsimp only
    rcases (hm.edges_iff x y).mp hxy with
      ⟨a, b, hab, rfl, rfl⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩
    · rw [pachnerOneSuccEdgeVal_old hm _ _ hab, FlatColoring.eval_def]
    · rw [pachnerOneSuccEdgeVal_new_right, FlatColoring.eval_def]
      exact (φ₂.eval_triangle (old_edge_mem_right hm (old_sim_edge_mem_left hm i 0))
        (cone_edge_mem_right hm 0) hxy
        ((hm.tri_iff _ _ _).mpr (Or.inr ⟨i, 0, by intro z hz; simp at hz ⊢; tauto⟩))).symm
    · rw [pachnerOneSuccEdgeVal_new_left]
      nth_rw 2 [FlatColoring.eval_def]
      rw [← φ₂.eval_symm (cone_edge_mem_right hm 0) (top_cone_edge_mem_right hm 0)]
      exact (φ₂.eval_triangle (top_cone_edge_mem_right hm 0)
        (old_edge_mem_right hm (old_sim_edge_mem_left hm 0 i)) hxy
        ((hm.tri_iff _ _ _).mpr (Or.inr ⟨0, i, by intro z hz; simp at hz ⊢; tauto⟩))).symm
    · rw [pachnerOneSuccEdgeVal_new_new, φ₂.eval_self]
  right_inv p := Prod.ext
    (FlatColoring.ext fun hab ↦ by
      nth_rw 1 [FlatColoring.eval_def]; dsimp only; rw [FlatColoring.eval_def]
      exact pachnerOneSuccEdgeVal_old hm p.1 p.2 hab)
    (by dsimp only; rw [FlatColoring.eval_def]; dsimp only
        rw [pachnerOneSuccEdgeVal_new_right, p.1.eval_self, one_mul])

/-- Forward evaluation of the first component of `pachnerOneSuccColoringEquiv` on an edge of
`K₁`. -/
@[simp]
theorem pachnerOneSuccColoringEquiv_apply {ι₁ ι₂ : Type u} [Fintype ι₁] [DecidableEq ι₁]
    [LinearOrder ι₁] [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂] {G : Type v} [Group G]
    {m : ℕ} {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1)}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ (m + 1)}
    {e : ι₁ ↪o ι₂} {w : ι₂} {v : Fin (m + 2) ↪o ι₁} {ε : ℤ}
    (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    (φ₂ : FlatColoring K₂ G) {a b : ι₁} (hab : ({a, b} : Finset ι₁) ∈ K₁) :
    (pachnerOneSuccColoringEquiv hm φ₂).1.eval hab =
      φ₂.eval ((hm.edges_iff _ _).mpr (Or.inl ⟨a, b, hab, rfl, rfl⟩)) := by
  calc (pachnerOneSuccColoringEquiv hm φ₂).1.eval hab
      = φ₂.eval ((hm.edges_iff _ _).mpr (Or.inl ⟨a, b, hab, rfl, rfl⟩)) := by
        rw [FlatColoring.eval_def]; exact φ₂.eval_proof_irrel _ _

/-- Forward evaluation of the second component of `pachnerOneSuccColoringEquiv`. -/
@[simp]
theorem pachnerOneSuccColoringEquiv_apply_snd {ι₁ ι₂ : Type u} [Fintype ι₁] [DecidableEq ι₁]
    [LinearOrder ι₁] [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂] {G : Type v} [Group G]
    {m : ℕ} {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1)}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ (m + 1)}
    {e : ι₁ ↪o ι₂} {w : ι₂} {v : Fin (m + 2) ↪o ι₁} {ε : ℤ}
    (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    (φ₂ : FlatColoring K₂ G) :
    (pachnerOneSuccColoringEquiv hm φ₂).2 =
      φ₂.eval ((hm.edges_iff _ _).mpr (Or.inr (Or.inl ⟨0, Or.inl ⟨rfl, rfl⟩⟩))) := by rfl

/-- Inverse evaluation of `pachnerOneSuccColoringEquiv` on an edge of `K₁`. -/
@[simp]
theorem pachnerOneSuccColoringEquiv_symm_apply {ι₁ ι₂ : Type u} [Fintype ι₁] [DecidableEq ι₁]
    [LinearOrder ι₁] [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂] {G : Type v} [Group G]
    {m : ℕ} {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1)}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ (m + 1)}
    {e : ι₁ ↪o ι₂} {w : ι₂} {v : Fin (m + 2) ↪o ι₁} {ε : ℤ}
    (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    (p : FlatColoring K₁ G × G) {a b : ι₁} (hab : ({a, b} : Finset ι₁) ∈ K₁) :
    ((pachnerOneSuccColoringEquiv hm).symm p).eval
        ((hm.edges_iff _ _).mpr (Or.inl ⟨a, b, hab, rfl, rfl⟩)) =
      p.1.eval hab := by
  rw [FlatColoring.eval_def]
  exact pachnerOneSuccEdgeVal_old hm p.1 p.2 hab

/-- **Boltzmann weight invariance under a stellar `(1, m + 2)` Pachner move**: every flat
coloring `φ₂` on `K₂` has the same Boltzmann weight as its restriction `φ₁` on `K₁`. -/
theorem boltzmannWeight_pachnerOneSucc_eq {ι₁ ι₂ : Type u} [Fintype ι₁] [DecidableEq ι₁]
    [LinearOrder ι₁] [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂]
    {G : Type v} {A : Type w} [Group G] [CommGroup A] {m : ℕ}
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1)}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ (m + 1)}
    {e : ι₁ ↪o ι₂} {w : ι₂} {v : Fin (m + 2) ↪o ι₁} {ε : ℤ}
    (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    {α : (Fin (m + 1) → G) → A} (hα : IsGroupCocycle (m + 1) α) (φ₂ : FlatColoring K₂ G) :
    boltzmannWeight K₁ c₁ α (pachnerOneSuccColoringEquiv hm φ₂).1 =
      boltzmannWeight K₂ c₂ α φ₂ := by
  classical
  rw [boltzmannWeight_def, boltzmannWeight_def]
  let oldSet : Finset ι₁ := Finset.univ.image v
  let subSets : Finset (Finset ι₂) := Finset.univ.image (stellarSubSimplexSetIn e v w)
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (RealizationCell K₁ (m + 1)))
      (fun σ ↦ σ.1.1 = oldSet),
    ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (RealizationCell K₂ (m + 1)))
      (fun σ ↦ σ.1.1 ∈ subSets)]
  congr 1
  · let σ_old : RealizationCell K₁ (m + 1) :=
      ⟨⟨oldSet, hm.old_mem⟩, by
        rw [Finset.card_image_of_injective _ v.injective, Finset.card_fin]⟩
    let σ_sub : Fin (m + 2) → RealizationCell K₂ (m + 1) := fun k ↦
      ⟨⟨stellarSubSimplexSetIn e v w k, hm.sub_mem k⟩,
        stellarSubSimplexSetIn_card hm.new_notMem_range k⟩
    let r := stellarNewVertexRank e v w
    have hL : (∏ σ ∈ Finset.univ.filter (fun σ : RealizationCell K₁ (m + 1) ↦ σ.1.1 = oldSet),
        simplexWeight α σ (pachnerOneSuccColoringEquiv hm φ₂).1 ^ c₁ σ) =
        simplexWeight α σ_old (pachnerOneSuccColoringEquiv hm φ₂).1 ^ ε := by
      rw [show Finset.univ.filter (fun σ : RealizationCell K₁ (m + 1) ↦ σ.1.1 = oldSet) =
          {σ_old} from Finset.ext fun σ ↦ by
        simpa using ⟨fun h ↦ RealizationCell.ext h, fun h ↦ congrArg (fun x ↦ x.1.1) h⟩,
        Finset.prod_singleton, hm.chain_old σ_old rfl]
    have hR : (∏ σ ∈ Finset.univ.filter (fun σ : RealizationCell K₂ (m + 1) ↦ σ.1.1 ∈ subSets),
        simplexWeight α σ φ₂ ^ c₂ σ) =
        ∏ k : Fin (m + 2),
          simplexWeight α (σ_sub k) φ₂ ^
            (-((-1 : ℤ) ^ ((r : ℕ) + (r.succAbove k : ℕ))) * ε) := by
      symm
      refine Finset.prod_bij (fun k _ ↦ σ_sub k)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
        (fun _ _ _ _ h ↦
          stellarSubSimplexSetIn_injective hm.new_notMem_range (congrArg (fun x ↦ x.1.1) h))
        (fun σ hσ ↦ let ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hσ).2
          ⟨k, Finset.mem_univ k, RealizationCell.ext hk⟩)
        (fun k _ ↦ by rw [hm.chain_sub (σ_sub k) k rfl])
    rw [hL, hR]
    have hw_old : simplexWeight α σ_old (pachnerOneSuccColoringEquiv hm φ₂).1 =
        simplexWeight α (topConeSimplexCell.face r) (pullbackConeColoring hm φ₂) := by
      have hemb_r := vertexEmbedding_eq_comp_of_set_eq
        (topConeSimplexCell (m := m).face r) (Fin.succAboveOrderEmb r) (by
          rw [RealizationCell.face_val]; ext x
          change x ∈ Finset.univ.erase ((topConeSimplexCell (m := m)).vertexEmbedding r) ↔ _
          rw [topConeSimplexCell_vertexEmbedding]; simp)
      have hemb_old : ⇑σ_old.vertexEmbedding = ⇑v :=
        vertexEmbedding_eq_comp_of_set_eq σ_old v rfl
      refine simplexWeight_eq_of_eval_eq α _ _ _ _ fun i ↦ ?_
      rw [pachnerOneSuccColoringEquiv_apply, pullbackConeColoring_eval]
      exact φ₂.eval_congr
        (by rw [congrFun hemb_old i.castSucc, congrFun hemb_r i.castSucc]
            exact (coneEmbed_succAbove e v w hm.new_notMem_range _).symm)
        (by rw [congrFun hemb_old i.succ, congrFun hemb_r i.succ]
            exact (coneEmbed_succAbove e v w hm.new_notMem_range _).symm) _ _
    have hw_sub : ∀ k : Fin (m + 2),
        simplexWeight α (σ_sub k) φ₂ =
          simplexWeight α (topConeSimplexCell.face (r.succAbove k))
            (pullbackConeColoring hm φ₂) := by
      intro k
      have hemb_fk := vertexEmbedding_eq_comp_of_set_eq
        (topConeSimplexCell (m := m).face (r.succAbove k))
        (Fin.succAboveOrderEmb (r.succAbove k)) (by
          rw [RealizationCell.face_val]; ext x
          change x ∈ Finset.univ.erase
            ((topConeSimplexCell (m := m)).vertexEmbedding (r.succAbove k)) ↔ _
          rw [topConeSimplexCell_vertexEmbedding]; simp)
      have hσ_k : (σ_sub k).1.1 = Finset.univ.image
          ((Fin.succAboveOrderEmb (r.succAbove k)).trans
            (coneEmbed e v w hm.new_notMem_range)) := by
        ext z
        simp only [σ_sub, stellarSubSimplexSetIn, Finset.mem_insert, Finset.mem_image,
          Finset.mem_erase, Finset.mem_univ, and_true, true_and,
          RelEmbedding.coe_trans, Function.comp_apply, Fin.succAboveOrderEmb_apply]
        constructor
        · rintro (rfl | ⟨i, hik, rfl⟩)
          · obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq (r.succAbove_ne k).symm
            exact ⟨s, by rw [hs, coneEmbed_at_rank]⟩
          · obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq (r.strictMono_succAbove.injective.ne hik)
            exact ⟨s, by rw [hs, coneEmbed_succAbove]⟩
        · rintro ⟨s, rfl⟩
          induction hidx : (r.succAbove k).succAbove s using r.succAboveCases with
          | x => exact Or.inl (coneEmbed_at_rank _ _ _ _)
          | p j =>
            refine Or.inr ⟨j, fun hjk ↦ ?_, (coneEmbed_succAbove _ _ _ _ j).symm⟩
            rw [hjk] at hidx
            exact Fin.succAbove_ne (r.succAbove k) s hidx
      have hemb_sub := vertexEmbedding_eq_comp_of_set_eq (σ_sub k)
        ((Fin.succAboveOrderEmb (r.succAbove k)).trans (coneEmbed e v w hm.new_notMem_range)) hσ_k
      refine simplexWeight_eq_of_eval_eq α _ _ _ _ fun i ↦ ?_
      rw [pullbackConeColoring_eval]
      exact φ₂.eval_congr
        (by rw [congrFun hemb_sub i.castSucc, congrFun hemb_fk i.castSucc]; rfl)
        (by rw [congrFun hemb_sub i.succ, congrFun hemb_fk i.succ]; rfl) _ _
    rw [hw_old]
    simp only [hw_sub]
    have hcoc := prod_face_simplexWeight_eq_one hα topConeSimplexCell
      (pullbackConeColoring hm φ₂)
    rw [Fin.prod_univ_succAbove _ r] at hcoc
    have hpow := congrArg (fun x : A ↦ x ^ ((-1 : ℤ) ^ (r : ℕ) * ε)) hcoc
    rw [mul_zpow, ← Finset.prod_zpow, one_zpow] at hpow
    simp_rw [← zpow_mul] at hpow
    have hr_exp : (-1 : ℤ) ^ (r : ℕ) * ((-1 : ℤ) ^ (r : ℕ) * ε) = ε := by
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hr_exp] at hpow
    have hsub_exp : ∀ k : Fin (m + 2),
        simplexWeight α (topConeSimplexCell.face (r.succAbove k))
            (pullbackConeColoring hm φ₂) ^
          (-((-1 : ℤ) ^ ((r : ℕ) + (r.succAbove k : ℕ))) * ε) =
        (simplexWeight α (topConeSimplexCell.face (r.succAbove k))
            (pullbackConeColoring hm φ₂) ^
          ((-1 : ℤ) ^ (r.succAbove k : ℕ) * ((-1 : ℤ) ^ (r : ℕ) * ε)))⁻¹ := fun k ↦ by
      rw [← zpow_neg]; congr 1
      rw [← mul_assoc, ← pow_add, add_comm (r.succAbove k : ℕ) (r : ℕ)]
      ring
    simp only [hsub_exp, Finset.prod_inv_distrib]
    exact eq_inv_of_mul_eq_one_left hpow
  · have hcardImg : ∀ σ : RealizationCell K₁ (m + 1), (σ.1.1.image e).card = m + 2 :=
      fun σ ↦ (Finset.card_image_of_injective _ e.injective).trans σ.2
    let liftCell : ∀ σ₁ : RealizationCell K₁ (m + 1),
        σ₁ ∈ Finset.univ.filter (fun σ : RealizationCell K₁ (m + 1) ↦ σ.1.1 ≠ oldSet) →
          RealizationCell K₂ (m + 1) := fun σ₁ hσ₁ ↦
      ⟨⟨σ₁.1.1.image e,
        ((hm.cells_iff _ (hcardImg σ₁)).mp
          ⟨σ₁.1.1, σ₁.1.2, (Finset.mem_filter.mp hσ₁).2, rfl⟩).1⟩, hcardImg σ₁⟩
    refine Finset.prod_bij liftCell ?_ ?_ ?_ ?_
    · exact fun σ₁ hσ₁ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((hm.cells_iff _ (hcardImg σ₁)).mp
          ⟨σ₁.1.1, σ₁.1.2, (Finset.mem_filter.mp hσ₁).2, rfl⟩).2⟩
    · exact fun _ _ _ _ heq ↦ RealizationCell.ext
        (Finset.image_injective e.injective (congrArg (fun x ↦ x.1.1) heq))
    · intro σ₂ hσ₂
      obtain ⟨σ₀, hσ₀_mem, hσ₀_ne, hσ₀_eq⟩ :=
        (hm.cells_iff σ₂.1.1 σ₂.2).mpr ⟨σ₂.1.2, (Finset.mem_filter.mp hσ₂).2⟩
      have hcard₀ : σ₀.card = m + 2 := by
        have hc := congrArg Finset.card hσ₀_eq
        rw [σ₂.2, Finset.card_image_of_injective _ e.injective] at hc
        exact hc.symm
      exact ⟨⟨⟨σ₀, hσ₀_mem⟩, hcard₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀_ne⟩,
        RealizationCell.ext hσ₀_eq.symm⟩
    · intro σ₁ hσ₁
      have hc : c₁ σ₁ = c₂ (liftCell σ₁ hσ₁) :=
        hm.chain_ext σ₁ _ rfl (Finset.mem_filter.mp hσ₁).2
      have hemb_coe : ⇑(liftCell σ₁ hσ₁).vertexEmbedding = ⇑e ∘ ⇑σ₁.vertexEmbedding :=
        vertexEmbedding_eq_comp_of_set_eq _
          (OrderEmbedding.ofStrictMono (⇑e ∘ ⇑σ₁.vertexEmbedding)
            (e.strictMono.comp σ₁.strictMono_vertexEmbedding)) (by
          ext x
          simp only [liftCell, Finset.mem_image, OrderEmbedding.coe_ofStrictMono,
            Function.comp_apply, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨y, hy, rfl⟩
            obtain ⟨i, -, hi⟩ := (@Finset.mem_image _ _ LinearOrder.toDecidableEq _ _ _).mp
              (σ₁.image_vertexEmbedding ▸ hy)
            exact ⟨i, congrArg e hi⟩
          · rintro ⟨i, rfl⟩
            exact ⟨σ₁.vertexEmbedding i, σ₁.vertexEmbedding_mem i, rfl⟩)
      have hw : simplexWeight α σ₁ (pachnerOneSuccColoringEquiv hm φ₂).1 =
          simplexWeight α (liftCell σ₁ hσ₁) φ₂ :=
        simplexWeight_eq_of_eval_eq α _ _ _ _ fun i ↦ by
          rw [pachnerOneSuccColoringEquiv_apply]
          exact φ₂.eval_congr (congrFun hemb_coe i.castSucc).symm
            (congrFun hemb_coe i.succ).symm _ _
      rw [hc, hw]

/-- **Invariance of the `(m + 1)`-dimensional Dijkgraaf--Witten state sum under stellar
`(1, m + 2)` Pachner moves** (`arXiv:2309.01735`, Section 3): introducing one new vertex adds a
factor `|G|⁻¹` while summing over the new edge variable `l ∈ G` yields `|G|` identical terms. -/
theorem dijkgraafWittenStateSum_eq_of_isPachnerOneSuccMove {ι₁ ι₂ : Type u} [Fintype ι₁]
    [DecidableEq ι₁] [LinearOrder ι₁] [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂]
    {G : Type v} {A : Type w} {R : Type r} [Group G] [Fintype G] [CommGroup A] [Field R]
    {m : ℕ} {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1)}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ (m + 1)}
    {e : ι₁ ↪o ι₂} {w : ι₂} {v : Fin (m + 2) ↪o ι₁} {ε : ℤ}
    (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε)
    {α : (Fin (m + 1) → G) → A} (hα : IsGroupCocycle (m + 1) α) (χ : A →* R)
    (hG : (Fintype.card G : R) ≠ 0) :
    dijkgraafWittenStateSum K₁ c₁ α χ = dijkgraafWittenStateSum K₂ c₂ α χ := by
  classical
  rw [dijkgraafWittenStateSum_def, dijkgraafWittenStateSum_def,
    dijkgraafWittenUnnormalized_def, dijkgraafWittenUnnormalized_def]
  have hcard₂ : Fintype.card ι₂ = Fintype.card ι₁ + 1 := by
    let eqv : Option ι₁ ≃ ι₂ :=
      { toFun := fun o ↦ Option.elim o w e
        invFun := fun y ↦ if hy : y = w then none else some (Classical.choose
          ((hm.univ_eq_insert_new y).resolve_left hy))
        left_inv := fun o ↦ by
          cases o with
          | none => simp
          | some x =>
            have hx : e x ≠ w := fun h ↦ hm.new_notMem_range ⟨x, h⟩
            dsimp only [Option.elim]
            rw [dite_eq_right hx]
            congr 1
            exact e.injective (Classical.choose_spec
              ((hm.univ_eq_insert_new (e x)).resolve_left hx))
        right_inv := fun y ↦ by
          by_cases hy : y = w
          · subst hy; simp
          · dsimp only
            rw [dite_eq_right hy, Option.elim_some]
            exact Classical.choose_spec ((hm.univ_eq_insert_new y).resolve_left hy) }
    rw [← Fintype.card_congr eqv, Fintype.card_option]
  simp only [vertexCount_eq_card, hcard₂]
  rw [← Equiv.sum_comp (pachnerOneSuccColoringEquiv hm).symm, Fintype.sum_prod_type]
  have hinner : ∀ φ₁ : FlatColoring K₁ G,
      (∑ l : G, χ (boltzmannWeight K₂ c₂ α ((pachnerOneSuccColoringEquiv hm).symm (φ₁, l)))) =
        (Fintype.card G : R) * χ (boltzmannWeight K₁ c₁ α φ₁) := fun φ₁ ↦ by
    have hterm : ∀ l : G,
        boltzmannWeight K₂ c₂ α ((pachnerOneSuccColoringEquiv hm).symm (φ₁, l)) =
          boltzmannWeight K₁ c₁ α φ₁ := fun l ↦ by
      rw [← boltzmannWeight_pachnerOneSucc_eq hm hα]
      exact congrArg (boltzmannWeight K₁ c₁ α)
        (congrArg Prod.fst ((pachnerOneSuccColoringEquiv hm).right_inv (φ₁, l)))
    simp [hterm, Finset.sum_const, nsmul_eq_mul]
  simp only [hinner, ← Finset.mul_sum, pow_succ, mul_inv_rev]
  rw [← mul_assoc]
  nth_rw 1 [← one_mul (((Fintype.card G : R) ^ Fintype.card ι₁)⁻¹ * _), ← inv_mul_cancel₀ hG]
  ring

/-- **Invariance of the 3-dimensional Dijkgraaf--Witten state sum under Pachner 1-4 moves**
(`arXiv:2309.01735`, Section 3, Fig. 2). -/
theorem dijkgraafWittenStateSum_eq_of_isPachner14Move {ι₁ ι₂ : Type u} [Fintype ι₁]
    [DecidableEq ι₁] [LinearOrder ι₁] [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂]
    {G : Type v} {A : Type w} {R : Type r} [Group G] [Fintype G] [CommGroup A] [Field R]
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {e : ι₁ ↪o ι₂} {w : ι₂} {v : Fin 4 ↪o ι₁} {ε : ℤ}
    (hm : IsPachner14Move K₁ c₁ K₂ c₂ e w v ε)
    {α : (Fin 3 → G) → A} (hα : IsGroupCocycle 3 α) (χ : A →* R)
    (hG : (Fintype.card G : R) ≠ 0) :
    dijkgraafWittenStateSum K₁ c₁ α χ = dijkgraafWittenStateSum K₂ c₂ α χ :=
  dijkgraafWittenStateSum_eq_of_isPachnerOneSuccMove hm hα χ hG

section BoundaryPreservation

private def inclEmbed {ι₁ ι₂ : Type u} [DecidableEq ι₂] [LE ι₁] [LE ι₂]
    {K : AbstractSimplicialComplex ι₁} (e : ι₁ ↪o ι₂) {d : ℕ} (σ : RealizationCell K d) :
    RealizationCell (⊤ : AbstractSimplicialComplex ι₂) d :=
  ⟨⟨σ.1.1.image e, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (Finset.card_pos.mp (by rw [Finset.card_image_of_injective _ e.injective, σ.2]; omega))⟩,
    (Finset.card_image_of_injective _ e.injective).trans σ.2⟩

private lemma inclEmbed_injective {ι₁ ι₂ : Type u} [DecidableEq ι₂] [LE ι₁] [LE ι₂]
    {K : AbstractSimplicialComplex ι₁} (e : ι₁ ↪o ι₂) {d : ℕ} :
    Function.Injective (inclEmbed (K := K) e (d := d)) :=
  fun _ _ h ↦ RealizationCell.ext
    (Finset.image_injective e.injective (congrArg (fun x ↦ x.1.1) h))

private lemma inclEmbed_face {ι₁ ι₂ : Type u} [DecidableEq ι₂] [LinearOrder ι₁] [LinearOrder ι₂]
    {K : AbstractSimplicialComplex ι₁} (e : ι₁ ↪o ι₂) {d : ℕ}
    (σ : RealizationCell K (d + 1)) (j : Fin (d + 2)) :
    (inclEmbed e σ).face j = inclEmbed e (σ.face j) := by
  apply RealizationCell.ext
  have hemb : ⇑(inclEmbed e σ).vertexEmbedding = ⇑e ∘ ⇑σ.vertexEmbedding :=
    vertexEmbedding_eq_comp_of_set_eq (inclEmbed e σ)
      (OrderEmbedding.ofStrictMono (⇑e ∘ ⇑σ.vertexEmbedding)
        (e.strictMono.comp σ.strictMono_vertexEmbedding)) (by
      ext x
      simp only [inclEmbed, Finset.mem_image, OrderEmbedding.coe_ofStrictMono,
        Function.comp_apply, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨i, -, hi⟩ := (@Finset.mem_image _ _ LinearOrder.toDecidableEq _ _ _).mp
          (σ.image_vertexEmbedding ▸ hy)
        exact ⟨i, congrArg e hi⟩
      · rintro ⟨i, rfl⟩
        exact ⟨σ.vertexEmbedding i, σ.vertexEmbedding_mem i, rfl⟩)
  rw [RealizationCell.face_val, congrFun hemb j, Function.comp_apply]
  ext x
  simp only [inclEmbed, RealizationCell.face_val, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne, y, hy, rfl⟩
    exact ⟨y, ⟨fun h ↦ hne (congrArg e h), hy⟩, rfl⟩
  · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
    exact ⟨e.injective.ne hne, y, hy, rfl⟩

private noncomputable def pushEmbed {ι₁ ι₂ : Type u} [DecidableEq ι₂] [LE ι₁] [LE ι₂]
    (e : ι₁ ↪o ι₂) (K : AbstractSimplicialComplex ι₁) (d : ℕ) :
    TauCeti.OrderedSimplicialChain K ℤ d →ₗ[ℤ]
      TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex ι₂) ℤ d :=
  Finsupp.linearCombination ℤ (fun σ ↦ Finsupp.single (inclEmbed e σ) (1 : ℤ))

private lemma pushEmbed_apply {ι₁ ι₂ : Type u} [DecidableEq ι₂] [LE ι₁] [LE ι₂]
    (e : ι₁ ↪o ι₂) (K : AbstractSimplicialComplex ι₁) (d : ℕ)
    (c : TauCeti.OrderedSimplicialChain K ℤ d) (σ : RealizationCell K d) :
    pushEmbed e K d c (inclEmbed e σ) = c σ := by
  classical
  change (Finsupp.linearCombination ℤ (fun τ ↦ Finsupp.single (inclEmbed e τ) (1 : ℤ)) c)
      (inclEmbed e σ) = c σ
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hne
    simp [(inclEmbed_injective e).ne hne]
  · intro hnot
    simp [Finsupp.notMem_support_iff.mp hnot]

private lemma pushEmbed_apply_of_notMem {ι₁ ι₂ : Type u} [DecidableEq ι₂] [LE ι₁] [LE ι₂]
    (e : ι₁ ↪o ι₂) (K : AbstractSimplicialComplex ι₁) (d : ℕ)
    (c : TauCeti.OrderedSimplicialChain K ℤ d)
    (τ : RealizationCell (⊤ : AbstractSimplicialComplex ι₂) d)
    (hnot : ¬ ∃ σ₁ : RealizationCell K d, σ₁.1.1.image e = τ.1.1) :
    pushEmbed e K d c τ = 0 := by
  classical
  change (Finsupp.linearCombination ℤ (fun σ ↦ Finsupp.single (inclEmbed e σ) (1 : ℤ)) c) τ = 0
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  have hne : inclEmbed e σ ≠ τ := fun heq ↦ hnot ⟨σ, congrArg (fun x ↦ x.1.1) heq⟩
  simp [hne]

private lemma pushEmbed_injective {ι₁ ι₂ : Type u} [DecidableEq ι₂] [LE ι₁] [LE ι₂]
    (e : ι₁ ↪o ι₂) (K : AbstractSimplicialComplex ι₁) (d : ℕ) :
    Function.Injective (pushEmbed e K d) := by
  intro c₁ c₂ heq
  ext σ
  rw [← pushEmbed_apply e K d c₁ σ, ← pushEmbed_apply e K d c₂ σ, heq]

private lemma pushEmbed_boundary {ι₁ ι₂ : Type u} [DecidableEq ι₂] [LinearOrder ι₁]
    [LinearOrder ι₂] (e : ι₁ ↪o ι₂) (K : AbstractSimplicialComplex ι₁) (d : ℕ)
    (c : TauCeti.OrderedSimplicialChain K ℤ (d + 1)) :
    pushEmbed e K d (TauCeti.OrderedSimplicialChain.boundary ℤ d c) =
      TauCeti.OrderedSimplicialChain.boundary ℤ d (pushEmbed e K (d + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single σ a =>
    simp only [pushEmbed, Finsupp.linearCombination_single, map_smul,
      TauCeti.OrderedSimplicialChain.boundary_single, map_sum, inclEmbed_face,
      smul_comm _ a, ← Finset.smul_sum]

private noncomputable def topConeCellIn {ι₁ ι₂ : Type u} [DecidableEq ι₂]
    [LinearOrder ι₁] [LinearOrder ι₂] {m : ℕ} (e : ι₁ ↪o ι₂) (v : Fin (m + 2) ↪o ι₁)
    (w : ι₂) (hw : w ∉ Set.range e) :
    RealizationCell (⊤ : AbstractSimplicialComplex ι₂) (m + 2) :=
  ⟨⟨Finset.univ.image (coneEmbed e v w hw),
    TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
      (Finset.univ_nonempty.image _)⟩,
    (Finset.card_image_of_injective _ (coneEmbed e v w hw).injective).trans
      (Finset.card_fin (m + 3))⟩

private lemma topConeCellIn_val {ι₁ ι₂ : Type u} [DecidableEq ι₂] [LinearOrder ι₁]
    [LinearOrder ι₂] {m : ℕ} (e : ι₁ ↪o ι₂) (v : Fin (m + 2) ↪o ι₁) (w : ι₂)
    (hw : w ∉ Set.range e) :
    (topConeCellIn e v w hw).1.1 = Finset.univ.image (coneEmbed e v w hw) := rfl

/-- A stellar `(1, m + 2)` Pachner move preserves closedness of the oriented `(m + 1)`-chain:
`K₁.outBoundary ℤ (m + 1) c₁ = 0 ↔ K₂.outBoundary ℤ (m + 1) c₂ = 0`. -/
theorem outBoundary_eq_zero_iff_of_isPachnerOneSuccMove {ι₁ ι₂ : Type u} [Fintype ι₁]
    [DecidableEq ι₁] [LinearOrder ι₁] [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂]
    {m : ℕ} {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1)}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ (m + 1)}
    {e : ι₁ ↪o ι₂} {w : ι₂} {v : Fin (m + 2) ↪o ι₁} {ε : ℤ}
    (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ e w v ε) :
    K₁.outBoundary ℤ (m + 1) c₁ = 0 ↔ K₂.outBoundary ℤ (m + 1) c₂ = 0 := by
  let r := stellarNewVertexRank e v w
  let cone := topConeCellIn e v w hm.new_notMem_range
  let reflEmb : ι₂ ↪o ι₂ := RelEmbedding.refl (· ≤ ·)
  have hcone_emb : ⇑cone.vertexEmbedding = ⇑(coneEmbed e v w hm.new_notMem_range) :=
    vertexEmbedding_eq_comp_of_set_eq cone (coneEmbed e v w hm.new_notMem_range)
      (topConeCellIn_val e v w hm.new_notMem_range)
  have hface_r : (cone.face r).1.1 = stellarOldSimplexSetIn e v := by
    rw [RealizationCell.face_val, congrFun hcone_emb r]
    dsimp only [r, cone]
    rw [coneEmbed_at_rank, topConeCellIn_val, stellarOldSimplexSetIn_def]
    ext z
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hzw, j, rfl⟩
      induction j using r.succAboveCases with
      | x => exact absurd (coneEmbed_at_rank e v w hm.new_notMem_range) hzw
      | p i => exact ⟨i, (coneEmbed_succAbove e v w hm.new_notMem_range i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨fun h ↦ hm.new_notMem_range ⟨v i, h⟩, r.succAbove i,
        coneEmbed_succAbove e v w hm.new_notMem_range i⟩
  have hface_sub : ∀ k : Fin (m + 2),
      (cone.face (r.succAbove k)).1.1 = stellarSubSimplexSetIn e v w k := fun k ↦ by
    rw [RealizationCell.face_val, congrFun hcone_emb (r.succAbove k)]
    dsimp only [r, cone]
    rw [coneEmbed_succAbove, topConeCellIn_val, stellarSubSimplexSetIn_def]
    ext z
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true,
      Finset.mem_insert]
    constructor
    · rintro ⟨hzne, j, rfl⟩
      induction j using r.succAboveCases with
      | x => exact Or.inl (coneEmbed_at_rank e v w hm.new_notMem_range)
      | p i =>
        refine Or.inr ⟨i, fun hik ↦ hzne ?_,
          (coneEmbed_succAbove e v w hm.new_notMem_range i).symm⟩
        rw [hik, coneEmbed_succAbove]
    · rintro (hzw | ⟨i, hik, hzi⟩)
      · exact ⟨fun h ↦ hm.new_notMem_range ⟨v k, hzw ▸ h.symm⟩, r,
          (coneEmbed_at_rank e v w hm.new_notMem_range).trans hzw.symm⟩
      · exact ⟨fun h ↦ hik (v.injective (e.injective (hzi.trans h))), r.succAbove i,
          (coneEmbed_succAbove e v w hm.new_notMem_range i).trans hzi⟩
  have heq : pushEmbed e K₁ (m + 1) c₁ - pushEmbed reflEmb K₂ (m + 1) c₂ =
      ((-1 : ℤ) ^ (r : ℕ) * ε) • TauCeti.OrderedSimplicialChain.boundary ℤ (m + 1)
        (Finsupp.single cone 1) := by
    ext σ
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
      TauCeti.OrderedSimplicialChain.boundary_single, Finsupp.finsetSum_apply,
      Finsupp.single_apply]
    by_cases hold : σ.1.1 = stellarOldSimplexSetIn e v
    · have hσ_face : cone.face r = σ := RealizationCell.ext (hface_r.trans hold.symm)
      rw [← hσ_face] at hold ⊢
      have hrhs : (∑ j : Fin (m + 3), if cone.face j = cone.face r then
          (-1 : ℤ) ^ (j : ℕ) else 0) = (-1 : ℤ) ^ (r : ℕ) := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro j _ hj
          simp only [ite_eq_right_iff]
          intro heqj
          exact absurd (cone.face_injective heqj) hj
        · intro hr; exact absurd (Finset.mem_univ r) hr
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [hrhs]
      let σ₁ : RealizationCell K₁ (m + 1) :=
        ⟨⟨Finset.univ.image v, hm.old_mem⟩,
          (Finset.card_image_of_injective _ v.injective).trans (Finset.card_fin _)⟩
      have hinc₁ : inclEmbed e σ₁ = cone.face r := by
        apply RealizationCell.ext
        rw [hface_r, stellarOldSimplexSetIn_def]
        change (Finset.univ.image v).image e = Finset.univ.image (fun i ↦ e (v i))
        rw [Finset.image_image]; rfl
      have h1 : pushEmbed e K₁ (m + 1) c₁ (cone.face r) = ε := by
        rw [← hinc₁, pushEmbed_apply, hm.chain_old σ₁ rfl]
      have hnot2 : ¬ ∃ σ₂ : RealizationCell K₂ (m + 1),
          σ₂.1.1.image reflEmb = (cone.face r).1.1 := by
        rintro ⟨σ₂, hσ₂⟩
        have hσ₂' : σ₂.1.1 = stellarOldSimplexSetIn e v := by
          have h1' : σ₂.1.1.image reflEmb = σ₂.1.1 := Finset.ext fun x ↦ by simp [reflEmb]
          rw [← h1', hσ₂, hface_r]
        have hnotSub : σ₂.1.1 ∉ Finset.univ.image (stellarSubSimplexSetIn e v w) := by
          intro hmem
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
          have hwmem : w ∈ stellarOldSimplexSetIn e v := by
            rw [← hσ₂', ← hk, stellarSubSimplexSetIn_def]
            exact Finset.mem_insert_self _ _
          rw [stellarOldSimplexSetIn_def] at hwmem
          obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hwmem
          exact hm.new_notMem_range ⟨v i, hi⟩
        obtain ⟨σ₀, -, hσ₀ne, hσ₀eq⟩ := (hm.cells_iff _ σ₂.2).mpr ⟨σ₂.1.2, hnotSub⟩
        rw [hσ₂', stellarOldSimplexSetIn_def] at hσ₀eq
        have heq0 : σ₀ = Finset.univ.image v := by
          apply Finset.image_injective e.injective
          rw [← hσ₀eq, Finset.image_image]; rfl
        exact hσ₀ne heq0
      rw [h1, pushEmbed_apply_of_notMem reflEmb K₂ _ c₂ _ hnot2, sub_zero,
        mul_right_comm _ ε, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · by_cases hsub : ∃ k : Fin (m + 2), σ.1.1 = stellarSubSimplexSetIn e v w k
      · obtain ⟨k, hkeq⟩ := hsub
        have hσ_face : cone.face (r.succAbove k) = σ :=
          RealizationCell.ext ((hface_sub k).trans hkeq.symm)
        have hrhs : (∑ j : Fin (m + 3), if cone.face j = σ then
            (-1 : ℤ) ^ (j : ℕ) else 0) = (-1 : ℤ) ^ (r.succAbove k : ℕ) := by
          rw [Finset.sum_eq_single (r.succAbove k)]
          · simp [hσ_face]
          · intro j _ hj
            simp only [ite_eq_right_iff]
            intro heqj
            exact absurd (cone.face_injective (heqj.trans hσ_face.symm)) hj
          · intro hk; exact absurd (Finset.mem_univ _) hk
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [hrhs]
        have hnot1 : ¬ ∃ σ₁ : RealizationCell K₁ (m + 1), σ₁.1.1.image e = σ.1.1 := by
          rintro ⟨σ₁, hσ₁⟩
          have hwmem : w ∈ σ₁.1.1.image e := by
            rw [hσ₁, hkeq, stellarSubSimplexSetIn_def]
            exact Finset.mem_insert_self _ _
          obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hwmem
          exact hm.new_notMem_range ⟨x, hx⟩
        let σ₂ : RealizationCell K₂ (m + 1) := ⟨⟨σ.1.1, hkeq ▸ hm.sub_mem k⟩, σ.2⟩
        have hinc₂ : inclEmbed reflEmb σ₂ = σ := by
          apply RealizationCell.ext
          exact Finset.ext fun x ↦ by simp [inclEmbed, reflEmb, σ₂]
        have h2 : pushEmbed reflEmb K₂ (m + 1) c₂ σ =
            -((-1 : ℤ) ^ ((r : ℕ) + (r.succAbove k : ℕ))) * ε := by
          rw [← hinc₂, pushEmbed_apply, hm.chain_sub σ₂ k hkeq]
        rw [pushEmbed_apply_of_notMem e K₁ _ c₁ σ hnot1, h2, zero_sub, neg_mul, neg_neg]
        rw [mul_assoc, mul_comm ε, ← mul_assoc, ← pow_add]
      · have hrhs : (∑ j : Fin (m + 3), if cone.face j = σ then
            (-1 : ℤ) ^ (j : ℕ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp only [ite_eq_right_iff]
          intro hfj
          induction j using r.succAboveCases with
          | x => exact absurd ((congrArg (fun x ↦ x.1.1) hfj).symm.trans hface_r) hold
          | p k =>
            exact absurd ⟨k, (congrArg (fun x ↦ x.1.1) hfj).symm.trans (hface_sub k)⟩ hsub
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [hrhs, mul_zero]
        have hnotSub : σ.1.1 ∉ Finset.univ.image (stellarSubSimplexSetIn e v w) := by
          intro hmem
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
          exact hsub ⟨k, hk.symm⟩
        by_cases hex1 : ∃ σ₁ : RealizationCell K₁ (m + 1), σ₁.1.1.image e = σ.1.1
        · obtain ⟨σ₁, hσ₁⟩ := hex1
          have hσ₁_ne : σ₁.1.1 ≠ Finset.univ.image v := by
            intro heqv
            apply hold
            rw [← hσ₁, heqv, stellarOldSimplexSetIn_def, Finset.image_image]; rfl
          have hmem2 := ((hm.cells_iff σ.1.1 σ.2).mp ⟨σ₁.1.1, σ₁.1.2, hσ₁_ne, hσ₁.symm⟩).1
          let σ₂ : RealizationCell K₂ (m + 1) := ⟨⟨σ.1.1, hmem2⟩, σ.2⟩
          have hinc₁ : inclEmbed e σ₁ = σ := RealizationCell.ext hσ₁
          have hinc₂ : inclEmbed reflEmb σ₂ = σ := by
            apply RealizationCell.ext
            exact Finset.ext fun x ↦ by simp [inclEmbed, reflEmb, σ₂]
          rw [← hinc₁, pushEmbed_apply, hinc₁, ← hinc₂, pushEmbed_apply,
            hm.chain_ext σ₁ σ₂ hσ₁.symm hσ₁_ne, sub_self]
        · have hnot2 : ¬ ∃ σ₂ : RealizationCell K₂ (m + 1),
              σ₂.1.1.image reflEmb = σ.1.1 := by
            rintro ⟨σ₂, hσ₂⟩
            have hσ₂' : σ₂.1.1 = σ.1.1 := by simpa [reflEmb] using hσ₂
            obtain ⟨σ₀, hσ₀K, _, hσ₀eq⟩ := (hm.cells_iff σ.1.1 σ.2).mpr ⟨hσ₂' ▸ σ₂.1.2, hnotSub⟩
            have hcard0 : σ₀.card = m + 2 := by
              have hc := congrArg Finset.card hσ₀eq
              rw [σ.2, Finset.card_image_of_injective _ e.injective] at hc
              exact hc.symm
            exact hex1 ⟨⟨⟨σ₀, hσ₀K⟩, hcard0⟩, hσ₀eq.symm⟩
          rw [pushEmbed_apply_of_notMem e K₁ _ c₁ σ hex1,
            pushEmbed_apply_of_notMem reflEmb K₂ _ c₂ σ hnot2, sub_self]
  have hbdry : pushEmbed e K₁ m (TauCeti.OrderedSimplicialChain.boundary ℤ m c₁) -
      pushEmbed reflEmb K₂ m (TauCeti.OrderedSimplicialChain.boundary ℤ m c₂) =
        0 := by
    rw [pushEmbed_boundary, pushEmbed_boundary, ← map_sub, heq, map_smul]
    have hbb := LinearMap.congr_fun
      (TauCeti.OrderedSimplicialChain.boundary_boundary
        (K := (⊤ : AbstractSimplicialComplex ι₂)) ℤ m)
      (Finsupp.single cone 1)
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at hbb
    rw [hbb, smul_zero]
  have hpush_eq : pushEmbed e K₁ m (TauCeti.OrderedSimplicialChain.boundary ℤ m c₁) =
      pushEmbed reflEmb K₂ m (TauCeti.OrderedSimplicialChain.boundary ℤ m c₂) :=
    sub_eq_zero.mp hbdry
  simp only [AbstractSimplicialComplex.outBoundary_succ]
  constructor
  · intro h1
    apply pushEmbed_injective reflEmb K₂ m
    rw [← hpush_eq, h1, map_zero, map_zero]
  · intro h2
    apply pushEmbed_injective e K₁ m
    rw [hpush_eq, h2, map_zero, map_zero]

/-- A 3-dimensional Pachner 1-4 move preserves closedness of the oriented 3-chain:
`K₁.outBoundary ℤ 3 c₁ = 0 ↔ K₂.outBoundary ℤ 3 c₂ = 0`. -/
theorem outBoundary_eq_zero_iff_of_isPachner14Move {ι₁ ι₂ : Type u} [Fintype ι₁]
    [DecidableEq ι₁] [LinearOrder ι₁] [Fintype ι₂] [DecidableEq ι₂] [LinearOrder ι₂]
    {K₁ : AbstractSimplicialComplex ι₁} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι₂} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {e : ι₁ ↪o ι₂} {w : ι₂} {v : Fin 4 ↪o ι₁} {ε : ℤ}
    (hm : IsPachner14Move K₁ c₁ K₂ c₂ e w v ε) :
    K₁.outBoundary ℤ 3 c₁ = 0 ↔ K₂.outBoundary ℤ 3 c₂ = 0 :=
  outBoundary_eq_zero_iff_of_isPachnerOneSuccMove hm

end BoundaryPreservation

end PachnerOneSucc

end Papers.arxiv_2309_01735
