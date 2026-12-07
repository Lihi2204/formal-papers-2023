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
public import Papers.arxiv_2309_01735.StateSum

/-!
# Flat $G$-Colorings across a Pachner 2-3 Move

This module formalizes the combinatorial data of a 3-dimensional Pachner 2-3 move and the
canonical bijection between flat $G$-colorings on the two sides (Section 3, Figure 1
of Vassily Olegovich Manturov, *"The Dijkgraaf-Witten invariant is a partial
case of the photography method"*, `arXiv:2309.01735`).

## Main declarations

- `Papers.arxiv_2309_01735.fourSimplexTopCell`, `Papers.arxiv_2309_01735.fiveVertexFaceSet`:
  the 4-simplex on five ordered vertices `v : Fin 5 ↪o ι` and its five tetrahedral faces.
- `Papers.arxiv_2309_01735.IsPachner23Move`:
  the 3-dimensional Pachner 2-3 move on five ordered vertices `v : Fin 5 ↪o ι` with arbitrary
  distinct pole indices `p, q : Fin 5` (`p ≠ q`), replacing the two pole-opposite tetrahedra with
  the three equator-opposite tetrahedra.
- `Papers.arxiv_2309_01735.pachner23Restrict`, `Papers.arxiv_2309_01735.pachner23Extend`,
  `Papers.arxiv_2309_01735.pachner23FlatColoringEquiv`:
  restriction, extension, and canonical bijection between flat $G$-colorings across the move.

## Source correspondence

- Section 3, Figure 1 (`DW-photography-3.tex`, lines 569--616).

## Formalization Notes

None.
-/

public section

open AbstractSimplicialComplex Finset

namespace Papers.arxiv_2309_01735

section Pachner23Coloring

universe u v

/-- The 4-simplex cell on `⊤` spanned by five strictly increasing vertices `v : Fin 5 ↪o ι`. -/
noncomputable def fourSimplexTopCell {ι : Type u} [DecidableEq ι] [LinearOrder ι]
    (v : Fin 5 ↪o ι) : RealizationCell (⊤ : AbstractSimplicialComplex ι) 4 :=
  ⟨⟨Finset.univ.image v, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
      (Finset.univ_nonempty.image v)⟩,
    by rw [Finset.card_image_of_injective _ v.injective, Finset.card_fin]⟩

/-- Underlying vertex finset of `fourSimplexTopCell v`. -/
@[simp]
theorem fourSimplexTopCell_val {ι : Type u} [DecidableEq ι] [LinearOrder ι]
    (v : Fin 5 ↪o ι) :
    (fourSimplexTopCell v).1.1 = Finset.univ.image v := by rfl

/-- The `k`-th tetrahedron face `(Finset.univ.erase k).image v` of a 5-vertex configuration `v`. -/
def fiveVertexFaceSet {ι : Type u} [DecidableEq ι] [Preorder ι]
    (v : Fin 5 ↪o ι) (k : Fin 5) : Finset ι :=
  (Finset.univ.erase k).image v

/-- Definitional characterization of `fiveVertexFaceSet`. -/
theorem fiveVertexFaceSet_def {ι : Type u} [DecidableEq ι] [Preorder ι]
    (v : Fin 5 ↪o ι) (k : Fin 5) :
    fiveVertexFaceSet v k = (Finset.univ.erase k).image v := by rfl

/-- Every face `fiveVertexFaceSet v k` has cardinality `4`. -/
theorem fiveVertexFaceSet_card {ι : Type u} [DecidableEq ι] [Preorder ι]
    (v : Fin 5 ↪o ι) (k : Fin 5) :
    (fiveVertexFaceSet v k).card = 4 := by
  rw [fiveVertexFaceSet_def, Finset.card_image_of_injective _ v.injective,
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]

/-- Different omitted vertices yield distinct tetrahedral faces `fiveVertexFaceSet v k`. -/
theorem fiveVertexFaceSet_injective {ι : Type u} [DecidableEq ι] [Preorder ι]
    (v : Fin 5 ↪o ι) :
    Function.Injective (fiveVertexFaceSet v) := by
  intro i j hij
  have herase : Finset.univ.erase i = Finset.univ.erase j :=
    Finset.image_injective v.injective hij
  by_contra hne
  have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
  rw [← herase] at hmem
  exact (Finset.mem_erase.mp hmem).1 rfl

/-- Description of `fiveVertexFaceSet v k` as the image of `(Fin.succAboveOrderEmb k).trans v`. -/
theorem fiveVertexFaceSet_eq_image_succAbove {ι : Type u} [DecidableEq ι] [Preorder ι]
    (v : Fin 5 ↪o ι) (k : Fin 5) :
    fiveVertexFaceSet v k = Finset.univ.image ((Fin.succAboveOrderEmb k).trans v) := by
  rw [fiveVertexFaceSet_def]
  ext x
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ha
    exact ⟨j, rfl⟩
  · rintro ⟨j, hj⟩
    exact ⟨k.succAbove j, k.succAbove_ne j, hj⟩

/-- If a strictly monotone map `f : Fin (m + 1) → ι` lands in a cell `σ`, then it agrees with
`σ.vertexEmbedding`. -/
theorem vertexEmbedding_eq_of_strictMono_mem {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {m : ℕ}
    (σ : RealizationCell K m) {f : Fin (m + 1) → ι} (hf : StrictMono f)
    (hmem : ∀ i : Fin (m + 1), f i ∈ σ.1.1) :
    ⇑σ.vertexEmbedding = f := by
  have h₁ : ⇑σ.vertexEmbedding = ⇑(σ.1.1.orderEmbOfFin σ.2) :=
    Finset.orderEmbOfFin_unique σ.2 (fun i ↦ σ.vertexEmbedding_mem i)
      σ.strictMono_vertexEmbedding
  have h₂ : f = ⇑(σ.1.1.orderEmbOfFin σ.2) := Finset.orderEmbOfFin_unique σ.2 hmem hf
  exact h₁.trans h₂.symm

/-- Two simplicial cells with the same underlying vertex finset have equal vertex embeddings. -/
theorem vertexEmbedding_eq_of_set_eq {ι : Type*} [LinearOrder ι]
    {K₁ K₂ : AbstractSimplicialComplex ι} {m : ℕ}
    (σ₁ : RealizationCell K₁ m) (σ₂ : RealizationCell K₂ m) (h : σ₁.1.1 = σ₂.1.1) :
    ⇑σ₁.vertexEmbedding = ⇑σ₂.vertexEmbedding :=
  vertexEmbedding_eq_of_strictMono_mem σ₁ σ₂.strictMono_vertexEmbedding
    (fun i ↦ h ▸ σ₂.vertexEmbedding_mem i)

/-- A cell whose underlying vertex finset equals the image of `f : Fin (m + 1) ↪o ι` has
`f` as its vertex embedding. -/
theorem vertexEmbedding_eq_comp_of_set_eq {ι : Type*} [DecidableEq ι] [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {m : ℕ}
    (σ : RealizationCell K m) (f : Fin (m + 1) ↪o ι) (h : σ.1.1 = Finset.univ.image f) :
    ⇑σ.vertexEmbedding = ⇑f :=
  vertexEmbedding_eq_of_strictMono_mem σ f.strictMono
    (fun i ↦ h ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))

/-- A 3-dimensional Pachner 2-3 move between `(K₁, c₁)` and `(K₂, c₂)` along five strictly
increasing vertices `v 0 < ... < v 4` with arbitrary distinct bipyramid poles `v p` and `v q`
(`p ≠ q`): `K₁` contains the two tetrahedra `fiveVertexFaceSet v k` (`k ∈ {p, q}`) with
coefficients `(-1)^(k : ℕ) * ε`, `K₂` replaces them with the three tetrahedra
`fiveVertexFaceSet v k` (`k ∉ {p, q}`) with coefficients `-((-1)^(k : ℕ)) * ε`, exterior 3-cells
and coefficients agree, and `K₂` adjoins the interior edge `{v p, v q}` and triangles
`{v p, v q, v r}` (`r ∉ {p, q}`) while removing the equator triangle
`(Finset.univ \ {p, q}).image v`.
When `(p, q) = (0, 2)`, this specializes to `{0134, 1234} ↔ {0123, 0124, 0234}`. -/
structure IsPachner23Move {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (K₁ : AbstractSimplicialComplex ι) (c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3)
    (K₂ : AbstractSimplicialComplex ι) (c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3)
    (v : Fin 5 ↪o ι) (p q : Fin 5) (ε : ℤ) : Prop where
  /-- The two bipyramid poles `v p` and `v q` are distinct. -/
  poles_ne : p ≠ q
  /-- Valid orientation sign `ε ∈ {1, -1}`. -/
  eps_sq : ε ^ 2 = 1
  /-- The new interior edge `{v p, v q}` is absent from `K₁`. -/
  edge_notMem_left : ({v p, v q} : Finset ι) ∉ K₁
  /-- Left-hand 3-cells (opposite the poles `p, q`) belong to `K₁`. -/
  left_mem : ∀ k ∈ ({p, q} : Finset (Fin 5)), fiveVertexFaceSet v k ∈ K₁
  /-- Right-hand 3-cells (opposite the equator vertices) belong to `K₂`. -/
  right_mem : ∀ k ∉ ({p, q} : Finset (Fin 5)), fiveVertexFaceSet v k ∈ K₂
  /-- Exact 3-cell decomposition of `K₁` vs `K₂`. -/
  cells_iff : ∀ σ : Finset ι, σ.card = 4 →
    (σ ∈ K₁ ∧ σ ∉ ({fiveVertexFaceSet v p, fiveVertexFaceSet v q} : Finset (Finset ι)) ↔
      σ ∈ K₂ ∧
        σ ∉ (Finset.univ \ ({p, q} : Finset (Fin 5))).image (fiveVertexFaceSet v))
  /-- Orientation coefficients agree on all shared exterior 3-cells. -/
  chain_ext : ∀ (σ₁ : RealizationCell K₁ 3) (σ₂ : RealizationCell K₂ 3),
    σ₁.1.1 = σ₂.1.1 →
    σ₁.1.1 ∉ ({fiveVertexFaceSet v p, fiveVertexFaceSet v q} : Finset (Finset ι)) →
    c₁ σ₁ = c₂ σ₂
  /-- Left-hand orientation coefficients are `(-1)^(k : ℕ) * ε`. -/
  chain_left : ∀ (σ : RealizationCell K₁ 3) (k : Fin 5),
    k ∈ ({p, q} : Finset (Fin 5)) → σ.1.1 = fiveVertexFaceSet v k →
      c₁ σ = (-1 : ℤ) ^ (k : ℕ) * ε
  /-- Right-hand orientation coefficients are `-((-1)^(k : ℕ)) * ε`. -/
  chain_right : ∀ (σ : RealizationCell K₂ 3) (k : Fin 5),
    k ∉ ({p, q} : Finset (Fin 5)) → σ.1.1 = fiveVertexFaceSet v k →
      c₂ σ = -((-1 : ℤ) ^ (k : ℕ)) * ε
  /-- `K₁` is a subcomplex of `K₂` on 1-simplices, and `K₂` adds only `{v p, v q}`. -/
  edges_iff : ∀ a b : ι,
    ({a, b} : Finset ι) ∈ K₂ ↔ ({a, b} : Finset ι) ∈ K₁ ∨ ({a, b} : Finset ι) = {v p, v q}
  /-- `K₁` triples are `K₂` triples together with the removed equator triangle. -/
  tri_left : ∀ a b d : ι,
    ({a, b, d} : Finset ι) ∈ K₁ →
      ({a, b, d} : Finset ι) ∈ K₂ ∨
        ({a, b, d} : Finset ι) = (Finset.univ \ ({p, q} : Finset (Fin 5))).image v
  /-- `K₂` triples are `K₁` triples together with `{v p, v q}` (from degenerate triples) and
  the three interior triangles `{v p, v q, v r}` for `r ∉ {p, q}`. -/
  tri_right : ∀ a b d : ι,
    ({a, b, d} : Finset ι) ∈ K₂ →
      ({a, b, d} : Finset ι) ∈ K₁ ∨
        ({a, b, d} : Finset ι) = {v p, v q} ∨
        ∃ r : Fin 5, r ∉ ({p, q} : Finset (Fin 5)) ∧
          ({a, b, d} : Finset ι) = {v p, v q, v r}

private lemma edge_mem_fiveVertexFaceSet {ι : Type u} [DecidableEq ι] [Preorder ι]
    (v : Fin 5 ↪o ι) (k : Fin 5) {i j : Fin 5} (hi : i ≠ k) (hj : j ≠ k) :
    ({v i, v j} : Finset ι) ⊆ fiveVertexFaceSet v k := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩
  · exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩

private lemma tri_mem_fiveVertexFaceSet {ι : Type u} [DecidableEq ι] [Preorder ι]
    (v : Fin 5 ↪o ι) {k a b d : Fin 5} (ha : a ≠ k) (hb : b ≠ k) (hd : d ≠ k) :
    ({v a, v b, v d} : Finset ι) ⊆ fiveVertexFaceSet v k := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩, rfl⟩
  · exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩, rfl⟩
  · exact Finset.mem_image.mpr ⟨d, Finset.mem_erase.mpr ⟨hd, Finset.mem_univ d⟩, rfl⟩

/-- Every pair of vertices in `{v 0, ..., v 4}` other than `{v p, v q}` spans a face of `K₁`. -/
theorem fiveVertex_edge_mem_left {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    (i j : Fin 5) (hij : ¬ (i = p ∧ j = q) ∧ ¬ (i = q ∧ j = p)) :
    ({v i, v j} : Finset ι) ∈ K₁ := by
  have hk : (i ≠ p ∧ j ≠ p) ∨ (i ≠ q ∧ j ≠ q) := by
    by_cases hip : i = p
    · by_cases hjp : j = p
      · exact Or.inr ⟨hip ▸ hm.poles_ne, hjp ▸ hm.poles_ne⟩
      · by_cases hjq : j = q
        · exact absurd ⟨hip, hjq⟩ hij.1
        · exact Or.inr ⟨hip ▸ hm.poles_ne, hjq⟩
    · by_cases hjp : j = p
      · by_cases hiq : i = q
        · exact absurd ⟨hiq, hjp⟩ hij.2
        · exact Or.inr ⟨hiq, hjp ▸ hm.poles_ne⟩
      · exact Or.inl ⟨hip, hjp⟩
  rcases hk with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact K₁.isRelLowerSet_faces.mem_of_le (hm.left_mem p (by simp))
      (edge_mem_fiveVertexFaceSet v p hi hj) (Finset.insert_nonempty _ _)
  · exact K₁.isRelLowerSet_faces.mem_of_le (hm.left_mem q (by simp))
      (edge_mem_fiveVertexFaceSet v q hi hj) (Finset.insert_nonempty _ _)

private lemma fiveVertex_tri_mem_left {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    (k : Fin 5) (hk : k ∈ ({p, q} : Finset (Fin 5)))
    {a b d : Fin 5} (hnot : a ≠ k ∧ b ≠ k ∧ d ≠ k) :
    ({v a, v b, v d} : Finset ι) ∈ K₁ :=
  K₁.isRelLowerSet_faces.mem_of_le (hm.left_mem k hk)
    (tri_mem_fiveVertexFaceSet v hnot.1 hnot.2.1 hnot.2.2) (Finset.insert_nonempty _ _)

/-- Any triple avoiding an equator vertex `k ∉ {p, q}` among `{v 0, ..., v 4}` is a face of `K₂`.
-/
theorem fiveVertex_tri_mem_right {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    (k : Fin 5) (hk : k ∉ ({p, q} : Finset (Fin 5)))
    {a b d : Fin 5} (hnot : a ≠ k ∧ b ≠ k ∧ d ≠ k) :
    ({v a, v b, v d} : Finset ι) ∈ K₂ :=
  K₂.isRelLowerSet_faces.mem_of_le (hm.right_mem k hk)
    (tri_mem_fiveVertexFaceSet v hnot.1 hnot.2.1 hnot.2.2) (Finset.insert_nonempty _ _)

/-- Every pair of vertices in `{v 0, ..., v 4}` spans a face of `K₂`. -/
theorem fiveVertex_edge_mem_right {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    (i j : Fin 5) : ({v i, v j} : Finset ι) ∈ K₂ := by
  rw [hm.edges_iff]
  by_cases hij : (i = p ∧ j = q) ∨ (i = q ∧ j = p)
  · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr rfl
    · exact Or.inr (Finset.pair_comm _ _)
  · exact Or.inl (fiveVertex_edge_mem_left hm i j ⟨fun h ↦ hij (Or.inl h), fun h ↦ hij (Or.inr h)⟩)

/-- Any group-valued edge assignment on `{x, y, z}` satisfying the self-loop, reversal, and
ordered triangle identities satisfies `val a d = val a b * val b d` for all `a, b, d ∈ {x, y, z}`,
including degenerate triples. -/
theorem flat_on_three_vertices {ι : Type*} [DecidableEq ι] {G : Type v} [Group G]
    (val : ι → ι → G) (x y z : ι)
    (hxx : val x x = 1) (hyy : val y y = 1) (hzz : val z z = 1)
    (hyx : val y x = (val x y)⁻¹) (hzy : val z y = (val y z)⁻¹) (hzx : val z x = (val x z)⁻¹)
    (hxyz : val x z = val x y * val y z)
    {a b d : ι} (ha : a ∈ ({x, y, z} : Finset ι)) (hb : b ∈ ({x, y, z} : Finset ι))
    (hd : d ∈ ({x, y, z} : Finset ι)) :
    val a d = val a b * val b d := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hd
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl <;>
      simp only [hxx, hyy, hzz, hyx, hzy, hzx, hxyz] <;> group

private lemma sdiff_poles_nonempty (p q : Fin 5) :
    (Finset.univ \ ({p, q} : Finset (Fin 5))).Nonempty := by
  rw [← Finset.card_pos]
  have hle : ({p, q} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
  have hcard := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 5)) {p, q}
  have hinter : (Finset.univ ∩ ({p, q} : Finset (Fin 5))).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans hle
  have huniv : (Finset.univ : Finset (Fin 5)).card = 5 := Finset.card_fin 5
  omega

/-- Canonical equator vertex index in `Fin 5 \ {p, q}` for a Pachner 2-3 move. -/
def pachner23EquatorVertex (p q : Fin 5) : Fin 5 :=
  (Finset.univ \ ({p, q} : Finset (Fin 5))).min' (sdiff_poles_nonempty p q)

/-- The canonical equator vertex `pachner23EquatorVertex p q` avoids both poles `p` and `q`. -/
lemma pachner23EquatorVertex_notMem (p q : Fin 5) :
    pachner23EquatorVertex p q ∉ ({p, q} : Finset (Fin 5)) :=
  (Finset.mem_sdiff.mp (Finset.min'_mem _ (sdiff_poles_nonempty p q))).2

private lemma exists_equator_avoiding_pair (p q a b : Fin 5) :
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

/-- Restrict a flat $G$-coloring along a Pachner 2-3 move from `K₂` to `K₁`. -/
def pachner23Restrict {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    (φ : FlatColoring K₂ G) : FlatColoring K₁ G where
  toFun e := φ.eval ((hm.edges_iff e.1.1 e.1.2).mpr (Or.inl e.2))
  isFlat := by
    rw [isFlatEdgeColoring_def]
    refine ⟨fun {a} {b} {d} hab hbd had habd ↦ ?_, fun hab hba ↦ φ.eval_symm _ _⟩
    rcases hm.tri_left a b d habd with hK₂ | heq
    · exact φ.eval_triangle _ _ _ hK₂
    · have hmem : ∀ x ∈ ({a, b, d} : Finset ι),
          ∃ i : Fin 5, i ∉ ({p, q} : Finset (Fin 5)) ∧ x = v i := fun x hx ↦ by
        rw [heq] at hx
        obtain ⟨i, hi, hvi⟩ := Finset.mem_image.mp hx
        exact ⟨i, (Finset.mem_sdiff.mp hi).2, hvi.symm⟩
      obtain ⟨ia, hia, rfl⟩ := hmem a (by simp)
      obtain ⟨ib, hib, rfl⟩ := hmem b (by simp)
      obtain ⟨id_, hid, rfl⟩ := hmem d (by simp)
      have hpa : p ≠ ia := fun h ↦ hia (h ▸ by simp)
      have hpb : p ≠ ib := fun h ↦ hib (h ▸ by simp)
      have hpd : p ≠ id_ := fun h ↦ hid (h ▸ by simp)
      obtain ⟨k₁, hk₁, hia1, hib1⟩ := exists_equator_avoiding_pair p q ia ib
      obtain ⟨k₂, hk₂, hib2, hid2⟩ := exists_equator_avoiding_pair p q ib id_
      obtain ⟨k₃, hk₃, hia3, hid3⟩ := exists_equator_avoiding_pair p q ia id_
      have hp1 : p ≠ k₁ := fun h ↦ hk₁ (h ▸ by simp)
      have hp2 : p ≠ k₂ := fun h ↦ hk₂ (h ▸ by simp)
      have hp3 : p ≠ k₃ := fun h ↦ hk₃ (h ▸ by simp)
      have tpab := φ.eval_triangle (fiveVertex_edge_mem_right hm p ia)
        (fiveVertex_edge_mem_right hm ia ib) (fiveVertex_edge_mem_right hm p ib)
        (fiveVertex_tri_mem_right hm k₁ hk₁ ⟨hp1, hia1, hib1⟩)
      have tpbd := φ.eval_triangle (fiveVertex_edge_mem_right hm p ib)
        (fiveVertex_edge_mem_right hm ib id_) (fiveVertex_edge_mem_right hm p id_)
        (fiveVertex_tri_mem_right hm k₂ hk₂ ⟨hp2, hib2, hid2⟩)
      have tpad := φ.eval_triangle (fiveVertex_edge_mem_right hm p ia)
        (fiveVertex_edge_mem_right hm ia id_) (fiveVertex_edge_mem_right hm p id_)
        (fiveVertex_tri_mem_right hm k₃ hk₃ ⟨hp3, hia3, hid3⟩)
      have hmul : φ.eval (fiveVertex_edge_mem_right hm p ia) *
            φ.eval (fiveVertex_edge_mem_right hm ia id_) =
          φ.eval (fiveVertex_edge_mem_right hm p ia) *
            (φ.eval (fiveVertex_edge_mem_right hm ia ib) *
              φ.eval (fiveVertex_edge_mem_right hm ib id_)) := by
        rw [← mul_assoc, ← tpab, ← tpbd, ← tpad]
      exact (mul_left_cancel hmul).trans rfl

/-- Evaluation of `pachner23Restrict` on any oriented edge of `K₁`. -/
@[simp]
theorem pachner23Restrict_eval {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    (φ : FlatColoring K₂ G) {a b : ι} (hab : ({a, b} : Finset ι) ∈ K₁) :
    (pachner23Restrict hm φ).eval hab = φ.eval ((hm.edges_iff a b).mpr (Or.inl hab)) := by
  calc (pachner23Restrict hm φ).eval hab
      = φ.eval ((hm.edges_iff a b).mpr (Or.inl hab)) := by rw [FlatColoring.eval_def]; rfl

/-- An equator vertex `r ∉ {p, q}` is joined by edges in `K₁` to both poles `p` and `q`. -/
lemma equator_edge_mem_left {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    {r : Fin 5} (hr : r ∉ ({p, q} : Finset (Fin 5))) :
    ({v p, v r} : Finset ι) ∈ K₁ ∧ ({v r, v q} : Finset ι) ∈ K₁ := by
  have hrp : r ≠ p := fun h ↦ hr (by simp [h])
  have hrq : r ≠ q := fun h ↦ hr (by simp [h])
  exact ⟨fiveVertex_edge_mem_left hm p r ⟨fun h ↦ hrq h.2, fun h ↦ hrp h.2⟩,
    fiveVertex_edge_mem_left hm r q ⟨fun h ↦ hrp h.1, fun h ↦ hrq h.1⟩⟩

private noncomputable def pachner23ExtendFun {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    (φ : FlatColoring K₁ G) (x y : ι) : G := by
  classical
  exact if h₁ : ({x, y} : Finset ι) ∈ K₁ then φ.eval h₁
    else if x = v p then
      φ.eval (equator_edge_mem_left hm (pachner23EquatorVertex_notMem p q)).1 *
        φ.eval (equator_edge_mem_left hm (pachner23EquatorVertex_notMem p q)).2
    else
      (φ.eval (equator_edge_mem_left hm (pachner23EquatorVertex_notMem p q)).1 *
        φ.eval (equator_edge_mem_left hm (pachner23EquatorVertex_notMem p q)).2)⁻¹

private lemma pachner23ExtendFun_of_mem {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    (φ : FlatColoring K₁ G) {x y : ι} (h : ({x, y} : Finset ι) ∈ K₁) :
    pachner23ExtendFun hm φ x y = φ.eval h := by
  classical
  dsimp only [pachner23ExtendFun]
  split_ifs
  rfl

private lemma pachner23ExtendFun_symm {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    (φ : FlatColoring K₁ G) {a b : ι} (hab : ({a, b} : Finset ι) ∈ K₂) :
    pachner23ExtendFun hm φ b a = (pachner23ExtendFun hm φ a b)⁻¹ := by
  by_cases h₁ : ({a, b} : Finset ι) ∈ K₁
  · have h₁' : ({b, a} : Finset ι) ∈ K₁ := by simpa [Finset.pair_comm] using h₁
    rw [pachner23ExtendFun_of_mem hm φ h₁, pachner23ExtendFun_of_mem hm φ h₁']
    exact φ.eval_symm h₁ h₁'
  · have hvpq : v p ≠ v q := v.injective.ne hm.poles_ne
    have hnotpq : ({v p, v q} : Finset ι) ∉ K₁ := hm.edge_notMem_left
    have hnotqp : ({v q, v p} : Finset ι) ∉ K₁ := by simpa [Finset.pair_comm] using hnotpq
    have heq := ((hm.edges_iff a b).mp hab).resolve_left h₁
    have ha : a ∈ ({v p, v q} : Finset ι) := heq ▸ Finset.mem_insert_self _ _
    have hb : b ∈ ({v p, v q} : Finset ι) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd (show ({v p, v p} : Finset ι) ∈ K₁.faces from
        by simpa using K₁.singleton_mem (v p)) h₁
    · simp [pachner23ExtendFun, hnotpq, hnotqp, hvpq.symm]
    · simp [pachner23ExtendFun, hnotpq, hnotqp, hvpq.symm]
    · exact absurd (show ({v q, v q} : Finset ι) ∈ K₁.faces from
        by simpa using K₁.singleton_mem (v q)) h₁

/-- Extend a flat $G$-coloring on `K₁` across a Pachner 2-3 move to `K₂` by setting
$\phi_2(v_p, v_q) = \phi_1(v_p, v_r)\phi_1(v_r, v_q)$ for the canonical equator vertex
`r = pachner23EquatorVertex p q`. -/
noncomputable def pachner23Extend {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    (φ : FlatColoring K₁ G) : FlatColoring K₂ G where
  toFun e := pachner23ExtendFun hm φ e.1.1 e.1.2
  isFlat := by
    rw [isFlatEdgeColoring_def]
    refine ⟨fun {a} {b} {d} hab hbd had habd ↦ ?_,
      fun {a} {b} hab _ ↦ pachner23ExtendFun_symm hm φ hab⟩
    have hself : ∀ k : Fin 5, pachner23ExtendFun hm φ (v k) (v k) = 1 := fun k ↦ by
      rw [pachner23ExtendFun_of_mem hm φ (fiveVertex_edge_mem_left hm k k
        ⟨fun h ↦ hm.poles_ne (h.1.symm.trans h.2),
         fun h ↦ hm.poles_ne (h.2.symm.trans h.1)⟩), φ.eval_self]
    have hsymm : ∀ i j : Fin 5,
        pachner23ExtendFun hm φ (v j) (v i) = (pachner23ExtendFun hm φ (v i) (v j))⁻¹ :=
      fun i j ↦ pachner23ExtendFun_symm hm φ (fiveVertex_edge_mem_right hm i j)
    let r₀ := pachner23EquatorVertex p q
    have hr₀_notMem := pachner23EquatorVertex_notMem p q
    have hr₀_edges := equator_edge_mem_left hm hr₀_notMem
    have hval_pq : pachner23ExtendFun hm φ (v p) (v q) =
        φ.eval hr₀_edges.1 * φ.eval hr₀_edges.2 := by
      simp [pachner23ExtendFun, hm.edge_notMem_left]
    have hflat_pqr : ∀ r : Fin 5, r ∉ ({p, q} : Finset (Fin 5)) →
        ({a, b, d} : Finset ι) ⊆ {v p, v r, v q} →
        pachner23ExtendFun hm φ a d =
          pachner23ExtendFun hm φ a b * pachner23ExtendFun hm φ b d := by
      intro r hr hsub
      have hrp : r ≠ p := fun h ↦ hr (by simp [h])
      have hrq : r ≠ q := fun h ↦ hr (by simp [h])
      have hr₀p : r₀ ≠ p := fun h ↦ hr₀_notMem (by simp [r₀, h])
      have hr₀q : r₀ ≠ q := fun h ↦ hr₀_notMem (by simp [r₀, h])
      have hr_edges := equator_edge_mem_left hm hr
      have hrr₀ : ({v r₀, v r} : Finset ι) ∈ K₁ :=
        fiveVertex_edge_mem_left hm r₀ r ⟨fun h ↦ hrq h.2, fun h ↦ hr₀q h.1⟩
      have hpr₀r : ({v p, v r₀, v r} : Finset ι) ∈ K₁ :=
        fiveVertex_tri_mem_left hm q (by simp) ⟨hm.poles_ne, hr₀q, hrq⟩
      have hr₀rq : ({v r₀, v r, v q} : Finset ι) ∈ K₁ :=
        fiveVertex_tri_mem_left hm p (by simp) ⟨hr₀p, hrp, hm.poles_ne.symm⟩
      have h1 := φ.eval_triangle hr₀_edges.1 hrr₀ hr_edges.1 hpr₀r
      have h2 := φ.eval_triangle hrr₀ hr_edges.2 hr₀_edges.2 hr₀rq
      have hpq_eq : pachner23ExtendFun hm φ (v p) (v q) =
          pachner23ExtendFun hm φ (v p) (v r) * pachner23ExtendFun hm φ (v r) (v q) := by
        rw [hval_pq, pachner23ExtendFun_of_mem hm φ hr_edges.1,
          pachner23ExtendFun_of_mem hm φ hr_edges.2, h1, h2, mul_assoc]
      exact flat_on_three_vertices (pachner23ExtendFun hm φ) (v p) (v r) (v q)
        (hself p) (hself r) (hself q) (hsymm p r) (hsymm r q) (hsymm p q) hpq_eq
        (hsub (Finset.mem_insert_self _ _))
        (hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        (hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    rcases hm.tri_right a b d habd with hK₁ | hpq | ⟨r, hr, hset⟩
    · have sub_mem : ∀ {x y : ι}, x ∈ ({a, b, d} : Finset ι) → y ∈ ({a, b, d} : Finset ι) →
          ({x, y} : Finset ι) ∈ K₁ := fun hx hy ↦
        K₁.isRelLowerSet_faces.mem_of_le hK₁
          (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hw ⊢
              rcases hw with rfl | rfl <;> assumption)
          (Finset.insert_nonempty _ _)
      have hab₁ := sub_mem (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hbd₁ := sub_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have had₁ := sub_mem (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rw [pachner23ExtendFun_of_mem hm φ had₁, pachner23ExtendFun_of_mem hm φ hab₁,
        pachner23ExtendFun_of_mem hm φ hbd₁]
      exact φ.eval_triangle hab₁ hbd₁ had₁ hK₁
    · exact hflat_pqr r₀ hr₀_notMem (by rw [hpq]; intro w hw; simp at hw ⊢; tauto)
    · exact hflat_pqr r hr (by rw [hset]; intro w hw; simp at hw ⊢; tauto)

/-- Definitional evaluation of `pachner23Extend` on an oriented edge of `K₂`. -/
theorem pachner23Extend_eval {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    (φ : FlatColoring K₁ G) {a b : ι} (hab : ({a, b} : Finset ι) ∈ K₂) :
    (pachner23Extend hm φ).eval hab = by
      classical
      exact if h₁ : ({a, b} : Finset ι) ∈ K₁ then φ.eval h₁
        else if a = v p then
          φ.eval (equator_edge_mem_left hm (pachner23EquatorVertex_notMem p q)).1 *
            φ.eval (equator_edge_mem_left hm (pachner23EquatorVertex_notMem p q)).2
        else
          (φ.eval (equator_edge_mem_left hm (pachner23EquatorVertex_notMem p q)).1 *
            φ.eval (equator_edge_mem_left hm (pachner23EquatorVertex_notMem p q)).2)⁻¹ := by
  calc (pachner23Extend hm φ).eval hab
      = _ := by rw [FlatColoring.eval_def]; rfl

/-- Evaluation of `pachner23Extend` on an edge already present in `K₁`. -/
theorem pachner23Extend_eval_of_mem {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    (φ : FlatColoring K₁ G) {a b : ι}
    (h₁ : ({a, b} : Finset ι) ∈ K₁) (h₂ : ({a, b} : Finset ι) ∈ K₂) :
    (pachner23Extend hm φ).eval h₂ = φ.eval h₁ := by
  rw [pachner23Extend_eval hm]; split_ifs; rfl

/-- Evaluation of `pachner23Extend` on the new oriented interior edge `(v p, v q)`. -/
@[simp]
theorem pachner23Extend_eval_poles {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    (φ : FlatColoring K₁ G) (hpq : ({v p, v q} : Finset ι) ∈ K₂) :
    (pachner23Extend hm φ).eval hpq =
      φ.eval (equator_edge_mem_left hm (pachner23EquatorVertex_notMem p q)).1 *
        φ.eval (equator_edge_mem_left hm (pachner23EquatorVertex_notMem p q)).2 := by
  rw [pachner23Extend_eval]
  simp [hm.edge_notMem_left]

/-- Evaluation of `pachner23Extend` on the reversed new oriented interior edge `(v q, v p)`. -/
@[simp]
theorem pachner23Extend_eval_poles_symm {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    (φ : FlatColoring K₁ G) (hqp : ({v q, v p} : Finset ι) ∈ K₂) :
    (pachner23Extend hm φ).eval hqp =
      (φ.eval (equator_edge_mem_left hm (pachner23EquatorVertex_notMem p q)).1 *
        φ.eval (equator_edge_mem_left hm (pachner23EquatorVertex_notMem p q)).2)⁻¹ := by
  have hvpq : v p ≠ v q := v.injective.ne hm.poles_ne
  have hnotqp : ({v q, v p} : Finset ι) ∉ K₁ := by
    simpa [Finset.pair_comm] using hm.edge_notMem_left
  rw [pachner23Extend_eval]
  simp [hnotqp, hvpq.symm]

/-- Evaluation of `pachner23Extend` on the new oriented interior edge `(v 0, v 2)` when
`(p, q) = (0, 2)`. -/
theorem pachner23Extend_eval_zero_two {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v 0 2 ε)
    (φ : FlatColoring K₁ G) (h02 : ({v 0, v 2} : Finset ι) ∈ K₂) :
    (pachner23Extend hm φ).eval h02 =
      φ.eval (fiveVertex_edge_mem_left hm 0 1 (by decide)) *
        φ.eval (fiveVertex_edge_mem_left hm 1 2 (by decide)) :=
  pachner23Extend_eval_poles hm φ h02

/-- Evaluation of `pachner23Extend` on the reversed new oriented interior edge `(v 2, v 0)` when
`(p, q) = (0, 2)`. -/
theorem pachner23Extend_eval_two_zero {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v 0 2 ε)
    (φ : FlatColoring K₁ G) (h20 : ({v 2, v 0} : Finset ι) ∈ K₂) :
    (pachner23Extend hm φ).eval h20 =
      (φ.eval (fiveVertex_edge_mem_left hm 0 1 (by decide)) *
        φ.eval (fiveVertex_edge_mem_left hm 1 2 (by decide)))⁻¹ :=
  pachner23Extend_eval_poles_symm hm φ h20

/-- Canonical bijection between flat $G$-colorings of `K₁` and `K₂` across a Pachner 2-3 move. -/
noncomputable def pachner23FlatColoringEquiv {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε) :
    FlatColoring K₁ G ≃ FlatColoring K₂ G where
  toFun := pachner23Extend hm
  invFun := pachner23Restrict hm
  left_inv φ := by
    ext a b hab
    rw [pachner23Restrict_eval, pachner23Extend_eval_of_mem hm φ hab]
  right_inv φ := by
    ext a b hab
    by_cases h₁ : ({a, b} : Finset ι) ∈ K₁
    · rw [pachner23Extend_eval_of_mem hm _ h₁ hab, pachner23Restrict_eval]
    · have heq := ((hm.edges_iff a b).mp hab).resolve_left h₁
      have ha : a ∈ ({v p, v q} : Finset ι) := heq ▸ Finset.mem_insert_self _ _
      have hb : b ∈ ({v p, v q} : Finset ι) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      let r₀ := pachner23EquatorVertex p q
      have hr₀_notMem := pachner23EquatorVertex_notMem p q
      have hr₀_edges := equator_edge_mem_left hm hr₀_notMem
      obtain ⟨k, hk, hpk, hr₀k, hqk⟩ :
          ∃ k : Fin 5, k ∉ ({p, q} : Finset (Fin 5)) ∧ p ≠ k ∧ r₀ ≠ k ∧ q ≠ k := by
        obtain ⟨k, hk, hr₀k, _⟩ := exists_equator_avoiding_pair p q r₀ r₀
        have hpk : p ≠ k := fun h ↦ hk (h ▸ by simp)
        have hqk : q ≠ k := fun h ↦ hk (h ▸ by simp)
        exact ⟨k, hk, hpk, hr₀k, hqk⟩
      have htri : ({v p, v r₀, v q} : Finset ι) ∈ K₂ :=
        fiveVertex_tri_mem_right hm k hk ⟨hpk, hr₀k, hqk⟩
      have hpr₀ := (hm.edges_iff (v p) (v r₀)).mpr (Or.inl hr₀_edges.1)
      have hr₀q := (hm.edges_iff (v r₀) (v q)).mpr (Or.inl hr₀_edges.2)
      have hpq := (hm.edges_iff (v p) (v q)).mpr (Or.inr rfl)
      have htri_eq := φ.eval_triangle hpr₀ hr₀q hpq htri
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd (show ({v p, v p} : Finset ι) ∈ K₁.faces from
          by simpa using K₁.singleton_mem (v p)) h₁
      · rw [pachner23Extend_eval_poles, pachner23Restrict_eval, pachner23Restrict_eval, ← htri_eq]
      · have hqp := (hm.edges_iff (v q) (v p)).mpr (Or.inr (Finset.pair_comm _ _))
        rw [pachner23Extend_eval_poles_symm, pachner23Restrict_eval, pachner23Restrict_eval,
          ← htri_eq, ← φ.eval_symm hpq hqp]
      · exact absurd (show ({v q, v q} : Finset ι) ∈ K₁.faces from
          by simpa using K₁.singleton_mem (v q)) h₁

/-- Application of `pachner23FlatColoringEquiv` agrees with `pachner23Extend`. -/
@[simp]
theorem pachner23FlatColoringEquiv_apply {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    (φ : FlatColoring K₁ G) :
    pachner23FlatColoringEquiv hm φ = pachner23Extend hm φ := by rfl

/-- Inverse application of `pachner23FlatColoringEquiv` agrees with `pachner23Restrict`. -/
@[simp]
theorem pachner23FlatColoringEquiv_symm_apply {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {p q : Fin 5} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v p q ε)
    (φ : FlatColoring K₂ G) :
    (pachner23FlatColoringEquiv hm).symm φ = pachner23Restrict hm φ := by rfl

end Pachner23Coloring

end Papers.arxiv_2309_01735
