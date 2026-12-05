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
canonical bijection between flat $G$-colorings on the two sides (Section 3,
`\label{fig:Pachner}` of Vassily Olegovich Manturov, *"The Dijkgraaf-Witten invariant is a partial
case of the photography method"*, `arXiv:2309.01735`).

## Main declarations

- `Papers.arxiv_2309_01735.fourSimplexTopCell`, `Papers.arxiv_2309_01735.fiveVertexFaceSet`:
  the 4-simplex on five ordered vertices `v : Fin 5 ↪o ι` and its five tetrahedral faces.
- `Papers.arxiv_2309_01735.IsPachner23Move`:
  the 3-dimensional Pachner 2-3 move replacing $\{0134, 1234\}$ with $\{0123, 0124, 0234\}$.
- `Papers.arxiv_2309_01735.pachner23Restrict`, `Papers.arxiv_2309_01735.pachner23Extend`,
  `Papers.arxiv_2309_01735.pachner23FlatColoringEquiv`:
  restriction, extension, and canonical bijection between flat $G$-colorings across the move.

## Source correspondence

- `\label{sec:main}`, `\label{fig:Pachner}`
  (`DW-photography-3.tex`, lines 569--616).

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
increasing vertices `v 0 < ... < v 4`: `K₁` has `0134` (`k = 2`) and `1234` (`k = 0`) with sign `ε`,
`K₂` replaces them with `0123`, `0124`, `0234` with signs `(-1)^(k + 1) * ε`, exterior 3-cells
and coefficients agree, and `K₂` adjoins `{v 0, v 2}` and triangles `{v 0, v 1, v 2}`,
`{v 0, v 2, v 3}`, `{v 0, v 2, v 4}` while removing `{v 1, v 3, v 4}`. -/
structure IsPachner23Move {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (K₁ : AbstractSimplicialComplex ι) (c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3)
    (K₂ : AbstractSimplicialComplex ι) (c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3)
    (v : Fin 5 ↪o ι) (ε : ℤ) : Prop where
  /-- Valid orientation sign `ε ∈ {1, -1}`. -/
  eps_sq : ε ^ 2 = 1
  /-- The new interior edge `{v 0, v 2}` is absent from `K₁`. -/
  edge02_notMem_left : ({v 0, v 2} : Finset ι) ∉ K₁
  /-- Left-hand 3-cells belong to `K₁`. -/
  left_mem : ∀ k ∈ ({0, 2} : Finset (Fin 5)), fiveVertexFaceSet v k ∈ K₁
  /-- Right-hand 3-cells belong to `K₂`. -/
  right_mem : ∀ k ∈ ({1, 3, 4} : Finset (Fin 5)), fiveVertexFaceSet v k ∈ K₂
  /-- Exact 3-cell decomposition of `K₁` vs `K₂`. -/
  cells_iff : ∀ σ : Finset ι, σ.card = 4 →
    (σ ∈ K₁ ∧ σ ∉ ({fiveVertexFaceSet v 0, fiveVertexFaceSet v 2} : Finset (Finset ι)) ↔
      σ ∈ K₂ ∧
        σ ∉ ({fiveVertexFaceSet v 1, fiveVertexFaceSet v 3, fiveVertexFaceSet v 4} :
          Finset (Finset ι)))
  /-- Orientation coefficients agree on all shared exterior 3-cells. -/
  chain_ext : ∀ (σ₁ : RealizationCell K₁ 3) (σ₂ : RealizationCell K₂ 3),
    σ₁.1.1 = σ₂.1.1 →
    σ₁.1.1 ∉ ({fiveVertexFaceSet v 0, fiveVertexFaceSet v 2} : Finset (Finset ι)) →
    c₁ σ₁ = c₂ σ₂
  /-- Left-hand orientation coefficients are `ε`. -/
  chain_left : ∀ (σ : RealizationCell K₁ 3) (k : Fin 5),
    k ∈ ({0, 2} : Finset (Fin 5)) → σ.1.1 = fiveVertexFaceSet v k → c₁ σ = ε
  /-- Right-hand orientation coefficients are `(-1)^(k + 1) * ε`. -/
  chain_right : ∀ (σ : RealizationCell K₂ 3) (k : Fin 5),
    k ∈ ({1, 3, 4} : Finset (Fin 5)) → σ.1.1 = fiveVertexFaceSet v k →
      c₂ σ = (-1 : ℤ) ^ ((k : ℕ) + 1) * ε
  /-- `K₁` is a subcomplex of `K₂` on 1-simplices, and `K₂` adds only `{v 0, v 2}`. -/
  edges_iff : ∀ a b : ι,
    ({a, b} : Finset ι) ∈ K₂ ↔ ({a, b} : Finset ι) ∈ K₁ ∨ ({a, b} : Finset ι) = {v 0, v 2}
  /-- `K₁` triples are `K₂` triples together with `{v 1, v 3, v 4}`. -/
  tri_left : ∀ a b d : ι,
    ({a, b, d} : Finset ι) ∈ K₁ →
      ({a, b, d} : Finset ι) ∈ K₂ ∨ ({a, b, d} : Finset ι) = {v 1, v 3, v 4}
  /-- `K₂` triples are `K₁` triples together with `{v 0, v 2}` (from degenerate triples) and
  `{v 0, v 1, v 2}`, `{v 0, v 2, v 3}`, `{v 0, v 2, v 4}`. -/
  tri_right : ∀ a b d : ι,
    ({a, b, d} : Finset ι) ∈ K₂ →
      ({a, b, d} : Finset ι) ∈ K₁ ∨
        ({a, b, d} : Finset ι) = {v 0, v 2} ∨
        ({a, b, d} : Finset ι) = {v 0, v 1, v 2} ∨
        ({a, b, d} : Finset ι) = {v 0, v 2, v 3} ∨
        ({a, b, d} : Finset ι) = {v 0, v 2, v 4}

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

/-- Every pair of vertices in `{v 0, ..., v 4}` other than `{v 0, v 2}` spans a face of `K₁`. -/
theorem fiveVertex_edge_mem_left {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (i j : Fin 5) (hij : ¬ (i = 0 ∧ j = 2) ∧ ¬ (i = 2 ∧ j = 0)) :
    ({v i, v j} : Finset ι) ∈ K₁ := by
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact absurd ⟨rfl, rfl⟩ hij.1
    | exact absurd ⟨rfl, rfl⟩ hij.2
    | exact K₁.isRelLowerSet_faces.mem_of_le (hm.left_mem 0 (by decide))
        (edge_mem_fiveVertexFaceSet v 0 (by decide) (by decide)) (Finset.insert_nonempty _ _)
    | exact K₁.isRelLowerSet_faces.mem_of_le (hm.left_mem 2 (by decide))
        (edge_mem_fiveVertexFaceSet v 2 (by decide) (by decide)) (Finset.insert_nonempty _ _)

private lemma fiveVertex_tri_mem_left {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (k : Fin 5) (hk : k ∈ ({0, 2} : Finset (Fin 5)))
    {a b d : Fin 5} (hnot : a ≠ k ∧ b ≠ k ∧ d ≠ k) :
    ({v a, v b, v d} : Finset ι) ∈ K₁ :=
  K₁.isRelLowerSet_faces.mem_of_le (hm.left_mem k hk)
    (tri_mem_fiveVertexFaceSet v hnot.1 hnot.2.1 hnot.2.2) (Finset.insert_nonempty _ _)

/-- Any triple avoiding `v k` for `k ∈ {1, 3, 4}` among `{v 0, ..., v 4}` is a face of `K₂`. -/
theorem fiveVertex_tri_mem_right {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (k : Fin 5) (hk : k ∈ ({1, 3, 4} : Finset (Fin 5)))
    {a b d : Fin 5} (hnot : a ≠ k ∧ b ≠ k ∧ d ≠ k) :
    ({v a, v b, v d} : Finset ι) ∈ K₂ :=
  K₂.isRelLowerSet_faces.mem_of_le (hm.right_mem k hk)
    (tri_mem_fiveVertexFaceSet v hnot.1 hnot.2.1 hnot.2.2) (Finset.insert_nonempty _ _)

/-- Every pair of vertices in `{v 0, ..., v 4}` spans a face of `K₂`. -/
theorem fiveVertex_edge_mem_right {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (i j : Fin 5) : ({v i, v j} : Finset ι) ∈ K₂ := by
  rw [hm.edges_iff]
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact Or.inr rfl
    | exact Or.inr (Finset.pair_comm _ _)
    | exact Or.inl (fiveVertex_edge_mem_left hm _ _ (by decide))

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

/-- Restrict a flat $G$-coloring along a Pachner 2-3 move from `K₂` to `K₁`. -/
def pachner23Restrict {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₂ G) : FlatColoring K₁ G where
  toFun e := φ.eval ((hm.edges_iff e.1.1 e.1.2).mpr (Or.inl e.2))
  isFlat := by
    rw [isFlatEdgeColoring_def]
    refine ⟨fun {a} {b} {d} hab hbd had habd ↦ ?_, fun hab hba ↦ φ.eval_symm _ _⟩
    rcases hm.tri_left a b d habd with hK₂ | h134
    · exact φ.eval_triangle _ _ _ hK₂
    · classical
      let val : ι → ι → G := fun p q ↦ if h : ({p, q} : Finset ι) ∈ K₂ then φ.eval h else 1
      have hval : ∀ {p q : ι} (hpq : ({p, q} : Finset ι) ∈ K₂), val p q = φ.eval hpq :=
        fun hpq ↦ by dsimp only [val]; split_ifs; rfl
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
      have hflat := flat_on_three_vertices val (v 1) (v 3) (v 4)
        (by rw [hval (fiveVertex_edge_mem_right hm 1 1), φ.eval_self])
        (by rw [hval (fiveVertex_edge_mem_right hm 3 3), φ.eval_self])
        (by rw [hval (fiveVertex_edge_mem_right hm 4 4), φ.eval_self])
        (by rw [hval (fiveVertex_edge_mem_right hm 3 1), hval (fiveVertex_edge_mem_right hm 1 3),
          φ.eval_symm])
        (by rw [hval (fiveVertex_edge_mem_right hm 4 3), hval (fiveVertex_edge_mem_right hm 3 4),
          φ.eval_symm])
        (by rw [hval (fiveVertex_edge_mem_right hm 4 1), hval (fiveVertex_edge_mem_right hm 1 4),
          φ.eval_symm])
        (by rw [hval (fiveVertex_edge_mem_right hm 1 4), hval (fiveVertex_edge_mem_right hm 1 3),
          hval (fiveVertex_edge_mem_right hm 3 4)]; exact h134_rel)
        (h134 ▸ Finset.mem_insert_self _ _)
        (h134 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (h134 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      dsimp only
      rwa [← hval ((hm.edges_iff a d).mpr (Or.inl had)),
        ← hval ((hm.edges_iff a b).mpr (Or.inl hab)),
        ← hval ((hm.edges_iff b d).mpr (Or.inl hbd))]

/-- Evaluation of `pachner23Restrict` on any oriented edge of `K₁`. -/
@[simp]
theorem pachner23Restrict_eval {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₂ G) {a b : ι} (hab : ({a, b} : Finset ι) ∈ K₁) :
    (pachner23Restrict hm φ).eval hab = φ.eval ((hm.edges_iff a b).mpr (Or.inl hab)) := by
  rw [FlatColoring.eval_def]
  rfl

private noncomputable def pachner23ExtendFun {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₁ G) (x y : ι) : G := by
  classical
  exact if h₁ : ({x, y} : Finset ι) ∈ K₁ then φ.eval h₁
    else if x = v 0 then
      φ.eval (fiveVertex_edge_mem_left hm 0 1 (by decide)) *
        φ.eval (fiveVertex_edge_mem_left hm 1 2 (by decide))
    else
      (φ.eval (fiveVertex_edge_mem_left hm 0 1 (by decide)) *
        φ.eval (fiveVertex_edge_mem_left hm 1 2 (by decide)))⁻¹

private lemma pachner23ExtendFun_of_mem {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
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
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₁ G) {a b : ι} (hab : ({a, b} : Finset ι) ∈ K₂) :
    pachner23ExtendFun hm φ b a = (pachner23ExtendFun hm φ a b)⁻¹ := by
  by_cases h₁ : ({a, b} : Finset ι) ∈ K₁
  · have h₁' : ({b, a} : Finset ι) ∈ K₁ := by simpa [Finset.pair_comm] using h₁
    rw [pachner23ExtendFun_of_mem hm φ h₁, pachner23ExtendFun_of_mem hm φ h₁']
    exact φ.eval_symm h₁ h₁'
  · have hv02 : v 0 ≠ v 2 := v.injective.ne (by decide)
    have hnot02 : ({v 0, v 2} : Finset ι) ∉ K₁ := hm.edge02_notMem_left
    have hnot20 : ({v 2, v 0} : Finset ι) ∉ K₁ := by simpa [Finset.pair_comm] using hnot02
    have heq := ((hm.edges_iff a b).mp hab).resolve_left h₁
    have ha : a ∈ ({v 0, v 2} : Finset ι) := heq ▸ Finset.mem_insert_self _ _
    have hb : b ∈ ({v 0, v 2} : Finset ι) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd (show ({v 0, v 0} : Finset ι) ∈ K₁.faces from
        by simpa using K₁.singleton_mem (v 0)) h₁
    · simp [pachner23ExtendFun, hnot02, hnot20, hv02.symm]
    · simp [pachner23ExtendFun, hnot02, hnot20, hv02.symm]
    · exact absurd (show ({v 2, v 2} : Finset ι) ∈ K₁.faces from
        by simpa using K₁.singleton_mem (v 2)) h₁

/-- Extend a flat $G$-coloring on `K₁` across a Pachner 2-3 move to `K₂` by setting
$\phi_2(v_0, v_2) = \phi_1(v_0, v_1)\phi_1(v_1, v_2)$. -/
noncomputable def pachner23Extend {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₁ G) : FlatColoring K₂ G where
  toFun e := pachner23ExtendFun hm φ e.1.1 e.1.2
  isFlat := by
    rw [isFlatEdgeColoring_def]
    refine ⟨fun {a} {b} {d} hab hbd had habd ↦ ?_,
      fun {a} {b} hab _ ↦ pachner23ExtendFun_symm hm φ hab⟩
    have hself : ∀ k : Fin 5, pachner23ExtendFun hm φ (v k) (v k) = 1 := fun k ↦ by
      rw [pachner23ExtendFun_of_mem hm φ (fiveVertex_edge_mem_left hm k k
        (by fin_cases k <;> decide)), φ.eval_self]
    have hsymm : ∀ i j : Fin 5,
        pachner23ExtendFun hm φ (v j) (v i) = (pachner23ExtendFun hm φ (v i) (v j))⁻¹ :=
      fun i j ↦ pachner23ExtendFun_symm hm φ (fiveVertex_edge_mem_right hm i j)
    have hval_02 : pachner23ExtendFun hm φ (v 0) (v 2) =
        φ.eval (fiveVertex_edge_mem_left hm 0 1 (by decide)) *
          φ.eval (fiveVertex_edge_mem_left hm 1 2 (by decide)) := by
      simp [pachner23ExtendFun, hm.edge02_notMem_left]
    have hflat012 : ({a, b, d} : Finset ι) ⊆ {v 0, v 1, v 2} →
        pachner23ExtendFun hm φ a d =
          pachner23ExtendFun hm φ a b * pachner23ExtendFun hm φ b d := fun hsub ↦
      flat_on_three_vertices (pachner23ExtendFun hm φ) (v 0) (v 1) (v 2)
        (hself 0) (hself 1) (hself 2) (hsymm 0 1) (hsymm 1 2) (hsymm 0 2)
        (by rw [hval_02, pachner23ExtendFun_of_mem hm φ (fiveVertex_edge_mem_left hm 0 1
          (by decide)), pachner23ExtendFun_of_mem hm φ (fiveVertex_edge_mem_left hm 1 2
          (by decide))])
        (hsub (Finset.mem_insert_self _ _))
        (hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        (hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    have hflat02k : ∀ k : Fin 5, k ≠ 0 → k ≠ 2 → ({a, b, d} : Finset ι) = {v 0, v 2, v k} →
        pachner23ExtendFun hm φ a d =
          pachner23ExtendFun hm φ a b * pachner23ExtendFun hm φ b d := by
      intro k hk0 hk2 hkset
      have hk0' : ¬ ((0 : Fin 5) = 0 ∧ k = 2) ∧ ¬ ((0 : Fin 5) = 2 ∧ k = 0) := by simp [hk2]
      have hk1' : ¬ ((1 : Fin 5) = 0 ∧ k = 2) ∧ ¬ ((1 : Fin 5) = 2 ∧ k = 0) := by
        fin_cases k <;> decide
      have hk2' : ¬ ((2 : Fin 5) = 0 ∧ k = 2) ∧ ¬ ((2 : Fin 5) = 2 ∧ k = 0) := by simp [hk0]
      have h01k := φ.eval_triangle (fiveVertex_edge_mem_left hm 0 1 (by decide))
        (fiveVertex_edge_mem_left hm 1 k hk1') (fiveVertex_edge_mem_left hm 0 k hk0')
        (fiveVertex_tri_mem_left hm 2 (by decide) ⟨by decide, by decide, hk2⟩)
      have h12k := φ.eval_triangle (fiveVertex_edge_mem_left hm 1 2 (by decide))
        (fiveVertex_edge_mem_left hm 2 k hk2') (fiveVertex_edge_mem_left hm 1 k hk1')
        (fiveVertex_tri_mem_left hm 0 (by decide) ⟨by decide, by decide, hk0⟩)
      exact flat_on_three_vertices (pachner23ExtendFun hm φ) (v 0) (v 2) (v k)
        (hself 0) (hself 2) (hself k) (hsymm 0 2) (hsymm 2 k) (hsymm 0 k)
        (by rw [hval_02, pachner23ExtendFun_of_mem hm φ (fiveVertex_edge_mem_left hm 0 k hk0'),
          pachner23ExtendFun_of_mem hm φ (fiveVertex_edge_mem_left hm 2 k hk2'),
          h01k, h12k, mul_assoc])
        (hkset ▸ Finset.mem_insert_self _ _)
        (hkset ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (hkset ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    rcases hm.tri_right a b d habd with hK₁ | h02 | h012 | h023 | h024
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
    · exact hflat012 (by rw [h02]; intro w hw; simp at hw ⊢; tauto)
    · exact hflat012 h012.subset
    · exact hflat02k 3 (by decide) (by decide) h023
    · exact hflat02k 4 (by decide) (by decide) h024

/-- Definitional evaluation of `pachner23Extend` on an oriented edge of `K₂`. -/
theorem pachner23Extend_eval {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₁ G) {a b : ι} (hab : ({a, b} : Finset ι) ∈ K₂) :
    (pachner23Extend hm φ).eval hab = by
      classical
      exact if h₁ : ({a, b} : Finset ι) ∈ K₁ then φ.eval h₁
        else if a = v 0 then
          φ.eval (fiveVertex_edge_mem_left hm 0 1 (by decide)) *
            φ.eval (fiveVertex_edge_mem_left hm 1 2 (by decide))
        else
          (φ.eval (fiveVertex_edge_mem_left hm 0 1 (by decide)) *
            φ.eval (fiveVertex_edge_mem_left hm 1 2 (by decide)))⁻¹ := by
  rw [FlatColoring.eval_def]
  rfl

/-- Evaluation of `pachner23Extend` on an edge already present in `K₁`. -/
theorem pachner23Extend_eval_of_mem {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₁ G) {a b : ι}
    (h₁ : ({a, b} : Finset ι) ∈ K₁) (h₂ : ({a, b} : Finset ι) ∈ K₂) :
    (pachner23Extend hm φ).eval h₂ = φ.eval h₁ := by
  rw [pachner23Extend_eval]; split_ifs; rfl

/-- Evaluation of `pachner23Extend` on the new oriented interior edge `(v 0, v 2)`. -/
@[simp]
theorem pachner23Extend_eval_zero_two {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₁ G) (h02 : ({v 0, v 2} : Finset ι) ∈ K₂) :
    (pachner23Extend hm φ).eval h02 =
      φ.eval (fiveVertex_edge_mem_left hm 0 1 (by decide)) *
        φ.eval (fiveVertex_edge_mem_left hm 1 2 (by decide)) := by
  rw [pachner23Extend_eval]
  simp [hm.edge02_notMem_left]

/-- Evaluation of `pachner23Extend` on the reversed new oriented interior edge `(v 2, v 0)`. -/
@[simp]
theorem pachner23Extend_eval_two_zero {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₁ G) (h20 : ({v 2, v 0} : Finset ι) ∈ K₂) :
    (pachner23Extend hm φ).eval h20 =
      (φ.eval (fiveVertex_edge_mem_left hm 0 1 (by decide)) *
        φ.eval (fiveVertex_edge_mem_left hm 1 2 (by decide)))⁻¹ := by
  have hv02 : v 0 ≠ v 2 := v.injective.ne (by decide)
  have hnot20 : ({v 2, v 0} : Finset ι) ∉ K₁ := by
    simpa [Finset.pair_comm] using hm.edge02_notMem_left
  rw [pachner23Extend_eval]
  simp [hnot20, hv02.symm]

/-- Canonical bijection between flat $G$-colorings of `K₁` and `K₂` across a Pachner 2-3 move. -/
noncomputable def pachner23FlatColoringEquiv {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε) :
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
      have ha : a ∈ ({v 0, v 2} : Finset ι) := heq ▸ Finset.mem_insert_self _ _
      have hb : b ∈ ({v 0, v 2} : Finset ι) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      have htri : ({v 0, v 1, v 2} : Finset ι) ∈ K₂ :=
        fiveVertex_tri_mem_right hm 3 (by decide) (by decide)
      have h01 := (hm.edges_iff (v 0) (v 1)).mpr
        (Or.inl (fiveVertex_edge_mem_left hm 0 1 (by decide)))
      have h12 := (hm.edges_iff (v 1) (v 2)).mpr
        (Or.inl (fiveVertex_edge_mem_left hm 1 2 (by decide)))
      have h02 := (hm.edges_iff (v 0) (v 2)).mpr (Or.inr rfl)
      have htri_eq := φ.eval_triangle h01 h12 h02 htri
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd (show ({v 0, v 0} : Finset ι) ∈ K₁.faces from
          by simpa using K₁.singleton_mem (v 0)) h₁
      · rw [pachner23Extend_eval_zero_two, pachner23Restrict_eval, pachner23Restrict_eval,
          ← htri_eq]
      · have h20 := (hm.edges_iff (v 2) (v 0)).mpr (Or.inr (Finset.pair_comm _ _))
        rw [pachner23Extend_eval_two_zero, pachner23Restrict_eval, pachner23Restrict_eval,
          ← htri_eq, ← φ.eval_symm h02 h20]
      · exact absurd (show ({v 2, v 2} : Finset ι) ∈ K₁.faces from
          by simpa using K₁.singleton_mem (v 2)) h₁

/-- Application of `pachner23FlatColoringEquiv` agrees with `pachner23Extend`. -/
@[simp]
theorem pachner23FlatColoringEquiv_apply {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₁ G) :
    pachner23FlatColoringEquiv hm φ = pachner23Extend hm φ := by rfl

/-- Inverse application of `pachner23FlatColoringEquiv` agrees with `pachner23Restrict`. -/
@[simp]
theorem pachner23FlatColoringEquiv_symm_apply {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex ι} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 5 ↪o ι} {ε : ℤ} (hm : IsPachner23Move K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₂ G) :
    (pachner23FlatColoringEquiv hm).symm φ = pachner23Restrict hm φ := by rfl

end Pachner23Coloring

end Papers.arxiv_2309_01735
