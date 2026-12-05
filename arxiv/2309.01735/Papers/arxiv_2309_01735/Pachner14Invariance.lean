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
3-dimensional Pachner 1-4 move—from Section 3 of
Vassily Olegovich Manturov, *"The Dijkgraaf-Witten invariant is a partial case of the photography
method"* (`arXiv:2309.01735`).

## Main declarations

- `Papers.arxiv_2309_01735.stellarOldSimplexSet`,
  `Papers.arxiv_2309_01735.stellarSubSimplexSet`:
  the unsubdivided `(m + 1)`-simplex and the `m + 2` stellar subsimplices obtained by starring
  from `⊤ : WithTop ι`.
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

## Source correspondence

- `\label{sec:main}`, `\label{fig:Pachner2}`
  (`DW-photography-3.tex`, lines 574--616):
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

/-- A stellar `(1, m + 2)` Pachner subdivision in dimension `n = m + 1 ≥ 2`: an `(m + 1)`-simplex
`v : Fin (m + 2) ↪o ι` in `K₁` (with orientation coefficient `ε`) is subdivided in `K₂` on
`WithTop ι` by starring from the new top vertex `⊤ : WithTop ι`, replacing `stellarOldSimplexSet v`
by the `m + 2` simplices `stellarSubSimplexSet v k` with boundary signs
`(-1 : ℤ) ^ ((k : ℕ) + m + 1) * ε`. -/
structure IsPachnerOneSuccMove {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {m : ℕ}
    (K₁ : AbstractSimplicialComplex ι) (c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1))
    (K₂ : AbstractSimplicialComplex (WithTop ι)) (c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ (m + 1))
    (v : Fin (m + 2) ↪o ι) (ε : ℤ) : Prop where
  /-- Dimension `m + 1 ≥ 2` (`m ≥ 1`), ensuring `{⊤, v i, v j}` is a face of a subsimplex. -/
  one_le_m : 1 ≤ m
  /-- Valid orientation sign `ε ∈ {1, -1}`. -/
  eps_sq : ε ^ 2 = 1
  /-- The subdivided `(m + 1)`-simplex belongs to `K₁`. -/
  old_mem : (Finset.univ.image v : Finset ι) ∈ K₁
  /-- The `m + 2` stellar subsimplices belong to `K₂`. -/
  sub_mem : ∀ k : Fin (m + 2), stellarSubSimplexSet v k ∈ K₂
  /-- Exact `(m + 1)`-cell correspondence between `K₁` (excluding the subdivided cell) and `K₂`
  (excluding the `m + 2` stellar subcells). -/
  cells_iff : ∀ σ : Finset (WithTop ι), σ.card = m + 2 →
    ((∃ σ₀ : Finset ι, σ₀ ∈ K₁ ∧ σ₀ ≠ Finset.univ.image v ∧ σ = σ₀.image WithTop.some) ↔
      σ ∈ K₂ ∧ σ ∉ Finset.univ.image (stellarSubSimplexSet v))
  /-- Orientation coefficients agree on all exterior `(m + 1)`-cells. -/
  chain_ext : ∀ (σ₁ : RealizationCell K₁ (m + 1)) (σ₂ : RealizationCell K₂ (m + 1)),
    σ₂.1.1 = σ₁.1.1.image WithTop.some → σ₁.1.1 ≠ Finset.univ.image v → c₁ σ₁ = c₂ σ₂
  /-- Orientation coefficient of the subdivided cell in `K₁` is `ε`. -/
  chain_old : ∀ σ : RealizationCell K₁ (m + 1), σ.1.1 = Finset.univ.image v → c₁ σ = ε
  /-- Induced boundary orientation coefficients on the `m + 2` stellar subcells in `K₂`. -/
  chain_sub : ∀ (σ : RealizationCell K₂ (m + 1)) (k : Fin (m + 2)),
    σ.1.1 = stellarSubSimplexSet v k → c₂ σ = (-1 : ℤ) ^ ((k : ℕ) + m + 1) * ε
  /-- Edges of `K₂` are old edges of `K₁` together with `{⊤, (v i : WithTop ι)}` (and `{⊤}`). -/
  edges_iff : ∀ x y : WithTop ι,
    ({x, y} : Finset (WithTop ι)) ∈ K₂ ↔
      (∃ a b : ι, ({a, b} : Finset ι) ∈ K₁ ∧ x = (a : WithTop ι) ∧ y = (b : WithTop ι)) ∨
      (∃ i : Fin (m + 2),
        (x = (v i : WithTop ι) ∧ y = ⊤) ∨ (x = ⊤ ∧ y = (v i : WithTop ι))) ∨
      (x = ⊤ ∧ y = ⊤)
  /-- Triangles of `K₂` are old triangles of `K₁` (excluding `Finset.univ.image v`) together with
  triangles spanned by `{⊤, v i, v j}`. -/
  tri_iff : ∀ x y z : WithTop ι,
    ({x, y, z} : Finset (WithTop ι)) ∈ K₂ ↔
      (∃ a b d : ι, ({a, b, d} : Finset ι) ∈ K₁ ∧
        ({a, b, d} : Finset ι) ≠ Finset.univ.image v ∧
        x = (a : WithTop ι) ∧ y = (b : WithTop ι) ∧ z = (d : WithTop ι)) ∨
      (∃ i j : Fin (m + 2),
        ({x, y, z} : Finset (WithTop ι)) ⊆
          ({⊤, (v i : WithTop ι), (v j : WithTop ι)} : Finset (WithTop ι)))

/-- A 3-dimensional Pachner 1-4 move (`arXiv:2309.01735`, Section 3, Fig. 2) is the `m = 2`
specialization of `IsPachnerOneSuccMove`. -/
abbrev IsPachner14Move {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (K₁ : AbstractSimplicialComplex ι) (c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3)
    (K₂ : AbstractSimplicialComplex (WithTop ι)) (c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3)
    (v : Fin 4 ↪o ι) (ε : ℤ) : Prop :=
  IsPachnerOneSuccMove (m := 2) K₁ c₁ K₂ c₂ v ε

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

private def coneEmbed {ι : Type u} [LinearOrder ι] {m : ℕ}
    (v : Fin (m + 2) ↪o ι) : Fin (m + 3) ↪o WithTop ι :=
  OrderEmbedding.ofStrictMono (Fin.lastCases ⊤ fun i ↦ (v i : WithTop ι)) (by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact absurd hab (lt_irrefl _)
      | cast j => exact absurd hab (not_lt.mpr (Fin.le_last _))
    | cast i =>
      induction b using Fin.lastCases with
      | last => simp
      | cast j =>
        simp only [Fin.lastCases_castSucc, WithTop.coe_lt_coe]
        exact v.strictMono (Fin.castSucc_lt_castSucc_iff.mp hab))

private lemma coneEmbed_last {ι : Type u} [LinearOrder ι] {m : ℕ} (v : Fin (m + 2) ↪o ι) :
    coneEmbed v (Fin.last (m + 2)) = ⊤ :=
  (congrFun (OrderEmbedding.coe_ofStrictMono _) (Fin.last (m + 2))).trans Fin.lastCases_last

private lemma coneEmbed_castSucc {ι : Type u} [LinearOrder ι] {m : ℕ} (v : Fin (m + 2) ↪o ι)
    (i : Fin (m + 2)) : coneEmbed v i.castSucc = (v i : WithTop ι) :=
  (congrFun (OrderEmbedding.coe_ofStrictMono _) i.castSucc).trans (Fin.lastCases_castSucc i)

section PrivateHelpers

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {G : Type v} [Group G] {m : ℕ}
  {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1)}
  {K₂ : AbstractSimplicialComplex (WithTop ι)} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ (m + 1)}
  {v : Fin (m + 2) ↪o ι} {ε : ℤ}

private lemma old_edge_mem_right (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    {a b : ι} (hab : ({a, b} : Finset ι) ∈ K₁) :
    ({(a : WithTop ι), (b : WithTop ι)} : Finset (WithTop ι)) ∈ K₂ :=
  (hm.edges_iff _ _).mpr (Or.inl ⟨a, b, hab, rfl, rfl⟩)

private lemma cone_edge_mem_right (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    (i : Fin (m + 2)) : ({(v i : WithTop ι), (⊤ : WithTop ι)} : Finset (WithTop ι)) ∈ K₂ :=
  (hm.edges_iff _ _).mpr (Or.inr (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩))

private lemma top_cone_edge_mem_right (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    (i : Fin (m + 2)) : ({(⊤ : WithTop ι), (v i : WithTop ι)} : Finset (WithTop ι)) ∈ K₂ :=
  (hm.edges_iff _ _).mpr (Or.inr (Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩⟩))

private lemma old_sim_edge_mem_left (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    (i j : Fin (m + 2)) : ({v i, v j} : Finset ι) ∈ K₁ := by
  refine K₁.isRelLowerSet_faces.mem_of_le hm.old_mem ?_ (Finset.insert_nonempty _ _)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem v (Finset.mem_univ _)

private lemma eval_coe_triangle_via_top (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    (φ₂ : FlatColoring K₂ G) (i j k : Fin (m + 2))
    (hij : ({(v i : WithTop ι), (v j : WithTop ι)} : Finset (WithTop ι)) ∈ K₂)
    (hjk : ({(v j : WithTop ι), (v k : WithTop ι)} : Finset (WithTop ι)) ∈ K₂)
    (hik : ({(v i : WithTop ι), (v k : WithTop ι)} : Finset (WithTop ι)) ∈ K₂) :
    φ₂.eval hik = φ₂.eval hij * φ₂.eval hjk := by
  have htik := φ₂.eval_triangle (cone_edge_mem_right hm i) (top_cone_edge_mem_right hm k) hik
    ((hm.tri_iff _ _ _).mpr (Or.inr ⟨i, k, by intro w hw; simp at hw ⊢; tauto⟩))
  have htij := φ₂.eval_triangle (cone_edge_mem_right hm i) (top_cone_edge_mem_right hm j) hij
    ((hm.tri_iff _ _ _).mpr (Or.inr ⟨i, j, by intro w hw; simp at hw ⊢; tauto⟩))
  have htjk := φ₂.eval_triangle (cone_edge_mem_right hm j) (top_cone_edge_mem_right hm k) hjk
    ((hm.tri_iff _ _ _).mpr (Or.inr ⟨j, k, by intro w hw; simp at hw ⊢; tauto⟩))
  rw [htik, htij, htjk, φ₂.eval_symm (cone_edge_mem_right hm j) (top_cone_edge_mem_right hm j)]
  group

private noncomputable def pachnerOneSuccEdgeVal (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₁ G) (l : G) (x y : WithTop ι) : G := by
  classical
  exact
    if h : ∃ a b : ι, ({a, b} : Finset ι) ∈ K₁ ∧ x = (a : WithTop ι) ∧ y = (b : WithTop ι) then
      φ.eval h.choose_spec.choose_spec.1
    else if hx : ∃ i : Fin (m + 2), x = (v i : WithTop ι) then
      if y = ⊤ then φ.eval (old_sim_edge_mem_left hm hx.choose 0) * l else 1
    else if hy : ∃ j : Fin (m + 2), y = (v j : WithTop ι) then
      if x = ⊤ then l⁻¹ * φ.eval (old_sim_edge_mem_left hm 0 hy.choose) else 1
    else 1

private lemma pachnerOneSuccEdgeVal_some (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₁ G) (l : G) {a b : ι} (hab : ({a, b} : Finset ι) ∈ K₁) :
    pachnerOneSuccEdgeVal hm φ l (a : WithTop ι) (b : WithTop ι) = φ.eval hab := by
  classical
  unfold pachnerOneSuccEdgeVal
  have hex : ∃ a' b' : ι, ({a', b'} : Finset ι) ∈ K₁ ∧
      (a : WithTop ι) = (a' : WithTop ι) ∧ (b : WithTop ι) = (b' : WithTop ι) :=
    ⟨a, b, hab, rfl, rfl⟩
  rw [dite_eq_left hex]
  exact φ.eval_congr (WithTop.coe_injective hex.choose_spec.choose_spec.2.1).symm
    (WithTop.coe_injective hex.choose_spec.choose_spec.2.2).symm _ hab

private lemma pachnerOneSuccEdgeVal_coe_top (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₁ G) (l : G) (i : Fin (m + 2)) :
    pachnerOneSuccEdgeVal hm φ l (v i : WithTop ι) ⊤ =
      φ.eval (old_sim_edge_mem_left hm i 0) * l := by
  classical
  unfold pachnerOneSuccEdgeVal
  have hex : ∃ i' : Fin (m + 2), (v i : WithTop ι) = (v i' : WithTop ι) := ⟨i, rfl⟩
  rw [dite_eq_right (by rintro ⟨_, _, _, _, hb⟩; exact WithTop.top_ne_coe hb),
    dite_eq_left hex, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  congr 1
  exact φ.eval_congr
    (congrArg v (v.injective (WithTop.coe_injective hex.choose_spec).symm)) rfl _ _

private lemma pachnerOneSuccEdgeVal_top_coe (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₁ G) (l : G) (j : Fin (m + 2)) :
    pachnerOneSuccEdgeVal hm φ l ⊤ (v j : WithTop ι) =
      l⁻¹ * φ.eval (old_sim_edge_mem_left hm 0 j) := by
  classical
  unfold pachnerOneSuccEdgeVal
  have hex : ∃ j' : Fin (m + 2), (v j : WithTop ι) = (v j' : WithTop ι) := ⟨j, rfl⟩
  rw [dite_eq_right (by rintro ⟨_, _, _, ha, _⟩; exact WithTop.top_ne_coe ha),
    dite_eq_right (by rintro ⟨_, hi⟩; exact WithTop.top_ne_coe hi),
    dite_eq_left hex, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  congr 1
  exact φ.eval_congr rfl
    (congrArg v (v.injective (WithTop.coe_injective hex.choose_spec).symm)) _ _

private lemma pachnerOneSuccEdgeVal_top_top (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    (φ : FlatColoring K₁ G) (l : G) : pachnerOneSuccEdgeVal hm φ l ⊤ ⊤ = 1 := by
  classical
  unfold pachnerOneSuccEdgeVal
  have hno : ¬ ∃ i : Fin (m + 2), (⊤ : WithTop ι) = (v i : WithTop ι) := by
    rintro ⟨_, hi⟩; exact WithTop.top_ne_coe hi
  rw [dite_eq_right (by rintro ⟨_, _, _, ha, _⟩; exact WithTop.top_ne_coe ha),
    dite_eq_right hno, dite_eq_right hno]

private lemma coneEmbed_edge_mem (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    (a b : Fin (m + 3)) : ({coneEmbed v a, coneEmbed v b} : Finset (WithTop ι)) ∈ K₂ := by
  induction a using Fin.lastCases <;> induction b using Fin.lastCases
  · rw [coneEmbed_last]; exact (hm.edges_iff _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · rw [coneEmbed_last, coneEmbed_castSucc]; exact top_cone_edge_mem_right hm _
  · rw [coneEmbed_last, coneEmbed_castSucc]; exact cone_edge_mem_right hm _
  · rw [coneEmbed_castSucc, coneEmbed_castSucc]
    exact old_edge_mem_right hm (old_sim_edge_mem_left hm _ _)

private lemma pullbackConeColoring_tri (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    (φ₂ : FlatColoring K₂ G) (a b c : Fin (m + 3)) :
    φ₂.eval (coneEmbed_edge_mem hm a c) =
      φ₂.eval (coneEmbed_edge_mem hm a b) * φ₂.eval (coneEmbed_edge_mem hm b c) := by
  induction a using Fin.lastCases <;>
    induction b using Fin.lastCases <;>
    induction c using Fin.lastCases
  case cast.cast.cast i j k =>
    simpa only [coneEmbed_castSucc] using eval_coe_triangle_via_top hm φ₂ i j k _ _ _
  case last.last.last =>
    exact φ₂.eval_triangle _ _ _ ((hm.tri_iff _ _ _).mpr
      (Or.inr ⟨0, 0, by intro w hw; simp [coneEmbed_last] at hw ⊢; tauto⟩))
  case last.last.cast k =>
    exact φ₂.eval_triangle _ _ _ ((hm.tri_iff _ _ _).mpr
      (Or.inr ⟨k, 0, by intro w hw; simp [coneEmbed_last, coneEmbed_castSucc] at hw ⊢; tauto⟩))
  case last.cast.last j =>
    exact φ₂.eval_triangle _ _ _ ((hm.tri_iff _ _ _).mpr
      (Or.inr ⟨j, 0, by intro w hw; simp [coneEmbed_last, coneEmbed_castSucc] at hw ⊢; tauto⟩))
  case cast.last.last i =>
    exact φ₂.eval_triangle _ _ _ ((hm.tri_iff _ _ _).mpr
      (Or.inr ⟨i, 0, by intro w hw; simp [coneEmbed_last, coneEmbed_castSucc] at hw ⊢; tauto⟩))
  all_goals
    exact φ₂.eval_triangle _ _ _ ((hm.tri_iff _ _ _).mpr
      (Or.inr ⟨_, _, by intro w hw; simp [coneEmbed_last, coneEmbed_castSucc] at hw ⊢; tauto⟩))

private def pullbackConeColoring (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    (φ₂ : FlatColoring K₂ G) : FlatColoring (⊤ : AbstractSimplicialComplex (Fin (m + 3))) G where
  toFun e := φ₂.eval (coneEmbed_edge_mem hm e.1.1 e.1.2)
  isFlat := (isFlatEdgeColoring_def _ _).mpr
    ⟨fun {a b c} _ _ _ _ ↦ pullbackConeColoring_tri hm φ₂ a b c, fun _ _ ↦ φ₂.eval_symm _ _⟩

private lemma pullbackConeColoring_eval (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    (φ₂ : FlatColoring K₂ G) (a b : Fin (m + 3))
    (hab : ({a, b} : Finset (Fin (m + 3))) ∈ (⊤ : AbstractSimplicialComplex (Fin (m + 3)))) :
    (pullbackConeColoring hm φ₂).eval hab = φ₂.eval (coneEmbed_edge_mem hm a b) := by
  rw [FlatColoring.eval_def]; rfl

end PrivateHelpers

/-- **Canonical `|G|`-to-1 fiber bijection on flat colorings under a stellar `(1, m + 2)` move**
(`arXiv:2309.01735`, Section 3): each flat coloring `φ₂` on `K₂` is uniquely determined by its
restriction `φ₁` to `K₁` together with the gauge element `l = φ₂(v 0, ⊤) ∈ G` on the new edge. -/
noncomputable def pachnerOneSuccColoringEquiv {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G] {m : ℕ}
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1)}
    {K₂ : AbstractSimplicialComplex (WithTop ι)} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ (m + 1)}
    {v : Fin (m + 2) ↪o ι} {ε : ℤ} (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε) :
    FlatColoring K₂ G ≃ FlatColoring K₁ G × G where
  toFun φ₂ :=
    ( { toFun := fun e ↦ φ₂.eval (old_edge_mem_right hm e.2)
        isFlat := (isFlatEdgeColoring_def K₁ _).mpr
          ⟨fun {a b d} _ _ _ habd ↦ by
            by_cases hne : ({a, b, d} : Finset ι) = Finset.univ.image v
            · obtain ⟨ia, -, rfl⟩ :=
                Finset.mem_image.mp (hne ▸ by simp : a ∈ Finset.univ.image v)
              obtain ⟨ib, -, rfl⟩ :=
                Finset.mem_image.mp (hne ▸ by simp : b ∈ Finset.univ.image v)
              obtain ⟨id_, -, rfl⟩ :=
                Finset.mem_image.mp (hne ▸ by simp : d ∈ Finset.univ.image v)
              exact eval_coe_triangle_via_top hm φ₂ ia ib id_ _ _ _
            · exact φ₂.eval_triangle _ _ _
                ((hm.tri_iff _ _ _).mpr (Or.inl ⟨a, b, d, habd, hne, rfl, rfl, rfl⟩)),
           fun _ _ ↦ φ₂.eval_symm _ _⟩ },
      φ₂.eval (cone_edge_mem_right hm 0) )
  invFun p :=
    { toFun := fun e ↦ pachnerOneSuccEdgeVal hm p.1 p.2 e.1.1 e.1.2
      isFlat := (isFlatEdgeColoring_def K₂ _).mpr (by
        refine ⟨?_, ?_⟩
        · intro v₀ v₁ v₂ _ _ _ hxyz
          rcases (hm.tri_iff _ _ _).mp hxyz with ⟨a, b, d, habd, -, rfl, rfl, rfl⟩ | ⟨i, j, hsub⟩
          · have hedge : ∀ p q : ι, p ∈ ({a, b, d} : Finset ι) → q ∈ ({a, b, d} : Finset ι) →
                ({p, q} : Finset ι) ∈ K₁ := fun p q hp hq ↦
              K₁.isRelLowerSet_faces.mem_of_le habd
                (Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩)
                (Finset.insert_nonempty _ _)
            have hab := hedge a b (by simp) (by simp)
            have hbd := hedge b d (by simp) (by simp)
            have had := hedge a d (by simp) (by simp)
            dsimp only
            rw [pachnerOneSuccEdgeVal_some hm p.1 p.2 had,
              pachnerOneSuccEdgeVal_some hm p.1 p.2 hab,
              pachnerOneSuccEdgeVal_some hm p.1 p.2 hbd]
            exact p.1.eval_triangle hab hbd had habd
          · let idx : Fin 3 → WithTop ι := fun
              | 0 => ⊤ | 1 => (v i : WithTop ι) | 2 => (v j : WithTop ι)
            have hex : ∀ w ∈ ({⊤, (v i : WithTop ι), (v j : WithTop ι)} : Finset (WithTop ι)),
                ∃ r : Fin 3, w = idx r := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
            obtain ⟨ix, hix⟩ := hex _ (hsub (by simp : v₀ ∈ _))
            obtain ⟨iy, hiy⟩ := hex _ (hsub (by simp : v₁ ∈ _))
            obtain ⟨iz, hiz⟩ := hex _ (hsub (by simp : v₂ ∈ _))
            have htri_ij0 : ({v i, v j, v 0} : Finset ι) ∈ K₁ :=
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
              · exact pachnerOneSuccEdgeVal_top_top hm p.1 p.2
              · rw [pachnerOneSuccEdgeVal_top_coe,
                  p.1.eval_symm (old_sim_edge_mem_left hm 0 i) (old_sim_edge_mem_left hm i 0)]
                group
              · rw [pachnerOneSuccEdgeVal_top_coe,
                  p.1.eval_symm (old_sim_edge_mem_left hm 0 j) (old_sim_edge_mem_left hm j 0)]
                group
              · exact pachnerOneSuccEdgeVal_coe_top hm p.1 p.2 i
              · rw [pachnerOneSuccEdgeVal_some hm p.1 p.2 (old_sim_edge_mem_left hm i i),
                  p.1.eval_self]
              · exact pachnerOneSuccEdgeVal_some hm p.1 p.2 (old_sim_edge_mem_left hm i j)
              · exact pachnerOneSuccEdgeVal_coe_top hm p.1 p.2 j
              · exact (pachnerOneSuccEdgeVal_some hm p.1 p.2 (old_sim_edge_mem_left hm j i)).trans
                  (p.1.eval_symm (old_sim_edge_mem_left hm i j) (old_sim_edge_mem_left hm j i))
              · rw [pachnerOneSuccEdgeVal_some hm p.1 p.2 (old_sim_edge_mem_left hm j j),
                  p.1.eval_self]
            dsimp only
            rw [hix, hiy, hiz, hval_eq ix iz, hval_eq ix iy, hval_eq iy iz]
            exact triangle_cone_flat hrel ix iy iz
        · intro u v hxy _
          dsimp only
          rcases (hm.edges_iff u v).mp hxy with
            ⟨a, b, hab, rfl, rfl⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩
          · have hba : ({b, a} : Finset ι) ∈ K₁ := by simpa [Finset.pair_comm] using hab
            rw [pachnerOneSuccEdgeVal_some hm p.1 p.2 hab,
              pachnerOneSuccEdgeVal_some hm p.1 p.2 hba]
            exact p.1.eval_symm hab hba
          · rw [pachnerOneSuccEdgeVal_coe_top, pachnerOneSuccEdgeVal_top_coe,
              p.1.eval_symm (old_sim_edge_mem_left hm i 0) (old_sim_edge_mem_left hm 0 i)]; group
          · rw [pachnerOneSuccEdgeVal_top_coe, pachnerOneSuccEdgeVal_coe_top,
              p.1.eval_symm (old_sim_edge_mem_left hm 0 i) (old_sim_edge_mem_left hm i 0)]; group
          · rw [pachnerOneSuccEdgeVal_top_top, inv_one]) }
  left_inv φ₂ := by
    ext u v hxy
    rw [FlatColoring.eval_def]
    dsimp only
    rcases (hm.edges_iff u v).mp hxy with
      ⟨a, b, hab, rfl, rfl⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩
    · rw [pachnerOneSuccEdgeVal_some hm _ _ hab, FlatColoring.eval_def]
    · rw [pachnerOneSuccEdgeVal_coe_top, FlatColoring.eval_def]
      exact (φ₂.eval_triangle (old_edge_mem_right hm (old_sim_edge_mem_left hm i 0))
        (cone_edge_mem_right hm 0) hxy
        ((hm.tri_iff _ _ _).mpr (Or.inr ⟨i, 0, by intro w hw; simp at hw ⊢; tauto⟩))).symm
    · rw [pachnerOneSuccEdgeVal_top_coe]
      nth_rw 2 [FlatColoring.eval_def]
      rw [← φ₂.eval_symm (cone_edge_mem_right hm 0) (top_cone_edge_mem_right hm 0)]
      exact (φ₂.eval_triangle (top_cone_edge_mem_right hm 0)
        (old_edge_mem_right hm (old_sim_edge_mem_left hm 0 i)) hxy
        ((hm.tri_iff _ _ _).mpr (Or.inr ⟨0, i, by intro w hw; simp at hw ⊢; tauto⟩))).symm
    · rw [pachnerOneSuccEdgeVal_top_top, φ₂.eval_self]
  right_inv p := Prod.ext
    (FlatColoring.ext fun hab ↦ by
      nth_rw 1 [FlatColoring.eval_def]; dsimp only; rw [FlatColoring.eval_def]
      exact pachnerOneSuccEdgeVal_some hm p.1 p.2 hab)
    (by dsimp only; rw [FlatColoring.eval_def]; dsimp only
        rw [pachnerOneSuccEdgeVal_coe_top, p.1.eval_self, one_mul])

/-- Forward evaluation of the first component of `pachnerOneSuccColoringEquiv` on an edge of
`K₁`. -/
@[simp]
theorem pachnerOneSuccColoringEquiv_apply {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G] {m : ℕ}
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1)}
    {K₂ : AbstractSimplicialComplex (WithTop ι)} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ (m + 1)}
    {v : Fin (m + 2) ↪o ι} {ε : ℤ} (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    (φ₂ : FlatColoring K₂ G) {a b : ι} (hab : ({a, b} : Finset ι) ∈ K₁) :
    (pachnerOneSuccColoringEquiv hm φ₂).1.eval hab =
      φ₂.eval ((hm.edges_iff _ _).mpr (Or.inl ⟨a, b, hab, rfl, rfl⟩)) := by
  rw [FlatColoring.eval_def]; change φ₂.eval _ = _; exact φ₂.eval_proof_irrel _ _

/-- Forward evaluation of the second component of `pachnerOneSuccColoringEquiv`. -/
@[simp]
theorem pachnerOneSuccColoringEquiv_apply_snd {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G] {m : ℕ}
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1)}
    {K₂ : AbstractSimplicialComplex (WithTop ι)} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ (m + 1)}
    {v : Fin (m + 2) ↪o ι} {ε : ℤ} (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    (φ₂ : FlatColoring K₂ G) :
    (pachnerOneSuccColoringEquiv hm φ₂).2 =
      φ₂.eval ((hm.edges_iff _ _).mpr (Or.inr (Or.inl ⟨0, Or.inl ⟨rfl, rfl⟩⟩))) := by rfl

/-- Inverse evaluation of `pachnerOneSuccColoringEquiv` on an edge of `K₁`. -/
@[simp]
theorem pachnerOneSuccColoringEquiv_symm_apply {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G] {m : ℕ}
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1)}
    {K₂ : AbstractSimplicialComplex (WithTop ι)} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ (m + 1)}
    {v : Fin (m + 2) ↪o ι} {ε : ℤ} (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    (p : FlatColoring K₁ G × G) {a b : ι} (hab : ({a, b} : Finset ι) ∈ K₁) :
    ((pachnerOneSuccColoringEquiv hm).symm p).eval
        ((hm.edges_iff _ _).mpr (Or.inl ⟨a, b, hab, rfl, rfl⟩)) =
      p.1.eval hab := by
  rw [FlatColoring.eval_def]
  exact pachnerOneSuccEdgeVal_some hm p.1 p.2 hab

/-- **Boltzmann weight invariance under a stellar `(1, m + 2)` Pachner move**: every flat
coloring `φ₂` on `K₂` has the same Boltzmann weight as its restriction `φ₁` on `K₁`. -/
theorem boltzmannWeight_pachnerOneSucc_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} {A : Type w} [Group G] [CommGroup A] {m : ℕ}
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1)}
    {K₂ : AbstractSimplicialComplex (WithTop ι)} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ (m + 1)}
    {v : Fin (m + 2) ↪o ι} {ε : ℤ} (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    {α : (Fin (m + 1) → G) → A} (hα : IsGroupCocycle (m + 1) α) (φ₂ : FlatColoring K₂ G) :
    boltzmannWeight K₁ c₁ α (pachnerOneSuccColoringEquiv hm φ₂).1 =
      boltzmannWeight K₂ c₂ α φ₂ := by
  classical
  rw [boltzmannWeight_def, boltzmannWeight_def]
  let oldSet : Finset ι := Finset.univ.image v
  let subSets : Finset (Finset (WithTop ι)) := Finset.univ.image (stellarSubSimplexSet v)
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (RealizationCell K₁ (m + 1)))
      (fun σ ↦ σ.1.1 = oldSet),
    ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (RealizationCell K₂ (m + 1)))
      (fun σ ↦ σ.1.1 ∈ subSets)]
  congr 1
  · let σ_old : RealizationCell K₁ (m + 1) :=
      ⟨⟨oldSet, hm.old_mem⟩, by
        rw [Finset.card_image_of_injective _ v.injective, Finset.card_fin]⟩
    let σ_sub : Fin (m + 2) → RealizationCell K₂ (m + 1) := fun k ↦
      ⟨⟨stellarSubSimplexSet v k, hm.sub_mem k⟩, stellarSubSimplexSet_card v k⟩
    have hL : (∏ σ ∈ Finset.univ.filter (fun σ : RealizationCell K₁ (m + 1) ↦ σ.1.1 = oldSet),
        simplexWeight α σ (pachnerOneSuccColoringEquiv hm φ₂).1 ^ c₁ σ) =
        simplexWeight α σ_old (pachnerOneSuccColoringEquiv hm φ₂).1 ^ ε := by
      rw [show Finset.univ.filter (fun σ : RealizationCell K₁ (m + 1) ↦ σ.1.1 = oldSet) =
          {σ_old} from Finset.ext fun σ ↦ by
        simpa using ⟨fun h ↦ RealizationCell.ext h, fun h ↦ congrArg (fun x ↦ x.1.1) h⟩,
        Finset.prod_singleton, hm.chain_old σ_old rfl]
    have hR : (∏ σ ∈ Finset.univ.filter (fun σ : RealizationCell K₂ (m + 1) ↦ σ.1.1 ∈ subSets),
        simplexWeight α σ φ₂ ^ c₂ σ) =
        ∏ k : Fin (m + 2), simplexWeight α (σ_sub k) φ₂ ^ ((-1 : ℤ) ^ ((k : ℕ) + m + 1) * ε) := by
      symm
      refine Finset.prod_bij (fun k _ ↦ σ_sub k)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
        (fun _ _ _ _ h ↦ stellarSubSimplexSet_injective v (congrArg (fun x ↦ x.1.1) h))
        (fun σ hσ ↦ let ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hσ).2
          ⟨k, Finset.mem_univ k, RealizationCell.ext hk⟩)
        (fun k _ ↦ by rw [hm.chain_sub (σ_sub k) k rfl])
    rw [hL, hR]
    have hw_old : simplexWeight α σ_old (pachnerOneSuccColoringEquiv hm φ₂).1 =
        simplexWeight α (topConeSimplexCell.face (Fin.last (m + 2)))
          (pullbackConeColoring hm φ₂) := by
      have hemb_last := vertexEmbedding_eq_comp_of_set_eq
        (topConeSimplexCell (m := m).face (Fin.last (m + 2)))
        (Fin.castSuccOrderEmb (n := m + 2)) (by
          rw [RealizationCell.face_val]; ext x
          change x ∈ Finset.univ.erase ((topConeSimplexCell (m := m)).vertexEmbedding
            (Fin.last (m + 2))) ↔ _
          rw [topConeSimplexCell_vertexEmbedding]; induction x using Fin.lastCases <;> simp)
      have hemb_old : ⇑σ_old.vertexEmbedding = ⇑v :=
        vertexEmbedding_eq_comp_of_set_eq σ_old v rfl
      refine simplexWeight_eq_of_eval_eq α _ _ _ _ fun i ↦ ?_
      rw [pachnerOneSuccColoringEquiv_apply, pullbackConeColoring_eval]
      exact φ₂.eval_congr
        (by rw [congrFun hemb_old i.castSucc, congrFun hemb_last i.castSucc]
            exact (coneEmbed_castSucc v _).symm)
        (by rw [congrFun hemb_old i.succ, congrFun hemb_last i.succ]
            exact (coneEmbed_castSucc v _).symm) _ _
    have hw_sub : ∀ k : Fin (m + 2),
        simplexWeight α (σ_sub k) φ₂ =
          simplexWeight α (topConeSimplexCell.face k.castSucc) (pullbackConeColoring hm φ₂) := by
      intro k
      have hemb_fk := vertexEmbedding_eq_comp_of_set_eq
        (topConeSimplexCell (m := m).face k.castSucc) (Fin.succAboveOrderEmb k.castSucc) (by
          rw [RealizationCell.face_val]; ext x
          change x ∈ Finset.univ.erase
            ((topConeSimplexCell (m := m)).vertexEmbedding k.castSucc) ↔ _
          rw [topConeSimplexCell_vertexEmbedding]; simp)
      have hσ_k : (σ_sub k).1.1 =
          Finset.univ.image ((Fin.succAboveOrderEmb k.castSucc).trans (coneEmbed v)) := by
        ext x
        induction x using WithTop.recTopCoe with
        | top =>
          simp only [σ_sub, stellarSubSimplexSet, Finset.mem_insert, true_or, Finset.mem_image,
            Finset.mem_univ, true_and, RelEmbedding.coe_trans, Function.comp_apply, true_iff]
          exact ⟨Fin.last (m + 1), by
            rw [Fin.succAboveOrderEmb_apply, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last k),
              coneEmbed_last]⟩
        | coe i =>
          simp only [σ_sub, stellarSubSimplexSet, Finset.mem_insert, WithTop.coe_ne_top,
            Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, WithTop.coe_inj,
            false_or, true_and, RelEmbedding.coe_trans, Function.comp_apply]
          constructor
          · rintro ⟨j, hj, rfl⟩
            obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq_iff.mpr hj
            exact ⟨r.castSucc, by
              rw [Fin.succAboveOrderEmb_apply, Fin.castSucc_succAbove_castSucc,
                coneEmbed_castSucc, hr]⟩
          · rintro ⟨r, hr⟩
            induction r using Fin.lastCases with
            | last =>
              rw [Fin.succAboveOrderEmb_apply,
                Fin.succAbove_ne_last_last (Fin.castSucc_ne_last k), coneEmbed_last] at hr
              exact absurd hr WithTop.top_ne_coe
            | cast s =>
              rw [Fin.succAboveOrderEmb_apply, Fin.castSucc_succAbove_castSucc,
                coneEmbed_castSucc, WithTop.coe_inj] at hr
              exact ⟨k.succAbove s, Fin.succAbove_ne k s, hr⟩
      have hemb_sub := vertexEmbedding_eq_comp_of_set_eq
        (σ_sub k) ((Fin.succAboveOrderEmb k.castSucc).trans (coneEmbed v)) hσ_k
      refine simplexWeight_eq_of_eval_eq α _ _ _ _ fun i ↦ ?_
      rw [pullbackConeColoring_eval]
      exact φ₂.eval_congr
        (by rw [congrFun hemb_sub i.castSucc, congrFun hemb_fk i.castSucc]; rfl)
        (by rw [congrFun hemb_sub i.succ, congrFun hemb_fk i.succ]; rfl) _ _
    rw [hw_old]
    simp only [hw_sub]
    have hcoc := prod_face_simplexWeight_eq_one hα topConeSimplexCell
      (pullbackConeColoring hm φ₂)
    rw [Fin.prod_univ_castSucc, Fin.val_last] at hcoc
    have hpow := congrArg (fun x : A ↦ x ^ ((-1 : ℤ) ^ (m + 2) * ε)) hcoc
    rw [mul_zpow, ← Finset.prod_zpow, one_zpow] at hpow
    simp_rw [← zpow_mul] at hpow
    have hlast_exp : (-1 : ℤ) ^ (m + 2) * ((-1 : ℤ) ^ (m + 2) * ε) = ε := by
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hlast_exp] at hpow
    have hsub_exp : ∀ k : Fin (m + 2),
        simplexWeight α (topConeSimplexCell.face k.castSucc) (pullbackConeColoring hm φ₂) ^
          ((-1 : ℤ) ^ ((k : ℕ) + m + 1) * ε) =
        (simplexWeight α (topConeSimplexCell.face k.castSucc) (pullbackConeColoring hm φ₂) ^
          ((-1 : ℤ) ^ (k.castSucc : ℕ) * ((-1 : ℤ) ^ (m + 2) * ε)))⁻¹ := fun k ↦ by
      have hsign : (-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (m + 2) = -((-1 : ℤ) ^ ((k : ℕ) + m + 1)) := by
        rw [← pow_add, show (k : ℕ) + (m + 2) = ((k : ℕ) + m + 1) + 1 by omega,
          pow_succ, mul_neg_one]
      rw [← zpow_neg]; congr 1
      rw [Fin.val_castSucc, ← mul_assoc, hsign, neg_mul, neg_neg]
    simp only [hsub_exp, Finset.prod_inv_distrib]
    exact eq_inv_of_mul_eq_one_right hpow
  · have hcardImg : ∀ σ : RealizationCell K₁ (m + 1), (σ.1.1.image WithTop.some).card = m + 2 :=
      fun σ ↦ (Finset.card_image_of_injective _ WithTop.coe_injective).trans σ.2
    let liftCell : ∀ σ₁ : RealizationCell K₁ (m + 1),
        σ₁ ∈ Finset.univ.filter (fun σ : RealizationCell K₁ (m + 1) ↦ σ.1.1 ≠ oldSet) →
          RealizationCell K₂ (m + 1) := fun σ₁ hσ₁ ↦
      ⟨⟨σ₁.1.1.image WithTop.some,
        ((hm.cells_iff _ (hcardImg σ₁)).mp
          ⟨σ₁.1.1, σ₁.1.2, (Finset.mem_filter.mp hσ₁).2, rfl⟩).1⟩, hcardImg σ₁⟩
    refine Finset.prod_bij liftCell ?_ ?_ ?_ ?_
    · exact fun σ₁ hσ₁ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((hm.cells_iff _ (hcardImg σ₁)).mp
          ⟨σ₁.1.1, σ₁.1.2, (Finset.mem_filter.mp hσ₁).2, rfl⟩).2⟩
    · exact fun _ _ _ _ heq ↦ RealizationCell.ext
        (Finset.image_injective WithTop.coe_injective (congrArg (fun x ↦ x.1.1) heq))
    · intro σ₂ hσ₂
      obtain ⟨σ₀, hσ₀_mem, hσ₀_ne, hσ₀_eq⟩ :=
        (hm.cells_iff σ₂.1.1 σ₂.2).mpr ⟨σ₂.1.2, (Finset.mem_filter.mp hσ₂).2⟩
      have hcard₀ : σ₀.card = m + 2 := by
        have hc := congrArg Finset.card hσ₀_eq
        rw [σ₂.2, Finset.card_image_of_injective _ WithTop.coe_injective] at hc
        exact hc.symm
      exact ⟨⟨⟨σ₀, hσ₀_mem⟩, hcard₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀_ne⟩,
        RealizationCell.ext hσ₀_eq.symm⟩
    · intro σ₁ hσ₁
      have hc : c₁ σ₁ = c₂ (liftCell σ₁ hσ₁) :=
        hm.chain_ext σ₁ _ rfl (Finset.mem_filter.mp hσ₁).2
      have hemb_coe : ⇑(liftCell σ₁ hσ₁).vertexEmbedding = WithTop.some ∘ ⇑σ₁.vertexEmbedding :=
        vertexEmbedding_eq_comp_of_set_eq _
          (OrderEmbedding.ofStrictMono (WithTop.some ∘ ⇑σ₁.vertexEmbedding)
            (WithTop.coe_strictMono.comp σ₁.strictMono_vertexEmbedding)) (by
          ext x
          simp only [liftCell, Finset.mem_image, OrderEmbedding.coe_ofStrictMono,
            Function.comp_apply, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨y, hy, rfl⟩
            obtain ⟨i, -, hi⟩ := (@Finset.mem_image _ _ LinearOrder.toDecidableEq _ _ _).mp
              (σ₁.image_vertexEmbedding ▸ hy)
            exact ⟨i, congrArg WithTop.some hi⟩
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
theorem dijkgraafWittenStateSum_eq_of_isPachnerOneSuccMove {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} {A : Type w} {R : Type r}
    [Group G] [Fintype G] [CommGroup A] [Field R] {m : ℕ}
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1)}
    {K₂ : AbstractSimplicialComplex (WithTop ι)} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ (m + 1)}
    {v : Fin (m + 2) ↪o ι} {ε : ℤ} (hm : IsPachnerOneSuccMove K₁ c₁ K₂ c₂ v ε)
    {α : (Fin (m + 1) → G) → A} (hα : IsGroupCocycle (m + 1) α) (χ : A →* R)
    (hG : (Fintype.card G : R) ≠ 0) :
    dijkgraafWittenStateSum K₁ c₁ α χ = dijkgraafWittenStateSum K₂ c₂ α χ := by
  classical
  rw [dijkgraafWittenStateSum_def, dijkgraafWittenStateSum_def,
    dijkgraafWittenUnnormalized_def, dijkgraafWittenUnnormalized_def]
  have hcardTop : Fintype.card (WithTop ι) = Fintype.card ι + 1 :=
    (Fintype.card_congr (Equiv.refl (Option ι))).trans Fintype.card_option
  simp only [vertexCount_eq_card, hcardTop]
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
  nth_rw 1 [← one_mul (((Fintype.card G : R) ^ Fintype.card ι)⁻¹ * _), ← inv_mul_cancel₀ hG]
  ring

/-- **Invariance of the 3-dimensional Dijkgraaf--Witten state sum under Pachner 1-4 moves**
(`arXiv:2309.01735`, Section 3, Fig. 2). -/
theorem dijkgraafWittenStateSum_eq_of_isPachner14Move {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} {A : Type w} {R : Type r}
    [Group G] [Fintype G] [CommGroup A] [Field R]
    {K₁ : AbstractSimplicialComplex ι} {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3}
    {K₂ : AbstractSimplicialComplex (WithTop ι)} {c₂ : TauCeti.OrderedSimplicialChain K₂ ℤ 3}
    {v : Fin 4 ↪o ι} {ε : ℤ} (hm : IsPachner14Move K₁ c₁ K₂ c₂ v ε)
    {α : (Fin 3 → G) → A} (hα : IsGroupCocycle 3 α) (χ : A →* R)
    (hG : (Fintype.card G : R) ≠ 0) :
    dijkgraafWittenStateSum K₁ c₁ α χ = dijkgraafWittenStateSum K₂ c₂ α χ :=
  dijkgraafWittenStateSum_eq_of_isPachnerOneSuccMove hm hα χ hG

end PachnerOneSucc

end Papers.arxiv_2309_01735
