module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Papers.arxiv_2312_11446.TriangularChoice
public import TauCeti.Combinatorics.Graph.Union

import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# 2-Recursive Triangular Choice Multigraphs

This module formalizes 2-recursive triangular choice multigraphs (`TCM.IsTwoRecursive`), their
canonical multigraph-union decomposition via `Graph.Compatible.union`, the recursive join
construction `TCM.joinTwoRec` with its edge multiplicities and exponential weights, the 5-vertex
example `exampleTCM5` from Figure 1, and the extremal 2-recursive weight `H_2(m, α)` under
standard Lean axioms.

## Main declarations

- `TCM.IsTwoRecursive`, `TCM.isTwoRecursive_comap_equiv`, `TCM.isTwoRecursive_iff`: inductive
  definition and properties of 2-recursive TCMs.
- `TCM.liftSubGraph`, `TCM.crossTwoRecGraph`, `TCM.isTwoRecursive_iff_graph_union`: multigraph
  union characterization matching Definition 1.3.
- `TCM.joinTwoRec`, `TCM.isTwoRecursive_joinTwoRec`, `TCM.edgeMult_joinTwoRec_*`,
  `TCM.tcmWeight_joinTwoRec`: constructing 2-recursive TCMs from bipartitions and computing their
  multiplicities and weights.
- `exampleTCM5`, `exampleTCM5_isTwoRecursive`, `exampleTCM5_edgeMult`, `exampleTCM5_tcmWeight`:
  the 5-vertex 2-recursive TCM from Figure 1 (`ExampleTCM.tex`).
- `maxTwoRecWeight`, `TCM.IsTwoRecursiveExtremal`, `maxTwoRecWeight_le_maxTCMWeight`: extremal
  2-recursive weight `H_2(m, α)` and `H_2(m, α) ≤ H(m, α)`.

## Source correspondence

- Definition 1.3 (second part, `mainr_3.tex`): `TCM.IsTwoRecursive`, `TCM.liftSubGraph`,
  `TCM.crossTwoRecGraph`, `TCM.isTwoRecursive_iff_graph_union`.
- Figure 1 (`ExampleTCM.tex`): `exampleTCM5`.
- Question 1.4 (`mainr_3.tex`): `maxTwoRecWeight`, `TCM.IsTwoRecursiveExtremal`,
  `maxTwoRecWeight_le_maxTCMWeight`.
-/

public section

open Set Finset
open scoped Graph

namespace Papers.arxiv_2312_11446

namespace TCM

section TwoRecursive

universe u v

private lemma card_triple_insert {V : Type*} [DecidableEq V] {x y z : V}
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) : ({x, y, z} : Finset V).card = 3 :=
  Finset.card_eq_three.mpr ⟨x, y, z, hxy, hzx.symm, hzy.symm, rfl⟩

private lemma choice_eq_of_eq {V : Type*} (G : TCM V) {T₁ T₂ : Finset V}
    (h₁ : T₁.card = 3) (h₂ : T₂.card = 3) (heq : T₁ = T₂) : G.choice T₁ h₁ = G.choice T₂ h₂ := by
  subst heq; rfl

/-- A TCM `G` on a finite vertex set `V` is 2-recursive if either `|V| ≤ 2`, or `|V| ≥ 3` and
`V` admits a nontrivial bipartition `V = V₁ ⊔ V₂` such that both restrictions are 2-recursive and
every crossing triple chooses its pair within the side containing two of its vertices. -/
inductive IsTwoRecursive : ∀ {V : Type u}, TCM V → Prop
  | base {V : Type u} [Finite V] (hcard : Nat.card V ≤ 2) (G : TCM V) : IsTwoRecursive G
  | split {V : Type u} [Finite V] (hcard : 3 ≤ Nat.card V) (G : TCM V)
      (V₁ V₂ : Set V) (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty)
      (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Set.univ)
      (hrec₁ : IsTwoRecursive (G.restrict V₁))
      (hrec₂ : IsTwoRecursive (G.restrict V₂))
      (hleft : ∀ T hT u v w, u ∈ T → v ∈ T → w ∈ T → u ∈ V₁ → v ∈ V₁ → w ∈ V₂ → u ≠ v →
        G.choice T hT = s(u, v))
      (hright : ∀ T hT u v w, u ∈ T → v ∈ T → w ∈ T → u ∈ V₁ → v ∈ V₂ → w ∈ V₂ → v ≠ w →
        G.choice T hT = s(v, w)) :
      IsTwoRecursive G

theorem isTwoRecursive_of_card_le_two {V : Type u} [Finite V] (hcard : Nat.card V ≤ 2)
    (G : TCM V) : G.IsTwoRecursive := IsTwoRecursive.base hcard G

private lemma card_subtype_lt_of_disjoint {V : Type*} [Finite V] {V₁ V₂ : Set V}
    (hV₂ : V₂.Nonempty) (hdisj : Disjoint V₁ V₂) : Nat.card V₁ < Nat.card V := by
  obtain ⟨w, hw⟩ := hV₂
  have hss : V₁ ⊂ Set.univ := ssubset_iff_subset_ne.mpr
    ⟨Set.subset_univ _, fun h ↦ hdisj.notMem_of_mem_left (h ▸ Set.mem_univ w) hw⟩
  simpa [Set.ncard_def] using Set.ncard_lt_ncard hss (Set.toFinite _)

private lemma map_subtype_eq_self {V : Type*} {T : Finset V} {S : Set V}
    [DecidablePred (· ∈ S)] (h : ∀ v ∈ T, v ∈ S) :
    (T.subtype (· ∈ S)).map (Function.Embedding.subtype (· ∈ S)) = T := by
  ext v; simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
    Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨h v hv, hv⟩⟩

private lemma isTwoRecursive_comap_of_equiv {A : Type u} {B : Type v} [Finite B]
    (f : B ≃ A) (H : TCM A) (hH : H.IsTwoRecursive) :
    (H.comap f.toEmbedding).IsTwoRecursive := by
  induction hH generalizing B with
  | @base A' _ hcard H' => exact IsTwoRecursive.base ((Nat.card_congr f).symm ▸ hcard) _
  | @split A' _ hcard H' V₁ V₂ hV₁ hV₂ hdisj huniv _ _ hleft hright ih₁ ih₂ =>
    let W₁ : Set B := f ⁻¹' V₁; let W₂ : Set B := f ⁻¹' V₂
    have hW₁ : W₁.Nonempty := by obtain ⟨x, hx⟩ := hV₁; exact ⟨f.symm x, by simp [W₁, hx]⟩
    have hW₂ : W₂.Nonempty := by obtain ⟨x, hx⟩ := hV₂; exact ⟨f.symm x, by simp [W₂, hx]⟩
    have hunivW : W₁ ∪ W₂ = Set.univ := by
      ext b; simpa [W₁, W₂] using (huniv ▸ Set.mem_univ (f b) : f b ∈ V₁ ∪ V₂)
    let f₁ : W₁ ≃ V₁ :=
      ⟨fun b ↦ ⟨f b.1, b.2⟩, fun a ↦ ⟨f.symm a.1, by simp [W₁, a.2]⟩,
        fun b ↦ Subtype.ext (f.symm_apply_apply b.1),
        fun a ↦ Subtype.ext (f.apply_symm_apply a.1)⟩
    let f₂ : W₂ ≃ V₂ :=
      ⟨fun b ↦ ⟨f b.1, b.2⟩, fun a ↦ ⟨f.symm a.1, by simp [W₂, a.2]⟩,
        fun b ↦ Subtype.ext (f.symm_apply_apply b.1),
        fun a ↦ Subtype.ext (f.apply_symm_apply a.1)⟩
    refine IsTwoRecursive.split ((Nat.card_congr f).symm ▸ hcard) (H'.comap f.toEmbedding)
      W₁ W₂ hW₁ hW₂ (hdisj.preimage f) hunivW ?_ ?_ ?_ ?_
    · have heq : (H'.comap f.toEmbedding).restrict W₁ = (H'.restrict V₁).comap f₁.toEmbedding := by
        rw [restrict_def, restrict_def, ← comap_comp, ← comap_comp]; rfl
      exact heq ▸ ih₁ f₁
    · have heq : (H'.comap f.toEmbedding).restrict W₂ = (H'.restrict V₂).comap f₂.toEmbedding := by
        rw [restrict_def, restrict_def, ← comap_comp, ← comap_comp]; rfl
      exact heq ▸ ih₂ f₂
    · intro T hT u v w hu hv hw hu1 hv1 hw2 huv; rw [comap_choice_eq_iff]
      exact hleft _ ((Finset.card_map f.toEmbedding).trans hT) (f u) (f v) (f w)
        (Finset.mem_map_of_mem _ hu) (Finset.mem_map_of_mem _ hv) (Finset.mem_map_of_mem _ hw)
        hu1 hv1 hw2 (f.injective.ne huv)
    · intro T hT u v w hu hv hw hu1 hv2 hw2 hvw; rw [comap_choice_eq_iff]
      exact hright _ ((Finset.card_map f.toEmbedding).trans hT) (f u) (f v) (f w)
        (Finset.mem_map_of_mem _ hu) (Finset.mem_map_of_mem _ hv) (Finset.mem_map_of_mem _ hw)
        hu1 hv2 hw2 (f.injective.ne hvw)

theorem isTwoRecursive_comap_equiv {V : Type u} {W : Type v} [Finite V] (e : W ≃ V) (G : TCM V) :
    (G.comap e.toEmbedding).IsTwoRecursive ↔ G.IsTwoRecursive := by
  have : Finite W := Finite.of_equiv V e.symm
  refine ⟨fun hW ↦ ?_, fun hV ↦ isTwoRecursive_comap_of_equiv e G hV⟩
  have hid : (G.comap e.toEmbedding).comap e.symm.toEmbedding = G := by
    rw [← comap_comp]
    have heq : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl V := by
      ext x; simp
    rw [heq, comap_id]
  exact hid ▸ isTwoRecursive_comap_of_equiv e.symm (G.comap e.toEmbedding) hW

theorem isTwoRecursive_iff {V : Type u} [Fintype V] [DecidableEq V] (G : TCM V)
    (hcard : 3 ≤ Fintype.card V) :
    G.IsTwoRecursive ↔
      ∃ (V₁ V₂ : Finset V), V₁.Nonempty ∧ V₂.Nonempty ∧ Disjoint V₁ V₂ ∧
        V₁ ∪ V₂ = Finset.univ ∧ (G.restrict (V₁ : Set V)).IsTwoRecursive ∧
        (G.restrict (V₂ : Set V)).IsTwoRecursive ∧
        (∀ T hT u v w, u ∈ T → v ∈ T → w ∈ T → u ∈ V₁ → v ∈ V₁ → w ∈ V₂ → u ≠ v →
          G.choice T hT = s(u, v)) ∧
        (∀ T hT u v w, u ∈ T → v ∈ T → w ∈ T → u ∈ V₁ → v ∈ V₂ → w ∈ V₂ → v ≠ w →
          G.choice T hT = s(v, w)) := by
  constructor
  · intro hrec
    classical
    cases hrec with
    | base hle => rw [Nat.card_eq_fintype_card] at hle; omega
    | split _ _ S₁ S₂ hS₁ hS₂ hdisj huniv h1 h2 hl hr =>
      refine ⟨S₁.toFinset, S₂.toFinset, by simpa using hS₁, by simpa using hS₂, ?_, ?_,
        by rw [Set.coe_toFinset]; exact h1, by rw [Set.coe_toFinset]; exact h2, ?_, ?_⟩
      · exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          hdisj.notMem_of_mem_left (by simpa using hx1) (by simpa using hx2)
      · ext x; simpa using (huniv ▸ Set.mem_univ x : x ∈ S₁ ∪ S₂)
      · exact fun T hT u v w hu hv hw hu1 hv1 hw2 huv ↦
          hl T hT u v w hu hv hw (by simpa using hu1) (by simpa using hv1) (by simpa using hw2) huv
      · exact fun T hT u v w hu hv hw hu1 hv2 hw2 hvw ↦
          hr T hT u v w hu hv hw (by simpa using hu1) (by simpa using hv2) (by simpa using hw2) hvw
  · rintro ⟨V₁, V₂, hV₁, hV₂, hdisj, huniv, h1, h2, hl, hr⟩
    refine IsTwoRecursive.split (by rwa [Nat.card_eq_fintype_card]) G (V₁ : Set V) (V₂ : Set V)
      hV₁ hV₂ (by simpa [Finset.disjoint_coe] using hdisj) ?_ h1 h2 hl hr
    ext x; simpa using (huniv ▸ Finset.mem_univ x : x ∈ V₁ ∪ V₂)

/-- Lift a TCM on a vertex subset `S ⊆ V` into a `Graph V (Finset V)`. -/
@[expose] def liftSubGraph {V : Type*} (S : Set V) (G₁ : TCM S) : Graph V (Finset V) where
  vertexSet := S
  edgeSet := {T : Finset V | T.card = 3 ∧ (T : Set V) ⊆ S}
  IsLink T x y := ∃ (hx : x ∈ S) (hy : y ∈ S) (T₁ : Finset S) (hT₁ : T₁.card = 3),
    T₁.map (Function.Embedding.subtype (· ∈ S)) = T ∧ G₁.choice T₁ hT₁ = s(⟨x, hx⟩, ⟨y, hy⟩)
  isLink_symm _ _ := ⟨fun _ _ ⟨hx, hy, T₁, hT₁, hm, hc⟩ ↦
    ⟨hy, hx, T₁, hT₁, hm, hc.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    obtain ⟨_, _, T₁, _, hm₁, hc₁⟩ := h₁; obtain ⟨_, _, T₂, _, hm₂, hc₂⟩ := h₂
    have hT := Finset.map_inj.mp (hm₁.trans hm₂.symm)
    subst hT
    rcases Sym2.eq_iff.mp (hc₁.symm.trans hc₂) with ⟨hxv, _⟩ | ⟨hxw, _⟩
    · exact Or.inl (congrArg Subtype.val hxv)
    · exact Or.inr (congrArg Subtype.val hxw)
  edge_mem_iff_exists_isLink T := by
    classical
    refine ⟨fun ⟨hT, hsub⟩ ↦ ?_, fun ⟨_, _, _, _, T₁, hT₁, hm, _⟩ ↦ ?_⟩
    · have hm := map_subtype_eq_self hsub
      have hT₁ : (T.subtype (· ∈ S)).card = 3 := by
        rw [← Finset.card_map (Function.Embedding.subtype (· ∈ S)), hm]; exact hT
      generalize he : G₁.choice (T.subtype (· ∈ S)) hT₁ = e
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := e; exact ⟨x, y, hx, hy, T.subtype (· ∈ S), hT₁, hm, he⟩
    · refine ⟨by rw [← hm, Finset.card_map]; exact hT₁, fun v hv ↦ ?_⟩
      rw [← hm, Finset.mem_coe, Finset.mem_map] at hv
      obtain ⟨⟨w, hw⟩, _, rfl⟩ := hv; exact hw
  left_mem_of_isLink _ _ _ h := h.choose

@[simp] theorem liftSubGraph_vertexSet {V : Type*} (S : Set V) (G₁ : TCM S) :
    V(liftSubGraph S G₁) = S := rfl
@[simp] theorem liftSubGraph_edgeSet {V : Type*} (S : Set V) (G₁ : TCM S) :
    E(liftSubGraph S G₁) = {T : Finset V | T.card = 3 ∧ (T : Set V) ⊆ S} := rfl
@[simp] theorem liftSubGraph_isLink {V : Type*} (S : Set V) (G₁ : TCM S) (T : Finset V) (x y : V) :
    (liftSubGraph S G₁).IsLink T x y ↔
      ∃ (hx : x ∈ S) (hy : y ∈ S) (T₁ : Finset S) (hT₁ : T₁.card = 3),
        T₁.map (Function.Embedding.subtype (· ∈ S)) = T ∧
          G₁.choice T₁ hT₁ = s(⟨x, hx⟩, ⟨y, hy⟩) := Iff.rfl

private lemma cross_link_eq_or_eq {V : Type*} {V₁ V₂ : Set V} (hdisj : Disjoint V₁ V₂)
    {T : Set V} {x y v w : V} (hx : x ∈ V₁) (hy : y ∈ V₁) (hz : ∃ z ∈ V₂, T = {x, y, z})
    (hxy : x ≠ y)
    (h2 : (∃ z, v ∈ V₁ ∧ w ∈ V₁ ∧ z ∈ V₂ ∧ T = {v, w, z}) ∨
          (∃ u, u ∈ V₁ ∧ v ∈ V₂ ∧ w ∈ V₂ ∧ T = {u, v, w})) :
    x = v ∨ x = w := by
  rcases h2 with ⟨w₁, _, _, hw₁2, hs2⟩ | ⟨u₁, _, hv2, hw2, hs2⟩
  · rcases (hs2 ▸ hz.choose_spec.2 ▸ by simp : x ∈ ({v, w, w₁} : Set V)) with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hx (hdisj.notMem_of_mem_right hw₁2)
  · have hxm : x ∈ ({u₁, v, w} : Set V) := hs2 ▸ hz.choose_spec.2 ▸ by simp
    have hym : y ∈ ({u₁, v, w} : Set V) := hs2 ▸ hz.choose_spec.2 ▸ by simp
    rcases hxm with rfl | rfl | rfl
    · rcases hym with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact absurd hy (hdisj.notMem_of_mem_right hv2)
      · exact absurd hy (hdisj.notMem_of_mem_right hw2)
    · exact absurd hx (hdisj.notMem_of_mem_right hv2)
    · exact absurd hx (hdisj.notMem_of_mem_right hw2)

/-- The cross-triple multigraph on a disjoint bipartition `V₁ ⊔ V₂` of `V`. -/
@[expose] def crossTwoRecGraph {V : Type*} (V₁ V₂ : Set V) (hdisj : Disjoint V₁ V₂) :
    Graph V (Finset V) where
  vertexSet := Set.univ
  edgeSet := {T : Finset V | T.card = 3 ∧
    ((∃ x y w, x ∈ V₁ ∧ y ∈ V₁ ∧ w ∈ V₂ ∧ x ≠ y ∧ (T : Set V) = {x, y, w}) ∨
     (∃ u x y, u ∈ V₁ ∧ x ∈ V₂ ∧ y ∈ V₂ ∧ x ≠ y ∧ (T : Set V) = {u, x, y}))}
  IsLink T x y := T.card = 3 ∧
    ((∃ w, x ∈ V₁ ∧ y ∈ V₁ ∧ w ∈ V₂ ∧ x ≠ y ∧ (T : Set V) = {x, y, w}) ∨
     (∃ u, u ∈ V₁ ∧ x ∈ V₂ ∧ y ∈ V₂ ∧ x ≠ y ∧ (T : Set V) = {u, x, y}))
  isLink_symm _ _ := ⟨fun x y ⟨hT, h⟩ ↦ ⟨hT, h.elim
    (fun ⟨w, hx, hy, hw, hne, hset⟩ ↦ Or.inl ⟨w, hy, hx, hw, hne.symm, by
      rw [hset]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩)
    (fun ⟨u, hu, hx, hy, hne, hset⟩ ↦ Or.inr ⟨u, hu, hy, hx, hne.symm, by
      rw [hset]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩)⟩⟩
  eq_or_eq_of_isLink_of_isLink T x y v w h₁ h₂ := by
    rcases h₁ with ⟨_, ⟨w₀, hx1, hy1, hw₀2, hxy, hs1⟩ | ⟨u₀, hu₀1, hx2, hy2, hxy, hs1⟩⟩
    · exact cross_link_eq_or_eq hdisj hx1 hy1 ⟨w₀, hw₀2, hs1⟩ hxy
        (h₂.2.imp (fun ⟨w₁, hv1, hw1, hw₁2, _, hs2⟩ ↦ ⟨w₁, hv1, hw1, hw₁2, hs2⟩)
          (fun ⟨u₁, hu₁1, hv2, hw2, _, hs2⟩ ↦ ⟨u₁, hu₁1, hv2, hw2, hs2⟩))
    · have hs1' : (T : Set V) = {x, y, u₀} := by
        rw [hs1]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact cross_link_eq_or_eq hdisj.symm hx2 hy2 ⟨u₀, hu₀1, hs1'⟩ hxy
        (h₂.2.symm.imp
          (fun ⟨u₁, hu₁1, hv2, hw2, _, hs2⟩ ↦ ⟨u₁, hv2, hw2, hu₁1, by
            rw [hs2]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩)
          (fun ⟨w₁, hv1, hw1, hw₁2, _, hs2⟩ ↦ ⟨w₁, hw₁2, hv1, hw1, by
            rw [hs2]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩))
  edge_mem_iff_exists_isLink T :=
    ⟨fun ⟨hT, h⟩ ↦ h.elim (fun ⟨x, y, w, h⟩ ↦ ⟨x, y, hT, Or.inl ⟨w, h⟩⟩)
        (fun ⟨u, x, y, h⟩ ↦ ⟨x, y, hT, Or.inr ⟨u, h⟩⟩),
     fun ⟨x, y, hT, h⟩ ↦ h.elim (fun ⟨w, h⟩ ↦ ⟨hT, Or.inl ⟨x, y, w, h⟩⟩)
        (fun ⟨u, h⟩ ↦ ⟨hT, Or.inr ⟨u, x, y, h⟩⟩)⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp] theorem crossTwoRecGraph_vertexSet {V : Type*} (V₁ V₂ : Set V) (hdisj : Disjoint V₁ V₂) :
    V(crossTwoRecGraph V₁ V₂ hdisj) = Set.univ := rfl
@[simp] theorem crossTwoRecGraph_isLink {V : Type*} (V₁ V₂ : Set V) (hdisj : Disjoint V₁ V₂)
    (T : Finset V) (x y : V) :
    (crossTwoRecGraph V₁ V₂ hdisj).IsLink T x y ↔ T.card = 3 ∧
      ((∃ w, x ∈ V₁ ∧ y ∈ V₁ ∧ w ∈ V₂ ∧ x ≠ y ∧ (T : Set V) = {x, y, w}) ∨
       (∃ u, u ∈ V₁ ∧ x ∈ V₂ ∧ y ∈ V₂ ∧ x ≠ y ∧ (T : Set V) = {u, x, y})) := Iff.rfl

private lemma triple_split_cases {V : Type*} (V₁ V₂ : Set V) (huniv : V₁ ∪ V₂ = Set.univ)
    {T : Finset V} (hT : T.card = 3) :
    (T : Set V) ⊆ V₁ ∨ (T : Set V) ⊆ V₂ ∨
      (∃ x y w, x ∈ V₁ ∧ y ∈ V₁ ∧ w ∈ V₂ ∧ x ≠ y ∧ (T : Set V) = {x, y, w}) ∨
      (∃ u x y, u ∈ V₁ ∧ x ∈ V₂ ∧ y ∈ V₂ ∧ x ≠ y ∧ (T : Set V) = {u, x, y}) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT
  have ha : a ∈ V₁ ∨ a ∈ V₂ := by simpa [← huniv] using Set.mem_univ a
  have hb : b ∈ V₁ ∨ b ∈ V₂ := by simpa [← huniv] using Set.mem_univ b
  have hc : c ∈ V₁ ∨ c ∈ V₂ := by simpa [← huniv] using Set.mem_univ c
  have hsub (S : Set V) : ∀ {p q r : V}, p ∈ S → q ∈ S → r ∈ S →
      (({p, q, r} : Finset V) : Set V) ⊆ S := fun hp hq hr z hz ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2 <;> rcases hc with hc1 | hc2
  · exact Or.inl (hsub V₁ ha1 hb1 hc1)
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, c, ha1, hb1, hc2, hab, by simp⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨a, c, b, ha1, hc1, hb2, hac, by
      ext z; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, b, c, ha1, hb2, hc2, hbc, by simp⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨b, c, a, hb1, hc1, ha2, hbc, by
      ext z; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨b, a, c, hb1, ha2, hc2, hac, by
      ext z; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c, a, b, hc1, ha2, hb2, hab, by
      ext z; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto⟩))
  · exact Or.inr (Or.inl (hsub V₂ ha2 hb2 hc2))

theorem isTwoRecursive_iff_graph_union {V : Type u} [Finite V] (G : TCM V)
    (hcard : 3 ≤ Nat.card V) :
    G.IsTwoRecursive ↔
      ∃ (V₁ V₂ : Set V) (_ : V₁.Nonempty) (_ : V₂.Nonempty) (hdisj : Disjoint V₁ V₂)
        (_ : V₁ ∪ V₂ = Set.univ) (G₁ : TCM V₁) (G₂ : TCM V₂),
        G₁.IsTwoRecursive ∧ G₂.IsTwoRecursive ∧
        ∃ (h₁₂ : (liftSubGraph V₁ G₁).Compatible (liftSubGraph V₂ G₂))
          (h₁₃ : (liftSubGraph V₁ G₁).Compatible (crossTwoRecGraph V₁ V₂ hdisj))
          (h₂₃ : (liftSubGraph V₂ G₂).Compatible (crossTwoRecGraph V₁ V₂ hdisj)),
          Disjoint E(liftSubGraph V₁ G₁) E(liftSubGraph V₂ G₂) ∧
          Disjoint E(liftSubGraph V₁ G₁) E(crossTwoRecGraph V₁ V₂ hdisj) ∧
          Disjoint E(liftSubGraph V₂ G₂) E(crossTwoRecGraph V₁ V₂ hdisj) ∧
          (h₁₂.union_compatible h₁₃ h₂₃).union = G.toGraph := by
  constructor
  · intro hrec; cases hrec with
    | base hle => omega
    | split _ _ V₁ V₂ hV₁ hV₂ hdisj huniv h1 h2 hl hr =>
      let G₁ := G.restrict V₁; let G₂ := G.restrict V₂
      let H₁ := liftSubGraph V₁ G₁; let H₂ := liftSubGraph V₂ G₂
      let H₃ := crossTwoRecGraph V₁ V₂ hdisj
      have hd12 : Disjoint E(H₁) E(H₂) := Set.disjoint_left.mpr fun T ⟨hT, hs1⟩ ⟨_, hs2⟩ ↦ by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        exact hdisj.notMem_of_mem_left (hs1 hv) (hs2 hv)
      have hd13 : Disjoint E(H₁) E(H₃) := Set.disjoint_left.mpr fun T ⟨_, hs1⟩ ⟨_, h3⟩ ↦ by
        rcases h3 with ⟨_, _, w, _, _, hw2, _, hs⟩ | ⟨_, x, _, _, hx2, _, _, hs⟩
        · exact hdisj.notMem_of_mem_left (hs1 (by rw [hs]; simp)) hw2
        · exact hdisj.notMem_of_mem_left (hs1 (by rw [hs]; simp)) hx2
      have hd23 : Disjoint E(H₂) E(H₃) := Set.disjoint_left.mpr fun T ⟨_, hs2⟩ ⟨_, h3⟩ ↦ by
        rcases h3 with ⟨x, _, _, hx1, _, _, _, hs⟩ | ⟨u, _, _, hu1, _, _, _, hs⟩
        · exact hdisj.notMem_of_mem_left hx1 (hs2 (by rw [hs]; simp))
        · exact hdisj.notMem_of_mem_left hu1 (hs2 (by rw [hs]; simp))
      have h₁₂ := Graph.Compatible.of_disjoint_edgeSet hd12
      have h₁₃ := Graph.Compatible.of_disjoint_edgeSet hd13
      have h₂₃ := Graph.Compatible.of_disjoint_edgeSet hd23
      refine ⟨V₁, V₂, hV₁, hV₂, hdisj, huniv, G₁, G₂, h1, h2, h₁₂, h₁₃, h₂₃,
        hd12, hd13, hd23, Graph.ext (by simp [H₁, H₂]) fun T x y ↦ ?_⟩
      simp only [Graph.Compatible.union_isLink, toGraph_isLink, H₁, H₂]
      constructor
      · rintro ((⟨_, _, T₁, hT₁, hm, hch⟩ | ⟨_, _, T₂, hT₂, hm, hch⟩) | ⟨hT, h3⟩)
        · refine ⟨by rw [← hm, Finset.card_map]; exact hT₁, ?_⟩
          rw [restrict_choice_eq_iff] at hch; subst hm; exact hch
        · refine ⟨by rw [← hm, Finset.card_map]; exact hT₂, ?_⟩
          rw [restrict_choice_eq_iff] at hch; subst hm; exact hch
        · refine ⟨hT, ?_⟩
          rcases h3 with ⟨w, hx1, hy1, hw2, hne, hs⟩ | ⟨u, hu1, hx2, hy2, hne, hs⟩
          · exact hl T hT x y w (by rw [← Finset.mem_coe, hs]; simp)
              (by rw [← Finset.mem_coe, hs]; simp) (by rw [← Finset.mem_coe, hs]; simp)
              hx1 hy1 hw2 hne
          · exact hr T hT u x y (by rw [← Finset.mem_coe, hs]; simp)
              (by rw [← Finset.mem_coe, hs]; simp) (by rw [← Finset.mem_coe, hs]; simp)
              hu1 hx2 hy2 hne
      · rintro ⟨hT, hch⟩; classical
        rcases triple_split_cases V₁ V₂ huniv hT with
          hs1 | hs2 | ⟨u, v, w, hu1, hv1, hw2, huv, hs⟩ | ⟨u, v, w, hu1, hv2, hw2, hvw, hs⟩
        · left; left; have hm := map_subtype_eq_self hs1
          have hT₁ : (T.subtype (· ∈ V₁)).card = 3 := by
            rw [← Finset.card_map (Function.Embedding.subtype (· ∈ V₁)), hm]; exact hT
          refine ⟨hs1 (G.choice_mem T hT x (hch ▸ Sym2.mem_mk_left x y)),
            hs1 (G.choice_mem T hT y (hch ▸ Sym2.mem_mk_right x y)), T.subtype (· ∈ V₁), hT₁, hm,
            ?_⟩
          rw [restrict_choice_eq_iff, G.choice_eq_of_eq _ hT hm]; exact hch
        · left; right; have hm := map_subtype_eq_self hs2
          have hT₂ : (T.subtype (· ∈ V₂)).card = 3 := by
            rw [← Finset.card_map (Function.Embedding.subtype (· ∈ V₂)), hm]; exact hT
          refine ⟨hs2 (G.choice_mem T hT x (hch ▸ Sym2.mem_mk_left x y)),
            hs2 (G.choice_mem T hT y (hch ▸ Sym2.mem_mk_right x y)), T.subtype (· ∈ V₂), hT₂, hm,
            ?_⟩
          rw [restrict_choice_eq_iff, G.choice_eq_of_eq _ hT hm]; exact hch
        · right; refine ⟨hT, Or.inl ?_⟩
          have huv_ch := hl T hT u v w (by rw [← Finset.mem_coe, hs]; simp)
            (by rw [← Finset.mem_coe, hs]; simp) (by rw [← Finset.mem_coe, hs]; simp)
            hu1 hv1 hw2 huv
          rcases Sym2.eq_iff.mp (hch.symm.trans huv_ch) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨w, hu1, hv1, hw2, huv, hs⟩
          · exact ⟨w, hv1, hu1, hw2, huv.symm, by
              rw [hs]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
        · right; refine ⟨hT, Or.inr ?_⟩
          have hvw_ch := hr T hT u v w (by rw [← Finset.mem_coe, hs]; simp)
            (by rw [← Finset.mem_coe, hs]; simp) (by rw [← Finset.mem_coe, hs]; simp)
            hu1 hv2 hw2 hvw
          rcases Sym2.eq_iff.mp (hch.symm.trans hvw_ch) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨u, hu1, hv2, hw2, hvw, hs⟩
          · exact ⟨u, hu1, hw2, hv2, hvw.symm, by
              rw [hs]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
  · rintro ⟨V₁, V₂, hV₁, hV₂, hdisj, huniv, G₁, G₂, h1, h2, h₁₂, h₁₃, h₂₃, _, _, _, hunion⟩
    have hlink : ∀ T x y, ((h₁₂.union_compatible h₁₃ h₂₃).union).IsLink T x y ↔
        G.toGraph.IsLink T x y := fun T x y ↦ by rw [hunion]
    have hres1 : G.restrict V₁ = G₁ := ext fun T₁ hT₁ ↦ by
      generalize he : G₁.choice T₁ hT₁ = e; obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := e
      rw [restrict_choice_eq_iff]
      have hU : ((h₁₂.union_compatible h₁₃ h₂₃).union).IsLink
          (T₁.map (Function.Embedding.subtype (· ∈ V₁))) x y := by
        simp only [Graph.Compatible.union_isLink]; left; left; exact ⟨hx, hy, T₁, hT₁, rfl, he⟩
      exact ((hlink _ x y).mp hU).2
    have hres2 : G.restrict V₂ = G₂ := ext fun T₂ hT₂ ↦ by
      generalize he : G₂.choice T₂ hT₂ = e; obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := e
      rw [restrict_choice_eq_iff]
      have hU : ((h₁₂.union_compatible h₁₃ h₂₃).union).IsLink
          (T₂.map (Function.Embedding.subtype (· ∈ V₂))) x y := by
        simp only [Graph.Compatible.union_isLink]; left; right; exact ⟨hx, hy, T₂, hT₂, rfl, he⟩
      exact ((hlink _ x y).mp hU).2
    refine IsTwoRecursive.split hcard G V₁ V₂ hV₁ hV₂ hdisj huniv (hres1 ▸ h1) (hres2 ▸ h2) ?_ ?_
    · intro T hT u v w huT hvT hwT hu1 hv1 hw2 huv; classical
      have hset : (T : Set V) = {u, v, w} := by
        rw [eq_triple_of_mem hT huT hvT hwT huv (fun h ↦ hdisj.notMem_of_mem_left (h ▸ hu1) hw2)
          (fun h ↦ hdisj.notMem_of_mem_left (h ▸ hv1) hw2)]; simp
      have hU : ((h₁₂.union_compatible h₁₃ h₂₃).union).IsLink T u v := by
        rw [Graph.Compatible.union_isLink]; right; exact ⟨hT, Or.inl ⟨w, hu1, hv1, hw2, huv, hset⟩⟩
      exact ((hlink T u v).mp hU).2
    · intro T hT u v w huT hvT hwT hu1 hv2 hw2 hvw; classical
      have hset : (T : Set V) = {u, v, w} := by
        rw [eq_triple_of_mem hT huT hvT hwT (fun h ↦ hdisj.notMem_of_mem_left hu1 (h ▸ hv2))
          (fun h ↦ hdisj.notMem_of_mem_left hu1 (h ▸ hw2)) hvw]; simp
      have hU : ((h₁₂.union_compatible h₁₃ h₂₃).union).IsLink T v w := by
        rw [Graph.Compatible.union_isLink]; right
        exact ⟨hT, Or.inr ⟨u, hu1, hv2, hw2, hvw, hset⟩⟩
      exact ((hlink T v w).mp hU).2

private noncomputable def pairChoiceOfCardTwo {V : Type*} (S : Finset V) (hS : S.card = 2) :
    {e : Sym2 V // (∀ v ∈ e, v ∈ S) ∧ ¬ e.IsDiag} := by
  classical
  have hex := Finset.card_eq_two.mp hS
  have hEq : S = {hex.choose, hex.choose_spec.choose} := hex.choose_spec.choose_spec.2
  have hmem₁ : hex.choose ∈ S :=
    (congrArg (fun T : Finset V ↦ hex.choose ∈ T) hEq).mpr (Finset.mem_insert_self _ _)
  have hmem₂ : hex.choose_spec.choose ∈ S :=
    (congrArg (fun T : Finset V ↦ hex.choose_spec.choose ∈ T) hEq).mpr
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine ⟨s(hex.choose, hex.choose_spec.choose), fun v hv ↦ ?_,
    by simpa [Sym2.mk_isDiag_iff] using hex.choose_spec.choose_spec.1⟩
  rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption

private lemma card_filter_compl_two {V : Type*} {V₁ V₂ : Set V}
    [DecidablePred (· ∈ V₁)] [DecidablePred (· ∈ V₂)]
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Set.univ) {T : Finset V} (hT : T.card = 3)
    (h1 : ¬ ∀ v ∈ T, v ∈ V₁) (h2 : ¬ ∀ v ∈ T, v ∈ V₂) (hc1 : (T.filter (· ∈ V₁)).card ≠ 2) :
    (T.filter (· ∈ V₂)).card = 2 := by
  classical
  have hpart : (T.filter (· ∈ V₁)).card + (T.filter (· ∈ V₂)).card = T.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext z; have hz : z ∈ V₁ ∨ z ∈ V₂ := by simpa [← huniv] using Set.mem_univ z
      simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; exact fun z h₁ h₂ ↦
        hdisj.notMem_of_mem_left (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hp1 : 0 < (T.filter (· ∈ V₁)).card := Finset.card_pos.mpr (by
    push Not at h2; obtain ⟨z, hzT, hz2⟩ := h2
    exact ⟨z, Finset.mem_filter.mpr ⟨hzT, (huniv ▸ Set.mem_univ z).resolve_right hz2⟩⟩)
  have hp2 : 0 < (T.filter (· ∈ V₂)).card := Finset.card_pos.mpr (by
    push Not at h1; obtain ⟨z, hzT, hz1⟩ := h1
    exact ⟨z, Finset.mem_filter.mpr ⟨hzT, (huniv ▸ Set.mem_univ z).resolve_left hz1⟩⟩)
  omega

private noncomputable def joinChoiceAux {V : Type*} (V₁ V₂ : Set V) (hdisj : Disjoint V₁ V₂)
    (huniv : V₁ ∪ V₂ = Set.univ) (G₁ : TCM V₁) (G₂ : TCM V₂)
    (T : Finset V) (hT : T.card = 3) :
    {e : Sym2 V // (∀ v ∈ e, v ∈ T) ∧ ¬ e.IsDiag} := by
  classical
  by_cases h1 : ∀ v ∈ T, v ∈ V₁
  · have hm := map_subtype_eq_self h1
    have hT₁ : (T.subtype (· ∈ V₁)).card = 3 := by
      rw [← Finset.card_map (Function.Embedding.subtype (· ∈ V₁)), hm]; exact hT
    refine ⟨(G₁.choice (T.subtype (· ∈ V₁)) hT₁).map Subtype.val, ?_, ?_⟩
    · intro v hv; rw [Sym2.mem_map] at hv; obtain ⟨w, hw, rfl⟩ := hv
      exact Finset.mem_subtype.mp (G₁.choice_mem _ _ w hw)
    · rw [Sym2.isDiag_map Subtype.val_injective]; exact G₁.not_isDiag _ _
  · by_cases h2 : ∀ v ∈ T, v ∈ V₂
    · have hm := map_subtype_eq_self h2
      have hT₂ : (T.subtype (· ∈ V₂)).card = 3 := by
        rw [← Finset.card_map (Function.Embedding.subtype (· ∈ V₂)), hm]; exact hT
      refine ⟨(G₂.choice (T.subtype (· ∈ V₂)) hT₂).map Subtype.val, ?_, ?_⟩
      · intro v hv; rw [Sym2.mem_map] at hv; obtain ⟨w, hw, rfl⟩ := hv
        exact Finset.mem_subtype.mp (G₂.choice_mem _ _ w hw)
      · rw [Sym2.isDiag_map Subtype.val_injective]; exact G₂.not_isDiag _ _
    · by_cases hc1 : (T.filter (· ∈ V₁)).card = 2
      · let p := pairChoiceOfCardTwo (T.filter (· ∈ V₁)) hc1
        exact ⟨p.1, fun v hv ↦ (Finset.mem_filter.mp (p.2.1 v hv)).1, p.2.2⟩
      · let p := pairChoiceOfCardTwo (T.filter (· ∈ V₂))
          (card_filter_compl_two hdisj huniv hT h1 h2 hc1)
        exact ⟨p.1, fun v hv ↦ (Finset.mem_filter.mp (p.2.1 v hv)).1, p.2.2⟩

/-- Construct a TCM on `V` by combining `G₁` on `V₁`, `G₂` on `V₂`, and the 2-recursive cross
choices across the disjoint bipartition `V₁ ⊔ V₂ = Set.univ`. -/
noncomputable def joinTwoRec {V : Type*} (V₁ V₂ : Set V) (hdisj : Disjoint V₁ V₂)
    (huniv : V₁ ∪ V₂ = Set.univ) (G₁ : TCM V₁) (G₂ : TCM V₂) : TCM V where
  choice T hT := (joinChoiceAux V₁ V₂ hdisj huniv G₁ G₂ T hT).1
  choice_mem T hT := (joinChoiceAux V₁ V₂ hdisj huniv G₁ G₂ T hT).2.1
  not_isDiag T hT := (joinChoiceAux V₁ V₂ hdisj huniv G₁ G₂ T hT).2.2

private lemma sym2_eq_of_mem_pair {V : Type*} [DecidableEq V] {e : Sym2 V} {S : Finset V}
    {a b : V} (hS : S = {a, b}) (hmem : ∀ v ∈ e, v ∈ S) (hnd : ¬ e.IsDiag) :
    e = s(a, b) := by
  induction e using Sym2.ind with | _ c d =>
    have hcd : c ≠ d := Sym2.mk_isDiag_iff.not.mp hnd
    have hc : c ∈ ({a, b} : Finset V) := hS ▸ hmem c (Sym2.mem_mk_left c d)
    have hd : d ∈ ({a, b} : Finset V) := hS ▸ hmem d (Sym2.mem_mk_right c d)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
      first | exact absurd rfl hcd | rfl | exact Sym2.eq_swap

theorem joinTwoRec_choice_left {V : Type*} (V₁ V₂ : Set V) (hdisj : Disjoint V₁ V₂)
    (huniv : V₁ ∪ V₂ = Set.univ) (G₁ : TCM V₁) (G₂ : TCM V₂)
    {T : Finset V} (hT : T.card = 3) {u v w : V}
    (hu : u ∈ T) (hv : v ∈ T) (hw : w ∈ T)
    (hu1 : u ∈ V₁) (hv1 : v ∈ V₁) (hw2 : w ∈ V₂) (huv : u ≠ v) :
    (joinTwoRec V₁ V₂ hdisj huniv G₁ G₂).choice T hT = s(u, v) := by
  classical
  have hnot1 : ¬ (∀ x ∈ T, x ∈ V₁) := fun h ↦ hdisj.notMem_of_mem_left (h w hw) hw2
  have hnot2 : ¬ (∀ x ∈ T, x ∈ V₂) := fun h ↦ hdisj.notMem_of_mem_left hu1 (h u hu)
  have hTeq := eq_triple_of_mem hT hu hv hw huv
    (fun h ↦ hdisj.notMem_of_mem_left (h ▸ hu1) hw2)
    (fun h ↦ hdisj.notMem_of_mem_left (h ▸ hv1) hw2)
  have hfilt : T.filter (· ∈ V₁) = {u, v} := by
    ext x; rw [Finset.mem_filter, hTeq]; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hx, hx1⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hx1 (hdisj.notMem_of_mem_right hw2)
    · rcases hx with rfl | rfl <;> [exact ⟨Or.inl rfl, hu1⟩; exact ⟨Or.inr (Or.inl rfl), hv1⟩]
  have hc1 : (T.filter (· ∈ V₁)).card = 2 := by rw [hfilt, Finset.card_pair huv]
  change (joinChoiceAux V₁ V₂ hdisj huniv G₁ G₂ T hT).1 = s(u, v)
  dsimp [joinChoiceAux]
  simp only [hnot1, ↓reduceDIte, hnot2, hc1]
  set p := pairChoiceOfCardTwo (T.filter (· ∈ V₁)) hc1
  exact sym2_eq_of_mem_pair hfilt p.2.1 p.2.2

theorem joinTwoRec_choice_right {V : Type*} (V₁ V₂ : Set V) (hdisj : Disjoint V₁ V₂)
    (huniv : V₁ ∪ V₂ = Set.univ) (G₁ : TCM V₁) (G₂ : TCM V₂)
    {T : Finset V} (hT : T.card = 3) {u v w : V}
    (hu : u ∈ T) (hv : v ∈ T) (hw : w ∈ T)
    (hu1 : u ∈ V₁) (hv2 : v ∈ V₂) (hw2 : w ∈ V₂) (hvw : v ≠ w) :
    (joinTwoRec V₁ V₂ hdisj huniv G₁ G₂).choice T hT = s(v, w) := by
  classical
  have hnot1 : ¬ (∀ x ∈ T, x ∈ V₁) := fun h ↦ hdisj.notMem_of_mem_left (h v hv) hv2
  have hnot2 : ¬ (∀ x ∈ T, x ∈ V₂) := fun h ↦ hdisj.notMem_of_mem_left hu1 (h u hu)
  have hTeq := eq_triple_of_mem hT hu hv hw (fun h ↦ hdisj.notMem_of_mem_left hu1 (h ▸ hv2))
    (fun h ↦ hdisj.notMem_of_mem_left hu1 (h ▸ hw2)) hvw
  have hfilt1 : T.filter (· ∈ V₁) = {u} := by
    ext x; rw [Finset.mem_filter, hTeq]; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hx, hx1⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with rfl | rfl | rfl
      · rfl
      · exact absurd hx1 (hdisj.notMem_of_mem_right hv2)
      · exact absurd hx1 (hdisj.notMem_of_mem_right hw2)
    · subst hx; exact ⟨Or.inl rfl, hu1⟩
  have hnc1 : (T.filter (· ∈ V₁)).card ≠ 2 := by rw [hfilt1]; simp
  have hfilt2 : T.filter (· ∈ V₂) = {v, w} := by
    ext x; rw [Finset.mem_filter, hTeq]; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hx, hx2⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with rfl | rfl | rfl
      · exact absurd hu1 (hdisj.notMem_of_mem_right hx2)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases hx with rfl | rfl <;>
        [exact ⟨Or.inr (Or.inl rfl), hv2⟩; exact ⟨Or.inr (Or.inr rfl), hw2⟩]
  change (joinChoiceAux V₁ V₂ hdisj huniv G₁ G₂ T hT).1 = s(v, w)
  dsimp [joinChoiceAux]
  simp only [hnot1, ↓reduceDIte, hnot2, hnc1]
  set p := pairChoiceOfCardTwo (T.filter (· ∈ V₂))
    (card_filter_compl_two hdisj huniv hT hnot1 hnot2 hnc1)
  exact sym2_eq_of_mem_pair hfilt2 p.2.1 p.2.2

@[simp]
theorem restrict_joinTwoRec_left {V : Type*} (V₁ V₂ : Set V) (hdisj : Disjoint V₁ V₂)
    (huniv : V₁ ∪ V₂ = Set.univ) (G₁ : TCM V₁) (G₂ : TCM V₂) :
    (joinTwoRec V₁ V₂ hdisj huniv G₁ G₂).restrict V₁ = G₁ := by
  classical
  refine ext fun T₁ hT₁ ↦ ?_
  apply Sym2.map.injective Subtype.val_injective
  have hm := map_comap_choice (Function.Embedding.subtype (· ∈ V₁))
    (joinTwoRec V₁ V₂ hdisj huniv G₁ G₂) T₁ hT₁
  change Sym2.map Subtype.val _ = _ at hm
  rw [restrict_def, hm]
  have h1 : ∀ v ∈ T₁.map (Function.Embedding.subtype (· ∈ V₁)), v ∈ V₁ := by
    intro v hv; obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_map.mp hv; exact hw
  change (joinChoiceAux V₁ V₂ hdisj huniv G₁ G₂
    (T₁.map (Function.Embedding.subtype (· ∈ V₁))) _).1 = _
  dsimp [joinChoiceAux]
  split_ifs
  dsimp only
  congr 1; apply G₁.choice_eq_of_eq _ _
  ext ⟨w, hw⟩
  simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨a, _, haT, haeq⟩ ↦ haeq ▸ haT, fun h ↦ ⟨w, hw, h, rfl⟩⟩

@[simp]
theorem restrict_joinTwoRec_right {V : Type*} (V₁ V₂ : Set V) (hdisj : Disjoint V₁ V₂)
    (huniv : V₁ ∪ V₂ = Set.univ) (G₁ : TCM V₁) (G₂ : TCM V₂) :
    (joinTwoRec V₁ V₂ hdisj huniv G₁ G₂).restrict V₂ = G₂ := by
  classical
  refine ext fun T₂ hT₂ ↦ ?_
  apply Sym2.map.injective Subtype.val_injective
  have hm := map_comap_choice (Function.Embedding.subtype (· ∈ V₂))
    (joinTwoRec V₁ V₂ hdisj huniv G₁ G₂) T₂ hT₂
  change Sym2.map Subtype.val _ = _ at hm
  rw [restrict_def, hm]
  have hnot1 : ¬ (∀ v ∈ T₂.map (Function.Embedding.subtype (· ∈ V₂)), v ∈ V₁) := by
    intro h; obtain ⟨⟨w, hw⟩, hwT⟩ := Finset.card_pos.mp (by omega : 0 < T₂.card)
    exact hdisj.notMem_of_mem_left (h w (Finset.mem_map_of_mem _ hwT)) hw
  have h2 : ∀ v ∈ T₂.map (Function.Embedding.subtype (· ∈ V₂)), v ∈ V₂ := by
    intro v hv; obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_map.mp hv; exact hw
  change (joinChoiceAux V₁ V₂ hdisj huniv G₁ G₂
    (T₂.map (Function.Embedding.subtype (· ∈ V₂))) _).1 = _
  dsimp [joinChoiceAux]
  split_ifs
  dsimp only
  congr 1; apply G₂.choice_eq_of_eq _ _
  ext ⟨w, hw⟩
  simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨a, _, haT, haeq⟩ ↦ haeq ▸ haT, fun h ↦ ⟨w, hw, h, rfl⟩⟩

theorem joinTwoRec_comm {V : Type*} (V₁ V₂ : Set V) (hdisj : Disjoint V₁ V₂)
    (huniv : V₁ ∪ V₂ = Set.univ) (G₁ : TCM V₁) (G₂ : TCM V₂) :
    joinTwoRec V₁ V₂ hdisj huniv G₁ G₂ =
      joinTwoRec V₂ V₁ hdisj.symm (Set.union_comm V₁ V₂ ▸ huniv) G₂ G₁ := by
  let G := joinTwoRec V₁ V₂ hdisj huniv G₁ G₂
  let G' := joinTwoRec V₂ V₁ hdisj.symm (Set.union_comm V₁ V₂ ▸ huniv) G₂ G₁
  refine ext fun T hT ↦ ?_; classical
  rcases triple_split_cases V₁ V₂ huniv hT with
    h1 | h2 | ⟨u, v, w, hu1, hv1, hw2, huv, hs⟩ | ⟨u, v, w, hu1, hv2, hw2, hvw, hs⟩
  · have hm := map_subtype_eq_self h1
    have hT₁ : (T.subtype (· ∈ V₁)).card = 3 := by
      rw [← Finset.card_map (Function.Embedding.subtype (· ∈ V₁)), hm]; exact hT
    have hL := congrArg (Sym2.map Subtype.val)
      (congrArg (fun H : TCM V₁ ↦ H.choice (T.subtype (· ∈ V₁)) hT₁)
        (restrict_joinTwoRec_left V₁ V₂ hdisj huniv G₁ G₂))
    have hR := congrArg (Sym2.map Subtype.val)
      (congrArg (fun H : TCM V₁ ↦ H.choice (T.subtype (· ∈ V₁)) hT₁)
        (restrict_joinTwoRec_right V₂ V₁ hdisj.symm (Set.union_comm V₁ V₂ ▸ huniv) G₂ G₁))
    have hmL := G.map_comap_choice (Function.Embedding.subtype (· ∈ V₁)) (T.subtype (· ∈ V₁)) hT₁
    have hmR := G'.map_comap_choice (Function.Embedding.subtype (· ∈ V₁)) (T.subtype (· ∈ V₁)) hT₁
    change Sym2.map Subtype.val _ = _ at hmL hmR
    rw [hmL, G.choice_eq_of_eq _ hT hm] at hL
    rw [hmR, G'.choice_eq_of_eq _ hT hm] at hR
    exact hL.trans hR.symm
  · have hm := map_subtype_eq_self h2
    have hT₂ : (T.subtype (· ∈ V₂)).card = 3 := by
      rw [← Finset.card_map (Function.Embedding.subtype (· ∈ V₂)), hm]; exact hT
    have hL := congrArg (Sym2.map Subtype.val)
      (congrArg (fun H : TCM V₂ ↦ H.choice (T.subtype (· ∈ V₂)) hT₂)
        (restrict_joinTwoRec_right V₁ V₂ hdisj huniv G₁ G₂))
    have hR := congrArg (Sym2.map Subtype.val)
      (congrArg (fun H : TCM V₂ ↦ H.choice (T.subtype (· ∈ V₂)) hT₂)
        (restrict_joinTwoRec_left V₂ V₁ hdisj.symm (Set.union_comm V₁ V₂ ▸ huniv) G₂ G₁))
    have hmL := G.map_comap_choice (Function.Embedding.subtype (· ∈ V₂)) (T.subtype (· ∈ V₂)) hT₂
    have hmR := G'.map_comap_choice (Function.Embedding.subtype (· ∈ V₂)) (T.subtype (· ∈ V₂)) hT₂
    change Sym2.map Subtype.val _ = _ at hmL hmR
    rw [hmL, G.choice_eq_of_eq _ hT hm] at hL
    rw [hmR, G'.choice_eq_of_eq _ hT hm] at hR
    exact hL.trans hR.symm
  · have huT : u ∈ T := by rw [← Finset.mem_coe, hs]; simp
    have hvT : v ∈ T := by rw [← Finset.mem_coe, hs]; simp
    have hwT : w ∈ T := by rw [← Finset.mem_coe, hs]; simp
    rw [joinTwoRec_choice_left _ _ _ _ _ _ hT huT hvT hwT hu1 hv1 hw2 huv,
      joinTwoRec_choice_right _ _ _ _ _ _ hT hwT huT hvT hw2 hu1 hv1 huv]
  · have huT : u ∈ T := by rw [← Finset.mem_coe, hs]; simp
    have hvT : v ∈ T := by rw [← Finset.mem_coe, hs]; simp
    have hwT : w ∈ T := by rw [← Finset.mem_coe, hs]; simp
    rw [joinTwoRec_choice_right _ _ _ _ _ _ hT huT hvT hwT hu1 hv2 hw2 hvw,
      joinTwoRec_choice_left _ _ _ _ _ _ hT hvT hwT huT hv2 hw2 hu1 hvw]

theorem isTwoRecursive_joinTwoRec {V : Type u} [Finite V] (hcard : 3 ≤ Nat.card V)
    (V₁ V₂ : Set V) (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty) (hdisj : Disjoint V₁ V₂)
    (huniv : V₁ ∪ V₂ = Set.univ) (G₁ : TCM V₁) (G₂ : TCM V₂)
    (h1 : G₁.IsTwoRecursive) (h2 : G₂.IsTwoRecursive) :
    (joinTwoRec V₁ V₂ hdisj huniv G₁ G₂).IsTwoRecursive := by
  refine IsTwoRecursive.split hcard _ V₁ V₂ hV₁ hV₂ hdisj huniv ?_ ?_ ?_ ?_
  · rwa [restrict_joinTwoRec_left]
  · rwa [restrict_joinTwoRec_right]
  · exact fun T hT u v w ↦ joinTwoRec_choice_left V₁ V₂ hdisj huniv G₁ G₂ hT
  · exact fun T hT u v w ↦ joinTwoRec_choice_right V₁ V₂ hdisj huniv G₁ G₂ hT

theorem exists_isTwoRecursive (V : Type u) [Finite V] : ∃ G : TCM V, G.IsTwoRecursive := by
  classical
  suffices h : ∀ n (W : Type u) [Finite W], Nat.card W = n → ∃ G : TCM W, G.IsTwoRecursive from
    h (Nat.card V) V rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ hn
    by_cases hle : n ≤ 2
    · obtain ⟨G⟩ := instNonempty W; exact ⟨G, isTwoRecursive_of_card_le_two (hn ▸ hle) G⟩
    · have h3 : 3 ≤ Nat.card W := by omega
      obtain ⟨⟨v₀⟩⟩ := Nat.card_pos_iff.mp (by omega : 0 < Nat.card W)
      let V₁ : Set W := {v₀}; let V₂ : Set W := {v₀}ᶜ
      have hV₂ : V₂.Nonempty := by
        have : Fintype W := Fintype.ofFinite W
        rw [Nat.card_eq_fintype_card] at h3
        have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        exact exists_ne v₀
      obtain ⟨G₁, hG₁⟩ := ih (Nat.card V₁)
        (hn ▸ card_subtype_lt_of_disjoint hV₂ disjoint_compl_right) V₁ rfl
      obtain ⟨G₂, hG₂⟩ := ih (Nat.card V₂)
        (hn ▸ card_subtype_lt_of_disjoint ⟨v₀, rfl⟩ disjoint_compl_left) V₂ rfl
      exact ⟨joinTwoRec V₁ V₂ disjoint_compl_right (Set.union_compl_self {v₀}) G₁ G₂,
        isTwoRecursive_joinTwoRec h3 V₁ V₂ ⟨v₀, rfl⟩ hV₂ disjoint_compl_right
          (Set.union_compl_self {v₀}) G₁ G₂ hG₁ hG₂⟩

private lemma map_triple_subtype {V : Type*} [DecidableEq V] (S : Set V)
    {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    ({⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} : Finset S).map (Function.Embedding.subtype (· ∈ S)) =
      {x, y, z} := by
  ext w; simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    Function.Embedding.coe_subtype, Subtype.exists]
  constructor
  · rintro ⟨a, ha, hm, rfl⟩
    rcases hm with hm | hm | hm
    · exact Or.inl (congrArg Subtype.val hm)
    · exact Or.inr (Or.inl (congrArg Subtype.val hm))
    · exact Or.inr (Or.inr (congrArg Subtype.val hm))
  · rintro (rfl | rfl | rfl)
    · exact ⟨w, hx, Or.inl rfl, rfl⟩
    · exact ⟨w, hy, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨w, hz, Or.inr (Or.inr rfl), rfl⟩

theorem edgeMult_joinTwoRec_left {V : Type*} [Finite V]
    (V₁ V₂ : Set V) (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Set.univ)
    (G₁ : TCM V₁) (G₂ : TCM V₂) {x y : V} (hx : x ∈ V₁) (hy : y ∈ V₁) (hxy : x ≠ y) :
    (joinTwoRec V₁ V₂ hdisj huniv G₁ G₂).edgeMult x y =
      G₁.edgeMult ⟨x, hx⟩ ⟨y, hy⟩ + V₂.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype V₁ := Fintype.ofFinite V₁
  have : Fintype V₂ := Fintype.ofFinite V₂
  let G := joinTwoRec V₁ V₂ hdisj huniv G₁ G₂
  have hV₂_card : V₂.ncard = V₂.toFinset.card := by simp
  rw [hV₂_card, G.edgeMult_eq_card_third hxy]
  let A := (Finset.univ \ {x, y}).filter fun z ↦
    if h : ({x, y, z} : Finset V).card = 3 then G.choice {x, y, z} h = s(x, y) else False
  have hsplit : A.card = (A.filter (· ∈ V₁)).card + (A.filter (· ∈ V₂)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext z; have hz : z ∈ V₁ ∨ z ∈ V₂ := by simpa [← huniv] using Set.mem_univ z
      simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; exact fun z h₁ h₂ ↦
        hdisj.notMem_of_mem_left (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  change A.card = _; rw [hsplit]; congr 1
  · have hx' : (⟨x, hx⟩ : V₁) ≠ ⟨y, hy⟩ := by simp [hxy]
    rw [G₁.edgeMult_eq_card_third hx']; symm
    refine Finset.card_bij (fun (z : V₁) _ ↦ z.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, not_or, true_and] at hz
      have h3sub := card_triple_insert hx' (Subtype.coe_ne_coe.mp hz.1.1)
        (Subtype.coe_ne_coe.mp hz.1.2)
      have hch := hz.2; simp only [h3sub, ↓reduceDIte] at hch
      have h3 := card_triple_insert hxy hz.1.1 hz.1.2
      have hres : (G.restrict V₁).choice {⟨x, hx⟩, ⟨y, hy⟩, z} h3sub =
          s(⟨x, hx⟩, ⟨y, hy⟩) := by
        rw [restrict_joinTwoRec_left]; exact hch
      rw [restrict_choice_eq_iff] at hres
      have hchG : G.choice {x, y, z.1} h3 = s(x, y) := by
        simpa [map_triple_subtype V₁ hx hy z.2] using hres
      simp only [Finset.mem_filter, A, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, not_or, hz.1.1, hz.1.2, not_false_eq_true, and_self, h3,
        ↓reduceDIte, hchG, z.2]
    · intro z hz
      simp only [Finset.mem_filter, A, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, not_or, true_and] at hz
      rcases hz with ⟨⟨⟨hzx, hzy⟩, hch⟩, hz1⟩
      have h3 := card_triple_insert hxy hzx hzy; simp only [h3, ↓reduceDIte] at hch
      have h3sub := card_triple_insert hx' (by simp [hzx] : (⟨z, hz1⟩ : V₁) ≠ ⟨x, hx⟩)
        (by simp [hzy] : (⟨z, hz1⟩ : V₁) ≠ ⟨y, hy⟩)
      have hch1 : G₁.choice {⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz1⟩} h3sub = s(⟨x, hx⟩, ⟨y, hy⟩) := by
        rw [← restrict_joinTwoRec_left V₁ V₂ hdisj huniv G₁ G₂, restrict_choice_eq_iff]
        simpa [map_triple_subtype V₁ hx hy hz1] using hch
      refine ⟨⟨z, hz1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, not_or, hzx, hzy, not_false_eq_true,
        and_self, h3sub, ↓reduceDIte, hch1]
  · congr 1; ext z
    simp only [Finset.mem_filter, A, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, not_or, true_and, Set.mem_toFinset]
    refine ⟨fun h ↦ h.2, fun hz2 ↦ ?_⟩
    have hzx : z ≠ x := fun h ↦ hdisj.notMem_of_mem_left (h ▸ hx) hz2
    have hzy : z ≠ y := fun h ↦ hdisj.notMem_of_mem_left (h ▸ hy) hz2
    have h3 := card_triple_insert hxy hzx hzy
    have hch := joinTwoRec_choice_left V₁ V₂ hdisj huniv G₁ G₂ h3 (by simp) (by simp) (by simp)
      hx hy hz2 hxy
    exact ⟨⟨⟨hzx, hzy⟩, by simp only [h3, ↓reduceDIte]; exact hch⟩, hz2⟩

theorem edgeMult_joinTwoRec_right {V : Type*} [Finite V]
    (V₁ V₂ : Set V) (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Set.univ)
    (G₁ : TCM V₁) (G₂ : TCM V₂) {x y : V} (hx : x ∈ V₂) (hy : y ∈ V₂) (hxy : x ≠ y) :
    (joinTwoRec V₁ V₂ hdisj huniv G₁ G₂).edgeMult x y =
      G₂.edgeMult ⟨x, hx⟩ ⟨y, hy⟩ + V₁.ncard := by
  rw [joinTwoRec_comm]
  exact edgeMult_joinTwoRec_left V₂ V₁ hdisj.symm (Set.union_comm V₁ V₂ ▸ huniv) G₂ G₁ hx hy hxy

theorem edgeMult_joinTwoRec_cross {V : Type*} [Finite V]
    (V₁ V₂ : Set V) (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Set.univ)
    (G₁ : TCM V₁) (G₂ : TCM V₂) {x y : V} (hx : x ∈ V₁) (hy : y ∈ V₂) :
    (joinTwoRec V₁ V₂ hdisj huniv G₁ G₂).edgeMult x y = 0 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hxy : x ≠ y := fun h ↦ hdisj.notMem_of_mem_left (h ▸ hx) hy
  rw [edgeMult_eq_card_third _ hxy, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z hz
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or,
    true_and] at hz
  have h3 := card_triple_insert hxy hz.1 hz.2; simp only [h3, ↓reduceDIte]
  rcases (by simpa [← huniv] using Set.mem_univ z : z ∈ V₁ ∨ z ∈ V₂) with hz1 | hz2
  · rw [joinTwoRec_choice_left V₁ V₂ hdisj huniv G₁ G₂ h3 (by simp) (by simp) (by simp)
      hx hz1 hy (fun h ↦ hz.1 h.symm), Sym2.eq_iff]
    rintro (⟨_, hzy⟩ | ⟨hxy', _⟩)
    · exact absurd hzy hz.2
    · exact hxy hxy'
  · rw [joinTwoRec_choice_right V₁ V₂ hdisj huniv G₁ G₂ h3 (by simp) (by simp) (by simp)
      hx hy hz2 (fun h ↦ hz.2 h.symm), Sym2.eq_iff]
    rintro (⟨hyx, _⟩ | ⟨_, hzx⟩)
    · exact hxy hyx.symm
    · exact absurd hzx hz.1

theorem tcmWeight_joinTwoRec {V : Type*} [Fintype V]
    (V₁ V₂ : Set V) [Fintype V₁] [Fintype V₂] (hdisj : Disjoint V₁ V₂)
    (huniv : V₁ ∪ V₂ = Set.univ) (G₁ : TCM V₁) (G₂ : TCM V₂) (α : ℝ) :
    (joinTwoRec V₁ V₂ hdisj huniv G₁ G₂).tcmWeight α =
      G₁.tcmWeight α * α ^ Fintype.card V₂ + G₂.tcmWeight α * α ^ Fintype.card V₁ +
        (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) := by
  classical
  let G := joinTwoRec V₁ V₂ hdisj huniv G₁ G₂
  let S₁ := V₁.toFinset
  let S₂ := V₂.toFinset
  have hsdisj : Disjoint S₁ S₂ := by simpa [S₁, S₂, Finset.disjoint_coe] using hdisj
  have hsuniv : S₁ ∪ S₂ = Finset.univ := by
    ext x; simpa [S₁, S₂] using (huniv ▸ Set.mem_univ x : x ∈ V₁ ∪ V₂)
  have hnc1 : V₁.ncard = Fintype.card V₁ := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hnc2 : V₂.ncard = Fintype.card V₂ := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hc1 : S₁.card = Fintype.card V₁ := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset, hnc1]
  have hc2 : S₂.card = Fintype.card V₂ := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset, hnc2]
  have hsplit (f : V → ℝ) : ∑ x : V, f x = ∑ x ∈ S₁, f x + ∑ x ∈ S₂, f x := by
    rw [← hsuniv, Finset.sum_union hsdisj]
  have hLHS := G.tcmWeight_eq_half_sum_ne α
  have h1 := G₁.tcmWeight_eq_half_sum_ne α
  have h2 := G₂.tcmWeight_eq_half_sum_ne α
  have hblock11 : (∑ x ∈ S₁, ∑ y ∈ S₁, if x ≠ y then α ^ G.edgeMult x y else 0) =
      2 * G₁.tcmWeight α * α ^ Fintype.card V₂ := by
    rw [h1, Finset.sum_mul, Finset.sum_subtype S₁ (p := (· ∈ V₁)) (by simp [S₁])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_subtype S₁ (p := (· ∈ V₁)) (by simp [S₁])]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hne : (x : V) ≠ (y : V)
    · have hne' : x ≠ y := fun h ↦ hne (congrArg Subtype.val h)
      simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte, hne']
      rw [edgeMult_joinTwoRec_left V₁ V₂ hdisj huniv G₁ G₂ x.2 y.2 hne, hnc2, pow_add]
    · have hne' : ¬ (x ≠ y) := fun h ↦ hne (Subtype.coe_ne_coe.mpr h)
      simp only [hne, ↓reduceIte, hne', zero_mul]
  have hblock22 : (∑ x ∈ S₂, ∑ y ∈ S₂, if x ≠ y then α ^ G.edgeMult x y else 0) =
      2 * G₂.tcmWeight α * α ^ Fintype.card V₁ := by
    rw [h2, Finset.sum_mul, Finset.sum_subtype S₂ (p := (· ∈ V₂)) (by simp [S₂])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_subtype S₂ (p := (· ∈ V₂)) (by simp [S₂])]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hne : (x : V) ≠ (y : V)
    · have hne' : x ≠ y := fun h ↦ hne (congrArg Subtype.val h)
      simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte, hne']
      rw [edgeMult_joinTwoRec_right V₁ V₂ hdisj huniv G₁ G₂ x.2 y.2 hne, hnc1, pow_add]
    · have hne' : ¬ (x ≠ y) := fun h ↦ hne (Subtype.coe_ne_coe.mpr h)
      simp only [hne, ↓reduceIte, hne', zero_mul]
  have hblock12 : (∑ x ∈ S₁, ∑ y ∈ S₂, if x ≠ y then α ^ G.edgeMult x y else 0) =
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) := by
    calc _ = ∑ x ∈ S₁, ∑ y ∈ S₂, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
          have hy2 : y ∈ V₂ := by simpa [S₂] using hy
          have hxy : x ≠ y := fun h ↦ hdisj.notMem_of_mem_left (by simpa [S₁] using hx) (h ▸ hy2)
          simp only [ne_eq, hxy, not_false_eq_true, ↓reduceIte]
          rw [edgeMult_joinTwoRec_cross V₁ V₂ hdisj huniv G₁ G₂
            (by simpa [S₁] using hx) hy2, pow_zero]
      _ = (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hc1, hc2]
  have hblock21 : (∑ x ∈ S₂, ∑ y ∈ S₁, if x ≠ y then α ^ G.edgeMult x y else 0) =
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) := by
    calc _ = ∑ x ∈ S₂, ∑ y ∈ S₁, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
          have hy1 : y ∈ V₁ := by simpa [S₁] using hy
          have hxy : x ≠ y := fun h ↦ hdisj.notMem_of_mem_left hy1 (h ▸ by simpa [S₂] using hx)
          simp only [ne_eq, hxy, not_false_eq_true, ↓reduceIte]
          rw [edgeMult_comm, edgeMult_joinTwoRec_cross V₁ V₂ hdisj huniv G₁ G₂
            hy1 (by simpa [S₂] using hx), pow_zero]
      _ = (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hc1, hc2, mul_comm]
  have hsum : (∑ x : V, ∑ y : V, if x ≠ y then α ^ G.edgeMult x y else 0) =
      (∑ x ∈ S₁, ∑ y ∈ S₁, if x ≠ y then α ^ G.edgeMult x y else 0) +
      (∑ x ∈ S₁, ∑ y ∈ S₂, if x ≠ y then α ^ G.edgeMult x y else 0) +
      (∑ x ∈ S₂, ∑ y ∈ S₁, if x ≠ y then α ^ G.edgeMult x y else 0) +
      (∑ x ∈ S₂, ∑ y ∈ S₂, if x ≠ y then α ^ G.edgeMult x y else 0) := by
    rw [hsplit fun x ↦ ∑ y : V, if x ≠ y then α ^ G.edgeMult x y else 0]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  rw [← hLHS, hblock11, hblock12, hblock21, hblock22] at hsum
  linarith

end TwoRecursive

/-! ### Five-vertex 2-recursive example (`ExampleTCM`) -/

section ExampleTCM

/-- The 5-vertex 2-recursive triangular choice multigraph with parts `{0, 1, 2}` and `{3, 4}`. -/
@[expose] def exampleTCM5 : TCM (Fin 5) where
  choice T _ :=
    if 0 ∈ T ∧ 1 ∈ T then s(0, 1)
    else if 3 ∈ T ∧ 4 ∈ T then s(3, 4)
    else if 0 ∈ T ∧ 2 ∈ T then s(0, 2)
    else s(1, 2)
  choice_mem T hT v hv := by revert T hT v hv; decide
  not_isDiag T hT := by revert T hT; decide

theorem exampleTCM5_isTwoRecursive : exampleTCM5.IsTwoRecursive := by
  let S₁ : Finset (Fin 5) := {0, 1, 2}; let S₂ : Finset (Fin 5) := {3, 4}
  have hdisj : Disjoint (S₁ : Set (Fin 5)) (S₂ : Set (Fin 5)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by revert x hx1 hx2; decide
  have huniv : (S₁ : Set (Fin 5)) ∪ (S₂ : Set (Fin 5)) = Set.univ := by
    ext x; simp [S₁, S₂]; omega
  refine IsTwoRecursive.split (by simp) exampleTCM5 (S₁ : Set (Fin 5)) (S₂ : Set (Fin 5))
    ⟨0, by decide⟩ ⟨3, by decide⟩ hdisj huniv ?_ ?_
    (fun T hT u v w hu hv hw hu1 hv1 hw2 huv ↦ by
      revert T hT u v w hu hv hw hu1 hv1 hw2 huv; decide)
    (fun T hT u v w hu hv hw hu1 hv2 hw2 hvw ↦ by
      revert T hT u v w hu hv hw hu1 hv2 hw2 hvw; decide)
  · have h3 : 3 ≤ Nat.card S₁ := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; decide
    let W₁ : Set S₁ := {⟨0, by decide⟩, ⟨1, by decide⟩}
    let W₂ : Set S₁ := {⟨2, by decide⟩}
    have hdW : Disjoint W₁ W₂ := Set.disjoint_left.mpr fun ⟨x, _⟩ hx1 hx2 ↦ by
      simp only [W₁, W₂, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq] at hx1 hx2
      omega
    have huW : W₁ ∪ W₂ = Set.univ := by
      ext ⟨x, hx⟩
      have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by revert x hx; decide
      simp only [Set.mem_union, W₁, W₂, Set.mem_insert_iff, Set.mem_singleton_iff,
        Subtype.mk.injEq, Set.mem_univ, iff_true]
      tauto
    have hW₁_le : Nat.card W₁ ≤ 2 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_embedding ⟨fun x ↦ if x.1.1 = 0 then (0 : Fin 2) else 1, by
        rintro ⟨⟨a, _⟩, ha'⟩ ⟨⟨b, _⟩, hb'⟩ hab
        simp only [W₁, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq] at ha' hb'
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all⟩
    have hW₂_le : Nat.card W₂ ≤ 2 := by
      have : Subsingleton W₂ := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (by
        simp only [W₂, Set.mem_singleton_iff] at ha hb; exact ha.trans hb.symm)⟩
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_le_one_iff_subsingleton.mpr this).trans (by omega)
    refine IsTwoRecursive.split h3 (exampleTCM5.restrict (S₁ : Set (Fin 5))) W₁ W₂
      ⟨⟨0, by decide⟩, by simp [W₁]⟩ ⟨⟨2, by decide⟩, by simp [W₂]⟩ hdW huW
      (isTwoRecursive_of_card_le_two hW₁_le _) (isTwoRecursive_of_card_le_two hW₂_le _) ?_ ?_
    · intro T hT u v w hu hv hw hu1 hv1 hw2 huv
      rw [restrict_choice_eq_iff]
      have h01 : u.1 = 0 ∧ v.1 = 1 ∨ u.1 = 1 ∧ v.1 = 0 := by
        rcases u with ⟨u, _⟩; rcases v with ⟨v, _⟩
        simp only [W₁, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq] at hu1 hv1
        rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl <;> simp_all
      have h0m : (0 : Fin 5) ∈ T.map (Function.Embedding.subtype (· ∈ (S₁ : Set (Fin 5)))) := by
        rcases h01 with ⟨h0, _⟩ | ⟨_, h0⟩ <;>
          [exact Finset.mem_map.mpr ⟨u, hu, h0⟩; exact Finset.mem_map.mpr ⟨v, hv, h0⟩]
      have h1m : (1 : Fin 5) ∈ T.map (Function.Embedding.subtype (· ∈ (S₁ : Set (Fin 5)))) := by
        rcases h01 with ⟨_, h1⟩ | ⟨h1, _⟩ <;>
          [exact Finset.mem_map.mpr ⟨v, hv, h1⟩; exact Finset.mem_map.mpr ⟨u, hu, h1⟩]
      dsimp [exampleTCM5]
      simp only [h0m, h1m, and_self, ↓reduceIte]
      rcases h01 with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> simp [h0, h1, Sym2.eq_swap]
    · intro T hT u v w _ _ _ _ hv2 hw2 hvw
      exfalso; rcases v with ⟨v, _⟩; rcases w with ⟨w, _⟩
      simp only [W₂, Set.mem_singleton_iff, Subtype.mk.injEq] at hv2 hw2
      exact hvw (Subtype.ext (hv2.trans hw2.symm))
  · have h2 : Nat.card (S₂ : Set (Fin 5)) ≤ 2 := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
    exact isTwoRecursive_of_card_le_two h2 _

theorem exampleTCM5_edgeMult (x y : Fin 5) (hxy : x < y) :
    exampleTCM5.edgeMult x y =
      if (x = 0 ∧ y = 1) ∨ (x = 3 ∧ y = 4) then 3
      else if (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) then 2
      else 0 := by
  rw [edgeMult_eq_card_filter]; revert x y hxy; decide

theorem exampleTCM5_tcmWeight (α : ℝ) :
    exampleTCM5.tcmWeight α = 2 * α ^ 3 + 2 * α ^ 2 + 6 := by
  have h2 := exampleTCM5.tcmWeight_eq_half_sum_ne α
  have hm (x y : Fin 5) : exampleTCM5.edgeMult x y =
      if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3) then 3
      else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then 2
      else 0 := by
    rcases lt_trichotomy x y with h | rfl | h
    · rw [exampleTCM5_edgeMult x y h]
      split_ifs <;> try rfl
      all_goals omega
    · simp; split_ifs <;> omega
    · rw [edgeMult_comm, exampleTCM5_edgeMult y x h]
      split_ifs <;> try rfl
      all_goals omega
  simp_rw [hm, Fin.sum_univ_five] at h2
  norm_num at h2
  linarith

end ExampleTCM

end TCM

/-! ### Extremal 2-recursive weight `H_2(m, α)` -/

section ExtremalTwoRec

private lemma maxTwoRecWeight_set_finite (m : ℕ) (α : ℝ) :
    {w : ℝ | ∃ G : TCM (Fin m), G.IsTwoRecursive ∧ G.tcmWeight α = w}.Finite :=
  (Set.finite_univ.image fun G : TCM (Fin m) ↦ G.tcmWeight α).subset fun _ ⟨G, _, hG⟩ ↦
    ⟨G, Set.mem_univ _, hG⟩

private lemma maxTwoRecWeight_set_nonempty (m : ℕ) (α : ℝ) :
    {w : ℝ | ∃ G : TCM (Fin m), G.IsTwoRecursive ∧ G.tcmWeight α = w}.Nonempty := by
  obtain ⟨G, hG⟩ := TCM.exists_isTwoRecursive (Fin m)
  exact ⟨G.tcmWeight α, G, hG, rfl⟩

/-- The maximum exponential edge-multiplicity weight `H_2(m, α)` over all 2-recursive TCMs on
`Fin m`. -/
@[expose] noncomputable def maxTwoRecWeight (m : ℕ) (α : ℝ) : ℝ :=
  sSup {w : ℝ | ∃ G : TCM (Fin m), G.IsTwoRecursive ∧ G.tcmWeight α = w}

theorem tcmWeight_le_maxTwoRecWeight {m : ℕ} {G : TCM (Fin m)} (hG : G.IsTwoRecursive) (α : ℝ) :
    G.tcmWeight α ≤ maxTwoRecWeight m α :=
  le_csSup (maxTwoRecWeight_set_finite m α).bddAbove ⟨G, hG, rfl⟩

theorem exists_extremal_twoRecursive (m : ℕ) (α : ℝ) :
    ∃ G : TCM (Fin m), G.IsTwoRecursive ∧ G.tcmWeight α = maxTwoRecWeight m α :=
  (maxTwoRecWeight_set_nonempty m α).csSup_mem (maxTwoRecWeight_set_finite m α)

theorem maxTwoRecWeight_le_iff {m : ℕ} {α B : ℝ} :
    maxTwoRecWeight m α ≤ B ↔ ∀ G : TCM (Fin m), G.IsTwoRecursive → G.tcmWeight α ≤ B := by
  refine ⟨fun h G hG ↦ (tcmWeight_le_maxTwoRecWeight hG α).trans h, fun h ↦ ?_⟩
  exact csSup_le (maxTwoRecWeight_set_nonempty m α) fun w ⟨G, hG, hw⟩ ↦ hw ▸ h G hG

theorem tcmWeight_le_maxTwoRecWeight_of_card {V : Type*} [Fintype V] {G : TCM V}
    (hG : G.IsTwoRecursive) (α : ℝ) :
    G.tcmWeight α ≤ maxTwoRecWeight (Fintype.card V) α := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  rw [← G.tcmWeight_comap_equiv e α]
  exact tcmWeight_le_maxTwoRecWeight ((TCM.isTwoRecursive_comap_equiv e G).mpr hG) α

theorem maxTwoRecWeight_le_maxTCMWeight (m : ℕ) (α : ℝ) :
    maxTwoRecWeight m α ≤ maxTCMWeight m α := by
  obtain ⟨G, _, hG⟩ := exists_extremal_twoRecursive m α
  exact hG ▸ tcmWeight_le_maxTCMWeight G α

/-- A TCM `G` is 2-recursive extremal with respect to `α` if it is 2-recursive and achieves
`H_2(|V|, α)`. -/
@[expose] def TCM.IsTwoRecursiveExtremal {V : Type*} [Fintype V] (G : TCM V) (α : ℝ) : Prop :=
  G.IsTwoRecursive ∧ G.tcmWeight α = maxTwoRecWeight (Fintype.card V) α

@[simp]
theorem maxTwoRecWeight_zero (α : ℝ) : maxTwoRecWeight 0 α = 0 := by
  have heq : maxTwoRecWeight 0 α ≤ maxTCMWeight 0 α := maxTwoRecWeight_le_maxTCMWeight 0 α
  rw [maxTCMWeight_zero] at heq
  obtain ⟨G, _, hG⟩ := exists_extremal_twoRecursive 0 α
  have h0 : G.tcmWeight α = 0 := by simp [TCM.tcmWeight_def]
  exact hG ▸ h0

@[simp]
theorem maxTwoRecWeight_one (α : ℝ) : maxTwoRecWeight 1 α = 0 := by
  obtain ⟨G, _, hG⟩ := exists_extremal_twoRecursive 1 α
  have hempty : ((Finset.univ : Finset (Sym2 (Fin 1))).filter (¬ ·.IsDiag)) = ∅ := by decide
  rw [← hG, TCM.tcmWeight_def, hempty]; simp

@[simp]
theorem maxTwoRecWeight_two (α : ℝ) : maxTwoRecWeight 2 α = 1 := by
  obtain ⟨G, _, hG⟩ := exists_extremal_twoRecursive 2 α
  have hd : ((Finset.univ : Finset (Sym2 (Fin 2))).filter (¬ ·.IsDiag)) = {s(0, 1)} := by decide
  have h01 : G.sym2Mult s(0, 1) = 0 := by
    rw [TCM.sym2Mult_eq_card_filter]
    have hp : (Finset.univ : Finset (Fin 2)).powersetCard 3 = ∅ := by decide
    simp [hp]
  rw [← hG, TCM.tcmWeight_def, hd, Finset.sum_singleton, h01, pow_zero]

theorem maxTwoRecWeight_three (α : ℝ) : maxTwoRecWeight 3 α = α + 2 := by
  refine le_antisymm ?_ ?_
  · exact (maxTwoRecWeight_le_maxTCMWeight 3 α).trans (maxTCMWeight_three α).le
  · obtain ⟨G, hrec, _⟩ := exists_extremal_twoRecursive 3 α
    exact (tcmWeight_fin_three G α) ▸ tcmWeight_le_maxTwoRecWeight hrec α

end ExtremalTwoRec

end Papers.arxiv_2312_11446
