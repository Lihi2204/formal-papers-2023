module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, "Graph
   parameters, implicit representations and factorial properties", arXiv:2303.04453 (v1),
   https://arxiv.org/abs/2303.04453v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.HereditaryGraph.MonogenicBipartiteSpeed
public import Papers.arxiv_2303_04453.Defs

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Forest & Co-Forest Characterization and Partial Covering Tools for Implicit Representations

This module formalizes Section 2 (*Preliminaries*, excluding the monogenic speed dichotomy placed
in `ImplicitFtp.lean`) of B. Alecu, V.E. Alekseev, A. Atminas, V. Lozin, and V. Zamaraev,
*Graph parameters, implicit representations and factorial properties* (`arXiv:2303.04453`). All
declarations and proofs rely exclusively on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_04453.pathSevenBipartite`, `Papers.arxiv_2303_04453.skewStarBipartite`,
  `Papers.arxiv_2303_04453.lem_three_graphs_bipartite`,
  `Papers.arxiv_2303_04453.lem_three_graphs`: canonical bipartitions of $P_7$ and $S_{1,2,3}$,
  self-complementarity of $\widetilde{P_7} \cong P_7$ and $\widetilde{S_{1,2,3}} \cong S_{1,2,3}$,
  and the characterization of bipartite graphs that are simultaneously forests and bipartite
  complements of forests as induced subgraphs of $P_7$, $S_{1,2,3}$, or $F_{t,p}$.
- `Papers.arxiv_2303_04453.thm_local`, `Papers.arxiv_2303_04453.bipartiteComplClass`,
  `Papers.arxiv_2303_04453.admitsImplicitRepresentation_bipartiteComplClass`: locally bounded
  covering preservation and closure of implicit representations under bipartite complements
  (partial-covering Theorems 3, 4, and 5 are proved in `PartialCovering.lean`).

## Source correspondence

- `main.tex` lines 265–295: `pathSevenBipartite`, `skewStarBipartite`,
  `lem_three_graphs_bipartite`, `lem_three_graphs`.
- `main.tex` lines 342–346: `thm_local`, `bipartiteComplClass`,
  `admitsImplicitRepresentation_bipartiteComplClass`.
-/

public section

namespace Papers.arxiv_2303_04453

open SimpleGraph

/-! ### 1. Canonical Bipartitions of $P_7$ and $S_{1,2,3}$ -/

section CanonicalBipartitions

/-- Canonical bipartition of $P_7$ (`pathGraph 7`) into even-indexed and odd-indexed vertices. -/
def pathSevenBipartite : BipartiteGraph {v : Fin 7 // Even v.1} {v : Fin 7 // Odd v.1} :=
  BipartiteGraph.ofAdj fun a b ↦ (pathGraph 7).Adj a.1 b.1

theorem pathSevenBipartite_def :
    pathSevenBipartite = BipartiteGraph.ofAdj fun a b ↦ (pathGraph 7).Adj a.1 b.1 := by rfl

@[simp, grind =]
theorem pathSevenBipartite_adj (a : {v : Fin 7 // Even v.1}) (b : {v : Fin 7 // Odd v.1}) :
    pathSevenBipartite.Adj a b ↔ (pathGraph 7).Adj a.1 b.1 := by rfl

/-- Graph isomorphism between `pathSevenBipartite.toSimpleGraph` and `pathGraph 7`. -/
def pathSevenBipartiteToPathGraphIso : pathSevenBipartite.toSimpleGraph ≃g pathGraph 7 where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v := if hv : Even v.1 then .inl ⟨v, hv⟩ else .inr ⟨v, Nat.not_even_iff_odd.mp hv⟩
  left_inv := by
    rintro (⟨v, hv⟩ | ⟨v, hv⟩)
    · simp [hv]
    · simp [Nat.not_even_iff_odd.mpr hv]
  right_inv v := by by_cases hv : Even v.1 <;> simp [hv]
  map_rel_iff' {x y} := by
    rcases x with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases y with ⟨v, hv⟩ | ⟨v, hv⟩
    · simp only [Equiv.coe_fn_mk, Sum.elim_inl, BipartiteGraph.toSimpleGraph_adj_inl_inl,
        iff_false]
      rw [pathGraph_adj]; rcases hu with ⟨_, _⟩; rcases hv with ⟨_, _⟩; omega
    · simp
    · simp [SimpleGraph.adj_comm]
    · simp only [Equiv.coe_fn_mk, Sum.elim_inr, BipartiteGraph.toSimpleGraph_adj_inr_inr,
        iff_false]
      rw [pathGraph_adj]; rcases hu with ⟨_, _⟩; rcases hv with ⟨_, _⟩; omega

private def pathSevenComplPerm : Fin 7 → Fin 7
  | 0 => 2 | 1 => 5 | 2 => 0 | 3 => 3 | 4 => 6 | 5 => 1 | 6 => 4

private lemma pathSevenComplPerm_invol :
    ∀ v : Fin 7, pathSevenComplPerm (pathSevenComplPerm v) = v := by decide
private lemma pathSevenComplPerm_even :
    ∀ v : Fin 7, Even v.1 → Even (pathSevenComplPerm v).1 := by decide
private lemma pathSevenComplPerm_odd :
    ∀ v : Fin 7, Odd v.1 → Odd (pathSevenComplPerm v).1 := by decide
private lemma pathSevenComplPerm_adj_iff :
    ∀ u v : Fin 7, Even u.1 → Odd v.1 →
      ((pathGraph 7).Adj (pathSevenComplPerm u) (pathSevenComplPerm v) ↔
        ¬ (pathGraph 7).Adj u v) := by decide

/-- Part-preserving isomorphism $\widetilde{P_7} \cong P_7$ on `pathSevenBipartite`. -/
def pathSevenBipartiteComplIso : pathSevenBipartite.compl.Iso pathSevenBipartite where
  topEquiv :=
    ⟨fun ⟨v, hv⟩ ↦ ⟨pathSevenComplPerm v, pathSevenComplPerm_even v hv⟩,
     fun ⟨v, hv⟩ ↦ ⟨pathSevenComplPerm v, pathSevenComplPerm_even v hv⟩,
     fun ⟨v, _⟩ ↦ Subtype.ext (pathSevenComplPerm_invol v),
     fun ⟨v, _⟩ ↦ Subtype.ext (pathSevenComplPerm_invol v)⟩
  botEquiv :=
    ⟨fun ⟨v, hv⟩ ↦ ⟨pathSevenComplPerm v, pathSevenComplPerm_odd v hv⟩,
     fun ⟨v, hv⟩ ↦ ⟨pathSevenComplPerm v, pathSevenComplPerm_odd v hv⟩,
     fun ⟨v, _⟩ ↦ Subtype.ext (pathSevenComplPerm_invol v),
     fun ⟨v, _⟩ ↦ Subtype.ext (pathSevenComplPerm_invol v)⟩
  map_rel_iff' {a b} := pathSevenComplPerm_adj_iff a.1 b.1 a.2 b.2

theorem isAcyclic_pathSevenBipartite : pathSevenBipartite.toSimpleGraph.IsAcyclic :=
  (isAcyclic_pathGraph 7).comap pathSevenBipartiteToPathGraphIso.toHom
    pathSevenBipartiteToPathGraphIso.injective

theorem isAcyclic_compl_pathSevenBipartite : pathSevenBipartite.compl.toSimpleGraph.IsAcyclic :=
  isAcyclic_pathSevenBipartite.comap pathSevenBipartiteComplIso.toSimpleGraph.toHom
    pathSevenBipartiteComplIso.toSimpleGraph.injective

/-- Parity predicate for the canonical bipartition of $S_{1,2,3}$ (`subdividedThreeStar 1 2 3`),
assigning `true` to vertices at even distance from the central vertex `none`. -/
def skewStarIsEven : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3) → Bool
  | none => true
  | some (.inl _) => false
  | some (.inr (.inl b)) => decide (b.1 = 1)
  | some (.inr (.inr c)) => decide (c.1 = 1)

/-- Canonical bipartition of $S_{1,2,3}$ (`subdividedThreeStar 1 2 3`) into even-depth (size $3$)
and odd-depth (size $4$) parts. -/
def skewStarBipartite :
    BipartiteGraph {v : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3) // skewStarIsEven v = true}
      {v : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3) // skewStarIsEven v = false} :=
  BipartiteGraph.ofAdj fun a b ↦ (subdividedThreeStar 1 2 3).Adj a.1 b.1

theorem skewStarBipartite_def :
    skewStarBipartite =
      BipartiteGraph.ofAdj fun a b ↦ (subdividedThreeStar 1 2 3).Adj a.1 b.1 := by rfl

@[simp, grind =]
theorem skewStarBipartite_adj
    (a : {v : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3) // skewStarIsEven v = true})
    (b : {v : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3) // skewStarIsEven v = false}) :
    skewStarBipartite.Adj a b ↔ (subdividedThreeStar 1 2 3).Adj a.1 b.1 := by rfl

private lemma skewStarIsEven_ne_of_adj {u v : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3)}
    (h : (subdividedThreeStar 1 2 3).Adj u v) : skewStarIsEven u ≠ skewStarIsEven v := by
  revert u v; decide

/-- Graph isomorphism between `skewStarBipartite.toSimpleGraph` and `subdividedThreeStar 1 2 3`. -/
def skewStarBipartiteToSubdividedThreeStarIso :
    skewStarBipartite.toSimpleGraph ≃g subdividedThreeStar 1 2 3 where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v :=
    if hv : skewStarIsEven v = true then .inl ⟨v, hv⟩
    else .inr ⟨v, Bool.eq_false_iff.mpr hv⟩
  left_inv := by rintro (⟨v, hv⟩ | ⟨v, hv⟩) <;> simp [hv]
  right_inv v := by by_cases hv : skewStarIsEven v = true <;> simp [hv]
  map_rel_iff' {x y} := by
    rcases x with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases y with ⟨v, hv⟩ | ⟨v, hv⟩
    · simp only [Equiv.coe_fn_mk, Sum.elim_inl, BipartiteGraph.toSimpleGraph_adj_inl_inl, iff_false]
      exact fun hadj ↦ skewStarIsEven_ne_of_adj hadj (hu.trans hv.symm)
    · simp
    · simp [SimpleGraph.adj_comm]
    · simp only [Equiv.coe_fn_mk, Sum.elim_inr, BipartiteGraph.toSimpleGraph_adj_inr_inr, iff_false]
      exact fun hadj ↦ skewStarIsEven_ne_of_adj hadj (hu.trans hv.symm)

private def skewStarComplPerm :
    Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3) → Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3)
  | none => some (.inr (.inl 1))
  | some (.inl _) => some (.inr (.inr 0))
  | some (.inr (.inl ⟨0, _⟩)) => some (.inr (.inr 2))
  | some (.inr (.inl ⟨1, _⟩)) => none
  | some (.inr (.inr ⟨0, _⟩)) => some (.inl 0)
  | some (.inr (.inr ⟨1, _⟩)) => some (.inr (.inr 1))
  | some (.inr (.inr ⟨2, _⟩)) => some (.inr (.inl 0))

private lemma skewStarComplPerm_invol :
    ∀ v : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3), skewStarComplPerm (skewStarComplPerm v) = v := by decide
private lemma skewStarComplPerm_parity :
    ∀ v : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3),
      skewStarIsEven (skewStarComplPerm v) = skewStarIsEven v := by decide
private lemma skewStarComplPerm_adj_iff :
    ∀ u v : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3),
      skewStarIsEven u = true → skewStarIsEven v = false →
        ((subdividedThreeStar 1 2 3).Adj (skewStarComplPerm u) (skewStarComplPerm v) ↔
          ¬ (subdividedThreeStar 1 2 3).Adj u v) := by decide

/-- Part-preserving isomorphism $\widetilde{S_{1,2,3}} \cong S_{1,2,3}$ on `skewStarBipartite`. -/
def skewStarBipartiteComplIso : skewStarBipartite.compl.Iso skewStarBipartite where
  topEquiv :=
    ⟨fun ⟨v, hv⟩ ↦ ⟨skewStarComplPerm v, (skewStarComplPerm_parity v).trans hv⟩,
     fun ⟨v, hv⟩ ↦ ⟨skewStarComplPerm v, (skewStarComplPerm_parity v).trans hv⟩,
     fun ⟨v, _⟩ ↦ Subtype.ext (skewStarComplPerm_invol v),
     fun ⟨v, _⟩ ↦ Subtype.ext (skewStarComplPerm_invol v)⟩
  botEquiv :=
    ⟨fun ⟨v, hv⟩ ↦ ⟨skewStarComplPerm v, (skewStarComplPerm_parity v).trans hv⟩,
     fun ⟨v, hv⟩ ↦ ⟨skewStarComplPerm v, (skewStarComplPerm_parity v).trans hv⟩,
     fun ⟨v, _⟩ ↦ Subtype.ext (skewStarComplPerm_invol v),
     fun ⟨v, _⟩ ↦ Subtype.ext (skewStarComplPerm_invol v)⟩
  map_rel_iff' {a b} := skewStarComplPerm_adj_iff a.1 b.1 a.2 b.2

theorem isAcyclic_skewStarBipartite : skewStarBipartite.toSimpleGraph.IsAcyclic :=
  (isAcyclic_subdividedThreeStar 1 2 3).comap skewStarBipartiteToSubdividedThreeStarIso.toHom
    skewStarBipartiteToSubdividedThreeStarIso.injective

theorem isAcyclic_compl_skewStarBipartite : skewStarBipartite.compl.toSimpleGraph.IsAcyclic :=
  isAcyclic_skewStarBipartite.comap skewStarBipartiteComplIso.toSimpleGraph.toHom
    skewStarBipartiteComplIso.toSimpleGraph.injective

end CanonicalBipartitions

/-! ### 2. Forest and Co-Forest Characterization -/

section ThreeGraphsCharacterization

private lemma connected_bool_coloring_eq_or_not {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {c₁ c₂ : V → Bool}
    (hc₁ : ∀ {x y : V}, G.Adj x y → c₁ x ≠ c₁ y)
    (hc₂ : ∀ {x y : V}, G.Adj x y → c₂ x ≠ c₂ y) :
    (∀ x : V, c₁ x = c₂ x) ∨ (∀ x : V, c₁ x = !c₂ x) := by
  have hconst : ∀ {x y : V} (w : G.Walk x y), (c₁ x != c₂ x) = (c₁ y != c₂ y) := by
    intro x y w; induction w with
    | nil => rfl
    | @cons u v z huv _ ih =>
      refine Eq.trans ?_ ih
      have h1 := hc₁ huv; have h2 := hc₂ huv
      cases h1u : c₁ u <;> cases h1v : c₁ v <;> cases h2u : c₂ u <;> cases h2v : c₂ v <;> simp_all
  obtain ⟨v₀⟩ := hconn.nonempty
  cases h0 : (c₁ v₀ != c₂ v₀)
  · refine Or.inl fun x ↦ ?_; obtain ⟨w⟩ := hconn v₀ x
    have hx := (hconst w).symm.trans h0
    cases h1x : c₁ x <;> cases h2x : c₂ x <;> simp_all
  · refine Or.inr fun x ↦ ?_; obtain ⟨w⟩ := hconn v₀ x
    have hx := (hconst w).symm.trans h0
    cases h1x : c₁ x <;> cases h2x : c₂ x <;> simp_all

private def swapToSimpleGraphIso {A B : Type*} (G : BipartiteGraph A B) :
    G.swap.toSimpleGraph ≃g G.toSimpleGraph where
  toEquiv := Equiv.sumComm B A
  map_rel_iff' {x y} := by rcases x with b | a <;> rcases y with b' | a' <;> rfl

private lemma isAcyclic_swap_of_isAcyclic {A B : Type*} {K : BipartiteGraph A B}
    (hK : K.toSimpleGraph.IsAcyclic) : K.swap.toSimpleGraph.IsAcyclic :=
  hK.comap (swapToSimpleGraphIso K).toHom (swapToSimpleGraphIso K).injective

private def embComplRight {A B A' B' : Type*} {H : BipartiteGraph A B}
    {K : BipartiteGraph A' B'} (f : H.compl.Embedding K) : H.Embedding K.compl where
  topEmbedding := f.topEmbedding
  botEmbedding := f.botEmbedding
  map_rel_iff' := by simp

private def ThreeGraphEmb {A B : Type*} (H : BipartiteGraph A B) : Prop :=
  Nonempty (H.Embedding pathSevenBipartite) ∨ Nonempty (H.Embedding pathSevenBipartite.swap) ∨
    Nonempty (H.Embedding skewStarBipartite) ∨ Nonempty (H.Embedding skewStarBipartite.swap) ∨
    ∃ t p : ℕ, Nonempty (H.Embedding (ftpBipartite t p)) ∨
      Nonempty (H.Embedding (ftpBipartite t p).swap)

private lemma threeGraphEmb_of_swap {A B : Type*} {H : BipartiteGraph A B}
    (h : ThreeGraphEmb H.swap) : ThreeGraphEmb H := by
  rcases h with h | h | h | h | ⟨t, p, h | h⟩
  · obtain ⟨f⟩ := h; exact Or.inr (Or.inl ⟨f.swap⟩)
  · obtain ⟨f⟩ := h; exact Or.inl ⟨f.swap⟩
  · obtain ⟨f⟩ := h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨f.swap⟩)))
  · obtain ⟨f⟩ := h; exact Or.inr (Or.inr (Or.inl ⟨f.swap⟩))
  · obtain ⟨f⟩ := h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, p, Or.inr ⟨f.swap⟩⟩)))
  · obtain ⟨f⟩ := h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, p, Or.inl ⟨f.swap⟩⟩)))

private lemma threeGraphEmb_of_compl {A B : Type*} {H : BipartiteGraph A B}
    (h : ThreeGraphEmb H.compl) : ThreeGraphEmb H := by
  rcases h with h | h | h | h | ⟨t, p, h | h⟩
  · obtain ⟨f⟩ := h; exact Or.inl ⟨(embComplRight f).trans pathSevenBipartiteComplIso.toEmbedding⟩
  · obtain ⟨f⟩ := h
    exact Or.inr (Or.inl ⟨(embComplRight f).trans pathSevenBipartiteComplIso.swap.toEmbedding⟩)
  · obtain ⟨f⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨(embComplRight f).trans skewStarBipartiteComplIso.toEmbedding⟩))
  · obtain ⟨f⟩ := h; exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨(embComplRight f).trans skewStarBipartiteComplIso.swap.toEmbedding⟩)))
  · obtain ⟨f⟩ := h; exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨p, t, Or.inl ⟨(embComplRight f).trans (ftpBipartiteComplIso t p).toEmbedding⟩⟩)))
  · obtain ⟨f⟩ := h; exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨p, t, Or.inr ⟨(embComplRight f).trans (ftpBipartiteComplIso t p).swap.toEmbedding⟩⟩)))

private lemma isAcyclic_of_emb {A B A' B' : Type*} {H : BipartiteGraph A B}
    {K : BipartiteGraph A' B'} (f : H.Embedding K) (hK : K.toSimpleGraph.IsAcyclic) :
    H.toSimpleGraph.IsAcyclic :=
  hK.comap f.toSimpleGraph.toHom f.toSimpleGraph.injective

private lemma isAcyclic_and_compl_of_threeGraphEmb {A B : Type*} {H : BipartiteGraph A B}
    (h : ThreeGraphEmb H) :
    H.toSimpleGraph.IsAcyclic ∧ H.compl.toSimpleGraph.IsAcyclic := by
  rcases h with h | h | h | h | ⟨t, p, h | h⟩
  · obtain ⟨f⟩ := h; exact ⟨isAcyclic_of_emb f isAcyclic_pathSevenBipartite,
      isAcyclic_of_emb f.compl isAcyclic_compl_pathSevenBipartite⟩
  · obtain ⟨f⟩ := h
    exact ⟨isAcyclic_of_emb f (isAcyclic_swap_of_isAcyclic isAcyclic_pathSevenBipartite),
      isAcyclic_of_emb f.compl (isAcyclic_swap_of_isAcyclic isAcyclic_compl_pathSevenBipartite)⟩
  · obtain ⟨f⟩ := h; exact ⟨isAcyclic_of_emb f isAcyclic_skewStarBipartite,
      isAcyclic_of_emb f.compl isAcyclic_compl_skewStarBipartite⟩
  · obtain ⟨f⟩ := h
    exact ⟨isAcyclic_of_emb f (isAcyclic_swap_of_isAcyclic isAcyclic_skewStarBipartite),
      isAcyclic_of_emb f.compl (isAcyclic_swap_of_isAcyclic isAcyclic_compl_skewStarBipartite)⟩
  · obtain ⟨f⟩ := h
    exact ⟨isAcyclic_of_emb f (by rw [← ftpGraph_def]; exact isAcyclic_ftpGraph t p),
      isAcyclic_of_emb f.compl (isAcyclic_compl_ftpBipartite t p)⟩
  · obtain ⟨f⟩ := h; exact ⟨isAcyclic_of_emb f
      (isAcyclic_swap_of_isAcyclic (by rw [← ftpGraph_def]; exact isAcyclic_ftpGraph t p)),
      isAcyclic_of_emb f.compl (isAcyclic_swap_of_isAcyclic (isAcyclic_compl_ftpBipartite t p))⟩

private lemma not_four_cycle_of_isAcyclic {A B : Type*} {H : BipartiteGraph A B}
    (hAcyc : H.toSimpleGraph.IsAcyclic) {a₁ a₂ : A} {b₁ b₂ : B} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (h11 : H.Adj a₁ b₁) (h12 : H.Adj a₁ b₂) (h21 : H.Adj a₂ b₁) (h22 : H.Adj a₂ b₂) : False := by
  let f : Fin 4 → A ⊕ B := ![.inl a₁, .inr b₁, .inl a₂, .inr b₂]
  have hfinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hfadj : ∀ {i j : Fin 4}, (cycleGraph 4).Adj i j → H.toSimpleGraph.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | simp [f, h11, h12, h21, h22]
  exact not_isAcyclic_cycleGraph (by decide : 3 ≤ 4) (hAcyc.comap ⟨f, hfadj⟩ hfinj)

private lemma not_six_cycle_of_isAcyclic {A B : Type*} {H : BipartiteGraph A B}
    (hAcyc : H.toSimpleGraph.IsAcyclic) {a₁ a₂ a₃ : A} {b₁ b₂ b₃ : B}
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃)
    (h1 : H.Adj a₁ b₁) (h2 : H.Adj a₂ b₁) (h3 : H.Adj a₂ b₂)
    (h4 : H.Adj a₃ b₂) (h5 : H.Adj a₃ b₃) (h6 : H.Adj a₁ b₃) : False := by
  let f : Fin 6 → A ⊕ B := ![.inl a₁, .inr b₁, .inl a₂, .inr b₂, .inl a₃, .inr b₃]
  have hfinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hfadj : ∀ {i j : Fin 6}, (cycleGraph 6).Adj i j → H.toSimpleGraph.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | simp [f, h1, h2, h3, h4, h5, h6]
  exact not_isAcyclic_cycleGraph (by decide : 3 ≤ 6) (hAcyc.comap ⟨f, hfadj⟩ hfinj)

private lemma not_three_matching_of_compl_isAcyclic {A B : Type*} {H : BipartiteGraph A B}
    (hCAcyc : H.compl.toSimpleGraph.IsAcyclic) {a₁ a₂ a₃ : A} {b₁ b₂ b₃ : B}
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃)
    (hn12 : ¬ H.Adj a₁ b₂) (hn13 : ¬ H.Adj a₁ b₃)
    (hn21 : ¬ H.Adj a₂ b₁) (hn23 : ¬ H.Adj a₂ b₃)
    (hn31 : ¬ H.Adj a₃ b₁) (hn32 : ¬ H.Adj a₃ b₂) : False :=
  not_six_cycle_of_isAcyclic (H := H.compl) hCAcyc
    ha13 ha12 ha23.symm hb12.symm hb23 hb13 hn12 hn32 hn31 hn21 hn23 hn13

private lemma emb_ftp_of_card_top_le_two {A B : Type*} [Finite A] [Finite B]
    (H : BipartiteGraph A B) (hAcyc : H.toSimpleGraph.IsAcyclic)
    (hCAcyc : H.compl.toSimpleGraph.IsAcyclic) (hcardA : Nat.card A ≤ 2) :
    ∃ t p : ℕ, Nonempty (H.Embedding (ftpBipartite t p)) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A; let _ : Fintype B := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card] at hcardA
  rcases (by omega : Fintype.card A = 0 ∨ Fintype.card A = 1 ∨ Fintype.card A = 2) with
      h0 | h1 | h2
  · have : IsEmpty A := Fintype.card_eq_zero_iff.mp h0
    let eB := Fintype.equivFin B
    exact ⟨Fintype.card B, 0, ⟨{
      topEmbedding := ⟨IsEmpty.elim ‹_›, fun a ↦ IsEmpty.elim ‹_› a⟩
      botEmbedding := ⟨fun b ↦ .inl (eB b), fun _ _ h ↦ eB.injective (Sum.inl.inj h)⟩
      map_rel_iff' := fun {a _} ↦ IsEmpty.elim ‹_› a }⟩⟩
  · obtain ⟨a₀, ha₀⟩ := Fintype.card_eq_one_iff.mp h1
    let S₁ : Set B := {b | H.Adj a₀ b}; let S₀ : Set B := {b | ¬ H.Adj a₀ b}
    let e₁ : S₁ ≃ Fin S₁.ncard :=
      Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
    let e₀ : S₀ ≃ Fin S₀.ncard :=
      Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
    let botFn1 : B → Fin S₁.ncard ⊕ Fin S₀.ncard ⊕ Bool := fun b ↦
      if hb : H.Adj a₀ b then .inl (e₁ ⟨b, hb⟩) else .inr (.inl (e₀ ⟨b, hb⟩))
    refine ⟨S₁.ncard, S₀.ncard, ⟨{
      topEmbedding := ⟨fun _ ↦ 0, fun x y _ ↦ (ha₀ x).trans (ha₀ y).symm⟩
      botEmbedding := ⟨botFn1, fun b₁ b₂ h ↦ by
        dsimp [botFn1] at h
        by_cases h1b : H.Adj a₀ b₁ <;> by_cases h2b : H.Adj a₀ b₂ <;>
          simp only [h1b, h2b, ↓reduceDIte] at h
        · exact congrArg Subtype.val (e₁.injective (Sum.inl.inj h))
        · exact False.elim (Sum.inl_ne_inr h)
        · exact False.elim (Sum.inr_ne_inl h)
        · exact congrArg Subtype.val (e₀.injective (Sum.inl.inj (Sum.inr.inj h)))⟩
      map_rel_iff' := fun {a b} ↦ by
        change (ftpBipartite S₁.ncard S₀.ncard).Adj 0 (botFn1 b) ↔ H.Adj a b
        rw [ha₀ a]; dsimp only [botFn1]; by_cases hb : H.Adj a₀ b <;> simp [hb] }⟩⟩
  · obtain ⟨a₀, a₁, ha₀₁, hunivA⟩ :=
      Finset.card_eq_two.mp (by rw [Finset.card_univ]; exact h2 : (Finset.univ : Finset A).card = 2)
    have hmemA : ∀ a : A, a = a₀ ∨ a = a₁ := fun a ↦ by
      have hm : a ∈ (Finset.univ : Finset A) := Finset.mem_univ a
      rw [hunivA] at hm; simpa using hm
    let B₁₀ : Set B := {b | H.Adj a₀ b ∧ ¬ H.Adj a₁ b}
    let B₀₁ : Set B := {b | ¬ H.Adj a₀ b ∧ H.Adj a₁ b}
    let e₁₀ : B₁₀ ≃ Fin B₁₀.ncard :=
      Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
    let e₀₁ : B₀₁ ≃ Fin B₀₁.ncard :=
      Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
    let topFn : A → Fin 2 := fun a ↦ if a = a₀ then 0 else 1
    let botFn : B → Fin B₁₀.ncard ⊕ Fin B₀₁.ncard ⊕ Bool := fun b ↦
      if h0b : H.Adj a₀ b then
        if h1b : H.Adj a₁ b then .inr (.inr true) else .inl (e₁₀ ⟨b, h0b, h1b⟩)
      else
        if h1b : H.Adj a₁ b then .inr (.inl (e₀₁ ⟨b, h0b, h1b⟩)) else .inr (.inr false)
    have hbotInj : Function.Injective botFn := fun b₁ b₂ heq ↦ by
      dsimp only [botFn] at heq; by_contra hne
      by_cases h01 : H.Adj a₀ b₁ <;> by_cases h11 : H.Adj a₁ b₁ <;>
        by_cases h02 : H.Adj a₀ b₂ <;> by_cases h12 : H.Adj a₁ b₂ <;>
        simp only [h01, h11, h02, h12, ↓reduceDIte] at heq
      · exact not_four_cycle_of_isAcyclic hAcyc ha₀₁ hne h01 h02 h11 h12
      · exact Sum.inr_ne_inl heq
      · cases Sum.inr.inj heq
      · cases Sum.inr.inj heq
      · exact Sum.inl_ne_inr heq
      · exact hne (congrArg Subtype.val (e₁₀.injective (Sum.inl.inj heq)))
      · exact Sum.inl_ne_inr heq
      · exact Sum.inl_ne_inr heq
      · cases Sum.inr.inj heq
      · exact Sum.inr_ne_inl heq
      · exact hne (congrArg Subtype.val (e₀₁.injective (Sum.inl.inj (Sum.inr.inj heq))))
      · cases Sum.inr.inj heq
      · cases Sum.inr.inj heq
      · exact Sum.inr_ne_inl heq
      · cases Sum.inr.inj heq
      · exact not_four_cycle_of_isAcyclic (H := H.compl) hCAcyc ha₀₁ hne h01 h02 h11 h12
    refine ⟨B₁₀.ncard, B₀₁.ncard, ⟨{
      topEmbedding := ⟨topFn, fun x y hxy ↦ by
        dsimp [topFn] at hxy
        rcases hmemA x with hx | hx <;> rcases hmemA y with hy | hy <;>
          rw [hx, hy] at hxy ⊢ <;> simp_all⟩
      botEmbedding := ⟨botFn, hbotInj⟩
      map_rel_iff' := fun {a b} ↦ by
        change (ftpBipartite B₁₀.ncard B₀₁.ncard).Adj (topFn a) (botFn b) ↔ H.Adj a b
        dsimp only [topFn, botFn]
        rcases hmemA a with ha | ha <;>
          (rw [ha]; by_cases h0b : H.Adj a₀ b <;> by_cases h1b : H.Adj a₁ b <;>
            simp [h0b, h1b, ha₀₁.symm]) }⟩⟩

private lemma unit_patterns_of_no_c4 (p₂ p₃ : Fin 3 → Bool)
    (h2 : ∀ i j : Fin 3, i ≠ j → ¬ (p₂ i = true ∧ p₂ j = true))
    (h3 : ∀ i j : Fin 3, i ≠ j → ¬ (p₃ i = true ∧ p₃ j = true))
    (h0 : ∀ i j : Fin 3, i ≠ j →
      ¬ (p₂ i = false ∧ p₃ i = false ∧ p₂ j = false ∧ p₃ j = false)) :
    ∃ k₂ k₃ : Fin 3, k₂ ≠ k₃ ∧
      (∀ i : Fin 3, p₂ i = decide (i = k₂)) ∧ (∀ i : Fin 3, p₃ i = decide (i = k₃)) := by
  have hex2 : ∃ k₂ : Fin 3, p₂ k₂ = true := by
    by_contra hall
    have hf : ∀ i : Fin 3, p₂ i = false := fun i ↦
      Bool.eq_false_iff.mpr fun ht ↦ hall ⟨i, ht⟩
    rcases h30 : p₃ 0 <;> rcases h31 : p₃ 1 <;> rcases h32 : p₃ 2
    · exact h0 0 1 (by decide) ⟨hf 0, h30, hf 1, h31⟩
    · exact h0 0 1 (by decide) ⟨hf 0, h30, hf 1, h31⟩
    · exact h0 0 2 (by decide) ⟨hf 0, h30, hf 2, h32⟩
    · exact h3 1 2 (by decide) ⟨h31, h32⟩
    · exact h0 1 2 (by decide) ⟨hf 1, h31, hf 2, h32⟩
    · exact h3 0 2 (by decide) ⟨h30, h32⟩
    · exact h3 0 1 (by decide) ⟨h30, h31⟩
    · exact h3 0 1 (by decide) ⟨h30, h31⟩
  have hex3 : ∃ k₃ : Fin 3, p₃ k₃ = true := by
    by_contra hall
    have hf : ∀ i : Fin 3, p₃ i = false := fun i ↦
      Bool.eq_false_iff.mpr fun ht ↦ hall ⟨i, ht⟩
    rcases h20 : p₂ 0 <;> rcases h21 : p₂ 1 <;> rcases h22 : p₂ 2
    · exact h0 0 1 (by decide) ⟨h20, hf 0, h21, hf 1⟩
    · exact h0 0 1 (by decide) ⟨h20, hf 0, h21, hf 1⟩
    · exact h0 0 2 (by decide) ⟨h20, hf 0, h22, hf 2⟩
    · exact h2 1 2 (by decide) ⟨h21, h22⟩
    · exact h0 1 2 (by decide) ⟨h21, hf 1, h22, hf 2⟩
    · exact h2 0 2 (by decide) ⟨h20, h22⟩
    · exact h2 0 1 (by decide) ⟨h20, h21⟩
    · exact h2 0 1 (by decide) ⟨h20, h21⟩
  obtain ⟨k₂, hk₂⟩ := hex2; obtain ⟨k₃, hk₃⟩ := hex3
  have hp₂_eq : ∀ i : Fin 3, p₂ i = decide (i = k₂) := fun i ↦ by
    by_cases h : i = k₂
    · subst h; simp [hk₂]
    · simp [h, Bool.eq_false_iff.mpr fun ht ↦ h2 i k₂ h ⟨ht, hk₂⟩]
  have hp₃_eq : ∀ i : Fin 3, p₃ i = decide (i = k₃) := fun i ↦ by
    by_cases h : i = k₃
    · subst h; simp [hk₃]
    · simp [h, Bool.eq_false_iff.mpr fun ht ↦ h3 i k₃ h ⟨ht, hk₃⟩]
  refine ⟨k₂, k₃, fun heq ↦ ?_, hp₂_eq, hp₃_eq⟩
  subst heq
  fin_cases k₂
  · exact h0 1 2 (by decide)
      ⟨by simp [hp₂_eq], by simp [hp₃_eq], by simp [hp₂_eq], by simp [hp₃_eq]⟩
  · exact h0 0 2 (by decide)
      ⟨by simp [hp₂_eq], by simp [hp₃_eq], by simp [hp₂_eq], by simp [hp₃_eq]⟩
  · exact h0 0 1 (by decide)
      ⟨by simp [hp₂_eq], by simp [hp₃_eq], by simp [hp₂_eq], by simp [hp₃_eq]⟩

private lemma exists_third_fin3 (k₂ k₃ : Fin 3) (h : k₂ ≠ k₃) :
    ∃ k₁ : Fin 3, k₁ ≠ k₂ ∧ k₁ ≠ k₃ := by
  fin_cases k₂ <;> fin_cases k₃ <;>
    (first | exact absurd rfl h | exact ⟨0, by decide⟩ |
      exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩)

private def skewTopTag : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3) → ℕ
  | none => 0 | some (.inr (.inl _)) => 1 | _ => 2

private def skewBotTag : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3) → ℕ
  | some (.inl _) => 0 | some (.inr (.inl _)) => 1 | some (.inr (.inr c)) => c.1 + 2 | none => 5

private lemma emb_skewStar_of_top_deg_ge_three {A B : Type*} [Finite A] [Finite B]
    (H : BipartiteGraph A B) (hAcyc : H.toSimpleGraph.IsAcyclic)
    (hCAcyc : H.compl.toSimpleGraph.IsAcyclic) (hcardA : 3 ≤ Nat.card A)
    {a₁ : A} (hdeg : 3 ≤ (H.topNeighborSet a₁).ncard) :
    Nonempty (H.Embedding skewStarBipartite) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A; let _ : Fintype B := Fintype.ofFinite B
  obtain ⟨S_B, hSB_sub, hSB_card⟩ :=
    Finset.exists_subset_card_eq (s := (H.topNeighborSet a₁).toFinset) (n := 3)
      (by rw [← Set.ncard_eq_toFinset_card']; exact hdeg)
  obtain ⟨b₀, b₁, b₂, hb01, hb02, hb12, hSB_eq⟩ := Finset.card_eq_three.mp hSB_card
  let bs : Fin 3 → B := ![b₀, b₁, b₂]
  have hbs_inj : Function.Injective bs := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [bs]
  have hbs_adj : ∀ i : Fin 3, H.Adj a₁ (bs i) := fun i ↦ by
    have hb : bs i ∈ S_B := by fin_cases i <;> rw [hSB_eq] <;> simp [bs]
    exact (H.mem_topNeighborSet a₁ _).mp (Set.mem_toFinset.mp (hSB_sub hb))
  have hcardA' : 2 ≤ (Finset.univ.erase a₁).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a₁), Finset.card_univ,
      ← Nat.card_eq_fintype_card]; omega
  obtain ⟨T_A, hTA_sub, hTA_card⟩ := Finset.exists_subset_card_eq hcardA'
  obtain ⟨a₂, a₃, ha23, hTA_eq⟩ := Finset.card_eq_two.mp hTA_card
  have ha12 : a₁ ≠ a₂ := (Finset.ne_of_mem_erase (hTA_sub (by rw [hTA_eq]; simp))).symm
  have ha13 : a₁ ≠ a₃ := (Finset.ne_of_mem_erase (hTA_sub (by rw [hTA_eq]; simp))).symm
  let pat : A → Fin 3 → Bool := fun a i ↦ decide (H.Adj a (bs i))
  have hpat_atMostOne : ∀ a : A, a ≠ a₁ →
      ∀ i j : Fin 3, i ≠ j → ¬ (pat a i = true ∧ pat a j = true) := fun a ha i j hij ⟨hi, hj⟩ ↦
    not_four_cycle_of_isAcyclic hAcyc ha (hbs_inj.ne hij) (of_decide_eq_true hi)
      (of_decide_eq_true hj) (hbs_adj i) (hbs_adj j)
  have hpat_noCommonZero : ∀ x y : A, x ≠ y → ∀ i j : Fin 3, i ≠ j →
      ¬ (pat x i = false ∧ pat y i = false ∧ pat x j = false ∧ pat y j = false) :=
    fun x y hxy i j hij ⟨hxi, hyi, hxj, hyj⟩ ↦
      not_four_cycle_of_isAcyclic (H := H.compl) hCAcyc hxy (hbs_inj.ne hij)
        (of_decide_eq_false hxi) (of_decide_eq_false hxj)
        (of_decide_eq_false hyi) (of_decide_eq_false hyj)
  obtain ⟨k₂, k₃, hk23, hpat2, hpat3⟩ := unit_patterns_of_no_c4 (pat a₂) (pat a₃)
    (hpat_atMostOne a₂ ha12.symm) (hpat_atMostOne a₃ ha13.symm) (hpat_noCommonZero a₂ a₃ ha23)
  obtain ⟨k₁, hk12, hk13⟩ := exists_third_fin3 k₂ k₃ hk23
  have hA_three : ∀ a : A, a = a₁ ∨ a = a₂ ∨ a = a₃ := fun a ↦ by
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hna1, hna2, hna3⟩
    obtain ⟨ka, k₂', hka2', hpat_a, hpat2'⟩ := unit_patterns_of_no_c4 (pat a) (pat a₂)
      (hpat_atMostOne a hna1) (hpat_atMostOne a₂ ha12.symm) (hpat_noCommonZero a a₂ hna2)
    obtain ⟨ka', k₃', hka3', hpat_a', hpat3'⟩ := unit_patterns_of_no_c4 (pat a) (pat a₃)
      (hpat_atMostOne a hna1) (hpat_atMostOne a₃ ha13.symm) (hpat_noCommonZero a a₃ hna3)
    have hk2_eq : k₂' = k₂ := by simpa using (hpat2 k₂').symm.trans (hpat2' k₂')
    have hk3_eq : k₃' = k₃ := by simpa using (hpat3 k₃').symm.trans (hpat3' k₃')
    have hka_eq : ka' = ka := by simpa using (hpat_a ka').symm.trans (hpat_a' ka')
    have hka_k1 : ka = k₁ := by
      have : ka.1 ≠ k₂.1 := Fin.val_ne_of_ne (hk2_eq ▸ hka2')
      have : ka.1 ≠ k₃.1 := Fin.val_ne_of_ne (hk3_eq ▸ hka_eq ▸ hka3')
      have : k₁.1 ≠ k₂.1 := Fin.val_ne_of_ne hk12
      have : k₁.1 ≠ k₃.1 := Fin.val_ne_of_ne hk13
      exact Fin.ext (by omega)
    rw [hka_k1] at hpat_a
    have hn_adj : ∀ (x : A) (k : Fin 3), (∀ i, pat x i = decide (i = k)) →
        ∀ j : Fin 3, j ≠ k → ¬ H.Adj x (bs j) := fun x k hx j hjk ↦ by
      simpa [pat, hjk] using hx j
    exact not_three_matching_of_compl_isAcyclic hCAcyc hna2 hna3 ha23
      (hbs_inj.ne hk12) (hbs_inj.ne hk13) (hbs_inj.ne hk23)
      (hn_adj a k₁ hpat_a k₂ hk12.symm) (hn_adj a k₁ hpat_a k₃ hk13.symm)
      (hn_adj a₂ k₂ hpat2 k₁ hk12) (hn_adj a₂ k₂ hpat2 k₃ hk23.symm)
      (hn_adj a₃ k₃ hpat3 k₁ hk13) (hn_adj a₃ k₃ hpat3 k₂ hk23)
  let d₁ := bs k₁; let d₂ := bs k₂; let d₃ := bs k₃
  have hd12 : d₁ ≠ d₂ := hbs_inj.ne hk12
  have hd13 : d₁ ≠ d₃ := hbs_inj.ne hk13
  have hd23 : d₂ ≠ d₃ := hbs_inj.ne hk23
  have hadj_a1 : H.Adj a₁ d₁ ∧ H.Adj a₁ d₂ ∧ H.Adj a₁ d₃ :=
    ⟨hbs_adj k₁, hbs_adj k₂, hbs_adj k₃⟩
  have hadj_a2 : ¬ H.Adj a₂ d₁ ∧ H.Adj a₂ d₂ ∧ ¬ H.Adj a₂ d₃ := by
    have h1 := hpat2 k₁; have h2 := hpat2 k₂; have h3 := hpat2 k₃
    simp_all [pat, d₁, d₂, d₃, hk23.symm]
  have hadj_a3 : ¬ H.Adj a₃ d₁ ∧ ¬ H.Adj a₃ d₂ ∧ H.Adj a₃ d₃ := by
    have h1 := hpat3 k₁; have h2 := hpat3 k₂; have h3 := hpat3 k₃
    simp_all [pat, d₁, d₂, d₃]
  have hB_extra : ∀ b : B, b ∉ ({d₁, d₂, d₃} : Set B) →
      ¬ H.Adj a₁ b ∧ (H.Adj a₂ b ↔ ¬ H.Adj a₃ b) := by
    intro b hb
    have hbd1 : d₁ ≠ b := fun h ↦ hb (by simp [h])
    have hbd2 : d₂ ≠ b := fun h ↦ hb (by simp [h])
    have hbd3 : d₃ ≠ b := fun h ↦ hb (by simp [h])
    have hna1b : ¬ H.Adj a₁ b := fun ha1b ↦ by
      by_cases ha2b : H.Adj a₂ b
      · exact not_four_cycle_of_isAcyclic hAcyc ha12 hbd2 hadj_a1.2.1 ha1b hadj_a2.2.1 ha2b
      · by_cases ha3b : H.Adj a₃ b
        · exact not_four_cycle_of_isAcyclic hAcyc ha13 hbd3 hadj_a1.2.2 ha1b hadj_a3.2.2 ha3b
        · exact not_four_cycle_of_isAcyclic (H := H.compl) hCAcyc ha23 hbd1
            hadj_a2.1 ha2b hadj_a3.1 ha3b
    refine ⟨hna1b, ⟨fun ha2b ha3b ↦ not_six_cycle_of_isAcyclic hAcyc ha12 ha13 ha23
      hbd2 hd23 hbd3.symm hadj_a1.2.1 hadj_a2.2.1 ha2b ha3b hadj_a3.2.2 hadj_a1.2.2,
      fun hna3b ↦ by_contra fun hna2b ↦ not_four_cycle_of_isAcyclic (H := H.compl) hCAcyc ha23 hbd1
        hadj_a2.1 hna2b hadj_a3.1 hna3b⟩⟩
  have hB_extra_sub : ∀ b₄ b₅ : B,
      b₄ ∉ ({d₁, d₂, d₃} : Set B) → b₅ ∉ ({d₁, d₂, d₃} : Set B) → b₄ = b₅ := fun b₄ b₅ hb4 hb5 ↦ by
    by_contra hne
    obtain ⟨hna1_4, hiff4⟩ := hB_extra b₄ hb4; obtain ⟨hna1_5, hiff5⟩ := hB_extra b₅ hb5
    have hb4_d1 : d₁ ≠ b₄ := fun h ↦ hb4 (by simp [h])
    have hb5_d1 : d₁ ≠ b₅ := fun h ↦ hb5 (by simp [h])
    by_cases h24 : H.Adj a₂ b₄ <;> by_cases h25 : H.Adj a₂ b₅
    · exact not_four_cycle_of_isAcyclic (H := H.compl) hCAcyc ha13 hne
        hna1_4 hna1_5 (hiff4.mp h24) (hiff5.mp h25)
    · exact not_three_matching_of_compl_isAcyclic hCAcyc ha12 ha13 ha23 hb4_d1 hb5_d1 hne
        hna1_4 hna1_5 hadj_a2.1 h25 hadj_a3.1 (hiff4.mp h24)
    · exact not_three_matching_of_compl_isAcyclic hCAcyc ha12 ha13 ha23 hb5_d1 hb4_d1 (Ne.symm hne)
        hna1_5 hna1_4 hadj_a2.1 h24 hadj_a3.1 (hiff5.mp h25)
    · exact not_four_cycle_of_isAcyclic (H := H.compl) hCAcyc ha12 hne hna1_4 hna1_5 h24 h25
  suffices ∀ (x₂ x₃ : A) (y₂ y₃ : B),
      a₁ ≠ x₂ → a₁ ≠ x₃ → x₂ ≠ x₃ → (∀ a : A, a = a₁ ∨ a = x₂ ∨ a = x₃) →
      d₁ ≠ y₂ → d₁ ≠ y₃ → y₂ ≠ y₃ → H.Adj a₁ d₁ → H.Adj a₁ y₂ → H.Adj a₁ y₃ →
      ¬ H.Adj x₂ d₁ → H.Adj x₂ y₂ → ¬ H.Adj x₂ y₃ →
      ¬ H.Adj x₃ d₁ → ¬ H.Adj x₃ y₂ → H.Adj x₃ y₃ →
      (∀ b : B, b ∉ ({d₁, y₂, y₃} : Set B) → ¬ H.Adj a₁ b ∧ ¬ H.Adj x₂ b ∧ H.Adj x₃ b) →
      (∀ b₄ b₅ : B, b₄ ∉ ({d₁, y₂, y₃} : Set B) → b₅ ∉ ({d₁, y₂, y₃} : Set B) → b₄ = b₅) →
      Nonempty (H.Embedding skewStarBipartite) by
    by_cases hex : ∃ b₄ : B, b₄ ∉ ({d₁, d₂, d₃} : Set B) ∧ H.Adj a₂ b₄
    · obtain ⟨b₄, hb4, ha2b4⟩ := hex
      have hset_eq : ({d₁, d₃, d₂} : Set B) = {d₁, d₂, d₃} := by ext x; simp; tauto
      refine this a₃ a₂ d₃ d₂ ha13 ha12 ha23.symm
        (fun a ↦ by rcases hA_three a with ha | ha | ha <;> tauto)
        hd13 hd12 hd23.symm hadj_a1.1 hadj_a1.2.2 hadj_a1.2.1
        hadj_a3.1 hadj_a3.2.2 hadj_a3.2.1 hadj_a2.1 hadj_a2.2.2 hadj_a2.2.1
        (fun b hb ↦ ?_) (fun u v hu hv ↦ hB_extra_sub u v (hset_eq ▸ hu) (hset_eq ▸ hv))
      have hb' : b ∉ ({d₁, d₂, d₃} : Set B) := hset_eq ▸ hb
      obtain rfl := hB_extra_sub b b₄ hb' hb4
      exact ⟨(hB_extra b hb').1, (hB_extra b hb').2.mp ha2b4, ha2b4⟩
    · refine this a₂ a₃ d₂ d₃ ha12 ha13 ha23 hA_three hd12 hd13 hd23
        hadj_a1.1 hadj_a1.2.1 hadj_a1.2.2
        hadj_a2.1 hadj_a2.2.1 hadj_a2.2.2 hadj_a3.1 hadj_a3.2.1 hadj_a3.2.2 (fun b hb ↦ ?_)
        hB_extra_sub
      have hna2 : ¬ H.Adj a₂ b := fun h2 ↦ hex ⟨b, hb, h2⟩
      exact ⟨(hB_extra b hb).1, hna2,
        Decidable.of_not_not fun h3 ↦ hna2 ((hB_extra b hb).2.mpr h3)⟩
  intro x₂ x₃ y₂ y₃ hx12 hx13 hx23 hA_all hy12 hy13 hy23
    h11 h12 h13 h21 h22 h23 h31 h32 h33 hextra hextra_sub
  let topFn : A → {v : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3) // skewStarIsEven v = true} := fun a ↦
    if a = a₁ then ⟨none, rfl⟩
    else if a = x₂ then ⟨some (.inr (.inl 1)), rfl⟩ else ⟨some (.inr (.inr 1)), rfl⟩
  let botFn : B → {v : Option (Fin 1 ⊕ Fin 2 ⊕ Fin 3) // skewStarIsEven v = false} := fun b ↦
    if b = d₁ then ⟨some (.inl 0), rfl⟩ else if b = y₂ then ⟨some (.inr (.inl 0)), rfl⟩
    else if b = y₃ then ⟨some (.inr (.inr 0)), rfl⟩ else ⟨some (.inr (.inr 2)), rfl⟩
  have htopTag : ∀ a : A, skewTopTag (topFn a).1 =
      if a = a₁ then 0 else if a = x₂ then 1 else 2 := fun a ↦ by
    dsimp only [topFn]; split_ifs <;> rfl
  have hbotTag : ∀ b : B, skewBotTag (botFn b).1 =
      if b = d₁ then 0 else if b = y₂ then 1 else if b = y₃ then 2 else 4 := fun b ↦ by
    dsimp only [botFn]; split_ifs <;> rfl
  have htopInj : Function.Injective topFn := fun u v huv ↦ by
    have ht := congrArg (fun z ↦ skewTopTag z.1) huv; rw [htopTag u, htopTag v] at ht
    rcases hA_all u with hu | hu | hu <;> rcases hA_all v with hv | hv | hv <;>
      rw [hu, hv] at ht ⊢ <;>
      simp only [↓reduceIte, hx12.symm, hx13.symm, hx23.symm] at ht <;> omega
  have hbotInj : Function.Injective botFn := fun u v huv ↦ by
    have ht := congrArg (fun z ↦ skewBotTag z.1) huv; rw [hbotTag u, hbotTag v] at ht
    split_ifs at ht with hu1 hv1 hv2 hv3 hu2 hv1 hv2 hv3 hu3 hv1 hv2 hv3 hv1 hv2 hv3 <;> try omega
    exacts [hu1.trans hv1.symm, hu2.trans hv2.symm, hu3.trans hv3.symm,
      hextra_sub u v (by simp [hu1, hu2, hu3]) (by simp [hv1, hv2, hv3])]
  refine ⟨{
    topEmbedding := ⟨topFn, htopInj⟩, botEmbedding := ⟨botFn, hbotInj⟩
    map_rel_iff' := fun {a b} ↦ by
      dsimp only [Function.Embedding.coeFn_mk, topFn, botFn]
      by_cases hb1 : b = d₁
      · rw [hb1]; rcases hA_all a with rfl | rfl | rfl <;>
          simp [hx12.symm, hx13.symm, hx23.symm, h11, h21, h31]
      by_cases hb2 : b = y₂
      · rw [hb2]; rcases hA_all a with rfl | rfl | rfl <;>
          simp [hx12.symm, hx13.symm, hx23.symm, hy12.symm, h12, h22, h32, pathGraph_adj]
      by_cases hb3 : b = y₃
      · rw [hb3]; rcases hA_all a with rfl | rfl | rfl <;>
          simp [hx12.symm, hx13.symm, hx23.symm, hy13.symm, hy23.symm, h13, h23, h33, pathGraph_adj]
      have hb_ex := hextra b (by simp [hb1, hb2, hb3])
      rcases hA_all a with rfl | rfl | rfl <;>
        simp [hx12.symm, hx13.symm, hx23.symm, hb1, hb2, hb3, hb_ex.1, hb_ex.2.1, hb_ex.2.2,
          pathGraph_adj] }⟩

private lemma connected_induce_connectedComponent_supp {V : Type*} {G : SimpleGraph V}
    (K : G.ConnectedComponent) : (G.induce K.supp).Connected := by
  have : Nonempty K.supp := K.nonempty_supp.to_subtype
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  obtain ⟨w⟩ := ConnectedComponent.exact (((ConnectedComponent.mem_supp_iff K u).mp hu).trans
    ((ConnectedComponent.mem_supp_iff K v).mp hv).symm)
  refine ⟨w.induce K.supp fun x hx ↦ (ConnectedComponent.mem_supp_iff K x).mpr ?_⟩
  exact (ConnectedComponent.sound
    (w.reachable_of_mem_support w.start_mem_support hx)).symm.trans
      ((ConnectedComponent.mem_supp_iff K u).mp hu)

private lemma emb_of_parity_pathSeven {A B : Type*} {H : BipartiteGraph A B}
    (g : H.toSimpleGraph ↪g pathGraph 7) (p : Bool)
    (hpar : ∀ x : A ⊕ B, Sum.elim (fun _ ↦ true) (fun _ ↦ false) x = (decide (Even (g x).1) == p)) :
    Nonempty (H.Embedding pathSevenBipartite) ∨ Nonempty (H.Embedding pathSevenBipartite.swap) := by
  cases p
  · refine Or.inr ⟨{
      topEmbedding := ⟨fun a ↦ ⟨g (.inl a), Nat.not_even_iff_odd.mp (by
        have h := hpar (.inl a); simpa using h)⟩,
        fun _ _ h ↦ Sum.inl.inj (g.injective (Subtype.ext_iff.mp h))⟩
      botEmbedding := ⟨fun b ↦ ⟨g (.inr b), by have h := hpar (.inr b); simpa using h⟩,
        fun _ _ h ↦ Sum.inr.inj (g.injective (Subtype.ext_iff.mp h))⟩
      map_rel_iff' := fun {a b} ↦
        (pathGraph 7).adj_comm _ _ |>.trans (g.map_rel_iff.trans (H.toSimpleGraph_adj_inl_inr a b))
    }⟩
  · refine Or.inl ⟨{
      topEmbedding := ⟨fun a ↦ ⟨g (.inl a), by have h := hpar (.inl a); simpa using h⟩,
        fun _ _ h ↦ Sum.inl.inj (g.injective (Subtype.ext_iff.mp h))⟩
      botEmbedding := ⟨fun b ↦ ⟨g (.inr b), Nat.not_even_iff_odd.mp (by
        have h := hpar (.inr b); simpa using h)⟩,
        fun _ _ h ↦ Sum.inr.inj (g.injective (Subtype.ext_iff.mp h))⟩
      map_rel_iff' := fun {a b} ↦ g.map_rel_iff.trans (H.toSimpleGraph_adj_inl_inr a b) }⟩

private lemma pathGraph_even_ne_of_adj {n : ℕ} {u v : Fin n}
    (hadj : (pathGraph n).Adj u v) : decide (Even u.1) ≠ decide (Even v.1) := by
  rw [pathGraph_adj] at hadj
  have hnot : Even u.1 ↔ ¬ Even v.1 := by rcases hadj with h | h <;> simp [← h, Nat.even_add_one]
  by_cases hu : Even u.1
  · simp [hu, hnot.mp hu]
  · simp [hu, not_not.mp (mt hnot.mpr hu)]

private lemma not_three_indep_edges {A B : Type*} {H : BipartiteGraph A B}
    (hCAcyc : H.compl.toSimpleGraph.IsAcyclic) {x₁ y₁ x₂ y₂ x₃ y₃ : A ⊕ B}
    (he₁ : H.toSimpleGraph.Adj x₁ y₁) (he₂ : H.toSimpleGraph.Adj x₂ y₂)
    (he₃ : H.toSimpleGraph.Adj x₃ y₃)
    (h12 : ∀ u ∈ ({x₁, y₁} : Set (A ⊕ B)), ∀ v ∈ ({x₂, y₂} : Set (A ⊕ B)),
      u ≠ v ∧ ¬ H.toSimpleGraph.Adj u v)
    (h13 : ∀ u ∈ ({x₁, y₁} : Set (A ⊕ B)), ∀ v ∈ ({x₃, y₃} : Set (A ⊕ B)),
      u ≠ v ∧ ¬ H.toSimpleGraph.Adj u v)
    (h23 : ∀ u ∈ ({x₂, y₂} : Set (A ⊕ B)), ∀ v ∈ ({x₃, y₃} : Set (A ⊕ B)),
      u ≠ v ∧ ¬ H.toSimpleGraph.Adj u v) : False := by
  have extr : ∀ {x y : A ⊕ B}, H.toSimpleGraph.Adj x y →
      ∃ a : A, ∃ b : B,
        Sum.inl a ∈ ({x, y} : Set (A ⊕ B)) ∧ Sum.inr b ∈ ({x, y} : Set (A ⊕ B)) := by
    rintro (a | b) (a' | b') h
    · exact False.elim (H.toSimpleGraph_adj_inl_inl a a' h)
    · exact ⟨a, b', by simp, by simp⟩
    · exact ⟨a', b, by simp, by simp⟩
    · exact False.elim (H.toSimpleGraph_adj_inr_inr b b' h)
  obtain ⟨a₁, b₁, ha1, hb1⟩ := extr he₁; obtain ⟨a₂, b₂, ha2, hb2⟩ := extr he₂
  obtain ⟨a₃, b₃, ha3, hb3⟩ := extr he₃
  exact not_three_matching_of_compl_isAcyclic hCAcyc
    (fun h ↦ (h12 _ ha1 _ ha2).1 (congrArg Sum.inl h))
    (fun h ↦ (h13 _ ha1 _ ha3).1 (congrArg Sum.inl h))
    (fun h ↦ (h23 _ ha2 _ ha3).1 (congrArg Sum.inl h))
    (fun h ↦ (h12 _ hb1 _ hb2).1 (congrArg Sum.inr h))
    (fun h ↦ (h13 _ hb1 _ hb3).1 (congrArg Sum.inr h))
    (fun h ↦ (h23 _ hb2 _ hb3).1 (congrArg Sum.inr h))
    (h12 _ ha1 _ hb2).2 (h13 _ ha1 _ hb3).2
    (fun h ↦ (h12 _ hb1 _ ha2).2 (H.toSimpleGraph.adj_comm _ _ |>.mp h)) (h23 _ ha2 _ hb3).2
    (fun h ↦ (h13 _ hb1 _ ha3).2 (H.toSimpleGraph.adj_comm _ _ |>.mp h))
    (fun h ↦ (h23 _ hb2 _ ha3).2 (H.toSimpleGraph.adj_comm _ _ |>.mp h))

private lemma p3_ends_of_iso {A B : Type*} {H : BipartiteGraph A B} {S : Set (A ⊕ B)}
    (e : H.toSimpleGraph.induce S ≃g pathGraph 3) :
    (∃ a : A, ∃ b₁ b₂ : B, b₁ ≠ b₂ ∧ Sum.inr b₁ ∈ S ∧ Sum.inr b₂ ∈ S ∧
      ∀ u : A, Sum.inl u ∈ S → u = a) ∨
    (∃ b : B, ∃ a₁ a₂ : A, a₁ ≠ a₂ ∧ Sum.inl a₁ ∈ S ∧ Sum.inl a₂ ∈ S ∧
      ∀ v : B, Sum.inr v ∈ S → v = b) := by
  have h01 : H.toSimpleGraph.Adj (e.symm 0).1 (e.symm 1).1 :=
    e.symm.map_rel_iff.mpr (by decide : (pathGraph 3).Adj 0 1)
  have h12 : H.toSimpleGraph.Adj (e.symm 1).1 (e.symm 2).1 :=
    e.symm.map_rel_iff.mpr (by decide : (pathGraph 3).Adj 1 2)
  have hne02 : (e.symm 0).1 ≠ (e.symm 2).1 :=
    fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (e.symm.injective (Subtype.ext h))
  rcases hm : (e.symm 1).1 with a | b <;> rcases hx0 : (e.symm 0).1 with a₀ | b₁ <;>
    rcases hx2 : (e.symm 2).1 with a₂ | b₂
  · exact False.elim (H.toSimpleGraph_adj_inl_inl _ _ (hx0 ▸ hm ▸ h01))
  · exact False.elim (H.toSimpleGraph_adj_inl_inl _ _ (hx0 ▸ hm ▸ h01))
  · exact False.elim (H.toSimpleGraph_adj_inl_inl _ _ (hx2 ▸ hm ▸ h12))
  · refine Or.inl ⟨a, b₁, b₂, fun h ↦ hne02 (by rw [hx0, hx2, h]),
      hx0 ▸ (e.symm 0).2, hx2 ▸ (e.symm 2).2, fun u hu ↦ ?_⟩
    generalize heq_k : e ⟨.inl u, hu⟩ = k
    have hval := e.symm_apply_apply ⟨.inl u, hu⟩ ▸ congrArg (fun j ↦ (e.symm j).1) heq_k
    fin_cases k <;> simp_all
  · refine Or.inr ⟨b, a₀, a₂, fun h ↦ hne02 (by rw [hx0, hx2, h]),
      hx0 ▸ (e.symm 0).2, hx2 ▸ (e.symm 2).2, fun v hv ↦ ?_⟩
    generalize heq_k : e ⟨.inr v, hv⟩ = k
    have hval := e.symm_apply_apply ⟨.inr v, hv⟩ ▸ congrArg (fun j ↦ (e.symm j).1) heq_k
    fin_cases k <;> simp_all
  · exact False.elim (H.toSimpleGraph_adj_inr_inr _ _ (hx2 ▸ hm ▸ h12))
  · exact False.elim (H.toSimpleGraph_adj_inr_inr _ _ (hx0 ▸ hm ▸ h01))
  · exact False.elim (H.toSimpleGraph_adj_inr_inr _ _ (hx0 ▸ hm ▸ h01))

private lemma emb_pathSeven_of_four_two {A B : Type*} {H : BipartiteGraph A B}
    {S₁ S₂ : Set (A ⊕ B)} (hconn₁ : (H.toSimpleGraph.induce S₁).Connected)
    (huniv : S₁ ∪ S₂ = Set.univ)
    (hno_cross : ∀ {x y : A ⊕ B}, x ∈ S₁ → y ∈ S₂ → ¬ H.toSimpleGraph.Adj x y)
    (e₁ : H.toSimpleGraph.induce S₁ ≃g pathGraph 4)
    (e₂ : H.toSimpleGraph.induce S₂ ≃g pathGraph 2) :
    Nonempty (H.Embedding pathSevenBipartite) ∨ Nonempty (H.Embedding pathSevenBipartite.swap) := by
  classical
  let isTop : A ⊕ B → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
  have hisTop_adj : ∀ {x y : A ⊕ B}, H.toSimpleGraph.Adj x y → isTop x ≠ isTop y := by
    rintro (a₁ | b₁) (a₂ | b₂) hadj <;> simp_all [isTop]
  let p₁ : Bool := isTop (e₁.symm 0).1; let p₂ : Bool := isTop (e₂.symm 0).1
  let map2 : Fin 2 → Fin 7 := fun j ↦
    if j.1 = 0 then (if p₂ == p₁ then 6 else 5) else (if p₂ == p₁ then 5 else 6)
  have hmap2_ge : ∀ j : Fin 2, 5 ≤ (map2 j).1 := fun j ↦ by
    fin_cases j <;> dsimp [map2] <;> split_ifs <;> decide
  have hmap2_inj : Function.Injective map2 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [map2] at hij <;> split_ifs at hij <;>
      first | rfl | exact absurd (congrArg Fin.val hij) (by decide)
  have hmap2_adj : ∀ i j : Fin 2,
      (pathGraph 7).Adj (map2 i) (map2 j) ↔ (pathGraph 2).Adj i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [map2] <;> split_ifs <;> decide
  have hmemS2 : ∀ {x : A ⊕ B}, x ∉ S₁ → x ∈ S₂ := fun {x} hx ↦
    (Set.mem_union x S₁ S₂ |>.mp (huniv ▸ Set.mem_univ x)).resolve_left hx
  let gFun : A ⊕ B → Fin 7 := fun x ↦
    if hx : x ∈ S₁ then Fin.castLE (by decide : 4 ≤ 7) (e₁ ⟨x, hx⟩)
    else map2 (e₂ ⟨x, hmemS2 hx⟩)
  let g : H.toSimpleGraph ↪g pathGraph 7 :=
    { toFun := gFun
      inj' := fun x y hxy ↦ by
        dsimp only [gFun] at hxy
        by_cases hx : x ∈ S₁ <;> by_cases hy : y ∈ S₁
        · rw [dite_eq_left hx, dite_eq_left hy] at hxy
          exact congrArg Subtype.val
            (e₁.injective (Fin.ext (Fin.val_castLE (by decide : 4 ≤ 7) _ ▸
              Fin.val_castLE (by decide : 4 ≤ 7) _ ▸ congrArg Fin.val hxy)))
        · rw [dite_eq_left hx, dite_eq_right hy] at hxy
          have hge := hmap2_ge (e₂ ⟨y, hmemS2 hy⟩); have hlt := (e₁ ⟨x, hx⟩).2
          have hv := congrArg Fin.val hxy; dsimp at hv; omega
        · rw [dite_eq_right hx, dite_eq_left hy] at hxy
          have hge := hmap2_ge (e₂ ⟨x, hmemS2 hx⟩); have hlt := (e₁ ⟨y, hy⟩).2
          have hv := congrArg Fin.val hxy; dsimp at hv; omega
        · rw [dite_eq_right hx, dite_eq_right hy] at hxy
          exact congrArg Subtype.val (e₂.injective (hmap2_inj hxy))
      map_rel_iff' := fun {x y} ↦ by
        change (pathGraph 7).Adj (gFun x) (gFun y) ↔ H.toSimpleGraph.Adj x y
        dsimp only [gFun]
        by_cases hx : x ∈ S₁ <;> by_cases hy : y ∈ S₁
        · rw [dite_eq_left hx, dite_eq_left hy]
          exact (by simp [pathGraph_adj] :
            (pathGraph 7).Adj (Fin.castLE (by decide : 4 ≤ 7) (e₁ ⟨x, hx⟩))
              (Fin.castLE (by decide : 4 ≤ 7) (e₁ ⟨y, hy⟩)) ↔
              (pathGraph 4).Adj (e₁ ⟨x, hx⟩) (e₁ ⟨y, hy⟩)).trans e₁.map_rel_iff
        · rw [dite_eq_left hx, dite_eq_right hy]
          refine ⟨fun hadj ↦ False.elim ?_, fun hadj ↦ False.elim (hno_cross hx (hmemS2 hy) hadj)⟩
          have hge := hmap2_ge (e₂ ⟨y, hmemS2 hy⟩); have hlt := (e₁ ⟨x, hx⟩).2
          rw [pathGraph_adj] at hadj; dsimp at hadj; omega
        · rw [dite_eq_right hx, dite_eq_left hy]
          refine ⟨fun hadj ↦ False.elim ?_,
            fun hadj ↦ False.elim (hno_cross hy (hmemS2 hx) hadj.symm)⟩
          have hge := hmap2_ge (e₂ ⟨x, hmemS2 hx⟩); have hlt := (e₁ ⟨y, hy⟩).2
          rw [pathGraph_adj] at hadj; dsimp at hadj; omega
        · rw [dite_eq_right hx, dite_eq_right hy]
          exact (hmap2_adj _ _).trans e₂.map_rel_iff }
  have hparC1 : ∀ z : S₁, isTop z.1 = (decide (Even (e₁ z).1) == p₁) := by
    rcases connected_bool_coloring_eq_or_not hconn₁
      (c₁ := fun z : S₁ ↦ isTop z.1) (c₂ := fun z : S₁ ↦ decide (Even (e₁ z).1) == p₁)
      (fun hadj ↦ hisTop_adj hadj)
      (fun {u v} hadj ↦ by
        have hev := pathGraph_even_ne_of_adj (e₁.map_rel_iff.mpr hadj)
        cases p₁ <;> cases hdu : decide (Even (e₁ u).1) <;>
          cases hdv : decide (Even (e₁ v).1) <;> simp_all) with
      h | h
    · exact h
    · exfalso; have h0 := h (e₁.symm 0); simp [p₁] at h0
  have hparC2 : ∀ z : S₂, isTop z.1 = (decide (Even (map2 (e₂ z)).1) == p₁) := fun z ↦ by
    have hz01 : z = e₂.symm 0 ∨ z = e₂.symm 1 := by
      generalize hj : e₂ z = j
      fin_cases j
      · exact Or.inl (e₂.symm_apply_apply z ▸ congrArg e₂.symm hj)
      · exact Or.inr (e₂.symm_apply_apply z ▸ congrArg e₂.symm hj)
    rcases hz01 with rfl | rfl
    · simp only [RelIso.apply_symm_apply, map2]
      cases hp1 : p₁ <;> cases hp2 : p₂ <;> simp [p₂] at hp2 <;>
        simp [hp2, show Even 6 from by decide, show Odd 5 from by decide]
    · have hne_top := hisTop_adj (e₂.symm.map_rel_iff.mpr (by decide : (pathGraph 2).Adj 0 1))
      simp only [RelIso.apply_symm_apply, map2]
      cases hp1 : p₁ <;> cases hp2 : isTop (e₂.symm 0).1 <;> cases hp2' : isTop (e₂.symm 1).1 <;>
        simp_all [p₂, show Even 6 from by decide, show Odd 5 from by decide]
  refine emb_of_parity_pathSeven g p₁ fun x ↦ ?_
  change isTop x = (decide (Even (gFun x).1) == p₁); dsimp only [gFun]
  by_cases hx : x ∈ S₁
  · have hgx : (if hx' : x ∈ S₁ then Fin.castLE (by decide : 4 ≤ 7) (e₁ ⟨x, hx'⟩)
        else map2 (e₂ ⟨x, hmemS2 hx'⟩)) = Fin.castLE (by decide : 4 ≤ 7) (e₁ ⟨x, hx⟩) :=
      dite_eq_left hx
    simp only [hgx, Fin.val_castLE]; exact hparC1 ⟨x, hx⟩
  · have hgx : (if hx' : x ∈ S₁ then Fin.castLE (by decide : 4 ≤ 7) (e₁ ⟨x, hx'⟩)
        else map2 (e₂ ⟨x, hmemS2 hx'⟩)) = map2 (e₂ ⟨x, hmemS2 hx⟩) :=
      dite_eq_right hx
    simp only [hgx]; exact hparC2 ⟨x, hmemS2 hx⟩

private lemma false_of_five_two_comps {A B : Type*} {H : BipartiteGraph A B}
    (hCAcyc : H.compl.toSimpleGraph.IsAcyclic) {S₁ S₂ : Set (A ⊕ B)}
    (hno_cross : ∀ {x y : A ⊕ B}, x ∈ S₁ → y ∈ S₂ → x ≠ y ∧ ¬ H.toSimpleGraph.Adj x y)
    (e₁ : H.toSimpleGraph.induce S₁ ≃g pathGraph 5)
    (e₂ : H.toSimpleGraph.induce S₂ ≃g pathGraph 2) : False := by
  refine not_three_indep_edges hCAcyc
    (e₁.symm.map_rel_iff.mpr (by decide : (pathGraph 5).Adj 0 1))
    (e₁.symm.map_rel_iff.mpr (by decide : (pathGraph 5).Adj 3 4))
    (e₂.symm.map_rel_iff.mpr (by decide : (pathGraph 2).Adj 0 1)) ?_ ?_ ?_
  · rintro _ (rfl | rfl) _ (rfl | rfl) <;> refine ⟨fun h ↦ ?_, fun hadj ↦ ?_⟩
    all_goals first
      | exact absurd (e₁.symm.injective (Subtype.ext h)) (by decide)
      | exact absurd (e₁.symm.map_rel_iff.mp hadj) (by decide)
  · rintro _ (rfl | rfl) _ (rfl | rfl) <;> exact hno_cross (e₁.symm _).2 (e₂.symm _).2
  · rintro _ (rfl | rfl) _ (rfl | rfl) <;> exact hno_cross (e₁.symm _).2 (e₂.symm _).2

private lemma false_of_four_three_comps {A B : Type*}
    {H : BipartiteGraph A B} {S₁ : Set (A ⊕ B)}
    (hcomp : ∀ {x y : A ⊕ B}, x ∈ S₁ → H.toSimpleGraph.Adj x y → y ∈ S₁)
    (hsumA : ∀ a : A, (H.topNeighborSet a).ncard + (H.compl.topNeighborSet a).ncard = Nat.card B)
    (hsumB : ∀ b : B, (H.botNeighborSet b).ncard + (H.compl.botNeighborSet b).ncard = Nat.card A)
    (hctop : ∀ a : A, (H.compl.topNeighborSet a).ncard ≤ 2)
    (hcbot : ∀ b : B, (H.compl.botNeighborSet b).ncard ≤ 2)
    (hcardA : Nat.card A = 4) (_hcardB : Nat.card B = 3)
    (e₁ : H.toSimpleGraph.induce S₁ ≃g pathGraph 4) : False := by
  let isTop : A ⊕ B → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
  have hisTop_adj : ∀ {x y : A ⊕ B}, H.toSimpleGraph.Adj x y → isTop x ≠ isTop y := by
    rintro (a₁ | b₁) (a₂ | b₂) hadj <;> simp_all [isTop]
  have hdeg_end : ∀ (i j : Fin 4), (∀ k : Fin 4, (pathGraph 4).Adj i k ↔ k = j) →
      (H.toSimpleGraph.neighborSet (e₁.symm i).1).ncard = 1 := fun i j hij ↦ by
    have hns : H.toSimpleGraph.neighborSet (e₁.symm i).1 = {(e₁.symm j).1} := by
      ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
      refine ⟨fun hadj ↦ ?_, fun hz ↦ hz ▸ e₁.symm.map_rel_iff.mpr ((hij j).mpr rfl)⟩
      have hzS1 : z ∈ S₁ := hcomp (e₁.symm i).2 hadj
      have hadj_p : (pathGraph 4).Adj i (e₁ ⟨z, hzS1⟩) := by
        have h := e₁.map_rel_iff.mpr
          (show (H.toSimpleGraph.induce S₁).Adj (e₁.symm i) ⟨z, hzS1⟩ from hadj)
        rwa [RelIso.apply_symm_apply] at h
      exact congrArg Subtype.val
        (e₁.symm_apply_apply ⟨z, hzS1⟩ ▸ congrArg e₁.symm ((hij _).mp hadj_p))
    rw [hns, Set.ncard_singleton]
  have hd0 := hdeg_end 0 1 (by intro k; revert k; decide)
  have hd3 := hdeg_end 3 2 (by intro k; revert k; decide)
  have hns_inl : ∀ a : A, (H.toSimpleGraph.neighborSet (.inl a)).ncard =
      (H.topNeighborSet a).ncard := fun a ↦ by
    have hns : H.toSimpleGraph.neighborSet (.inl a) = Sum.inr '' H.topNeighborSet a := by
      ext (a' | b') <;> simp [H.mem_topNeighborSet]
    rw [hns, Set.ncard_image_of_injective _ Sum.inr_injective]
  have hns_inr : ∀ b : B, (H.toSimpleGraph.neighborSet (.inr b)).ncard =
      (H.botNeighborSet b).ncard := fun b ↦ by
    have hns : H.toSimpleGraph.neighborSet (.inr b) = Sum.inl '' H.botNeighborSet b := by
      ext (a' | b') <;> simp [H.mem_botNeighborSet]
    rw [hns, Set.ncard_image_of_injective _ Sum.inl_injective]
  have hdiff_par : isTop (e₁.symm 0).1 ≠ isTop (e₁.symm 3).1 := by
    have p01 := hisTop_adj (e₁.symm.map_rel_iff.mpr (by decide : (pathGraph 4).Adj 0 1))
    have p12 := hisTop_adj (e₁.symm.map_rel_iff.mpr (by decide : (pathGraph 4).Adj 1 2))
    have p23 := hisTop_adj (e₁.symm.map_rel_iff.mpr (by decide : (pathGraph 4).Adj 2 3))
    cases h0 : isTop (e₁.symm 0).1 <;> cases h1 : isTop (e₁.symm 1).1 <;>
      cases h2 : isTop (e₁.symm 2).1 <;> cases h3 : isTop (e₁.symm 3).1 <;> intro heq
    all_goals first
      | exact p01 (h0.trans h1.symm)
      | exact p12 (h1.trans h2.symm)
      | exact p23 (h2.trans h3.symm)
      | exact absurd heq (by decide)
  rcases hx0 : (e₁.symm 0).1 with a | b <;> rcases hx3 : (e₁.symm 3).1 with a' | b'
  · exact False.elim (hdiff_par (by simp [hx0, hx3, isTop]))
  · rw [hx0, hns_inl a] at hd0; rw [hx3, hns_inr b'] at hd3
    have := hsumA a; have := hctop a; have := hsumB b'; have := hcbot b'; omega
  · rw [hx0, hns_inr b] at hd0; rw [hx3, hns_inl a'] at hd3
    have := hsumB b; have := hcbot b; have := hsumA a'; have := hctop a'; omega
  · exact False.elim (hdiff_par (by simp [hx0, hx3, isTop]))

private lemma emb_pathSeven_of_max_deg_le_two {A B : Type*} [Finite A] [Finite B]
    (H : BipartiteGraph A B) (hAcyc : H.toSimpleGraph.IsAcyclic)
    (hCAcyc : H.compl.toSimpleGraph.IsAcyclic)
    (hcardA : 3 ≤ Nat.card A) (hcardB : 3 ≤ Nat.card B)
    (htop : ∀ a : A, (H.topNeighborSet a).ncard ≤ 2)
    (hbot : ∀ b : B, (H.botNeighborSet b).ncard ≤ 2)
    (hctop : ∀ a : A, (H.compl.topNeighborSet a).ncard ≤ 2)
    (hcbot : ∀ b : B, (H.compl.botNeighborSet b).ncard ≤ 2) :
    Nonempty (H.Embedding pathSevenBipartite) ∨ Nonempty (H.Embedding pathSevenBipartite.swap) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A; let _ : Fintype B := Fintype.ofFinite B
  let G := H.toSimpleGraph; let isTop : A ⊕ B → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
  have hisTop_adj : ∀ {x y : A ⊕ B}, G.Adj x y → isTop x ≠ isTop y := by
    rintro (a₁ | b₁) (a₂ | b₂) hadj <;> simp_all [G, isTop]
  have hsumA : ∀ a : A, (H.topNeighborSet a).ncard + (H.compl.topNeighborSet a).ncard =
      Nat.card B := fun a ↦ by
    have h := topNeighborSet_ncard_add_topBiCodegree H a; rwa [topBiCodegree_def] at h
  have hsumB : ∀ b : B, (H.botNeighborSet b).ncard + (H.compl.botNeighborSet b).ncard =
      Nat.card A := fun b ↦ by
    have h := botNeighborSet_ncard_add_botBiCodegree H b; rwa [botBiCodegree_def] at h
  obtain ⟨a₀⟩ : Nonempty A := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨b₀⟩ : Nonempty B := (Nat.card_pos_iff.mp (by omega)).1
  have hdeg_inl : ∀ a : A, G.degree (.inl a) = (H.topNeighborSet a).ncard := fun a ↦ by
    have hns : G.neighborSet (.inl a) = Sum.inr '' H.topNeighborSet a := by
      ext (a' | b') <;> simp [G, H.mem_topNeighborSet]
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, hns, Set.ncard_image_of_injective _ Sum.inr_injective]
  have hdeg_inr : ∀ b : B, G.degree (.inr b) = (H.botNeighborSet b).ncard := fun b ↦ by
    have hns : G.neighborSet (.inr b) = Sum.inl '' H.botNeighborSet b := by
      ext (a' | b') <;> simp [G, H.mem_botNeighborSet]
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, hns, Set.ncard_image_of_injective _ Sum.inl_injective]
  have hdeg_bounds : ∀ x : A ⊕ B, 1 ≤ G.degree x ∧ G.degree x ≤ 2 := by
    rintro (a | b)
    · rw [hdeg_inl a]; have := hsumA a; have := htop a; have := hctop a; omega
    · rw [hdeg_inr b]; have := hsumB b; have := hbot b; have := hcbot b; omega
  have hcardB_le : Nat.card B ≤ 4 := by
    have := hsumA a₀; have := htop a₀; have := hctop a₀; omega
  have hcardA_le : Nat.card A ≤ 4 := by
    have := hsumB b₀; have := hbot b₀; have := hcbot b₀; omega
  have htot_le : Fintype.card (A ⊕ B) ≤ 7 := by
    rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    by_contra hgt
    have : Nonempty (A ⊕ B) := ⟨.inl a₀⟩
    obtain ⟨v, hv⟩ := hAcyc.exists_degree_le_one
    rcases v with a | b
    · rw [hdeg_inl a] at hv; have := hsumA a; have := hctop a; omega
    · rw [hdeg_inr b] at hv; have := hsumB b; have := hcbot b; omega
  by_cases hconn : G.Connected
  · obtain ⟨e⟩ := SimpleGraph.IsTree.nonempty_iso_pathGraph_of_degree_le_two
      ⟨hconn, hAcyc⟩ (fun x ↦ (hdeg_bounds x).2)
    let g : G ↪g pathGraph 7 := e.toEmbedding.trans (pathGraphEmbeddingOfLe htot_le)
    rcases connected_bool_coloring_eq_or_not hconn hisTop_adj
        (fun hadj ↦ pathGraph_even_ne_of_adj (g.map_rel_iff.mpr hadj)) with h | h
    · refine emb_of_parity_pathSeven g true fun x ↦ ?_
      change isTop x = (decide (Even (g x).1) == true); rw [h x]; simp
    · refine emb_of_parity_pathSeven g false fun x ↦ ?_
      change isTop x = (decide (Even (g x).1) == false); rw [h x]; simp
  · have hcomp_edge : ∀ K : G.ConnectedComponent,
        ∃ x y : A ⊕ B, x ∈ K.supp ∧ y ∈ K.supp ∧ G.Adj x y := fun K ↦ by
      obtain ⟨x, hx⟩ := K.nonempty_supp
      have hpos := (hdeg_bounds x).1
      rw [← G.card_neighborFinset_eq_degree] at hpos
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
      exact ⟨x, y, hx, (ConnectedComponent.mem_supp_iff K y).mpr
        ((ConnectedComponent.sound hadj.reachable).symm.trans
          ((ConnectedComponent.mem_supp_iff K x).mp hx)), hadj⟩
    have hno_cross : ∀ {K K' : G.ConnectedComponent}, K ≠ K' →
        ∀ {x y : A ⊕ B}, x ∈ K.supp → y ∈ K'.supp → x ≠ y ∧ ¬ G.Adj x y := by
      intro K K' hKK' x y hx hy
      refine ⟨fun h ↦ hKK' (ConnectedComponent.eq_of_common_vertex hx (h ▸ hy)), fun hadj ↦ ?_⟩
      exact hKK' (((ConnectedComponent.mem_supp_iff _ _).mp hx).symm.trans
        ((ConnectedComponent.sound hadj.reachable).trans
          ((ConnectedComponent.mem_supp_iff _ _).mp hy)))
    have hnot_all_reach : ∃ u v : A ⊕ B, ¬ G.Reachable u v := by
      by_contra hall; push Not at hall; have : Nonempty (A ⊕ B) := ⟨.inl a₀⟩; exact hconn ⟨hall⟩
    obtain ⟨u₀, v₀, huv₀⟩ := hnot_all_reach
    let K₁ := G.connectedComponentMk u₀; let K₂ := G.connectedComponentMk v₀
    have hK12 : K₁ ≠ K₂ := fun heq ↦ huv₀ (ConnectedComponent.exact heq)
    have htwo_comps : ∀ K : G.ConnectedComponent, K = K₁ ∨ K = K₂ := fun K ↦ by
      by_contra hnot; push Not at hnot; rcases hnot with ⟨hK1, hK2⟩
      obtain ⟨x₁, y₁, hx1, hy1, he1⟩ := hcomp_edge K₁
      obtain ⟨x₂, y₂, hx2, hy2, he2⟩ := hcomp_edge K₂
      obtain ⟨x₃, y₃, hx3, hy3, he3⟩ := hcomp_edge K
      have pair_sep : ∀ {C C' : G.ConnectedComponent} {x y x' y' : A ⊕ B}, C ≠ C' →
          x ∈ C.supp → y ∈ C.supp → x' ∈ C'.supp → y' ∈ C'.supp →
          ∀ u ∈ ({x, y} : Set (A ⊕ B)), ∀ v ∈ ({x', y'} : Set (A ⊕ B)), u ≠ v ∧ ¬ G.Adj u v := by
        rintro C C' x y x' y' hne hx hy hx' hy' u (rfl | rfl) v (rfl | rfl) <;>
          exact hno_cross hne ‹_› ‹_›
      exact not_three_indep_edges hCAcyc he1 he2 he3
        (pair_sep hK12 hx1 hy1 hx2 hy2) (pair_sep hK1.symm hx1 hy1 hx3 hy3)
        (pair_sep hK2.symm hx2 hy2 hx3 hy3)
    have hcomp_iso : ∀ K : G.ConnectedComponent,
        2 ≤ K.supp.ncard ∧ Nonempty (G.induce K.supp ≃g pathGraph K.supp.ncard) := fun K ↦ by
      obtain ⟨x, y, hx, hy, hadj⟩ := hcomp_edge K
      have hge2 : 2 ≤ K.supp.ncard :=
        (Set.ncard_pair hadj.ne) ▸ Set.ncard_le_ncard (by rintro z (rfl | rfl) <;> assumption)
      have htree : (G.induce K.supp).IsTree :=
        ⟨connected_induce_connectedComponent_supp K,
          hAcyc.comap (Embedding.induce (G := G) K.supp).toHom Subtype.val_injective⟩
      have hdegK : ∀ z : K.supp, (G.induce K.supp).degree z ≤ 2 := fun z ↦ by
        refine le_trans ?_ (hdeg_bounds z.1).2
        rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree,
          ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          Nat.card_coe_set_eq, Nat.card_coe_set_eq,
          ← Set.ncard_image_of_injective _ Subtype.val_injective]
        exact Set.ncard_le_ncard (by rintro _ ⟨w, hw, rfl⟩; exact hw)
      obtain ⟨e⟩ := SimpleGraph.IsTree.nonempty_iso_pathGraph_of_degree_le_two htree hdegK
      have hcard_eq : Fintype.card K.supp = K.supp.ncard := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      let isoFin : pathGraph (Fintype.card K.supp) ≃g pathGraph K.supp.ncard :=
        ⟨⟨Fin.cast hcard_eq, Fin.cast hcard_eq.symm, fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩,
         fun {a b} ↦ by
           change (pathGraph _).Adj (Fin.cast hcard_eq a) (Fin.cast hcard_eq b) ↔ _
           simp only [pathGraph_adj, Fin.val_cast]⟩
      exact ⟨hge2, ⟨e.trans isoFin⟩⟩
    suffices ∀ C₁ C₂ : G.ConnectedComponent, C₁ ≠ C₂ →
        (∀ K : G.ConnectedComponent, K = C₁ ∨ K = C₂) → C₂.supp.ncard ≤ C₁.supp.ncard →
        Nonempty (H.Embedding pathSevenBipartite) ∨
          Nonempty (H.Embedding pathSevenBipartite.swap) by
      by_cases hle : K₂.supp.ncard ≤ K₁.supp.ncard
      · exact this K₁ K₂ hK12 htwo_comps hle
      · exact this K₂ K₁ hK12.symm (fun K ↦ (htwo_comps K).symm) (Nat.le_of_not_le hle)
    intro C₁ C₂ hC12 hallC hleC
    have hunivC : C₁.supp ∪ C₂.supp = Set.univ := by
      ext x; simp only [Set.mem_union, ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
      exact hallC (G.connectedComponentMk x)
    have hdisjC : Disjoint C₁.supp C₂.supp :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hC12 (ConnectedComponent.eq_of_common_vertex hx₁ hx₂)
    obtain ⟨hk1_ge, ⟨e₁⟩⟩ := hcomp_iso C₁; obtain ⟨hk2_ge, ⟨e₂⟩⟩ := hcomp_iso C₂
    have hsum_k : C₁.supp.ncard + C₂.supp.ncard = Nat.card A + Nat.card B := by
      rw [← Set.ncard_union_eq hdisjC, hunivC, Set.ncard_univ, Nat.card_sum]
    have htot7 : Nat.card A + Nat.card B ≤ 7 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_sum]; exact htot_le
    rcases (by omega : (C₁.supp.ncard = 5 ∧ C₂.supp.ncard = 2) ∨
        (C₁.supp.ncard = 4 ∧ C₂.supp.ncard = 3) ∨
        (C₁.supp.ncard = 3 ∧ C₂.supp.ncard = 3) ∨
        (C₁.supp.ncard = 4 ∧ C₂.supp.ncard = 2)) with
        ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
    · exact False.elim (false_of_five_two_comps hCAcyc (hno_cross hC12) (hk1 ▸ e₁) (hk2 ▸ e₂))
    · have hcompC1 : ∀ {x y : A ⊕ B}, x ∈ C₁.supp → G.Adj x y → y ∈ C₁.supp := fun hx hadj ↦
        (ConnectedComponent.mem_supp_iff C₁ _).mpr
          ((ConnectedComponent.sound hadj.reachable).symm.trans
            ((ConnectedComponent.mem_supp_iff C₁ _).mp hx))
      rcases (by omega : (Nat.card A = 4 ∧ Nat.card B = 3) ∨
          (Nat.card A = 3 ∧ Nat.card B = 4)) with ⟨hA4, hB3⟩ | ⟨hA3, hB4⟩
      · exact False.elim (false_of_four_three_comps hcompC1 hsumA hsumB hctop hcbot hA4 hB3
          (hk1 ▸ e₁))
      · have hcompC1' : ∀ {x y : B ⊕ A}, x ∈ (Equiv.sumComm B A ⁻¹' C₁.supp) →
            H.swap.toSimpleGraph.Adj x y → y ∈ (Equiv.sumComm B A ⁻¹' C₁.supp) := fun hx hadj ↦
          hcompC1 hx ((swapToSimpleGraphIso H).map_rel_iff.mpr hadj)
        let isoS : H.swap.toSimpleGraph.induce (Equiv.sumComm B A ⁻¹' C₁.supp) ≃g
            G.induce C₁.supp :=
          ⟨⟨fun ⟨x, hx⟩ ↦ ⟨Equiv.sumComm B A x, hx⟩,
            fun ⟨x₀, hx₀⟩ ↦ ⟨(Equiv.sumComm B A).symm x₀, by
              change Equiv.sumComm B A ((Equiv.sumComm B A).symm x₀) ∈ C₁.supp; simpa using hx₀⟩,
            fun ⟨x, _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply _ x),
            fun ⟨x₀, _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply _ x₀)⟩,
           (swapToSimpleGraphIso H).map_rel_iff⟩
        exact False.elim (false_of_four_three_comps hcompC1'
          (fun b ↦ by simpa using hsumB b) (fun a ↦ by simpa using hsumA a)
          (fun b ↦ by simpa using hcbot b) (fun a ↦ by simpa using hctop a)
          hB4 hA3 (isoS.trans (hk1 ▸ e₁)))
    · rcases p3_ends_of_iso (hk1 ▸ e₁) with ⟨a, b₁, b₂, hb12, hb1C1, hb2C1, hA1⟩ |
          ⟨b, a₁, a₂, ha12, ha1C1, ha2C1, hB1⟩ <;>
        rcases p3_ends_of_iso (hk2 ▸ e₂) with ⟨a', b₁', b₂', hb12', hb1C2, hb2C2, hA2⟩ |
          ⟨b', a₁', a₂', ha12', ha1C2, ha2C2, hB2⟩
      · have hsubA : (Set.univ : Set A) ⊆ {a, a'} := fun u _ ↦
          (Set.mem_union (.inl u) C₁.supp C₂.supp).mp (hunivC ▸ Set.mem_univ _) |>.elim
            (fun h1 ↦ Or.inl (hA1 u h1)) (fun h2 ↦ Or.inr (hA2 u h2))
        have hle2 : Nat.card A ≤ 2 := (Set.ncard_univ A ▸ Set.ncard_le_ncard hsubA).trans
          ((Set.ncard_insert_le a {a'}).trans_eq (by simp))
        omega
      · exact False.elim (not_four_cycle_of_isAcyclic (H := H.compl) hCAcyc ha12' hb12
          (hno_cross hC12.symm ha1C2 hb1C1).2 (hno_cross hC12.symm ha1C2 hb2C1).2
          (hno_cross hC12.symm ha2C2 hb1C1).2 (hno_cross hC12.symm ha2C2 hb2C1).2)
      · exact False.elim (not_four_cycle_of_isAcyclic (H := H.compl) hCAcyc ha12 hb12'
          (hno_cross hC12 ha1C1 hb1C2).2 (hno_cross hC12 ha1C1 hb2C2).2
          (hno_cross hC12 ha2C1 hb1C2).2 (hno_cross hC12 ha2C1 hb2C2).2)
      · have hsubB : (Set.univ : Set B) ⊆ {b, b'} := fun v _ ↦
          (Set.mem_union (.inr v) C₁.supp C₂.supp).mp (hunivC ▸ Set.mem_univ _) |>.elim
            (fun h1 ↦ Or.inl (hB1 v h1)) (fun h2 ↦ Or.inr (hB2 v h2))
        have hle2 : Nat.card B ≤ 2 := (Set.ncard_univ B ▸ Set.ncard_le_ncard hsubB).trans
          ((Set.ncard_insert_le b {b'}).trans_eq (by simp))
        omega
    · exact emb_pathSeven_of_four_two (connected_induce_connectedComponent_supp C₁) hunivC
        (fun hx hy ↦ (hno_cross hC12 hx hy).2) (hk1 ▸ e₁) (hk2 ▸ e₂)

/-- **Forest and co-forest characterization (bipartitioned version).** A finite bipartite graph
`H = (A, B, E)` is simultaneously a forest and the bipartite complement of a forest if and only if
`H` embeds as a part-preserving (up to optional part swap) induced subgraph into $P_7$,
$S_{1,2,3}$, or $F_{t,p}$ for some $t, p \in \mathbb{N}$. -/
theorem lem_three_graphs_bipartite {A B : Type*} [Finite A] [Finite B]
    (H : BipartiteGraph A B) :
    H.toSimpleGraph.IsAcyclic ∧ H.compl.toSimpleGraph.IsAcyclic ↔
      Nonempty (H.Embedding pathSevenBipartite) ∨ Nonempty (H.Embedding pathSevenBipartite.swap) ∨
        Nonempty (H.Embedding skewStarBipartite) ∨
        Nonempty (H.Embedding skewStarBipartite.swap) ∨
        ∃ t p : ℕ, Nonempty (H.Embedding (ftpBipartite t p)) ∨
          Nonempty (H.Embedding (ftpBipartite t p).swap) := by
  change (H.toSimpleGraph.IsAcyclic ∧ H.compl.toSimpleGraph.IsAcyclic) ↔ ThreeGraphEmb H
  refine ⟨fun ⟨hAcyc, hCAcyc⟩ ↦ ?_, isAcyclic_and_compl_of_threeGraphEmb⟩
  by_cases hA : Nat.card A ≤ 2
  · obtain ⟨t, p, hf⟩ := emb_ftp_of_card_top_le_two H hAcyc hCAcyc hA
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, p, Or.inl hf⟩)))
  by_cases hB : Nat.card B ≤ 2
  · have hswapC : H.swap.compl.toSimpleGraph.IsAcyclic := by
      rw [← BipartiteGraph.swap_compl]; exact isAcyclic_swap_of_isAcyclic hCAcyc
    obtain ⟨t, p, hf⟩ := emb_ftp_of_card_top_le_two H.swap (isAcyclic_swap_of_isAcyclic hAcyc)
      hswapC hB
    exact threeGraphEmb_of_swap (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, p, Or.inl hf⟩))))
  have hcardA : 3 ≤ Nat.card A := by omega
  have hcardB : 3 ≤ Nat.card B := by omega
  by_cases htop3 : ∃ a : A, 3 ≤ (H.topNeighborSet a).ncard
  · obtain ⟨a, ha⟩ := htop3
    exact Or.inr (Or.inr (Or.inl (emb_skewStar_of_top_deg_ge_three H hAcyc hCAcyc hcardA ha)))
  by_cases hbot3 : ∃ b : B, 3 ≤ (H.botNeighborSet b).ncard
  · obtain ⟨b, hb⟩ := hbot3
    have hswapC : H.swap.compl.toSimpleGraph.IsAcyclic := by
      rw [← BipartiteGraph.swap_compl]; exact isAcyclic_swap_of_isAcyclic hCAcyc
    exact threeGraphEmb_of_swap (Or.inr (Or.inr (Or.inl
      (emb_skewStar_of_top_deg_ge_three H.swap (isAcyclic_swap_of_isAcyclic hAcyc)
        hswapC hcardB hb))))
  by_cases hctop3 : ∃ a : A, 3 ≤ (H.compl.topNeighborSet a).ncard
  · obtain ⟨a, ha⟩ := hctop3
    have hCC : H.compl.compl.toSimpleGraph.IsAcyclic := by
      rw [BipartiteGraph.compl_compl]; exact hAcyc
    exact threeGraphEmb_of_compl (Or.inr (Or.inr (Or.inl
      (emb_skewStar_of_top_deg_ge_three H.compl hCAcyc hCC hcardA ha))))
  by_cases hcbot3 : ∃ b : B, 3 ≤ (H.compl.botNeighborSet b).ncard
  · obtain ⟨b, hb⟩ := hcbot3
    have hCS : H.compl.swap.toSimpleGraph.IsAcyclic := isAcyclic_swap_of_isAcyclic hCAcyc
    have hCSC : H.compl.swap.compl.toSimpleGraph.IsAcyclic := by
      rw [← BipartiteGraph.swap_compl, BipartiteGraph.compl_compl]
      exact isAcyclic_swap_of_isAcyclic hAcyc
    exact threeGraphEmb_of_compl (threeGraphEmb_of_swap (Or.inr (Or.inr (Or.inl
      (emb_skewStar_of_top_deg_ge_three H.compl.swap hCS hCSC hcardB hb)))))
  push Not at htop3 hbot3 hctop3 hcbot3
  rcases emb_pathSeven_of_max_deg_le_two H hAcyc hCAcyc hcardA hcardB
      (fun a ↦ Nat.le_of_lt_succ (htop3 a)) (fun b ↦ Nat.le_of_lt_succ (hbot3 b))
      (fun a ↦ Nat.le_of_lt_succ (hctop3 a)) (fun b ↦ Nat.le_of_lt_succ (hcbot3 b)) with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

private noncomputable def betweenPartsToSimpleGraphIso {W : Type*} {H : SimpleGraph W}
    {A B : Set W} (hbip : H.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ) :
    (BipartiteGraph.betweenParts H A B).toSimpleGraph ≃g H where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun w := by
    classical
    exact if hw : w ∈ A then .inl ⟨w, hw⟩
      else .inr ⟨w, (Set.mem_union w A B |>.mp (huniv ▸ Set.mem_univ w)).resolve_left hw⟩
  left_inv x := by
    classical rcases x with ⟨w, hw⟩ | ⟨w, hw⟩
    · simp [hw]
    · have hnot : w ∉ A := fun hA ↦ Set.disjoint_left.mp hbip.disjoint hA hw
      simp [hnot]
  right_inv w := by classical by_cases hw : w ∈ A <;> simp [hw]
  map_rel_iff' {x y} := by
    rcases x with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases y with ⟨v, hv⟩ | ⟨v, hv⟩
    · simp only [Equiv.coe_fn_mk, Sum.elim_inl, BipartiteGraph.toSimpleGraph_adj_inl_inl, iff_false]
      intro hadj; rcases hbip.mem_of_adj hadj with ⟨_, hvB⟩ | ⟨huB, _⟩
      exacts [Set.disjoint_left.mp hbip.disjoint hv hvB,
        Set.disjoint_left.mp hbip.disjoint hu huB]
    · simp
    · simp [SimpleGraph.adj_comm]
    · simp only [Equiv.coe_fn_mk, Sum.elim_inr, BipartiteGraph.toSimpleGraph_adj_inr_inr, iff_false]
      intro hadj; rcases hbip.mem_of_adj hadj with ⟨huA, _⟩ | ⟨_, hvA⟩
      exacts [Set.disjoint_left.mp hbip.disjoint huA hu,
        Set.disjoint_left.mp hbip.disjoint hvA hv]

private lemma isAcyclic_and_exists_bipartiteCompl_of_emb {W A₀ B₀ : Type*}
    {H : SimpleGraph W} {K₀ : BipartiteGraph A₀ B₀} (g : H ↪g K₀.toSimpleGraph)
    (hK₀ : K₀.toSimpleGraph.IsAcyclic) (hCK₀ : K₀.compl.toSimpleGraph.IsAcyclic) :
    H.IsAcyclic ∧ ∃ A B : Set W, H.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
      (BipartiteGraph.betweenParts H A B).compl.toSimpleGraph.IsAcyclic := by
  classical
  refine ⟨hK₀.comap g.toHom g.injective, ?_⟩
  let A : Set W := g ⁻¹' Set.range Sum.inl; let B : Set W := g ⁻¹' Set.range Sum.inr
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun w ⟨a, ha⟩ ⟨b, hb⟩ ↦
    Sum.inl_ne_inr (ha.trans hb.symm)
  have huniv : A ∪ B = Set.univ := by
    ext w; simp only [Set.mem_union, Set.mem_preimage, Set.mem_range, Set.mem_univ, iff_true, A, B]
    rcases g w with a | b; exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨b, rfl⟩]
  have hbip : H.IsBipartiteWith A B :=
    { disjoint := hdisj
      mem_of_adj := fun {u v} hadj ↦ by
        have hgadj := g.map_rel_iff.mpr hadj
        rcases hgu : g u with a | b <;> rcases hgv : g v with a' | b'
        · rw [hgu, hgv] at hgadj; exact False.elim (K₀.toSimpleGraph_adj_inl_inl _ _ hgadj)
        · exact Or.inl ⟨⟨a, hgu.symm⟩, ⟨b', hgv.symm⟩⟩
        · exact Or.inr ⟨⟨b, hgu.symm⟩, ⟨a', hgv.symm⟩⟩
        · rw [hgu, hgv] at hgadj; exact False.elim (K₀.toSimpleGraph_adj_inr_inr _ _ hgadj) }
  refine ⟨A, B, hbip, huniv, ?_⟩
  let topFn : A → A₀ := fun u ↦ Classical.choose u.2
  let botFn : B → B₀ := fun v ↦ Classical.choose v.2
  have htop_eq : ∀ u : A, Sum.inl (topFn u) = g u.1 := fun u ↦ Classical.choose_spec u.2
  have hbot_eq : ∀ v : B, Sum.inr (botFn v) = g v.1 := fun v ↦ Classical.choose_spec v.2
  let embBP : (BipartiteGraph.betweenParts H A B).Embedding K₀ :=
    { topEmbedding := ⟨topFn, fun u₁ u₂ h ↦ Subtype.ext (g.injective
        ((htop_eq u₁).symm.trans ((congrArg Sum.inl h).trans (htop_eq u₂))))⟩
      botEmbedding := ⟨botFn, fun v₁ v₂ h ↦ Subtype.ext (g.injective
        ((hbot_eq v₁).symm.trans ((congrArg Sum.inr h).trans (hbot_eq v₂))))⟩
      map_rel_iff' := fun {u v} ↦ by
        change K₀.Adj (topFn u) (botFn v) ↔ (BipartiteGraph.betweenParts H A B).Adj u v
        rw [← K₀.toSimpleGraph_adj_inl_inr, htop_eq u, hbot_eq v, g.map_rel_iff]; rfl }
  exact isAcyclic_of_emb embBP.compl hCK₀

/-- **Forest and co-forest characterization (uncolored version).** A finite simple graph `H` is
simultaneously a forest and admits a bipartition whose bipartite complement is a forest if and only
if `H` is an induced subgraph of $P_7$, $S_{1,2,3}$, or $F_{t,p}$ for some $t, p \in \mathbb{N}$. -/
theorem lem_three_graphs {W : Type*} [Finite W] (H : SimpleGraph W) :
    H.IsAcyclic ∧ (∃ A B : Set W, H.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
      (BipartiteGraph.betweenParts H A B).compl.toSimpleGraph.IsAcyclic) ↔
    H ⊴ pathGraph 7 ∨ H ⊴ subdividedThreeStar 1 2 3 ∨ ∃ t p : ℕ, H ⊴ ftpGraph t p := by
  refine ⟨fun ⟨hAcyc, A, B, hbip, huniv, hCAcyc⟩ ↦ ?_, ?_⟩
  · let isoBP := betweenPartsToSimpleGraphIso hbip huniv
    have hKAcyc : (BipartiteGraph.betweenParts H A B).toSimpleGraph.IsAcyclic :=
      hAcyc.comap isoBP.toHom isoBP.injective
    rcases (lem_three_graphs_bipartite (BipartiteGraph.betweenParts H A B)).mp
        ⟨hKAcyc, hCAcyc⟩ with h | h | h | h | ⟨t, p, h | h⟩
    · obtain ⟨f⟩ := h; exact Or.inl ⟨isoBP.symm.toEmbedding.trans
        (f.toSimpleGraph.trans pathSevenBipartiteToPathGraphIso.toEmbedding)⟩
    · obtain ⟨f⟩ := h; exact Or.inl ⟨isoBP.symm.toEmbedding.trans (f.toSimpleGraph.trans
        ((swapToSimpleGraphIso pathSevenBipartite).toEmbedding.trans
          pathSevenBipartiteToPathGraphIso.toEmbedding))⟩
    · obtain ⟨f⟩ := h; exact Or.inr (Or.inl ⟨isoBP.symm.toEmbedding.trans (f.toSimpleGraph.trans
        skewStarBipartiteToSubdividedThreeStarIso.toEmbedding)⟩)
    · obtain ⟨f⟩ := h; exact Or.inr (Or.inl ⟨isoBP.symm.toEmbedding.trans (f.toSimpleGraph.trans
        ((swapToSimpleGraphIso skewStarBipartite).toEmbedding.trans
          skewStarBipartiteToSubdividedThreeStarIso.toEmbedding))⟩)
    · obtain ⟨f⟩ := h; refine Or.inr (Or.inr ⟨t, p, ?_⟩); rw [ftpGraph_def]
      exact ⟨isoBP.symm.toEmbedding.trans f.toSimpleGraph⟩
    · obtain ⟨f⟩ := h; refine Or.inr (Or.inr ⟨t, p, ?_⟩); rw [ftpGraph_def]
      exact ⟨isoBP.symm.toEmbedding.trans (f.toSimpleGraph.trans
        (swapToSimpleGraphIso (ftpBipartite t p)).toEmbedding)⟩
  · rintro (h | h | ⟨t, p, h⟩)
    · obtain ⟨g⟩ := h; exact isAcyclic_and_exists_bipartiteCompl_of_emb
        (g.trans pathSevenBipartiteToPathGraphIso.symm.toEmbedding)
        isAcyclic_pathSevenBipartite isAcyclic_compl_pathSevenBipartite
    · obtain ⟨g⟩ := h; exact isAcyclic_and_exists_bipartiteCompl_of_emb
        (g.trans skewStarBipartiteToSubdividedThreeStarIso.symm.toEmbedding)
        isAcyclic_skewStarBipartite isAcyclic_compl_skewStarBipartite
    · obtain ⟨g⟩ := h; rw [ftpGraph_def] at g
      exact isAcyclic_and_exists_bipartiteCompl_of_emb g
        (by rw [← ftpGraph_def]; exact isAcyclic_ftpGraph t p)
        (isAcyclic_compl_ftpBipartite t p)

end ThreeGraphsCharacterization

/-! ### 3. Locally Bounded Coverings and Bipartite Complement Closure -/

section LocallyBoundedAndBipartiteCompl

/-- Locally bounded covering theorem for implicit representations on arbitrary finite nonempty
vertex types: if `Y` is isomorphism-closed and admits an implicit representation, and every finite
nonempty graph in `X` admits a locally `c`-bounded covering by finitely many graphs in `Y`, then
`X` admits an implicit representation. -/
theorem thm_local {X Y : GraphClass} (hY : IsGraphClass Y)
    (hY_imp : AdmitsImplicitRepresentation Y) (c : ℕ)
    (hcov : ∀ ⦃V : Type⦄ [Finite V] [Nonempty V] (G : SimpleGraph V), X G →
      ∃ (ι : Type) (_ : Finite ι) (V_i : ι → Set V) (H_i : ∀ i, SimpleGraph (V_i i)),
        IsLocallyBoundedCovering G V_i H_i c ∧ ∀ i, Y (H_i i)) :
    AdmitsImplicitRepresentation X :=
  admitsImplicitRepresentation_of_locallyBoundedCovering hY hY_imp c fun n hn G hXG ↦
    @hcov (Fin n) inferInstance ⟨⟨0, hn⟩⟩ G hXG

/-- `Fin n`-specialized formulation of `thm_local`. -/
theorem thm_local_fin {X Y : GraphClass} (hY : IsGraphClass Y)
    (hY_imp : AdmitsImplicitRepresentation Y) (c : ℕ)
    (hcov : ∀ n : ℕ, 1 ≤ n → ∀ G : SimpleGraph (Fin n), X G →
      ∃ (ι : Type) (_ : Finite ι) (V_i : ι → Set (Fin n)) (H_i : ∀ i, SimpleGraph (V_i i)),
        IsLocallyBoundedCovering G V_i H_i c ∧ ∀ i, Y (H_i i)) :
    AdmitsImplicitRepresentation X :=
  admitsImplicitRepresentation_of_locallyBoundedCovering hY hY_imp c hcov

/-- The graph class of bipartite graphs admitting a vertex bipartition `(A, B)` whose bipartite
complement `(BipartiteGraph.betweenParts G A B).compl.toSimpleGraph` belongs to `Z`. -/
def bipartiteComplClass (Z : GraphClass) : GraphClass :=
  fun ⦃V⦄ G ↦ ∃ A B : Set V, G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
    Z (BipartiteGraph.betweenParts G A B).compl.toSimpleGraph

theorem bipartiteComplClass_def (Z : GraphClass) :
    bipartiteComplClass Z = fun ⦃V⦄ G ↦ ∃ A B : Set V,
      G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
        Z (BipartiteGraph.betweenParts G A B).compl.toSimpleGraph := by rfl

@[simp, grind =]
theorem bipartiteComplClass_apply (Z : GraphClass) {V : Type} (G : SimpleGraph V) :
    bipartiteComplClass Z G ↔ ∃ A B : Set V, G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
      Z (BipartiteGraph.betweenParts G A B).compl.toSimpleGraph := by rfl

theorem isGraphClass_bipartiteComplClass {Z : GraphClass} (hZ : IsGraphClass Z) :
    IsGraphClass (bipartiteComplClass Z) := by
  rw [isGraphClass_def]
  rintro V W G H e ⟨A, B, hbip, huniv, hZG⟩
  refine ⟨e.symm ⁻¹' A, e.symm ⁻¹' B,
    ⟨hbip.disjoint.preimage e.symm,
      fun {_ _} hadj ↦ hbip.mem_of_adj (e.symm.map_rel_iff.mpr hadj)⟩,
    by rw [← Set.preimage_union, huniv, Set.preimage_univ], ?_⟩
  let isoBP : (BipartiteGraph.betweenParts G A B).Iso
      (BipartiteGraph.betweenParts H (e.symm ⁻¹' A) (e.symm ⁻¹' B)) :=
    { topEquiv :=
        { toFun := fun a ↦ ⟨e a.1, by simp [a.2]⟩
          invFun := fun a ↦ ⟨e.symm a.1, a.2⟩
          left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
          right_inv := fun a ↦ Subtype.ext (e.apply_symm_apply a.1) }
      botEquiv :=
        { toFun := fun b ↦ ⟨e b.1, by simp [b.2]⟩
          invFun := fun b ↦ ⟨e.symm b.1, b.2⟩
          left_inv := fun b ↦ Subtype.ext (e.symm_apply_apply b.1)
          right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1) }
      map_rel_iff' := e.map_rel_iff }
  exact hZ.of_iso isoBP.compl.toSimpleGraph hZG

theorem isHereditaryGraphClass_bipartiteComplClass {Z : GraphClass}
    (hZ : IsHereditaryGraphClass Z) :
    IsHereditaryGraphClass (bipartiteComplClass Z) := by
  rw [isHereditaryGraphClass_def]
  refine ⟨isGraphClass_bipartiteComplClass hZ.isGraphClass,
    fun V G s ⟨A, B, hbip, huniv, hZG⟩ ↦ ?_⟩
  let A' : Set s := Subtype.val ⁻¹' A; let B' : Set s := Subtype.val ⁻¹' B
  refine ⟨A', B',
    ⟨hbip.disjoint.preimage Subtype.val, fun {_ _} hadj ↦ hbip.mem_of_adj hadj⟩,
    by rw [← Set.preimage_union, huniv, Set.preimage_univ], ?_⟩
  let embBP : (BipartiteGraph.betweenParts (G.induce s) A' B').Embedding
      (BipartiteGraph.betweenParts G A B) :=
    { topEmbedding := ⟨fun a ↦ ⟨a.1.1, a.2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
      botEmbedding := ⟨fun b ↦ ⟨b.1.1, b.2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
      map_rel_iff' := Iff.rfl }
  exact hZ.of_embedding embBP.compl.toSimpleGraph hZG

/-- If an isomorphism-closed graph class `Z` admits an implicit representation, then so does
`bipartiteComplClass Z` (adding $1$ bit per vertex to record part membership). -/
theorem admitsImplicitRepresentation_bipartiteComplClass {Z : GraphClass}
    (hZ : IsGraphClass Z) (hZ_imp : AdmitsImplicitRepresentation Z) :
    AdmitsImplicitRepresentation (bipartiteComplClass Z) := by
  classical
  rw [admitsImplicitRepresentation_def] at hZ_imp ⊢
  obtain ⟨C, hC⟩ := hZ_imp
  refine ⟨C + 1, fun n hn ↦ ?_⟩
  obtain ⟨b, dec, hb, hG⟩ := hC n hn
  let dec' : (Fin (b + 1) → Bool) → (Fin (b + 1) → Bool) → Bool := fun x y ↦
    if x 0 == y 0 then false else !dec (fun i ↦ x i.succ) (fun i ↦ y i.succ)
  have hb' : b + 1 ≤ (C + 1) * (Nat.log 2 n + 1) :=
    (Nat.add_le_add hb (Nat.le_add_left 1 _)).trans_eq (Nat.succ_mul C _).symm
  refine ⟨b + 1, dec', hb', fun G ⟨A, B, hbip, huniv, hZG⟩ ↦ ?_⟩
  let e := (betweenPartsToSimpleGraphIso hbip huniv).toEquiv
  let K : SimpleGraph (Fin n) :=
    (BipartiteGraph.betweenParts G A B).compl.toSimpleGraph.comap e.symm
  have hZK : Z K :=
    hZ.of_iso (Iso.comap e.symm (BipartiteGraph.betweenParts G A B).compl.toSimpleGraph).symm hZG
  obtain ⟨labK, hlabK⟩ := hG K hZK
  let lab : Fin n → Fin (b + 1) → Bool := fun v ↦ Fin.cons (decide (v ∈ A)) (labK v)
  refine ⟨lab, fun u v huv ↦ ?_⟩
  have htail : ∀ w : Fin n, (fun i : Fin b ↦ lab w i.succ) = labK w := fun w ↦ by
    ext i; simp [lab]
  dsimp only [dec']; simp only [lab, Fin.cons_zero, htail]
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
  · have hnot : ¬ G.Adj u v := fun hadj ↦ by
      rcases hbip.mem_of_adj hadj with ⟨_, hvB⟩ | ⟨huB, _⟩
      exacts [Set.disjoint_left.mp hbip.disjoint hvA hvB,
        Set.disjoint_left.mp hbip.disjoint huA huB]
    simp [huA, hvA, hnot]
  · have hvB : v ∈ B := (Set.mem_union v A B |>.mp (huniv ▸ Set.mem_univ v)).resolve_left hvA
    have hK : K.Adj u v ↔ ¬ G.Adj u v := by simp [K, e, betweenPartsToSimpleGraphIso, huA, hvA]
    have hiff : G.Adj u v ↔ dec (labK u) (labK v) = false := by
      rw [← Bool.not_eq_true, ← hlabK u v huv, hK, Classical.not_not]
    simp [huA, hvA, hiff]
  · have huB : u ∈ B := (Set.mem_union u A B |>.mp (huniv ▸ Set.mem_univ u)).resolve_left huA
    have hK : K.Adj u v ↔ ¬ G.Adj u v := by
      simp [K, e, betweenPartsToSimpleGraphIso, huA, hvA, G.adj_comm]
    have hiff : G.Adj u v ↔ dec (labK u) (labK v) = false := by
      rw [← Bool.not_eq_true, ← hlabK u v huv, hK, Classical.not_not]
    simp [huA, hvA, hiff]
  · have hnot : ¬ G.Adj u v := fun hadj ↦ by
      rcases hbip.mem_of_adj hadj with ⟨huA', _⟩ | ⟨_, hvA'⟩
      exacts [huA huA', hvA hvA']
    simp [huA, hvA, hnot]

end LocallyBoundedAndBipartiteCompl

end Papers.arxiv_2303_04453
