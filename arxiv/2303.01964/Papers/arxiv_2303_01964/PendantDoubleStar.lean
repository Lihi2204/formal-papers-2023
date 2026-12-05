module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, "On the maximum
   number of connected induced subgraphs of a graph", arXiv:2303.01964 (v1),
   https://arxiv.org/abs/2303.01964v1. Original paper copyright (c) 2023 Audace A. V. Dossou-Olory,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2303_01964.PendantFamilies

import Mathlib.Tactic.Ring

/-!
# Double-Star Decomposition and Pendant-Vertex Maximization at $b = n - 2$

This module analyzes connected graphs of order $n \ge 4$ with $n - 2$ pendant vertices via
double-star decompositions, proves that `subdividedStarGraph n` ($J_{n, n - 2}$) uniquely maximizes
$\eta(G)$ over connected graphs of order $n$ with $n - 2$ pendant vertices, establishes that every
such connected graph possesses a non-pendant bridge, and provides a concrete non-degenerate
realization on `Fin 6` (`doubleStarTwoTwoGraph`).

## Main declarations

- **Pendant-vertex maximization and non-pendant bridge existence at $b = n - 2$**:
  `connectedInducedSubgraphCount_lt_subdividedStarGraph_of_pendantVertexCount`,
  `exists_nonPendantBridge_of_pendantVertexCount_eq_sub_two`.
- **Concrete non-degenerate realization on `Fin 6`**:
  `doubleStarTwoTwoGraph`, `doubleStarTwoTwoGraph_def`,
  `doubleStarTwoTwoGraph_adj`, `instDecidableRelDoubleStarTwoTwoGraphAdj`,
  `connected_doubleStarTwoTwoGraph`, `pendantVertexCount_doubleStarTwoTwoGraph`,
  `not_nonempty_iso_doubleStarTwoTwoGraph_subdividedStarGraph`,
  `connectedInducedSubgraphCount_doubleStarTwoTwoGraph`,
  `connectedInducedSubgraphCount_subdividedStarGraph_six`,
  `connectedInducedSubgraphCount_doubleStarTwoTwoGraph_lt_subdividedStarGraph`.

## Source correspondence

- `arXiv:2303.01964v1`:
  - Section 2, lines 306 and 317–318: unique maximization of $\eta(G)$ over connected graphs of
    order $n \ge 4$ with $b = n - 2$ pendant vertices by $J_{n, n - 2}$
    (`connectedInducedSubgraphCount_lt_subdividedStarGraph_of_pendantVertexCount`), and presence of
    the non-pendant central bridge explaining why no connected graph of order $n \ge 4$ has
    $n - 2$ bridges (`exists_nonPendantBridge_of_pendantVertexCount_eq_sub_two`).

## Formalization Notes

See `README.md#formalization-notes` regarding $b = n - 2$ bridges vs. pendant vertices.
-/

public section

namespace Papers.arxiv_2303_01964

open SimpleGraph

/-! ### Double-star graphs and pendant maximization at $b = n - 2$ -/

section DoubleStarMaximization

/-- Double-star graph on `V` formed by two adjacent core vertices `c₁ ≠ c₂` together with disjoint
leaf sets `P₁` (adjacent to `c₁`) and `P₂` (adjacent to `c₂`) partitioning `{c₁, c₂}ᶜ`. -/
private def doubleStarBy {V : Type*} (c₁ c₂ : V) (P₁ P₂ : Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧
    ((u = c₁ ∧ v = c₂) ∨ (u = c₂ ∧ v = c₁) ∨
      (u = c₁ ∧ v ∈ P₁) ∨ (v = c₁ ∧ u ∈ P₁) ∨
      (u = c₂ ∧ v ∈ P₂) ∨ (v = c₂ ∧ u ∈ P₂))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with h1 | h2 | h3 | h4 | h5 | h6
    · exact .inr (.inl ⟨h1.2, h1.1⟩)
    · exact .inl ⟨h2.2, h2.1⟩
    · exact .inr (.inr (.inr (.inl h3)))
    · exact .inr (.inr (.inl h4))
    · exact .inr (.inr (.inr (.inr (.inr h5))))
    · exact .inr (.inr (.inr (.inr (.inl h6))))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] private lemma doubleStarBy_adj {V : Type*} {c₁ c₂ : V} {P₁ P₂ : Set V} {u v : V} :
    (doubleStarBy c₁ c₂ P₁ P₂).Adj u v ↔ u ≠ v ∧
      ((u = c₁ ∧ v = c₂) ∨ (u = c₂ ∧ v = c₁) ∨
        (u = c₁ ∧ v ∈ P₁) ∨ (v = c₁ ∧ u ∈ P₁) ∨
        (u = c₂ ∧ v ∈ P₂) ∨ (v = c₂ ∧ u ∈ P₂)) := .rfl

private lemma connectedInducedSubgraphCount_doubleStarBy
    {V : Type*} [Finite V] {c₁ c₂ : V} {P₁ P₂ : Set V}
    [Fintype P₁] [Fintype P₂]
    (hne : c₁ ≠ c₂) (hc₁P₁ : c₁ ∉ P₁) (hc₁P₂ : c₁ ∉ P₂) (hc₂P₁ : c₂ ∉ P₁) (hc₂P₂ : c₂ ∉ P₂)
    (hdisj : Disjoint P₁ P₂)
    (hcov : ∀ v : V, v = c₁ ∨ v = c₂ ∨ v ∈ P₁ ∨ v ∈ P₂) :
    connectedInducedSubgraphCount (doubleStarBy c₁ c₂ P₁ P₂) =
      (Fintype.card P₁ + Fintype.card P₂) + 2 ^ Fintype.card P₁ + 2 ^ Fintype.card P₂ +
        2 ^ (Fintype.card P₁ + Fintype.card P₂) := by
  have := Fintype.ofFinite V
  let H := doubleStarBy c₁ c₂ P₁ P₂
  -- Delete `c₁`: remaining vertices partition into `{c₂} ∪ P₂` (a star centered at `c₂`) and `P₁`
  -- (isolated vertices), with no crossing edges!
  rw [connectedInducedSubgraphCount_eq_induce_compl_singleton_add H c₁]
  let W := ({c₁}ᶜ : Set V)
  let HW := H.induce W
  let A : Set W := {w : W | w.1 ∈ P₁}
  have hno : ∀ a ∈ A, ∀ b ∉ A, ¬ HW.Adj a b := by
    intro a ha b hb hadj
    have ha_ne1 : a.1 ≠ c₁ := a.2
    have hb_ne1 : b.1 ≠ c₁ := b.2
    have haP₁ : a.1 ∈ P₁ := ha
    have hb_notP₁ : b.1 ∉ P₁ := hb
    have ha_ne2 : a.1 ≠ c₂ := fun h ↦ hc₂P₁ (h ▸ haP₁)
    have ha_notP₂ : a.1 ∉ P₂ := Set.disjoint_left.mp hdisj haP₁
    rw [induce_adj, doubleStarBy_adj] at hadj
    rcases hadj.2 with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, h2⟩
    · exact ha_ne1 h1
    · exact hb_ne1 h1
    · exact ha_ne1 h1
    · exact hb_ne1 h1
    · exact ha_ne2 h2
    · exact ha_notP₂ h2
  have hA_bot : HW.induce A = ⊥ := by
    ext ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
    have ha₁P₁ : a₁.1 ∈ P₁ := ha₁
    have ha₁_ne1 : a₁.1 ≠ c₁ := a₁.2
    have ha₂_ne1 : a₂.1 ≠ c₁ := a₂.2
    have ha₁_ne2 : a₁.1 ≠ c₂ := fun h ↦ hc₂P₁ (h ▸ ha₁P₁)
    have ha₂_ne2 : a₂.1 ≠ c₂ := fun h ↦ hc₂P₁ (h ▸ ha₂)
    rw [induce_adj, induce_adj, doubleStarBy_adj, bot_adj]
    refine ⟨?_, False.elim⟩
    rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
    · exact ha₁_ne1 h
    · exact ha₁_ne2 h
    · exact ha₁_ne1 h
    · exact ha₂_ne1 h
    · exact ha₁_ne2 h
    · exact ha₂_ne2 h
  let r₂ : (Aᶜ : Set W) := ⟨⟨c₂, hne.symm⟩, hc₂P₁⟩
  have hAc_star : HW.induce (Aᶜ : Set W) = starGraph r₂ := by
    ext ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
    have hb₁_mem : b₁.1 = c₂ ∨ b₁.1 ∈ P₂ := by
      rcases hcov b₁.1 with h | h | h | h
      · exact (b₁.2 h).elim
      · exact .inl h
      · exact (hb₁ h).elim
      · exact .inr h
    have hb₂_mem : b₂.1 = c₂ ∨ b₂.1 ∈ P₂ := by
      rcases hcov b₂.1 with h | h | h | h
      · exact (b₂.2 h).elim
      · exact .inl h
      · exact (hb₂ h).elim
      · exact .inr h
    rw [induce_adj, induce_adj, doubleStarBy_adj, starGraph_adj]
    refine ⟨fun hadj ↦ ⟨fun heq ↦ hadj.1 (congrArg Subtype.val (Subtype.mk.inj heq)), ?_⟩,
      fun ⟨hne_b, hor⟩ ↦ ⟨fun heq ↦ hne_b (Subtype.ext (Subtype.ext heq)), ?_⟩⟩
    · rcases hadj.2 with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩
      · exact (b₁.2 h1).elim
      · exact (b₂.2 h1).elim
      · exact (b₁.2 h1).elim
      · exact (b₂.2 h1).elim
      · exact .inl (Subtype.ext (Subtype.ext h2))
      · exact .inr (Subtype.ext (Subtype.ext h2))
    · rcases hor with h1 | h2
      · have hb₁2 : b₁.1 = c₂ := congrArg (fun x : (Aᶜ : Set W) ↦ x.1.1) h1
        have hb₂P₂ : b₂.1 ∈ P₂ := hb₂_mem.resolve_left fun h ↦
          hne_b (Subtype.ext (Subtype.ext (hb₁2.trans h.symm)))
        exact .inr (.inr (.inr (.inr (.inl ⟨hb₁2, hb₂P₂⟩))))
      · have hb₂2 : b₂.1 = c₂ := congrArg (fun x : (Aᶜ : Set W) ↦ x.1.1) h2
        have hb₁P₂ : b₁.1 ∈ P₂ := hb₁_mem.resolve_left fun h ↦
          hne_b (Subtype.ext (Subtype.ext (h.trans hb₂2.symm)))
        exact .inr (.inr (.inr (.inr (.inr ⟨hb₂2, hb₁P₂⟩))))
  have hcardA : Nat.card A = Fintype.card P₁ := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr ?_
    exact
      { toFun := fun a ↦ ⟨a.1.1, a.2⟩
        invFun := fun p ↦ ⟨⟨p.1, fun h ↦ hc₁P₁ (h ▸ p.2)⟩, p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hcardAc : Nat.card (Aᶜ : Set W) = Fintype.card P₂ + 1 := by
    classical
    let eAc : (Aᶜ : Set W) ≃ P₂ ⊕ Unit :=
      { toFun := fun b ↦ if hb2 : b.1.1 = c₂ then .inr () else
          .inl ⟨b.1.1, by
            rcases hcov b.1.1 with h | h | h | h
            · exact (b.1.2 h).elim
            · exact (hb2 h).elim
            · exact (b.2 h).elim
            · exact h⟩
        invFun := fun
          | .inl p => ⟨⟨p.1, fun h ↦ hc₁P₂ (h ▸ p.2)⟩, Set.disjoint_right.mp hdisj p.2⟩
          | .inr () => r₂
        left_inv := fun b ↦ by
          dsimp only
          split_ifs with hb2
          · exact Subtype.ext (Subtype.ext hb2.symm)
          · rfl
        right_inv := by
          rintro (p | ⟨⟩)
          · dsimp only
            have hp2 : p.1 ≠ c₂ := fun h ↦ hc₂P₂ (h ▸ p.2)
            rw [dite_eq_right hp2]
          · dsimp only [r₂]; rw [dite_eq_left rfl] }
    rw [Nat.card_congr eAc, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_unique (α := Unit)]
  have hHW_count : (connectedInducedSubgraphCount HW) =
      Fintype.card P₁ + (2 ^ Fintype.card P₂ + Fintype.card P₂) := by
    rw [connectedInducedSubgraphCount_of_compl_no_edges hno, hA_bot, hAc_star,
      connectedInducedSubgraphCount_bot, connectedInducedSubgraphCount_starGraph, hcardA, hcardAc,
      Nat.add_sub_cancel]
  -- Now count `connectedInducedSubgraphSetAt H c₁`:
  -- A subset `S` containing `c₁` induces a connected subgraph iff either
  -- (1) `c₂ ∉ S` and `S ⊆ {c₁} ∪ P₁` (`2 ^ |P₁|` subsets), or
  -- (2) `c₂ ∈ S` (`2 ^ (|P₁| + |P₂|)` subsets, since `{c₁, c₂}` dominates everything!).
  have hAt_set : connectedInducedSubgraphSetAt H c₁ =
      {S : Set V | c₁ ∈ S ∧ c₂ ∉ S ∧ S ⊆ insert c₁ P₁} ∪
        {S : Set V | c₁ ∈ S ∧ c₂ ∈ S} := by
    ext S
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun hS ↦ ?_, ?_⟩
    · obtain ⟨hc₁S, hconnS⟩ := mem_connectedInducedSubgraphSetAt_iff.mp hS
      by_cases hc₂S : c₂ ∈ S
      · exact .inr ⟨hc₁S, hc₂S⟩
      · refine .inl ⟨hc₁S, hc₂S, fun v hvS ↦ ?_⟩
        obtain ⟨q⟩ := hconnS ⟨c₁, hc₁S⟩ ⟨v, hvS⟩
        have hstay : ∀ {x y : S} (r : (H.induce S).Walk x y),
            x.1 ∈ insert c₁ P₁ → y.1 ∈ insert c₁ P₁ := by
          intro x y r hx
          induction r with
          | nil => exact hx
          | @cons a b c hab _ ih =>
            apply ih
            rw [induce_adj, doubleStarBy_adj] at hab
            have hb_ne2 : b.1 ≠ c₂ := fun h ↦ hc₂S (h ▸ b.2)
            rcases hx with rfl | haP₁
            · rcases hab.2 with ⟨_, h2⟩ | ⟨h2, _⟩ | ⟨_, hbP₁⟩ | ⟨hb1, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩
              · exact (hb_ne2 h2).elim
              · exact (hne h2).elim
              · exact .inr hbP₁
              · exact .inl hb1
              · exact (hne h2).elim
              · exact (hb_ne2 h2).elim
            · have ha_ne1 : a.1 ≠ c₁ := fun h ↦ hc₁P₁ (h ▸ haP₁)
              have ha_ne2 : a.1 ≠ c₂ := fun h ↦ hc₂P₁ (h ▸ haP₁)
              have ha_notP₂ : a.1 ∉ P₂ := Set.disjoint_left.mp hdisj haP₁
              rcases hab.2 with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h1, _⟩ | ⟨hb1, _⟩ | ⟨h2, _⟩ | ⟨_, haP₂⟩
              · exact (ha_ne1 h1).elim
              · exact (ha_ne2 h2).elim
              · exact (ha_ne1 h1).elim
              · exact .inl hb1
              · exact (ha_ne2 h2).elim
              · exact (ha_notP₂ haP₂).elim
        exact hstay q (Set.mem_insert c₁ P₁)
    · rintro (⟨hc₁S, _, hsub⟩ | ⟨hc₁S, hc₂S⟩)
      · refine mem_connectedInducedSubgraphSetAt_of_forall_adj hc₁S fun v hvS hvc₁ ↦ ?_
        have hvP₁ : v ∈ P₁ := (hsub hvS).resolve_left hvc₁
        exact doubleStarBy_adj.mpr ⟨hvc₁.symm, .inr (.inr (.inl ⟨rfl, hvP₁⟩))⟩
      · refine mem_connectedInducedSubgraphSetAt_iff.mpr ⟨hc₁S, ?_⟩
        have hadj12 : (H.induce S).Adj ⟨c₁, hc₁S⟩ ⟨c₂, hc₂S⟩ :=
          doubleStarBy_adj.mpr ⟨hne, .inl ⟨rfl, rfl⟩⟩
        have hreach1 : ∀ u : S, (H.induce S).Reachable ⟨c₁, hc₁S⟩ u := by
          rintro ⟨u, huS⟩
          rcases hcov u with rfl | rfl | huP₁ | huP₂
          · exact .rfl
          · exact hadj12.reachable
          · have hadj : (H.induce S).Adj ⟨c₁, hc₁S⟩ ⟨u, huS⟩ := by
              rw [induce_adj, doubleStarBy_adj]
              exact ⟨fun h : c₁ = u ↦ hc₁P₁ (h ▸ huP₁), .inr (.inr (.inl ⟨rfl, huP₁⟩))⟩
            exact hadj.reachable
          · have hadj : (H.induce S).Adj ⟨c₂, hc₂S⟩ ⟨u, huS⟩ := by
              rw [induce_adj, doubleStarBy_adj]
              exact ⟨fun h : c₂ = u ↦ hc₂P₂ (h ▸ huP₂),
                .inr (.inr (.inr (.inr (.inl ⟨rfl, huP₂⟩))))⟩
            exact hadj12.reachable.trans hadj.reachable
        exact (connected_iff _).mpr ⟨fun u w ↦ (hreach1 u).symm.trans (hreach1 w), ⟨⟨c₁, hc₁S⟩⟩⟩
  have hdisj_At : Disjoint {S : Set V | c₁ ∈ S ∧ c₂ ∉ S ∧ S ⊆ insert c₁ P₁}
      {S : Set V | c₁ ∈ S ∧ c₂ ∈ S} := by
    rw [Set.disjoint_left]
    rintro S ⟨_, hc₂_not, _⟩ ⟨_, hc₂_in⟩
    exact hc₂_not hc₂_in
  let eAt₁ : Set P₁ ≃ {S : Set V | c₁ ∈ S ∧ c₂ ∉ S ∧ S ⊆ insert c₁ P₁} :=
    { toFun := fun U ↦ ⟨insert c₁ (Subtype.val '' U), Set.mem_insert c₁ _,
        fun hc₂ ↦ hc₂.elim hne.symm fun ⟨p, _, hp2⟩ ↦ hc₂P₁ (hp2 ▸ p.2),
        Set.insert_subset_insert (Subtype.coe_image_subset P₁ U)⟩
      invFun := fun S ↦ Subtype.val ⁻¹' S.1
      left_inv := fun U ↦ by
        ext p; dsimp only; simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_image]
        exact ⟨fun h ↦ h.elim (fun hp1 ↦ (hc₁P₁ (hp1 ▸ p.2)).elim)
          fun ⟨q, hq, hqp⟩ ↦ Subtype.ext hqp ▸ hq, fun hp ↦ .inr ⟨p, hp, rfl⟩⟩
      right_inv := fun S ↦ Subtype.ext (by
        ext v; dsimp only; simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_preimage]
        refine ⟨fun h ↦ h.elim (fun hvc₁ ↦ hvc₁ ▸ S.2.1) fun ⟨p, hpS, hpv⟩ ↦ hpv ▸ hpS,
          fun hvS ↦ ?_⟩
        rcases S.2.2.2 hvS with rfl | hvP₁
        · exact .inl rfl
        · exact .inr ⟨⟨v, hvP₁⟩, hvS, rfl⟩) }
  let eAt₂ : (Set P₁ × Set P₂) ≃ {S : Set V | c₁ ∈ S ∧ c₂ ∈ S} :=
    { toFun := fun ⟨U₁, U₂⟩ ↦ ⟨{c₁, c₂} ∪ Subtype.val '' U₁ ∪ Subtype.val '' U₂,
        .inl (.inl (Set.mem_insert c₁ {c₂})),
        .inl (.inl (Set.mem_insert_of_mem c₁ (Set.mem_singleton c₂)))⟩
      invFun := fun S ↦ (Subtype.val ⁻¹' S.1, Subtype.val ⁻¹' S.1)
      left_inv := fun ⟨U₁, U₂⟩ ↦ Prod.ext
        (by
          ext p₁; dsimp only
          simp only [Set.mem_preimage, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_image]
          refine ⟨?_, fun hp ↦ .inl (.inr ⟨p₁, hp, rfl⟩)⟩
          rintro (((h1 | h2) | ⟨q, hq, hqp⟩) | ⟨q, _, hqp⟩)
          · exact (hc₁P₁ (h1 ▸ p₁.2)).elim
          · exact (hc₂P₁ (h2 ▸ p₁.2)).elim
          · exact Subtype.ext hqp ▸ hq
          · exact (Set.disjoint_left.mp hdisj p₁.2 (hqp ▸ q.2)).elim)
        (by
          ext p₂; dsimp only
          simp only [Set.mem_preimage, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_image]
          refine ⟨?_, fun hp ↦ .inr ⟨p₂, hp, rfl⟩⟩
          rintro (((h1 | h2) | ⟨q, _, hqp⟩) | ⟨q, hq, hqp⟩)
          · exact (hc₁P₂ (h1 ▸ p₂.2)).elim
          · exact (hc₂P₂ (h2 ▸ p₂.2)).elim
          · exact (Set.disjoint_right.mp hdisj p₂.2 (hqp ▸ q.2)).elim
          · exact Subtype.ext hqp ▸ hq)
      right_inv := fun S ↦ Subtype.ext (by
        ext v; dsimp only
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
          Set.mem_preimage]
        refine ⟨?_, fun hvS ↦ ?_⟩
        · rintro (((rfl | rfl) | ⟨p, hpS, rfl⟩) | ⟨p, hpS, rfl⟩)
          · exact S.2.1
          · exact S.2.2
          · exact hpS
          · exact hpS
        · rcases hcov v with rfl | rfl | hvP₁ | hvP₂
          · exact .inl (.inl (.inl rfl))
          · exact .inl (.inl (.inr rfl))
          · exact .inl (.inr ⟨⟨v, hvP₁⟩, hvS, rfl⟩)
          · exact .inr ⟨⟨v, hvP₂⟩, hvS, rfl⟩) }
  have hAt_count : connectedInducedSubgraphCountAt H c₁ =
      2 ^ Fintype.card P₁ + 2 ^ (Fintype.card P₁ + Fintype.card P₂) := by
    rw [connectedInducedSubgraphCountAt_def, hAt_set, Nat.card_coe_set_eq,
      Set.ncard_union_eq hdisj_At, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      ← Nat.card_congr eAt₁, ← Nat.card_congr eAt₂, Nat.card_prod,
      Nat.card_eq_fintype_card, Fintype.card_set,
      Nat.card_eq_fintype_card, Fintype.card_set, ← pow_add]
  change (connectedInducedSubgraphCount HW) + connectedInducedSubgraphCountAt H c₁ = _
  rw [hHW_count, hAt_count]
  ring

/-- If `|P₂| = 1`, `doubleStarBy c₁ c₂ P₁ P₂` on an order-`n` type ($3 \le n$) is isomorphic to
`subdividedStarGraph n`. -/
private theorem nonempty_iso_doubleStarBy_subdividedStarGraph
    {V : Type*} [Fintype V] {c₁ c₂ : V} {P₁ P₂ : Set V}
    [Fintype P₁] [Fintype P₂] {n : ℕ}
    (hn3 : 3 ≤ n) (hn : Fintype.card V = n)
    (hne : c₁ ≠ c₂) (hc₁P₁ : c₁ ∉ P₁) (hc₁P₂ : c₁ ∉ P₂) (hc₂P₁ : c₂ ∉ P₁) (hc₂P₂ : c₂ ∉ P₂)
    (hdisj : Disjoint P₁ P₂)
    (hcov : ∀ v : V, v = c₁ ∨ v = c₂ ∨ v ∈ P₁ ∨ v ∈ P₂)
    (hcardP₁ : Fintype.card P₁ = n - 3) (hcardP₂ : Fintype.card P₂ = 1) :
    Nonempty (doubleStarBy c₁ c₂ P₁ P₂ ≃g subdividedStarGraph n) := by
  classical
  obtain ⟨p₂, hp₂_uniq⟩ := Fintype.card_eq_one_iff.mp hcardP₂
  let eP₁ : P₁ ≃ Fin (n - 3) := Fintype.equivFinOfCardEq hcardP₁
  let eCore : V ≃ Unit ⊕ (Unit ⊕ (Unit ⊕ Fin (n - 3))) :=
    { toFun := fun v ↦
        if hv1 : v = c₁ then .inl ()
        else if hv2 : v = c₂ then .inr (.inl ())
        else if hvP₂ : v ∈ P₂ then .inr (.inr (.inl ()))
        else
          have hvP₁ : v ∈ P₁ := by
            rcases hcov v with h | h | h | h
            · exact (hv1 h).elim
            · exact (hv2 h).elim
            · exact h
            · exact (hvP₂ h).elim
          .inr (.inr (.inr (eP₁ ⟨v, hvP₁⟩)))
      invFun := fun
        | .inl () => c₁
        | .inr (.inl ()) => c₂
        | .inr (.inr (.inl ())) => p₂.1
        | .inr (.inr (.inr k)) => (eP₁.symm k).1
      left_inv := fun v ↦ by
        dsimp only
        split_ifs with hv1 hv2 hvP₂
        · exact hv1.symm
        · exact hv2.symm
        · exact congrArg Subtype.val (hp₂_uniq ⟨v, hvP₂⟩).symm
        · generalize_proofs hp1
          change (eP₁.symm (eP₁ ⟨v, hp1⟩)).1 = v
          rw [eP₁.symm_apply_apply]
      right_inv := by
        rintro (⟨⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | k)
        · dsimp only; rw [dite_eq_left rfl]
        · dsimp only; rw [dite_eq_right hne.symm, dite_eq_left rfl]
        · dsimp only
          rw [dite_eq_right (fun h : p₂.1 = c₁ ↦ hc₁P₂ (h ▸ p₂.2)),
            dite_eq_right (fun h : p₂.1 = c₂ ↦ hc₂P₂ (h ▸ p₂.2)),
            dite_eq_left p₂.2]
        · dsimp only
          rw [dite_eq_right (fun h : (eP₁.symm k).1 = c₁ ↦ hc₁P₁ (h ▸ (eP₁.symm k).2)),
            dite_eq_right (fun h : (eP₁.symm k).1 = c₂ ↦ hc₂P₁ (h ▸ (eP₁.symm k).2)),
            dite_eq_right (Set.disjoint_left.mp hdisj (eP₁.symm k).2),
            eP₁.apply_symm_apply] }
  let eFin : (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin (n - 3)))) ≃ Fin n :=
    { toFun := fun
        | .inl () => ⟨0, by omega⟩
        | .inr (.inl ()) => ⟨1, by omega⟩
        | .inr (.inr (.inl ())) => ⟨2, by omega⟩
        | .inr (.inr (.inr k)) => ⟨k.val + 3, by have := k.isLt; omega⟩
      invFun := fun i ↦
        if hi0 : i.val = 0 then .inl ()
        else if hi1 : i.val = 1 then .inr (.inl ())
        else if hi2 : i.val = 2 then .inr (.inr (.inl ()))
        else .inr (.inr (.inr ⟨i.val - 3, by have := i.isLt; omega⟩))
      left_inv := by
        rintro (⟨⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | k)
        · rfl
        · rfl
        · rfl
        · have h0 : ¬ k.val + 3 = 0 := by omega
          have h1 : ¬ k.val + 3 = 1 := by omega
          have h2 : ¬ k.val + 3 = 2 := by omega
          dsimp only; rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
          congr 3
      right_inv := fun i ↦ by
        dsimp only
        split_ifs with h0 h1 h2
        · exact Fin.ext h0.symm
        · exact Fin.ext h1.symm
        · exact Fin.ext h2.symm
        · exact Fin.ext (by dsimp; omega) }
  let eV : V ≃ Fin n := eCore.trans eFin
  have heV_c₁ : eV c₁ = ⟨0, by omega⟩ := by
    have hsp : eCore c₁ = .inl () := by dsimp [eCore]; rw [dite_eq_left rfl]
    change eFin (eCore c₁) = _; rw [hsp]; rfl
  have heV_c₂ : eV c₂ = ⟨1, by omega⟩ := by
    have hsp : eCore c₂ = .inr (.inl ()) := by
      dsimp [eCore]; rw [dite_eq_right hne.symm, dite_eq_left rfl]
    change eFin (eCore c₂) = _; rw [hsp]; rfl
  have heV_P₂ : ∀ z : V, z ∈ P₂ → eV z = ⟨2, by omega⟩ := fun z hz ↦ by
    have hsp : eCore z = .inr (.inr (.inl ())) := by
      dsimp [eCore]
      rw [dite_eq_right (fun h : z = c₁ ↦ hc₁P₂ (h ▸ hz)),
        dite_eq_right (fun h : z = c₂ ↦ hc₂P₂ (h ▸ hz)), dite_eq_left hz]
    change eFin (eCore z) = _; rw [hsp]; rfl
  have heV_P₁ : ∀ z : V, ∀ hz : z ∈ P₁,
      eV z = ⟨(eP₁ ⟨z, hz⟩).val + 3, by have := (eP₁ ⟨z, hz⟩).isLt; omega⟩ := fun z hz ↦ by
    have hsp : eCore z = .inr (.inr (.inr (eP₁ ⟨z, hz⟩))) := by
      dsimp [eCore]
      rw [dite_eq_right (fun h : z = c₁ ↦ hc₁P₁ (h ▸ hz)),
        dite_eq_right (fun h : z = c₂ ↦ hc₂P₁ (h ▸ hz)),
        dite_eq_right (Set.disjoint_left.mp hdisj hz)]
    change eFin (eCore z) = _; rw [hsp]; rfl
  refine ⟨{ toEquiv := eV, map_rel_iff' := @fun u v ↦ ?_ }⟩
  change (subdividedStarGraph n).Adj (eV u) (eV v) ↔ (doubleStarBy c₁ c₂ P₁ P₂).Adj u v
  rw [subdividedStarGraph_adj, doubleStarBy_adj, eV.injective.ne_iff]
  refine and_congr_right fun huv ↦ ?_
  have hv0 : ∀ z : V, (eV z).val = 0 ↔ z = c₁ := fun z ↦ by
    rcases hcov z with rfl | rfl | hzP₁ | hzP₂
    · rw [heV_c₁]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · rw [heV_c₂]; exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ (hne h.symm).elim⟩
    · rw [heV_P₁ z hzP₁]; exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ (hc₁P₁ (h ▸ hzP₁)).elim⟩
    · rw [heV_P₂ z hzP₂]; exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ (hc₁P₂ (h ▸ hzP₂)).elim⟩
  have hv1 : ∀ z : V, (eV z).val = 1 ↔ z = c₂ := fun z ↦ by
    rcases hcov z with rfl | rfl | hzP₁ | hzP₂
    · rw [heV_c₁]; exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ (hne h).elim⟩
    · rw [heV_c₂]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · rw [heV_P₁ z hzP₁]; exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ (hc₂P₁ (h ▸ hzP₁)).elim⟩
    · rw [heV_P₂ z hzP₂]; exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ (hc₂P₂ (h ▸ hzP₂)).elim⟩
  have hv2 : ∀ z : V, (eV z).val = 2 ↔ z ∈ P₂ := fun z ↦ by
    rcases hcov z with rfl | rfl | hzP₁ | hzP₂
    · rw [heV_c₁]; exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ (hc₁P₂ h).elim⟩
    · rw [heV_c₂]; exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ (hc₂P₂ h).elim⟩
    · rw [heV_P₁ z hzP₁]
      exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ (Set.disjoint_left.mp hdisj hzP₁ h).elim⟩
    · rw [heV_P₂ z hzP₂]; exact ⟨fun _ ↦ hzP₂, fun _ ↦ rfl⟩
  have hv3 : ∀ z : V, 3 ≤ (eV z).val ↔ z ∈ P₁ := fun z ↦ by
    rcases hcov z with rfl | rfl | hzP₁ | hzP₂
    · rw [heV_c₁]; exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ (hc₁P₁ h).elim⟩
    · rw [heV_c₂]; exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ (hc₂P₁ h).elim⟩
    · rw [heV_P₁ z hzP₁]; exact ⟨fun _ ↦ hzP₁, fun _ ↦ by dsimp; omega⟩
    · rw [heV_P₂ z hzP₂]
      exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ (Set.disjoint_right.mp hdisj hzP₂ h).elim⟩
  rw [hv0, hv1, hv3, hv0, hv1, hv3, hv2, hv2]
  constructor
  · rintro (⟨rfl, rfl | hv⟩ | ⟨rfl, rfl | hu⟩ | ⟨rfl, hv⟩ | ⟨rfl, hu⟩)
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inr (.inl ⟨rfl, hv⟩))
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inr (.inl ⟨rfl, hu⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, hv⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, hu⟩))))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨rfl, hv⟩ | ⟨rfl, hu⟩)
    · exact .inl ⟨rfl, .inl rfl⟩
    · exact .inr (.inl ⟨rfl, .inl rfl⟩)
    · exact .inl ⟨rfl, .inr hv⟩
    · exact .inr (.inl ⟨rfl, .inr hu⟩)
    · exact .inr (.inr (.inl ⟨rfl, hv⟩))
    · exact .inr (.inr (.inr ⟨rfl, hu⟩))

/-- Unique pendant-vertex maximization of $\eta(G)$ at $b = n - 2$ ($4 \le n$): every connected
graph $G$ of order $n$ with $n - 2$ pendant vertices not isomorphic to `subdividedStarGraph n`
satisfies $\eta(G) < \eta(\mathrm{subdividedStarGraph}\ n)$. -/
theorem connectedInducedSubgraphCount_lt_subdividedStarGraph_of_pendantVertexCount
    {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ}
    (hconn : G.Connected) (hn4 : 4 ≤ n) (hn : Nat.card V = n)
    (hb : (pendantVertexCount G) = n - 2)
    (hne : ¬ Nonempty (G ≃g subdividedStarGraph n)) :
    connectedInducedSubgraphCount G < connectedInducedSubgraphCount (subdividedStarGraph n) := by
  classical
  have := Fintype.ofFinite V
  have hcardV : Fintype.card V = n := Nat.card_eq_fintype_card.symm.trans hn
  have hn_card3 : 3 ≤ Nat.card V := by omega
  let P : Set V := (pendantVertexSet G)
  have hPc_ncard : (Pᶜ : Set V).ncard = 2 := by
    have h := Set.ncard_add_ncard_compl P
    rw [← Nat.card_coe_set_eq, ← pendantVertexCount_def, hb, hn] at h
    omega
  obtain ⟨c₁, c₂, hc_ne, hPc_eq⟩ := Set.ncard_eq_two.mp hPc_ncard
  have hc₁_notP : c₁ ∉ P := by
    have hmem : c₁ ∈ (Pᶜ : Set V) := hPc_eq ▸ Set.mem_insert c₁ {c₂}
    exact hmem
  have hc₂_notP : c₂ ∉ P := by
    have hmem : c₂ ∈ (Pᶜ : Set V) := hPc_eq ▸ Set.mem_insert_of_mem c₁ (Set.mem_singleton c₂)
    exact hmem
  let P₁ : Set V := {x : V | x ∈ P ∧ G.Adj x c₁}
  let P₂ : Set V := {x : V | x ∈ P ∧ G.Adj x c₂}
  have hpendant_split : ∀ x ∈ P, (G.Adj x c₁ ∧ ¬ G.Adj x c₂) ∨ (G.Adj x c₂ ∧ ¬ G.Adj x c₁) := by
    intro x hxP
    obtain ⟨u, hxu, hunique⟩ := existsUnique_adj_of_mem_pendantVertexSet hxP
    have hu_notP : u ∉ P := fun huP ↦ not_adj_of_mem_pendantVertexSet hconn hn_card3 hxP huP hxu
    have hu_mem : u ∈ ({c₁, c₂} : Set V) := hPc_eq ▸ hu_notP
    rcases hu_mem with rfl | hu2
    · exact .inl ⟨hxu, fun hxc₂ ↦ hc_ne (hunique c₂ hxc₂).symm⟩
    · rw [Set.mem_singleton_iff.mp hu2] at hxu hunique
      exact .inr ⟨hxu, fun hxc₁ ↦ hc_ne (hunique c₁ hxc₁)⟩
  have hdisj : Disjoint P₁ P₂ := by
    rw [Set.disjoint_left]
    rintro x ⟨hxP, hxc₁⟩ ⟨_, hxc₂⟩
    rcases hpendant_split x hxP with ⟨_, hnc₂⟩ | ⟨_, hnc₁⟩
    · exact hnc₂ hxc₂
    · exact hnc₁ hxc₁
  have hP_union : P₁ ∪ P₂ = P := by
    ext x
    refine ⟨fun h ↦ h.elim And.left And.left, fun hxP ↦ ?_⟩
    rcases hpendant_split x hxP with ⟨hxc₁, _⟩ | ⟨hxc₂, _⟩
    · exact .inl ⟨hxP, hxc₁⟩
    · exact .inr ⟨hxP, hxc₂⟩
  have hcov : ∀ v : V, v = c₁ ∨ v = c₂ ∨ v ∈ P₁ ∨ v ∈ P₂ := by
    intro v
    by_cases hvP : v ∈ P
    · rw [← hP_union] at hvP
      exact hvP.elim (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr)
    · have hv_mem : v ∈ ({c₁, c₂} : Set V) := hPc_eq ▸ hvP
      rcases hv_mem with rfl | hv2
      · exact .inl rfl
      · exact .inr (.inl (Set.mem_singleton_iff.mp hv2))
  -- Prove `G.Adj c₁ c₂` from connectedness of `G`: `{c₁} ∪ P₁` and `{c₂} ∪ P₂` have only `{c₁, c₂}`
  -- as a possible crossing edge!
  have hadj_c : G.Adj c₁ c₂ := by
    by_contra hnot_adj
    obtain ⟨q⟩ := hconn c₁ c₂
    have hstay : ∀ {a b : V} (r : G.Walk a b), a ∈ insert c₁ P₁ → b ∈ insert c₁ P₁ := by
      intro a b r ha
      induction r with
      | nil => exact ha
      | @cons x y z hxy _ ih =>
        apply ih
        rcases ha with rfl | ⟨hxP, hxc₁⟩
        · rcases hcov y with rfl | rfl | hyP₁ | hyP₂
          · exact .inl rfl
          · exact (hnot_adj hxy).elim
          · exact .inr hyP₁
          · rcases hpendant_split y hyP₂.1 with ⟨_, hnc₂⟩ | ⟨_, hnc₁⟩
            · exact (hnc₂ hyP₂.2).elim
            · exact (hnc₁ hxy.symm).elim
        · obtain ⟨u, _, hunique⟩ := existsUnique_adj_of_mem_pendantVertexSet hxP
          have hyc₁ : y = c₁ := (hunique y hxy).trans (hunique c₁ hxc₁).symm
          exact .inl hyc₁
    rcases hstay q (Set.mem_insert c₁ P₁) with hc₂1 | ⟨hc₂P, _⟩
    · exact hc_ne hc₂1.symm
    · exact hc₂_notP hc₂P
  have hG_eq : G = doubleStarBy c₁ c₂ P₁ P₂ := by
    ext u v
    rw [doubleStarBy_adj]
    refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, fun ⟨_, hor⟩ ↦ ?_⟩
    · rcases hcov u with rfl | rfl | huP₁ | huP₂
      · rcases hcov v with rfl | rfl | hvP₁ | hvP₂
        · exact (hadj.ne rfl).elim
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr (.inr (.inl ⟨rfl, hvP₁⟩))
        · rcases hpendant_split v hvP₂.1 with ⟨_, hnc₂⟩ | ⟨_, hnc₁⟩
          · exact (hnc₂ hvP₂.2).elim
          · exact (hnc₁ hadj.symm).elim
      · rcases hcov v with rfl | rfl | hvP₁ | hvP₂
        · exact .inr (.inl ⟨rfl, rfl⟩)
        · exact (hadj.ne rfl).elim
        · rcases hpendant_split v hvP₁.1 with ⟨_, hnc₂⟩ | ⟨_, hnc₁⟩
          · exact (hnc₂ hadj.symm).elim
          · exact (hnc₁ hvP₁.2).elim
        · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, hvP₂⟩))))
      · obtain ⟨w, _, hunique⟩ := existsUnique_adj_of_mem_pendantVertexSet huP₁.1
        have hvc₁ : v = c₁ := (hunique v hadj).trans (hunique c₁ huP₁.2).symm
        exact .inr (.inr (.inr (.inl ⟨hvc₁, huP₁⟩)))
      · obtain ⟨w, _, hunique⟩ := existsUnique_adj_of_mem_pendantVertexSet huP₂.1
        have hvc₂ : v = c₂ := (hunique v hadj).trans (hunique c₂ huP₂.2).symm
        exact .inr (.inr (.inr (.inr (.inr ⟨hvc₂, huP₂⟩))))
    · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hvP₁⟩ | ⟨rfl, huP₁⟩ |
        ⟨rfl, hvP₂⟩ | ⟨rfl, huP₂⟩
      · exact hadj_c
      · exact hadj_c.symm
      · exact hvP₁.2.symm
      · exact huP₁.2
      · exact hvP₂.2.symm
      · exact huP₂.2
  have hc₁P₁ : c₁ ∉ P₁ := fun h ↦ hc₁_notP h.1
  have hc₁P₂ : c₁ ∉ P₂ := fun h ↦ hc₁_notP h.1
  have hc₂P₁ : c₂ ∉ P₁ := fun h ↦ hc₂_notP h.1
  have hc₂P₂ : c₂ ∉ P₂ := fun h ↦ hc₂_notP h.1
  let a := Fintype.card P₁
  let d := Fintype.card P₂
  have had_sum : a + d = n - 2 := by
    have hu := Set.ncard_union_eq hdisj
    rw [hP_union, ← Nat.card_coe_set_eq, ← pendantVertexCount_def, hb,
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card] at hu
    exact hu.symm
  -- Neither `P₁` nor `P₂` can be empty: if `P₁ = ∅`, `c₁`'s only neighbor is `c₂`, so `c₁ ∈ P`!
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have hP₁_empty : IsEmpty P₁ := Fintype.card_eq_zero_iff.mp (by omega)
    refine hc₁_notP (mem_pendantVertexSet_of_existsUnique_adj ⟨c₂, hadj_c, fun w hwc₁ ↦ ?_⟩)
    rw [hG_eq, doubleStarBy_adj] at hwc₁
    rcases hwc₁.2 with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, hwP₁⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hc₁P₂'⟩
    · rfl
    · exact (hc_ne h).elim
    · exact (hP₁_empty.false ⟨w, hwP₁⟩).elim
    · exact (hwc₁.1 h.symm).elim
    · exact (hc_ne h).elim
    · exact (hc₁P₂ hc₁P₂').elim
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hP₂_empty : IsEmpty P₂ := Fintype.card_eq_zero_iff.mp (by omega)
    refine hc₂_notP (mem_pendantVertexSet_of_existsUnique_adj ⟨c₁, hadj_c.symm, fun w hwc₂ ↦ ?_⟩)
    rw [hG_eq, doubleStarBy_adj] at hwc₂
    rcases hwc₂.2 with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, hc₂P₁'⟩ | ⟨_, hwP₂⟩ | ⟨h, _⟩
    · exact (hc_ne h.symm).elim
    · rfl
    · exact (hc_ne h.symm).elim
    · exact (hc₂P₁ hc₂P₁').elim
    · exact (hP₂_empty.false ⟨w, hwP₂⟩).elim
    · exact (hwc₂.1 h.symm).elim
  rcases eq_or_ne d 1 with hd_eq1 | hd_ne1
  · exfalso
    have ha_eq : a = n - 3 := by omega
    obtain ⟨isoG⟩ := nonempty_iso_doubleStarBy_subdividedStarGraph (by omega) hcardV hc_ne
      hc₁P₁ hc₁P₂ hc₂P₁ hc₂P₂ hdisj hcov ha_eq hd_eq1
    exact hne ⟨hG_eq ▸ isoG⟩
  · rcases eq_or_ne a 1 with ha_eq1 | ha_ne1
    · exfalso
      have hd_eq : d = n - 3 := by omega
      have hsymm : doubleStarBy c₁ c₂ P₁ P₂ = doubleStarBy c₂ c₁ P₂ P₁ := by
        ext u v
        simp only [doubleStarBy_adj]
        refine and_congr_right fun _ ↦ ?_
        constructor <;> rintro (h | h | h | h | h | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr (.inr (.inr (.inl h))))
        · exact .inr (.inr (.inr (.inr (.inr h))))
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr (.inr (.inr (.inl h))))
        · exact .inr (.inr (.inr (.inr (.inr h))))
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
      have hcov' : ∀ v : V, v = c₂ ∨ v = c₁ ∨ v ∈ P₂ ∨ v ∈ P₁ := fun v ↦ by
        rcases hcov v with h | h | h | h
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr (.inr h))
        · exact .inr (.inr (.inl h))
      obtain ⟨isoG⟩ := nonempty_iso_doubleStarBy_subdividedStarGraph (by omega) hcardV hc_ne.symm
        hc₂P₂ hc₂P₁ hc₁P₂ hc₁P₁ hdisj.symm hcov' hd_eq ha_eq1
      exact hne ⟨(hG_eq.trans hsymm) ▸ isoG⟩
    · -- Both `2 ≤ a` and `2 ≤ d`: apply `two_pow_add_two_pow_lt`!
      have ha2 : 2 ≤ a := by omega
      have hd2 : 2 ≤ d := by omega
      have hlt_pow := two_pow_add_two_pow_lt ha2 hd2
      have hsub_ad : a + d - 1 = n - 3 := by omega
      rw [hsub_ad] at hlt_pow
      rw [hG_eq, connectedInducedSubgraphCount_doubleStarBy hc_ne hc₁P₁ hc₁P₂ hc₂P₁ hc₂P₂
          hdisj hcov,
        connectedInducedSubgraphCount_subdividedStarGraph (by omega)]
      change (a + d) + 2 ^ a + 2 ^ d + 2 ^ (a + d) < 3 * 2 ^ (n - 3) + n
      rw [had_sum]
      have hpow_n2 : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
        have heq : n - 2 = (n - 3) + 1 := by omega
        rw [heq, pow_succ']
      omega


/-- Every connected simple graph `G` of order `n ≥ 4` with `n - 2` pendant vertices possesses a
bridge `e` that is not a pendant edge (specifically, the edge joining its two non-pendant core
vertices). -/
theorem exists_nonPendantBridge_of_pendantVertexCount_eq_sub_two
    {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ}
    (hconn : G.Connected) (hn4 : 4 ≤ n) (hn : Nat.card V = n)
    (hb : pendantVertexCount G = n - 2) :
    ∃ e : Sym2 V, G.IsBridge e ∧ ¬ IsPendantEdge G e := by
  have hn_card3 : 3 ≤ Nat.card V := by omega
  let P : Set V := pendantVertexSet G
  have hPc_ncard : (Pᶜ : Set V).ncard = 2 := by
    have h := Set.ncard_add_ncard_compl P
    rw [← Nat.card_coe_set_eq, ← pendantVertexCount_def, hb, hn] at h
    omega
  obtain ⟨c₁, c₂, hc_ne, hPc_eq⟩ := Set.ncard_eq_two.mp hPc_ncard
  have hc₁_notP : c₁ ∉ P := by
    have hmem : c₁ ∈ (Pᶜ : Set V) := hPc_eq ▸ Set.mem_insert c₁ {c₂}
    exact hmem
  have hc₂_notP : c₂ ∉ P := by
    have hmem : c₂ ∈ (Pᶜ : Set V) := hPc_eq ▸ Set.mem_insert_of_mem c₁ (Set.mem_singleton c₂)
    exact hmem
  let P₁ : Set V := {x : V | x ∈ P ∧ G.Adj x c₁}
  let P₂ : Set V := {x : V | x ∈ P ∧ G.Adj x c₂}
  have hpendant_split : ∀ x ∈ P, (G.Adj x c₁ ∧ ¬ G.Adj x c₂) ∨ (G.Adj x c₂ ∧ ¬ G.Adj x c₁) := by
    intro x hxP
    obtain ⟨u, hxu, hunique⟩ := existsUnique_adj_of_mem_pendantVertexSet hxP
    have hu_notP : u ∉ P := fun huP ↦ not_adj_of_mem_pendantVertexSet hconn hn_card3 hxP huP hxu
    have hu_mem : u ∈ ({c₁, c₂} : Set V) := hPc_eq ▸ hu_notP
    rcases hu_mem with rfl | hu2
    · exact .inl ⟨hxu, fun hxc₂ ↦ hc_ne (hunique c₂ hxc₂).symm⟩
    · rw [Set.mem_singleton_iff.mp hu2] at hxu hunique
      exact .inr ⟨hxu, fun hxc₁ ↦ hc_ne (hunique c₁ hxc₁)⟩
  have hcov : ∀ v : V, v = c₁ ∨ v = c₂ ∨ v ∈ P₁ ∨ v ∈ P₂ := by
    intro v
    by_cases hvP : v ∈ P
    · rcases hpendant_split v hvP with ⟨hvc₁, _⟩ | ⟨hvc₂, _⟩
      · exact .inr (.inr (.inl ⟨hvP, hvc₁⟩))
      · exact .inr (.inr (.inr ⟨hvP, hvc₂⟩))
    · have hv_mem : v ∈ ({c₁, c₂} : Set V) := hPc_eq ▸ hvP
      rcases hv_mem with rfl | hv2
      · exact .inl rfl
      · exact .inr (.inl (Set.mem_singleton_iff.mp hv2))
  have hadj_c : G.Adj c₁ c₂ := by
    by_contra hnot_adj
    obtain ⟨q⟩ := hconn c₁ c₂
    have hstay : ∀ {a b : V} (r : G.Walk a b), a ∈ insert c₁ P₁ → b ∈ insert c₁ P₁ := by
      intro a b r ha
      induction r with
      | nil => exact ha
      | @cons x y z hxy _ ih =>
        apply ih
        rcases ha with rfl | ⟨hxP, hxc₁⟩
        · rcases hcov y with rfl | rfl | hyP₁ | hyP₂
          · exact .inl rfl
          · exact (hnot_adj hxy).elim
          · exact .inr hyP₁
          · rcases hpendant_split y hyP₂.1 with ⟨_, hnc₂⟩ | ⟨_, hnc₁⟩
            · exact (hnc₂ hyP₂.2).elim
            · exact (hnc₁ hxy.symm).elim
        · obtain ⟨u, _, hunique⟩ := existsUnique_adj_of_mem_pendantVertexSet hxP
          exact .inl ((hunique y hxy).trans (hunique c₁ hxc₁).symm)
    rcases hstay q (Set.mem_insert c₁ P₁) with hc₂1 | ⟨hc₂P, _⟩
    · exact hc_ne hc₂1.symm
    · exact hc₂_notP hc₂P
  refine ⟨s(c₁, c₂), ?_, fun hp ↦ ?_⟩
  · rw [isBridge_iff]
    rintro ⟨q⟩
    have hstay : ∀ {a b : V} (r : (G.deleteEdges {s(c₁, c₂)}).Walk a b),
        a ∈ insert c₁ P₁ → b ∈ insert c₁ P₁ := by
      intro a b r ha
      induction r with
      | nil => exact ha
      | @cons x y z hxy _ ih =>
        apply ih
        rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy
        rcases ha with rfl | ⟨hxP, hxc₁⟩
        · rcases hcov y with rfl | rfl | hyP₁ | hyP₂
          · exact .inl rfl
          · exact (hxy.2 rfl).elim
          · exact .inr hyP₁
          · rcases hpendant_split y hyP₂.1 with ⟨_, hnc₂⟩ | ⟨_, hnc₁⟩
            · exact (hnc₂ hyP₂.2).elim
            · exact (hnc₁ hxy.1.symm).elim
        · obtain ⟨u, _, hunique⟩ := existsUnique_adj_of_mem_pendantVertexSet hxP
          exact .inl ((hunique y hxy.1).trans (hunique c₁ hxc₁).symm)
    rcases hstay q (Set.mem_insert c₁ P₁) with hc₂1 | ⟨hc₂P, _⟩
    · exact hc_ne hc₂1.symm
    · exact hc₂_notP hc₂P
  · rcases (isPendantEdge_mk_iff.mp hp).2 with h1 | h2
    · exact hc₁_notP h1
    · exact hc₂_notP h2

end DoubleStarMaximization

/-! ### Concrete non-degenerate realization on `Fin 6` -/

section ConcreteWitnessFin6

/-- The symmetric $(2, 2)$ double-star graph on `Fin 6`: adjacent core vertices `0` and `1`,
leaves `2, 3` adjacent to `0`, and leaves `4, 5` adjacent to `1`. -/
def doubleStarTwoTwoGraph : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧
    ((i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨
      (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3)) ∨
      (i = 1 ∧ (j = 4 ∨ j = 5)) ∨
      (j = 1 ∧ (i = 4 ∨ i = 5)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with h0 | h0 | h1 | h1
    · exact .inr (.inl h0)
    · exact .inl h0
    · exact .inr (.inr (.inr h1))
    · exact .inr (.inr (.inl h1))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit structure unfolding of `doubleStarTwoTwoGraph`. -/
theorem doubleStarTwoTwoGraph_def :
    doubleStarTwoTwoGraph =
      { Adj := fun i j ↦ i ≠ j ∧
          ((i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨
            (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3)) ∨
            (i = 1 ∧ (j = 4 ∨ j = 5)) ∨
            (j = 1 ∧ (i = 4 ∨ i = 5)))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
          rcases h.2 with h0 | h0 | h1 | h1
          · exact .inr (.inl h0)
          · exact .inl h0
          · exact .inr (.inr (.inr h1))
          · exact .inr (.inr (.inl h1))⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := (rfl)

@[simp, grind =] theorem doubleStarTwoTwoGraph_adj {i j : Fin 6} :
    doubleStarTwoTwoGraph.Adj i j ↔ i ≠ j ∧
      ((i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨
        (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3)) ∨
        (i = 1 ∧ (j = 4 ∨ j = 5)) ∨
        (j = 1 ∧ (i = 4 ∨ i = 5))) := .rfl

/-- Decidable adjacency relation on `doubleStarTwoTwoGraph`. -/
instance instDecidableRelDoubleStarTwoTwoGraphAdj :
    DecidableRel doubleStarTwoTwoGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧
    ((i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨
      (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3)) ∨
      (i = 1 ∧ (j = 4 ∨ j = 5)) ∨
      (j = 1 ∧ (i = 4 ∨ i = 5)))))

/-- `doubleStarTwoTwoGraph` is connected. -/
theorem connected_doubleStarTwoTwoGraph : doubleStarTwoTwoGraph.Connected := by
  have hreach0 : ∀ k : Fin 6, doubleStarTwoTwoGraph.Reachable 0 k := by
    intro k
    fin_cases k
    · exact .rfl
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : doubleStarTwoTwoGraph.Adj 0 1)).trans
        (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : doubleStarTwoTwoGraph.Adj 0 1)).trans
        (Adj.reachable (by decide))
  exact (connected_iff _).mpr ⟨fun u w ↦ (hreach0 u).symm.trans (hreach0 w), ⟨0⟩⟩

/-- `doubleStarTwoTwoGraph` has `4` pendant vertices (`2, 3, 4, 5`). -/
theorem pendantVertexCount_doubleStarTwoTwoGraph :
    pendantVertexCount doubleStarTwoTwoGraph = 4 := by
  rw [pendantVertexCount_def]
  have hset : (pendantVertexSet doubleStarTwoTwoGraph) = ({0, 1} : Set (Fin 6))ᶜ := by
    ext i
    rw [mem_pendantVertexSet_iff_degree_eq_one, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    fin_cases i <;> decide
  rw [hset]
  have h := Set.ncard_add_ncard_compl ({0, 1} : Set (Fin 6))
  rw [Set.ncard_pair (by decide), ← Nat.card_coe_set_eq, Nat.card_fin] at h
  omega

/-- `doubleStarTwoTwoGraph` is not isomorphic to `subdividedStarGraph 6` (whose core vertex `0` has
degree `4`, whereas every vertex of `doubleStarTwoTwoGraph` has degree at most `3`). -/
theorem not_nonempty_iso_doubleStarTwoTwoGraph_subdividedStarGraph :
    ¬ Nonempty (doubleStarTwoTwoGraph ≃g subdividedStarGraph 6) := by
  rintro ⟨e⟩
  have hdeg_sub : (subdividedStarGraph 6).degree 0 = 4 := by decide
  have hdeg_ds : ∀ v : Fin 6, doubleStarTwoTwoGraph.degree v ≤ 3 := by decide
  have heq := e.symm.degree_eq 0
  have hle := hdeg_ds (e.symm 0)
  omega

/-- `doubleStarTwoTwoGraph` has exactly `28` connected induced subgraphs. -/
theorem connectedInducedSubgraphCount_doubleStarTwoTwoGraph :
    connectedInducedSubgraphCount doubleStarTwoTwoGraph = 28 := by
  have heq : doubleStarTwoTwoGraph =
      doubleStarBy (0 : Fin 6) 1 ({2, 3} : Set (Fin 6)) ({4, 5} : Set (Fin 6)) := by
    ext i j
    rw [doubleStarTwoTwoGraph_adj, doubleStarBy_adj]
    fin_cases i <;> fin_cases j <;> decide
  have hcov : ∀ v : Fin 6, v = 0 ∨ v = 1 ∨ v ∈ ({2, 3} : Set (Fin 6)) ∨
      v ∈ ({4, 5} : Set (Fin 6)) := by
    intro v; fin_cases v <;> simp
  have hdisj : Disjoint ({2, 3} : Set (Fin 6)) ({4, 5} : Set (Fin 6)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    fin_cases x <;> simp_all
  have hc23 : Fintype.card ({2, 3} : Set (Fin 6)) = 2 := by decide
  have hc45 : Fintype.card ({4, 5} : Set (Fin 6)) = 2 := by decide
  rw [heq, connectedInducedSubgraphCount_doubleStarBy (by decide) (by decide) (by decide)
    (by decide) (by decide) hdisj hcov, hc23, hc45]
  norm_num

/-- `subdividedStarGraph 6` has `30` connected induced subgraphs. -/
theorem connectedInducedSubgraphCount_subdividedStarGraph_six :
    connectedInducedSubgraphCount (subdividedStarGraph 6) = 30 := by
  rw [connectedInducedSubgraphCount_subdividedStarGraph (by omega)]
  norm_num

/-- Non-degenerate realization of the $b = n - 2$ pendant-vertex extremal bound at $n = 6$:
`doubleStarTwoTwoGraph` is connected of order $6$ with $4$ pendant vertices, is not isomorphic to
`subdividedStarGraph 6`, and satisfies $\eta = 28 < 30 = \eta(\mathrm{subdividedStarGraph}\ 6)$. -/
theorem connectedInducedSubgraphCount_doubleStarTwoTwoGraph_lt_subdividedStarGraph :
    (connectedInducedSubgraphCount doubleStarTwoTwoGraph) <
      (connectedInducedSubgraphCount (subdividedStarGraph 6)) :=
  connectedInducedSubgraphCount_lt_subdividedStarGraph_of_pendantVertexCount
    connected_doubleStarTwoTwoGraph (by omega) (Nat.card_fin 6)
    pendantVertexCount_doubleStarTwoTwoGraph
    not_nonempty_iso_doubleStarTwoTwoGraph_subdividedStarGraph


end ConcreteWitnessFin6

end Papers.arxiv_2303_01964
