module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Matthew Cassar, Josef Lauri,
   Christina Zarb, "The Feasibility Problem -- the family ${\cal F}$$(G)$ of all induced
   $G$-free graphs", arXiv:2311.01082, https://arxiv.org/abs/2311.01082. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.Cochromatic
public import Papers.arxiv_2311_01082.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# The Feasibility Problem for Induced $G$-Free Graphs: $\{K_3, K_2\}$-Elimination

Formalization of Section 2.3 of `inducedGfree3.tex`
(`arXiv:2311.01082`), proved under standard Lean axioms: the $\{K_3, K_2\}$-packing lemma, the
elimination graph family `qGraph`, exact edge-count formulas and full range coverage
$[0, \binom{n}{2}]$, and induced-$H(p, q, r)$-freeness yielding feasibility of
$\mathcal{F}(H(p, q, r))$ for $p \ge 4$ and $2 \le q \le p - 2$.

## Main declarations

- **$\{K_3, K_2\}$-packing**: `exists_k3_k2_packing`, `exists_disjCliques_sum_contained`,
  `exists_k3_k2_subgraph`.
- **Elimination graph `qGraph`**: `qGraph`, `qGraph_def`, `instDecidableRelQGraph`, `qGraph_adj`,
  `qGraph_adj_inl`, `qGraph_adj_inr`, `qGraph_adj_inl_inr`, `qGraph_adj_inr_inl`,
  `card_edgeFinset_compl_qGraph_zero`, `card_edgeFinset_qGraph`, `natCard_edgeSet_qGraph`,
  `exists_qGraph_sub_edges`, `exists_qGraph_card_eq`.
- **Induced-$H(p, q, r)$-freeness and feasibility**: `qGraph_isInducedSubgraphFree_hGraph`,
  `isFeasible_inducedFreeClass_hGraph_of_two_le`.

## Source correspondence

Corresponds to `inducedGfree3.tex`, Section 2.3:
- `\label{K3K2}`: `exists_k3_k2_packing`, `exists_disjCliques_sum_contained`,
  `exists_k3_k2_subgraph`.
- Construction of $Q(p, r, x, y) = (K_p \setminus (x K_3 \cup y K_2)) \cup \overline{K_r}$ and
  edge-count coverage: `qGraph`, `card_edgeFinset_qGraph`, `natCard_edgeSet_qGraph`,
  `exists_qGraph_sub_edges`, `exists_qGraph_card_eq`.
- `{K_3, K_2}`-elimination lemma: `qGraph_isInducedSubgraphFree_hGraph`,
  `isFeasible_inducedFreeClass_hGraph_of_two_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_01082

open Finset SimpleGraph

/-! ### 1. The $\{K_3, K_2\}$-Packing Lemma -/

section Packing

/-- Arithmetic `{K_3, K_2}`-packing lemma: for `n ≥ 2` and `t ≤ n - 2`, there exist
`x, y : ℕ` with `3 * x + y = t` and `3 * x + 2 * y ≤ n`. -/
theorem exists_k3_k2_packing {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n - 2) :
    ∃ x y : ℕ, 3 * x + y = t ∧ 3 * x + 2 * y ≤ n :=
  ⟨t / 3, t % 3, by omega, by omega⟩

/-- For any `n, x, y : ℕ` with `3 * x + 2 * y ≤ n`, the disjoint union
`disjCliques x 3 ⊕g disjCliques y 2` embeds as a subgraph of `(⊤ : SimpleGraph (Fin n))`. -/
theorem exists_disjCliques_sum_contained {n x y : ℕ} (h : 3 * x + 2 * y ≤ n) :
    (disjCliques x 3 ⊕g disjCliques y 2) ⊑ (⊤ : SimpleGraph (Fin n)) := by
  rw [isContained_top_iff]
  let e₁ : Fin x × Fin 3 ⊕ Fin y × Fin 2 ≃ Fin (x * 3 + y * 2) :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  exact ⟨e₁.toEmbedding.trans (Fin.castLEEmb (by omega))⟩

/-- Subgraph `{K_3, K_2}`-packing lemma: for `n ≥ 2` and `t ≤ n - 2`, there exist `x, y : ℕ`
with `3 * x + y = t` such that `disjCliques x 3 ⊕g disjCliques y 2` is a subgraph of
`(⊤ : SimpleGraph (Fin n))`. -/
theorem exists_k3_k2_subgraph {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n - 2) :
    ∃ x y : ℕ, 3 * x + y = t ∧
      (disjCliques x 3 ⊕g disjCliques y 2) ⊑ (⊤ : SimpleGraph (Fin n)) :=
  let ⟨x, y, hxy, hle⟩ := exists_k3_k2_packing hn ht
  ⟨x, y, hxy, exists_disjCliques_sum_contained hle⟩

end Packing

/-! ### 2. The Elimination Graph `qGraph` and Edge-Count Coverage -/

section QGraph

/-- The elimination graph $Q(p, r, x, y) = (K_p \setminus (x K_3 \cup y K_2)) \cup \overline{K_r}$
on `Fin p ⊕ Fin r`: `Fin r` is isolated, and two distinct vertices `i, j : Fin p` are adjacent
iff they neither lie in the same deleted `K_3` block (`< 3 * x`, same `· / 3`) nor in the same
deleted `K_2` block (`[3 * x, 3 * x + 2 * y)`, same `(· - 3 * x) / 2`). -/
def qGraph (p r x y : ℕ) : SimpleGraph (Fin p ⊕ Fin r) where
  Adj
    | .inl i, .inl j =>
        i ≠ j ∧
          ¬ (i.val < 3 * x ∧ j.val < 3 * x ∧ i.val / 3 = j.val / 3) ∧
          ¬ (3 * x ≤ i.val ∧ i.val < 3 * x + 2 * y ∧
             3 * x ≤ j.val ∧ j.val < 3 * x + 2 * y ∧
             (i.val - 3 * x) / 2 = (j.val - 3 * x) / 2)
    | _, _ => False
  symm.symm
    | .inl _, .inl _ => fun h ↦
        ⟨h.1.symm,
          fun h3 ↦ h.2.1 ⟨h3.2.1, h3.1, h3.2.2.symm⟩,
          fun h2 ↦ h.2.2 ⟨h2.2.2.1, h2.2.2.2.1, h2.1, h2.2.1, h2.2.2.2.2.symm⟩⟩
    | .inl _, .inr _ => False.elim
    | .inr _, .inl _ => False.elim
    | .inr _, .inr _ => False.elim
  loopless := ⟨fun | .inl _ => fun h ↦ h.1 rfl | .inr _ => False.elim⟩

/-- Definitional unfolding of `qGraph` adjacency. -/
lemma qGraph_def (p r x y : ℕ) (u v : Fin p ⊕ Fin r) :
    (qGraph p r x y).Adj u v ↔ match u, v with
      | .inl i, .inl j =>
          i ≠ j ∧
            ¬ (i.val < 3 * x ∧ j.val < 3 * x ∧ i.val / 3 = j.val / 3) ∧
            ¬ (3 * x ≤ i.val ∧ i.val < 3 * x + 2 * y ∧
               3 * x ≤ j.val ∧ j.val < 3 * x + 2 * y ∧
               (i.val - 3 * x) / 2 = (j.val - 3 * x) / 2)
      | _, _ => False := by
  cases u <;> cases v <;> rfl

/-- Decidable adjacency instance for `qGraph`. -/
instance instDecidableRelQGraph (p r x y : ℕ) : DecidableRel (qGraph p r x y).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable
      (i ≠ j ∧
        ¬ (i.val < 3 * x ∧ j.val < 3 * x ∧ i.val / 3 = j.val / 3) ∧
        ¬ (3 * x ≤ i.val ∧ i.val < 3 * x + 2 * y ∧
           3 * x ≤ j.val ∧ j.val < 3 * x + 2 * y ∧
           (i.val - 3 * x) / 2 = (j.val - 3 * x) / 2)))
  | .inl _, .inr _ => isFalse id
  | .inr _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

/-- General adjacency characterization for `qGraph`. -/
lemma qGraph_adj (p r x y : ℕ) (u v : Fin p ⊕ Fin r) :
    (qGraph p r x y).Adj u v ↔
      ∃ (i j : Fin p), u = .inl i ∧ v = .inl j ∧ i ≠ j ∧
        ¬ (i.val < 3 * x ∧ j.val < 3 * x ∧ i.val / 3 = j.val / 3) ∧
        ¬ (3 * x ≤ i.val ∧ i.val < 3 * x + 2 * y ∧
           3 * x ≤ j.val ∧ j.val < 3 * x + 2 * y ∧
           (i.val - 3 * x) / 2 = (j.val - 3 * x) / 2) := by
  cases u <;> cases v <;> simp [qGraph_def]

/-- Adjacency in `qGraph p r x y` between two left-component vertices. -/
@[simp, grind =] lemma qGraph_adj_inl (p r x y : ℕ) (i j : Fin p) :
    (qGraph p r x y).Adj (.inl i) (.inl j) ↔
      i ≠ j ∧
        ¬ (i.val < 3 * x ∧ j.val < 3 * x ∧ i.val / 3 = j.val / 3) ∧
        ¬ (3 * x ≤ i.val ∧ i.val < 3 * x + 2 * y ∧
           3 * x ≤ j.val ∧ j.val < 3 * x + 2 * y ∧
           (i.val - 3 * x) / 2 = (j.val - 3 * x) / 2) := Iff.rfl

/-- Right-component vertices in `qGraph p r x y` have no edges between them. -/
@[simp] lemma qGraph_adj_inr (p r x y : ℕ) (i j : Fin r) :
    ¬ (qGraph p r x y).Adj (.inr i) (.inr j) := id

/-- Left-component and right-component vertices in `qGraph p r x y` are never adjacent. -/
@[simp] lemma qGraph_adj_inl_inr (p r x y : ℕ) (i : Fin p) (j : Fin r) :
    ¬ (qGraph p r x y).Adj (.inl i) (.inr j) := id

/-- Right-component and left-component vertices in `qGraph p r x y` are never adjacent. -/
@[simp] lemma qGraph_adj_inr_inl (p r x y : ℕ) (i : Fin r) (j : Fin p) :
    ¬ (qGraph p r x y).Adj (.inr i) (.inl j) := id

private lemma natCard_edgeSet_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    Nat.card (G ⊕g H).edgeSet = Nat.card G.edgeSet + Nat.card H.edgeSet := by
  rw [Nat.card_congr (edgeSetSumEquiv (G := G) (H := H)), Nat.card_sum]

private lemma two_mul_card_edgeFinset_disjCliques (n l : ℕ) :
    2 * #(disjCliques n l).edgeFinset = n * l * (l - 1) := by
  rw [← sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ v : Fin n × Fin l, (disjCliques n l).degree v = l - 1 := by
    rintro ⟨i, j⟩
    have hnb : (disjCliques n l).neighborFinset (i, j) =
        (Finset.univ.erase j).image (fun j' ↦ (i, j')) := by
      ext ⟨a, b⟩
      simp only [mem_neighborFinset, disjCliques_adj, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true, Prod.ext_iff]
      constructor
      · rintro ⟨rfl, hjb⟩
        exact ⟨b, hjb.symm, rfl, rfl⟩
      · rintro ⟨b', hjb', rfl, rfl⟩
        exact ⟨rfl, hjb'.symm⟩
    rw [degree, hnb, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  simp [hdeg, Fintype.card_prod, Fintype.card_fin, mul_assoc]

private def qGraphIsoSumBot (p r x y : ℕ) :
    qGraph p r x y ≃g qGraph p 0 x y ⊕g (⊥ : SimpleGraph (Fin r)) where
  toEquiv := Equiv.sumCongr (Equiv.sumEmpty (Fin p) (Fin 0)).symm (Equiv.refl (Fin r))
  map_rel_iff' {u v} := by
    rcases u with i | j <;> rcases v with k | l <;>
      simp [Equiv.sumEmpty]

private def complQGraphZeroIso {p x y : ℕ} (h : 3 * x + 2 * y ≤ p) :
    ((disjCliques x 3 ⊕g disjCliques y 2) ⊕g
        (⊥ : SimpleGraph (Fin (p - (3 * x + 2 * y))))) ≃g
      (qGraph p 0 x y)ᶜ :=
  let e₁ : Fin x × Fin 3 ⊕ Fin y × Fin 2 ≃ Fin (x * 3 + y * 2) :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  let e₂ : (Fin x × Fin 3 ⊕ Fin y × Fin 2) ⊕ Fin (p - (3 * x + 2 * y)) ≃ Fin p :=
    (Equiv.sumCongr e₁ (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (by omega)))
  { toEquiv := e₂.trans (Equiv.sumEmpty (Fin p) (Fin 0)).symm
    map_rel_iff' := fun {u v} ↦ by
      simp only [Equiv.trans_apply, Equiv.sumEmpty_symm_apply, compl_adj, ne_eq,
        Sum.inl.injEq, qGraph_adj_inl]
      have hval : ∀ z : (Fin x × Fin 3 ⊕ Fin y × Fin 2) ⊕ Fin (p - (3 * x + 2 * y)),
          (e₂ z).val = match z with
            | .inl (.inl (k, a)) => a.1 + 3 * k.1
            | .inl (.inr (m, b)) => x * 3 + (b.1 + 2 * m.1)
            | .inr c => x * 3 + y * 2 + c.1 := by
        rintro ((⟨k, a⟩ | ⟨m, b⟩) | c) <;>
          simp [e₂, e₁, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      rcases u with (⟨k₁, a₁⟩ | ⟨m₁, b₁⟩) | c₁ <;>
        rcases v with (⟨k₂, a₂⟩ | ⟨m₂, b₂⟩) | c₂ <;>
        simp only [sum_adj, bot_adj, disjCliques_adj, Fin.ext_iff, hval]
      · constructor
        · rintro ⟨hne, hnot⟩
          have hbad : (a₁.1 + 3 * k₁.1) < 3 * x ∧ (a₂.1 + 3 * k₂.1) < 3 * x ∧
              (a₁.1 + 3 * k₁.1) / 3 = (a₂.1 + 3 * k₂.1) / 3 := by
            by_contra h3
            exact hnot ⟨hne, h3, fun h2 ↦ by omega⟩
          have hk : k₁.1 = k₂.1 := by omega
          exact ⟨hk, fun ha ↦ hne (by omega)⟩
        · rintro ⟨hk, ha⟩
          refine ⟨by omega, fun ⟨_, h3, _⟩ ↦ h3 ⟨by omega, by omega, by omega⟩⟩
      · exact ⟨fun ⟨hne, hnot⟩ ↦ hnot ⟨hne, fun h3 ↦ by omega, fun h2 ↦ by omega⟩, False.elim⟩
      · exact ⟨fun ⟨hne, hnot⟩ ↦ hnot ⟨hne, fun h3 ↦ by omega, fun h2 ↦ by omega⟩, False.elim⟩
      · exact ⟨fun ⟨hne, hnot⟩ ↦ hnot ⟨hne, fun h3 ↦ by omega, fun h2 ↦ by omega⟩, False.elim⟩
      · constructor
        · rintro ⟨hne, hnot⟩
          have hbad : 3 * x ≤ x * 3 + (b₁.1 + 2 * m₁.1) ∧
              x * 3 + (b₁.1 + 2 * m₁.1) < 3 * x + 2 * y ∧
              3 * x ≤ x * 3 + (b₂.1 + 2 * m₂.1) ∧
              x * 3 + (b₂.1 + 2 * m₂.1) < 3 * x + 2 * y ∧
              (x * 3 + (b₁.1 + 2 * m₁.1) - 3 * x) / 2 =
                (x * 3 + (b₂.1 + 2 * m₂.1) - 3 * x) / 2 := by
            by_contra h2
            exact hnot ⟨hne, fun h3 ↦ by omega, h2⟩
          have hm : m₁.1 = m₂.1 := by omega
          exact ⟨hm, fun hb ↦ hne (by omega)⟩
        · rintro ⟨hm, hb⟩
          refine ⟨by omega, fun ⟨_, _, h2⟩ ↦ h2 ⟨by omega, by omega, by omega, by omega, by omega⟩⟩
      · exact ⟨fun ⟨hne, hnot⟩ ↦ hnot ⟨hne, fun h3 ↦ by omega, fun h2 ↦ by omega⟩, False.elim⟩
      · exact ⟨fun ⟨hne, hnot⟩ ↦ hnot ⟨hne, fun h3 ↦ by omega, fun h2 ↦ by omega⟩, False.elim⟩
      · exact ⟨fun ⟨hne, hnot⟩ ↦ hnot ⟨hne, fun h3 ↦ by omega, fun h2 ↦ by omega⟩, False.elim⟩
      · exact ⟨fun ⟨hne, hnot⟩ ↦ hnot ⟨hne, fun h3 ↦ by omega, fun h2 ↦ by omega⟩, False.elim⟩ }

/-- When `3 * x + 2 * y ≤ p`, the complement `(qGraph p 0 x y)ᶜ` has `3 * x + y` edges. -/
theorem card_edgeFinset_compl_qGraph_zero {p x y : ℕ} (h : 3 * x + 2 * y ≤ p) :
    #(qGraph p 0 x y)ᶜ.edgeFinset = 3 * x + y := by
  classical
  rw [← card_edgeSet, ← Nat.card_eq_fintype_card,
    Nat.card_congr (complQGraphZeroIso h).symm.mapEdgeSet]
  rw [natCard_edgeSet_sum, natCard_edgeSet_sum]
  have hbot : Nat.card (⊥ : SimpleGraph (Fin (p - (3 * x + 2 * y)))).edgeSet = 0 := by
    rw [Nat.card_eq_fintype_card, card_edgeSet, edgeFinset_bot, Finset.card_empty]
  have hx : Nat.card (disjCliques x 3).edgeSet = 3 * x := by
    rw [Nat.card_eq_fintype_card, card_edgeSet]
    have h2 := two_mul_card_edgeFinset_disjCliques x 3
    omega
  have hy : Nat.card (disjCliques y 2).edgeSet = y := by
    rw [Nat.card_eq_fintype_card, card_edgeSet]
    have h2 := two_mul_card_edgeFinset_disjCliques y 2
    omega
  rw [hx, hy, hbot, add_zero]

/-- When `3 * x + 2 * y ≤ p`, `qGraph p r x y` has `p.choose 2 - (3 * x + y)` edges. -/
theorem card_edgeFinset_qGraph {p r x y : ℕ} (h : 3 * x + 2 * y ≤ p) :
    #(qGraph p r x y).edgeFinset = p.choose 2 - (3 * x + y) := by
  classical
  rw [← card_edgeSet, ← Nat.card_eq_fintype_card,
    Nat.card_congr (qGraphIsoSumBot p r x y).mapEdgeSet, natCard_edgeSet_sum]
  have hbot : Nat.card (⊥ : SimpleGraph (Fin r)).edgeSet = 0 := by
    rw [Nat.card_eq_fintype_card, card_edgeSet, edgeFinset_bot, Finset.card_empty]
  rw [hbot, add_zero, Nat.card_eq_fintype_card, card_edgeSet]
  have hc := card_edgeFinset_compl (qGraph p 0 x y)
  have hle := (qGraph p 0 x y).card_edgeFinset_le_card_choose_two
  rw [card_edgeFinset_compl_qGraph_zero h] at hc
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_zero] at hc hle
  omega

/-- When `3 * x + 2 * y ≤ p`, `Nat.card (qGraph p r x y).edgeSet = p.choose 2 - (3 * x + y)`. -/
theorem natCard_edgeSet_qGraph {p r x y : ℕ} (h : 3 * x + 2 * y ≤ p) :
    Nat.card (qGraph p r x y).edgeSet = p.choose 2 - (3 * x + y) := by
  classical
  rw [Nat.card_eq_fintype_card, card_edgeSet, card_edgeFinset_qGraph h]

/-- For `n ≥ 2` and `t ≤ n - 2`, there exist `x, y : ℕ` with `3 * x + 2 * y ≤ n` such that
`qGraph n 0 x y` has `n.choose 2 - t` edges. -/
theorem exists_qGraph_sub_edges {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n - 2) :
    ∃ x y : ℕ, 3 * x + 2 * y ≤ n ∧ #(qGraph n 0 x y).edgeFinset = n.choose 2 - t := by
  obtain ⟨x, y, hxy, hle⟩ := exists_k3_k2_packing hn ht
  exact ⟨x, y, hle, by rw [card_edgeFinset_qGraph hle, hxy]⟩

/-- Full edge-count coverage of the `{K_3, K_2}`-elimination process: for every `n ≥ 1` and
`m ≤ n.choose 2`, there exist `p, r, x, y : ℕ` with `p + r = n`, `3 * x + 2 * y ≤ p`, and
`#(qGraph p r x y).edgeFinset = m`. -/
theorem exists_qGraph_card_eq {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n.choose 2) :
    ∃ p r x y : ℕ, p + r = n ∧ 3 * x + 2 * y ≤ p ∧ #(qGraph p r x y).edgeFinset = m := by
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨0, n, 0, 0, zero_add n, by omega, by simp [card_edgeFinset_qGraph]⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1
      simp at hm
      omega
    let S : Finset ℕ := (Finset.Icc 2 n).filter (fun k ↦ m ≤ k.choose 2)
    have hSne : S.Nonempty := ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2, le_rfl⟩, hm⟩⟩
    let p : ℕ := S.min' hSne
    have hp_mem : p ∈ S := Finset.min'_mem S hSne
    have hp_icc : p ∈ Finset.Icc 2 n := (Finset.mem_filter.mp hp_mem).1
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp_icc).1
    have hpn : p ≤ n := (Finset.mem_Icc.mp hp_icc).2
    have hmp : m ≤ p.choose 2 := (Finset.mem_filter.mp hp_mem).2
    have hpred_lt : (p - 1).choose 2 < m := by
      by_cases hp_eq2 : p = 2
      · simp [hp_eq2, hm_pos]
      · have hp3 : 3 ≤ p := by omega
        have hnot : p - 1 ∉ S := fun hmem ↦ by
          have := Finset.min'_le S (p - 1) hmem
          omega
        simp only [S, Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hnot
        exact hnot ⟨by omega, by omega⟩
    have hchoose : p.choose 2 = (p - 1).choose 2 + (p - 1) := by
      let k := p - 1
      have hk : p = k + 1 := by omega
      rw [hk, Nat.choose_succ_succ, Nat.choose_one_right]
      change k + k.choose 2 = k.choose 2 + k
      omega
    have ht : p.choose 2 - m ≤ p - 2 := by omega
    obtain ⟨x, y, hxy, hle⟩ := exists_k3_k2_packing hp2 ht
    refine ⟨p, n - p, x, y, by omega, hle, ?_⟩
    rw [card_edgeFinset_qGraph hle, hxy]
    omega

end QGraph

/-! ### 3. `{K_3, K_2}`-Elimination and Feasibility of $H(p, q, r)$ -/

section Elimination

private lemma qGraph_not_adj_trans {p r x y : ℕ} {a₀ a₁ a₂ : Fin p}
    (h₀₁ : a₀ ≠ a₁) (h₀₂ : a₀ ≠ a₂)
    (hna₁ : ¬ (qGraph p r x y).Adj (.inl a₀) (.inl a₁))
    (hna₂ : ¬ (qGraph p r x y).Adj (.inl a₀) (.inl a₂)) :
    ¬ (qGraph p r x y).Adj (.inl a₁) (.inl a₂) := by
  rw [qGraph_adj_inl] at hna₁ hna₂
  have hna₁' : (a₀.val < 3 * x ∧ a₁.val < 3 * x ∧ a₀.val / 3 = a₁.val / 3) ∨
      (3 * x ≤ a₀.val ∧ a₀.val < 3 * x + 2 * y ∧ 3 * x ≤ a₁.val ∧ a₁.val < 3 * x + 2 * y ∧
        (a₀.val - 3 * x) / 2 = (a₁.val - 3 * x) / 2) := by
    by_contra h
    rw [not_or] at h
    exact hna₁ ⟨h₀₁, h.1, h.2⟩
  have hna₂' : (a₀.val < 3 * x ∧ a₂.val < 3 * x ∧ a₀.val / 3 = a₂.val / 3) ∨
      (3 * x ≤ a₀.val ∧ a₀.val < 3 * x + 2 * y ∧ 3 * x ≤ a₂.val ∧ a₂.val < 3 * x + 2 * y ∧
        (a₀.val - 3 * x) / 2 = (a₂.val - 3 * x) / 2) := by
    by_contra h
    rw [not_or] at h
    exact hna₂ ⟨h₀₂, h.1, h.2⟩
  intro hadj
  rw [qGraph_adj_inl] at hadj
  rcases hna₁' with h1 | h1 <;> rcases hna₂' with h2 | h2
  · exact hadj.2.1 ⟨h1.2.1, h2.2.1, h1.2.2.symm.trans h2.2.2⟩
  · omega
  · omega
  · exact hadj.2.2 ⟨h1.2.2.1, h1.2.2.2.1, h2.2.2.1, h2.2.2.2.1,
      h1.2.2.2.2.symm.trans h2.2.2.2.2⟩

/-- Every elimination graph `qGraph p' r' x y` is induced-`H(p, q, r)`-free whenever `4 ≤ p`,
`2 ≤ q`, and `q ≤ p - 2`. -/
theorem qGraph_isInducedSubgraphFree_hGraph (p' r' x y : ℕ) {p q r : ℕ}
    (hp : 4 ≤ p) (hq2 : 2 ≤ q) (hq : q ≤ p - 2) :
    (qGraph p' r' x y).IsInducedSubgraphFree (hGraph p q r) := by
  rw [isInducedSubgraphFree_iff, isEmpty_iff]
  intro f
  let u₀ : Fin p ⊕ Fin r := .inl ⟨0, by omega⟩
  let u₁ : Fin p ⊕ Fin r := .inl ⟨1, by omega⟩
  let u₂ : Fin p ⊕ Fin r := .inl ⟨2, by omega⟩
  let u₃ : Fin p ⊕ Fin r := .inl ⟨p - 1, by omega⟩
  have h03 : (hGraph p q r).Adj u₀ u₃ := by
    simp only [u₀, u₃, hGraph_adj_inl, ne_eq, Fin.ext_iff]
    refine ⟨by omega, fun hbad ↦ by rcases hbad with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega⟩
  have h12 : (hGraph p q r).Adj u₁ u₂ := by
    simp only [u₁, u₂, hGraph_adj_inl, ne_eq, Fin.ext_iff]
    refine ⟨by omega, fun hbad ↦ by rcases hbad with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega⟩
  have hn01 : ¬ (hGraph p q r).Adj u₀ u₁ := by
    simp only [u₀, u₁, hGraph_adj_inl, not_and, not_not]
    intro _
    exact Or.inl ⟨trivial, by omega, by omega⟩
  have hn02 : ¬ (hGraph p q r).Adj u₀ u₂ := by
    simp only [u₀, u₂, hGraph_adj_inl, not_and, not_not]
    intro _
    exact Or.inl ⟨trivial, by omega, by omega⟩
  have hf03 : (qGraph p' r' x y).Adj (f u₀) (f u₃) := f.map_rel_iff.mpr h03
  have hf12 : (qGraph p' r' x y).Adj (f u₁) (f u₂) := f.map_rel_iff.mpr h12
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin p', f u₀ = .inl a₀ := by
    cases h : f u₀ with
    | inl a₀ => exact ⟨a₀, rfl⟩
    | inr b₀ =>
      rw [h] at hf03
      cases h3 : f u₃ with
      | inl _ => rw [h3] at hf03; exact absurd hf03 (qGraph_adj_inr_inl p' r' x y _ _)
      | inr _ => rw [h3] at hf03; exact absurd hf03 (qGraph_adj_inr p' r' x y _ _)
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : Fin p', f u₁ = .inl a₁ := by
    cases h : f u₁ with
    | inl a₁ => exact ⟨a₁, rfl⟩
    | inr b₁ =>
      rw [h] at hf12
      cases h2 : f u₂ with
      | inl _ => rw [h2] at hf12; exact absurd hf12 (qGraph_adj_inr_inl p' r' x y _ _)
      | inr _ => rw [h2] at hf12; exact absurd hf12 (qGraph_adj_inr p' r' x y _ _)
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : Fin p', f u₂ = .inl a₂ := by
    cases h : f u₂ with
    | inl a₂ => exact ⟨a₂, rfl⟩
    | inr b₂ =>
      rw [ha₁, h] at hf12
      exact absurd hf12 (qGraph_adj_inl_inr p' r' x y _ _)
  have h01_ne : a₀ ≠ a₁ := fun h ↦ by
    have hinj := f.injective (ha₀.trans (congrArg Sum.inl h |>.trans ha₁.symm))
    simp [u₀, u₁, Fin.ext_iff] at hinj
  have h02_ne : a₀ ≠ a₂ := fun h ↦ by
    have hinj := f.injective (ha₀.trans (congrArg Sum.inl h |>.trans ha₂.symm))
    simp [u₀, u₂, Fin.ext_iff] at hinj
  have hna₀₁ : ¬ (qGraph p' r' x y).Adj (.inl a₀) (.inl a₁) := by
    rw [← ha₀, ← ha₁, f.map_rel_iff]
    exact hn01
  have hna₀₂ : ¬ (qGraph p' r' x y).Adj (.inl a₀) (.inl a₂) := by
    rw [← ha₀, ← ha₂, f.map_rel_iff]
    exact hn02
  have hadj₁₂ : (qGraph p' r' x y).Adj (.inl a₁) (.inl a₂) := by
    rw [← ha₁, ← ha₂]
    exact hf12
  exact qGraph_not_adj_trans h01_ne h02_ne hna₀₁ hna₀₂ hadj₁₂

/-- Feasibility of `inducedFreeClass (hGraph p q r)` via `{K_3, K_2}`-elimination whenever
`4 ≤ p`, `2 ≤ q`, and `q ≤ p - 2`. -/
theorem isFeasible_inducedFreeClass_hGraph_of_two_le {p q r : ℕ}
    (hp : 4 ≤ p) (hq2 : 2 ≤ q) (hq : q ≤ p - 2) :
    IsFeasible (inducedFreeClass (hGraph p q r)) := by
  intro n hn m hm
  obtain ⟨p', r', x, y, hpr, _, hedge⟩ := exists_qGraph_card_eq hn hm
  refine ⟨Fin p' ⊕ Fin r', inferInstance, qGraph p' r' x y, ?_, ?_, ?_⟩
  · simp [Fintype.card_sum, hpr]
  · rw [inducedFreeClass_apply]
    exact qGraph_isInducedSubgraphFree_hGraph p' r' x y hp hq2 hq
  · classical
    rw [Nat.card_eq_fintype_card, card_edgeSet, hedge]

end Elimination

end Papers.arxiv_2311_01082
