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

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Papers.arxiv_2311_01082.Basic
public import Papers.arxiv_2311_01082.FurtherResults

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# The Feasibility Problem for Induced $G$-Free Graphs: Extremal Bounds and Errata Witnesses

Formalization of the $K_k \setminus K_2$ and $K_2 \cup (k - 2) K_1$ extremal feasibility bounds in
Section 4 of `inducedGfree3.tex` (`arXiv:2311.01082`), the empty
infeasible-set Turán boundary from Section 1, and compiling counterexamples for source
discrepancies,
proved under standard Lean axioms:

1. **Disjoint unions of cliques and $K_k \setminus K_2$**: for $k \ge 3$, every induced-$P_3$-free
   graph is induced-$(K_k \setminus K_2)$-free.
2. **Upper and lower bounds for $K_k \setminus K_2$ and $K_2 \cup (k - 2) K_1$**: exact value
   $F(n, \mathcal{F}(K_k \setminus K_2)) = \binom{n}{2} - 1$ for $n \ge k \ge 3$; the
   universal-clique embedding lemma when $1 \le t$ and $k - 2 \le n - 2t$; non-feasibility of
   $\binom{n}{2} - \lfloor (n - k + 2)/2 \rfloor \le m \le \binom{n}{2} - 1$; and bounds
   $f(n, \mathcal{F}(K_k \setminus K_2)) \le \binom{n}{2} - \lfloor (n - k + 2)/2 \rfloor$ and
   $F(n, \mathcal{F}(K_2 \cup (k - 2) K_1)) \ge \lfloor (n - k + 2)/2 \rfloor$.
3. **Empty-infeasible Turán boundary and errata witnesses**: `extremalNumber_eq_choose_two_of_empty`
   for empty infeasible edge sets, and the bipartite witness
   `completeBipartiteGraph (Fin 2) (Fin 3)` disproving the reversed inequality
   $n - 2t \le k - 2$ printed in Section 4.

## Main declarations

- `inducedFreeClass_pathGraph_three_subset_cliqueMinusEdge`,
  `cliqueMinusEdge_isIndContained_of_edgeFinset_eq`,
  `maxInfeasibleEdges_cliqueMinusEdge`, `not_isFeasiblePair_cliqueMinusEdge_of_range`,
  `minInfeasibleEdges_cliqueMinusEdge_le`, `complCliqueMinusEdgeIso`,
  `le_maxInfeasibleEdges_compl_cliqueMinusEdge`.
- `extremalNumber_eq_choose_two_of_empty`, `completeBipartite_two_three_counterexample`.

## Source correspondence

Corresponds to `inducedGfree3.tex`:
- Section 1 (line 82): `extremalNumber_eq_choose_two_of_empty`.
- Section 4 (lines 423–431): `inducedFreeClass_pathGraph_three_subset_cliqueMinusEdge`,
  `maxInfeasibleEdges_cliqueMinusEdge`, `cliqueMinusEdge_isIndContained_of_edgeFinset_eq`,
  `not_isFeasiblePair_cliqueMinusEdge_of_range`, `minInfeasibleEdges_cliqueMinusEdge_le`,
  `le_maxInfeasibleEdges_compl_cliqueMinusEdge`.

## Formalization Notes

- Section 4 (line 430): the paper writes $n - 2t \le k - 2$ where the proof requires
  $n - 2t \ge k - 2$ (yielding $t \le \lfloor (n - k + 2)/2 \rfloor$); the witness
  `completeBipartite_two_three_counterexample` ($K_{2,3}$ with $n = 5$, $k = 4$, $t = 4$)
  satisfies $n - 2t \le k - 2$ yet is induced-$(K_4 \setminus K_2)$-free.
-/

public section

namespace Papers.arxiv_2311_01082

open Finset SimpleGraph

/-! ### 1. Bounds on $f(n, \mathcal{F}(K_k \setminus K_2))$ and
$F(n, \mathcal{F}(K_2 \cup (k-2)K_1))$ -/

section CliqueMinusEdgeBounds

/-- For `3 ≤ k`, every induced-$P_3$-free graph is induced-$(K_k \setminus K_2)$-free. -/
theorem inducedFreeClass_pathGraph_three_subset_cliqueMinusEdge {k : ℕ} (hk : 3 ≤ k) :
    (inducedFreeClass (SimpleGraph.pathGraph 3)).Subset
      (inducedFreeClass (cliqueMinusEdge k)) := by
  have hsub : SimpleGraph.pathGraph 3 ⊴ cliqueMinusEdge k := by
    let f : Fin 3 → Fin k := fun
      | 0 => ⟨0, by omega⟩
      | 1 => ⟨2, by omega⟩
      | 2 => ⟨1, by omega⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [f, Fin.ext_iff] at hab ⊢
    refine ⟨⟨⟨f, hf_inj⟩, fun {a b} ↦ ?_⟩⟩
    fin_cases a <;> fin_cases b <;>
      simp [f, cliqueMinusEdge_adj, pathGraph_adj, Fin.ext_iff]
  intro V G hfree
  exact hfree.mono_right hsub

private lemma compl_edgeFinset_card_eq {n t : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (ht : t ≤ n.choose 2) (hG : #G.edgeFinset = n.choose 2 - t) :
    #Gᶜ.edgeFinset = t := by
  classical
  have hle := G.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin] at hle
  rw [card_edgeFinset_compl, Fintype.card_fin, hG]
  omega

/-- Universal-clique embedding lemma: if `2 ≤ k`, `1 ≤ t`, `t ≤ n.choose 2`,
`k - 2 ≤ n - 2 * t`, and `G : SimpleGraph (Fin n)` has `n.choose 2 - t` edges, then
`cliqueMinusEdge k ⊴ G`. -/
theorem cliqueMinusEdge_isIndContained_of_edgeFinset_eq {k t n : ℕ} (hk : 2 ≤ k) (ht1 : 1 ≤ t)
    (ht2 : t ≤ n.choose 2) (hnt : k - 2 ≤ n - 2 * t)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : #G.edgeFinset = n.choose 2 - t) :
    cliqueMinusEdge k ⊴ G := by
  classical
  have hc_card : #Gᶜ.edgeFinset = t := compl_edgeFinset_card_eq ht2 hG
  have hc_pos : 0 < #Gᶜ.edgeFinset := by omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hc_pos
  induction e using Sym2.ind with | _ x y
  have he_adj : Gᶜ.Adj x y := (mem_edgeFinset.mp he)
  have hne_xy : x ≠ y := Gᶜ.ne_of_adj he_adj
  have hna_xy : ¬ G.Adj x y := by rw [compl_adj] at he_adj; exact he_adj.2
  let S : Finset (Fin n) := Finset.univ.filter fun v ↦ 0 < Gᶜ.degree v
  have hS_le : S.card ≤ 2 * t := by
    calc S.card = ∑ _v ∈ S, 1 := by simp
      _ ≤ ∑ v ∈ S, Gᶜ.degree v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v : Fin n, Gᶜ.degree v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = 2 * #Gᶜ.edgeFinset := sum_degrees_eq_twice_card_edges Gᶜ
      _ = 2 * t := by rw [hc_card]
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x,
    Finset.card_pos.mpr ⟨y, (mem_neighborFinset Gᶜ x y).mpr he_adj⟩⟩
  have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y,
    Finset.card_pos.mpr ⟨x, (mem_neighborFinset Gᶜ y x).mpr he_adj.symm⟩⟩
  have hrest_card : k - 2 ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrest_card
  let eT : Fin (k - 2) ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
  have hT_not_xy : ∀ z ∈ T, z ≠ x ∧ z ≠ y := by
    intro z hz
    have hz_sdiff := hTsub hz
    have hzS : z ∉ S := (Finset.mem_sdiff.mp hz_sdiff).2
    exact ⟨fun h ↦ hzS (h ▸ hxS), fun h ↦ hzS (h ▸ hyS)⟩
  have hT_univ : ∀ z ∈ T, ∀ w : Fin n, z ≠ w → G.Adj z w := by
    intro z hz w hzw
    have hzS : z ∉ S := (Finset.mem_sdiff.mp (hTsub hz)).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hzS
    have hna_c : ¬ Gᶜ.Adj z w := fun h ↦ by
      have hpos : 0 < Gᶜ.degree z :=
        Finset.card_pos.mpr ⟨w, (mem_neighborFinset Gᶜ z w).mpr h⟩
      omega
    by_contra hnot
    apply hna_c
    rw [compl_adj]
    exact ⟨hzw, hnot⟩
  let f : Fin k → Fin n := fun i ↦
    if h0 : i.val = 0 then x
    else if h1 : i.val = 1 then y
    else (eT ⟨i.val - 2, by have hi := i.isLt; omega⟩).1
  have hf_0 : f ⟨0, by omega⟩ = x := by simp [f]
  have hf_1 : f ⟨1, by omega⟩ = y := by simp [f]
  have hf_ge : ∀ {i : Fin k} (hi0 : i.val ≠ 0) (hi1 : i.val ≠ 1),
      f i = (eT ⟨i.val - 2, by have hi := i.isLt; omega⟩).1 := fun hi0 hi1 ↦ by simp [f, hi0, hi1]
  have hf_inj : Function.Injective f := by
    intro a b hab
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · by_cases hb1 : b.val = 1
      · have ha' : f a = x := by simp [f, ha0]
        have hb' : f b = y := by simp [f, hb1]
        exact absurd (ha'.symm.trans (hab.trans hb')) hne_xy
      · have ha' : f a = x := by simp [f, ha0]
        have hb' : f b = (eT ⟨b.val - 2, by omega⟩).1 := hf_ge hb0 hb1
        have hmem := (eT ⟨b.val - 2, by omega⟩).2
        exact absurd (ha'.symm.trans (hab.trans hb')).symm (hT_not_xy _ hmem).1
    · by_cases ha1 : a.val = 1
      · have ha' : f a = y := by simp [f, ha1]
        have hb' : f b = x := by simp [f, hb0]
        exact absurd (ha'.symm.trans (hab.trans hb')).symm hne_xy
      · have ha' : f a = (eT ⟨a.val - 2, by omega⟩).1 := hf_ge ha0 ha1
        have hb' : f b = x := by simp [f, hb0]
        have hmem := (eT ⟨a.val - 2, by omega⟩).2
        exact absurd (ha'.symm.trans (hab.trans hb')) (hT_not_xy _ hmem).1
    · by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1
      · exact Fin.ext (ha1.trans hb1.symm)
      · have ha' : f a = y := by simp [f, ha1]
        have hb' : f b = (eT ⟨b.val - 2, by omega⟩).1 := hf_ge hb0 hb1
        have hmem := (eT ⟨b.val - 2, by omega⟩).2
        exact absurd (ha'.symm.trans (hab.trans hb')).symm (hT_not_xy _ hmem).2
      · have ha' : f a = (eT ⟨a.val - 2, by omega⟩).1 := hf_ge ha0 ha1
        have hb' : f b = y := by simp [f, hb1]
        have hmem := (eT ⟨a.val - 2, by omega⟩).2
        exact absurd (ha'.symm.trans (hab.trans hb')) (hT_not_xy _ hmem).2
      · have ha' : f a = (eT ⟨a.val - 2, by omega⟩).1 := hf_ge ha0 ha1
        have hb' : f b = (eT ⟨b.val - 2, by omega⟩).1 := hf_ge hb0 hb1
        have heq := eT.injective (Subtype.ext (ha'.symm.trans (hab.trans hb')))
        have hval := congrArg Fin.val heq
        dsimp at hval
        exact Fin.ext (by omega)
  refine ⟨⟨⟨f, hf_inj⟩, fun {a b} ↦ ?_⟩⟩
  change G.Adj (f a) (f b) ↔ (cliqueMinusEdge k).Adj a b
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
  · have hab : a = b := Fin.ext (ha0.trans hb0.symm)
    subst hab; simp
  · by_cases hb1 : b.val = 1
    · have ha' : f a = x := by simp [f, ha0]
      have hb' : f b = y := by simp [f, hb1]
      rw [ha', hb', cliqueMinusEdge_adj]
      simp [hna_xy, ha0, hb1]
    · have ha' : f a = x := by simp [f, ha0]
      have hb' : f b = (eT ⟨b.val - 2, by omega⟩).1 := hf_ge hb0 hb1
      have hne : a ≠ b := fun h ↦ hb0 (h ▸ ha0)
      have hmem := (eT ⟨b.val - 2, by omega⟩).2
      have hadj : G.Adj (f a) (f b) :=
        hb' ▸ (hT_univ _ hmem (f a) (hb' ▸ hf_inj.ne hne.symm)).symm
      rw [cliqueMinusEdge_adj]
      simp [hadj, hne, ha0, hb0, hb1]
  · by_cases ha1 : a.val = 1
    · have ha' : f a = y := by simp [f, ha1]
      have hb' : f b = x := by simp [f, hb0]
      have hna : ¬ G.Adj y x := fun h ↦ hna_xy h.symm
      rw [ha', hb', cliqueMinusEdge_adj]
      simp [hna, ha1, hb0]
    · have ha' : f a = (eT ⟨a.val - 2, by omega⟩).1 := hf_ge ha0 ha1
      have hne : a ≠ b := fun h ↦ ha0 (h ▸ hb0)
      have hmem := (eT ⟨a.val - 2, by omega⟩).2
      have hadj : G.Adj (f a) (f b) := ha' ▸ hT_univ _ hmem (f b) (ha' ▸ hf_inj.ne hne)
      rw [cliqueMinusEdge_adj]
      simp [hadj, hne, ha0, ha1, hb0]
  · by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1
    · have hab : a = b := Fin.ext (by omega)
      subst hab; simp
    · have hne : a ≠ b := fun h ↦ hb1 (h ▸ ha1)
      have hb' : f b = (eT ⟨b.val - 2, by omega⟩).1 := hf_ge hb0 hb1
      have hmem := (eT ⟨b.val - 2, by omega⟩).2
      have hadj : G.Adj (f a) (f b) :=
        hb' ▸ (hT_univ _ hmem (f a) (hb' ▸ hf_inj.ne hne.symm)).symm
      rw [cliqueMinusEdge_adj]
      simp [hadj, hne, ha0, hb0]
    · have hne : a ≠ b := fun h ↦ ha1 (h ▸ hb1)
      have ha' : f a = (eT ⟨a.val - 2, by omega⟩).1 := hf_ge ha0 ha1
      have hmem := (eT ⟨a.val - 2, by omega⟩).2
      have hadj : G.Adj (f a) (f b) := ha' ▸ hT_univ _ hmem (f b) (ha' ▸ hf_inj.ne hne)
      rw [cliqueMinusEdge_adj]
      simp [hadj, hne, ha0, hb0]
    · by_cases hab : a = b
      · subst hab; simp
      · have ha' : f a = (eT ⟨a.val - 2, by omega⟩).1 := hf_ge ha0 ha1
        have hmem := (eT ⟨a.val - 2, by omega⟩).2
        have hadj : G.Adj (f a) (f b) := ha' ▸ hT_univ _ hmem (f b) (ha' ▸ hf_inj.ne hab)
        rw [cliqueMinusEdge_adj]
        simp [hadj, hab, ha0, hb0]

/-- For `3 ≤ k` and `k ≤ n`, `maxInfeasibleEdges (inducedFreeClass (cliqueMinusEdge k)) n =
n.choose 2 - 1`. -/
theorem maxInfeasibleEdges_cliqueMinusEdge {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    maxInfeasibleEdges (inducedFreeClass (cliqueMinusEdge k)) n = n.choose 2 - 1 := by
  have h1 : 1 ≤ n.choose 2 := by
    have h2 : (2 : ℕ).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega : 2 ≤ n)
    exact le_trans (by decide) h2
  have hmem : n.choose 2 - 1 ∈ infeasibleEdgeSet (inducedFreeClass (cliqueMinusEdge k)) n := by
    refine ⟨Nat.sub_le _ _, ?_⟩
    rw [isFeasiblePair_iff_exists_fin (isGraphClass_inducedFreeClass _)]
    rintro ⟨G, hfree, hedge⟩
    classical
    have hedge' : #G.edgeFinset = n.choose 2 - 1 := by
      rw [← hedge, Nat.card_eq_fintype_card, card_edgeSet]
    have hcont := cliqueMinusEdge_isIndContained_of_edgeFinset_eq (by omega) le_rfl h1
      (by omega : k - 2 ≤ n - 2 * 1) G hedge'
    exact hfree hcont
  refine le_antisymm ?_ (le_maxInfeasibleEdges hmem)
  by_contra hlt
  have hmem_max := maxInfeasibleEdges_mem ⟨n.choose 2 - 1, hmem⟩
  have hgt : maxInfeasibleEdges (inducedFreeClass (cliqueMinusEdge k)) n = n.choose 2 := by
    have := hmem_max.1
    omega
  rw [hgt] at hmem_max
  apply hmem_max.2
  refine ⟨Fin n, inferInstance, (⊤ : SimpleGraph (Fin n)), Fintype.card_fin n, ?_, ?_⟩
  · rw [inducedFreeClass_apply, isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    have hna : ¬ (cliqueMinusEdge k).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      simp [cliqueMinusEdge_adj]
    apply hna
    rw [← f.map_rel_iff]
    simp [Fin.ext_iff]
  · classical
    rw [Nat.card_eq_fintype_card, card_edgeSet, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]

/-- For `2 ≤ k ≤ n` and `n.choose 2 - (n - k + 2) / 2 ≤ m ≤ n.choose 2 - 1`, `(n, m)` is
not a feasible pair for $\mathcal{F}(K_k \setminus K_2)$. -/
theorem not_isFeasiblePair_cliqueMinusEdge_of_range {k n m : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (hm_lo : n.choose 2 - (n - k + 2) / 2 ≤ m) (hm_hi : m ≤ n.choose 2 - 1) :
    ¬ IsFeasiblePair (inducedFreeClass (cliqueMinusEdge k)) n m := by
  rw [isFeasiblePair_iff_exists_fin (isGraphClass_inducedFreeClass _)]
  rintro ⟨G, hfree, hedge⟩
  classical
  have hG : #G.edgeFinset = m := by
    rw [← hedge, Nat.card_eq_fintype_card, card_edgeSet]
  let t : ℕ := n.choose 2 - m
  have h1 : 1 ≤ n.choose 2 := by
    have h2 : (2 : ℕ).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega)
    exact le_trans (by decide) h2
  have ht1 : 1 ≤ t := by omega
  have ht2 : t ≤ n.choose 2 := Nat.sub_le _ _
  have hnt : k - 2 ≤ n - 2 * t := by omega
  have hGm : #G.edgeFinset = n.choose 2 - t := by rw [hG]; omega
  have hcont := cliqueMinusEdge_isIndContained_of_edgeFinset_eq hk ht1 ht2 hnt G hGm
  exact hfree hcont

/-- Upper bound for $f(n, \mathcal{F}(K_k \setminus K_2))$ when `3 ≤ k ≤ n`:
`minInfeasibleEdges (inducedFreeClass (cliqueMinusEdge k)) n ≤ n.choose 2 - (n - k + 2) / 2`. -/
theorem minInfeasibleEdges_cliqueMinusEdge_le {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    minInfeasibleEdges (inducedFreeClass (cliqueMinusEdge k)) n ≤
      n.choose 2 - (n - k + 2) / 2 := by
  refine minInfeasibleEdges_le ⟨Nat.sub_le _ _, ?_⟩
  have h2 : (2 : ℕ).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega)
  have hpos : 1 ≤ n.choose 2 := le_trans (by decide) h2
  have ht_pos : 1 ≤ (n - k + 2) / 2 := by omega
  exact not_isFeasiblePair_cliqueMinusEdge_of_range (by omega) hn le_rfl (by omega)

/-- Isomorphism
`(cliqueMinusEdge k)ᶜ ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (k - 2)))`
for `2 ≤ k` ($K_2 \cup (k - 2) K_1$). -/
def complCliqueMinusEdgeIso {k : ℕ} (hk : 2 ≤ k) :
    (cliqueMinusEdge k)ᶜ ≃g
      (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (k - 2))) where
  toFun i :=
    if hi : i.val < 2 then .inl ⟨i.val, hi⟩ else .inr ⟨i.val - 2, by omega⟩
  invFun
    | .inl a => ⟨a.val, by omega⟩
    | .inr b => ⟨2 + b.val, by omega⟩
  left_inv i := by
    dsimp only
    split_ifs with hi
    · rfl
    · exact Fin.ext (by dsimp; omega)
  right_inv
    | .inl a => by simp [a.isLt]
    | .inr b => by
      have hnot : ¬ (2 + b.val < 2) := by omega
      simp [hnot]
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk]
    by_cases hx : x.val < 2 <;> by_cases hy : y.val < 2
    · simp only [hx, hy, ↓reduceDIte, sum_adj_inl, top_adj, ne_eq, Fin.ext_iff, compl_adj,
        cliqueMinusEdge_adj, not_and, not_not]
      omega
    · simp only [hx, hy, ↓reduceDIte, sum_adj, compl_adj, cliqueMinusEdge_adj, ne_eq, Fin.ext_iff]
      exact ⟨False.elim, fun h ↦ by omega⟩
    · simp only [hx, hy, ↓reduceDIte, sum_adj, compl_adj, cliqueMinusEdge_adj, ne_eq, Fin.ext_iff]
      exact ⟨False.elim, fun h ↦ by omega⟩
    · simp only [hx, hy, ↓reduceDIte, sum_adj_inr, bot_adj, compl_adj, cliqueMinusEdge_adj, ne_eq,
        Fin.ext_iff]
      exact ⟨False.elim, fun h ↦ by omega⟩

/-- Lower bound for $F(n, \mathcal{F}(K_2 \cup (k - 2) K_1))$ when `3 ≤ k ≤ n`:
`(n - k + 2) / 2 ≤ maxInfeasibleEdges (inducedFreeClass ((⊤ : SimpleGraph (Fin 2)) ⊕g
(⊥ : SimpleGraph (Fin (k - 2))))) n`. -/
theorem le_maxInfeasibleEdges_compl_cliqueMinusEdge {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    (n - k + 2) / 2 ≤
      maxInfeasibleEdges (inducedFreeClass
        ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (k - 2))))) n := by
  have heq : inducedFreeClass
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (k - 2)))) =
      complClass (inducedFreeClass (cliqueMinusEdge k)) := by
    rw [complClass_inducedFreeClass]
    exact inducedFreeClass_congr (complCliqueMinusEdgeIso (by omega)).symm
  have h2 : (2 : ℕ).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega)
  have hpos : 1 ≤ n.choose 2 := le_trans (by decide) h2
  have ht_pos : 1 ≤ (n - k + 2) / 2 := by omega
  have hne : (infeasibleEdgeSet (inducedFreeClass (cliqueMinusEdge k)) n).Nonempty :=
    ⟨n.choose 2 - 1, Nat.sub_le _ _,
      not_isFeasiblePair_cliqueMinusEdge_of_range (by omega) hn (by omega) le_rfl⟩
  rw [heq, maxInfeasibleEdges_complClass hne]
  have hmin := minInfeasibleEdges_cliqueMinusEdge_le hk hn
  have ht_le : (n - k + 2) / 2 ≤ n.choose 2 := by
    have hlin : (n - k + 2) / 2 ≤ n - 1 := by omega
    have htri : n - 1 ≤ n.choose 2 := by
      have ht := (starGraph (⟨0, by omega⟩ : Fin n)).card_edgeFinset_le_card_choose_two
      have hc := (isTree_starGraph (⟨0, by omega⟩ : Fin n)).card_edgeFinset
      rw [Fintype.card_fin] at ht hc
      omega
    exact hlin.trans htri
  omega

end CliqueMinusEdgeBounds

/-! ### 2. Empty-Infeasible Turán Boundary and Errata Counterexamples -/

section BoundaryAndErrata

/-- Turán number boundary when `infeasibleEdgeSet (subgraphFreeClass H) n` is empty: then every
graph on `Fin n` is `H`-free, so `extremalNumber n H = n.choose 2`. -/
theorem extremalNumber_eq_choose_two_of_empty {W : Type*} {H : SimpleGraph W} {n : ℕ}
    (hemp : infeasibleEdgeSet (subgraphFreeClass H) n = ∅) :
    extremalNumber n H = n.choose 2 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ _
    simpa only [Fintype.card_fin] using G.card_edgeFinset_le_card_choose_two
  · have hfeas : IsFeasiblePair (subgraphFreeClass H) n (n.choose 2) := by
      by_contra hnot
      have hmem : n.choose 2 ∈ infeasibleEdgeSet (subgraphFreeClass H) n := ⟨le_rfl, hnot⟩
      rw [hemp] at hmem
      exact hmem
    rw [isFeasiblePair_iff_exists_fin (isGraphClass_subgraphFreeClass H)] at hfeas
    obtain ⟨G, hGfree, hedge⟩ := hfeas
    rw [← hedge, Nat.card_eq_fintype_card, card_edgeSet]
    simpa [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hGfree

/-- Counterexample for the reversed inequality `n - 2 * t ≤ k - 2`: `K_{2,3}` on
`Fin 2 ⊕ Fin 3` (`n = 5`, `k = 4`, `t = 4`) has `n.choose 2 - t = 6` edges and satisfies
`(5 : ℤ) - 2 * 4 ≤ 4 - 2` (and in `ℕ`, `5 - 2 * 4 ≤ 4 - 2`), yet contains no induced
`cliqueMinusEdge 4` ($K_4 \setminus K_2$) because it is triangle-free. -/
theorem completeBipartite_two_three_counterexample :
    let G := completeBipartiteGraph (Fin 2) (Fin 3)
    Fintype.card (Fin 2 ⊕ Fin 3) = 5 ∧
      Nat.card G.edgeSet = (5 : ℕ).choose 2 - 4 ∧
      ((5 : ℤ) - 2 * 4 ≤ (4 : ℤ) - 2) ∧
      G.IsInducedSubgraphFree (cliqueMinusEdge 4) := by
  classical
  intro G
  refine ⟨by simp, ?_, by omega, ?_⟩
  · have heq : G.edgeFinset = (Finset.univ : Finset (Fin 2 × Fin 3)).image
        (fun p ↦ s(Sum.inl p.1, Sum.inr p.2)) := by
      ext e
      induction e using Sym2.ind with | _ x y
      simp only [G, mem_edgeFinset, mem_edgeSet, completeBipartiteGraph_adj, Finset.mem_image,
        Finset.mem_univ, true_and, Sym2.eq_iff]
      rcases x with u | v <;> rcases y with u' | v' <;> simp
    have hinj : Function.Injective (fun p : Fin 2 × Fin 3 ↦ s(Sum.inl p.1, Sum.inr p.2)) := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · cases h1
    rw [Nat.card_eq_fintype_card, card_edgeSet, heq, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    decide
  · rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    have h02 : G.Adj (f 0) (f 2) := f.map_rel_iff.mpr (by decide)
    have h03 : G.Adj (f 0) (f 3) := f.map_rel_iff.mpr (by decide)
    have h23 : G.Adj (f 2) (f 3) := f.map_rel_iff.mpr (by decide)
    rcases h0 : f 0 with u0 | v0 <;> rcases h2 : f 2 with u2 | v2 <;> rcases h3 : f 3 with u3 | v3
    all_goals simp [G, h0, h2, h3, completeBipartiteGraph_adj] at h02 h03 h23

end BoundaryAndErrata

end Papers.arxiv_2311_01082
