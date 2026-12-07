module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Gexin Yu, "A
   sufficient condition for a hypergraph to have a Berge-$k$-factor", arXiv:2304.14172,
   https://arxiv.org/abs/2304.14172v3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Cut
public import Papers.arxiv_2304_14172.Basic

import TauCeti.Combinatorics.Graph.Incidence.Basic

/-!
# Intended-Domain Non-Complete Witnesses and Sharpness Counterexamples

Formalization under standard Lean axioms of non-vacuity and sharpness witnesses for Theorem 1.1
(`arxiv.tex:191-194`, `({0,2}, k)`-factors in bipartite graphs), Corollary 1.2
(`arxiv.tex:198-200`, Berge-`k`-factors in tough hypergraphs), and the implied
Enomoto–Jackson–Katerinis–Saito `k`-factor theorem of `arXiv:2304.14172v3` (*A sufficient
condition for a hypergraph to have a Berge-$k$-factor* by Yuping Gao, Songling Shan, and Gexin Yu):

- `exists_intended_domain_noncomplete_hypergraph`: a non-2-uniform `2`-tough hypergraph on `Fin 6`
  with even `2 * |V(H)|`, `|V(H)| ≥ 3`, and a `4`-vertex cutset producing `2` components (hence
  not Berge-complete, `¬ IsCompleteHypergraph H`).
- `exists_intended_domain_noncomplete_bipartite`: its Levi incidence graph `H.leviGraph` with
  bipartition `(leviX H, leviY H)`, jointly inhabiting all hypotheses of Theorem 1.1 in the
  `Y`-cutset regime.
- `exists_intended_domain_noncomplete_graph`: `C_4` on `Fin 4`, jointly inhabiting all hypotheses
  of the Enomoto–Jackson–Katerinis–Saito `k`-factor theorem (`arxiv.tex:202-203`) in the
  non-complete regime.
- `exists_intended_domain_noncomplete_multiHypergraph`: a connected, non-2-uniform `1`-tough
  `MultiHypergraph` on `Fin 4` with parallel hyperedges (`inc 0 = inc 1`) and a separating cutset.
- `completeHypergraph_not_one_tough_fin_three`: `H` on `Fin 3` with
  `E(H) = {{0, 1}, {0, 2}, {0, 1, 2}}`, witnessing `IsCompleteHypergraph H` (Berge-`K_3`),
  `IsHypergraphTough H (1 / 2)`, and `¬ IsHypergraphTough H 1` (`arxiv.tex:160, 176, 185-186`).
- `sharpness_parity_odd_mul`: `K_3` on `Fin 3` (`k = 1`), `1`-tough with `|V(H)| ≥ 2`, showing the
  parity condition `Even (k * |V(H)|)` cannot be dropped.
- `sharpness_order_lt_succ`: `K_2` on `Fin 2` (`k = 2`), `2`-tough with `Even (2 * |V(H)|)`,
  showing the order condition `|V(H)| ≥ k + 1` cannot be dropped.
- `sharpness_toughness_lt_k`: `K_{2, 3}` on `Fin 5` (`k = 2`), `(2 / 3)`-tough but not `2`-tough,
  showing the toughness threshold `τ(H) ≥ k` is sharp.
-/

public section

namespace Papers.arxiv_2304_14172

open Hypergraph SimpleGraph

section GeneralHelpers

private lemma componentCount_le_ncard {V : Type*} {H : Hypergraph V} (hV : V(H).Finite) :
    H.componentCount ≤ V(H).ncard := by
  rw [Hypergraph.componentCount_def, Hypergraph.components_def]
  exact Set.ncard_image_le hV

private lemma fin_univ_ncard {n : ℕ} : (Set.univ : Set (Fin n)).ncard = n := by
  rw [Set.ncard_univ, Nat.card_fin]

private lemma ncard_sdiff_univ_fin {n : ℕ} (S : Set (Fin n)) :
    (Set.univ \ S).ncard + S.ncard = n := by
  have h := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ S)
    (Set.toFinite (Set.univ : Set (Fin n)))
  rwa [fin_univ_ncard] at h

end GeneralHelpers

section NonCompleteWitness

private def noncompleteEdgeSet : Set (Set (Fin 6)) :=
  {e | e = {0, 2, 4} ∨ ∃ u v : Fin 6, u ≠ v ∧ u.1 / 2 ≠ v.1 / 2 ∧ e = {u, v}}

private def noncompleteHypergraph : Hypergraph (Fin 6) where
  vertexSet := Set.univ
  edgeSet := noncompleteEdgeSet
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma noncompleteHypergraph_hasNonemptyEdges : noncompleteHypergraph.HasNonemptyEdges := by
  rintro e (rfl | ⟨u, v, _, _, rfl⟩)
  · exact ⟨0, by simp⟩
  · exact ⟨u, by simp⟩

private lemma noncompleteHypergraph_not_isUniform_two : ¬ noncompleteHypergraph.IsUniform 2 := by
  intro hu
  have he : ({0, 2, 4} : Set (Fin 6)) ∈ E(noncompleteHypergraph) := Or.inl rfl
  have hcard := hu.ncard_eq he
  have h24 : ({2, 4} : Set (Fin 6)).ncard = 2 := Set.ncard_pair (by decide)
  have h024 : ({0, 2, 4} : Set (Fin 6)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by decide) (Set.toFinite _), h24]
  omega

private lemma noncompleteHypergraph_delete_four_eq :
    hypergraphDelete noncompleteHypergraph ({2, 3, 4, 5} : Set (Fin 6)) =
      Hypergraph.trivialOn {0, 1} := by
  ext x
  · simp only [hypergraphDelete_vertexSet, noncompleteHypergraph, Hypergraph.trivialOn_vertexSet]
    fin_cases x <;> simp
  · rw [hypergraphDelete_edgeSet, Hypergraph.trivialOn_edgeSet]
    simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro he hdisj
    rcases he with rfl | ⟨u, v, huv, hdiv, rfl⟩
    · have h2a : (2 : Fin 6) ∈ ({0, 2, 4} : Set (Fin 6)) := by simp
      have h2b : (2 : Fin 6) ∈ ({2, 3, 4, 5} : Set (Fin 6)) := by simp
      exact Set.disjoint_left.mp hdisj h2a h2b
    · have hu : u ∉ ({2, 3, 4, 5} : Set (Fin 6)) :=
        fun h ↦ Set.disjoint_left.mp hdisj (Set.mem_insert u {v}) h
      have hv : v ∉ ({2, 3, 4, 5} : Set (Fin 6)) :=
        fun h ↦ Set.disjoint_left.mp hdisj
          (Set.mem_insert_of_mem u (Set.mem_singleton v)) h
      have hu01 : u = 0 ∨ u = 1 := by fin_cases u <;> simp_all
      have hv01 : v = 0 ∨ v = 1 := by fin_cases v <;> simp_all
      rcases hu01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;> simp_all

private lemma noncompleteHypergraph_cutset :
    ∃ S ⊆ V(noncompleteHypergraph),
      2 ≤ (hypergraphDelete noncompleteHypergraph S).componentCount := by
  refine ⟨{2, 3, 4, 5}, Set.subset_univ _, ?_⟩
  rw [noncompleteHypergraph_delete_four_eq, Hypergraph.trivialOn_componentCount,
    Set.ncard_pair (by decide)]

private lemma noncompleteHypergraph_not_complete :
    ¬ IsCompleteHypergraph noncompleteHypergraph := by
  rw [isCompleteHypergraph_iff, containsSimpleBerge_iff]
  rintro ⟨φ, hφ⟩
  let v₀ : V(noncompleteHypergraph) := ⟨0, Set.mem_univ 0⟩
  let v₁ : V(noncompleteHypergraph) := ⟨1, Set.mem_univ 1⟩
  have hne : v₀ ≠ v₁ := fun h ↦ (by decide : (0 : Fin 6) ≠ 1) (congrArg Subtype.val h)
  let e₀ : (⊤ : SimpleGraph V(noncompleteHypergraph)).edgeSet := ⟨s(v₀, v₁), hne⟩
  have h0 : (0 : Fin 6) ∈ (φ e₀ : Set (Fin 6)) := hφ e₀ v₀ (Sym2.mem_iff.mpr (Or.inl rfl))
  have h1 : (1 : Fin 6) ∈ (φ e₀ : Set (Fin 6)) := hφ e₀ v₁ (Sym2.mem_iff.mpr (Or.inr rfl))
  rcases (φ e₀).2 with heq | ⟨u, v, _, hdiv, heq⟩
  · rw [heq] at h1; revert h1; decide
  · rw [heq] at h0 h1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) (by decide)
    · rw [← h0, ← h1] at hdiv; exact hdiv (by decide)
    · rw [← h0, ← h1] at hdiv; exact hdiv (by decide)
    · exact absurd (h0.trans h1.symm) (by decide)

private lemma third_fin6_div_two_ne {u v w : Fin 6} (huv : u ≠ v) (hdiv : u.1 / 2 = v.1 / 2)
    (hwu : w ≠ u) (hwv : w ≠ v) : u.1 / 2 ≠ w.1 / 2 ∧ w.1 / 2 ≠ v.1 / 2 := by
  have hu : u.1 < 6 := u.2
  have hv : v.1 < 6 := v.2
  have hw : w.1 < 6 := w.2
  have huv' : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
  have hwu' : w.1 ≠ u.1 := Fin.val_ne_of_ne hwu
  have hwv' : w.1 ≠ v.1 := Fin.val_ne_of_ne hwv
  omega

private lemma noncompleteHypergraph_isConnected_delete (S : Set (Fin 6)) (hS : S.ncard ≤ 3) :
    (hypergraphDelete noncompleteHypergraph S).IsConnected := by
  let K := hypergraphDelete noncompleteHypergraph S
  have hV_eq : V(K) = Set.univ \ S := hypergraphDelete_vertexSet noncompleteHypergraph S
  have hadd := ncard_sdiff_univ_fin (n := 6) S
  have hVK_ge3 : 3 ≤ V(K).ncard := by rw [hV_eq]; omega
  have hne : V(K).Nonempty := (Set.ncard_pos (Set.toFinite V(K))).mp (by omega)
  refine ⟨hne, fun u hu v hv ↦ ?_⟩
  have huS : u ∉ S := (hV_eq ▸ hu).2
  have hvS : v ∉ S := (hV_eq ▸ hv).2
  by_cases huv : u = v
  · subst huv; exact Hypergraph.VertReachable.refl hu
  · by_cases hdiv : u.1 / 2 ≠ v.1 / 2
    · have heK : ({u, v} : Set (Fin 6)) ∈ E(K) := by
        rw [hypergraphDelete_edgeSet]
        refine ⟨Or.inr ⟨u, v, huv, hdiv, rfl⟩, Set.disjoint_left.mpr ?_⟩
        rintro x (rfl | rfl)
        · exact huS
        · exact hvS
      exact Hypergraph.VertReachable.of_mem_edgeSet heK (by simp) (by simp)
    · push Not at hdiv
      have hex_w : ∃ w ∈ V(K), w ∉ ({u, v} : Set (Fin 6)) := by
        by_contra hall
        push Not at hall
        have hsub : V(K) ⊆ ({u, v} : Set (Fin 6)) := fun x hx ↦ hall x hx
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_pair huv] at hle
        omega
      obtain ⟨w, hwK, hwuv⟩ := hex_w
      have hwS : w ∉ S := (hV_eq ▸ hwK).2
      have hwu : w ≠ u := fun h ↦ hwuv (by simp [h])
      have hwv : w ≠ v := fun h ↦ hwuv (by simp [h])
      obtain ⟨hdiv1, hdiv2⟩ := third_fin6_div_two_ne huv hdiv hwu hwv
      have he1 : ({u, w} : Set (Fin 6)) ∈ E(K) := by
        rw [hypergraphDelete_edgeSet]
        refine ⟨Or.inr ⟨u, w, hwu.symm, hdiv1, rfl⟩, Set.disjoint_left.mpr ?_⟩
        rintro x (rfl | rfl)
        · exact huS
        · exact hwS
      have he2 : ({w, v} : Set (Fin 6)) ∈ E(K) := by
        rw [hypergraphDelete_edgeSet]
        refine ⟨Or.inr ⟨w, v, hwv, hdiv2, rfl⟩, Set.disjoint_left.mpr ?_⟩
        rintro x (rfl | rfl)
        · exact hwS
        · exact hvS
      have hr1 := Hypergraph.VertReachable.of_mem_edgeSet he1 (u := u) (v := w) (by simp) (by simp)
      have hr2 := Hypergraph.VertReachable.of_mem_edgeSet he2 (u := w) (v := v) (by simp) (by simp)
      exact hr1.trans hr2

private lemma noncompleteHypergraph_isTough : IsHypergraphTough noncompleteHypergraph 2 := by
  rw [isHypergraphTough_iff]
  intro S _ hcomp
  by_cases hS : 4 ≤ S.ncard
  · have hadd := ncard_sdiff_univ_fin (n := 6) S
    have hleV := componentCount_le_ncard (H := hypergraphDelete noncompleteHypergraph S)
      (Set.toFinite _)
    have hVK : V(hypergraphDelete noncompleteHypergraph S) = Set.univ \ S :=
      hypergraphDelete_vertexSet noncompleteHypergraph S
    rw [hVK] at hleV
    have hnat : 2 * (hypergraphDelete noncompleteHypergraph S).componentCount ≤ S.ncard := by omega
    exact_mod_cast hnat
  · have hconn := noncompleteHypergraph_isConnected_delete S (by omega)
    have hcomp1 : (hypergraphDelete noncompleteHypergraph S).componentCount = 1 :=
      (Hypergraph.isConnected_iff_componentCount_eq_one _).mp hconn
    omega

/-- Non-2-uniform `2`-tough hypergraph on `Fin 6` jointly satisfying all hypotheses of
Corollary 1.2 while admitting a vertex cutset and
`¬ IsCompleteHypergraph H`. -/
theorem exists_intended_domain_noncomplete_hypergraph :
    ∃ H : Hypergraph (Fin 6),
      V(H) = Set.univ ∧
      H.HasNonemptyEdges ∧
      ¬ H.IsUniform 2 ∧
      Even (2 * V(H).ncard) ∧
      3 ≤ V(H).ncard ∧
      ¬ IsCompleteHypergraph H ∧
      (∃ S ⊆ V(H), 2 ≤ (hypergraphDelete H S).componentCount) ∧
      IsHypergraphTough H 2 := by
  refine ⟨noncompleteHypergraph, rfl, noncompleteHypergraph_hasNonemptyEdges,
    noncompleteHypergraph_not_isUniform_two, even_two_mul _, ?_,
    noncompleteHypergraph_not_complete, noncompleteHypergraph_cutset,
    noncompleteHypergraph_isTough⟩
  rw [show V(noncompleteHypergraph) = Set.univ from rfl, fin_univ_ncard]
  omega

/-- Concrete `Fin 6` non-collapse evaluation witness for `hypergraphToughness` and `yToughness`
in the non-complete cutset regime: `¬ IsCompleteHypergraph H`,
`hypergraphToughness H = ((2 : ℝ) : EReal)`, and
`yToughness H.leviGraph (leviY H) = ((2 : ℝ) : EReal)`. -/
theorem noncompleteHypergraph_toughness_eq_two :
    ∃ H : Hypergraph (Fin 6),
      V(H) = Set.univ ∧
      H.HasNonemptyEdges ∧
      ¬ IsCompleteHypergraph H ∧
      hypergraphToughness H = ((2 : ℝ) : EReal) ∧
      yToughness H.leviGraph (leviY H) = ((2 : ℝ) : EReal) := by
  have hcomp2 :
      (hypergraphDelete noncompleteHypergraph ({2, 3, 4, 5} : Set (Fin 6))).componentCount = 2 := by
    rw [noncompleteHypergraph_delete_four_eq, Hypergraph.trivialOn_componentCount,
      Set.ncard_pair (by decide)]
  have hS4 : ({2, 3, 4, 5} : Set (Fin 6)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
      Set.ncard_pair (by decide)]
  have hnot_gt : ∀ t : ℝ, 2 < t → ¬ IsHypergraphTough noncompleteHypergraph t := by
    intro t ht hT
    have hineq := (isHypergraphTough_iff.mp hT) {2, 3, 4, 5} (Set.subset_univ _) (by omega)
    rw [hcomp2, hS4] at hineq
    norm_num at hineq
    linarith
  have hH_le : hypergraphToughness noncompleteHypergraph ≤ ((2 : ℝ) : EReal) := by
    by_contra hnot
    have hlt : ((2 : ℝ) : EReal) < hypergraphToughness noncompleteHypergraph := lt_of_not_ge hnot
    cases hval : hypergraphToughness noncompleteHypergraph with
    | bot => rw [hval] at hlt; exact not_lt_bot hlt
    | top =>
      have ht : ((3 : ℝ) : EReal) ≤ hypergraphToughness noncompleteHypergraph := by
        rw [hval]; exact le_top
      rcases coe_le_hypergraphToughness_iff.mp ht with hc | ht3
      · exact noncompleteHypergraph_not_complete hc
      · exact hnot_gt 3 (by norm_num) ht3
    | coe r =>
      rw [hval, EReal.coe_lt_coe_iff] at hlt
      have ht : ((r : ℝ) : EReal) ≤ hypergraphToughness noncompleteHypergraph := by rw [hval]
      rcases coe_le_hypergraphToughness_iff.mp ht with hc | htr
      · exact noncompleteHypergraph_not_complete hc
      · exact hnot_gt r hlt htr
  have hH_ge : ((2 : ℝ) : EReal) ≤ hypergraphToughness noncompleteHypergraph :=
    coe_le_hypergraphToughness_iff.mpr (Or.inr noncompleteHypergraph_isTough)
  have hY_le : yToughness noncompleteHypergraph.leviGraph (leviY noncompleteHypergraph) ≤
      ((2 : ℝ) : EReal) := by
    by_contra hnot
    have hlt : ((2 : ℝ) : EReal) <
        yToughness noncompleteHypergraph.leviGraph (leviY noncompleteHypergraph) :=
      lt_of_not_ge hnot
    cases hval : yToughness noncompleteHypergraph.leviGraph (leviY noncompleteHypergraph) with
    | bot => rw [hval] at hlt; exact not_lt_bot hlt
    | top =>
      have ht : ((3 : ℝ) : EReal) ≤
          yToughness noncompleteHypergraph.leviGraph (leviY noncompleteHypergraph) := by
        rw [hval]; exact le_top
      exact hnot_gt 3 (by norm_num)
        ((isHypergraphTough_iff_leviGraph_isYTough noncompleteHypergraph
          noncompleteHypergraph_hasNonemptyEdges 3).mpr (coe_le_yToughness_iff.mp ht))
    | coe r =>
      rw [hval, EReal.coe_lt_coe_iff] at hlt
      have ht : ((r : ℝ) : EReal) ≤
          yToughness noncompleteHypergraph.leviGraph (leviY noncompleteHypergraph) := by
        rw [hval]
      exact hnot_gt r hlt
        ((isHypergraphTough_iff_leviGraph_isYTough noncompleteHypergraph
          noncompleteHypergraph_hasNonemptyEdges r).mpr (coe_le_yToughness_iff.mp ht))
  have hY_ge : ((2 : ℝ) : EReal) ≤
      yToughness noncompleteHypergraph.leviGraph (leviY noncompleteHypergraph) :=
    coe_le_yToughness_iff.mpr
      ((isHypergraphTough_iff_leviGraph_isYTough noncompleteHypergraph
        noncompleteHypergraph_hasNonemptyEdges 2).mp noncompleteHypergraph_isTough)
  exact ⟨noncompleteHypergraph, rfl, noncompleteHypergraph_hasNonemptyEdges,
    noncompleteHypergraph_not_complete, le_antisymm hH_le hH_ge, le_antisymm hY_le hY_ge⟩

/-- Levi incidence bipartite graph of `exists_intended_domain_noncomplete_hypergraph`, jointly
inhabiting all hypotheses of Theorem 1.1 (`arxiv.tex:191-194`, `({0,2}, k)`-factor theorem) in the
`Y`-cutset regime. -/
theorem exists_intended_domain_noncomplete_bipartite :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (X Y : Set V),
      G.IsBipartiteWith X Y ∧
      X ∪ Y = Set.univ ∧
      NoIsolatedX G X ∧
      IsYTough G Y 2 ∧
      Even (2 * Y.ncard) ∧
      3 ≤ Y.ncard ∧
      ∃ S, IsYCutset G Y S := by
  obtain ⟨H, hHV, hHne, _, _, _, _, ⟨S₀, _, hS₀comp⟩, hHtough⟩ :=
    exists_intended_domain_noncomplete_hypergraph
  refine ⟨V(H) ⊕ E(H), finite_leviVerts_of_finite_vertexSet (Set.toFinite _),
    H.leviGraph, leviX H, leviY H, leviGraph_isBipartiteWith H, leviX_union_leviY H,
    leviGraph_noIsolatedX_of_hasNonemptyEdges hHne,
    (isHypergraphTough_iff_leviGraph_isYTough H hHne 2).mp hHtough,
    ?_, ?_, ?_⟩
  · rw [leviY_ncard]; exact even_two_mul _
  · rw [leviY_ncard, hHV, fin_univ_ncard]; omega
  · refine ⟨Sum.inl '' {v : V(H) | v.1 ∈ S₀}, isYCutset_iff.mpr ⟨?_, ?_⟩⟩
    · rintro _ ⟨v, _, rfl⟩; exact mem_leviY_iff.mpr ⟨v, rfl⟩
    · rwa [strongDeleteCompCount_leviGraph_eq H hHne S₀]

private def c4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by rcases h with h | h <;> omega⟩

private lemma c4Graph_not_complete : c4Graph ≠ ⊤ := by
  intro h
  have hadj : c4Graph.Adj 0 2 := by rw [h]; decide
  rcases hadj with h1 | h1 <;> omega

private lemma c4Graph_cutset :
    ∃ S : Set (Fin 4), 2 ≤ c4Graph.componentsCard S := by
  refine ⟨{0, 2}, ?_⟩
  rw [SimpleGraph.componentsCard_def]
  let G' := c4Graph.induce (({0, 2} : Set (Fin 4))ᶜ)
  have h1c : (1 : Fin 4) ∈ ({0, 2} : Set (Fin 4))ᶜ := by simp
  have h3c : (3 : Fin 4) ∈ ({0, 2} : Set (Fin 4))ᶜ := by simp
  have hne : G'.connectedComponentMk ⟨1, h1c⟩ ≠ G'.connectedComponentMk ⟨3, h3c⟩ := by
    intro heq
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp heq
    cases w with
    | @cons _ m _ hadj _ =>
      have hadjG : c4Graph.Adj 1 m.1 := SimpleGraph.induce_adj.mp hadj
      have hm02 : m.1 = 0 ∨ m.1 = 2 := by rcases hadjG with h | h <;> omega
      rcases hm02 with h0 | h2
      · exact m.2 (by rw [h0]; simp)
      · exact m.2 (by rw [h2]; simp)
  have hfin : Finite G'.ConnectedComponent :=
    Finite.of_surjective G'.connectedComponentMk fun C ↦ C.ind fun x ↦ ⟨x, rfl⟩
  let _ : Fintype G'.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact Nat.succ_le_of_lt (Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩)

private lemma c4Graph_isTough : c4Graph.IsTough 1 := by
  rw [SimpleGraph.isTough_iff]
  intro S hcomp
  let G' := c4Graph.induce Sᶜ
  have hle_sc : c4Graph.componentsCard S ≤ Sᶜ.ncard := by
    rw [SimpleGraph.componentsCard_def]
    let f : G'.ConnectedComponent → ↥Sᶜ := fun C ↦ C.nonempty_supp.some
    have hfin : Function.Injective f := fun C₁ C₂ heq ↦ by
      have h1 := C₁.nonempty_supp.some_mem
      have h2 := C₂.nonempty_supp.some_mem
      change f C₁ ∈ C₁.supp at h1
      rw [heq] at h1
      exact SimpleGraph.ConnectedComponent.eq_of_common_vertex h1 h2
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective f hfin
  have hadd : Sᶜ.ncard + S.ncard = 4 := by
    have h := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ S)
      (Set.toFinite (Set.univ : Set (Fin 4)))
    rwa [fin_univ_ncard, ← Set.compl_eq_univ_sdiff] at h
  have hS_ge2 : 2 ≤ S.ncard := by
    by_contra hlt
    by_cases hS0 : S = ∅
    · subst hS0
      have hconn : (c4Graph.induce (∅ᶜ : Set (Fin 4))).Connected :=
        { nonempty := ⟨⟨0, by simp⟩⟩
          preconnected := fun ⟨a, _⟩ ⟨b, _⟩ ↦ by
            have reach0 : ∀ w : Fin 4,
                (c4Graph.induce (∅ᶜ : Set (Fin 4))).Reachable ⟨0, by simp⟩ ⟨w, by simp⟩ :=
              fun w ↦ by
                have h01 : (c4Graph.induce (∅ᶜ : Set (Fin 4))).Adj ⟨0, by simp⟩ ⟨1, by simp⟩ :=
                  SimpleGraph.induce_adj.mpr (Or.inl rfl)
                have h12 : (c4Graph.induce (∅ᶜ : Set (Fin 4))).Adj ⟨1, by simp⟩ ⟨2, by simp⟩ :=
                  SimpleGraph.induce_adj.mpr (Or.inl rfl)
                have h23 : (c4Graph.induce (∅ᶜ : Set (Fin 4))).Adj ⟨2, by simp⟩ ⟨3, by simp⟩ :=
                  SimpleGraph.induce_adj.mpr (Or.inl rfl)
                fin_cases w
                · exact SimpleGraph.Reachable.refl _
                · exact h01.reachable
                · exact h01.reachable.trans h12.reachable
                · exact (h01.reachable.trans h12.reachable).trans h23.reachable
            exact (reach0 a).symm.trans (reach0 b) }
      have h1 : Nat.card (c4Graph.induce (∅ᶜ : Set (Fin 4))).ConnectedComponent ≤ 1 := by
        have hsub : Subsingleton (c4Graph.induce (∅ᶜ : Set (Fin 4))).ConnectedComponent :=
          ⟨fun C D ↦ C.ind fun a ↦ D.ind fun b ↦
            SimpleGraph.ConnectedComponent.sound (hconn.preconnected a b)⟩
        rw [Nat.card_of_subsingleton ((c4Graph.induce (∅ᶜ : Set (Fin 4))).connectedComponentMk
          ⟨0, by simp⟩)]
      omega
    · have hS1 : S.ncard = 1 := by
        have hpos := (Set.ncard_pos (Set.toFinite S)).mpr (Set.nonempty_iff_ne_empty.mpr hS0)
        omega
      obtain ⟨s, rfl⟩ := Set.ncard_eq_one.mp hS1
      have hstep : ∀ s u v : Fin 4, u ≠ s → v ≠ s →
          u = v ∨ ((u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1) ∨
            ∃ w ∈ (Finset.univ : Finset (Fin 4)), w ≠ s ∧
              ((u.1 + 1) % 4 = w.1 ∨ (w.1 + 1) % 4 = u.1) ∧
              ((w.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = w.1) := by
        decide
      have hsub : Subsingleton G'.ConnectedComponent := ⟨fun C D ↦ C.ind fun a ↦ D.ind fun b ↦ by
        rcases hstep s a.1 b.1 a.2 b.2 with heq | hadj | ⟨w, _, hws, h1, h2⟩
        · exact congrArg G'.connectedComponentMk (Subtype.ext heq)
        · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.induce_adj.mpr hadj).reachable
        · let w' : ↥({s}ᶜ : Set (Fin 4)) := ⟨w, hws⟩
          have ha : G'.Adj a w' := SimpleGraph.induce_adj.mpr h1
          have hb : G'.Adj w' b := SimpleGraph.induce_adj.mpr h2
          exact SimpleGraph.ConnectedComponent.sound (ha.reachable.trans hb.reachable)⟩
      have hne_c : Nonempty G'.ConnectedComponent := ⟨G'.connectedComponentMk ⟨(s + 1), by
        intro hs
        have : s + 1 = s := Set.mem_singleton_iff.mp hs
        omega⟩⟩
      have h1 : Nat.card (c4Graph.induce ({s}ᶜ : Set (Fin 4))).ConnectedComponent ≤ 1 := by
        rw [Nat.card_of_subsingleton (Classical.arbitrary _)]
      omega
  have hnat : 1 * Nat.card (c4Graph.induce Sᶜ).ConnectedComponent ≤ S.ncard := by
    rw [SimpleGraph.componentsCard_def] at hle_sc
    omega
  exact_mod_cast hnat

/-- Non-complete `1`-tough graph `C_4` on `Fin 4` jointly inhabiting all hypotheses of
the Enomoto–Jackson–Katerinis–Saito `k`-factor theorem (`arxiv.tex:202-203`) with a separating
cutset. -/
theorem exists_intended_domain_noncomplete_graph :
    ∃ G : SimpleGraph (Fin 4),
      G ≠ ⊤ ∧
      G.IsTough 1 ∧
      Even (1 * Nat.card (Fin 4)) ∧
      1 + 1 ≤ Nat.card (Fin 4) ∧
      ∃ S : Set (Fin 4), 2 ≤ G.componentsCard S :=
  ⟨c4Graph, c4Graph_not_complete, c4Graph_isTough,
    by rw [Nat.card_fin]; decide, by rw [Nat.card_fin]; decide, c4Graph_cutset⟩

end NonCompleteWitness

section CompleteVsToughWitness

private def bergeK3Hypergraph : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {0, 2}, {0, 1, 2}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private def bergeK3Idx (a b : Fin 3) : Fin 3 :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 1
  else 2

private lemma bergeK3Idx_symm (a b : Fin 3) : bergeK3Idx a b = bergeK3Idx b a := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma bergeK3Idx_pair_char (a b : Fin 3) (hab : a ≠ b) :
    (bergeK3Idx a b = 0 ↔ s(a, b) = s(0, 1)) ∧
    (bergeK3Idx a b = 1 ↔ s(a, b) = s(0, 2)) ∧
    (bergeK3Idx a b = 2 ↔ s(a, b) = s(1, 2)) := by
  revert a b hab
  decide

private def bergeK3EdgeOfIdx : Fin 3 → Set (Fin 3)
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {0, 1, 2}

private lemma bergeK3EdgeOfIdx_mem (i : Fin 3) :
    bergeK3EdgeOfIdx i ∈ E(bergeK3Hypergraph) := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma bergeK3EdgeOfIdx_injective : Function.Injective bergeK3EdgeOfIdx := by
  intro i j hij
  have h1 : (1 : Fin 3) ∈ bergeK3EdgeOfIdx i ↔ (1 : Fin 3) ∈ bergeK3EdgeOfIdx j := by rw [hij]
  have h2 : (2 : Fin 3) ∈ bergeK3EdgeOfIdx i ↔ (2 : Fin 3) ∈ bergeK3EdgeOfIdx j := by rw [hij]
  fin_cases i <;> fin_cases j <;>
    simp only [bergeK3EdgeOfIdx, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 <;>
    revert h1 h2 <;> decide

private lemma mem_bergeK3EdgeOfIdx_of_bergeK3Idx_eq {a b i : Fin 3} (hi : bergeK3Idx a b = i) :
    a ∈ bergeK3EdgeOfIdx i := by
  fin_cases i
  · have h : a = 0 ∨ a = 1 :=
      (by revert a b; decide : ∀ x y : Fin 3, bergeK3Idx x y = 0 → x = 0 ∨ x = 1) a b hi
    rcases h with rfl | rfl <;> simp [bergeK3EdgeOfIdx]
  · have h : a = 0 ∨ a = 2 :=
      (by revert a b; decide : ∀ x y : Fin 3, bergeK3Idx x y = 1 → x = 0 ∨ x = 2) a b hi
    rcases h with rfl | rfl <;> simp [bergeK3EdgeOfIdx]
  · fin_cases a <;> simp [bergeK3EdgeOfIdx]

private lemma bergeK3Hypergraph_isComplete : IsCompleteHypergraph bergeK3Hypergraph := by
  rw [isCompleteHypergraph_iff, containsSimpleBerge_iff]
  let idxSym2 : Sym2 V(bergeK3Hypergraph) → Fin 3 :=
    Sym2.lift ⟨fun x y ↦ bergeK3Idx x.1 y.1, fun x y ↦ bergeK3Idx_symm x.1 y.1⟩
  let φfun : (⊤ : SimpleGraph V(bergeK3Hypergraph)).edgeSet → E(bergeK3Hypergraph) :=
    fun e ↦ ⟨bergeK3EdgeOfIdx (idxSym2 e.1), bergeK3EdgeOfIdx_mem _⟩
  have hφ_inj : Function.Injective φfun := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
    have hidx : idxSym2 e₁ = idxSym2 e₂ :=
      bergeK3EdgeOfIdx_injective (congrArg Subtype.val heq)
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    have hne₁ : u₁.1 ≠ v₁.1 := fun h ↦
      (⊤ : SimpleGraph V(bergeK3Hypergraph)).ne_of_adj he₁ (Subtype.ext h)
    have hne₂ : u₂.1 ≠ v₂.1 := fun h ↦
      (⊤ : SimpleGraph V(bergeK3Hypergraph)).ne_of_adj he₂ (Subtype.ext h)
    have hc₁ := bergeK3Idx_pair_char u₁.1 v₁.1 hne₁
    have hc₂ := bergeK3Idx_pair_char u₂.1 v₂.1 hne₂
    change bergeK3Idx u₁.1 v₁.1 = bergeK3Idx u₂.1 v₂.1 at hidx
    have hsym : s(u₁.1, v₁.1) = s(u₂.1, v₂.1) := by
      obtain ⟨k, hk⟩ : ∃ k : Fin 3, bergeK3Idx u₁.1 v₁.1 = k := ⟨_, rfl⟩
      fin_cases k
      · exact (hc₁.1.mp hk).trans (hc₂.1.mp (hidx ▸ hk)).symm
      · exact (hc₁.2.1.mp hk).trans (hc₂.2.1.mp (hidx ▸ hk)).symm
      · exact (hc₁.2.2.mp hk).trans (hc₂.2.2.mp (hidx ▸ hk)).symm
    apply Subtype.ext
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Sym2.eq_iff]; exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
    · rw [Sym2.eq_iff]; exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  refine ⟨⟨φfun, hφ_inj⟩, fun ⟨e, _⟩ w hw ↦ ?_⟩
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.mem_iff] at hw
  rcases hw with hwu | hwv
  · rw [hwu]; exact mem_bergeK3EdgeOfIdx_of_bergeK3Idx_eq rfl
  · rw [hwv]; exact mem_bergeK3EdgeOfIdx_of_bergeK3Idx_eq (bergeK3Idx_symm u.1 v.1).symm

private lemma bergeK3Hypergraph_not_one_tough : ¬ IsHypergraphTough bergeK3Hypergraph 1 := by
  rw [isHypergraphTough_iff]
  intro htough
  have hdel : hypergraphDelete bergeK3Hypergraph ({0} : Set (Fin 3)) =
      Hypergraph.trivialOn {1, 2} := by
    ext x
    · simp only [hypergraphDelete_vertexSet, bergeK3Hypergraph, Hypergraph.trivialOn_vertexSet]
      fin_cases x <;> simp
    · rw [hypergraphDelete_edgeSet, Hypergraph.trivialOn_edgeSet]
      simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl | rfl) hdisj
      · exact Set.disjoint_left.mp hdisj (by simp) rfl
      · exact Set.disjoint_left.mp hdisj (by simp) rfl
      · exact Set.disjoint_left.mp hdisj (by simp) rfl
  have hcomp2 : (hypergraphDelete bergeK3Hypergraph ({0} : Set (Fin 3))).componentCount = 2 := by
    rw [hdel, Hypergraph.trivialOn_componentCount, Set.ncard_pair (by decide)]
  have hineq := htough {0} (Set.subset_univ _) (by omega)
  have hS1 : ({0} : Set (Fin 3)).ncard = 1 := Set.ncard_singleton 0
  rw [hcomp2, hS1] at hineq
  norm_num at hineq

private lemma bergeK3Hypergraph_isHalfTough : IsHypergraphTough bergeK3Hypergraph (1 / 2) := by
  rw [isHypergraphTough_iff]
  intro S _ hcomp
  have hadd := ncard_sdiff_univ_fin (n := 3) S
  by_cases hS : 1 ≤ S.ncard
  · have hleV := componentCount_le_ncard (H := hypergraphDelete bergeK3Hypergraph S)
      (Set.toFinite _)
    have hVK : V(hypergraphDelete bergeK3Hypergraph S) = Set.univ \ S :=
      hypergraphDelete_vertexSet bergeK3Hypergraph S
    rw [hVK] at hleV
    have hc2 : (hypergraphDelete bergeK3Hypergraph S).componentCount ≤ 2 := by omega
    have hcR : ((hypergraphDelete bergeK3Hypergraph S).componentCount : ℝ) ≤ 2 := by
      exact_mod_cast hc2
    have hSR : (1 : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hS
    calc (1 / 2 : ℝ) * ((hypergraphDelete bergeK3Hypergraph S).componentCount : ℝ)
        ≤ (1 / 2 : ℝ) * 2 := mul_le_mul_of_nonneg_left hcR (by norm_num)
      _ = 1 := by norm_num
      _ ≤ (S.ncard : ℝ) := hSR
  · have hS0 : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp (by omega)
    have hK_eq : hypergraphDelete bergeK3Hypergraph S = bergeK3Hypergraph := by
      rw [hS0, hypergraphDelete_empty]
    have hconn : bergeK3Hypergraph.IsConnected := by
      refine ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩
      have h01 : bergeK3Hypergraph.VertReachable 0 1 :=
        Hypergraph.VertReachable.of_mem_edgeSet (H := bergeK3Hypergraph) (Or.inl rfl)
          (by simp) (by simp)
      have h02 : bergeK3Hypergraph.VertReachable 0 2 :=
        Hypergraph.VertReachable.of_mem_edgeSet (H := bergeK3Hypergraph) (Or.inr (Or.inl rfl))
          (by simp) (by simp)
      fin_cases u <;> fin_cases v
      · exact Hypergraph.VertReachable.refl (Set.mem_univ 0)
      · exact h01
      · exact h02
      · exact h01.symm
      · exact Hypergraph.VertReachable.refl (Set.mem_univ 1)
      · exact h01.symm.trans h02
      · exact h02.symm
      · exact h02.symm.trans h01
      · exact Hypergraph.VertReachable.refl (Set.mem_univ 2)
    have hcomp1 := (Hypergraph.isConnected_iff_componentCount_eq_one _).mp hconn
    rw [hK_eq] at hcomp
    omega

/-- Concrete `Fin 3` witness (`arxiv.tex:160, 176, 185-186` of `arXiv:2304.14172v3`):
the hypergraph `H` with `V(H) = Set.univ` and `E(H) = {{0, 1}, {0, 2}, {0, 1, 2}}` is complete
(`IsCompleteHypergraph H`, containing a Berge-`K_3`), yet admits the vertex cutset `{0}`
(`c(H - {0}) = 2`) so `IsHypergraphTough H (1 / 2)` and `¬ IsHypergraphTough H 1`. -/
theorem completeHypergraph_not_one_tough_fin_three :
    ∃ H : Hypergraph (Fin 3),
      V(H) = Set.univ ∧
      E(H) = {{0, 1}, {0, 2}, {0, 1, 2}} ∧
      H.HasNonemptyEdges ∧
      IsCompleteHypergraph H ∧
      IsHypergraphTough H (1 / 2) ∧
      ¬ IsHypergraphTough H 1 := by
  refine ⟨bergeK3Hypergraph, rfl, rfl, ?_, bergeK3Hypergraph_isComplete,
    bergeK3Hypergraph_isHalfTough, bergeK3Hypergraph_not_one_tough⟩
  rintro e (rfl | rfl | rfl) <;> exact ⟨0, by simp⟩

/-- Concrete `Fin 3` witness (`arxiv.tex:160, 175-176, 185-186` of `arXiv:2304.14172v3`):
the Berge-complete hypergraph `H` on `Fin 3` with `E(H) = {{0, 1}, {0, 2}, {0, 1, 2}}` has
`hypergraphToughness H = ⊤` (`τ(H) = ∞`), whereas its incidence graph has finite `Y`-toughness
`((1 / 2 : ℝ) : EReal) ≤ yToughness H.leviGraph (leviY H) < ((1 : ℝ) : EReal)` and
`yToughness H.leviGraph (leviY H) ≠ hypergraphToughness H`. -/
theorem completeHypergraph_toughness_ne_yToughness_fin_three :
    ∃ H : Hypergraph (Fin 3),
      V(H) = Set.univ ∧
      E(H) = {{0, 1}, {0, 2}, {0, 1, 2}} ∧
      H.HasNonemptyEdges ∧
      IsCompleteHypergraph H ∧
      hypergraphToughness H = ⊤ ∧
      ((1 / 2 : ℝ) : EReal) ≤ yToughness H.leviGraph (leviY H) ∧
      yToughness H.leviGraph (leviY H) < ((1 : ℝ) : EReal) ∧
      yToughness H.leviGraph (leviY H) ≠ hypergraphToughness H := by
  have hne : bergeK3Hypergraph.HasNonemptyEdges := by
    rintro e (rfl | rfl | rfl) <;> exact ⟨0, by simp⟩
  have hhalf : ((1 / 2 : ℝ) : EReal) ≤
      yToughness bergeK3Hypergraph.leviGraph (leviY bergeK3Hypergraph) :=
    coe_le_yToughness_iff.mpr
      ((isHypergraphTough_iff_leviGraph_isYTough bergeK3Hypergraph hne (1 / 2)).mp
        bergeK3Hypergraph_isHalfTough)
  have hnot1 : ¬ ((1 : ℝ) : EReal) ≤
      yToughness bergeK3Hypergraph.leviGraph (leviY bergeK3Hypergraph) := by
    rw [coe_le_yToughness_iff, ← isHypergraphTough_iff_leviGraph_isYTough bergeK3Hypergraph hne 1]
    exact bergeK3Hypergraph_not_one_tough
  have hlt1 : yToughness bergeK3Hypergraph.leviGraph (leviY bergeK3Hypergraph) <
      ((1 : ℝ) : EReal) := lt_of_not_ge hnot1
  have htop : hypergraphToughness bergeK3Hypergraph = ⊤ :=
    hypergraphToughness_eq_top_of_isComplete bergeK3Hypergraph_isComplete
  have hne_top : yToughness bergeK3Hypergraph.leviGraph (leviY bergeK3Hypergraph) ≠
      hypergraphToughness bergeK3Hypergraph := by
    rw [htop]
    exact ne_of_lt (hlt1.trans (EReal.coe_lt_top 1))
  exact ⟨bergeK3Hypergraph, rfl, rfl, hne, bergeK3Hypergraph_isComplete,
    htop, hhalf, hlt1, hne_top⟩

end CompleteVsToughWitness

section MultiHypergraphWitness

private def noncompleteMultiHypergraph : MultiHypergraph (Fin 4) (Fin 6) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | 0 => {0, 1}
    | 1 => {0, 1}
    | 2 => {1, 2}
    | 3 => {2, 3}
    | 4 => {0, 3}
    | 5 => {0, 1, 2}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

private lemma induce_triple_isConnected {T : Finset (Fin 4)} {a b c : Fin 4}
    (hb : b ∈ T) (hT : ∀ x ∈ T, x = a ∨ x = b ∨ x = c)
    {e₁ e₂ : Fin 6}
    (he₁ : noncompleteMultiHypergraph.inc e₁ ⊆ T)
    (ha₁ : a ∈ noncompleteMultiHypergraph.inc e₁)
    (hb₁ : b ∈ noncompleteMultiHypergraph.inc e₁)
    (he₂ : noncompleteMultiHypergraph.inc e₂ ⊆ T)
    (hb₂ : b ∈ noncompleteMultiHypergraph.inc e₂)
    (hc₂ : c ∈ noncompleteMultiHypergraph.inc e₂) :
    (noncompleteMultiHypergraph.induce T).IsConnected := by
  let K := noncompleteMultiHypergraph.induce T
  have he₁K : e₁ ∈ K.edges :=
    MultiHypergraph.mem_induce_edges_iff.mpr ⟨Finset.mem_univ _, he₁⟩
  have he₂K : e₂ ∈ K.edges :=
    MultiHypergraph.mem_induce_edges_iff.mpr ⟨Finset.mem_univ _, he₂⟩
  have hab : K.VertReachable a b :=
    MultiHypergraph.VertReachable.of_mem_inc he₁K
      (by rw [MultiHypergraph.induce_inc_of_mem he₁K]; exact ha₁)
      (by rw [MultiHypergraph.induce_inc_of_mem he₁K]; exact hb₁)
  have hbc : K.VertReachable b c :=
    MultiHypergraph.VertReachable.of_mem_inc he₂K
      (by rw [MultiHypergraph.induce_inc_of_mem he₂K]; exact hb₂)
      (by rw [MultiHypergraph.induce_inc_of_mem he₂K]; exact hc₂)
  have hbK : b ∈ K.verts :=
    MultiHypergraph.mem_induce_verts_iff.mpr ⟨Finset.mem_univ _, hb⟩
  have hreach_b : ∀ x ∈ K.verts, K.VertReachable x b := by
    intro x hx
    have hxT : x ∈ T := (MultiHypergraph.mem_induce_verts_iff.mp hx).2
    rcases hT x hxT with rfl | rfl | rfl
    · exact hab
    · exact MultiHypergraph.VertReachable.refl hbK
    · exact hbc.symm
  exact ⟨⟨b, hbK⟩, fun u hu v hv ↦ (hreach_b u hu).trans (hreach_b v hv).symm⟩

private lemma noncompleteMultiHypergraph_isConnected :
    noncompleteMultiHypergraph.IsConnected := by
  have h01 : noncompleteMultiHypergraph.VertReachable 0 1 :=
    MultiHypergraph.VertReachable.of_mem_inc (e := 0) (Finset.mem_univ _)
      (by decide) (by decide)
  have h12 : noncompleteMultiHypergraph.VertReachable 1 2 :=
    MultiHypergraph.VertReachable.of_mem_inc (e := 2) (Finset.mem_univ _)
      (by decide) (by decide)
  have h23 : noncompleteMultiHypergraph.VertReachable 2 3 :=
    MultiHypergraph.VertReachable.of_mem_inc (e := 3) (Finset.mem_univ _)
      (by decide) (by decide)
  have hreach1 : ∀ x : Fin 4, noncompleteMultiHypergraph.VertReachable x 1 := fun x ↦ by
    fin_cases x
    · exact h01
    · exact MultiHypergraph.VertReachable.refl (Finset.mem_univ _)
    · exact h12.symm
    · exact h23.symm.trans h12.symm
  exact ⟨⟨1, Finset.mem_univ _⟩, fun u _ v _ ↦ (hreach1 u).trans (hreach1 v).symm⟩

private lemma noncompleteMultiHypergraph_cutset :
    2 ≤ (noncompleteMultiHypergraph.induce (noncompleteMultiHypergraph.verts \ {1,
      3})).componentCount := by
  let T : Finset (Fin 4) := noncompleteMultiHypergraph.verts \ {1, 3}
  let K := noncompleteMultiHypergraph.induce T
  have hno_edges : K.edges = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    have hsub := (MultiHypergraph.mem_induce_edges_iff.mp he).2
    fin_cases e
    · exact (by decide : (1 : Fin 4) ∉ T) (hsub (by decide))
    · exact (by decide : (1 : Fin 4) ∉ T) (hsub (by decide))
    · exact (by decide : (1 : Fin 4) ∉ T) (hsub (by decide))
    · exact (by decide : (3 : Fin 4) ∉ T) (hsub (by decide))
    · exact (by decide : (3 : Fin 4) ∉ T) (hsub (by decide))
    · exact (by decide : (1 : Fin 4) ∉ T) (hsub (by decide))
  have hnot_reach : ¬ K.VertReachable 0 2 := fun h ↦ by
    have hstay : ∀ x y : Fin 4, Relation.ReflTransGen K.Adj x y → x = y := by
      intro x y hr
      induction hr with
      | refl => rfl
      | tail _ ha =>
        rcases ha with ⟨e, he, _, _⟩
        rw [hno_edges] at he
        exact False.elim (Finset.notMem_empty _ he)
    exact (by decide : (0 : Fin 4) ≠ 2) (hstay 0 2 h.2.2)
  have h0K : (0 : Fin 4) ∈ K.verts :=
    MultiHypergraph.mem_induce_verts_iff.mpr ⟨Finset.mem_univ _, by decide⟩
  have h2K : (2 : Fin 4) ∈ K.verts :=
    MultiHypergraph.mem_induce_verts_iff.mpr ⟨Finset.mem_univ _, by decide⟩
  have hne_c : K.componentOf 0 ≠ K.componentOf 2 := fun heq ↦
    hnot_reach ((K.componentOf_eq_componentOf_iff h0K).mp heq)
  have hsub_c : ({K.componentOf 0, K.componentOf 2} : Finset (Finset (Fin 4))) ⊆ K.components := by
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact MultiHypergraph.mem_components_iff.mpr ⟨0, h0K, rfl⟩
    · exact MultiHypergraph.mem_components_iff.mpr ⟨2, h2K, rfl⟩
  rw [MultiHypergraph.componentCount_def]
  exact (Finset.card_pair hne_c).symm.trans_le (Finset.card_le_card hsub_c)

private lemma noncompleteMultiHypergraph_one_tough :
    ∀ S ⊆ noncompleteMultiHypergraph.verts,
      2 ≤ (noncompleteMultiHypergraph.induce
        (noncompleteMultiHypergraph.verts \ S)).componentCount →
      (noncompleteMultiHypergraph.induce (noncompleteMultiHypergraph.verts \ S)).componentCount ≤
        S.card := by
  intro S _ hcomp
  by_cases hS2 : 2 ≤ S.card
  · have hcomp_le :
        (noncompleteMultiHypergraph.induce (noncompleteMultiHypergraph.verts \ S)).componentCount ≤
          (noncompleteMultiHypergraph.induce
            (noncompleteMultiHypergraph.verts \ S)).verts.card := by
      rw [MultiHypergraph.componentCount_def, MultiHypergraph.components_def]
      exact @Finset.card_image_le _ _ _ _ (Classical.decEq _)
    have hverts_le :
        (noncompleteMultiHypergraph.induce (noncompleteMultiHypergraph.verts \ S)).verts.card ≤
          (noncompleteMultiHypergraph.verts \ S).card := by
      refine Finset.card_le_card fun v hv ↦ ?_
      exact (MultiHypergraph.mem_induce_verts_iff.mp hv).2
    have hcard_add : (noncompleteMultiHypergraph.verts \ S).card + S.card = 4 := by
      change (Finset.univ \ S).card + S.card = 4
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (Finset.subset_univ S), Finset.card_fin]
    omega
  · by_cases hS0 : S.card = 0
    · rw [Finset.card_eq_zero.mp hS0, Finset.sdiff_empty, MultiHypergraph.induce_verts_self]
        at hcomp
      have h1 : noncompleteMultiHypergraph.componentCount = 1 :=
        (MultiHypergraph.isConnected_iff_componentCount_eq_one _).mp
          noncompleteMultiHypergraph_isConnected
      omega
    · have hS1 : S.card = 1 := by omega
      obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hS1
      have hconn : (noncompleteMultiHypergraph.induce
          (noncompleteMultiHypergraph.verts \ {s})).IsConnected := by
        fin_cases s
        · exact induce_triple_isConnected (a := 1) (b := 2) (c := 3) (e₁ := 2) (e₂ := 3)
            (by decide) (fun x hx ↦ by revert hx; fin_cases x <;> decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact induce_triple_isConnected (a := 2) (b := 3) (c := 0) (e₁ := 3) (e₂ := 4)
            (by decide) (fun x hx ↦ by revert hx; fin_cases x <;> decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact induce_triple_isConnected (a := 3) (b := 0) (c := 1) (e₁ := 4) (e₂ := 0)
            (by decide) (fun x hx ↦ by revert hx; fin_cases x <;> decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact induce_triple_isConnected (a := 0) (b := 1) (c := 2) (e₁ := 0) (e₂ := 2)
            (by decide) (fun x hx ↦ by revert hx; fin_cases x <;> decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h1 := (MultiHypergraph.isConnected_iff_componentCount_eq_one _).mp hconn
      omega

/-- Connected, non-2-uniform `1`-tough `MultiHypergraph` on `Fin 4` with parallel hyperedges
(`0 ≠ 1` with `inc 0 = inc 1`), non-adjacent vertex pair `{1, 3}`, and separating vertex cutset
`{1, 3}` (`componentCount = 2`), witnessing genuine multi-hypergraph structure. -/
theorem exists_intended_domain_noncomplete_multiHypergraph :
    ∃ H : MultiHypergraph (Fin 4) (Fin 6),
      H.verts = Finset.univ ∧
      (∀ e ∈ H.edges, (H.inc e).Nonempty) ∧
      (∃ e₁ ∈ H.edges, ∃ e₂ ∈ H.edges, e₁ ≠ e₂ ∧ H.inc e₁ = H.inc e₂) ∧
      ¬ H.IsUniform 2 ∧
      H.IsConnected ∧
      (∃ u ∈ H.verts, ∃ v ∈ H.verts, u ≠ v ∧ ¬ ∃ e ∈ H.edges, u ∈ H.inc e ∧ v ∈ H.inc e) ∧
      (∃ S ⊆ H.verts, 2 ≤ (H.induce (H.verts \ S)).componentCount) ∧
      (∀ S ⊆ H.verts, 2 ≤ (H.induce (H.verts \ S)).componentCount →
        (H.induce (H.verts \ S)).componentCount ≤ S.card) := by
  refine ⟨noncompleteMultiHypergraph, rfl, fun e _ ↦ by fin_cases e <;> decide,
    ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, by decide, rfl⟩,
    fun hu ↦ by have h5 := hu 5 (Finset.mem_univ _); revert h5; decide,
    noncompleteMultiHypergraph_isConnected,
    ⟨1, Finset.mem_univ _, 3, Finset.mem_univ _, by decide,
      fun ⟨e, _, h1, h3⟩ ↦ by fin_cases e <;> revert h1 h3 <;> decide⟩,
    ⟨{1, 3}, Finset.subset_univ _, noncompleteMultiHypergraph_cutset⟩,
    noncompleteMultiHypergraph_one_tough⟩

end MultiHypergraphWitness

section SharpnessParity

private def triangleHypergraph : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1, 2}, {0, 2}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma triangleHypergraph_pair_mem {u v : Fin 3} (huv : u ≠ v) :
    ({u, v} : Set (Fin 3)) ∈ E(triangleHypergraph) := by
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · rw [Set.pair_comm]; exact Or.inl rfl
  · exact absurd rfl huv
  · exact Or.inr (Or.inl rfl)
  · rw [Set.pair_comm]; exact Or.inr (Or.inr rfl)
  · rw [Set.pair_comm]; exact Or.inr (Or.inl rfl)
  · exact absurd rfl huv

private lemma triangleHypergraph_isTough : IsHypergraphTough triangleHypergraph 1 := by
  rw [isHypergraphTough_iff]
  intro S _ hcomp
  let K := hypergraphDelete triangleHypergraph S
  have hadd := ncard_sdiff_univ_fin (n := 3) S
  by_cases hS : 2 ≤ S.ncard
  · have hleV := componentCount_le_ncard (H := hypergraphDelete triangleHypergraph S)
      (Set.toFinite _)
    have hVK : V(hypergraphDelete triangleHypergraph S) = Set.univ \ S :=
      hypergraphDelete_vertexSet triangleHypergraph S
    rw [hVK] at hleV
    have hnat : 1 * (hypergraphDelete triangleHypergraph S).componentCount ≤ S.ncard := by omega
    exact_mod_cast hnat
  · have hV_eq : V(K) = Set.univ \ S := hypergraphDelete_vertexSet triangleHypergraph S
    have hVK_ge2 : 2 ≤ V(K).ncard := by rw [hV_eq]; omega
    have hne : V(K).Nonempty := (Set.ncard_pos (Set.toFinite V(K))).mp (by omega)
    have hconn : K.IsConnected := by
      refine ⟨hne, fun u hu v hv ↦ ?_⟩
      by_cases huv : u = v
      · subst huv; exact Hypergraph.VertReachable.refl hu
      · have heK : ({u, v} : Set (Fin 3)) ∈ E(K) := by
          rw [hypergraphDelete_edgeSet]
          refine ⟨triangleHypergraph_pair_mem huv, Set.disjoint_left.mpr ?_⟩
          rintro x (rfl | rfl)
          · exact (hV_eq ▸ hu).2
          · exact (hV_eq ▸ hv).2
        exact Hypergraph.VertReachable.of_mem_edgeSet heK (by simp) (by simp)
    have hcomp1 := (Hypergraph.isConnected_iff_componentCount_eq_one _).mp hconn
    change 2 ≤ K.componentCount at hcomp
    omega

private lemma triangleHypergraph_not_hasBergeKFactor :
    ¬ HasBergeKFactor triangleHypergraph 1 := by
  rw [hasBergeKFactor_iff]
  rintro ⟨F, hF, hdeg⟩
  obtain ⟨hloop, hFV, _⟩ := containsBergeGraph_iff.mp hF
  classical
  have _ : Finite V(triangleHypergraph) := Subtype.finite
  have _ : Finite E(triangleHypergraph) := Subtype.finite
  have _ : Finite F.vertexSet := (hFV ▸ Set.finite_univ).to_subtype
  have _ : Finite F.edgeSet := Subtype.finite
  let _ : Fintype F.vertexSet := Fintype.ofFinite _
  let _ : Fintype F.edgeSet := Fintype.ofFinite _
  have hsum := Graph.sum_sum_incidentEdges_eq_sum_sum_filter_inc F
    (Finset.univ : Finset F.vertexSet) (fun _ ↦ (1 : ℕ))
  have hlhs : ∑ x ∈ (Finset.univ : Finset F.vertexSet),
      ∑ _e ∈ F.incidentEdges {x}, (1 : ℕ) = 3 := by
    have hcard1 : ∀ x : F.vertexSet, (F.incidentEdges {x}).card = 1 := by
      intro x
      rw [Graph.card_incidentEdges_singleton, Graph.incidenceCount_def]
      have hx : ((F.incidenceSet x.1).ncard : ℕ∞) = (1 : ℕ) := by
        rw [(Set.toFinite _).cast_ncard_eq, hdeg x.1]
      exact Nat.cast_injective hx
    simp_rw [Finset.sum_const, smul_eq_mul, mul_one, hcard1, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.card_univ]
    rw [← Nat.card_eq_fintype_card, hFV, Nat.card_coe_set_eq, Set.ncard_univ,
      Nat.card_coe_set_eq, show V(triangleHypergraph) = Set.univ from rfl, fin_univ_ncard]
  have hrhs : ∑ e : F.edgeSet,
      ∑ x ∈ (Finset.univ : Finset F.vertexSet) with F.Inc e.1 x.1, (1 : ℕ) =
      2 * Fintype.card F.edgeSet := by
    have hedge2 : ∀ e : F.edgeSet,
        (Finset.univ.filter fun x : F.vertexSet ↦ F.Inc e.1 x.1).card = 2 := by
      intro e
      obtain ⟨u, v, huv⟩ := F.exists_isLink_of_mem_edgeSet e.2
      have _ : F.Loopless := hloop
      let u' : F.vertexSet := ⟨u, huv.left_mem⟩
      let v' : F.vertexSet := ⟨v, huv.right_mem⟩
      have hne : u' ≠ v' := fun h ↦ huv.ne (congrArg Subtype.val h)
      have hfilt : (Finset.univ.filter fun x : F.vertexSet ↦ F.Inc e.1 x.1) = {u', v'} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
        · rcases hx.eq_or_eq_of_isLink huv with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        · rcases h with rfl | rfl
          · exact huv.inc_left
          · exact huv.inc_right
      rw [hfilt, Finset.card_pair hne]
    simp_rw [Finset.sum_const, smul_eq_mul, mul_one, hedge2, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, mul_comm]
  rw [hlhs, hrhs] at hsum
  omega

/-- Sharpness of the parity hypothesis `Even (k * V(H).ncard)` in Corollary 1.2: `K_3` on `Fin
3` is `1`-tough with `|V(H)| = 3 ≥ 2`,
`1 * |V(H)|` odd, and no Berge-`1`-factor. -/
theorem sharpness_parity_odd_mul :
    ∃ H : Hypergraph (Fin 3),
      V(H) = Set.univ ∧
      H.HasNonemptyEdges ∧
      IsHypergraphTough H 1 ∧
      2 ≤ V(H).ncard ∧
      ¬ Even (1 * V(H).ncard) ∧
      ¬ HasBergeKFactor H 1 := by
  refine ⟨triangleHypergraph, rfl, ?_, triangleHypergraph_isTough, ?_, ?_,
    triangleHypergraph_not_hasBergeKFactor⟩
  · rintro e (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  · rw [show V(triangleHypergraph) = Set.univ from rfl, fin_univ_ncard]; omega
  · rw [show V(triangleHypergraph) = Set.univ from rfl, fin_univ_ncard]; decide

end SharpnessParity

section SharpnessOrder

private def singleEdgeHypergraph : Hypergraph (Fin 2) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma singleEdgeHypergraph_isTough : IsHypergraphTough singleEdgeHypergraph 2 := by
  rw [isHypergraphTough_iff]
  intro S _ hcomp
  have hadd := ncard_sdiff_univ_fin (n := 2) S
  by_cases hS : 1 ≤ S.ncard
  · have hleV := componentCount_le_ncard (H := hypergraphDelete singleEdgeHypergraph S)
      (Set.toFinite _)
    have hVK : V(hypergraphDelete singleEdgeHypergraph S) = Set.univ \ S :=
      hypergraphDelete_vertexSet singleEdgeHypergraph S
    rw [hVK] at hleV
    have hnat : 2 * (hypergraphDelete singleEdgeHypergraph S).componentCount ≤ S.ncard := by omega
    exact_mod_cast hnat
  · have hS0 : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp (by omega)
    have hK_eq : hypergraphDelete singleEdgeHypergraph S = singleEdgeHypergraph := by
      rw [hS0, hypergraphDelete_empty]
    have hconn : singleEdgeHypergraph.IsConnected := by
      refine ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩
      fin_cases u <;> fin_cases v
      · exact Hypergraph.VertReachable.refl (Set.mem_univ 0)
      · exact Hypergraph.VertReachable.of_mem_edgeSet (H := singleEdgeHypergraph) rfl
          (by simp) (by simp)
      · exact Hypergraph.VertReachable.of_mem_edgeSet (H := singleEdgeHypergraph) rfl
          (by simp) (by simp)
      · exact Hypergraph.VertReachable.refl (Set.mem_univ 1)
    have hcomp1 := (Hypergraph.isConnected_iff_componentCount_eq_one _).mp hconn
    rw [hK_eq] at hcomp
    omega

private lemma singleEdgeHypergraph_not_hasBergeKFactor :
    ¬ HasBergeKFactor singleEdgeHypergraph 2 := by
  rw [hasBergeKFactor_iff]
  rintro ⟨F, _, hdeg⟩
  let v₀ : V(singleEdgeHypergraph) := ⟨0, Set.mem_univ 0⟩
  have hle : (F.incidenceSet v₀).encard ≤ (Set.univ : Set E(singleEdgeHypergraph)).encard :=
    Set.encard_le_encard (Set.subset_univ _)
  rw [hdeg v₀, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_coe_set_eq] at hle
  have hE1 : E(singleEdgeHypergraph).ncard = 1 := Set.ncard_singleton _
  rw [hE1, Nat.cast_one] at hle
  exact absurd hle (by decide)

/-- Sharpness of the order hypothesis `k + 1 ≤ V(H).ncard` in Corollary 1.2: a single `2`-edge
on `Fin 2` is `2`-tough with
`Even (2 * |V(H)|)` and `|V(H)| = 2 < 3`, yet has no Berge-`2`-factor. -/
theorem sharpness_order_lt_succ :
    ∃ H : Hypergraph (Fin 2),
      V(H) = Set.univ ∧
      H.HasNonemptyEdges ∧
      IsHypergraphTough H 2 ∧
      Even (2 * V(H).ncard) ∧
      V(H).ncard < 3 ∧
      ¬ HasBergeKFactor H 2 := by
  refine ⟨singleEdgeHypergraph, rfl, ?_, singleEdgeHypergraph_isTough, even_two_mul _, ?_,
    singleEdgeHypergraph_not_hasBergeKFactor⟩
  · rintro e rfl; exact ⟨0, by simp⟩
  · rw [show V(singleEdgeHypergraph) = Set.univ from rfl, fin_univ_ncard]; omega

end SharpnessOrder

section SharpnessToughness

private def k23EdgeSet : Set (Set (Fin 5)) :=
  {{0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}}

private lemma mem_k23EdgeSet_iff {e : Set (Fin 5)} :
    e ∈ k23EdgeSet ↔
      ∃ a b : Fin 5, (a = 0 ∨ a = 1) ∧ (b = 2 ∨ b = 3 ∨ b = 4) ∧ e = {a, b} := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, 2, Or.inl rfl, Or.inl rfl, rfl⟩
    · exact ⟨0, 3, Or.inl rfl, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨0, 4, Or.inl rfl, Or.inr (Or.inr rfl), rfl⟩
    · exact ⟨1, 2, Or.inr rfl, Or.inl rfl, rfl⟩
    · exact ⟨1, 3, Or.inr rfl, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨1, 4, Or.inr rfl, Or.inr (Or.inr rfl), rfl⟩
  · rintro ⟨a, b, ha | ha, hb | hb | hb, rfl⟩ <;> subst ha <;> subst hb <;> simp [k23EdgeSet]

private def k23Hypergraph : Hypergraph (Fin 5) where
  vertexSet := Set.univ
  edgeSet := k23EdgeSet
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma k23Hypergraph_not_two_tough : ¬ IsHypergraphTough k23Hypergraph 2 := by
  rw [isHypergraphTough_iff]
  intro htough
  let S : Set (Fin 5) := {0, 1}
  have hdel : hypergraphDelete k23Hypergraph S = Hypergraph.trivialOn {2, 3, 4} := by
    ext x
    · simp only [hypergraphDelete_vertexSet, k23Hypergraph, Hypergraph.trivialOn_vertexSet]
      fin_cases x <;> simp [S]
    · rw [hypergraphDelete_edgeSet, Hypergraph.trivialOn_edgeSet]
      simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro he hdisj
      obtain ⟨a, b, ha, _, rfl⟩ := mem_k23EdgeSet_iff.mp he
      have haS : a ∈ S := by rcases ha with rfl | rfl <;> simp [S]
      exact Set.disjoint_left.mp hdisj (Set.mem_insert a {b}) haS
  have hcomp3 : (hypergraphDelete k23Hypergraph S).componentCount = 3 := by
    rw [hdel, Hypergraph.trivialOn_componentCount]
    have h34 : ({3, 4} : Set (Fin 5)).ncard = 2 := Set.ncard_pair (by decide)
    rw [Set.ncard_insert_of_notMem (by decide) (Set.toFinite _), h34]
  have hineq := htough S (Set.subset_univ _) (by omega)
  have hS2 : S.ncard = 2 := Set.ncard_pair (by decide)
  rw [hcomp3, hS2] at hineq
  norm_num at hineq

private lemma exists_surviving_left_right (S : Set (Fin 5)) (hS : S.ncard < 2) :
    (∃ a : Fin 5, (a = 0 ∨ a = 1) ∧ a ∉ S) ∧
      (∃ b : Fin 5, (b = 2 ∨ b = 3 ∨ b = 4) ∧ b ∉ S) := by
  refine ⟨?_, ?_⟩
  · by_contra hall
    push Not at hall
    have hsub : ({0, 1} : Set (Fin 5)) ⊆ S := by
      rintro x (rfl | rfl)
      · exact hall 0 (Or.inl rfl)
      · exact hall 1 (Or.inr rfl)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
    rw [Set.ncard_pair (by decide)] at hle
    omega
  · by_contra hall
    push Not at hall
    have hsub : ({2, 3, 4} : Set (Fin 5)) ⊆ S := by
      rintro x (rfl | rfl | rfl)
      · exact hall 2 (Or.inl rfl)
      · exact hall 3 (Or.inr (Or.inl rfl))
      · exact hall 4 (Or.inr (Or.inr rfl))
    have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
    have h34 : ({3, 4} : Set (Fin 5)).ncard = 2 := Set.ncard_pair (by decide)
    rw [Set.ncard_insert_of_notMem (by decide) (Set.toFinite _), h34] at hle
    omega

private lemma k23_pair_reachable {S : Set (Fin 5)} {a b : Fin 5}
    (ha : a = 0 ∨ a = 1) (hb : b = 2 ∨ b = 3 ∨ b = 4) (haS : a ∉ S) (hbS : b ∉ S) :
    (hypergraphDelete k23Hypergraph S).VertReachable a b := by
  have he : ({a, b} : Set (Fin 5)) ∈ E(hypergraphDelete k23Hypergraph S) := by
    rw [hypergraphDelete_edgeSet]
    refine ⟨mem_k23EdgeSet_iff.mpr ⟨a, b, ha, hb, rfl⟩, Set.disjoint_left.mpr ?_⟩
    rintro z (rfl | rfl)
    · exact haS
    · exact hbS
  exact Hypergraph.VertReachable.of_mem_edgeSet he (by simp) (by simp)

private lemma k23Hypergraph_isTough : IsHypergraphTough k23Hypergraph (2 / 3) := by
  rw [isHypergraphTough_iff]
  intro S _ hcomp
  let K := hypergraphDelete k23Hypergraph S
  have hS_ge2 : 2 ≤ S.ncard := by
    by_contra hlt
    obtain ⟨⟨a₀, ha₀, ha₀S⟩, ⟨b₀, hb₀, hb₀S⟩⟩ := exists_surviving_left_right S (by omega)
    have hV_eq : V(K) = Set.univ \ S := hypergraphDelete_vertexSet k23Hypergraph S
    have hab : K.VertReachable a₀ b₀ := k23_pair_reachable ha₀ hb₀ ha₀S hb₀S
    have hreach_b₀ : ∀ x ∈ V(K), K.VertReachable x b₀ := by
      intro x hx
      have hxS : x ∉ S := (hV_eq ▸ hx).2
      fin_cases x
      · exact k23_pair_reachable (Or.inl rfl) hb₀ hxS hb₀S
      · exact k23_pair_reachable (Or.inr rfl) hb₀ hxS hb₀S
      · exact (k23_pair_reachable ha₀ (Or.inl rfl) ha₀S hxS).symm.trans hab
      · exact (k23_pair_reachable ha₀ (Or.inr (Or.inl rfl)) ha₀S hxS).symm.trans hab
      · exact (k23_pair_reachable ha₀ (Or.inr (Or.inr rfl)) ha₀S hxS).symm.trans hab
    have hconn : K.IsConnected :=
      ⟨⟨b₀, hV_eq ▸ ⟨Set.mem_univ b₀, hb₀S⟩⟩, fun u hu v hv ↦
        (hreach_b₀ u hu).trans (hreach_b₀ v hv).symm⟩
    have hcomp1 : K.componentCount = 1 :=
      (Hypergraph.isConnected_iff_componentCount_eq_one _).mp hconn
    change 2 ≤ K.componentCount at hcomp
    omega
  have hadd := ncard_sdiff_univ_fin (n := 5) S
  have hleV := componentCount_le_ncard (H := hypergraphDelete k23Hypergraph S)
    (Set.toFinite _)
  have hVK : V(hypergraphDelete k23Hypergraph S) = Set.univ \ S :=
    hypergraphDelete_vertexSet k23Hypergraph S
  rw [hVK] at hleV
  have hc3 : (hypergraphDelete k23Hypergraph S).componentCount ≤ 3 := by omega
  have hcR : ((hypergraphDelete k23Hypergraph S).componentCount : ℝ) ≤ 3 := by exact_mod_cast hc3
  have hSR : (2 : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hS_ge2
  calc (2 / 3 : ℝ) * ((hypergraphDelete k23Hypergraph S).componentCount : ℝ)
      ≤ (2 / 3 : ℝ) * 3 := mul_le_mul_of_nonneg_left hcR (by norm_num)
    _ = 2 := by norm_num
    _ ≤ (S.ncard : ℝ) := hSR

private lemma eq_right_of_mem_k23Edge {y : V(k23Hypergraph)} {e : E(k23Hypergraph)}
    (hy : y.1 = 2 ∨ y.1 = 3 ∨ y.1 = 4) (hye : y.1 ∈ e.1) :
    ∃ a : Fin 5, (a = 0 ∨ a = 1) ∧ e.1 = {a, y.1} := by
  obtain ⟨a, b, ha, hb, heq⟩ := mem_k23EdgeSet_iff.mp e.2
  rw [heq] at hye
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hye
  rcases hye with hya | hyb
  · rcases ha with rfl | rfl <;> rcases hy with hy | hy | hy <;>
      exact absurd (hya.symm.trans hy) (by decide)
  · exact ⟨a, ha, by rw [heq, hyb]⟩

private lemma k23Hypergraph_not_hasBergeKFactor :
    ¬ HasBergeKFactor k23Hypergraph 2 := by
  rw [hasBergeKFactor_iff]
  rintro ⟨F, hF, hdeg⟩
  obtain ⟨hloop, _, hlink⟩ := containsBergeGraph_iff.mp hF
  classical
  let v₀ : V(k23Hypergraph) := ⟨0, Set.mem_univ 0⟩
  let v₁ : V(k23Hypergraph) := ⟨1, Set.mem_univ 1⟩
  let v₂ : V(k23Hypergraph) := ⟨2, Set.mem_univ 2⟩
  let v₃ : V(k23Hypergraph) := ⟨3, Set.mem_univ 3⟩
  let v₄ : V(k23Hypergraph) := ⟨4, Set.mem_univ 4⟩
  let X : Finset V(k23Hypergraph) := {v₀, v₁}
  let Y : Finset V(k23Hypergraph) := {v₂, v₃, v₄}
  have hY_sub : ∀ y ∈ Y, y.1 = 2 ∨ y.1 = 3 ∨ y.1 = 4 := by
    intro y hy
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  let incFin : V(k23Hypergraph) → Finset E(k23Hypergraph) := fun v ↦
    (Set.toFinite (F.incidenceSet v)).toFinset
  have hcard2 : ∀ v : V(k23Hypergraph), (incFin v).card = 2 := by
    intro v
    rw [← Set.ncard_coe_finset]
    simp only [incFin, Set.Finite.coe_toFinset]
    have h2 : ((F.incidenceSet v).ncard : ℕ∞) = (2 : ℕ) := by
      rw [(Set.toFinite _).cast_ncard_eq, hdeg v]
    exact Nat.cast_injective h2
  have hdisj : (Y : Set V(k23Hypergraph)).PairwiseDisjoint incFin := by
    intro y₁ hy₁ y₂ hy₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [incFin, Set.Finite.mem_toFinset, Graph.mem_incidenceSet] at he₁ he₂
    obtain ⟨w₁, hw₁⟩ := he₁
    obtain ⟨w₂, hw₂⟩ := he₂
    obtain ⟨a₁, ha₁, he₁_eq⟩ := eq_right_of_mem_k23Edge (hY_sub y₁ hy₁) (hlink e y₁ w₁ hw₁).1
    obtain ⟨a₂, ha₂, he₂_eq⟩ := eq_right_of_mem_k23Edge (hY_sub y₂ hy₂) (hlink e y₂ w₂ hw₂).1
    have hmem : y₁.1 ∈ ({a₂, y₂.1} : Set (Fin 5)) := by rw [← he₂_eq, he₁_eq]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hya | hyy
    · rcases hY_sub y₁ hy₁ with hy | hy | hy <;> rcases ha₂ with rfl | rfl <;>
        exact absurd (hy.symm.trans hya) (by decide)
    · exact hne (Subtype.ext hyy)
  have hsub : Y.biUnion incFin ⊆ X.biUnion incFin := by
    intro e he
    obtain ⟨y, hyY, hey⟩ := Finset.mem_biUnion.mp he
    simp only [incFin, Set.Finite.mem_toFinset, Graph.mem_incidenceSet] at hey
    obtain ⟨z, hlink_yz⟩ := hey
    have _ : F.Loopless := hloop
    have hyz_ne : y ≠ z := hlink_yz.ne
    obtain ⟨a, ha, he_eq⟩ := eq_right_of_mem_k23Edge (hY_sub y hyY) (hlink e y z hlink_yz).1
    have hz_mem : z.1 ∈ ({a, y.1} : Set (Fin 5)) := he_eq ▸ (hlink e y z hlink_yz).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz_mem
    have hz_a : z.1 = a := hz_mem.resolve_right fun h ↦ hyz_ne (Subtype.ext h.symm)
    have hzX : z ∈ X := by
      have hz_eq : z = v₀ ∨ z = v₁ := by
        rcases ha with rfl | rfl
        · exact Or.inl (Subtype.ext hz_a)
        · exact Or.inr (Subtype.ext hz_a)
      rcases hz_eq with rfl | rfl
      · exact Finset.mem_insert_self v₀ {v₁}
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
    refine Finset.mem_biUnion.mpr ⟨z, hzX, ?_⟩
    simp only [incFin, Set.Finite.mem_toFinset, Graph.mem_incidenceSet]
    exact ⟨y, hlink_yz.symm⟩
  have hY_card : (Y.biUnion incFin).card = 6 := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun y _ ↦ hcard2 y,
      Finset.sum_const, smul_eq_mul]
    have hYc : Y.card = 3 := by
      rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
    rw [hYc]
  have hX_card : (X.biUnion incFin).card ≤ 4 := by
    refine (Finset.card_biUnion_le (s := X) (t := incFin)).trans ?_
    rw [Finset.sum_congr rfl fun x _ ↦ hcard2 x, Finset.sum_const, smul_eq_mul]
    have hXc : X.card = 2 := Finset.card_pair (by decide)
    rw [hXc]
  have hle := Finset.card_le_card hsub
  omega

/-- Sharpness of the toughness threshold `τ(H) ≥ k` in Corollary 1.2: `K_{2, 3}` on `Fin 5` is
`(2 / 3)`-tough with
`Even (2 * |V(H)|)` and `|V(H)| = 5 ≥ 3`, yet is not `2`-tough and admits no
Berge-`2`-factor. -/
theorem sharpness_toughness_lt_k :
    ∃ H : Hypergraph (Fin 5),
      V(H) = Set.univ ∧
      H.HasNonemptyEdges ∧
      IsHypergraphTough H (2 / 3) ∧
      ¬ IsHypergraphTough H 2 ∧
      Even (2 * V(H).ncard) ∧
      3 ≤ V(H).ncard ∧
      ¬ HasBergeKFactor H 2 := by
  refine ⟨k23Hypergraph, rfl, ?_, k23Hypergraph_isTough, k23Hypergraph_not_two_tough,
    even_two_mul _, ?_, k23Hypergraph_not_hasBergeKFactor⟩
  · rintro e he
    obtain ⟨a, b, _, _, rfl⟩ := mem_k23EdgeSet_iff.mp he
    exact ⟨a, by simp⟩
  · rw [show V(k23Hypergraph) = Set.univ from rfl, fin_univ_ncard]; omega

end SharpnessToughness

end Papers.arxiv_2304_14172
