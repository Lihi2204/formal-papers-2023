module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Steiner, "Hadwiger’s conjecture and
   topological bounds", arXiv:2312.17130 (v1), https://arxiv.org/abs/2312.17130, DOI:
   https://doi.org/10.1016/j.ejc.2024.104033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Papers.arxiv_2312_17130.Defs

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Dol'nikov–Kříž Clique Minor Bound

This module formalizes Section 2 (Theorem 3) and the accompanying Section 1
tightness observation of Raphael Steiner, *"Hadwiger's conjecture and topological bounds"*
(`arXiv:2312.17130v1`):

1. **Crown graphs $K_{n,n}^*$ and clique minors (`crownGraph_hasCliqueMinor`,
   `isMinor_completeJoin`, `hasCliqueMinor_completeJoin_completeGraph_crownGraph`)**: for the
   canonical bipartite crown graph `SimpleGraph.crownGraph n` on `Fin 2 × Fin n`, its $K_n$-minor
   via the cyclic shift matching for $n \ge 3$, and the $K_t$-minor in the complete join
   $K_{n_1} + K_{n_2,n_2}^*$ whenever $t \le n_1 + n_2$.
2. **Minimality claim and Dol'nikov–Kříž clique minor theorem
   (`exists_hyperedge_subset_colorClass_insert`, `hasCliqueMinor_of_le_twoColorabilityDefect`)**:
   if $U$ is a minimum-cardinality $2$-colorability defect set for a hypergraph $\mathcal{H}$ on a
   finite vertex type with $\emptyset \notin E(\mathcal{H})$ and $G$ admits $\mathcal{H}$ as a
   Kneser representation with $\mathrm{cd}(\mathcal{H}) \ge t \ge 1$, then $G$ contains
   $K_{|U_1|} + K_{|U_2|,|U_2|}^*$ as a subgraph and hence $K_t$ as a minor.
3. **Tightness corollary and concrete non-vacuity witness on $K(5, 2)$
   (`hasCliqueMinor_of_chromaticNumber_eq_twoColorabilityDefect`,
   `empty_notMem_completeUniformHypergraph_edgeSet`, `isKneserRepresentation_kneserGraph`,
   `twoColorabilityDefect_completeUniformHypergraph_fin_five_two`,
   `kneserGraph_fin_five_two_hasCliqueMinor_three`)**: Hadwiger's conjecture holds whenever the
   Dol'nikov–Kříž bound is tight, illustrated on the Petersen graph $K(5, 2)$ via the canonical
   complete $2$-uniform hypergraph `(TauCeti.UniformHypergraph.complete 2 (Fin 5)).toHypergraph`
   with $\mathrm{cd}(\mathcal{H}_{5,2}) = 3$.

## Main declarations

* `crownGraph_hasCliqueMinor`, `isMinor_completeJoin`,
  `hasCliqueMinor_completeJoin_completeGraph_crownGraph`.
* `exists_hyperedge_subset_colorClass_insert`, `hasCliqueMinor_of_le_twoColorabilityDefect`.
* `hasCliqueMinor_of_chromaticNumber_eq_twoColorabilityDefect`,
  `empty_notMem_completeUniformHypergraph_edgeSet`, `isKneserRepresentation_kneserGraph`,
  `twoColorabilityDefect_completeUniformHypergraph_fin_five_two`,
  `kneserGraph_fin_five_two_hasCliqueMinor_three`.

## Source correspondence

Corresponds to `main.tex`:
* Section 1, `\label{thm:dolnikov}` (`hasCliqueMinor_of_le_twoColorabilityDefect`) and tightness
  remark (`hasCliqueMinor_of_chromaticNumber_eq_twoColorabilityDefect`,
  `kneserGraph_fin_five_two_hasCliqueMinor_three`).
* Section 2, Claim 1 (`exists_hyperedge_subset_colorClass_insert`), crown graph $K_{n,n}^*$
  (`SimpleGraph.crownGraph`), and Claim 2 (`crownGraph_hasCliqueMinor`,
  `hasCliqueMinor_completeJoin_completeGraph_crownGraph`).
-/

@[expose] public section

namespace Papers.arxiv_2312_17130

open SimpleGraph Finset Hypergraph

/-! ### 1. Crown Graphs and Clique Minors in Joins -/

section CrownGraph

private def cyclicSucc {n : ℕ} (hn : 0 < n) (x : Fin n) : Fin n :=
  ⟨(x.val + 1) % n, Nat.mod_lt _ hn⟩

private lemma cyclicSucc_injective {n : ℕ} (hn : 0 < n) : Function.Injective (cyclicSucc hn) := by
  intro x y h
  have hval : (x.val + 1) % n = (y.val + 1) % n := congrArg Fin.val h
  ext
  by_cases hx : x.val + 1 < n <;> by_cases hy : y.val + 1 < n
  · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hval; omega
  · have hy_eq : y.val + 1 = n := by omega
    rw [Nat.mod_eq_of_lt hx, hy_eq, Nat.mod_self] at hval; omega
  · have hx_eq : x.val + 1 = n := by omega
    rw [hx_eq, Nat.mod_self, Nat.mod_eq_of_lt hy] at hval; omega
  · omega

private lemma cyclicSucc_ne_self {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    cyclicSucc (by omega) x ≠ x := by
  intro h
  have hval : (x.val + 1) % n = x.val := congrArg Fin.val h
  by_cases hx : x.val + 1 < n
  · rw [Nat.mod_eq_of_lt hx] at hval; omega
  · have hx_eq : x.val + 1 = n := by omega
    rw [hx_eq, Nat.mod_self] at hval; omega

private lemma cyclicSucc_cyclicSucc_ne_self {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    cyclicSucc (by omega) (cyclicSucc (by omega) x) ≠ x := by
  intro h
  have hval : ((x.val + 1) % n + 1) % n = x.val := congrArg Fin.val h
  by_cases hx1 : x.val + 1 < n
  · rw [Nat.mod_eq_of_lt hx1] at hval
    by_cases hx2 : x.val + 2 < n
    · rw [Nat.mod_eq_of_lt hx2] at hval; omega
    · have hx2_eq : x.val + 2 = n := by omega
      rw [hx2_eq, Nat.mod_self] at hval; omega
  · have hx1_eq : x.val + 1 = n := by omega
    rw [hx1_eq, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 1 < n)] at hval; omega

/-- Every crown graph $K_{n,n}^*$ (`SimpleGraph.crownGraph n`) contains $K_n$ as a minor. For
$n \le 2$ singleton branch sets suffice; for $n \ge 3$ contracting the cyclic shift matching
$\{(0, x)(1, (x + 1) \bmod n) : x \in \mathrm{Fin}\,n\}$ yields $K_n$. -/
theorem crownGraph_hasCliqueMinor (n : ℕ) : (SimpleGraph.crownGraph n).HasCliqueMinor n := by
  rcases Nat.lt_trichotomy n 2 with hn1 | rfl | hn3
  · rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨Fin.elim0, fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x,
        fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x⟩
    · have hn_eq : n = 1 := by omega
      subst hn_eq
      refine ⟨fun x ↦ {(0, x)}, fun x ↦ Set.singleton_nonempty _, fun x ↦ ?_,
        fun x y hne ↦ absurd (Subsingleton.elim x y) hne,
        fun {x y} hadj ↦ absurd (Subsingleton.elim x y) hadj⟩
      rw [connected_iff]
      exact ⟨Preconnected.of_subsingleton, ⟨⟨(0, x), Set.mem_singleton _⟩⟩⟩
  · refine ⟨fun x ↦ {(x, x)}, fun x ↦ Set.singleton_nonempty _, fun x ↦ ?_, ?_, ?_⟩
    · rw [connected_iff]
      exact ⟨Preconnected.of_subsingleton, ⟨⟨(x, x), Set.mem_singleton _⟩⟩⟩
    · intro x y hne
      exact Set.disjoint_singleton.mpr fun h ↦ hne (congrArg Prod.fst h)
    · intro x y hne
      exact ⟨(x, x), Set.mem_singleton _, (y, y), Set.mem_singleton _,
        SimpleGraph.crownGraph_adj.mpr ⟨hne, hne⟩⟩
  · have hn0 : 0 < n := by omega
    let s : Fin n → Fin n := cyclicSucc hn0
    let B : Fin n → Set (Fin 2 × Fin n) := fun x ↦ {(0, x), (1, s x)}
    refine ⟨B, fun x ↦ ⟨(0, x), Set.mem_insert _ _⟩, fun x ↦ ?_, fun x y hne ↦ ?_,
      fun {x y} hne ↦ ?_⟩
    · rw [connected_iff]
      have hadj0 : (SimpleGraph.crownGraph n).Adj (0, x) (1, s x) :=
        SimpleGraph.crownGraph_adj.mpr ⟨by simp, (cyclicSucc_ne_self (by omega) x).symm⟩
      refine ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ ?_, ⟨⟨(0, x), Set.mem_insert _ _⟩⟩⟩
      simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact Reachable.refl _
      · exact Adj.reachable hadj0
      · exact Adj.reachable hadj0.symm
      · exact Reachable.refl _
    · dsimp only
      rw [Set.disjoint_left]
      intro p hp hq
      simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exact hne (congrArg Prod.snd (hp.symm.trans hq))
      · exact absurd (congrArg Prod.fst (hp.symm.trans hq)) (by simp)
      · exact absurd (congrArg Prod.fst (hp.symm.trans hq)) (by simp)
      · exact hne (cyclicSucc_injective hn0 (congrArg Prod.snd (hp.symm.trans hq)))
    · by_cases hxs : x = s y
      · refine ⟨(1, s x), Set.mem_insert_of_mem _ (Set.mem_singleton _),
          (0, y), Set.mem_insert _ _, SimpleGraph.crownGraph_adj.mpr ⟨by simp, ?_⟩⟩
        intro heq
        rw [hxs] at heq
        exact cyclicSucc_cyclicSucc_ne_self hn3 y heq
      · exact ⟨(0, x), Set.mem_insert _ _,
          (1, s y), Set.mem_insert_of_mem _ (Set.mem_singleton _),
          SimpleGraph.crownGraph_adj.mpr ⟨by simp, hxs⟩⟩

/-- Complete joins preserve the graph minor relation: if $H_1$ is a minor of $G_1$ and $H_2$ is a
minor of $G_2$, then $H_1 + H_2$ is a minor of $G_1 + G_2$. -/
theorem isMinor_completeJoin {W₁ W₂ V₁ V₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : IsMinor H₁ G₁) (h₂ : IsMinor H₂ G₂) :
    IsMinor (H₁.completeJoin H₂) (G₁.completeJoin G₂) := by
  rcases h₁ with ⟨B₁, hB₁⟩
  rcases h₂ with ⟨B₂, hB₂⟩
  refine ⟨Sum.elim (fun w ↦ Sum.inl '' B₁ w) (fun w ↦ Sum.inr '' B₂ w),
    fun u ↦ ?_, fun u ↦ ?_, fun u v hne ↦ ?_, fun {u v} hadj ↦ ?_⟩
  · rcases u with w | w
    · exact (hB₁.nonempty w).image Sum.inl
    · exact (hB₂.nonempty w).image Sum.inr
  · rcases u with w | w
    · let φ : G₁.induce (B₁ w) ≃g (G₁.completeJoin G₂).induce (Sum.inl '' B₁ w) :=
        { toEquiv := Equiv.Set.image Sum.inl (B₁ w) Sum.inl_injective
          map_rel_iff' := by simp }
      exact φ.connected_iff.mp (hB₁.connected w)
    · let φ : G₂.induce (B₂ w) ≃g (G₁.completeJoin G₂).induce (Sum.inr '' B₂ w) :=
        { toEquiv := Equiv.Set.image Sum.inr (B₂ w) Sum.inr_injective
          map_rel_iff' := by simp }
      exact φ.connected_iff.mp (hB₂.connected w)
  · rcases u with u | u <;> rcases v with v | v
    · exact Set.disjoint_image_of_injective Sum.inl_injective
        (hB₁.disjoint fun h ↦ hne (congrArg Sum.inl h))
    · rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
    · rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
    · exact Set.disjoint_image_of_injective Sum.inr_injective
        (hB₂.disjoint fun h ↦ hne (congrArg Sum.inr h))
  · rcases u with u | u <;> rcases v with v | v
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB₁.exists_adj hadj
      exact ⟨.inl x, ⟨x, hx, rfl⟩, .inl y, ⟨y, hy, rfl⟩, hxy⟩
    · obtain ⟨x, hx⟩ := hB₁.nonempty u
      obtain ⟨y, hy⟩ := hB₂.nonempty v
      exact ⟨.inl x, ⟨x, hx, rfl⟩, .inr y, ⟨y, hy, rfl⟩, trivial⟩
    · obtain ⟨x, hx⟩ := hB₂.nonempty u
      obtain ⟨y, hy⟩ := hB₁.nonempty v
      exact ⟨.inr x, ⟨x, hx, rfl⟩, .inl y, ⟨y, hy, rfl⟩, trivial⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB₂.exists_adj hadj
      exact ⟨.inr x, ⟨x, hx, rfl⟩, .inr y, ⟨y, hy, rfl⟩, hxy⟩

private def completeGraphCompleteJoinIso (n₁ n₂ : ℕ) :
    (completeGraph (Fin n₁)).completeJoin (completeGraph (Fin n₂)) ≃g
      completeGraph (Fin (n₁ + n₂)) where
  toEquiv := finSumFinEquiv
  map_rel_iff' {a b} := by
    rcases a with a | a <;> rcases b with b | b
    · simp
    · simp only [completeJoin_adj_inl_inr, top_adj, ne_eq, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, iff_true]
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    · simp only [completeJoin_adj_inr_inl, top_adj, ne_eq, finSumFinEquiv_apply_right,
        finSumFinEquiv_apply_left, iff_true]
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    · simp

/-- For every pair of natural numbers `n₁, n₂` and `t ≤ n₁ + n₂`, the complete join
$K_{n_1} + K_{n_2,n_2}^*$ contains $K_t$ as a minor. -/
theorem hasCliqueMinor_completeJoin_completeGraph_crownGraph {n₁ n₂ t : ℕ} (ht : t ≤ n₁ + n₂) :
    ((completeGraph (Fin n₁)).completeJoin (SimpleGraph.crownGraph n₂)).HasCliqueMinor t := by
  have hsub : IsMinor (completeGraph (Fin t)) (completeGraph (Fin (n₁ + n₂))) :=
    IsMinor.of_injective_of_adj (Fin.castLE_injective ht) fun _ _ hne ↦
      (Fin.castLE_injective ht).ne hne
  have hjoin : IsMinor ((completeGraph (Fin n₁)).completeJoin (completeGraph (Fin n₂)))
      ((completeGraph (Fin n₁)).completeJoin (SimpleGraph.crownGraph n₂)) :=
    isMinor_completeJoin (IsMinor.refl _) (crownGraph_hasCliqueMinor n₂)
  exact ((completeGraphCompleteJoinIso n₁ n₂).symm.isMinor_congr_right.mp hsub).trans hjoin

end CrownGraph

/-! ### 2. Minimality Claim and Dol'nikov–Kříž Clique Minor Bound -/

section DolnikovCliqueMinor

variable {V W : Type*}

/-- **Minimality property of optimal $2$-colorability defect sets**: if `U : Finset V` minimizes
`U.card` among subsets whose deletion leaves `H` $2$-colorable with coloring `f : V → Bool` and
color classes $X_1 = \{v \notin U : f(v) = \mathrm{false}\}$ and
$X_2 = \{v \notin U : f(v) = \mathrm{true}\}$, then for every `u ∈ U` and `b : Bool` there is a
hyperedge `e ∈ E(H)` containing `u` with `e ⊆ (if b then X₂ else X₁) ∪ {u}`. -/
theorem exists_hyperedge_subset_colorClass_insert {H : Hypergraph V}
    {U : Finset V}
    (hU_min : ∀ U' : Finset V, IsTwoColorableAfterDeletion H U' → U.card ≤ U'.card)
    {f : V → Bool}
    (hf : ∀ e ∈ E(H), Disjoint e (U : Set V) →
      (∃ x ∈ e, f x = false) ∧ (∃ y ∈ e, f y = true))
    {u : V} (hu : u ∈ U) (b : Bool) :
    ∃ e ∈ E(H), u ∈ e ∧
      e ⊆ (if b then {v | v ∉ U ∧ f v = true} else {v | v ∉ U ∧ f v = false}) ∪ {u} := by
  classical
  by_contra hno
  push Not at hno
  let U' : Finset V := U.erase u
  let f' : V → Bool := fun v ↦ if v = u then b else f v
  have htwo' : IsTwoColorableAfterDeletion H U' := by
    refine ⟨f', fun e he hdisj' ↦ ?_⟩
    by_cases hue : u ∈ e
    · have hnot_sub : ¬ e ⊆
          (if b then {v | v ∉ U ∧ f v = true} else {v | v ∉ U ∧ f v = false}) ∪ {u} :=
        fun hsub ↦ hno e he hue hsub
      rw [Set.not_subset] at hnot_sub
      obtain ⟨w, hwe, hw_not⟩ := hnot_sub
      simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hw_not
      have hwu : w ≠ u := hw_not.2
      have hwU' : w ∉ (U' : Set V) := Set.disjoint_left.mp hdisj' hwe
      have hwU : w ∉ U := fun hw ↦ hwU' (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwu, hw⟩))
      have hfw : f w = !b := by
        cases hb : b
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, not_and] at hw_not
          have hne_false : f w ≠ false := fun hf0 ↦ hw_not.1 hwU hf0
          cases h : f w <;> simp_all
        · simp only [hb, ↓reduceIte, Set.mem_ofPred_eq, not_and] at hw_not
          have hne_true : f w ≠ true := fun hf1 ↦ hw_not.1 hwU hf1
          cases h : f w <;> simp_all
      cases hb : b
      · exact ⟨⟨u, hue, by simp [f', hb]⟩, ⟨w, hwe, by simp [f', hwu, hfw, hb]⟩⟩
      · exact ⟨⟨w, hwe, by simp [f', hwu, hfw, hb]⟩, ⟨u, hue, by simp [f', hb]⟩⟩
    · have hdisj : Disjoint e (U : Set V) := by
        rw [Set.disjoint_left]
        intro v hve hvU
        have hvu : v ≠ u := fun h ↦ hue (h ▸ hve)
        exact Set.disjoint_left.mp hdisj' hve
          (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hvu, hvU⟩))
      obtain ⟨⟨x, hxe, hfx⟩, ⟨y, hye, hfy⟩⟩ := hf e he hdisj
      have hxu : x ≠ u := fun h ↦ hue (h ▸ hxe)
      have hyu : y ≠ u := fun h ↦ hue (h ▸ hye)
      exact ⟨⟨x, hxe, by simp [f', hxu, hfx]⟩, ⟨y, hye, by simp [f', hyu, hfy]⟩⟩
  have hle : U.card ≤ U'.card := hU_min U' htwo'
  have hlt : U'.card < U.card := Finset.card_erase_lt_of_mem hu
  omega

/-- **Dol'nikov–Kříž clique minor bound**: if a graph `G` admits a Kneser representation `H` on a
finite vertex type `V` with `∅ ∉ E(H)` and `(t : ℕ∞) ≤ twoColorabilityDefect H`, then `G`
contains $K_t$ as a minor. -/
theorem hasCliqueMinor_of_le_twoColorabilityDefect {V W : Type*} [Finite V]
    {G : SimpleGraph W} {H : Hypergraph V} (hH : ∅ ∉ E(H))
    (hrep : IsKneserRepresentation G H) {t : ℕ}
    (ht : (t : ℕ∞) ≤ twoColorabilityDefect H) : G.HasCliqueMinor t := by
  classical
  cases nonempty_fintype V
  obtain ⟨iso⟩ := hrep
  rw [hasCliqueMinor_iff, ← iso.isMinor_congr_right, ← hasCliqueMinor_iff]
  obtain ⟨U, hU_card, ⟨f, hf⟩, hU_min⟩ := exists_min_twoColorable_deletion hH
  have ht_card : t ≤ U.card := by
    rw [← hU_card, Nat.cast_le] at ht
    exact ht
  let X₁ : Set V := {v | v ∉ U ∧ f v = false}
  let X₂ : Set V := {v | v ∉ U ∧ f v = true}
  let U₁ : Finset V := U.filter fun u ↦ ({u} : Set V) ∈ E(H)
  let U₂ : Finset V := U.filter fun u ↦ ({u} : Set V) ∉ E(H)
  have hU_split : U₁.card + U₂.card = U.card := by
    have hunion : U₁ ∪ U₂ = U := by
      ext x; simp only [U₁, U₂, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint U₁ U₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let n₁ : ℕ := U₁.card
  let n₂ : ℕ := U₂.card
  have ht_le : t ≤ n₁ + n₂ := by omega
  have hex_edge (u : U₂) (b : Bool) :
      ∃ e ∈ E(H), u.1 ∈ e ∧ e ⊆ (if b then X₂ else X₁) ∪ {u.1} :=
    exists_hyperedge_subset_colorClass_insert hU_min hf (Finset.mem_filter.mp u.2).1 b
  let edgeChoice (u : U₂) (b : Bool) : E(H) :=
    ⟨(hex_edge u b).choose, (hex_edge u b).choose_spec.1⟩
  have hedge_mem (u : U₂) (b : Bool) : u.1 ∈ (edgeChoice u b).1 :=
    (hex_edge u b).choose_spec.2.1
  have hedge_sub (u : U₂) (b : Bool) :
      (edgeChoice u b).1 ⊆ (if b then X₂ else X₁) ∪ {u.1} :=
    (hex_edge u b).choose_spec.2.2
  have hedge_not_sing (u : U₂) (b : Bool) : (edgeChoice u b).1 ≠ {u.1} := fun heq ↦
    (Finset.mem_filter.mp u.2).2 (heq ▸ (edgeChoice u b).2)
  have hclass_not_mem_U {b : Bool} {v : V} (hv : v ∈ if b then X₂ else X₁) : v ∉ U := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, X₁, X₂, Set.mem_ofPred_eq] at hv <;>
      exact hv.1
  have hclass_disj {b₁ b₂ : Bool} (hne : b₁ ≠ b₂) {v : V}
      (hv₁ : v ∈ if b₁ then X₂ else X₁) (hv₂ : v ∈ if b₂ then X₂ else X₁) : False := by
    cases b₁ <;> cases b₂
    · exact hne rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, X₁, X₂, Set.mem_ofPred_eq] at hv₁ hv₂
      rw [hv₁.2] at hv₂; cases hv₂.2
    · simp only [Bool.false_eq_true, ↓reduceIte, X₁, X₂, Set.mem_ofPred_eq] at hv₁ hv₂
      rw [hv₁.2] at hv₂; cases hv₂.2
    · exact hne rfl
  let e₁ : Fin n₁ ≃ U₁ := U₁.equivFin.symm
  let e₂ : Fin n₂ ≃ U₂ := U₂.equivFin.symm
  let φ : Fin n₁ ⊕ Fin 2 × Fin n₂ → E(H) := Sum.elim
    (fun i ↦ ⟨{(e₁ i).1}, (Finset.mem_filter.mp (e₁ i).2).2⟩)
    (fun p ↦ edgeChoice (e₂ p.2) (decide (p.1 = 1)))
  have hφ_inj : Function.Injective φ := by
    rintro (i₁ | ⟨k₁, j₁⟩) (i₂ | ⟨k₂, j₂⟩) hφ
    · have hsing : ({(e₁ i₁).1} : Set V) = {(e₁ i₂).1} := congrArg Subtype.val hφ
      have hu : (e₁ i₁).1 = (e₁ i₂).1 := Set.singleton_eq_singleton_iff.mp hsing
      exact congrArg Sum.inl (e₁.injective (Subtype.ext hu))
    · exfalso
      have heq : ({(e₁ i₁).1} : Set V) = (edgeChoice (e₂ j₂) (decide (k₂ = 1))).1 :=
        congrArg Subtype.val hφ
      have hu2 : (e₂ j₂).1 ∈ ({(e₁ i₁).1} : Set V) := heq ▸ hedge_mem (e₂ j₂) _
      rw [Set.mem_singleton_iff] at hu2
      exact (Finset.mem_filter.mp (e₂ j₂).2).2
        (hu2 ▸ (Finset.mem_filter.mp (e₁ i₁).2).2)
    · exfalso
      have heq : (edgeChoice (e₂ j₁) (decide (k₁ = 1))).1 = {(e₁ i₂).1} :=
        congrArg Subtype.val hφ
      have hu1 : (e₂ j₁).1 ∈ ({(e₁ i₂).1} : Set V) := heq ▸ hedge_mem (e₂ j₁) _
      rw [Set.mem_singleton_iff] at hu1
      exact (Finset.mem_filter.mp (e₂ j₁).2).2
        (hu1 ▸ (Finset.mem_filter.mp (e₁ i₂).2).2)
    · have heq : (edgeChoice (e₂ j₁) (decide (k₁ = 1))).1 =
          (edgeChoice (e₂ j₂) (decide (k₂ = 1))).1 := congrArg Subtype.val hφ
      have hu1_sub : (e₂ j₁).1 ∈ (if decide (k₂ = 1) then X₂ else X₁) ∪ {(e₂ j₂).1} :=
        hedge_sub (e₂ j₂) _ (heq ▸ hedge_mem (e₂ j₁) _)
      have hu1_eq : (e₂ j₁).1 = (e₂ j₂).1 := by
        rcases hu1_sub with hcls | hsing
        · exact absurd (Finset.mem_filter.mp (e₂ j₁).2).1 (hclass_not_mem_U hcls)
        · exact Set.mem_singleton_iff.mp hsing
      have hj : j₁ = j₂ := e₂.injective (Subtype.ext hu1_eq)
      subst hj
      have hk : k₁ = k₂ := by
        by_contra hkne
        have hbne : decide (k₁ = 1) ≠ decide (k₂ = 1) := by
          fin_cases k₁ <;> fin_cases k₂ <;> simp_all
        apply hedge_not_sing (e₂ j₁) (decide (k₁ = 1))
        ext v
        refine ⟨fun hv ↦ ?_, fun hv ↦ (Set.mem_singleton_iff.mp hv) ▸ hedge_mem (e₂ j₁) _⟩
        have hv1 := hedge_sub (e₂ j₁) (decide (k₁ = 1)) hv
        have hv2 := hedge_sub (e₂ j₁) (decide (k₂ = 1)) (heq ▸ hv)
        rcases hv1 with hc1 | hs1
        · rcases hv2 with hc2 | hs2
          · exact False.elim (hclass_disj hbne hc1 hc2)
          · exact hs2
        · exact hs1
      subst hk
      rfl
  have hφ_adj : ∀ ⦃p q : Fin n₁ ⊕ Fin 2 × Fin n₂⦄,
      ((completeGraph (Fin n₁)).completeJoin (SimpleGraph.crownGraph n₂)).Adj p q →
        (hypergraphKneserGraph H).Adj (φ p) (φ q) := by
    rintro (i₁ | ⟨k₁, j₁⟩) (i₂ | ⟨k₂, j₂⟩) hadj
    · rw [hypergraphKneserGraph_adj_iff_disjoint hH]
      have hne : (e₁ i₁).1 ≠ (e₁ i₂).1 := fun h ↦ hadj (e₁.injective (Subtype.ext h))
      exact Set.disjoint_singleton.mpr hne
    · rw [hypergraphKneserGraph_adj_iff_disjoint hH]
      dsimp only [φ, Sum.elim_inl, Sum.elim_inr]
      rw [Set.disjoint_singleton_left]
      intro hmem
      rcases hedge_sub (e₂ j₂) (decide (k₂ = 1)) hmem with hcls | hsing
      · exact hclass_not_mem_U hcls (Finset.mem_filter.mp (e₁ i₁).2).1
      · rw [Set.mem_singleton_iff] at hsing
        exact (Finset.mem_filter.mp (e₂ j₂).2).2
          (hsing ▸ (Finset.mem_filter.mp (e₁ i₁).2).2)
    · rw [hypergraphKneserGraph_adj_iff_disjoint hH]
      dsimp only [φ, Sum.elim_inl, Sum.elim_inr]
      rw [Set.disjoint_singleton_right]
      intro hmem
      rcases hedge_sub (e₂ j₁) (decide (k₁ = 1)) hmem with hcls | hsing
      · exact hclass_not_mem_U hcls (Finset.mem_filter.mp (e₁ i₂).2).1
      · rw [Set.mem_singleton_iff] at hsing
        exact (Finset.mem_filter.mp (e₂ j₁).2).2
          (hsing ▸ (Finset.mem_filter.mp (e₁ i₂).2).2)
    · rw [hypergraphKneserGraph_adj_iff_disjoint hH, Set.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨hk_ne, hj_ne⟩ := SimpleGraph.crownGraph_adj.mp hadj
      have hu_ne : (e₂ j₁).1 ≠ (e₂ j₂).1 := fun h ↦ hj_ne (e₂.injective (Subtype.ext h))
      have hb_ne : decide (k₁ = 1) ≠ decide (k₂ = 1) := by
        fin_cases k₁ <;> fin_cases k₂ <;> simp_all
      rcases hedge_sub (e₂ j₁) (decide (k₁ = 1)) hv₁ with hc1 | hs1 <;>
        rcases hedge_sub (e₂ j₂) (decide (k₂ = 1)) hv₂ with hc2 | hs2
      · exact hclass_disj hb_ne hc1 hc2
      · rw [Set.mem_singleton_iff] at hs2
        exact hclass_not_mem_U (hs2 ▸ hc1) (Finset.mem_filter.mp (e₂ j₂).2).1
      · rw [Set.mem_singleton_iff] at hs1
        exact hclass_not_mem_U (hs1 ▸ hc2) (Finset.mem_filter.mp (e₂ j₁).2).1
      · rw [Set.mem_singleton_iff] at hs1 hs2
        exact hu_ne (hs1.symm.trans hs2)
  exact (hasCliqueMinor_completeJoin_completeGraph_crownGraph ht_le).trans
    (IsMinor.of_injective_of_adj hφ_inj hφ_adj)

end DolnikovCliqueMinor

/-! ### 3. Tightness Corollary and Witness on the Petersen Graph -/

section TightnessAndWitness

/-- **Tightness corollary for Hadwiger's conjecture**: if a graph `G` admits a Kneser
representation `H` on a finite vertex type `V` with `∅ ∉ E(H)` for which the Dol'nikov–Kříž
lower bound equals `G.chromaticNumber`, then `G` contains $K_t$ as a minor for every `t : ℕ`
with `(t : ℕ∞) ≤ G.chromaticNumber`. -/
theorem hasCliqueMinor_of_chromaticNumber_eq_twoColorabilityDefect {V W : Type*} [Finite V]
    {G : SimpleGraph W} {H : Hypergraph V} (hH : ∅ ∉ E(H))
    (hrep : IsKneserRepresentation G H)
    (htight : G.chromaticNumber = twoColorabilityDefect H)
    {t : ℕ} (ht : (t : ℕ∞) ≤ G.chromaticNumber) :
    G.HasCliqueMinor t := by
  rw [htight] at ht
  exact hasCliqueMinor_of_le_twoColorabilityDefect hH hrep ht

/-- For `1 ≤ r`, the canonical complete `r`-uniform hypergraph
`(TauCeti.UniformHypergraph.complete r V).toHypergraph` contains no empty hyperedge. -/
lemma empty_notMem_completeUniformHypergraph_edgeSet {V : Type*} [Fintype V] {r : ℕ}
    (hr : 1 ≤ r) :
    ∅ ∉ E((TauCeti.UniformHypergraph.complete r V).toHypergraph) := by
  rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet]
  rintro ⟨s, hs, hemp⟩
  rw [TauCeti.UniformHypergraph.mem_edges_complete] at hs
  have hs0 : s = ∅ := Finset.coe_eq_empty.mp hemp
  subst hs0
  simp at hs
  omega

/-- The canonical complete $r$-uniform hypergraph on a finite type `V` is a Kneser representation
of `kneserGraph V r`. -/
theorem isKneserRepresentation_kneserGraph (V : Type*) [Fintype V] (r : ℕ) :
    IsKneserRepresentation (kneserGraph V r)
      (TauCeti.UniformHypergraph.complete r V).toHypergraph := by
  let H := (TauCeti.UniformHypergraph.complete r V).toHypergraph
  have hmem : ∀ s : Finset V, s.card = r → (s : Set V) ∈ E(H) := fun s hs ↦
    TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
      (TauCeti.UniformHypergraph.mem_edges_complete.mpr hs)
  have hex : ∀ e : E(H), ∃ s : Finset V, s.card = r ∧ (s : Set V) = e.1 := by
    rintro ⟨e, he⟩
    rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
    obtain ⟨s, hs, hse⟩ := he
    exact ⟨s, TauCeti.UniformHypergraph.mem_edges_complete.mp hs, hse⟩
  let iso : kneserGraph V r ≃g hypergraphKneserGraph H :=
    { toFun := fun s ↦ ⟨(s.1 : Set V), hmem s.1 s.2⟩
      invFun := fun e ↦ ⟨(hex e).choose, (hex e).choose_spec.1⟩
      left_inv := fun s ↦ Subtype.ext <|
        Finset.coe_injective (hex ⟨(s.1 : Set V), hmem s.1 s.2⟩).choose_spec.2
      right_inv := fun e ↦ Subtype.ext (hex e).choose_spec.2
      map_rel_iff' := by
        intro s t
        change (⟨(s.1 : Set V), hmem s.1 s.2⟩ : E(H)) ≠ ⟨(t.1 : Set V), hmem t.1 t.2⟩ ∧
            Disjoint (s.1 : Set V) (t.1 : Set V) ↔ s ≠ t ∧ Disjoint s.1 t.1
        simp only [ne_eq, Finset.coe_inj, Subtype.ext_iff, Finset.disjoint_coe] }
  exact ⟨iso.symm⟩

/-- The canonical complete $2$-uniform Kneser hypergraph on `Fin 5` has $2$-colorability defect
`3`. -/
theorem twoColorabilityDefect_completeUniformHypergraph_fin_five_two :
    twoColorabilityDefect (TauCeti.UniformHypergraph.complete 2 (Fin 5)).toHypergraph = 3 := by
  let H := (TauCeti.UniformHypergraph.complete 2 (Fin 5)).toHypergraph
  have hub : IsTwoColorableAfterDeletion H ({0, 1, 2} : Finset (Fin 5)) := by
    refine ⟨fun x ↦ decide (x = 4), fun e he hdisj ↦ ?_⟩
    rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
    obtain ⟨s, hs, rfl⟩ := he
    have hcard : s.card = 2 := TauCeti.UniformHypergraph.mem_edges_complete.mp hs
    have hs34 : s ⊆ ({3, 4} : Finset (Fin 5)) := by
      intro x hx
      have hxU : x ∉ ({0, 1, 2} : Finset (Fin 5)) :=
        Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr hx)
      fin_cases x <;> simp at hxU ⊢
    have hseq : s = ({3, 4} : Finset (Fin 5)) :=
      Finset.eq_of_subset_of_card_le hs34 (by rw [hcard]; decide)
    subst hseq
    exact ⟨⟨3, by simp, by decide⟩, ⟨4, by simp, by decide⟩⟩
  have hle : twoColorabilityDefect H ≤ 3 :=
    (twoColorabilityDefect_le_card hub).trans (by decide)
  have hge : (3 : ℕ∞) ≤ twoColorabilityDefect H := by
    refine le_twoColorabilityDefect fun U ⟨f, hf⟩ ↦ ?_
    suffices hU_ge : 3 ≤ U.card from Nat.cast_le.mpr hU_ge
    by_contra hlt
    push Not at hlt
    let R : Finset (Fin 5) := Finset.univ \ U
    have hR : 3 ≤ R.card := by
      dsimp only [R]
      have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    let A₀ : Finset (Fin 5) := R.filter fun x ↦ f x = false
    let A₁ : Finset (Fin 5) := R.filter fun x ↦ f x = true
    have hA : A₀.card + A₁.card = R.card := by
      have hunion : A₀ ∪ A₁ = R := by
        ext x
        simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]
        cases f x <;> simp
      have hdisj : Disjoint A₀ A₁ := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        have h0 := (Finset.mem_filter.mp hx0).2
        have h1 := (Finset.mem_filter.mp hx1).2
        rw [h0] at h1
        cases h1
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcases : 2 ≤ A₀.card ∨ 2 ≤ A₁.card := by omega
    rcases hcases with h0 | h1
    · obtain ⟨s, hsA, hscard⟩ := Finset.exists_subset_card_eq h0
      have hdisj : Disjoint (s : Set (Fin 5)) (U : Set (Fin 5)) := by
        rw [Set.disjoint_left]
        intro x hx hxU
        have hxR : x ∈ R := (Finset.mem_filter.mp (hsA (Finset.mem_coe.mp hx))).1
        exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_coe.mp hxU)
      have hsE : (s : Set (Fin 5)) ∈ E(H) :=
        TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
          (TauCeti.UniformHypergraph.mem_edges_complete.mpr hscard)
      obtain ⟨_, y, hy, hfy⟩ := hf (s : Set (Fin 5)) hsE hdisj
      have hy0 : f y = false := (Finset.mem_filter.mp (hsA (Finset.mem_coe.mp hy))).2
      rw [hy0] at hfy
      cases hfy
    · obtain ⟨s, hsA, hscard⟩ := Finset.exists_subset_card_eq h1
      have hdisj : Disjoint (s : Set (Fin 5)) (U : Set (Fin 5)) := by
        rw [Set.disjoint_left]
        intro x hx hxU
        have hxR : x ∈ R := (Finset.mem_filter.mp (hsA (Finset.mem_coe.mp hx))).1
        exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_coe.mp hxU)
      have hsE : (s : Set (Fin 5)) ∈ E(H) :=
        TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
          (TauCeti.UniformHypergraph.mem_edges_complete.mpr hscard)
      obtain ⟨⟨x, hx, hfx⟩, _⟩ := hf (s : Set (Fin 5)) hsE hdisj
      have hx1 : f x = true := (Finset.mem_filter.mp (hsA (Finset.mem_coe.mp hx))).2
      rw [hx1] at hfx
      cases hfx
  exact le_antisymm hle hge

/-- Concrete non-vacuity witness: the Petersen graph $K(5, 2)$ contains $K_3$ as a minor via its
canonical $2$-uniform Kneser hypergraph representation. -/
theorem kneserGraph_fin_five_two_hasCliqueMinor_three :
    (kneserGraph (Fin 5) 2).HasCliqueMinor 3 :=
  hasCliqueMinor_of_le_twoColorabilityDefect
    (empty_notMem_completeUniformHypergraph_edgeSet (V := Fin 5) (by omega))
    (isKneserRepresentation_kneserGraph (Fin 5) 2)
    twoColorabilityDefect_completeUniformHypergraph_fin_five_two.ge

end TightnessAndWitness

end Papers.arxiv_2312_17130
