/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Fernau, Kshitij Gajjar, "Sum
   labelling graphs of maximum degree two", arXiv:2301.02178, https://arxiv.org/abs/2301.02178,
   DOI: https://doi.org/10.1016/j.disc.2024.113893. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02178.CycleCollections
public import Papers.arxiv_2301_02178.FourCyclePaths
public import Papers.arxiv_2301_02178.LinearExpFourCycles
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.PathGraph
public import TauCeti.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.StructuralDecomposition.Cograph

/-!
# Complete Sum-Number Classification for Graphs of Maximum Degree Two (`arXiv:2301.02178`)

This module formalizes Proposition 6 (Section 5.2), the main classification theorem **Theorem 1**
(, Section 1), and the algorithmic component-reordering benchmark
(Figure 2, ) of Henning Fernau and Kshitij Gajjar, *Sum Labelling
Graphs of Maximum Degree Two* (`arXiv:2301.02178`), proved under standard Lean axioms:

- **Cycle-and-path collections and Proposition 6 (Section 5.2, line 1825)**: computes the exact sum
  number of `cycleListGraph cs ⊕g pathListGraph ps` for every nonempty path list `ps`
  (`sumNumber_cycleListGraph_sum_pathListGraph`) and establishes `(C ⊕g pathListGraph ps).sumNumber
  = 1` whenever `2 ≤ ps.length` (`sumNumber_cycleListGraph_sum_pathListGraph_of_two_le_length`,
  `sumNumber_two_regular_sum_pathListGraph_of_two_le_length`).
- **Theorem 1 (, line 208)**: for every finite isolate-free simple
  graph `G` of maximum degree at most `2`, `G.sumNumber = G.minDegree` unless `G ≃g cycleGraph 4`
  or `G ≃g (cycleGraph 4 ⊕g pathGraph 2)`, in which two cases `G.sumNumber = G.minDegree + 1`
  (`sumNumber_eq_minDegree_of_degree_le_two`, `sumNumber_eq_minDegree_of_maxDegree_le_two`,
  `sumNumber_formula_of_maxDegree_le_two`), together with the unconditional upper bound
  `G.sumNumber ≤ 3` (`sumNumber_le_three_of_degree_le_two`,
  `sumNumber_le_three_of_maxDegree_le_two`) and sharpness of `G.HasNoIsolatedVertices` on
  `cycleGraph 3 ⊕g ⊥₁` (`sumNumber_c3_sum_bot_one_ne_minDegree`).
- **Figure 2 and the `108`-vertex multi-component benchmark
  (Section 1, lines 223–236)**: defines `sectionOneCyclesGraph` and `sectionOneExampleGraph`,
  verifies the algorithmic component reordering (`sectionOneAlgoReordering_iso`), and certifies all
  hypotheses and conclusions of Theorem 1 on `sectionOneCyclesGraph`
  (`sectionOneCyclesGraph_classification`), `sectionOneExampleGraph`
  (`sectionOneExampleGraph_classification`), and both exceptional graphs
  (`exceptional_graphs_classification`).

## Main declarations

- `Papers.arxiv_2301_02178.sumNumber_cycleListGraph_sum_pathListGraph`,
  `Papers.arxiv_2301_02178.sumNumber_cycleListGraph_sum_pathListGraph_of_two_le_length`,
  `Papers.arxiv_2301_02178.sumNumber_two_regular_sum_pathListGraph_of_two_le_length`.
- `Papers.arxiv_2301_02178.sumNumber_eq_minDegree_of_degree_le_two`,
  `Papers.arxiv_2301_02178.sumNumber_eq_minDegree_of_maxDegree_le_two`,
  `Papers.arxiv_2301_02178.sumNumber_formula_of_maxDegree_le_two`,
  `Papers.arxiv_2301_02178.sumNumber_le_three_of_degree_le_two`,
  `Papers.arxiv_2301_02178.sumNumber_le_three_of_maxDegree_le_two`,
  `Papers.arxiv_2301_02178.sumNumber_c3_sum_bot_one_ne_minDegree`.
- `Papers.arxiv_2301_02178.sectionOneCyclesGraph`,
  `Papers.arxiv_2301_02178.sectionOneExampleGraph`,
  `Papers.arxiv_2301_02178.sectionOneAlgoReordering_iso`,
  `Papers.arxiv_2301_02178.sectionOneCyclesGraph_classification`,
  `Papers.arxiv_2301_02178.sectionOneExampleGraph_classification`,
  `Papers.arxiv_2301_02178.exceptional_graphs_classification`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.02178`):
- Proposition 6 (unlabelled, Section 5.2, line 1825):
  `sumNumber_cycleListGraph_sum_pathListGraph`,
  `sumNumber_cycleListGraph_sum_pathListGraph_of_two_le_length`,
  `sumNumber_two_regular_sum_pathListGraph_of_two_le_length`.
-  (Theorem 1, Section 1, line 208):
  `sumNumber_eq_minDegree_of_degree_le_two`, `sumNumber_eq_minDegree_of_maxDegree_le_two`,
  `sumNumber_formula_of_maxDegree_le_two`, `sumNumber_le_three_of_degree_le_two`,
  `sumNumber_le_three_of_maxDegree_le_two`, `sumNumber_c3_sum_bot_one_ne_minDegree`.
-  and Section 1 multi-component example (lines 223–236):
  `sectionOneCyclesGraph`, `sectionOneExampleGraph`, `sectionOneAlgoReordering_iso`,
  `sectionOneCyclesGraph_classification`, `sectionOneExampleGraph_classification`,
  `exceptional_graphs_classification`.

## Formalization Notes

None in Theorem 1 or Proposition 6. The standing convention from Section 1 (line 182) that `G` has
no isolated vertices is stated explicitly via `G.HasNoIsolatedVertices`, with sharpness witnessed on
`cycleGraph 3 ⊕g ⊥₁` (`sumNumber_c3_sum_bot_one_ne_minDegree`).
-/

public section

open SimpleGraph PaperLib.SimpleGraph
open scoped Finset

namespace Papers.arxiv_2301_02178

/-! ### 1. Cycle-and-Path Collections and Multi-Path Reduction -/

section CycleAndPathCollections

private lemma exists_perm_cons_of_mem_ge_three {ps : List ℕ}
    (h : ∃ k ∈ ps, 3 ≤ k) : ∃ k ps', 3 ≤ k ∧ ps.Perm (k :: ps') := by
  obtain ⟨k, hk_mem, hk⟩ := h
  exact ⟨k, ps.erase k, hk, List.perm_cons_erase hk_mem⟩

/-- Complete sum-number formula for arbitrary finite disjoint unions of cycles (`n ≥ 3`) and at
least one path (`k ≥ 2`): equals `2` when `cs = [4]` and `ps = [2]`, and `1` otherwise. -/
theorem sumNumber_cycleListGraph_sum_pathListGraph {cs ps : List ℕ}
    (hcs : ∀ n ∈ cs, 3 ≤ n) (hps : ∀ k ∈ ps, 2 ≤ k) (hpne : ps ≠ []) :
    sumNumber (cycleListGraph cs ⊕g pathListGraph ps) =
      if cs = [4] ∧ ps = [2] then 2 else 1 := by
  split_ifs with hspec
  · rcases hspec with ⟨rfl, rfl⟩
    let iso : (cycleListGraph [4] ⊕g pathListGraph [2]) ≃g (cycleGraph 4 ⊕g pathGraph 2) :=
      Iso.sumCongr (cycleListGraphSingletonIso 4) (pathListGraphSingletonIso 2)
    exact (Iso.sumNumber_eq iso).trans sumNumber_cycleGraph_four_sum_pathGraph_two
  · by_cases hce : cs = []
    · subst hce
      let iso : (cycleListGraph [] ⊕g pathListGraph ps) ≃g pathListGraph ps :=
        ⟨Equiv.emptySum Empty (PathListVert ps), by
          rintro (e | u) (e' | v) <;>
            first | exact e.elim | exact e'.elim |
              exact @sum_adj_inr Empty (PathListVert ps) (cycleListGraph []) (pathListGraph ps) u v⟩
      exact (Iso.sumNumber_eq iso).trans (sumNumber_pathListGraph hpne hps)
    · by_cases hc4 : cs = [4]
      · subst hc4
        by_cases h3 : ∃ k ∈ ps, 3 ≤ k
        · obtain ⟨k, ps', hk3, hperm⟩ := exists_perm_cons_of_mem_ge_three h3
          obtain ⟨isoP⟩ := pathListGraph_iso_of_perm hperm
          have hps' : ∀ m ∈ ps', 2 ≤ m := fun m hm ↦ hps m (hperm.mem_iff.mpr (by simp [hm]))
          let iso : (cycleListGraph [4] ⊕g pathListGraph ps) ≃g
              ((cycleGraph 4 ⊕g pathGraph k) ⊕g pathListGraph ps') :=
            (Iso.sumCongr (cycleListGraphSingletonIso 4) isoP).trans Iso.sumAssoc.symm
          have hno : (cycleGraph 4 ⊕g pathGraph k).HasNoIsolatedVertices :=
            hasNoIsolatedVertices_sum (hasNoIsolatedVertices_cycleGraph (by decide))
              (hasNoIsolatedVertices_pathGraph (by omega))
          exact (Iso.sumNumber_eq iso).trans (sumNumber_sum_pathListGraph_of_sumNumber_eq_one hno
            (sumNumber_cycleGraph_four_sum_pathGraph hk3) hps')
        · have hall2 : ∀ k ∈ ps, k = 2 := fun k hk ↦ by
            have hk2 := hps k hk; have : ¬ 3 ≤ k := fun h ↦ h3 ⟨k, hk, h⟩; omega
          rcases ps with _ | ⟨a, ps1⟩
          · exact absurd rfl hpne
          · obtain rfl : a = 2 := hall2 a (by simp)
            rcases ps1 with _ | ⟨b, ps2⟩
            · exact absurd ⟨rfl, rfl⟩ hspec
            · obtain rfl : b = 2 := hall2 b (by simp)
              have hps2 : ∀ m ∈ ps2, 2 ≤ m := fun m hm ↦ hps m (by simp [hm])
              let iso2 : (cycleListGraph [4] ⊕g pathListGraph (2 :: 2 :: ps2)) ≃g
                  (((cycleGraph 4 ⊕g pathGraph 2) ⊕g pathGraph 2) ⊕g pathListGraph ps2) :=
                (Iso.sumCongr (cycleListGraphSingletonIso 4) Iso.sumAssoc.symm).trans
                  (Iso.sumAssoc.symm.trans (Iso.sumCongr Iso.sumAssoc.symm Iso.refl))
              have hno : ((cycleGraph 4 ⊕g pathGraph 2) ⊕g pathGraph 2).HasNoIsolatedVertices :=
                hasNoIsolatedVertices_sum
                  (hasNoIsolatedVertices_sum (hasNoIsolatedVertices_cycleGraph (by decide))
                    (hasNoIsolatedVertices_pathGraph (by decide)))
                  (hasNoIsolatedVertices_pathGraph (by decide))
              exact (Iso.sumNumber_eq iso2).trans
                (sumNumber_sum_pathListGraph_of_sumNumber_eq_one hno
                  sumNumber_cycleGraph_four_sum_two_pathGraph_two hps2)
      · obtain ⟨f, hf, _, _, hno⟩ := exists_isSumLabeling_cycleListGraph_of_ne_four hce hc4 hcs
        exact sumNumber_sum_pathListGraph_of_sumNumber_eq_two
          (hasNoIsolatedVertices_cycleListGraph hcs)
          (sumNumber_cycleListGraph_eq_two hce hc4 hcs) hf hno hpne hps

/-- For any collection `cs` of cycles (`∀ n ∈ cs, 3 ≤ n`, possibly empty) and any collection `ps`
of at least two isolate-free paths (`2 ≤ ps.length` and `∀ k ∈ ps, 2 ≤ k`),
`(cycleListGraph cs ⊕g pathListGraph ps).sumNumber = 1`. -/
theorem sumNumber_cycleListGraph_sum_pathListGraph_of_two_le_length {cs ps : List ℕ}
    (hcs : ∀ n ∈ cs, 3 ≤ n) (hps : ∀ k ∈ ps, 2 ≤ k) (hlen : 2 ≤ ps.length) :
    sumNumber (cycleListGraph cs ⊕g pathListGraph ps) = 1 := by
  have hpne : ps ≠ [] := by rintro rfl; simp at hlen
  have hnot2 : ¬ (cs = [4] ∧ ps = [2]) := by rintro ⟨_, rfl⟩; simp at hlen
  rw [sumNumber_cycleListGraph_sum_pathListGraph hcs hps hpne]; simp [hnot2]

/-- For any finite `2`-regular graph `C` (empty or nonempty) and any collection `ps` of at least
two isolate-free paths (`2 ≤ ps.length`, `∀ k ∈ ps, 2 ≤ k`), `(C ⊕g pathListGraph ps).sumNumber =
1`. -/
theorem sumNumber_two_regular_sum_pathListGraph_of_two_le_length {V : Type*} [Fintype V]
    {C : SimpleGraph V} [DecidableRel C.Adj] (hreg : C.IsRegularOfDegree 2)
    {ps : List ℕ} (hps : ∀ k ∈ ps, 2 ≤ k) (hlen : 2 ≤ ps.length) :
    sumNumber (C ⊕g pathListGraph ps) = 1 := by
  obtain ⟨cs, hcs, ⟨isoC⟩⟩ := exists_iso_cycleListGraph_of_isRegularOfDegree_two hreg
  exact (Iso.sumNumber_eq (Iso.sumCongr isoC Iso.refl)).trans
    (sumNumber_cycleListGraph_sum_pathListGraph_of_two_le_length hcs hps hlen)

end CycleAndPathCollections

/-! ### 2. Main Classification Theorem for Maximum Degree Two -/

section MainTheorem

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨_ + 3, hn⟩ => absurd hn (by omega)

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | ⟨_ + 4, hn⟩ => absurd hn (by omega)

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨_ + 2, hn⟩ => absurd hn (by omega)

private lemma induce_isCompClosed_degree {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {S : Set V} [Fintype S] (hS : G.IsCompClosed S) (v : S) :
    (G.induce S).degree v = G.degree v.1 := by
  classical
  rw [← G.card_neighborFinset_eq_degree, ← (G.induce S).card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · rw [mem_neighborFinset] at hw ⊢; exact hw
  · intro u hu; rw [mem_neighborFinset] at hu
    refine ⟨⟨u, hS v.2 hu⟩, ?_, rfl⟩
    rw [mem_neighborFinset]; exact hu

private lemma degree_fintype_congr {V : Type*} (G : SimpleGraph V) (v : V)
    (i₁ i₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v i₁ = @SimpleGraph.degree V G v i₂ := by
  cases Subsingleton.elim i₁ i₂; rfl

private lemma degree_eq_of_eq {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) (v : V)
    [Fintype (G₁.neighborSet v)] [Fintype (G₂.neighborSet v)] :
    G₁.degree v = G₂.degree v := by
  subst h; exact degree_fintype_congr _ _ _ _

private lemma maxDegree_le_of_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [LocallyFinite G] (k : ℕ) (h : ∀ v, G.degree v ≤ k) :
    G.maxDegree ≤ k :=
  G.maxDegree_le_of_forall_degree_le k fun v ↦ (degree_fintype_congr G v _ _).trans_le (h v)

private lemma degree_le_maxDegree' {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [LocallyFinite G] (v : V) :
    G.degree v ≤ G.maxDegree :=
  (degree_fintype_congr G v _ _).trans_le (G.degree_le_maxDegree v)

private lemma minDegree_le_degree' {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [LocallyFinite G] (v : V) :
    G.minDegree ≤ G.degree v :=
  (G.minDegree_le_degree v).trans_eq (degree_fintype_congr G v _ _)

private lemma degree_sum_inl' {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W} (u : U)
    [Fintype ((G ⊕g H).neighborSet (.inl u))] [Fintype (G.neighborSet u)] :
    (G ⊕g H).degree (.inl u) = G.degree u := by
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  have him : (G ⊕g H).neighborSet (.inl u) = Sum.inl '' G.neighborSet u := by
    ext (x | y) <;> simp [mem_neighborSet]
  rw [him, Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma degree_sum_inr' {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W} (w : W)
    [Fintype ((G ⊕g H).neighborSet (.inr w))] [Fintype (H.neighborSet w)] :
    (G ⊕g H).degree (.inr w) = H.degree w := by
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  have him : (G ⊕g H).neighborSet (.inr w) = Sum.inr '' H.neighborSet w := by
    ext (x | y) <;> simp [mem_neighborSet]
  rw [him, Set.ncard_image_of_injective _ Sum.inr_injective]

private lemma not_four_cycle_pathGraph {k : ℕ} (a b c d : Fin k) (hac : a ≠ c) (hbd : b ≠ d)
    (hab : (pathGraph k).Adj a b) (hbc : (pathGraph k).Adj b c)
    (hcd : (pathGraph k).Adj c d) (hda : (pathGraph k).Adj d a) : False := by
  rw [pathGraph_adj] at hab hbc hcd hda
  have := Fin.val_ne_of_ne hac; have := Fin.val_ne_of_ne hbd; omega

private lemma not_four_cycle_pathListGraph : ∀ (ps : List ℕ) (a b c d : PathListVert ps),
    a ≠ c → b ≠ d → (pathListGraph ps).Adj a b → (pathListGraph ps).Adj b c →
    (pathListGraph ps).Adj c d → (pathListGraph ps).Adj d a → False
  | [], a, _, _, _, _, _, _, _, _, _ => a.elim
  | k :: ps, a, b, c, d, hac, hbd, hab, hbc, hcd, hda => by
    have hab' := (pathListGraph_cons_adj a b).mp hab
    have hbc' := (pathListGraph_cons_adj b c).mp hbc
    have hcd' := (pathListGraph_cons_adj c d).mp hcd
    have hda' := (pathListGraph_cons_adj d a).mp hda
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d
    · exact not_four_cycle_pathGraph a b c d (fun h ↦ hac (congrArg Sum.inl h))
        (fun h ↦ hbd (congrArg Sum.inl h)) (sum_adj_inl.mp hab') (sum_adj_inl.mp hbc')
        (sum_adj_inl.mp hcd') (sum_adj_inl.mp hda')
    all_goals simp only [sum_adj] at hab' hbc' hcd' hda'
    exact not_four_cycle_pathListGraph ps a b c d (fun h ↦ hac (congrArg Sum.inr h))
      (fun h ↦ hbd (congrArg Sum.inr h)) hab' hbc' hcd' hda'

private lemma not_triangle_cycleGraph_four_sum_pathGraph_two :
    ∀ a b c : Fin 4 ⊕ Fin 2, (cycleGraph 4 ⊕g pathGraph 2).Adj a b →
      (cycleGraph 4 ⊕g pathGraph 2).Adj b c → ¬ (cycleGraph 4 ⊕g pathGraph 2).Adj c a := by
  rintro (a | a) (b | b) (c | c) hab hbc hca
  · revert hab hbc hca
    induction a using fin4_cases <;> induction b using fin4_cases <;>
      induction c using fin4_cases <;> decide
  · simp at hbc
  · simp at hbc
  · simp at hab
  · simp at hab
  · simp at hbc
  · simp at hbc
  · revert hab hbc hca
    induction a using fin2_cases <;> induction b using fin2_cases <;>
      induction c using fin2_cases <;> decide

private lemma natCard_cycleListVert : ∀ cs : List ℕ, Nat.card (CycleListVert cs) = cs.sum
  | [] => by change Nat.card Empty = 0; simp
  | n :: cs => by
    change Nat.card (Fin n ⊕ CycleListVert cs) = n + cs.sum
    rw [Nat.card_sum, Nat.card_fin]; exact congrArg (n + ·) (natCard_cycleListVert cs)

private lemma natCard_pathListVert : ∀ ps : List ℕ, Nat.card (PathListVert ps) = ps.sum
  | [] => by change Nat.card Empty = 0; simp
  | k :: ps => by
    change Nat.card (Fin k ⊕ PathListVert ps) = k + ps.sum
    rw [Nat.card_sum, Nat.card_fin]; exact congrArg (k + ·) (natCard_pathListVert ps)

private lemma pathListGraph_exists_degree_one :
    ∀ {ps : List ℕ}, ps ≠ [] → (∀ k ∈ ps, 2 ≤ k) →
      ∃ (v : PathListVert ps), ((pathListGraph ps).neighborSet v).ncard = 1
  | [], hne, _ => absurd rfl hne
  | k :: ps, _, hps => by
    have hk : 2 ≤ k := hps k (by simp)
    change ∃ v : Fin k ⊕ PathListVert ps,
      ((pathGraph k ⊕g pathListGraph ps).neighborSet v).ncard = 1
    refine ⟨.inl ⟨0, by omega⟩, ?_⟩
    have heq : (pathGraph k ⊕g pathListGraph ps).neighborSet (.inl ⟨0, by omega⟩) =
        {.inl ⟨1, by omega⟩} := by
      ext (u | v)
      · simp only [mem_neighborSet, sum_adj_inl, pathGraph_adj,
          Set.mem_singleton_iff, Sum.inl.injEq, Fin.ext_iff]
        have := u.isLt; omega
      · simp [mem_neighborSet]
    rw [heq, Set.ncard_singleton]

private lemma sum_pathListGraph_minDegree_eq_one {cs ps : List ℕ}
    (hcs : ∀ n ∈ cs, 3 ≤ n) (hps : ∀ k ∈ ps, 2 ≤ k) (hpne : ps ≠ [])
    [DecidableRel (cycleListGraph cs ⊕g pathListGraph ps).Adj] :
    (cycleListGraph cs ⊕g pathListGraph ps).minDegree = 1 := by
  have hno := hasNoIsolatedVertices_sum (hasNoIsolatedVertices_cycleListGraph hcs)
    (hasNoIsolatedVertices_pathListGraph hps)
  obtain ⟨v₀, hv₀⟩ := pathListGraph_exists_degree_one hpne hps
  have : Nonempty (CycleListVert cs ⊕ PathListVert ps) := ⟨.inr v₀⟩
  have hdeg_v₀ : (cycleListGraph cs ⊕g pathListGraph ps).degree (.inr v₀) = 1 := by
    rw [← ncard_neighborSet]
    have him : (cycleListGraph cs ⊕g pathListGraph ps).neighborSet (.inr v₀) =
        Sum.inr '' (pathListGraph ps).neighborSet v₀ := by
      ext (u | w) <;> simp [mem_neighborSet]
    rw [him, Set.ncard_image_of_injective _ Sum.inr_injective, hv₀]
  have hle := (minDegree_le_degree' _ (Sum.inr v₀)).trans_eq hdeg_v₀
  have hge : 1 ≤ (cycleListGraph cs ⊕g pathListGraph ps).minDegree := by
    refine le_minDegree_of_forall_le_degree _ _ fun v ↦ ?_
    obtain ⟨w, hw⟩ := hno v
    rw [← ncard_neighborSet]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hw⟩
  omega

private lemma minDegree_cycleGraph_four_sum_pathGraph_two :
    (cycleGraph 4 ⊕g pathGraph 2).minDegree = 1 := by
  have hno := hasNoIsolatedVertices_sum (hasNoIsolatedVertices_cycleGraph (n := 4) (by decide))
    (hasNoIsolatedVertices_pathGraph (k := 2) (by decide))
  have hdeg0 : (cycleGraph 4 ⊕g pathGraph 2).degree (.inr 0) = 1 := by
    rw [degree_sum_inr']; decide
  have hle :=
    (minDegree_le_degree _ (Sum.inr 0)).trans_eq ((degree_fintype_congr _ _ _ _).trans hdeg0)
  have hge : 1 ≤ (cycleGraph 4 ⊕g pathGraph 2).minDegree := by
    refine le_minDegree_of_forall_le_degree _ _ fun v ↦ ?_
    obtain ⟨w, hw⟩ := hno v
    rw [← ncard_neighborSet]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hw⟩
  omega

private lemma minDegree_cycleGraph_four : (cycleGraph 4).minDegree = 2 := by
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := fun v ↦ by
    convert cycleGraph_degree_three_le (n := 1) (v := v)
  exact hreg.minDegree_eq

private lemma not_iso_cycleFour_sum_pathTwo {cs ps : List ℕ}
    (hcs : ∀ n ∈ cs, 3 ≤ n) (hps : ∀ k ∈ ps, 2 ≤ k) (hpne : ps ≠ [])
    (hspec : ¬ (cs = [4] ∧ ps = [2])) :
    IsEmpty ((cycleListGraph cs ⊕g pathListGraph ps) ≃g (cycleGraph 4 ⊕g pathGraph 2)) := by
  refine ⟨fun e ↦ ?_⟩
  by_cases hce : cs = []
  · subst hce
    let isoP : pathListGraph ps ≃g (cycleListGraph [] ⊕g pathListGraph ps) :=
      ⟨(Equiv.emptySum Empty (PathListVert ps)).symm, fun {u v} ↦
        (@sum_adj_inr Empty (PathListVert ps) (cycleListGraph []) (pathListGraph ps) u v).symm⟩
    let eP := isoP.trans e
    exact not_four_cycle_pathListGraph ps (eP.symm (.inl 0)) (eP.symm (.inl 1))
      (eP.symm (.inl 2)) (eP.symm (.inl 3))
      (eP.symm.injective.ne (by decide)) (eP.symm.injective.ne (by decide))
      (eP.symm.map_rel_iff.mpr (by decide)) (eP.symm.map_rel_iff.mpr (by decide))
      (eP.symm.map_rel_iff.mpr (by decide)) (eP.symm.map_rel_iff.mpr (by decide))
  · have hcard : cs.sum + ps.sum = 6 := by
      have hc := Nat.card_congr e.toEquiv
      rw [Nat.card_sum, natCard_cycleListVert, natCard_pathListVert,
        Nat.card_sum, Nat.card_fin, Nat.card_fin] at hc; exact hc
    have hps_ge : ∀ {l : List ℕ}, l ≠ [] → (∀ k ∈ l, 2 ≤ k) → 2 ≤ l.sum
      | [], hl, _ => absurd rfl hl
      | a :: l', _, hge => by have := hge a (by simp); simp only [List.sum_cons]; omega
    rcases cs with _ | ⟨n, _ | ⟨n', cs''⟩⟩
    · exact absurd rfl hce
    · have hn : 3 ≤ n := hcs n (by simp)
      have hps2 := hps_ge hpne hps
      rcases ps with _ | ⟨k, _ | ⟨k', ps''⟩⟩
      · exact absurd rfl hpne
      · have hk : 2 ≤ k := hps k (by simp)
        rcases (show n = 3 ∧ k = 3 ∨ n = 4 ∧ k = 2 by simp at hcard; omega) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hadj01 : (cycleListGraph [3] ⊕g pathListGraph [3]).Adj
              (.inl (.inl 0)) (.inl (.inl 1)) :=
            sum_adj_inl.mpr ((cycleListGraph_cons_adj _ _).mpr (sum_adj_inl.mpr (by decide)))
          have hadj12 : (cycleListGraph [3] ⊕g pathListGraph [3]).Adj
              (.inl (.inl 1)) (.inl (.inl 2)) :=
            sum_adj_inl.mpr ((cycleListGraph_cons_adj _ _).mpr (sum_adj_inl.mpr (by decide)))
          have hadj20 : (cycleListGraph [3] ⊕g pathListGraph [3]).Adj
              (.inl (.inl 2)) (.inl (.inl 0)) :=
            sum_adj_inl.mpr ((cycleListGraph_cons_adj _ _).mpr (sum_adj_inl.mpr (by decide)))
          exact not_triangle_cycleGraph_four_sum_pathGraph_two _ _ _
            (e.map_rel_iff.mpr hadj01) (e.map_rel_iff.mpr hadj12) (e.map_rel_iff.mpr hadj20)
        · exact hspec ⟨rfl, rfl⟩
      · have := hps k (by simp); have := hps k' (by simp); simp only [List.sum_cons] at hcard; omega
    · have := hcs n (by simp); have := hcs n' (by simp); have := hps_ge hpne hps
      simp only [List.sum_cons] at hcard; omega

/-- For every finite isolate-free simple graph `G` with `∀ v, G.degree v ≤ 2`,
`G.sumNumber = G.minDegree` unless `G ≃g cycleGraph 4` or `G ≃g (cycleGraph 4 ⊕g pathGraph 2)`,
in which two cases `G.sumNumber = G.minDegree + 1`. -/
theorem sumNumber_eq_minDegree_of_degree_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hnoiso : G.HasNoIsolatedVertices) (hdeg : ∀ v, G.degree v ≤ 2) :
    (IsEmpty (G ≃g cycleGraph 4) ∧ IsEmpty (G ≃g (cycleGraph 4 ⊕g pathGraph 2)) →
      sumNumber G = G.minDegree) ∧
    (Nonempty (G ≃g cycleGraph 4) ∨ Nonempty (G ≃g (cycleGraph 4 ⊕g pathGraph 2)) →
      sumNumber G = G.minDegree + 1) := by
  classical
  obtain ⟨cs, ps, hcs, hps, ⟨iso⟩⟩ := exists_iso_cycleListGraph_sum_pathListGraph hnoiso hdeg
  rw [Iso.sumNumber_eq iso, iso.minDegree_eq]
  have hiso_c4 : Nonempty (G ≃g cycleGraph 4) ↔
      Nonempty ((cycleListGraph cs ⊕g pathListGraph ps) ≃g cycleGraph 4) :=
    ⟨fun ⟨e⟩ ↦ ⟨iso.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨iso.trans e⟩⟩
  have hiso_c4p2 : Nonempty (G ≃g (cycleGraph 4 ⊕g pathGraph 2)) ↔
      Nonempty ((cycleListGraph cs ⊕g pathListGraph ps) ≃g (cycleGraph 4 ⊕g pathGraph 2)) :=
    ⟨fun ⟨e⟩ ↦ ⟨iso.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨iso.trans e⟩⟩
  have his_empty_c4 : IsEmpty (G ≃g cycleGraph 4) ↔
      IsEmpty ((cycleListGraph cs ⊕g pathListGraph ps) ≃g cycleGraph 4) := by
    simp only [← not_nonempty_iff, hiso_c4]
  have his_empty_c4p2 : IsEmpty (G ≃g (cycleGraph 4 ⊕g pathGraph 2)) ↔
      IsEmpty ((cycleListGraph cs ⊕g pathListGraph ps) ≃g (cycleGraph 4 ⊕g pathGraph 2)) := by
    simp only [← not_nonempty_iff, hiso_c4p2]
  rw [his_empty_c4, his_empty_c4p2, hiso_c4, hiso_c4p2]
  by_cases hpne : ps = []
  · subst hpne
    by_cases hcne : cs = []
    · subst hcne
      have hemp : IsEmpty (CycleListVert [] ⊕ PathListVert []) :=
        ⟨by rintro (e | e) <;> exact e.elim⟩
      have h0 : sumNumber (cycleListGraph [] ⊕g pathListGraph []) = 0 := sumNumber_bot_of_isEmpty _
      have : Subsingleton (CycleListVert [] ⊕ PathListVert []) := inferInstance
      have hm0 : (cycleListGraph [] ⊕g pathListGraph []).minDegree = 0 :=
        minDegree_of_subsingleton _
      refine ⟨fun _ ↦ by omega, ?_⟩
      rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
      · exact (hemp.false (e.symm 0)).elim
      · exact (hemp.false (e.symm (.inl 0))).elim
    · let isoC : (cycleListGraph cs ⊕g pathListGraph []) ≃g cycleListGraph cs :=
        ⟨Equiv.sumEmpty (CycleListVert cs) Empty,
          by rintro (u | e) (v | e') <;> first | exact e.elim | exact e'.elim | exact Iff.rfl⟩
      have hmin2 : (cycleListGraph cs ⊕g pathListGraph []).minDegree = 2 := by
        rw [isoC.minDegree_eq]
        rcases cs with _ | ⟨n, cs'⟩
        · exact absurd rfl hcne
        · have hn : 3 ≤ n := hcs n (by simp)
          have : Nonempty (CycleListVert (n :: cs')) :=
            show Nonempty (Fin n ⊕ CycleListVert cs') from ⟨.inl ⟨0, by omega⟩⟩
          exact (isRegularOfDegree_two_cycleListGraph hcs).minDegree_eq
      by_cases hc4 : cs = [4]
      · subst hc4
        have hiso4 : Nonempty ((cycleListGraph [4] ⊕g pathListGraph []) ≃g cycleGraph 4) :=
          ⟨isoC.trans (cycleListGraphSingletonIso 4)⟩
        have hsum3 : sumNumber (cycleListGraph [4] ⊕g pathListGraph []) = 3 :=
          (Iso.sumNumber_eq isoC).trans
            ((Iso.sumNumber_eq (cycleListGraphSingletonIso 4)).trans sumNumber_cycleGraph_four)
        exact ⟨fun ⟨hne, _⟩ ↦ (hne.false hiso4.some).elim, fun _ ↦ by omega⟩
      · have hsum2 : sumNumber (cycleListGraph cs ⊕g pathListGraph []) = 2 :=
          (Iso.sumNumber_eq isoC).trans (sumNumber_cycleListGraph_eq_two hcne hc4 hcs)
        have hne4 : IsEmpty ((cycleListGraph cs ⊕g pathListGraph []) ≃g cycleGraph 4) :=
          ⟨fun e ↦ by
            have hc := Nat.card_congr e.toEquiv
            rw [Nat.card_sum, natCard_cycleListVert, natCard_pathListVert, Nat.card_fin] at hc
            rcases cs with _ | ⟨n, _ | ⟨n', cs''⟩⟩
            · exact hcne rfl
            · have hn4 : n = 4 := by simp at hc; omega
              exact hc4 (congrArg (· :: []) hn4)
            · have := hcs n (by simp); have := hcs n' (by simp)
              simp only [List.sum_cons, List.sum_nil, add_zero] at hc; omega⟩
        have hne42 :
            IsEmpty ((cycleListGraph cs ⊕g pathListGraph []) ≃g (cycleGraph 4 ⊕g pathGraph 2)) :=
          ⟨fun e ↦ by
            have := e.minDegree_eq; have := minDegree_cycleGraph_four_sum_pathGraph_two; omega⟩
        refine ⟨fun _ ↦ by omega, ?_⟩
        rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩) <;> [exact (hne4.false e).elim; exact (hne42.false e).elim]
  · have hmin1 := sum_pathListGraph_minDegree_eq_one hcs hps hpne
    have hsum := sumNumber_cycleListGraph_sum_pathListGraph hcs hps hpne
    have hne4 : IsEmpty ((cycleListGraph cs ⊕g pathListGraph ps) ≃g cycleGraph 4) :=
      ⟨fun e ↦ by have := e.minDegree_eq; have := minDegree_cycleGraph_four; omega⟩
    by_cases hspec : cs = [4] ∧ ps = [2]
    · rcases hspec with ⟨rfl, rfl⟩
      have hiso42 :
          Nonempty ((cycleListGraph [4] ⊕g pathListGraph [2]) ≃g (cycleGraph 4 ⊕g pathGraph 2)) :=
        ⟨Iso.sumCongr (cycleListGraphSingletonIso 4) (pathListGraphSingletonIso 2)⟩
      simp only [and_self, ↓reduceIte] at hsum
      exact ⟨fun ⟨_, hne⟩ ↦ (hne.false hiso42.some).elim, fun _ ↦ by omega⟩
    · simp only [hspec, ↓reduceIte] at hsum
      have hne42 := not_iso_cycleFour_sum_pathTwo hcs hps hpne hspec
      refine ⟨fun _ ↦ by omega, ?_⟩
      rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩) <;> [exact (hne4.false e).elim; exact (hne42.false e).elim]

/-- Let `G` be a finite simple graph without isolated vertices of maximum degree at most `2`
(`G.maxDegree ≤ 2`). Then `G.sumNumber = G.minDegree` except when `G` is isomorphic to
`cycleGraph 4` or `cycleGraph 4 ⊕g pathGraph 2`, for which `G.sumNumber = G.minDegree + 1`. -/
theorem sumNumber_eq_minDegree_of_maxDegree_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hnoiso : G.HasNoIsolatedVertices) (hmax : G.maxDegree ≤ 2) :
    (IsEmpty (G ≃g cycleGraph 4) ∧ IsEmpty (G ≃g (cycleGraph 4 ⊕g pathGraph 2)) →
      sumNumber G = G.minDegree) ∧
    (Nonempty (G ≃g cycleGraph 4) ∨ Nonempty (G ≃g (cycleGraph 4 ⊕g pathGraph 2)) →
      sumNumber G = G.minDegree + 1) :=
  sumNumber_eq_minDegree_of_degree_le_two hnoiso (fun v ↦ (G.degree_le_maxDegree v).trans hmax)

/-- Exact `iff` characterization of the maximum-degree-two classification for any finite
isolate-free graph `G` with `G.maxDegree ≤ 2`: `G.sumNumber = G.minDegree` iff `G` is isomorphic
neither to `cycleGraph 4` nor to `cycleGraph 4 ⊕g pathGraph 2`, and
`G.sumNumber = G.minDegree + 1` iff `G` is isomorphic to one of those two graphs. -/
theorem sumNumber_formula_of_maxDegree_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hnoiso : G.HasNoIsolatedVertices) (hmax : G.maxDegree ≤ 2) :
    ((sumNumber G) = G.minDegree ↔
        IsEmpty (G ≃g cycleGraph 4) ∧ IsEmpty (G ≃g (cycleGraph 4 ⊕g pathGraph 2))) ∧
      ((sumNumber G) = G.minDegree + 1 ↔
        Nonempty (G ≃g cycleGraph 4) ∨ Nonempty (G ≃g (cycleGraph 4 ⊕g pathGraph 2))) := by
  have hmain := sumNumber_eq_minDegree_of_maxDegree_le_two hnoiso hmax
  refine ⟨⟨fun heq ↦ ?_, hmain.1⟩, ⟨fun heq ↦ ?_, hmain.2⟩⟩
  · by_contra hnot
    rw [not_and_or, not_isEmpty_iff, not_isEmpty_iff] at hnot
    have := hmain.2 hnot; omega
  · by_contra hnot
    push Not at hnot
    have := hmain.1 hnot; omega

/-- Unconditional upper bound `G.sumNumber ≤ 3` for any finite simple graph `G` satisfying
`∀ v, G.degree v ≤ 2` (including graphs with isolated vertices). -/
theorem sumNumber_le_three_of_degree_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 2) :
    sumNumber G ≤ 3 := by
  classical
  have hcut : ∀ u ∈ G.support, ∀ w ∈ G.supportᶜ, ¬ G.Adj u w :=
    fun u _ w hw hadj ↦ hw ⟨u, hadj.symm⟩
  let iso : G ≃g (G.induce G.support) ⊕g (⊥ : SimpleGraph (G.supportᶜ : Set V)) :=
    (G.induceComplSumIso G.support (fun _ _ hu hw hadj ↦ hcut _ hu _ hw hadj)).symm.trans
      (Iso.sumCongr Iso.refl ⟨Equiv.refl _, fun {u v} ↦ by
        simp only [Equiv.refl_apply, comap_adj, Function.Embedding.coe_subtype, bot_adj]
        exact ⟨False.elim, fun hadj ↦ False.elim (u.2 ⟨v.1, hadj⟩)⟩⟩)
  have hdeg_supp : ∀ v : G.support, (G.induce G.support).degree v ≤ 2 := fun v ↦
    (induce_isCompClosed_degree isCompClosed_support v).trans_le (hdeg v.1)
  have hmain := sumNumber_eq_minDegree_of_degree_le_two
    (hasNoIsolatedVertices_induce_support (G := G)) hdeg_supp
  have hmin_le : (G.induce G.support).minDegree ≤ 2 := by
    by_cases hne : Nonempty G.support
    · obtain ⟨v⟩ := hne; exact (minDegree_le_degree _ v).trans (hdeg_supp v)
    · rw [not_nonempty_iff] at hne; simp [minDegree_of_subsingleton]
  have hsupp_le : sumNumber (G.induce G.support) ≤ 3 := by
    by_cases hce : Nonempty ((G.induce G.support) ≃g cycleGraph 4) ∨
        Nonempty ((G.induce G.support) ≃g (cycleGraph 4 ⊕g pathGraph 2))
    · have := hmain.2 hce; omega
    · push Not at hce; have := hmain.1 hce; omega
  exact ((Iso.sumNumber_eq iso).trans_le (sumNumber_sum_bot_le (G.induce G.support))).trans hsupp_le

/-- Unconditional upper bound `G.sumNumber ≤ 3` for any finite graph `G` with `G.maxDegree ≤ 2`
(including graphs with isolated vertices). -/
theorem sumNumber_le_three_of_maxDegree_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmax : G.maxDegree ≤ 2) : sumNumber G ≤ 3 :=
  sumNumber_le_three_of_degree_le_two (fun v ↦ (G.degree_le_maxDegree v).trans hmax)

/-- Sharpness of `G.HasNoIsolatedVertices`: `cycleGraph 3 ⊕g ⊥₁` has `maxDegree = 2` and is
isomorphic neither to `cycleGraph 4` nor to `cycleGraph 4 ⊕g pathGraph 2`, yet its `minDegree` is
`0` while its `sumNumber` is `1`. -/
theorem sumNumber_c3_sum_bot_one_ne_minDegree :
    (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))).maxDegree = 2 ∧
    IsEmpty ((cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))) ≃g cycleGraph 4) ∧
    IsEmpty ((cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))) ≃g (cycleGraph 4 ⊕g pathGraph 2)) ∧
    (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))).minDegree = 0 ∧
    sumNumber (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))) = 1 := by
  let G := cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))
  have hdeg_inl : ∀ u : Fin 3, G.degree (.inl u) = 2 := fun u ↦ by
    change (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))).degree (.inl u) = 2
    rw [degree_sum_inl']; exact cycleGraph_degree_three_le (n := 0) (v := u)
  have hdeg_inr : ∀ i : Fin 1, G.degree (.inr i) = 0 := fun i ↦ by
    change (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))).degree (.inr i) = 0
    rw [degree_sum_inr']; rfl
  have hmax : G.maxDegree = 2 := le_antisymm
    (maxDegree_le_of_degree_le G 2 <| by
      rintro (u | i); exacts [(hdeg_inl u).le, (hdeg_inr i).le.trans (by decide)])
    ((hdeg_inl 0).symm.trans_le (degree_le_maxDegree' G (.inl 0)))
  have hmin : G.minDegree = 0 :=
    Nat.eq_zero_of_le_zero ((minDegree_le_degree' G (.inr 0)).trans_eq (hdeg_inr 0))
  have hemp4 : IsEmpty (G ≃g cycleGraph 4) := ⟨fun iso ↦ by
    obtain ⟨w, hw⟩ := hasNoIsolatedVertices_cycleGraph (n := 4) (by decide) (iso (.inr 0))
    have hadj := iso.symm.map_rel_iff.mpr hw
    rw [iso.symm_apply_apply] at hadj
    rcases h : iso.symm w with u | i <;> simp [G, h] at hadj⟩
  have hemp42 : IsEmpty (G ≃g (cycleGraph 4 ⊕g pathGraph 2)) := ⟨fun iso ↦ by
    have hc := Fintype.card_congr iso.toEquiv; simp at hc⟩
  have hsum : sumNumber G = 1 := by
    apply le_antisymm
    · let iso2 : (G ⊕g (⊥ : SimpleGraph (Fin 1))) ≃g
          (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 2))) :=
        Iso.sumAssoc.trans (Iso.sumCongr Iso.refl
          ⟨finSumFinEquiv, fun {a b} ↦ by cases a <;> cases b <;> simp⟩)
      exact sumNumber_le_of_isSumLabeling
        (((Iso.isSumLabeling_comp_iff iso2)).mpr isSumLabeling_c3BaseLabel)
    · rw [le_sumNumber_iff]
      intro m hm hsum0
      obtain rfl : m = 0 := by omega
      let iso0 : (G ⊕g (⊥ : SimpleGraph (Fin 0))) ≃g G :=
        ⟨Equiv.sumEmpty _ _, by
          rintro (x | i) (y | j) <;>
            first | exact @sum_adj_inl _ _ G (⊥ : SimpleGraph (Fin 0)) x y |
              exact j.elim0 | exact i.elim0⟩
      obtain ⟨f, hf⟩ := isSumGraph_iff.mp (((Iso.isSumGraph_iff iso0)).mp hsum0)
      have hiso : ∀ x : Fin 3 ⊕ Fin 1, G.IsIsolated x → x = .inr 0 := by
        rintro (u | i) hi
        · exact absurd (sum_adj_inl.mpr (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 3) u))
            (hi (.inl (u + 1)))
        · exact congrArg Sum.inr (Subsingleton.elim i 0)
      have hmax_f : ∀ u : Fin 3, f (.inl u) < f (.inr 0) := by
        obtain ⟨xmax, _, hxmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
        have hxeq := hiso xmax (hf.isIsolated_of_forall_le fun y ↦ hxmax y (Finset.mem_univ y))
        subst hxeq; intro u
        exact lt_of_le_of_ne (hxmax (.inl u) (Finset.mem_univ _)) (hf.injective.ne (by simp))
      obtain ⟨z01, hz01⟩ := hf.exists_add_eq_of_adj (u := .inl 0) (v := .inl 1) (by decide)
      obtain ⟨z12, hz12⟩ := hf.exists_add_eq_of_adj (u := .inl 1) (v := .inl 2) (by decide)
      obtain ⟨z20, hz20⟩ := hf.exists_add_eq_of_adj (u := .inl 2) (v := .inl 0) (by decide)
      have h0p := hf.pos (.inl 0); have h1p := hf.pos (.inl 1); have h2p := hf.pos (.inl 2)
      have h0lt := hmax_f 0; have h1lt := hmax_f 1; have h2lt := hmax_f 2
      have hne01 : f (.inl 0) ≠ f (.inl 1) := hf.injective.ne (by decide)
      have hne12 : f (.inl 1) ≠ f (.inl 2) := hf.injective.ne (by decide)
      have hne20 : f (.inl 2) ≠ f (.inl 0) := hf.injective.ne (by decide)
      have hvals : ∀ z : Fin 3 ⊕ Fin 1,
          f z = f (.inl 0) ∨ f z = f (.inl 1) ∨ f z = f (.inl 2) ∨ f z = f (.inr 0) := by
        rintro (u | i)
        · induction u using fin3_cases <;> simp
        · rw [Subsingleton.elim i 0]; simp
      have c01 := hvals z01; have c12 := hvals z12; have c20 := hvals z20; omega
  exact ⟨hmax, hemp4, hemp42, hmin, hsum⟩

end MainTheorem

/-! ### 3. Algorithmic Component Reordering and `108`-Vertex Benchmark Verification -/

section FlagshipExample

private lemma degree_pathGraph_le_two (n : ℕ) (u : Fin n) [Fintype ((pathGraph n).neighborSet u)] :
    (pathGraph n).degree u ≤ 2 := by
  classical
  let cand : Finset (Fin n) :=
    (if h1 : u.val + 1 < n then {⟨u.val + 1, h1⟩} else ∅) ∪
      (if h0 : 0 < u.val then {⟨u.val - 1, by omega⟩} else ∅)
  have hsub : (pathGraph n).neighborFinset u ⊆ cand := by
    intro v hv; rw [mem_neighborFinset, pathGraph_adj] at hv; simp only [cand, Finset.mem_union]
    rcases hv with h | h
    · left; have h1 : u.val + 1 < n := by omega
      simp only [h1, ↓reduceDIte, Finset.mem_singleton, Fin.ext_iff]; omega
    · right; have h0 : 0 < u.val := by omega
      simp only [h0, ↓reduceDIte, Finset.mem_singleton, Fin.ext_iff]; omega
  have hc1 :
      (if h1 : u.val + 1 < n then ({⟨u.val + 1, h1⟩} : Finset (Fin n)) else ∅).card ≤ 1 := by
    split_ifs <;> simp
  have hc2 :
      (if h0 : 0 < u.val then ({⟨u.val - 1, by omega⟩} : Finset (Fin n)) else ∅).card ≤ 1 := by
    split_ifs <;> simp
  calc (pathGraph n).degree u
      = ((pathGraph n).neighborFinset u).card := (card_neighborFinset_eq_degree _ _).symm
    _ ≤ cand.card := Finset.card_le_card hsub
    _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ 1 + 1 := add_le_add hc1 hc2
    _ = 2 := rfl

/-- Vertex type of `sectionOneCyclesGraph`. -/
abbrev SectionOneCyclesVert :=
  (((Fin 5 × Fin 3 ⊕ Fin 2 × Fin 4) ⊕ Fin 6) ⊕ Fin 2 × Fin 7) ⊕ Fin 3 × Fin 9

/-- The `70`-vertex pure-cycle disjoint union `5C₃ + 2C₄ + C₆ + 2C₇ + 3C₉`. -/
def sectionOneCyclesGraph : SimpleGraph SectionOneCyclesVert :=
  (((kCopyGraph 5 (cycleGraph 3) ⊕g kCopyGraph 2 (cycleGraph 4)) ⊕g cycleGraph 6) ⊕g
    kCopyGraph 2 (cycleGraph 7)) ⊕g kCopyGraph 3 (cycleGraph 9)

/-- Definitional expansion of `sectionOneCyclesGraph`. -/
theorem sectionOneCyclesGraph_def :
    sectionOneCyclesGraph =
      ((((kCopyGraph 5 (cycleGraph 3) ⊕g kCopyGraph 2 (cycleGraph 4)) ⊕g cycleGraph 6) ⊕g
        kCopyGraph 2 (cycleGraph 7)) ⊕g kCopyGraph 3 (cycleGraph 9)) := by rfl

/-- Decidable adjacency instance on `sectionOneCyclesGraph`. -/
instance instDecidableRelSectionOneCyclesGraphAdj :
    DecidableRel sectionOneCyclesGraph.Adj := by
  rw [sectionOneCyclesGraph_def]
  exact @TauCeti.instDecidableRelSumAdj _ _ _ _
    (@TauCeti.instDecidableRelSumAdj _ _ _ _
      (@TauCeti.instDecidableRelSumAdj _ _ _ _
        (@TauCeti.instDecidableRelSumAdj _ _ _ _
          (instDecidableRelKCopyGraphAdj 5 (cycleGraph 3))
          (instDecidableRelKCopyGraphAdj 2 (cycleGraph 4)))
        inferInstance)
      (instDecidableRelKCopyGraphAdj 2 (cycleGraph 7)))
    (instDecidableRelKCopyGraphAdj 3 (cycleGraph 9))

/-- Vertex type of `sectionOneExampleGraph`. -/
abbrev SectionOneExampleVert :=
  (((SectionOneCyclesVert ⊕ Fin 4 × Fin 2) ⊕ Fin 5) ⊕ Fin 2 × Fin 8) ⊕ Fin 9

/-- The `108`-vertex multi-component benchmark graph
`5C₃ + 2C₄ + C₆ + 2C₇ + 3C₉ + 4P₂ + P₅ + 2P₈ + P₉`. -/
def sectionOneExampleGraph : SimpleGraph SectionOneExampleVert :=
  (((sectionOneCyclesGraph ⊕g kCopyGraph 4 (pathGraph 2)) ⊕g pathGraph 5) ⊕g
    kCopyGraph 2 (pathGraph 8)) ⊕g pathGraph 9

/-- Definitional expansion of `sectionOneExampleGraph`. -/
theorem sectionOneExampleGraph_def :
    sectionOneExampleGraph =
      ((((sectionOneCyclesGraph ⊕g kCopyGraph 4 (pathGraph 2)) ⊕g pathGraph 5) ⊕g
        kCopyGraph 2 (pathGraph 8)) ⊕g pathGraph 9) := by rfl

/-- Decidable adjacency instance on `sectionOneExampleGraph`. -/
instance instDecidableRelSectionOneExampleGraphAdj :
    DecidableRel sectionOneExampleGraph.Adj := by
  rw [sectionOneExampleGraph_def]
  exact @TauCeti.instDecidableRelSumAdj _ _ _ _
    (@TauCeti.instDecidableRelSumAdj _ _ _ _
      (@TauCeti.instDecidableRelSumAdj _ _ _ _
        (@TauCeti.instDecidableRelSumAdj _ _ _ _
          instDecidableRelSectionOneCyclesGraphAdj
          (instDecidableRelKCopyGraphAdj 4 (pathGraph 2)))
        inferInstance)
      (instDecidableRelKCopyGraphAdj 2 (pathGraph 8)))
    inferInstance

/-- Algorithmic reordering isomorphism: the disjoint union
`5C₃ + 2C₄ + C₆ + 2C₇ + 3C₉ + 4P₂ + P₅ + 2P₈ + P₉` is graph-isomorphic to the ordered component
sequence `3C₉ + 2C₇ + C₆ + 5C₃ + 2C₄ + P₉ + 2P₈ + P₅ + 4P₂`. -/
theorem sectionOneAlgoReordering_iso :
    Nonempty
      ((cycleListGraph [3, 3, 3, 3, 3, 4, 4, 6, 7, 7, 9, 9, 9] ⊕g
          pathListGraph [2, 2, 2, 2, 5, 8, 8, 9]) ≃g
        (cycleListGraph [9, 9, 9, 7, 7, 6, 3, 3, 3, 3, 3, 4, 4] ⊕g
          pathListGraph [9, 8, 8, 5, 2, 2, 2, 2])) := by
  obtain ⟨eC⟩ := cycleListGraph_iso_of_perm
    (by decide : List.Perm [3, 3, 3, 3, 3, 4, 4, 6, 7, 7, 9, 9, 9]
      [9, 9, 9, 7, 7, 6, 3, 3, 3, 3, 3, 4, 4])
  obtain ⟨eP⟩ := pathListGraph_iso_of_perm
    (by decide : List.Perm [2, 2, 2, 2, 5, 8, 8, 9] [9, 8, 8, 5, 2, 2, 2, 2])
  exact ⟨Iso.sumCongr eC eP⟩

private lemma degree_sectionOneCyclesGraph_eq_two (v : SectionOneCyclesVert) :
    sectionOneCyclesGraph.degree v = 2 := by
  classical
  rw [degree_eq_of_eq sectionOneCyclesGraph_def v]
  rcases v with ((((⟨i3, u3⟩ | ⟨i4, u4⟩) | u6) | ⟨i7, u7⟩) | ⟨i9, u9⟩)
  · simp only [degree_sum_inl', degree_kCopyGraph]
    exact cycleGraph_degree_three_le (n := 0) (v := u3)
  · simp only [degree_sum_inl', degree_sum_inr', degree_kCopyGraph]
    exact cycleGraph_degree_three_le (n := 1) (v := u4)
  · simp only [degree_sum_inl', degree_sum_inr']
    exact cycleGraph_degree_three_le (n := 3) (v := u6)
  · simp only [degree_sum_inl', degree_sum_inr', degree_kCopyGraph]
    exact cycleGraph_degree_three_le (n := 4) (v := u7)
  · simp only [degree_sum_inr', degree_kCopyGraph]
    exact cycleGraph_degree_three_le (n := 6) (v := u9)

/-- Joint verification on the `70`-vertex `2`-regular cycle union `5C₃ + 2C₄ + C₆ + 2C₇ + 3C₉`:
satisfies `HasNoIsolatedVertices`, `maxDegree = 2`, `minDegree = 2`, non-isomorphism to
`cycleGraph 4` and `cycleGraph 4 ⊕g pathGraph 2`, and `sumNumber = 2`. -/
theorem sectionOneCyclesGraph_classification :
    sectionOneCyclesGraph.HasNoIsolatedVertices ∧
    sectionOneCyclesGraph.maxDegree = 2 ∧
    sectionOneCyclesGraph.minDegree = 2 ∧
    IsEmpty (sectionOneCyclesGraph ≃g cycleGraph 4) ∧
    IsEmpty (sectionOneCyclesGraph ≃g (cycleGraph 4 ⊕g pathGraph 2)) ∧
    sumNumber sectionOneCyclesGraph = 2 := by
  have hreg : sectionOneCyclesGraph.IsRegularOfDegree 2 := degree_sectionOneCyclesGraph_eq_two
  have hnoiso : sectionOneCyclesGraph.HasNoIsolatedVertices := by
    rw [sectionOneCyclesGraph_def]
    exact hasNoIsolatedVertices_sum
      (hasNoIsolatedVertices_sum
        (hasNoIsolatedVertices_sum
          (hasNoIsolatedVertices_sum
            (hasNoIsolatedVertices_kCopyGraph (hasNoIsolatedVertices_cycleGraph (by decide)))
            (hasNoIsolatedVertices_kCopyGraph (hasNoIsolatedVertices_cycleGraph (by decide))))
          (hasNoIsolatedVertices_cycleGraph (by decide)))
        (hasNoIsolatedVertices_kCopyGraph (hasNoIsolatedVertices_cycleGraph (by decide))))
      (hasNoIsolatedVertices_kCopyGraph (hasNoIsolatedVertices_cycleGraph (by decide)))
  have hmax : sectionOneCyclesGraph.maxDegree = 2 := hreg.maxDegree_eq
  have hmin : sectionOneCyclesGraph.minDegree = 2 := hreg.minDegree_eq
  have hemp4 : IsEmpty (sectionOneCyclesGraph ≃g cycleGraph 4) := ⟨fun iso ↦ by
    have hc := Fintype.card_congr iso.toEquiv; simp [SectionOneCyclesVert] at hc⟩
  have hemp42 : IsEmpty (sectionOneCyclesGraph ≃g (cycleGraph 4 ⊕g pathGraph 2)) := ⟨fun iso ↦ by
    have hc := Fintype.card_congr iso.toEquiv; simp [SectionOneCyclesVert] at hc⟩
  have hsum := (sumNumber_eq_minDegree_of_maxDegree_le_two hnoiso hmax.le).1 ⟨hemp4, hemp42⟩
  exact ⟨hnoiso, hmax, hmin, hemp4, hemp42, hsum.trans hmin⟩

/-- Joint verification on the `108`-vertex multi-component benchmark graph
`5C₃ + 2C₄ + C₆ + 2C₇ + 3C₉ + 4P₂ + P₅ + 2P₈ + P₉`: satisfies `HasNoIsolatedVertices`,
`maxDegree = 2`, `minDegree = 1`, non-isomorphism to `cycleGraph 4` and
`cycleGraph 4 ⊕g pathGraph 2`, and `sumNumber = 1`. -/
theorem sectionOneExampleGraph_classification :
    sectionOneExampleGraph.HasNoIsolatedVertices ∧ sectionOneExampleGraph.maxDegree = 2 ∧
    sectionOneExampleGraph.minDegree = 1 ∧ IsEmpty (sectionOneExampleGraph ≃g cycleGraph 4) ∧
    IsEmpty (sectionOneExampleGraph ≃g (cycleGraph 4 ⊕g pathGraph 2)) ∧
    sumNumber sectionOneExampleGraph = 1 := by
  obtain ⟨hnoisoC, _, _, _, _, _⟩ := sectionOneCyclesGraph_classification
  have hnoiso : sectionOneExampleGraph.HasNoIsolatedVertices := by
    rw [sectionOneExampleGraph_def]
    exact hasNoIsolatedVertices_sum
      (hasNoIsolatedVertices_sum
        (hasNoIsolatedVertices_sum
          (hasNoIsolatedVertices_sum hnoisoC
            (hasNoIsolatedVertices_kCopyGraph (hasNoIsolatedVertices_pathGraph (by decide))))
          (hasNoIsolatedVertices_pathGraph (by decide)))
        (hasNoIsolatedVertices_kCopyGraph (hasNoIsolatedVertices_pathGraph (by decide))))
      (hasNoIsolatedVertices_pathGraph (by decide))
  have hdeg_le : ∀ v : SectionOneExampleVert, sectionOneExampleGraph.degree v ≤ 2 := fun v ↦ by
    classical
    rw [degree_eq_of_eq sectionOneExampleGraph_def v]
    rcases v with ((((vc | ⟨ip2, up2⟩) | up5) | ⟨ip8, up8⟩) | up9)
    · rw [degree_sum_inl', degree_sum_inl', degree_sum_inl', degree_sum_inl',
        degree_fintype_congr sectionOneCyclesGraph vc _ _]
      exact (degree_sectionOneCyclesGraph_eq_two vc).le
    · simp only [degree_sum_inl', degree_sum_inr', degree_kCopyGraph]
      exact degree_pathGraph_le_two 2 up2
    · simp only [degree_sum_inl', degree_sum_inr']; exact degree_pathGraph_le_two 5 up5
    · simp only [degree_sum_inl', degree_sum_inr', degree_kCopyGraph]
      exact degree_pathGraph_le_two 8 up8
    · simp only [degree_sum_inr']; exact degree_pathGraph_le_two 9 up9
  let v_c3 : SectionOneExampleVert :=
    .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (0, 0))))))))
  have hdeg_c3 : sectionOneExampleGraph.degree v_c3 = 2 := by
    classical
    rw [degree_eq_of_eq sectionOneExampleGraph_def v_c3,
      degree_sum_inl', degree_sum_inl', degree_sum_inl', degree_sum_inl',
      degree_fintype_congr sectionOneCyclesGraph _ _ _]
    exact degree_sectionOneCyclesGraph_eq_two (.inl (.inl (.inl (.inl (0, 0)))))
  have hdeg_p9 : sectionOneExampleGraph.degree (.inr 0) = 1 := by
    classical
    rw [degree_eq_of_eq sectionOneExampleGraph_def (.inr 0), degree_sum_inr']
    convert (by decide : (pathGraph 9).degree 0 = 1)
  have hmax : sectionOneExampleGraph.maxDegree = 2 :=
    le_antisymm (sectionOneExampleGraph.maxDegree_le_of_forall_degree_le 2 hdeg_le)
      (hdeg_c3.symm.trans_le (sectionOneExampleGraph.degree_le_maxDegree v_c3))
  have hmin : sectionOneExampleGraph.minDegree = 1 := by
    apply le_antisymm
    · exact (sectionOneExampleGraph.minDegree_le_degree (.inr 0)).trans_eq hdeg_p9
    · refine sectionOneExampleGraph.le_minDegree_of_forall_le_degree 1 fun v ↦ ?_
      obtain ⟨w, hw⟩ := hnoiso v
      rw [← ncard_neighborSet]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hw⟩
  have hemp4 : IsEmpty (sectionOneExampleGraph ≃g cycleGraph 4) := ⟨fun iso ↦ by
    have hc := Fintype.card_congr iso.toEquiv
    simp [SectionOneExampleVert, SectionOneCyclesVert] at hc⟩
  have hemp42 : IsEmpty (sectionOneExampleGraph ≃g (cycleGraph 4 ⊕g pathGraph 2)) := ⟨fun iso ↦ by
    have hc := Fintype.card_congr iso.toEquiv
    simp [SectionOneExampleVert, SectionOneCyclesVert] at hc⟩
  have hsum := (sumNumber_eq_minDegree_of_maxDegree_le_two hnoiso hmax.le).1 ⟨hemp4, hemp42⟩
  exact ⟨hnoiso, hmax, hmin, hemp4, hemp42, hsum.trans hmin⟩

/-- Verification of both exceptional branches of the maximum-degree-two classification
(`cycleGraph 4` with `minDegree = 2, sumNumber = 3`, and `cycleGraph 4 ⊕g pathGraph 2` with
`minDegree = 1, sumNumber = 2`). -/
theorem exceptional_graphs_classification :
    ((cycleGraph 4).HasNoIsolatedVertices ∧ (cycleGraph 4).maxDegree = 2 ∧
      (cycleGraph 4).minDegree = 2 ∧ sumNumber (cycleGraph 4) = 3) ∧
    ((cycleGraph 4 ⊕g pathGraph 2).HasNoIsolatedVertices ∧
      (cycleGraph 4 ⊕g pathGraph 2).maxDegree = 2 ∧
      (cycleGraph 4 ⊕g pathGraph 2).minDegree = 1 ∧
      sumNumber (cycleGraph 4 ⊕g pathGraph 2) = 2) := by
  have hreg4 : (cycleGraph 4).IsRegularOfDegree 2 := fun u ↦ by
    convert cycleGraph_degree_three_le (n := 1) (v := u)
  have hno4 : (cycleGraph 4).HasNoIsolatedVertices := hasNoIsolatedVertices_cycleGraph (by decide)
  have hno42 : (cycleGraph 4 ⊕g pathGraph 2).HasNoIsolatedVertices :=
    hasNoIsolatedVertices_sum hno4 (hasNoIsolatedVertices_pathGraph (by decide))
  have hmax42 : (cycleGraph 4 ⊕g pathGraph 2).maxDegree = 2 := by
    apply le_antisymm
    · refine (cycleGraph 4 ⊕g pathGraph 2).maxDegree_le_of_forall_degree_le 2 ?_
      rintro (u | v)
      · rw [degree_sum_inl']; exact (hreg4 u).le
      · rw [degree_sum_inr']; exact degree_pathGraph_le_two 2 v
    · have hd0 : (cycleGraph 4 ⊕g pathGraph 2).degree (.inl 0) = 2 := by
        rw [degree_sum_inl']; exact hreg4 0
      exact ((degree_fintype_congr _ _ _ _).trans hd0).symm.trans_le
        ((cycleGraph 4 ⊕g pathGraph 2).degree_le_maxDegree (.inl 0))
  have hmin42 : (cycleGraph 4 ⊕g pathGraph 2).minDegree = 1 :=
    minDegree_cycleGraph_four_sum_pathGraph_two
  have hsum4 := (sumNumber_eq_minDegree_of_maxDegree_le_two hno4 hreg4.maxDegree_eq.le).2
    (Or.inl ⟨Iso.refl⟩)
  have hsum42 := (sumNumber_eq_minDegree_of_maxDegree_le_two hno42 hmax42.le).2
    (Or.inr ⟨Iso.refl⟩)
  exact ⟨⟨hno4, hreg4.maxDegree_eq, hreg4.minDegree_eq, hsum4.trans (by rw [hreg4.minDegree_eq])⟩,
    ⟨hno42, hmax42, hmin42, hsum42.trans (by rw [hmin42])⟩⟩

end FlagshipExample

end Papers.arxiv_2301_02178
