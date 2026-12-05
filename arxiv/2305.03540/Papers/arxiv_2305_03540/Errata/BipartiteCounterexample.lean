module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Ravindra, Sanghita Ghosh, and
   Abraham V. M., "Odd sun-free Triangulated Graphs are $S$-perfect", arXiv:2305.03540 (v1),
   https://arxiv.org/abs/2305.03540v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Papers.arxiv_2305_03540.Defs

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Erratum 2 Counterexample: Bipartite Graph Refuting Theorem `\ref{sperfect}` & Section 3 Conjecture

Formal counterexample `g18Graph` on `Fin 18` for Erratum 2 (Theorem `\ref{sperfect}` and the
Section 3 Conjecture) in Ravindra, Ghosh, and Abraham,
*Odd sun-free Triangulated Graphs are $S$-perfect* (`arXiv:2305.03540v1`).

## Main declarations

- `g18Nbrs`, `g18Graph`, `isBipartite_g18Graph`, `cliqueFree_three_g18Graph`,
  `not_hasInducedCycle_three_g18Graph`, `isOddSuperSunFree_g18Graph`,
  `eq_six_of_hasInducedCycle_g18Graph`, `sIndepNumber_g18Graph`, `dominationNumber_g18Graph`,
  `inducedStarCoverNumber_g18Graph`, `not_isStarPerfect_g18Graph`, `not_isSPerfect_g18Graph`.

## Source correspondence

`main.tex` (`arXiv:2305.03540v1`), lines 134–136 and 262–270.

## Formalization Notes

Formal counterexample for Erratum 2 of `arXiv:2305.03540v1`.
-/

@[expose] public section

namespace Papers.arxiv_2305_03540

open SimpleGraph

section Erratum2

private lemma fin_ne_add_two_err2 {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) : i ≠ i + 1 + 1 := by
  intro h; have hv := congrArg Fin.val
    (add_left_cancel (show i + (1 + 1) = i + 0 by simpa [add_assoc] using h.symm))
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k),
    Nat.mod_eq_of_lt (by omega : 2 < k)] at hv

private lemma isSIndep_disjoint_check_err2 {V : Type*} (G : SimpleGraph V) (T : Finset V)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ z : V, ¬ ((z = x ∨ G.Adj x z) ∧ (z = y ∨ G.Adj y z))) :
    IsSIndepSet G (T : Set V) := fun _ hx _ hy hne ↦ Set.disjoint_left.mpr fun z hzx hzy ↦
  h _ hx _ hy hne z ⟨(G.mem_closedNeighborSet _ _).mp hzx, (G.mem_closedNeighborSet _ _).mp hzy⟩

private lemma not_both_cl_at_err2 {V : Type*} {G : SimpleGraph V} {T : Finset V}
    (hT : IsSIndepSet G (T : Set V)) (z : V) {a b : V} (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b)
    (hza : z = a ∨ G.Adj a z) (hzb : z = b ∨ G.Adj b z) : False :=
  Set.disjoint_left.mp (hT ha hb hne) ((G.mem_closedNeighborSet _ _).mp hza)
    ((G.mem_closedNeighborSet _ _).mp hzb)

/-- Adjacency list of `g18Graph` on `Fin 18`. -/
def g18Nbrs (u : Fin 18) : List (Fin 18) :=
  match u.val with
  | 0 => [5, 1] | 1 => [0, 2, 6] | 2 => [1, 3, 9, 10] | 3 => [2, 4, 13, 14]
  | 4 => [3, 5, 17] | 5 => [4, 0] | 6 => [1, 7] | 7 => [6, 8] | 8 => [7, 9]
  | 9 => [8, 2] | 10 => [2, 11] | 11 => [10, 12] | 12 => [11, 13] | 13 => [12, 3]
  | 14 => [3, 15] | 15 => [14, 16] | 16 => [15, 17] | 17 => [16, 4] | _ => []

/-- `18`-vertex bipartite graph (`C_6` on `0..5` plus three `P_4` ears) refuting Theorem
`\ref{sperfect}` and the Section 3 Conjecture of `arXiv:2305.03540v1`. -/
def g18Graph : SimpleGraph (Fin 18) where
  Adj u v := v ∈ g18Nbrs u
  symm := ⟨fun u v h ↦ (by decide : ∀ a : Fin 18, ∀ b ∈ g18Nbrs a, a ∈ g18Nbrs b) u v h⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `g18Graph`. -/
instance instDecidableRelG18GraphAdj : DecidableRel g18Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (v ∈ g18Nbrs u))

lemma g18Graph_def :
    g18Graph = ⟨fun u v ↦ v ∈ g18Nbrs u, g18Graph.symm, g18Graph.loopless⟩ := rfl

@[simp, grind =] lemma g18Graph_adj (u v : Fin 18) : g18Graph.Adj u v ↔ v ∈ g18Nbrs u := Iff.rfl

private def g18ColorFn (i : Fin 18) : Fin 2 :=
  if 10 ≤ i.val ∧ i.val ≤ 13 then ⟨(i.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
  else ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

/-- `g18Graph` is bipartite (`2`-colorable). -/
theorem isBipartite_g18Graph : g18Graph.IsBipartite := by
  refine ⟨⟨g18ColorFn, fun {u v} huv ↦ ?_⟩⟩
  rw [g18Graph_adj] at huv
  fin_cases u <;> simp only [g18Nbrs, List.mem_cons, List.not_mem_nil, or_false] at huv <;>
    rcases huv with rfl | rfl | rfl | rfl <;> decide

/-- `g18Graph` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_g18Graph : g18Graph.CliqueFree 3 :=
  (cliqueFree_three_iff_not_hasInducedCycle_three g18Graph).mpr
    (isBipartite_g18Graph.not_hasInducedCycle_odd 0)

/-- `g18Graph` has no induced `3`-cycle. -/
theorem not_hasInducedCycle_three_g18Graph : ¬ g18Graph.HasInducedCycle 3 :=
  isBipartite_g18Graph.not_hasInducedCycle_odd 0

/-- `g18Graph` is odd super sun-free (every closed walk in a bipartite graph has even length). -/
theorem isOddSuperSunFree_g18Graph : IsOddSuperSunFree g18Graph := by
  rw [isOddSuperSunFree_iff]; rintro k hk ⟨_, _, _, v, _, _, _, _, hvadj, _⟩
  let _ : NeZero k := ⟨by omega⟩
  have hwalk : ∀ r : ℕ, ∃ q : g18Graph.Walk (v 0).1 (v ⟨r % k, Nat.mod_lt _ (by omega)⟩).1,
      q.length = r := fun r ↦ by
    induction r with
    | zero => exact ⟨.nil, rfl⟩
    | succ r ih =>
      obtain ⟨q, hq⟩ := ih
      have heq : (⟨r % k, Nat.mod_lt _ (by omega)⟩ : Fin k) + 1 =
          ⟨(r + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k), Nat.add_mod]
      exact ⟨q.concat (heq ▸ hvadj _), by simp [hq]⟩
  obtain ⟨q, hq⟩ := hwalk k; obtain ⟨c⟩ := isBipartite_g18Graph
  have heven := (isBipartite_iff_forall_walk_even_length.mp ⟨c⟩) (v 0).1
    (q.copy rfl (by simp [Nat.mod_self]))
  rw [show (q.copy rfl (by simp [Nat.mod_self])).length = k by simpa using hq] at heven
  exact (Nat.not_even_iff_odd.mpr hk) heven

private lemma range_mem_of_degree_two {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (f : cycleGraph m ↪g G) {v a b : V} (hv : v ∈ Set.range f)
    (hN : ∀ w : V, G.Adj v w ↔ w = a ∨ w = b) : a ∈ Set.range f ∧ b ∈ Set.range f := by
  let _ : NeZero m := ⟨by omega⟩; obtain ⟨i, rfl⟩ := hv
  have hadj1 : G.Adj (f i) (f (i + 1)) := f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one hm i)
  have hadj2 : G.Adj (f i) (f (i - 1)) := f.map_adj_iff.mpr
    ((TauCeti.cycleGraph_adj_add_one hm (i - 1)).symm |> fun h ↦ by rwa [sub_add_cancel] at h)
  have hne : f (i + 1) ≠ f (i - 1) := fun h ↦ fin_ne_add_two_err2 hm (i - 1)
    (by rw [sub_add_cancel]; exact (f.injective h).symm)
  rcases (hN _).mp hadj1 with h1 | h1 <;> rcases (hN _).mp hadj2 with h2 | h2
  exacts [absurd (h1.trans h2.symm) hne, ⟨⟨i + 1, h1⟩, ⟨i - 1, h2⟩⟩,
    ⟨⟨i - 1, h2⟩, ⟨i + 1, h1⟩⟩, absurd (h1.trans h2.symm) hne]

private def cycleGraphRevIso (m : ℕ) [NeZero m] : cycleGraph m ≃g cycleGraph m where
  toFun i := -i; invFun i := -i; left_inv := neg_neg; right_inv := neg_neg
  map_rel_iff' {i j} := by
    dsimp; simp only [cycleGraph_adj']
    rw [show -i - -j = j - i by abel, show -j - -i = i - j by abel, or_comm]

private lemma inducedCycle_ear_eq_six {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (f : cycleGraph m ↪g G) {a x₁ x₂ x₃ x₄ b : V} (hadj_ab : G.Adj a b)
    (h1 : ∀ w, G.Adj x₁ w ↔ w = a ∨ w = x₂) (h2 : ∀ w, G.Adj x₂ w ↔ w = x₁ ∨ w = x₃)
    (h3 : ∀ w, G.Adj x₃ w ↔ w = x₂ ∨ w = x₄) (h4 : ∀ w, G.Adj x₄ w ↔ w = x₃ ∨ w = b)
    (hnd : ([a, x₁, x₂, x₃, x₄, b] : List V).Nodup)
    (hmem : x₁ ∈ Set.range f ∨ x₂ ∈ Set.range f ∨ x₃ ∈ Set.range f ∨ x₄ ∈ Set.range f) :
    m = 6 := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  have hx1 : x₁ ∈ Set.range f := by
    rcases hmem with h | h | h | h
    exacts [h, (range_mem_of_degree_two hm f h h2).1,
      (range_mem_of_degree_two hm f (range_mem_of_degree_two hm f h h3).1 h2).1,
      (range_mem_of_degree_two hm f (range_mem_of_degree_two hm f
        (range_mem_of_degree_two hm f h h4).1 h3).1 h2).1]
  obtain ⟨i, hi⟩ := hx1
  have hadj_next : G.Adj x₁ (f (i + 1)) :=
    hi ▸ f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one hm i)
  have hadj_prev : G.Adj x₁ (f (i - 1)) := hi ▸ f.map_adj_iff.mpr
    ((TauCeti.cycleGraph_adj_add_one hm (i - 1)).symm |> fun h ↦ by rwa [sub_add_cancel] at h)
  have hne_pn : f (i - 1) ≠ f (i + 1) := fun heq ↦
    fin_ne_add_two_err2 hm (i - 1) (by rw [sub_add_cancel]; exact f.injective heq)
  have main_dir (g : cycleGraph m ↪g G) (j : Fin m)
      (hj : g j = x₁) (hjm1 : g (j - 1) = a) (hjp1 : g (j + 1) = x₂) : m = 6 := by
    have step_next {u v w : V} {k : Fin m} (hk : g k = u) (hkm1 : g (k - 1) = w)
        (hN : ∀ z, G.Adj u z ↔ z = w ∨ z = v) (hwv : w ≠ v) : g (k + 1) = v := by
      have hadj := hk ▸ g.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one hm k)
      have hne : g (k + 1) ≠ w := fun heq ↦ fin_ne_add_two_err2 hm (k - 1)
        (by rw [sub_add_cancel]; exact (g.injective (heq.trans hkm1.symm)).symm)
      exact ((hN _).mp hadj).resolve_left hne
    have ⟨h13, h24, h3b⟩ : x₁ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ b := by
      simp only [List.nodup_cons, List.mem_cons] at hnd; tauto
    have hjp2 := step_next hjp1 ((add_sub_cancel_right j 1).symm ▸ hj) h2 h13
    have hjp3 := step_next hjp2 ((add_sub_cancel_right (j + 1) 1).symm ▸ hjp1) h3 h24
    have hjp4 := step_next hjp3 ((add_sub_cancel_right (j + 1 + 1) 1).symm ▸ hjp2) h4 h3b
    let L : List (Fin m) := [j - 1, j, j + 1, j + 1 + 1, j + 1 + 1 + 1, j + 1 + 1 + 1 + 1]
    have hL : L.Nodup := List.Nodup.of_map g (by
      simpa only [L, List.map_cons, List.map_nil, hjm1, hj, hjp1, hjp2, hjp3, hjp4] using hnd)
    have h6le : 6 ≤ m := (by simp [L] : 6 = L.length).trans_le
      ((List.toFinset_card_of_nodup hL).symm.trans_le
        (by simpa using Finset.card_le_univ L.toFinset))
    have h1_val : (1 : Fin m).val = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
    have hcg : (cycleGraph m).Adj (j - 1) (j + 1 + 1 + 1 + 1) := by
      rw [← g.map_adj_iff, hjm1, hjp4]; exact hadj_ab
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcg with hcase | hcase
    · have h40 : (1 + 1 + 1 + 1 : Fin m) = 0 := add_left_cancel
        (show j + (1 + 1 + 1 + 1) = j + 0 by
          rw [add_zero, show j + (1 + 1 + 1 + 1) = j + 1 + 1 + 1 + 1 by abel, hcase,
            sub_add_cancel])
      have hv := congrArg Fin.val h40
      simp only [Fin.val_add, h1_val, Nat.mod_add_mod, Fin.val_zero] at hv
      rw [show 1 + 1 + 1 + 1 = 4 from rfl, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have h60 : (1 + 1 + 1 + 1 + 1 + 1 : Fin m) = 0 := add_left_cancel
        (show j + (1 + 1 + 1 + 1 + 1 + 1) = j + 0 by
          rw [add_zero, show j + (1 + 1 + 1 + 1 + 1 + 1) = (j + 1 + 1 + 1 + 1 + 1) + 1 by abel,
            ← hcase, sub_add_cancel])
      have hv := congrArg Fin.val h60
      simp only [Fin.val_add, h1_val, Nat.mod_add_mod, Fin.val_zero] at hv
      rw [show 1 + 1 + 1 + 1 + 1 + 1 = 6 from rfl] at hv
      have := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero hv); omega
  rcases (h1 _).mp hadj_prev with hp_a | hp_x2 <;> rcases (h1 _).mp hadj_next with hn_a | hn_x2
  exacts [absurd (hp_a.trans hn_a.symm) hne_pn, main_dir f i hi hp_a hn_x2,
    main_dir (f.comp (cycleGraphRevIso m).toEmbedding) (-i)
      (by simpa [cycleGraphRevIso] using hi)
      (by simpa [cycleGraphRevIso, show -i - 1 = -(i + 1) by abel] using hn_a)
      (by simpa [cycleGraphRevIso, show -i + 1 = -(i - 1) by abel] using hp_x2),
    absurd (hp_x2.trans hn_x2.symm) hne_pn]

private lemma g18_core_adj (a b : Fin 6) :
    g18Graph.Adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ↔ (cycleGraph 6).Adj a b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma cycleGraph_six_no_c4 : ∀ x : Fin 6, ∀ b ∈ ([x - 1, x + 1] : List (Fin 6)),
    ∀ d ∈ ([x - 1, x + 1] : List (Fin 6)), b ≠ d →
    ∀ y ∈ ([b - 1, b + 1] : List (Fin 6)), y ≠ x → ¬ (cycleGraph 6).Adj y d := by decide

/-- Every induced cycle of length at least `3` in `g18Graph` has length `6`. -/
theorem eq_six_of_hasInducedCycle_g18Graph {m : ℕ} (hm : 3 ≤ m) (h : g18Graph.HasInducedCycle m) :
    m = 6 := by
  obtain ⟨f⟩ := h
  by_cases h6 : (6 : Fin 18) ∈ Set.range f ∨ (7 : Fin 18) ∈ Set.range f ∨
      (8 : Fin 18) ∈ Set.range f ∨ (9 : Fin 18) ∈ Set.range f
  · exact inducedCycle_ear_eq_six hm f (a := 1) (x₁ := 6) (x₂ := 7) (x₃ := 8) (x₄ := 9) (b := 2)
      (by decide) (fun w ↦ by fin_cases w <;> decide) (fun w ↦ by fin_cases w <;> decide)
      (fun w ↦ by fin_cases w <;> decide) (fun w ↦ by fin_cases w <;> decide) (by decide) h6
  by_cases h10 : (10 : Fin 18) ∈ Set.range f ∨ (11 : Fin 18) ∈ Set.range f ∨
      (12 : Fin 18) ∈ Set.range f ∨ (13 : Fin 18) ∈ Set.range f
  · exact inducedCycle_ear_eq_six hm f (a := 2) (x₁ := 10) (x₂ := 11) (x₃ := 12) (x₄ := 13)
      (b := 3) (by decide) (fun w ↦ by fin_cases w <;> decide) (fun w ↦ by fin_cases w <;> decide)
      (fun w ↦ by fin_cases w <;> decide) (fun w ↦ by fin_cases w <;> decide) (by decide) h10
  by_cases h14 : (14 : Fin 18) ∈ Set.range f ∨ (15 : Fin 18) ∈ Set.range f ∨
      (16 : Fin 18) ∈ Set.range f ∨ (17 : Fin 18) ∈ Set.range f
  · exact inducedCycle_ear_eq_six hm f (a := 3) (x₁ := 14) (x₂ := 15) (x₃ := 16) (x₄ := 17)
      (b := 4) (by decide) (fun w ↦ by fin_cases w <;> decide) (fun w ↦ by fin_cases w <;> decide)
      (fun w ↦ by fin_cases w <;> decide) (fun w ↦ by fin_cases w <;> decide) (by decide) h14
  push Not at h6 h10 h14
  have hlt6 : ∀ i : Fin m, (f i).val < 6 := fun i ↦ by
    have hmem : f i ∈ Set.range f := ⟨i, rfl⟩; generalize f i = z at hmem; fin_cases z <;> simp_all
  let g : cycleGraph m ↪g cycleGraph 6 :=
    { toFun := fun i ↦ ⟨(f i).val, hlt6 i⟩
      inj' := fun i j hij ↦ f.injective (Fin.ext (congrArg (fun x : Fin 6 ↦ x.val) hij))
      map_rel_iff' := fun {i j} ↦ by
        change (cycleGraph 6).Adj ⟨(f i).val, hlt6 i⟩ ⟨(f j).val, hlt6 j⟩ ↔ (cycleGraph m).Adj i j
        rw [← g18_core_adj, f.map_adj_iff] }
  have hm_le : m ≤ 6 := by simpa using Fintype.card_le_of_injective g g.injective
  have hm_ne3 : m ≠ 3 := fun heq ↦ not_hasInducedCycle_three_g18Graph (heq ▸ ⟨f⟩)
  have hm_ne5 : m ≠ 5 := fun heq ↦
    isBipartite_g18Graph.not_hasInducedCycle_odd 1 (show g18Graph.HasInducedCycle 5 from heq ▸ ⟨f⟩)
  have hm_ne4 : m ≠ 4 := fun heq ↦ by
    subst heq
    have hn : ∀ x b : Fin 6, (cycleGraph 6).Adj x b → b ∈ ([x - 1, x + 1] : List (Fin 6)) := by
      decide
    exact cycleGraph_six_no_c4 (g 0) (g 1) (hn _ _ (g.map_adj_iff.mpr (by decide))) (g 3)
      (hn _ _ (g.map_adj_iff.mpr (by decide))) (g.injective.ne (by decide)) (g 2)
      (hn _ _ (g.map_adj_iff.mpr (by decide))) (g.injective.ne (by decide))
      (g.map_adj_iff.mpr (by decide))
  omega

private def g18IndepB : Fin 6 → Finset (Fin 18)
  | 0 => {5, 0, 1} | 1 => {6, 7, 8} | 2 => {2, 9, 10}
  | 3 => {11, 12, 13} | 4 => {3, 4, 17} | 5 => {14, 15, 16}

private def g18IndepCtr : Fin 6 → Fin 18
  | 0 => 0 | 1 => 7 | 2 => 2 | 3 => 12 | 4 => 4 | 5 => 15

/-- The $S$-independence number of `g18Graph` is `5`. -/
theorem sIndepNumber_g18Graph : sIndepNumber g18Graph = 5 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hT, hcard⟩ := exists_isSIndepSet_card_eq_sIndepNumber g18Graph; rw [← hcard]
    have hB_cov : ∀ x : Fin 18, ∃ i : Fin 6, x ∈ g18IndepB i := by decide
    have hB_ctr : ∀ i : Fin 6, ∀ x ∈ g18IndepB i,
        g18IndepCtr i = x ∨ g18Graph.Adj x (g18IndepCtr i) := by decide
    have hB_le1 (i : Fin 6) : (T ∩ g18IndepB i).card ≤ 1 := Finset.card_le_one.mpr
      fun x hx y hy ↦ by_contra fun hne ↦ not_both_cl_at_err2 hT (g18IndepCtr i)
        (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hne
        (hB_ctr i x (Finset.mem_inter.mp hx).2) (hB_ctr i y (Finset.mem_inter.mp hy).2)
    by_contra! h6
    have hT_card : T.card ≤ ∑ i : Fin 6, (T ∩ g18IndepB i).card :=
      (Finset.card_le_card fun x hx ↦ let ⟨i, hi⟩ := hB_cov x
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hx, hi⟩⟩).trans
        Finset.card_biUnion_le
    have hhit (i : Fin 6) : ∃ x ∈ g18IndepB i, x ∈ T := by
      have hpos : 0 < (T ∩ g18IndepB i).card := by
        by_contra! hle
        have hsum5 : ∑ j : Fin 6, (T ∩ g18IndepB j).card ≤ 5 := by
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (T ∩ g18IndepB j).card)
            (Finset.mem_univ i), (by omega : (T ∩ g18IndepB i).card = 0)]
          simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) ↦ hB_le1 j
        omega
      let ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact ⟨x, (Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩
    have kill {x : Fin 18} (hxT : x ∈ T) (i : Fin 6) (z : Fin 18)
        (hxz : z = x ∨ g18Graph.Adj x z)
        (hB : ∀ y ∈ g18IndepB i, x ≠ y ∧ (z = y ∨ g18Graph.Adj y z)) : False :=
      let ⟨y, hyB, hyT⟩ := hhit i; not_both_cl_at_err2 hT z hxT hyT (hB y hyB).1 hxz (hB y hyB).2
    have h0_in : (0 : Fin 18) ∈ T := by
      obtain ⟨x, hxB, hxT⟩ := hhit 0
      rcases (by decide : ∀ x ∈ g18IndepB 0, x = 5 ∨ x = 0 ∨ x = 1) x hxB with rfl | rfl | rfl
      exacts [(kill hxT 4 4 (by decide) (by decide)).elim, hxT,
        (kill hxT 2 2 (by decide) (by decide)).elim]
    have h10_in : (10 : Fin 18) ∈ T := by
      obtain ⟨y, hyB, hyT⟩ := hhit 2
      rcases (by decide : ∀ y ∈ g18IndepB 2, y = 2 ∨ y = 9 ∨ y = 10) y hyB with rfl | rfl | rfl
      · exact (not_both_cl_at_err2 hT 1 h0_in hyT (by decide) (by decide) (by decide)).elim
      · obtain ⟨z, hzB, hzT⟩ := hhit 1
        rcases (by decide : ∀ z ∈ g18IndepB 1, z = 6 ∨ z = 7 ∨ z = 8) z hzB with rfl | rfl | rfl
        exacts [(not_both_cl_at_err2 hT 1 h0_in hzT (by decide) (by decide) (by decide)).elim,
          (not_both_cl_at_err2 hT 8 hyT hzT (by decide) (by decide) (by decide)).elim,
          (not_both_cl_at_err2 hT 8 hyT hzT (by decide) (by decide) (by decide)).elim]
      · exact hyT
    have h13_in : (13 : Fin 18) ∈ T := by
      obtain ⟨y, hyB, hyT⟩ := hhit 3
      rcases (by decide : ∀ y ∈ g18IndepB 3, y = 11 ∨ y = 12 ∨ y = 13) y hyB with rfl | rfl | rfl
      exacts [(not_both_cl_at_err2 hT 10 h10_in hyT (by decide) (by decide) (by decide)).elim,
        (not_both_cl_at_err2 hT 11 h10_in hyT (by decide) (by decide) (by decide)).elim, hyT]
    have h17_in : (17 : Fin 18) ∈ T := by
      obtain ⟨y, hyB, hyT⟩ := hhit 4
      rcases (by decide : ∀ y ∈ g18IndepB 4, y = 3 ∨ y = 4 ∨ y = 17) y hyB with rfl | rfl | rfl
      exacts [(not_both_cl_at_err2 hT 13 h13_in hyT (by decide) (by decide) (by decide)).elim,
        (not_both_cl_at_err2 hT 5 h0_in hyT (by decide) (by decide) (by decide)).elim, hyT]
    obtain ⟨y, hyB, hyT⟩ := hhit 5
    rcases (by decide : ∀ y ∈ g18IndepB 5, y = 14 ∨ y = 15 ∨ y = 16) y hyB with rfl | rfl | rfl
    exacts [not_both_cl_at_err2 hT 3 h13_in hyT (by decide) (by decide) (by decide),
      not_both_cl_at_err2 hT 16 h17_in hyT (by decide) (by decide) (by decide),
      not_both_cl_at_err2 hT 17 h17_in hyT (by decide) (by decide) (by decide)]
  · simpa using card_le_sIndepNumber_of_isSIndepSet
      (isSIndep_disjoint_check_err2 g18Graph {0, 7, 11, 16, 3} fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide)

private def g18DomN : Fin 5 → Finset (Fin 18)
  | 0 => {5, 0, 1} | 1 => {6, 7, 8} | 2 => {10, 11, 12}
  | 3 => {15, 16, 17} | 4 => {2, 13, 14, 3, 4}

private def g18DomCtr : Fin 5 → Fin 18 | 0 => 0 | 1 => 7 | 2 => 11 | 3 => 16 | 4 => 3

private lemma g18_dom_contra {D : Finset (Fin 18)}
    (hD : g18Graph.IsDominatingSet (D : Set (Fin 18))) (h5 : D.card ≤ 5) : False := by
  have hN_hit (i : Fin 5) : (D ∩ g18DomN i).Nonempty := by
    by_cases hci : g18DomCtr i ∈ D
    · exact ⟨g18DomCtr i, Finset.mem_inter.mpr ⟨hci, by fin_cases i <;> decide⟩⟩
    · obtain ⟨d, hdD, hadj⟩ := hD (g18DomCtr i) hci
      refine ⟨d, Finset.mem_inter.mpr ⟨hdD, ?_⟩⟩
      fin_cases i <;> revert hadj <;> fin_cases d <;> decide
  have hN_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (g18DomN i) (g18DomN j) := by decide
  have hN_eq1 (i : Fin 5) : (D ∩ g18DomN i).card = 1 := by
    by_contra hne
    have h2 : 2 ≤ (D ∩ g18DomN i).card := by have := Finset.card_pos.mpr (hN_hit i); omega
    have hsum_ge6 : 6 ≤ ∑ j : Fin 5, (D ∩ g18DomN j).card := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (D ∩ g18DomN j).card) (Finset.mem_univ i)]
      have hrest : 4 ≤ ∑ j ∈ Finset.univ.erase i, (D ∩ g18DomN j).card := by
        simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) ↦
          Nat.succ_le_of_lt (Finset.card_pos.mpr (hN_hit j))
      omega
    have hsum : ∑ j : Fin 5, (D ∩ g18DomN j).card ≤ D.card := by
      rw [← Finset.card_biUnion (fun a _ b _ hab ↦ (hN_disj a b hab).mono
        Finset.inter_subset_right Finset.inter_subset_right)]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)
    omega
  choose d hd using fun i ↦ Finset.card_eq_one.mp (hN_eq1 i)
  have hd_mem (i : Fin 5) : d i ∈ D ∧ d i ∈ g18DomN i :=
    Finset.mem_inter.mp (hd i ▸ Finset.mem_singleton_self (d i))
  have hd_inj : Function.Injective d := fun i j hij ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (Finset.disjoint_coe.mpr (hN_disj i j hne))
      (hd_mem i).2 (hij ▸ (hd_mem j).2)
  have hDeq : Finset.univ.image d = D := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun i _ ↦ (hd_mem i).1)
    (by rw [Finset.card_image_of_injective _ hd_inj, Finset.card_fin]; exact h5)
  have hit_cl (u : Fin 18) : ∃ i : Fin 5, d i ∈ g18DomN i ∧ (d i = u ∨ g18Graph.Adj u (d i)) := by
    have hdom_u : ∃ x ∈ D, x = u ∨ g18Graph.Adj u x := by
      by_cases hu : u ∈ D
      · exact ⟨u, hu, Or.inl rfl⟩
      · obtain ⟨d', hd', hadj⟩ := hD u hu; exact ⟨d', hd', Or.inr hadj⟩
    obtain ⟨x, hxD, hx⟩ := hdom_u; rw [← hDeq, Finset.mem_image] at hxD
    obtain ⟨i, _, rfl⟩ := hxD; exact ⟨i, (hd_mem i).2, hx⟩
  have h9 : d 1 = 8 ∨ d 4 = 2 := by
    obtain ⟨i, hiN, hi⟩ := hit_cl 9
    rcases (by decide : ∀ i : Fin 5, ∀ x ∈ g18DomN i,
        (x = 9 ∨ g18Graph.Adj 9 x) → (i = 1 ∧ x = 8) ∨ (i = 4 ∧ x = 2)) i (d i) hiN hi with
      ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> [exact Or.inl hx; exact Or.inr hx]
  rcases h9 with hd1 | hd4
  · have hd0 : d 0 = 1 := by
      obtain ⟨i, hiN, hi⟩ := hit_cl 6
      rcases (by decide : ∀ i : Fin 5, ∀ x ∈ g18DomN i,
          (x = 6 ∨ g18Graph.Adj 6 x) → (i = 0 ∧ x = 1) ∨ (i = 1 ∧ (x = 6 ∨ x = 7)))
          i (d i) hiN hi with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      exacts [hx, absurd (hd1 ▸ hx) (by decide)]
    have hd4' : d 4 = 4 := by
      obtain ⟨i, hiN, hi⟩ := hit_cl 5
      rcases (by decide : ∀ i : Fin 5, ∀ x ∈ g18DomN i,
          (x = 5 ∨ g18Graph.Adj 5 x) → (i = 4 ∧ x = 4) ∨ (i = 0 ∧ (x = 5 ∨ x = 0)))
          i (d i) hiN hi with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      exacts [hx, absurd (hd0 ▸ hx) (by decide)]
    have hd2 : d 2 = 12 := by
      obtain ⟨i, hiN, hi⟩ := hit_cl 13
      rcases (by decide : ∀ i : Fin 5, ∀ x ∈ g18DomN i, (x = 13 ∨ g18Graph.Adj 13 x) →
          (i = 2 ∧ x = 12) ∨ (i = 4 ∧ (x = 13 ∨ x = 3))) i (d i) hiN hi with
        ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      exacts [hx, absurd (hd4' ▸ hx) (by decide)]
    obtain ⟨i, hiN, hi⟩ := hit_cl 10
    rcases (by decide : ∀ i : Fin 5, ∀ x ∈ g18DomN i, (x = 10 ∨ g18Graph.Adj 10 x) →
        (i = 4 ∧ x = 2) ∨ (i = 2 ∧ (x = 10 ∨ x = 11))) i (d i) hiN hi with
      ⟨rfl, hx⟩ | ⟨rfl, hx⟩
    exacts [absurd (hd4' ▸ hx) (by decide), absurd (hd2 ▸ hx) (by decide)]
  · have hd3 : d 3 = 15 := by
      obtain ⟨i, hiN, hi⟩ := hit_cl 14
      rcases (by decide : ∀ i : Fin 5, ∀ x ∈ g18DomN i, (x = 14 ∨ g18Graph.Adj 14 x) →
          (i = 3 ∧ x = 15) ∨ (i = 4 ∧ (x = 14 ∨ x = 3))) i (d i) hiN hi with
        ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      exacts [hx, absurd (hd4 ▸ hx) (by decide)]
    obtain ⟨i, hiN, hi⟩ := hit_cl 17
    rcases (by decide : ∀ i : Fin 5, ∀ x ∈ g18DomN i, (x = 17 ∨ g18Graph.Adj 17 x) →
        (i = 4 ∧ x = 4) ∨ (i = 3 ∧ (x = 16 ∨ x = 17))) i (d i) hiN hi with
      ⟨rfl, hx⟩ | ⟨rfl, hx⟩
    exacts [absurd (hd4 ▸ hx) (by decide), absurd (hd3 ▸ hx) (by decide)]

/-- The domination number of `g18Graph` is `6`. -/
theorem dominationNumber_g18Graph : g18Graph.dominationNumber = 6 := by
  refine le_antisymm ?_ ?_
  · have hdom : ∀ u : Fin 18, u ∈ ({0, 7, 12, 2, 4, 15} : Finset (Fin 18)) ∨
        ∃ v ∈ ({0, 7, 12, 2, 4, 15} : Finset (Fin 18)), g18Graph.Adj u v := by decide
    simpa using g18Graph.dominationNumber_le_of_isDominatingSet
      (fun u hu ↦ (hdom u).resolve_left hu)
  · by_contra! hlt
    obtain ⟨D, hD, hcard⟩ := g18Graph.exists_isDominatingSet_card_eq_dominationNumber
    exact g18_dom_contra hD (by omega)

/-- The induced star covering number of `g18Graph` is `6`. -/
theorem inducedStarCoverNumber_g18Graph : inducedStarCoverNumber g18Graph = 6 :=
  (inducedStarCoverNumber_eq_dominationNumber_of_cliqueFree_three cliqueFree_three_g18Graph).trans
    dominationNumber_g18Graph

/-- `g18Graph` is not star-perfect (refuting Theorem `\ref{sperfect}` of `arXiv:2305.03540v1`). -/
theorem not_isStarPerfect_g18Graph : ¬ IsStarPerfect g18Graph := fun h ↦ by
  have huniv := h Finset.univ
  have hiso : g18Graph.induce (Finset.univ : Finset (Fin 18)) ≃g g18Graph := by
    rw [Finset.coe_univ]; exact g18Graph.induceUnivIso
  rw [iso_inducedStarCoverNumber_eq hiso, iso_sIndepNumber_eq hiso,
    inducedStarCoverNumber_g18Graph, sIndepNumber_g18Graph] at huniv; omega

/-- `g18Graph` is not $S$-perfect (refuting the Section 3 Conjecture of `arXiv:2305.03540v1`). -/
theorem not_isSPerfect_g18Graph : ¬ IsSPerfect g18Graph := fun h ↦ by
  have heq := h.dominationNumber_eq_sIndepNumber
  rw [dominationNumber_g18Graph, sIndepNumber_g18Graph] at heq; omega

end Erratum2

end Papers.arxiv_2305_03540
