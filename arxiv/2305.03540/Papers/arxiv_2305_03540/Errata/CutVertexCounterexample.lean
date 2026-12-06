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

public import Papers.arxiv_2305_03540.BalancedNeighborhood
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Erratum 3 Counterexample: Minimal $S$-Imperfect Graph with Cut Vertices

Formal counterexample `g12Graph` on `Fin 12` for Erratum 3 (Lemma `\ref{l3}`: minimal
$S$-imperfect implies block) in Ravindra, Ghosh, and Abraham,
*Odd sun-free Triangulated Graphs are $S$-perfect* (`arXiv:2305.03540v1`).

## Main declarations

- `g12Nbrs`, `g12Graph`, `isCutVertex_g12Graph_zero`, `not_isBlock_univ_g12Graph`,
  `sIndepNumber_g12Graph`, `dominationNumber_g12Graph`, `isMinimalSImperfect_g12Graph`.

## Source correspondence

`main.tex` (`arXiv:2305.03540v1`), lines 154–156.

## Formalization Notes

Formal counterexample for Erratum 3 of `arXiv:2305.03540v1`.
-/

@[expose] public section

namespace Papers.arxiv_2305_03540

open SimpleGraph

section Erratum3

private lemma isSIndep_disjoint_check_err3 {V : Type*} (G : SimpleGraph V) (T : Finset V)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ z : V, ¬ ((z = x ∨ G.Adj x z) ∧ (z = y ∨ G.Adj y z))) :
    IsSIndepSet G (T : Set V) := fun _ hx _ hy hne ↦ Set.disjoint_left.mpr fun z hzx hzy ↦
  h _ hx _ hy hne z ⟨(G.mem_closedNeighborSet _ _).mp hzx, (G.mem_closedNeighborSet _ _).mp hzy⟩

private lemma not_both_cl_at_err3 {V : Type*} {G : SimpleGraph V} {T : Finset V}
    (hT : IsSIndepSet G (T : Set V)) (z : V) {a b : V} (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b)
    (hza : z = a ∨ G.Adj a z) (hzb : z = b ∨ G.Adj b z) : False :=
  Set.disjoint_left.mp (hT ha hb hne) ((G.mem_closedNeighborSet _ _).mp hza)
    ((G.mem_closedNeighborSet _ _).mp hzb)

/-- Adjacency list of `g12Graph` on `Fin 12`. -/
def g12Nbrs (u : Fin 12) : List (Fin 12) :=
  match u.val with
  | 0 => [5, 1, 6] | 1 => [0, 2] | 2 => [1, 3, 8] | 3 => [2, 4]
  | 4 => [3, 5, 10] | 5 => [4, 0] | 6 => [0, 7] | 7 => [6]
  | 8 => [2, 9] | 9 => [8] | 10 => [4, 11] | 11 => [10] | _ => []

/-- `12`-vertex minimal $S$-imperfect graph (`C_6` on `0..5` with pendant `P_2`s `0-6-7`,
`2-8-9`, `4-10-11`) containing cut vertices `0, 2, 4`, refuting Lemma `\ref{l3}`. -/
def g12Graph : SimpleGraph (Fin 12) where
  Adj u v := v ∈ g12Nbrs u
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `g12Graph`. -/
instance instDecidableRelG12GraphAdj : DecidableRel g12Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (v ∈ g12Nbrs u))

lemma g12Graph_def :
    g12Graph = ⟨fun u v ↦ v ∈ g12Nbrs u, g12Graph.symm, g12Graph.loopless⟩ := rfl

@[simp, grind =] lemma g12Graph_adj (u v : Fin 12) : g12Graph.Adj u v ↔ v ∈ g12Nbrs u := Iff.rfl

/-- Vertex `0` is a cut vertex of `g12Graph`. -/
theorem isCutVertex_g12Graph_zero : g12Graph.IsCutVertex 0 := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨6, 1, by decide, by decide, (show g12Graph.Adj 6 0 by decide).reachable.trans
    (show g12Graph.Adj 0 1 by decide).reachable, fun p ↦ ?_⟩
  have aux : ∀ {x y : Fin 12} (q : g12Graph.Walk x y),
      (x = 6 ∨ x = 7) → (y ≠ 6 ∧ y ≠ 7) → (0 : Fin 12) ∈ q.support := fun q ↦ by
    induction q with
    | nil => intro hx hy; rcases hx with rfl | rfl <;> simp at hy
    | @cons a b c hadj q ih =>
      intro ha hc
      have hb : b = 0 ∨ b = 6 ∨ b = 7 := by
        rcases ha with rfl | rfl
        · exact by revert hadj; fin_cases b <;> decide
        · exact Or.inr (Or.inl (by revert hadj; fin_cases b <;> decide))
      rcases hb with rfl | hb'
      exacts [List.mem_cons_of_mem _ q.start_mem_support, List.mem_cons_of_mem _ (ih hb' hc)]
  exact aux p (Or.inl rfl) (by decide)

/-- `g12Graph` does not form a single block (`¬ g12Graph.IsBlock Set.univ`). -/
theorem not_isBlock_univ_g12Graph : ¬ g12Graph.IsBlock Set.univ := fun hB ↦ by
  have hcut : g12Graph.induce (Set.univ : Set (Fin 12)) |>.IsCutVertex ⟨0, Set.mem_univ 0⟩ := by
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    obtain ⟨u, w, hu, hw, ⟨p⟩, hp⟩ :=
      isCutVertex_iff_exists_forall_walk_mem_support.mp isCutVertex_g12Graph_zero
    refine ⟨⟨u, Set.mem_univ u⟩, ⟨w, Set.mem_univ w⟩, fun h ↦ hu (congrArg Subtype.val h),
      fun h ↦ hw (congrArg Subtype.val h), ⟨p.map (g12Graph.induceUnivIso.symm.toHom)⟩, fun q ↦ ?_⟩
    have h0 := (Walk.support_map g12Graph.induceUnivIso.toHom q) ▸
      hp (q.map (g12Graph.induceUnivIso.toHom))
    obtain ⟨z, hz, hz0⟩ := List.mem_map.mp h0
    exact (Subtype.ext hz0 : z = ⟨0, Set.mem_univ 0⟩) ▸ hz
  exact hB.not_isCutVertex ⟨0, Set.mem_univ 0⟩ hcut

private def g12IndepB : Fin 4 → Finset (Fin 12)
  | 0 => {0, 6, 7} | 1 => {2, 8, 9} | 2 => {4, 10, 11} | 3 => {1, 3, 5}

/-- The $S$-independence number of `g12Graph` is `4`. -/
theorem sIndepNumber_g12Graph : sIndepNumber g12Graph = 4 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hT, hcard⟩ := exists_isSIndepSet_card_eq_sIndepNumber g12Graph; rw [← hcard]
    have hcov : ∀ x : Fin 12, ∃ i : Fin 4, x ∈ g12IndepB i := by decide
    have hB_comm (i : Fin 4) : ∀ a ∈ g12IndepB i, ∀ b ∈ g12IndepB i,
        ∃ z : Fin 12, (z = a ∨ g12Graph.Adj a z) ∧ (z = b ∨ g12Graph.Adj b z) := by
      fin_cases i <;> decide
    have hle1 (i : Fin 4) : (T ∩ g12IndepB i).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
      by_contra hne; rw [Finset.mem_inter] at hx hy
      obtain ⟨z, hzx, hzy⟩ := hB_comm i x hx.2 y hy.2
      exact not_both_cl_at_err3 hT z hx.1 hy.1 hne hzx hzy
    calc T.card ≤ (Finset.univ.biUnion fun i : Fin 4 ↦ T ∩ g12IndepB i).card :=
          Finset.card_le_card fun x hx ↦ let ⟨i, hi⟩ := hcov x
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hx, hi⟩⟩
      _ ≤ ∑ i : Fin 4, (T ∩ g12IndepB i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 4, 1 := Finset.sum_le_sum fun i _ ↦ hle1 i
      _ = 4 := by simp
  · simpa using card_le_sIndepNumber_of_isSIndepSet
      (isSIndep_disjoint_check_err3 g12Graph {1, 7, 9, 11} (by decide))

private def g12DomB : Fin 4 → Finset (Fin 12)
  | 0 => {6, 7} | 1 => {8, 9} | 2 => {10, 11} | 3 => {0, 1, 2, 3, 4, 5}

/-- The domination number of `g12Graph` is `5`. -/
theorem dominationNumber_g12Graph : g12Graph.dominationNumber = 5 := by
  refine le_antisymm ?_ ?_
  · have hdom : ∀ u : Fin 12, u ∈ ({7, 9, 11, 0, 3} : Finset (Fin 12)) ∨
        ∃ v ∈ ({7, 9, 11, 0, 3} : Finset (Fin 12)), g12Graph.Adj u v := by decide
    simpa using g12Graph.dominationNumber_le_of_isDominatingSet
      (fun u hu ↦ (hdom u).resolve_left hu)
  · obtain ⟨D, hD, hcard⟩ := g12Graph.exists_isDominatingSet_card_eq_dominationNumber; rw [← hcard]
    have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (g12DomB i) (g12DomB j) := by decide
    have dom_hit (u : Fin 12) : ∃ d ∈ D, d = u ∨ g12Graph.Adj u d := by
      by_cases hu : u ∈ D
      · exact ⟨u, hu, Or.inl rfl⟩
      · let ⟨d, hdD, hadj⟩ := hD u hu; exact ⟨d, hdD, Or.inr hadj⟩
    have hit_pair (i : Fin 4) (u : Fin 12)
        (hN : ∀ d : Fin 12, (d = u ∨ g12Graph.Adj u d) → d ∈ g12DomB i) :
        1 ≤ (D ∩ g12DomB i).card :=
      let ⟨d, hdD, hd⟩ := dom_hit u; Finset.card_pos.mpr ⟨d, Finset.mem_inter.mpr ⟨hdD, hN d hd⟩⟩
    have h0 := hit_pair 0 7 (by decide); have h1 := hit_pair 1 9 (by decide)
    have h2 := hit_pair 2 11 (by decide)
    have h3 : 2 ≤ (D ∩ g12DomB 3).card := by
      by_contra! hlt; have hit1 := hit_pair 3 1 (by decide)
      obtain ⟨d₀, hd₀⟩ := Finset.card_eq_one.mp (by omega : (D ∩ g12DomB 3).card = 1)
      have hd₀_B : d₀ ∈ g12DomB 3 := (Finset.mem_inter.mp (hd₀ ▸ Finset.mem_singleton_self d₀)).2
      refine (by decide : ∀ d ∈ g12DomB 3,
          ¬ ∀ u ∈ ({1, 3, 5} : Finset (Fin 12)), d = u ∨ g12Graph.Adj u d) d₀ hd₀_B fun u hu ↦ ?_
      obtain ⟨d, hdD, hd⟩ := dom_hit u
      have hdB : d ∈ g12DomB 3 := (by decide : ∀ u ∈ ({1, 3, 5} : Finset (Fin 12)),
        ∀ d : Fin 12, (d = u ∨ g12Graph.Adj u d) → d ∈ g12DomB 3) u hu d hd
      exact (Finset.mem_singleton.mp (hd₀ ▸ Finset.mem_inter.mpr ⟨hdD, hdB⟩)) ▸ hd
    have hsum_le : ∑ i : Fin 4, (D ∩ g12DomB i).card ≤ D.card := by
      rw [← Finset.card_biUnion (fun a _ b _ hab ↦ (hdisj a b hab).mono
        Finset.inter_subset_right Finset.inter_subset_right)]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)
    have h5 : 5 ≤ ∑ i : Fin 4, (D ∩ g12DomB i).card := by rw [Fin.sum_univ_four]; omega
    omega

private def g12RotFin (u : Fin 12) : Fin 12 :=
  match u.val with
  | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 0 | 5 => 1
  | 6 => 8 | 7 => 9 | 8 => 10 | 9 => 11 | 10 => 6 | 11 => 7 | _ => 0

private def g12RotIso : g12Graph ≃g g12Graph where
  toFun := g12RotFin; invFun := g12RotFin ∘ g12RotFin
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {u v} := by fin_cases u <;> fin_cases v <;> decide

private lemma g12_induce_iso_congr (e : g12Graph ≃g g12Graph) (S : Finset (Fin 12)) :
    (g12Graph.induce (S : Set (Fin 12))).dominationNumber =
      sIndepNumber (g12Graph.induce (S : Set (Fin 12))) ↔
    (g12Graph.induce ((S.image e : Finset (Fin 12)) : Set (Fin 12))).dominationNumber =
      sIndepNumber (g12Graph.induce ((S.image e : Finset (Fin 12)) : Set (Fin 12))) := by
  have hiso : g12Graph.induce (S : Set (Fin 12)) ≃g
      g12Graph.induce ((S.image e : Finset (Fin 12)) : Set (Fin 12)) :=
    e.induce (by rw [Finset.coe_image]; exact Set.InjOn.bijOn_image e.injective.injOn)
  rw [hiso.dominationNumber_eq, iso_sIndepNumber_eq hiso]

private lemma g12_mem_image_iff (e : g12Graph ≃g g12Graph) (S : Finset (Fin 12)) (a : Fin 12) :
    a ∈ S.image e ↔ e.symm a ∈ S :=
  ⟨fun h ↦ by obtain ⟨_, hy, rfl⟩ := Finset.mem_image.mp h; simpa using hy,
   fun h ↦ Finset.mem_image.mpr ⟨e.symm a, h, e.apply_symm_apply a⟩⟩

private def g12Height0 (u : Fin 12) : ℕ :=
  match u.val with
  | 6 => 0 | 7 => 1 | 1 => 10 | 2 => 11 | 8 => 12 | 9 => 13
  | 3 => 12 | 4 => 13 | 10 => 14 | 11 => 15 | 5 => 14 | 0 => 20 | _ => 0

private def g12Height1 (u : Fin 12) : ℕ :=
  match u.val with
  | 2 => 0 | 3 => 1 | 8 => 1 | 4 => 2 | 9 => 2 | 5 => 3
  | 10 => 3 | 0 => 4 | 11 => 4 | 6 => 5 | 7 => 6 | 1 => 20 | _ => 0

private lemma g12_height0_ok : ∀ v : Fin 12, ∀ u ∈ g12Nbrs v, ∀ w ∈ g12Nbrs v,
    v ≠ 0 → u ≠ 0 → w ≠ 0 → g12Height0 u ≤ g12Height0 v →
    g12Height0 w ≤ g12Height0 v → u = w := by decide

private lemma g12_height1_ok : ∀ v : Fin 12, ∀ u ∈ g12Nbrs v, ∀ w ∈ g12Nbrs v,
    v ≠ 1 → u ≠ 1 → w ≠ 1 → g12Height1 u ≤ g12Height1 v →
    g12Height1 w ≤ g12Height1 v → u = w := by decide

private lemma g12_solve_acyclic {S : Finset (Fin 12)} (c : Fin 12) (hc : c ∉ S) (hfn : Fin 12 → ℕ)
    (hstep : ∀ v : Fin 12, ∀ u ∈ g12Nbrs v, ∀ w ∈ g12Nbrs v, v ≠ c → u ≠ c → w ≠ c →
      hfn u ≤ hfn v → hfn w ≤ hfn v → u = w) :
    (g12Graph.induce (S : Set (Fin 12))).dominationNumber =
      sIndepNumber (g12Graph.induce (S : Set (Fin 12))) := by
  have hacyc : (g12Graph.induce (S : Set (Fin 12))).IsAcyclic :=
    isAcyclic_of_forall_adj_le_eq (fun v : ↥(S : Set (Fin 12)) ↦ hfn v.1)
      fun v u w hvu hvw hle1 hle2 ↦ Subtype.ext (hstep v.1 u.1 hvu w.1 hvw
        (fun h ↦ hc (h ▸ v.2)) (fun h ↦ hc (h ▸ u.2)) (fun h ↦ hc (h ▸ w.2)) hle1 hle2)
  exact (isSPerfect_of_isAcyclic hacyc).dominationNumber_eq_sIndepNumber

private lemma induce_eq_of_witness {V : Type*} {G : SimpleGraph V}
    {S T D : Finset V} (hTS : T ⊆ S) (hDS : D ⊆ S)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ z ∈ S, ¬ ((z = x ∨ G.Adj x z) ∧ (z = y ∨ G.Adj y z)))
    (hD : ∀ u ∈ S, u ∈ D ∨ ∃ d ∈ D, G.Adj u d) (hcard : D.card = T.card) :
    (G.induce (S : Set V)).dominationNumber = sIndepNumber (G.induce (S : Set V)) := by
  classical
  let T' : Finset ↥(S : Set V) := T.subtype (· ∈ S)
  let D' : Finset ↥(S : Set V) := D.subtype (· ∈ S)
  have hT'_card : T'.card = T.card := by
    rw [Finset.card_subtype]; congr 1; exact Finset.filter_true_of_mem hTS
  have hD'_card : D'.card = D.card := by
    rw [Finset.card_subtype]; congr 1; exact Finset.filter_true_of_mem hDS
  have hT'_ind : IsSIndepSet (G.induce (S : Set V)) (T' : Set _) := fun x hx y hy hne ↦ by
    dsimp only; rw [Set.disjoint_left]; intro z hzx hzy; rw [mem_closedNeighborSet] at hzx hzy
    exact hT x.1 (by simpa [T'] using hx) y.1 (by simpa [T'] using hy)
      (Subtype.coe_ne_coe.mpr hne) z.1 z.2
      ⟨hzx.imp (congrArg Subtype.val) id, hzy.imp (congrArg Subtype.val) id⟩
  have hD'_dom : (G.induce (S : Set V)).IsDominatingSet (D' : Set _) := fun u hu ↦
    (hD u.1 u.2).elim (fun h ↦ absurd (by simpa [D'] using h) hu)
      fun ⟨d, hdD, hadj⟩ ↦ ⟨⟨d, hDS hdD⟩, by simpa [D'] using hdD, hadj⟩
  exact dominationNumber_eq_sIndepNumber_of_le
    (((G.induce (S : Set V)).dominationNumber_le_of_isDominatingSet hD'_dom).trans
      (by rw [hD'_card, hcard, ← hT'_card]
          exact card_le_sIndepNumber_of_isSIndepSet hT'_ind))

private def g12ActiveSet6 (b6 b7 b8 b9 b10 b11 : Bool) : Finset (Fin 12) :=
  {0, 1, 2, 3, 4, 5} ∪ (if b6 then {6} else ∅) ∪ (if b7 then {7} else ∅) ∪
    (if b8 then {8} else ∅) ∪ (if b9 then {9} else ∅) ∪
    (if b10 then {10} else ∅) ∪ (if b11 then {11} else ∅)

private def g12CaseTD (b9 b11 b6 b8 b10 : Bool) : Finset (Fin 12) × Finset (Fin 12) :=
  if b9 && b11 then ({9, 11, 0, 3}, {0, 3, 8, 10})
  else if b9 then match b6, b10 with
    | true, true => ({9, 6, 10}, {8, 0, 4}) | true, false => ({9, 6, 4}, {8, 0, 4})
    | false, true => ({9, 0, 10}, {8, 0, 4}) | false, false => ({9, 1, 4}, {8, 0, 4})
  else if b11 then match b6, b8 with
    | true, true => ({11, 6, 8}, {10, 0, 2}) | true, false => ({11, 6, 2}, {10, 0, 2})
    | false, true => ({11, 0, 8}, {10, 0, 2}) | false, false => ({11, 5, 2}, {10, 0, 2})
  else match b6, b8, b10 with
    | true, true, true => ({6, 8, 10}, {0, 2, 4}) | true, true, false => ({6, 8, 4}, {0, 2, 4})
    | true, false, true => ({6, 2, 10}, {0, 2, 4}) | true, false, false => ({6, 3}, {0, 3})
    | false, true, true => ({0, 8, 10}, {0, 2, 4}) | false, true, false => ({5, 8}, {2, 5})
    | false, false, true => ({1, 10}, {1, 4}) | false, false, false => ({0, 3}, {0, 3})

private def g12Ex (b6 b7 b8 b9 b10 b11 : Bool) : Finset (Fin 12) :=
  (if !b6 && b7 then {7} else ∅) ∪ (if !b8 && b9 then {9} else ∅) ∪
    (if !b10 && b11 then {11} else ∅)

private def g12TD6 (b6 b7 b8 b9 b10 b11 : Bool) : Finset (Fin 12) × Finset (Fin 12) :=
  let td := g12CaseTD (b8 && b9) (b10 && b11) b6 b8 b10
  let ex := g12Ex b6 b7 b8 b9 b10 b11
  (td.1 ∪ ex, td.2 ∪ ex)

private lemma g12TD6_card : ∀ b6 b7 b8 b9 b10 b11 : Bool, !(b6 && b7) = true →
    (g12TD6 b6 b7 b8 b9 b10 b11).2.card = (g12TD6 b6 b7 b8 b9 b10 b11).1.card := by decide

private lemma g12TD6_sub : ∀ b6 b7 b8 b9 b10 b11 : Bool,
    (g12TD6 b6 b7 b8 b9 b10 b11).1 ⊆ g12ActiveSet6 b6 b7 b8 b9 b10 b11 ∧
      (g12TD6 b6 b7 b8 b9 b10 b11).2 ⊆ g12ActiveSet6 b6 b7 b8 b9 b10 b11 := by decide

private lemma g12TD6_dom (b6 b7 b8 b9 b10 b11 : Bool) : !(b6 && b7) = true →
    ∀ u ∈ g12ActiveSet6 b6 b7 b8 b9 b10 b11, u ∈ (g12TD6 b6 b7 b8 b9 b10 b11).2 ∨
      ∃ d ∈ (g12TD6 b6 b7 b8 b9 b10 b11).2, g12Graph.Adj u d := by
  revert b8 b9 b10 b11; cases b6 <;> cases b7 <;> decide

private lemma g12Ex_iso (b6 b7 b8 b9 b10 b11 : Bool) : !(b6 && b7) = true →
    ∀ x ∈ g12Ex b6 b7 b8 b9 b10 b11, ∀ z ∈ g12ActiveSet6 b6 b7 b8 b9 b10 b11,
      (z = x ∨ g12Graph.Adj x z) → z = x := by
  revert b10 b11; cases b6 <;> cases b7 <;> cases b8 <;> cases b9 <;> decide

private lemma g12CaseTD_indep (b9 b11 b6 b8 b10 : Bool) :
    IsSIndepSet g12Graph ((g12CaseTD b9 b11 b6 b8 b10).1 : Set (Fin 12)) := by
  cases b9 <;> cases b11 <;> cases b6 <;> cases b8 <;> cases b10 <;>
    exact isSIndep_disjoint_check_err3 g12Graph _ (by decide)

private lemma g12_induce_dom_of_core_six_seven {S : Finset (Fin 12)}
    (hcore : ∀ c ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)), c ∈ S)
    (h67 : (6 : Fin 12) ∉ S ∨ (7 : Fin 12) ∉ S) :
    (g12Graph.induce (S : Set (Fin 12))).dominationNumber =
      sIndepNumber (g12Graph.induce (S : Set (Fin 12))) := by
  classical
  let b6 := decide ((6 : Fin 12) ∈ S); let b7 := decide ((7 : Fin 12) ∈ S)
  let b8 := decide ((8 : Fin 12) ∈ S); let b9 := decide ((9 : Fin 12) ∈ S)
  let b10 := decide ((10 : Fin 12) ∈ S); let b11 := decide ((11 : Fin 12) ∈ S)
  have hb67 : !(b6 && b7) = true := by rcases h67 with h | h <;> simp [b6, b7, h]
  have hEq : g12ActiveSet6 b6 b7 b8 b9 b10 b11 = S := by
    have hite (b : Bool) (a u : Fin 12) :
        u ∈ (if b then ({a} : Finset (Fin 12)) else ∅) ↔ u = a ∧ b = true := by cases b <;> simp
    ext u; simp only [g12ActiveSet6, Finset.mem_union, hite, or_assoc]
    fin_cases u <;> simp [b6, b7, b8, b9, b10, b11, hcore 0 (by decide), hcore 1 (by decide),
      hcore 2 (by decide), hcore 3 (by decide), hcore 4 (by decide), hcore 5 (by decide)]
  obtain ⟨h1, h2⟩ := g12TD6_sub b6 b7 b8 b9 b10 b11
  have hT : ∀ x ∈ (g12TD6 b6 b7 b8 b9 b10 b11).1, ∀ y ∈ (g12TD6 b6 b7 b8 b9 b10 b11).1,
      x ≠ y → ∀ z ∈ S, ¬ ((z = x ∨ g12Graph.Adj x z) ∧ (z = y ∨ g12Graph.Adj y z)) := by
    intro x hx y hy hne z hzS ⟨hzx, hzy⟩
    by_cases hx_ex : x ∈ g12Ex b6 b7 b8 b9 b10 b11
    · have hzx' := g12Ex_iso b6 b7 b8 b9 b10 b11 hb67 x hx_ex z (hEq ▸ hzS) hzx
      exact hne (g12Ex_iso b6 b7 b8 b9 b10 b11 hb67 x hx_ex y (h1 hy)
        ((hzx' ▸ hzy).imp Eq.symm Adj.symm)).symm
    · by_cases hy_ex : y ∈ g12Ex b6 b7 b8 b9 b10 b11
      · have hzy' := g12Ex_iso b6 b7 b8 b9 b10 b11 hb67 y hy_ex z (hEq ▸ hzS) hzy
        exact hne (g12Ex_iso b6 b7 b8 b9 b10 b11 hb67 y hy_ex x (h1 hx)
          ((hzy' ▸ hzx).imp Eq.symm Adj.symm))
      · exact not_both_cl_at_err3 (g12CaseTD_indep (b8 && b9) (b10 && b11) b6 b8 b10) z
          ((Finset.mem_union.mp hx).resolve_right hx_ex)
          ((Finset.mem_union.mp hy).resolve_right hy_ex) hne hzx hzy
  exact induce_eq_of_witness (hEq ▸ h1) (hEq ▸ h2) hT
    (fun u hu ↦ g12TD6_dom b6 b7 b8 b9 b10 b11 hb67 u (hEq ▸ hu))
    (g12TD6_card b6 b7 b8 b9 b10 b11 hb67)

private lemma g12_induce_dom_eq_sIndep_of_ne_univ (S : Finset (Fin 12)) (hS : S ≠ Finset.univ) :
    (g12Graph.induce (S : Set (Fin 12))).dominationNumber =
      sIndepNumber (g12Graph.induce (S : Set (Fin 12))) := by
  by_cases hcore : ∀ c ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)), c ∈ S
  · obtain ⟨x, hx⟩ : ∃ x : Fin 12, x ∉ S := by
      by_contra! hall; exact hS (Finset.eq_univ_iff_forall.mpr hall)
    have core_rot (e : g12Graph ≃g g12Graph)
        (he : ∀ c ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)),
          e.symm c ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12))) :
        ∀ c ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)), c ∈ S.image e := fun c hc ↦
      (g12_mem_image_iff e S c).mpr (hcore _ (he c hc))
    have hc_rot : ∀ c ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)),
        g12RotIso.symm c ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)) := by decide
    have hc_rot' : ∀ c ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)),
        g12RotIso c ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)) := by decide
    fin_cases x <;> first | exact absurd (hcore _ (by decide)) hx |
      exact g12_induce_dom_of_core_six_seven hcore (Or.inl hx) |
      exact g12_induce_dom_of_core_six_seven hcore (Or.inr hx) |
      exact (g12_induce_iso_congr g12RotIso.symm S).mpr (g12_induce_dom_of_core_six_seven
        (core_rot g12RotIso.symm hc_rot') (Or.inl fun h ↦ hx ((g12_mem_image_iff _ _ _).mp h))) |
      exact (g12_induce_iso_congr g12RotIso.symm S).mpr (g12_induce_dom_of_core_six_seven
        (core_rot g12RotIso.symm hc_rot') (Or.inr fun h ↦ hx ((g12_mem_image_iff _ _ _).mp h))) |
      exact (g12_induce_iso_congr g12RotIso S).mpr (g12_induce_dom_of_core_six_seven
        (core_rot g12RotIso hc_rot) (Or.inl fun h ↦ hx ((g12_mem_image_iff _ _ _).mp h))) |
      exact (g12_induce_iso_congr g12RotIso S).mpr (g12_induce_dom_of_core_six_seven
        (core_rot g12RotIso hc_rot) (Or.inr fun h ↦ hx ((g12_mem_image_iff _ _ _).mp h)))
  · push Not at hcore; obtain ⟨c, hc_mem, hc_not⟩ := hcore
    fin_cases c <;> simp at hc_mem
    · exact g12_solve_acyclic 0 hc_not g12Height0 g12_height0_ok
    · exact g12_solve_acyclic 1 hc_not g12Height1 g12_height1_ok
    · exact (g12_induce_iso_congr g12RotIso.symm S).mpr (g12_solve_acyclic 0
        (fun h ↦ hc_not ((g12_mem_image_iff _ _ _).mp h)) g12Height0 g12_height0_ok)
    · exact (g12_induce_iso_congr g12RotIso.symm S).mpr (g12_solve_acyclic 1
        (fun h ↦ hc_not ((g12_mem_image_iff _ _ _).mp h)) g12Height1 g12_height1_ok)
    · exact (g12_induce_iso_congr g12RotIso S).mpr (g12_solve_acyclic 0
        (fun h ↦ hc_not ((g12_mem_image_iff _ _ _).mp h)) g12Height0 g12_height0_ok)
    · exact (g12_induce_iso_congr g12RotIso S).mpr (g12_solve_acyclic 1
        (fun h ↦ hc_not ((g12_mem_image_iff _ _ _).mp h)) g12Height1 g12_height1_ok)

/-- `g12Graph` is minimal $S$-imperfect while possessing cut vertices (refuting Lemma `\ref{l3}`
of `arXiv:2305.03540v1`). -/
theorem isMinimalSImperfect_g12Graph : IsMinimalSImperfect g12Graph := by
  refine ⟨by rw [dominationNumber_g12Graph, sIndepNumber_g12Graph]; decide, fun v T ↦ ?_⟩
  let S : Finset (Fin 12) := T.image Subtype.val
  have hv_not : v ∉ S := fun hv ↦ let ⟨w, _, hw⟩ := Finset.mem_image.mp hv; w.2 hw
  let hiso : (g12Graph.deleteVertex v).induce (T : Set _) ≃g g12Graph.induce (S : Set (Fin 12)) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_image_of_mem _ x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, fun hv' ↦ hv_not (hv' ▸ y.2)⟩, by
        obtain ⟨z, hzT, hzy⟩ := Finset.mem_image.mp y.2
        exact (Subtype.ext hzy : z = ⟨y.1, fun hv' ↦ hv_not (hv' ▸ y.2)⟩) ▸ hzT⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := by simp [deleteVertex_adj] }
  rw [hiso.dominationNumber_eq, iso_sIndepNumber_eq hiso]
  exact g12_induce_dom_eq_sIndep_of_ne_univ S (fun heq ↦ hv_not (heq ▸ Finset.mem_univ v))

end Erratum3

end Papers.arxiv_2305_03540
