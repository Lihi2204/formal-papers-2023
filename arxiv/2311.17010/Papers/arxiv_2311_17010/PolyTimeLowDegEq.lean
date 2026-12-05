module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2311_17010.LowDegreeSolver
public import Papers.arxiv_2311_17010.PolyTimeLocalSolverEq
public import Papers.arxiv_2311_17010.PolyTimeLowDeg
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Exact Correspondence for Polynomial-Time Degree-`≤ 2` `4`-Obstruction Solver

Proves exact correspondence between `solveLowDegree4ObstructionTable` (`PolyTimeLowDeg.lean`) and
`solveLowDegree4Obstruction` (`LowDegreeSolver.lean`), yielding `lemma_degree12edgecover_polyTime`
(`Lemma~
ef{lem:degree12edgecover}`, `main.tex:243-246`).

## Main results

* `Papers.arxiv_2311_17010.solveLowDegree4ObstructionTable_spec`: exact feasibility, optimality,
  and cost correspondence of `solveLowDegree4ObstructionTable`.
* `Papers.arxiv_2311_17010.lemma_degree12edgecover_polyTime`: polynomial-time exact solver for
  `4`-obstruction covering when every chain component has cut degree at most `2`.
-/

public section

namespace Papers.arxiv_2311_17010

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Table-to-Graph Correspondence for Low-Degree Gadget Reduction -/

private lemma map_val_finRangeL (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun i _ _ => by simp

private lemma extLinksTable_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B) :
    let inst := tableObstructionInst adj links cost hd hno5
    extLinksTable adj links = (extLinksOrderedList inst).map fun p => (p.1.1, p.2.1) := by
  set inst := tableObstructionInst adj links cost hd hno5
  obtain ⟨hcomps_map, hcomps_verts, _, _⟩ := findChainDecompositionTable_eq adj
  simp only [extLinksTable_apply, extLinksOrderedList_eq]
  rw [← map_val_finRangeL adj.length, List.flatMap_map, List.map_flatMap]
  congr 1; funext u
  rw [List.filter_map, List.map_map, List.map_map]
  have hf : (List.finRange adj.length).filter ((fun v =>
        decide (u.1 < v) && tabLink adj links u.1 v &&
          (findChainDecompositionTable adj).1.all fun c =>
            let vs := tabCompVerts c
            !(vs.contains u.1 && vs.contains v)) ∘ Fin.val) =
      (List.finRange adj.length).filter (fun v => decide (u.1 < v.1 ∧
        s(u, v) ∈ extLinks inst)) := by
    refine List.filter_congr fun v _ => ?_
    rw [Function.comp_apply, Bool.eq_iff_iff]
    dsimp only [inst]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq,
      decide_eq_false_iff_not, extLinks_eq, Finset.mem_filter,
      mem_tableObstructionInst_links_iff adj links cost hd hno5]
    constructor
    · rintro ⟨⟨hlt, hlk⟩, hall⟩
      refine ⟨hlt, hlk, fun c hc hboth => ?_⟩
      rw [← hcomps_map] at hc
      obtain ⟨tc, htc, rfl⟩ := List.mem_map.mp hc
      have hvm := (hcomps_verts tc htc).2
      rcases hall tc htc with h1 | h2
      · exact h1 ((hvm u).mpr (hboth u (by simp)))
      · exact h2 ((hvm v).mpr (hboth v (by simp)))
    · rintro ⟨hlt, hlk, hall⟩
      refine ⟨⟨hlt, hlk⟩, fun tc htc => ?_⟩
      have hc : tabCompToChain adj.length tc ∈ (findChainDecompositionData inst.graph).1 :=
        hcomps_map ▸ List.mem_map_of_mem htc
      have hvm := (hcomps_verts tc htc).2
      by_cases hu : u.1 ∈ tabCompVerts tc
      · right; intro hv
        refine hall _ hc fun w hw => ?_
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact (hvm w).mp hu
        · exact (hvm w).mp hv
      · left; exact hu
  rw [hf]; rfl

private lemma compCornersTable_eq_list (adj : List (List Bool)) (tc : TabComp)
    (htc_mem : ∀ x : Fin adj.length,
      x.1 ∈ tabCompVerts tc ↔ x ∈ (tabCompToChain adj.length tc).verts) :
    compCornersTable adj tc =
      ((List.finRange adj.length).filter fun u =>
        decide (u ∈ corners (tableSimpleGraph adj) (tabCompToChain adj.length tc).verts)).map
        Fin.val := by
  simp only [compCornersTable_eq]
  rw [← map_val_finRangeL adj.length, List.filter_map]
  congr 1; refine List.filter_congr fun u _ => ?_
  rw [Function.comp_apply, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, List.contains_eq_mem, map_val_finRangeL,
    decide_eq_true_eq, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    mem_corners_iff, htc_mem u]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨v, hv, hvnot, hadj⟩
    have hvlt : v < adj.length := List.mem_range.mp hv
    exact ⟨⟨v, hvlt⟩, fun hm => hvnot ((htc_mem ⟨v, hvlt⟩).mpr hm),
      (cAdj_iff adj u ⟨v, hvlt⟩).mp hadj⟩
  · rintro ⟨v, hvnot, hadj⟩
    exact ⟨v.1, List.mem_range.mpr v.2, fun hm => hvnot ((htc_mem v).mp hm),
      (cAdj_iff adj u v).mpr hadj⟩

private lemma activeCornersListTable_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (tc : TabComp)
    (htc_mem : ∀ x : Fin adj.length,
      x.1 ∈ tabCompVerts tc ↔ x ∈ (tabCompToChain adj.length tc).verts) :
    let inst := tableObstructionInst adj links cost hd hno5
    activeCornersListTable adj links tc =
      (activeCornersList inst (tabCompToChain adj.length tc)).map Fin.val := by
  set inst := tableObstructionInst adj links cost hd hno5
  simp only [activeCornersListTable_apply, activeCornersList_eq]
  rw [compCornersTable_eq_list adj tc htc_mem, List.filter_map, List.filter_filter]
  congr 1; refine List.filter_congr fun u _ => ?_
  rw [extLinksTable_eq adj links cost hd hno5]
  rw [Function.comp_apply, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, List.any_eq_true,
    List.mem_map, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, activeCorners_eq,
      Finset.mem_filter]
  have hext_inc : (∃ e, (∃ p ∈ extLinksOrderedList inst, (p.1.1, p.2.1) = e) ∧
      (e.1 = u.1 ∨ e.2 = u.1)) ↔ ∃ e ∈ extLinks inst, u ∈ e := by
    constructor
    · rintro ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, hu⟩
      have hext := ((mem_extLinksOrderedList_iff inst a b).mp hab).2
      refine ⟨s(a, b), hext, ?_⟩
      rw [Sym2.mem_iff]; rcases hu with h1 | h2
      · exact Or.inl (Fin.ext h1.symm)
      · exact Or.inr (Fin.ext h2.symm)
    · rintro ⟨e, he, hue⟩
      have hadj := inst.links_subset_edges e (Finset.mem_filter.mp he).1
      revert he hue hadj
      refine Sym2.ind (fun a b he hue hadj => ?_) e
      have hne : a.1 ≠ b.1 := Fin.val_ne_of_ne (inst.graph.ne_of_adj hadj)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(a.1, b.1), ⟨(a, b), (mem_extLinksOrderedList_iff inst a b).mpr ⟨hlt, he⟩, rfl⟩, ?_⟩
        rcases Sym2.mem_iff.mp hue with rfl | rfl <;> simp
      · refine ⟨(b.1, a.1), ⟨(b, a), (mem_extLinksOrderedList_iff inst b a).mpr
            ⟨hgt, by rwa [Sym2.eq_swap]⟩, rfl⟩, ?_⟩
        rcases Sym2.mem_iff.mp hue with rfl | rfl <;> simp
  rw [hext_inc, and_comm]

private lemma isCaseBCompTable_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (tc : TabComp) (htc_lt : ∀ x ∈ tabCompVerts tc, x < adj.length)
    (htc_mem : ∀ x : Fin adj.length,
      x.1 ∈ tabCompVerts tc ↔ x ∈ (tabCompToChain adj.length tc).verts)
    (hc_val : (tabCompToChain adj.length tc).IsValid (tableSimpleGraph adj)) :
    isCaseBCompTable adj links cost tc =
      isCaseBComp (tableObstructionInst adj links cost hd hno5) (tabCompToChain adj.length tc) := by
  set inst := tableObstructionInst adj links cost hd hno5
  set c := tabCompToChain adj.length tc
  simp only [isCaseBCompTable_apply, isCaseBComp_eq]
  rw [activeCornersListTable_eq adj links cost hd hno5 tc htc_mem]
  cases hac : activeCornersList inst c with
  | nil => simp
  | cons c₁ tl =>
    cases tl with
    | nil => simp
    | cons c₂ tl2 =>
      cases tl2 with
      | cons _ _ => simp
      | nil =>
        simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
          Nat.reduceAdd, beq_self_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
        have h12 := optLocalCostTable_eq adj links cost hd hno5 tc htc_lt htc_mem hc_val {c₁, c₂}
          [c₁.1, c₂.1] (fun x => by simp [Fin.ext_iff])
        have h1 := optLocalCostTable_eq adj links cost hd hno5 tc htc_lt htc_mem hc_val {c₁}
          [c₁.1] (fun x => by simp [Fin.ext_iff])
        have h2 := optLocalCostTable_eq adj links cost hd hno5 tc htc_lt htc_mem hc_val {c₂}
          [c₂.1] (fun x => by simp [Fin.ext_iff])
        have h0 := optLocalCostTable_eq adj links cost hd hno5 tc htc_lt htc_mem hc_val ∅
          [] (fun x => by simp)
        rw [h12, h1, h2, h0]
        cases optLocalCost inst c {c₁, c₂} <;> cases optLocalCost inst c {c₁} <;>
          cases optLocalCost inst c {c₂} <;> cases optLocalCost inst c ∅ <;> rfl

private lemma find_map_eq {α β : Type*} (l : List α) (f : α → β) (p : α → Bool) (q : β → Bool)
    (hpq : ∀ x ∈ l, p x = q (f x)) :
    (l.find? p).map f = (l.map f).find? q := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.find?_cons, List.map_cons, hpq a List.mem_cons_self]
    cases q (f a)
    · exact ih fun x hx => hpq x (List.mem_cons_of_mem a hx)
    · rfl

private lemma lgMapVertTable_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (v : Fin adj.length) :
    lgMapVertTable adj links cost v.1 =
      (lgMapVert (tableObstructionInst adj links cost hd hno5) v).1 := by
  set inst := tableObstructionInst adj links cost hd hno5
  let v' : Fin inst.n := v
  obtain ⟨hcomps_map, hcomps_verts, _, _⟩ := findChainDecompositionTable_eq adj
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  change lgMapVertTable adj links cost v.1 = (lgMapVert inst v').1
  simp only [lgMapVertTable_apply, lgMapVert_eq]
  have hfind : ((findChainDecompositionTable adj).1.find? fun tc =>
      let ac := activeCornersListTable adj links tc
      isCaseBCompTable adj links cost tc && (ac.length == 2) && (v.1 == ac.getD 1 0)).map
        (tabCompToChain adj.length) =
      (findChainDecompositionData inst.graph).1.find? fun c =>
        isCaseBComp inst c &&
        match activeCornersList inst c with
        | [_, c₂] => decide (v' = c₂)
        | _ => false := by
    rw [← hcomps_map]
    refine find_map_eq _ (tabCompToChain adj.length) _ _ fun tc htc => ?_
    have hc_val : (tabCompToChain adj.length tc).IsValid inst.graph :=
      hspec.1 _ (hcomps_map ▸ List.mem_map_of_mem htc)
    rw [isCaseBCompTable_eq adj links cost hd hno5 tc (hcomps_verts tc htc).1
        (hcomps_verts tc htc).2 hc_val,
      activeCornersListTable_eq adj links cost hd hno5 tc (hcomps_verts tc htc).2]
    cases activeCornersList inst (tabCompToChain adj.length tc) with
    | nil => simp
    | cons c₁ tl =>
      cases tl with
      | nil => simp
      | cons c₂ tl2 =>
        cases tl2 with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
            Nat.reduceAdd, beq_self_eq_true, Bool.and_true, List.getD_cons_succ,
            List.getD_cons_zero]
          rfl
        | cons _ _ => simp
  cases hf : (findChainDecompositionTable adj).1.find? (fun tc =>
      let ac := activeCornersListTable adj links tc
      isCaseBCompTable adj links cost tc && (ac.length == 2) && (v.1 == ac.getD 1 0)) with
  | none =>
    rw [hf, Option.map_none] at hfind
    split
    · rename_i c heq
      have hc : none = some c := hfind.trans heq
      cases hc
    · rfl
  | some tc =>
    rw [hf, Option.map_some] at hfind
    have htc := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    split
    · rename_i c heq
      have hEq : tabCompToChain adj.length tc = c := Option.some.inj (hfind.trans heq)
      subst hEq
      simp only [Option.elim_some]
      dsimp only at hpred
      rw [activeCornersListTable_eq adj links cost hd hno5 tc (hcomps_verts tc htc).2] at hpred ⊢
      dsimp only [inst] at hpred ⊢
      cases hac : activeCornersList (tableObstructionInst adj links cost hd hno5)
          (tabCompToChain adj.length tc) with
      | nil => simp [hac] at hpred
      | cons c₁ tl =>
        cases tl with
        | nil => simp [hac] at hpred
        | cons c₂ tl2 =>
          cases tl2 with
          | nil => simp [lgOrig_eq]
          | cons _ _ => simp [hac] at hpred
    · rename_i heq
      have hc : some (tabCompToChain adj.length tc) = none := hfind.trans heq
      cases hc

private lemma lgVertShiftTable_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (v : Fin adj.length) :
    lgVertShiftTable adj links cost v.1 =
      lgVertShift (tableObstructionInst adj links cost hd hno5) v := by
  set inst := tableObstructionInst adj links cost hd hno5
  let v' : Fin inst.n := v
  obtain ⟨hcomps_map, hcomps_verts, _, _⟩ := findChainDecompositionTable_eq adj
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  change lgVertShiftTable adj links cost v.1 = lgVertShift inst v'
  simp only [lgVertShiftTable_apply, lgVertShift_eq]
  have hfind : ((findChainDecompositionTable adj).1.find? fun tc =>
      let ac := activeCornersListTable adj links tc
      isCaseBCompTable adj links cost tc && (ac.length == 2) &&
        (v.1 == ac.getD 0 0 || v.1 == ac.getD 1 0)).map (tabCompToChain adj.length) =
      (findChainDecompositionData inst.graph).1.find? fun c =>
        isCaseBComp inst c &&
        match activeCornersList inst c with
        | [c₁, c₂] => decide (v' = c₁ ∨ v' = c₂)
        | _ => false := by
    rw [← hcomps_map]
    refine find_map_eq _ (tabCompToChain adj.length) _ _ fun tc htc => ?_
    have hc_val : (tabCompToChain adj.length tc).IsValid inst.graph :=
      hspec.1 _ (hcomps_map ▸ List.mem_map_of_mem htc)
    rw [isCaseBCompTable_eq adj links cost hd hno5 tc (hcomps_verts tc htc).1
        (hcomps_verts tc htc).2 hc_val,
      activeCornersListTable_eq adj links cost hd hno5 tc (hcomps_verts tc htc).2]
    cases activeCornersList inst (tabCompToChain adj.length tc) with
    | nil => simp
    | cons c₁ tl =>
      cases tl with
      | nil => simp
      | cons c₂ tl2 =>
        cases tl2 with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
            Nat.reduceAdd, beq_self_eq_true, Bool.and_true, List.getD_cons_succ,
            List.getD_cons_zero]
          rfl
        | cons _ _ => simp
  cases hf : (findChainDecompositionTable adj).1.find? (fun tc =>
      let ac := activeCornersListTable adj links tc
      isCaseBCompTable adj links cost tc && (ac.length == 2) &&
        (v.1 == ac.getD 0 0 || v.1 == ac.getD 1 0)) with
  | none =>
    rw [hf, Option.map_none] at hfind
    split
    · rename_i c heq
      have hc : none = some c := hfind.trans heq
      cases hc
    · rfl
  | some tc =>
    rw [hf, Option.map_some] at hfind
    have htc := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    have hc_val : (tabCompToChain adj.length tc).IsValid inst.graph :=
      hspec.1 _ (hcomps_map ▸ List.mem_map_of_mem htc)
    split
    · rename_i c heq
      have hEq : tabCompToChain adj.length tc = c := Option.some.inj (hfind.trans heq)
      subst hEq
      simp only [Option.elim_some]
      dsimp only at hpred
      rw [activeCornersListTable_eq adj links cost hd hno5 tc (hcomps_verts tc htc).2] at hpred ⊢
      dsimp only [inst] at hpred ⊢
      cases hac : activeCornersList (tableObstructionInst adj links cost hd hno5)
          (tabCompToChain adj.length tc) with
      | nil => simp [hac] at hpred
      | cons c₁ tl =>
        cases tl with
        | nil => simp [hac] at hpred
        | cons c₂ tl2 =>
          cases tl2 with
          | cons _ _ => simp [hac] at hpred
          | nil =>
            simp only [List.map_cons, List.map_nil, List.getD_cons_zero,
              List.getD_cons_succ]
            have h12 := optLocalCostTable_eq adj links cost hd hno5 tc (hcomps_verts tc htc).1
              (hcomps_verts tc htc).2 hc_val {c₁, c₂} [c₁.1, c₂.1] (fun x => by simp [Fin.ext_iff])
            have h1 := optLocalCostTable_eq adj links cost hd hno5 tc (hcomps_verts tc htc).1
              (hcomps_verts tc htc).2 hc_val {c₁} [c₁.1] (fun x => by simp [Fin.ext_iff])
            have h2 := optLocalCostTable_eq adj links cost hd hno5 tc (hcomps_verts tc htc).1
              (hcomps_verts tc htc).2 hc_val {c₂} [c₂.1] (fun x => by simp [Fin.ext_iff])
            rw [h12, h1, h2]
            cases optLocalCost (tableObstructionInst adj links cost hd hno5)
                (tabCompToChain adj.length tc) {c₁, c₂} <;>
              cases optLocalCost (tableObstructionInst adj links cost hd hno5)
                (tabCompToChain adj.length tc) {c₁} <;>
              cases optLocalCost (tableObstructionInst adj links cost hd hno5)
                (tabCompToChain adj.length tc) {c₂} <;>
              simp [Fin.ext_iff, v']
    · rename_i heq
      have hc : some (tabCompToChain adj.length tc) = none := hfind.trans heq
      cases hc

private lemma tabCompToChain_getElem_eq (adj : List (List Bool))
    (i : Fin (findChainDecompositionData (tableSimpleGraph adj)).1.length)
    (hlt : i.1 < (findChainDecompositionTable adj).1.length) :
    tabCompToChain adj.length ((findChainDecompositionTable adj).1[i.1]'hlt) =
      (findChainDecompositionData (tableSimpleGraph adj)).1[i] := by
  have hcomps_map := (findChainDecompositionTable_eq adj).1
  have h1 : ((findChainDecompositionTable adj).1.map (tabCompToChain adj.length))[i.1]'(by
      rw [List.length_map]; exact hlt) =
      tabCompToChain adj.length ((findChainDecompositionTable adj).1[i.1]'hlt) := by simp
  simpa [hcomps_map] using h1.symm

private lemma compGadgetEdgesTable_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (i : Fin (findChainDecompositionData (tableSimpleGraph adj)).1.length) :
    let inst := tableObstructionInst adj links cost hd hno5
    compGadgetEdgesTable adj links cost i.1 =
      (compGadgetTaggedEdges inst i).map fun t => (t.2.1.1, t.2.2.1.1, t.2.2.2) := by
  set inst := tableObstructionInst adj links cost hd hno5
  obtain ⟨hcomps_map, hcomps_verts, _, _⟩ := findChainDecompositionTable_eq adj
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  have hlen : (findChainDecompositionTable adj).1.length =
      (findChainDecompositionData (tableSimpleGraph adj)).1.length := by
    rw [← hcomps_map, List.length_map]
  set tc := (findChainDecompositionTable adj).1[i.1]'(by omega)
  have htc : tc ∈ (findChainDecompositionTable adj).1 := List.getElem_mem _
  have hc_eq : tabCompToChain adj.length tc = (findChainDecompositionData inst.graph).1[i] :=
    tabCompToChain_getElem_eq adj i (by omega)
  have hc_val : (tabCompToChain adj.length tc).IsValid inst.graph :=
    hspec.1 _ (hcomps_map ▸ List.mem_map_of_mem htc)
  simp only [compGadgetEdgesTable_apply, compGadgetTaggedEdges_eq]
  rw [getD_eq_getElem_of_lt _ _ _ (by omega)]
  change (let d1 := adj.length + 2 * i.1; let d2 := adj.length + 2 * i.1 + 1
    let ac := activeCornersListTable adj links tc; _) = _
  rw [activeCornersListTable_eq adj links cost hd hno5 tc (hcomps_verts tc htc).2,
    isCaseBCompTable_eq adj links cost hd hno5 tc (hcomps_verts tc htc).1 (hcomps_verts tc htc).2
      hc_val,
    hc_eq]
  have hcost_eq : ∀ (S : Finset (Fin adj.length)) (SL : List ℕ),
      (∀ x : Fin adj.length, x.1 ∈ SL ↔ x ∈ S) →
      optLocalCostTable adj links cost tc SL =
        optLocalCost inst (findChainDecompositionData inst.graph).1[i] S := fun S SL hSL => by
    rw [← hc_eq]
    exact optLocalCostTable_eq adj links cost hd hno5 tc (hcomps_verts tc htc).1
      (hcomps_verts tc htc).2 hc_val S SL hSL
  cases hac : activeCornersList inst (findChainDecompositionData inst.graph).1[i] with
  | nil => simp
  | cons c₁ tl =>
    cases tl with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
        Nat.reduceAdd, beq_self_eq_true, ↓reduceIte, List.getD_cons_zero]
      rw [hcost_eq {c₁} [c₁.1] (fun x => by simp [Fin.ext_iff]), hcost_eq ∅ [] (fun x => by simp)]
      cases optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁} <;>
        cases optLocalCost inst (findChainDecompositionData inst.graph).1[i] ∅ <;>
        simp [lgOrig_eq, lgDum1_eq]
    | cons c₂ tl2 =>
      cases tl2 with
      | cons _ _ => simp
      | nil =>
        simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
          Nat.reduceAdd, beq_self_eq_true, ↓reduceIte,
          List.getD_cons_zero, List.getD_cons_succ]
        rw [hcost_eq {c₁, c₂} [c₁.1, c₂.1] (fun x => by simp [Fin.ext_iff]),
          hcost_eq {c₁} [c₁.1] (fun x => by simp [Fin.ext_iff]),
          hcost_eq {c₂} [c₂.1] (fun x => by simp [Fin.ext_iff]),
          hcost_eq ∅ [] (fun x => by simp)]
        cases isCaseBComp inst (findChainDecompositionData inst.graph).1[i] with
        | true =>
          simp only [↓reduceIte]
          cases optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁, c₂} <;>
            cases optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁} <;>
            cases optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₂} <;>
            cases optLocalCost inst (findChainDecompositionData inst.graph).1[i] ∅ <;>
            simp [lgOrig_eq, lgDum1_eq]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁, c₂} with
          | none => rfl
          | some v12 =>
            simp only [Option.elim_some, List.map_append]
            cases optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₂} <;>
              cases optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁} <;>
              cases optLocalCost inst (findChainDecompositionData inst.graph).1[i] ∅ <;>
              simp [lgOrig_eq, lgDum1_eq, lgDum2_eq]

private lemma lowDegEdgesTable_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B) :
    let inst := tableObstructionInst adj links cost hd hno5
    lowDegEdgesTable adj links cost =
      (lowDegMultiEdgeCoverInst inst).edges.map fun e => (e.1.1, e.2.1.1, e.2.2) := by
  set inst := tableObstructionInst adj links cost hd hno5
  obtain ⟨hcomps_map, _, _, _⟩ := findChainDecompositionTable_eq adj
  have hlen : (findChainDecompositionTable adj).1.length =
      (findChainDecompositionData inst.graph).1.length := by
    rw [← hcomps_map, List.length_map]
  change lowDegEdgesTable adj links cost =
    ((lowDegTaggedEdges inst).map Prod.snd).map fun e => (e.1.1, e.2.1.1, e.2.2)
  rw [lowDegEdgesTable_apply, lowDegTaggedEdges_eq]
  dsimp only
  rw [List.map_map, List.map_append, List.map_map, List.map_flatMap,
    extLinksTable_eq adj links cost hd hno5, List.map_map, hlen, ← map_val_finRangeL,
    List.flatMap_map]
  refine congrArg₂ List.append ?_ ?_
  · refine List.map_congr_left fun p _ => ?_
    dsimp only [inst]
    simp only [Function.comp_apply, lgMapVertTable_eq adj links cost hd hno5,
      lgVertShiftTable_eq adj links cost hd hno5]
    rfl
  · refine List.flatMap_congr fun i _ => ?_
    exact compGadgetEdgesTable_eq adj links cost hd hno5 i

private lemma lowDegReqTable_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B) :
    let inst := tableObstructionInst adj links cost hd hno5
    let M := lowDegMultiEdgeCoverInst inst
    lowDegReqTable adj links cost =
      (List.range M.n).map fun v => if h : v < M.n then decide (⟨v, h⟩ ∈ M.req) else false := by
  set inst := tableObstructionInst adj links cost hd hno5
  set M := lowDegMultiEdgeCoverInst inst
  obtain ⟨hcomps_map, hcomps_verts, _, hlon_mem⟩ := findChainDecompositionTable_eq adj
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  have hlen : (findChainDecompositionTable adj).1.length =
      (findChainDecompositionData inst.graph).1.length := by
    rw [← hcomps_map, List.length_map]
  simp only [lowDegReqTable_apply]
  change (List.range (adj.length + 2 * (findChainDecompositionTable adj).1.length)).map _ =
    (List.range M.n).map _
  rw [hlen]
  refine List.map_congr_left fun v hv => ?_
  have hvlt : v < M.n := List.mem_range.mp hv
  rw [dite_eq_left hvlt]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  have hmem_req : (⟨v, hvlt⟩ : Fin M.n) ∈ M.req ↔
      (⟨v, hvlt⟩ : Fin (inst.n + 2 * (findChainDecompositionData inst.graph).1.length)) ∈
        ((findChainDecompositionData inst.graph).2.filter fun w =>
          inst.graph.degree w = 3).image
            (lgOrig inst.n (findChainDecompositionData inst.graph).1.length) ∨
      ∃ i : Fin (findChainDecompositionData inst.graph).1.length,
        (⟨v, hvlt⟩ : Fin (inst.n + 2 * (findChainDecompositionData inst.graph).1.length)) ∈
          match activeCornersList inst (findChainDecompositionData inst.graph).1[i] with
          | [c₁] => {lgOrig inst.n (findChainDecompositionData inst.graph).1.length c₁}
          | [c₁, c₂] =>
            if isCaseBComp inst (findChainDecompositionData inst.graph).1[i] then
              {lgOrig inst.n (findChainDecompositionData inst.graph).1.length c₁}
            else
              {lgOrig inst.n (findChainDecompositionData inst.graph).1.length c₁,
               lgOrig inst.n (findChainDecompositionData inst.graph).1.length c₂}
          | _ => (∅ : Finset _) := by
    change (⟨v, hvlt⟩ : Fin (inst.n + 2 * (findChainDecompositionData inst.graph).1.length)) ∈
      lowDegReqVerts inst ↔ _
    rw [lowDegReqVerts_eq, Finset.mem_union, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and]
    exact Iff.rfl
  rw [hmem_req]
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    beq_iff_eq, List.any_eq_true, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (⟨hlon, hdeg⟩ | ⟨tc, htc, hcond⟩)
    · left
      have hv_lt : v < adj.length := by
        have h' := (findChainDecompositionTable_eq adj).2.2.1 v hlon; exact h'
      refine ⟨⟨v, hv_lt⟩, ⟨(hlon_mem ⟨v, hv_lt⟩).mp hlon, ?_⟩, rfl⟩
      rw [← tabDeg_eq adj ⟨v, hv_lt⟩]; exact hdeg
    · right
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem htc
      have hi' : i < (findChainDecompositionData inst.graph).1.length := by omega
      have hc_eq : tabCompToChain adj.length (findChainDecompositionTable adj).1[i] =
          (findChainDecompositionData inst.graph).1[i] :=
        tabCompToChain_getElem_eq adj ⟨i, by omega⟩ hi
      have hc_val : (tabCompToChain adj.length (findChainDecompositionTable adj).1[i]).IsValid
          inst.graph := hspec.1 _ (hcomps_map ▸ List.mem_map_of_mem htc)
      refine ⟨⟨i, hi'⟩, ?_⟩
      rw [activeCornersListTable_eq adj links cost hd hno5 _ (hcomps_verts _ htc).2,
        isCaseBCompTable_eq adj links cost hd hno5 _ (hcomps_verts _ htc).1 (hcomps_verts _ htc).2
          hc_val,
        hc_eq] at hcond
      dsimp only [inst] at hcond ⊢
      cases hac : activeCornersList (tableObstructionInst adj links cost hd hno5)
          (findChainDecompositionData (tableSimpleGraph adj)).1[i] with
      | nil => simp [hac] at hcond
      | cons c₁ tl =>
        cases tl with
        | nil =>
          simp only [hac, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
            Nat.reduceAdd, ↓reduceIte, List.getD_cons_zero, beq_iff_eq] at hcond
          exact Finset.mem_singleton.mpr (Fin.ext hcond)
        | cons c₂ tl2 =>
          cases tl2 with
          | cons _ _ => simp [hac] at hcond
          | nil =>
            simp only [hac, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
              Nat.reduceAdd, OfNat.ofNat_ne_one, ↓reduceIte,
              List.getD_cons_zero, List.getD_cons_succ] at hcond
            cases hB : isCaseBComp (tableObstructionInst adj links cost hd hno5)
                (findChainDecompositionData (tableSimpleGraph adj)).1[i] with
            | true =>
              simp only [hB, ↓reduceIte, beq_iff_eq] at hcond
              simp [lgOrig_eq, hcond]
            | false =>
              simp only [hB, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hcond
              simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
                Fin.ext_iff, lgOrig_eq]
              exact hcond
  · rintro (⟨u, ⟨hul, hdeg⟩, huEq⟩ | ⟨i, hmem⟩)
    · left
      have hvu : v = u.1 := (congrArg Fin.val huEq).symm
      subst hvu
      exact ⟨(hlon_mem u).mpr hul, by rw [tabDeg_eq adj u]; exact hdeg⟩
    · right
      set tc := (findChainDecompositionTable adj).1[i.1]'(by omega)
      have htc : tc ∈ (findChainDecompositionTable adj).1 := List.getElem_mem _
      have hc_eq : tabCompToChain adj.length tc = (findChainDecompositionData inst.graph).1[i] :=
        tabCompToChain_getElem_eq adj i (by rw [hlen]; exact i.2)
      have hc_val : (tabCompToChain adj.length tc).IsValid inst.graph :=
        hspec.1 _ (hcomps_map ▸ List.mem_map_of_mem htc)
      refine ⟨tc, htc, ?_⟩
      rw [activeCornersListTable_eq adj links cost hd hno5 tc (hcomps_verts tc htc).2,
        isCaseBCompTable_eq adj links cost hd hno5 tc (hcomps_verts tc htc).1
          (hcomps_verts tc htc).2 hc_val,
        hc_eq]
      cases hac : activeCornersList inst (findChainDecompositionData inst.graph).1[i] with
      | nil => rw [hac] at hmem; cases hmem
      | cons c₁ tl =>
        cases tl with
        | nil =>
          rw [hac] at hmem
          have hv1 : v = c₁.1 := congrArg Fin.val (Finset.mem_singleton.mp hmem)
          simp [hv1]
        | cons c₂ tl2 =>
          cases tl2 with
          | cons _ _ => rw [hac] at hmem; cases hmem
          | nil =>
            rw [hac] at hmem
            simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
              Nat.reduceAdd, OfNat.ofNat_ne_one, ↓reduceIte,
              List.getD_cons_zero, List.getD_cons_succ]
            cases hB : isCaseBComp inst (findChainDecompositionData inst.graph).1[i] with
            | true =>
              simp only [hB, ↓reduceIte, Finset.mem_singleton] at hmem ⊢
              exact beq_iff_eq.mpr (congrArg Fin.val hmem)
            | false =>
              simp only [hB, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
                Finset.mem_singleton] at hmem ⊢
              rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
              rcases hmem with h1 | h2
              · exact Or.inl (congrArg Fin.val h1)
              · exact Or.inr (congrArg Fin.val h2)

/-! ### Exactness & Optimality of `solveLowDegree4ObstructionTable` (`lem:degree12edgecover`) -/

/-- `canonicalizeEdges` outputs strictly ordered in-bounds edges with no undirected
duplicates. -/
theorem canonicalizeEdges_dom_nd (n : ℕ) (E : List (ℕ × ℕ)) :
    (∀ e ∈ canonicalizeEdges n E, e.1 < n ∧ e.2 < n ∧ e.1 < e.2) ∧
    ((canonicalizeEdges n E).map fun e => s(e.1, e.2)).Nodup := by
  have hmem : ∀ a b, (a, b) ∈ canonicalizeEdges n E ↔
      a < n ∧ b < n ∧ a < b ∧ ∃ e ∈ E, (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a) := by
    intro a b
    simp only [canonicalizeEdges_eq, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨fun ⟨u, hu, v, ⟨hv, huv, h⟩, hEq⟩ => by cases hEq; exact ⟨hu, hv, huv, h⟩,
      fun ⟨ha, hb, hab, h⟩ => ⟨a, ha, b, ⟨hb, hab, h⟩, rfl⟩⟩
  have hdom : ∀ e ∈ canonicalizeEdges n E, e.1 < n ∧ e.2 < n ∧ e.1 < e.2 := fun ⟨a, b⟩ h => by
    obtain ⟨h1, h2, h3, _⟩ := (hmem a b).mp h; exact ⟨h1, h2, h3⟩
  have hnd : (canonicalizeEdges n E).Nodup := by
    simp only [canonicalizeEdges_eq]
    refine List.nodup_flatMap.mpr ⟨fun u _ =>
      (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2,
      List.nodup_range.imp_of_mem fun {u v} _ _ huv =>
        List.disjoint_left.mpr fun p h1 h2 => ?_⟩
    obtain ⟨_, _, hp1⟩ := List.mem_map.mp h1; obtain ⟨_, _, hp2⟩ := List.mem_map.mp h2
    exact huv (congrArg Prod.fst (hp1.trans hp2.symm))
  refine ⟨hdom, List.Nodup.map_on (fun p hp q hq hEq => ?_) hnd⟩
  have hp' := hdom p hp; have hq' := hdom q hq
  rw [Sym2.eq_iff] at hEq
  rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · omega

private lemma edgeListToSym2Finset_canonicalize' (n : ℕ) (E : List (ℕ × ℕ))
    (hdom : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    edgeListToSym2Finset n (canonicalizeEdges n E) = edgeListToSym2Finset n E := by
  have hmem : ∀ a b, (a, b) ∈ canonicalizeEdges n E ↔
      a < n ∧ b < n ∧ a < b ∧ ∃ e ∈ E, (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a) := by
    intro a b
    simp only [canonicalizeEdges_eq, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨fun ⟨u, hu, v, ⟨hv, huv, h⟩, hEq⟩ => by cases hEq; exact ⟨hu, hv, huv, h⟩,
      fun ⟨ha, hb, hab, h⟩ => ⟨a, ha, b, ⟨hb, hab, h⟩, rfl⟩⟩
  ext s; refine Sym2.ind (fun u v => ?_) s
  simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, hcan, hs⟩
    obtain ⟨ha, hb, _, e, he, hp⟩ := (hmem a b).mp hcan
    have hd := hdom e he
    simp only [ha, hb, and_self, ↓reduceDIte, Option.some.injEq] at hs
    refine ⟨e, he, ?_⟩
    simp only [hd.1, hd.2.1, and_self, ↓reduceDIte, Option.some.injEq, ← hs, Sym2.eq_iff,
      Fin.ext_iff]
    exact hp
  · rintro ⟨e, he, hs⟩
    have hd := hdom e he; have hene := hd.2.2
    simp only [hd.1, hd.2.1, and_self, ↓reduceDIte, Option.some.injEq, Sym2.eq_iff,
      Fin.ext_iff] at hs
    have hne : u.1 ≠ v.1 := by rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
    rcases lt_or_gt_of_ne hne with huv | hvu
    · exact ⟨(u.1, v.1), (hmem u.1 v.1).mpr ⟨u.2, v.2, huv, e, he, hs⟩, by simp [u.2, v.2]⟩
    · refine ⟨(v.1, u.1), (hmem v.1 u.1).mpr ⟨v.2, u.2, hvu, e, he, ?_⟩, ?_⟩
      · rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> [exact Or.inr ⟨a, b⟩; exact Or.inl ⟨a, b⟩]
      · rw [dite_eq_left ⟨v.2, u.2⟩]; exact congrArg some Sym2.eq_swap

/-- Exactness, optimality, canonical edge-list output, and cost equality for
`solveLowDegree4ObstructionTable`. -/
theorem solveLowDegree4ObstructionTable_spec (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (hdeg2 : ∀ comp ∈ (findChainDecompositionData (tableSimpleGraph adj)).1,
      componentDegree (tableSimpleGraph adj) comp.verts ≤ 2) :
    let inst := tableObstructionInst adj links cost hd hno5
    (solveLowDegree4ObstructionTable adj links cost = none ↔
      ¬ ∃ F, IsFeasibleObstructionCover inst F) ∧
    ∀ E, solveLowDegree4ObstructionTable adj links cost = some E →
      (∀ e ∈ E, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 < e.2) ∧
      (E.map fun e => s(e.1, e.2)).Nodup ∧
      coverListCostTable cost E = coverCost inst (edgeListToSym2Finset adj.length E) ∧
      IsFeasibleObstructionCover inst (edgeListToSym2Finset adj.length E) ∧
      ∀ F', IsFeasibleObstructionCover inst F' →
        coverCost inst (edgeListToSym2Finset adj.length E) ≤ coverCost inst F' := by
  set inst := tableObstructionInst adj links cost hd hno5
  obtain ⟨hcomps_map, hcomps_verts, _, _⟩ := findChainDecompositionTable_eq adj
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  have hlen : (findChainDecompositionTable adj).1.length =
      (findChainDecompositionData inst.graph).1.length := by
    rw [← hcomps_map, List.length_map]
  have hall_eq : ((findChainDecompositionTable adj).1.all fun tc =>
      (optLocalCoverTable adj links cost tc (activeCornersListTable adj links tc)).isSome) =
      ((findChainDecompositionData inst.graph).1.all fun c =>
        (optLocalCover inst c (activeCorners inst c)).isSome) := by
    rw [← hcomps_map, List.all_map]
    have hall_c : ∀ {α : Type} (l : List α) (p q : α → Bool),
        (∀ x ∈ l, p x = q x) → l.all p = l.all q := by
      intro α l p q h; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.all_cons, h x List.mem_cons_self,
          ih fun y hy => h y (List.mem_cons_of_mem x hy)]
    refine hall_c _ _ _ fun tc htc => ?_
    have hc_val : (tabCompToChain adj.length tc).IsValid inst.graph :=
      hspec.1 _ (hcomps_map ▸ List.mem_map_of_mem htc)
    have hac_mem : ∀ x : Fin adj.length,
        x.1 ∈ activeCornersListTable adj links tc ↔
          x ∈ activeCorners inst (tabCompToChain adj.length tc) := fun x => by
      rw [activeCornersListTable_eq adj links cost hd hno5 tc (hcomps_verts tc htc).2,
        List.mem_map]
      exact ⟨fun ⟨y, hy, hEq⟩ => by
        have : y = x := Fin.ext hEq; subst this
        exact (mem_activeCornersList_iff inst _ y).mp hy,
        fun hx => ⟨x, (mem_activeCornersList_iff inst _ x).mpr hx, rfl⟩⟩
    have hopt := optLocalCoverTable_spec adj links cost hd hno5 tc (hcomps_verts tc htc).1
      (hcomps_verts tc htc).2 hc_val (activeCorners inst (tabCompToChain adj.length tc))
      (activeCornersListTable adj links tc) hac_mem
    simp only [Function.comp_apply]
    apply Bool.eq_iff_iff.mpr
    rw [Option.isSome_iff_ne_none, Option.isSome_iff_ne_none, ne_eq, ne_eq, hopt.1,
      optLocalCover_none_iff inst hc_val]
  set M := lowDegMultiEdgeCoverInst inst
  have hsolM := solveMultiNEdgeCoverTable_eq M
  dsimp only at hsolM
  rw [← lowDegEdgesTable_eq adj links cost hd hno5, ← lowDegReqTable_eq adj links cost hd hno5]
    at hsolM
  have hM_n : adj.length + 2 * (findChainDecompositionTable adj).1.length = M.n := by
    simp only [M, lowDegMultiEdgeCoverInst_n, hlen]; rfl
  have hlem := lemma_degree12edgecover inst hdeg2
  simp only [solveLowDegree4ObstructionTable_apply]
  rw [hall_eq, hM_n]
  split_ifs with hall
  · cases hT : solveMultiNEdgeCoverTable M.n (lowDegEdgesTable adj links cost)
        (lowDegReqTable adj links cost) with
    | none =>
      rw [hT, Option.map_none] at hsolM
      have hnone_S : solveLowDegree4Obstruction inst = none := by
        simp only [solveLowDegree4Obstruction_eq]
        simp only [hall, ↓reduceIte]
        have hsolN : solveMultiNEdgeCover (lowDegMultiEdgeCoverInst inst) = none := hsolM.symm
        rw [hsolN]
      exact ⟨⟨fun _ => hlem.1.mp hnone_S, fun _ => rfl⟩, fun _ h => by cases h⟩
    | some idxs =>
      rw [hT, Option.map_some] at hsolM
      set I := (idxs.filterMap fun i =>
        if h : i < M.edges.length then some (⟨i, h⟩ : Fin M.edges.length) else none).toFinset
      have hsolI : solveMultiNEdgeCover (lowDegMultiEdgeCoverInst inst) = some I := hsolM.symm
      have hS_some : solveLowDegree4Obstruction inst = some (decodeLowDegCover inst I) := by
        simp only [solveLowDegree4Obstruction_eq]
        simp only [hall, ↓reduceIte]
        rw [hsolI]
      obtain ⟨hFspec_feas, hFspec_opt⟩ := hlem.2 (decodeLowDegCover inst I) hS_some
      simp only [Option.map_some, reduceCtorEq, false_iff, not_not, Option.some.injEq]
      refine ⟨⟨decodeLowDegCover inst I, hFspec_feas⟩, fun E hE => ?_⟩
      subst hE
      set ext := extLinksTable adj links
      set fExt := (idxs.filter fun idx => decide (idx < ext.length)).map fun idx => ext.getD idx (0,
        0)
      set fLoc := (findChainDecompositionTable adj).1.flatMap fun tc =>
        let sC := (activeCornersListTable adj links tc).filter fun u =>
          fExt.any fun e => e.1 == u || e.2 == u
        (optLocalCoverTable adj links cost tc sC).getD []
      have hcan := canonicalizeEdges_dom_nd adj.length (fExt ++ fLoc)
      have hcost_E : coverListCostTable cost (canonicalizeEdges adj.length (fExt ++ fLoc)) =
          coverCost inst
            (edgeListToSym2Finset adj.length (canonicalizeEdges adj.length (fExt ++ fLoc))) :=
        coverListCostTable_eq adj links cost hd hno5 _
          (fun e he => ⟨(hcan.1 e he).1, (hcan.1 e he).2.1⟩) hcan.2
      -- Step 1: `fExt` matches `extractExtLinks inst I`.
      have hext_eq := extLinksTable_eq adj links cost hd hno5
      have hext_len : ext.length = (extLinksOrderedList inst).length := by
        simp [ext, inst, hext_eq]
      have hfExt_dom : ∀ e ∈ fExt, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2 := by
        intro e he
        obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp he
        have hlt : idx < ext.length := of_decide_eq_true (List.mem_filter.mp hidx).2
        rw [getD_eq_getElem_of_lt _ _ _ hlt]
        have hmem : ext[idx]'hlt ∈ extLinksTable adj links := List.getElem_mem hlt
        rw [hext_eq] at hmem
        obtain ⟨⟨a, b⟩, hab, hEq⟩ := List.mem_map.mp hmem
        have hab' := (mem_extLinksOrderedList_iff inst a b).mp hab
        rw [← hEq]; exact ⟨a.2, b.2, ne_of_lt hab'.1⟩
      have hfExt_set : edgeListToSym2Finset adj.length fExt = extractExtLinks inst I := by
        ext s; refine Sym2.ind (fun u v => ?_) s
        simp only [edgeListToSym2Finset_eq, fExt, extractExtLinks_eq, List.mem_toFinset,
          List.mem_filterMap,
          List.mem_map, List.mem_filter, decide_eq_true_eq, Finset.mem_biUnion, I]
        constructor
        · rintro ⟨e, ⟨idx, ⟨hidx_mem, hidx_lt⟩, rfl⟩, hse⟩
          have hltE : idx < (extLinksOrderedList inst).length := by omega
          have hltM : idx < M.edges.length := by
            rw [lowDegMultiEdgeCoverInst_edges_length, lowDegTaggedEdges_eq, List.length_append,
              List.length_map]
            omega
          refine ⟨⟨idx, hltM⟩, ⟨idx, hidx_mem, by simp only [hltM, ↓reduceDIte]⟩, ?_⟩
          have htag : lowDegTagAt inst ⟨idx, hltM⟩ =
              (.ext (extLinksOrderedList inst)[idx].1 (extLinksOrderedList inst)[idx].2,
               lgMapVert inst (extLinksOrderedList inst)[idx].1,
               lgMapVert inst (extLinksOrderedList inst)[idx].2,
               (inst.cost s((extLinksOrderedList inst)[idx].1,
                 (extLinksOrderedList inst)[idx].2) : ℤ) +
                 lgVertShift inst (extLinksOrderedList inst)[idx].1 +
                 lgVertShift inst (extLinksOrderedList inst)[idx].2) := by
            have hlt_map : idx < ((extLinksOrderedList inst).map fun p =>
                (@LowDegEdgeTag.ext inst.n (findChainDecompositionData inst.graph).1.length
                  p.1 p.2,
                 lgMapVert inst p.1, lgMapVert inst p.2,
                  (inst.cost s(p.1, p.2) : ℤ) + lgVertShift inst p.1 +
                    lgVertShift inst p.2)).length := by rw [List.length_map]; exact hltE
            exact (List.getElem_append_left hlt_map).trans (List.getElem_map _)
          rw [htag, Finset.mem_singleton]
          have hget : ext.getD idx (0, 0) =
              ((extLinksOrderedList inst)[idx].1.1, (extLinksOrderedList inst)[idx].2.1) := by
            rw [getD_eq_getElem_of_lt _ _ _ hidx_lt]
            simp [ext, inst, hext_eq]
          rw [hget] at hse
          have h1 : (extLinksOrderedList inst)[idx].1.1 < adj.length :=
            (extLinksOrderedList inst)[idx].1.2
          have h2 : (extLinksOrderedList inst)[idx].2.1 < adj.length :=
            (extLinksOrderedList inst)[idx].2.2
          simp only [h1, h2, and_self, ↓reduceDIte, Option.some.injEq] at hse
          exact hse.symm
        · rintro ⟨idx, ⟨i, hi_mem, hi_eq⟩, hmem⟩
          split_ifs at hi_eq with hltM
          cases Option.some.inj hi_eq
          cases htag : lowDegTagAt inst ⟨i, hltM⟩ with
          | mk tag ed =>
            cases tag with
            | gadget _ _ => rw [htag] at hmem; simp at hmem
            | ext a b =>
              rw [htag] at hmem; simp only [Finset.mem_singleton] at hmem
              have hltE : i < (extLinksOrderedList inst).length := by
                by_contra hge
                have hge' : ((extLinksOrderedList inst).map fun p =>
                    (@LowDegEdgeTag.ext inst.n (findChainDecompositionData inst.graph).1.length
                      p.1 p.2,
                     lgMapVert inst p.1, lgMapVert inst p.2,
                      (inst.cost s(p.1, p.2) : ℤ) + lgVertShift inst p.1 +
                        lgVertShift inst p.2)).length ≤ i := by
                  rw [List.length_map]; omega
                have htag' := (List.getElem_append_right hge').symm.trans htag
                obtain ⟨ci, _, hci⟩ := List.mem_flatMap.mp (htag' ▸ List.getElem_mem _)
                obtain ⟨_, ht⟩ := compGadgetTaggedEdges_nodup_tag inst ci _ hci; cases ht
              have hpair : (extLinksOrderedList inst)[i]'hltE = (a, b) := by
                have hlt_map : i < ((extLinksOrderedList inst).map fun p =>
                    (@LowDegEdgeTag.ext inst.n (findChainDecompositionData inst.graph).1.length
                      p.1 p.2,
                     lgMapVert inst p.1, lgMapVert inst p.2,
                      (inst.cost s(p.1, p.2) : ℤ) + lgVertShift inst p.1 +
                        lgVertShift inst p.2)).length := by rw [List.length_map]; exact hltE
                have htag' :=
                  ((List.getElem_append_left hlt_map).trans (List.getElem_map _)).symm.trans htag
                cases htag'; rfl
              have hget : ext.getD i (0, 0) = (a.1, b.1) := by
                rw [getD_eq_getElem_of_lt _ _ _ (by omega)]
                simp [ext, inst, hext_eq, hpair]
              refine ⟨(a.1, b.1), ⟨i, ⟨hi_mem, by omega⟩, hget⟩, ?_⟩
              rw [dite_eq_left ⟨a.2, b.2⟩]
              exact congrArg some hmem.symm
      -- Step 2: For every component `i`, `optLocalCoverTable` returns a valid optimal cover of
      -- equal cost!
      have hFspec_sub : decodeLowDegCover inst I ⊆ inst.links :=
        ((isFeasibleObstructionCover_iff inst _).mp hFspec_feas).1
      obtain ⟨hFspec_lon, hFspec_loc⟩ := (isFeasible_iff_decomp inst hFspec_sub).mp hFspec_feas
      have hFext_sub : extractExtLinks inst I ⊆ extLinks inst := by
        intro e he; obtain ⟨idx, _, hmem⟩ := Finset.mem_biUnion.mp he
        cases htag : lowDegTagAt inst idx with
        | mk tag ed =>
          cases tag with
          | gadget _ _ => rw [htag] at hmem; simp at hmem
          | ext a b =>
            rw [htag] at hmem; simp only [Finset.mem_singleton] at hmem; subst hmem
            have hltE : idx.1 < (extLinksOrderedList inst).length := by
              by_contra hge
              have hge' : ((extLinksOrderedList inst).map fun p =>
                  (@LowDegEdgeTag.ext inst.n (findChainDecompositionData inst.graph).1.length
                    p.1 p.2,
                   lgMapVert inst p.1, lgMapVert inst p.2,
                    (inst.cost s(p.1, p.2) : ℤ) + lgVertShift inst p.1 +
                      lgVertShift inst p.2)).length ≤ idx.1 := by
                rw [List.length_map]; omega
              have htag' := (List.getElem_append_right hge').symm.trans htag
              obtain ⟨ci, _, hci⟩ := List.mem_flatMap.mp (htag' ▸ List.getElem_mem _)
              obtain ⟨_, ht⟩ := compGadgetTaggedEdges_nodup_tag inst ci _ hci; cases ht
            have hpair : (extLinksOrderedList inst)[idx.1]'hltE = (a, b) := by
              have hlt_map : idx.1 < ((extLinksOrderedList inst).map fun p =>
                  (@LowDegEdgeTag.ext inst.n (findChainDecompositionData inst.graph).1.length
                    p.1 p.2,
                   lgMapVert inst p.1, lgMapVert inst p.2,
                    (inst.cost s(p.1, p.2) : ℤ) + lgVertShift inst p.1 +
                      lgVertShift inst p.2)).length := by rw [List.length_map]; exact hltE
              have htag' :=
                ((List.getElem_append_left hlt_map).trans (List.getElem_map _)).symm.trans htag
              cases htag'; rfl
            exact ((mem_extLinksOrderedList_iff inst a b).mp (hpair ▸ List.getElem_mem hltE)).2
      have hFspec_ext_eq : decodeLowDegCover inst I ∩ extLinks inst = extractExtLinks inst I := by
        ext e; simp only [decodeLowDegCover_eq, Finset.mem_inter, Finset.mem_union,
          Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1 | ⟨i, hi⟩, hext⟩
          · exact h1
          · cases hopt : optLocalCover inst (findChainDecompositionData inst.graph).1[i] _ with
            | none => rw [hopt] at hi; cases hi
            | some Floc =>
              rw [hopt, Option.getD_some] at hi
              have hcval := hspec.1 _ (List.getElem_mem i.2)
              have hint := (optLocalCover_some_spec inst hcval _ hopt).1.1 hi
              exact absurd hint (Finset.disjoint_left.mp
                (extLinks_disjoint_internalLinks inst (List.getElem_mem i.2)) hext)
        · intro h; exact ⟨Or.inl h, hFext_sub h⟩
      have hcomp_eq : ∀ i : Fin (findChainDecompositionData inst.graph).1.length,
          let tc := (findChainDecompositionTable adj).1[i.1]'(by omega)
          let c := (findChainDecompositionData inst.graph).1[i]
          let sC := (activeCornersListTable adj links tc).filter fun u =>
            fExt.any fun e => e.1 == u || e.2 == u
          let S_i := extCoveredCorners inst c (extractExtLinks inst I)
          ∃ E_i, optLocalCoverTable adj links cost tc sC = some E_i ∧
            (∀ e ∈ E_i, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2) ∧
            IsLocalCompCover inst c S_i (edgeListToSym2Finset adj.length E_i) ∧
            coverCost inst (edgeListToSym2Finset adj.length E_i) =
              coverCost inst (decodeLowDegCover inst I ∩ internalLinks inst c) := by
        intro i
        set tc := (findChainDecompositionTable adj).1[i.1]'(by omega)
        have htc : tc ∈ (findChainDecompositionTable adj).1 := List.getElem_mem _
        have hc_eq : tabCompToChain adj.length tc =
          (findChainDecompositionData inst.graph).1[i] :=
          tabCompToChain_getElem_eq adj i (by rw [hlen]; exact i.2)
        have hc_val : (tabCompToChain adj.length tc).IsValid inst.graph :=
          hspec.1 _ (hcomps_map ▸ List.mem_map_of_mem htc)
        set c := (findChainDecompositionData inst.graph).1[i]
        set S_i := extCoveredCorners inst c (extractExtLinks inst I)
        set sC := (activeCornersListTable adj links tc).filter fun u =>
          fExt.any fun e => e.1 == u || e.2 == u
        have hsC_mem : ∀ x : Fin adj.length, x.1 ∈ sC ↔ x ∈ S_i := fun x => by
          simp only [sC, S_i, extCoveredCorners_eq, List.mem_filter, List.any_eq_true,
            Bool.or_eq_true,
            beq_iff_eq, Finset.mem_filter]
          rw [activeCornersListTable_eq adj links cost hd hno5 tc (hcomps_verts tc htc).2, hc_eq,
            List.mem_map]
          constructor
          · rintro ⟨⟨y, hy, hEq⟩, ⟨e, he, hx⟩⟩
            have hyx : y = x := Fin.ext hEq; subst hyx
            have hde := hfExt_dom e he
            refine ⟨(mem_activeCornersList_iff inst c y).mp hy, s(⟨e.1, hde.1⟩, ⟨e.2, hde.2.1⟩),
              ?_, ?_⟩
            · rw [← hfExt_set]; simp only [edgeListToSym2Finset_eq, List.mem_toFinset,
                List.mem_filterMap]
              exact ⟨e, he, by simp [hde.1, hde.2.1]⟩
            · rw [Sym2.mem_iff]; rcases hx with h1 | h2
              · exact Or.inl (Fin.ext h1.symm)
              · exact Or.inr (Fin.ext h2.symm)
          · rintro ⟨hxac, e, he, hxe⟩
            rw [← hfExt_set] at he
            simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap] at he
            obtain ⟨p, hp, hsp⟩ := he; have hdp := hfExt_dom p hp
            simp only [hdp.1, hdp.2.1, and_self, ↓reduceDIte, Option.some.injEq] at hsp
            subst hsp
            refine ⟨⟨x, (mem_activeCornersList_iff inst c x).mpr hxac, rfl⟩, p, hp, ?_⟩
            rcases Sym2.mem_iff.mp hxe with h1 | h2
            · exact Or.inl (congrArg Fin.val h1).symm
            · exact Or.inr (congrArg Fin.val h2).symm
        have hloc_spec :
            IsLocalCompCover inst c S_i (decodeLowDegCover inst I ∩ internalLinks inst c) := by
          have hi := hFspec_loc i
          dsimp only at hi
          rw [hFspec_ext_eq] at hi
          exact hi
        have hoptT := optLocalCoverTable_spec adj links cost hd hno5 tc (hcomps_verts tc htc).1
          (hcomps_verts tc htc).2 hc_val S_i sC hsC_mem
        rw [hc_eq] at hoptT
        cases hres : optLocalCoverTable adj links cost tc sC with
        | none => exact absurd ⟨_, hloc_spec⟩ (hoptT.1.mp hres)
        | some E_i =>
          obtain ⟨hdom_i, _, _, hfeas_i, hmin_i⟩ := hoptT.2 E_i hres
          have hspec_opt_i : coverCost inst (decodeLowDegCover inst I ∩ internalLinks inst c) ≤
              coverCost inst (edgeListToSym2Finset adj.length E_i) := by
            have hdec_int : decodeLowDegCover inst I ∩ internalLinks inst c =
                (optLocalCover inst c S_i).getD ∅ := by
              ext e; simp only [decodeLowDegCover_eq, Finset.mem_inter, Finset.mem_union,
                Finset.mem_biUnion, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1 | ⟨j, hj⟩, hint⟩
                · exact absurd hint (Finset.disjoint_left.mp
                    (extLinks_disjoint_internalLinks inst (List.getElem_mem i.2)) (hFext_sub h1))
                · cases hoptj :
                      optLocalCover inst (findChainDecompositionData inst.graph).1[j] _ with
                  | none => rw [hoptj] at hj; cases hj
                  | some Fj =>
                    rw [hoptj, Option.getD_some] at hj
                    have hj_val := hspec.1 _ (List.getElem_mem j.2)
                    have hj_int := (optLocalCover_some_spec inst hj_val _ hoptj).1.1 hj
                    have hceq : (findChainDecompositionData inst.graph).1[j] = c := by
                      by_contra hne
                      exact Finset.disjoint_left.mp
                        (internalLinks_disjoint_of_ne inst (List.getElem_mem j.2)
                          (List.getElem_mem i.2) hne) hj_int hint
                    rw [hceq] at hoptj; rw [hoptj]; simpa [S_i] using hj
              · intro he
                cases hopti : optLocalCover inst c S_i with
                | none => rw [hopti] at he; cases he
                | some Fi =>
                  rw [hopti, Option.getD_some] at he
                  exact ⟨Or.inr ⟨i, by rw [hopti, Option.getD_some]; exact he⟩,
                    (optLocalCover_some_spec inst (hc_eq ▸ hc_val) S_i hopti).1.1 he⟩
            rw [hdec_int]
            cases hopti : optLocalCover inst c S_i with
            | none =>
              exact absurd ⟨_,
                hfeas_i⟩ ((optLocalCover_none_iff inst (hc_eq ▸ hc_val) S_i).mp hopti)
            | some Fi =>
              rw [Option.getD_some]
              exact (optLocalCover_some_spec inst (hc_eq ▸ hc_val) S_i hopti).2 _ hfeas_i
          exact ⟨E_i, hres, hdom_i, hfeas_i, le_antisymm (hmin_i _ hloc_spec) hspec_opt_i⟩
      have hfLoc_dom : ∀ e ∈ fLoc, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2 := by
        intro e he
        obtain ⟨tc, htc, he_loc⟩ := List.mem_flatMap.mp he
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem htc
        obtain ⟨E_i, hEi, hdom_i, _, _⟩ := hcomp_eq ⟨i, by omega⟩
        dsimp only at he_loc
        rw [hEi, Option.getD_some] at he_loc
        exact hdom_i e he_loc
      have hdom_both : ∀ e ∈ fExt ++ fLoc, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2 := by
        intro e he; rcases List.mem_append.mp he with h1 | h2
        · exact hfExt_dom e h1
        · exact hfLoc_dom e h2
      set F_tbl := edgeListToSym2Finset adj.length (canonicalizeEdges adj.length (fExt ++ fLoc))
      have hFtbl_eq : F_tbl = extractExtLinks inst I ∪
          (Finset.univ : Finset (Fin (findChainDecompositionData inst.graph).1.length)).biUnion
            fun i =>
              let tc := (findChainDecompositionTable adj).1[i.1]'(by omega)
              let sC := (activeCornersListTable adj links tc).filter fun u =>
                fExt.any fun e => e.1 == u || e.2 == u
              edgeListToSym2Finset adj.length ((optLocalCoverTable adj links cost tc sC).getD [])
                := by
        rw [show F_tbl = edgeListToSym2Finset adj.length (fExt ++ fLoc) from
          edgeListToSym2Finset_canonicalize' adj.length (fExt ++ fLoc) hdom_both]
        ext s
        simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap, List.mem_append,
          Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, ← hfExt_set]
        constructor
        · rintro ⟨e, heExt | heLoc, hs⟩
          · exact Or.inl ⟨e, heExt, hs⟩
          · right
            obtain ⟨tc, htc, he_tc⟩ := List.mem_flatMap.mp heLoc
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem htc
            exact ⟨⟨i, by omega⟩, e, he_tc, hs⟩
        · rintro (⟨e, heExt, hs⟩ | ⟨i, e, he_tc, hs⟩)
          · exact ⟨e, Or.inl heExt, hs⟩
          · exact ⟨e, Or.inr (List.mem_flatMap.mpr
              ⟨(findChainDecompositionTable adj).1[i.1]'(by omega), List.getElem_mem _, he_tc⟩), hs⟩
      have hFtbl_sub : F_tbl ⊆ inst.links := by
        rw [hFtbl_eq]
        refine Finset.union_subset (hFext_sub.trans (Finset.filter_subset _ _)) ?_
        rw [Finset.biUnion_subset]; intro i _
        obtain ⟨E_i, hEi, _, hfeas_i, _⟩ := hcomp_eq i
        dsimp only
        rw [hEi, Option.getD_some]
        exact hfeas_i.1.trans (Finset.filter_subset _ _)
      have hFtbl_ext : F_tbl ∩ extLinks inst = extractExtLinks inst I := by
        rw [hFtbl_eq]; ext e
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨h1 | ⟨i, hi⟩, hext⟩
          · exact h1
          · obtain ⟨E_i, hEi, _, hfeas_i, _⟩ := hcomp_eq i
            rw [hEi, Option.getD_some] at hi
            exact absurd (hfeas_i.1 hi) (Finset.disjoint_left.mp
              (extLinks_disjoint_internalLinks inst (List.getElem_mem i.2)) hext)
        · intro h; exact ⟨Or.inl h, hFext_sub h⟩
      have hFtbl_int : ∀ i : Fin (findChainDecompositionData inst.graph).1.length,
          F_tbl ∩ internalLinks inst (findChainDecompositionData inst.graph).1[i] =
            let tc := (findChainDecompositionTable adj).1[i.1]'(by omega)
            let sC := (activeCornersListTable adj links tc).filter fun u =>
              fExt.any fun e => e.1 == u || e.2 == u
            edgeListToSym2Finset adj.length ((optLocalCoverTable adj links cost tc sC).getD [])
              := by
        intro i; rw [hFtbl_eq]; ext e
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨h1 | ⟨j, hj⟩, hint⟩
          · exact absurd hint (Finset.disjoint_left.mp
              (extLinks_disjoint_internalLinks inst (List.getElem_mem i.2)) (hFext_sub h1))
          · obtain ⟨E_j, hEj, _, hfeas_j, _⟩ := hcomp_eq j
            rw [hEj, Option.getD_some] at hj
            have hceq : (findChainDecompositionData inst.graph).1[j] =
                (findChainDecompositionData inst.graph).1[i] := by
              by_contra hne
              exact Finset.disjoint_left.mp
                (internalLinks_disjoint_of_ne inst (List.getElem_mem j.2)
                  (List.getElem_mem i.2) hne) (hfeas_j.1 hj) hint
            have hij : j = i := by
              by_contra hne
              have hdisj : Disjoint (findChainDecompositionData inst.graph).1[j].verts
                  (findChainDecompositionData inst.graph).1[i].verts := by
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
                · exact List.pairwise_iff_getElem.mp hspec.2.1 j.1 i.1 j.2 i.2 hlt
                · exact (List.pairwise_iff_getElem.mp hspec.2.1 i.1 j.1 i.2 j.2 hgt).symm
              have hval : (findChainDecompositionData inst.graph).1[j].IsValid inst.graph :=
                hspec.1 _ (List.getElem_mem j.2)
              have hne_v : (findChainDecompositionData inst.graph).1[j].verts.Nonempty := by
                cases hc : (findChainDecompositionData inst.graph).1[j] with
                | ladder S u v =>
                  rw [hc] at hval; exact ⟨u[0]'(by have := hval.1; omega),
                    (hval.2.2.2.1 _).mpr (List.mem_append_left _ (List.getElem_mem _))⟩
                | hexagon S z _ _ _ _ _ _ =>
                  rw [hc] at hval; exact ⟨z, (hval.2.1 z).mpr (by simp)⟩
              obtain ⟨w, hw⟩ := hne_v
              exact Finset.disjoint_left.mp hdisj hw (hceq ▸ hw)
            subst hij; rwa [hEj, Option.getD_some]
        · intro he
          obtain ⟨E_i, hEi, _, hfeas_i, _⟩ := hcomp_eq i
          rw [hEi, Option.getD_some] at he
          exact ⟨Or.inr ⟨i, by rw [hEi, Option.getD_some]; exact he⟩, hfeas_i.1 he⟩
      have hFtbl_feas : IsFeasibleObstructionCover inst F_tbl := by
        rw [isFeasible_iff_decomp inst hFtbl_sub]
        refine ⟨by rwa [hFtbl_ext, ← hFspec_ext_eq], fun i => ?_⟩
        dsimp only
        rw [hFtbl_ext, hFtbl_int i]
        obtain ⟨E_i, hEi, _, hfeas_i, _⟩ := hcomp_eq i
        dsimp only
        rw [hEi, Option.getD_some]; exact hfeas_i
      have hFtbl_cost : coverCost inst F_tbl = coverCost inst (decodeLowDegCover inst I) := by
        rw [coverCost_decomp inst hFtbl_sub, coverCost_decomp inst hFspec_sub,
          hFtbl_ext, hFspec_ext_eq]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [hFtbl_int i]
        obtain ⟨E_i, hEi, _, _, hcost_i⟩ := hcomp_eq i
        dsimp only
        rw [hEi, Option.getD_some]; exact hcost_i
      exact ⟨hcan.1, hcan.2, hcost_E, hFtbl_feas, fun F' hF' => hFtbl_cost ▸ hFspec_opt F' hF'⟩
  · have hnone_S : solveLowDegree4Obstruction inst = none := by
      have hallf := Bool.eq_false_iff.mpr hall
      simp only [solveLowDegree4Obstruction_eq]
      simp only [hallf, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨fun _ => hlem.1.mp hnone_S, fun _ => rfl⟩, fun _ h => by cases h⟩

/-- **Lemma (`lem:degree12edgecover`, `main.tex:243-246`) with Polynomial-Time Certificate**:
`solveLowDegree4ObstructionTable` runs in polynomial time (`ComputableInPolyTime`) and computes an
exact minimum-cost `4`-obstruction cover whenever every chain component has cut degree at most `2`
(strictly generalizing the degree `1` or `2` case). -/
theorem lemma_degree12edgecover_polyTime :
    ComputableInPolyTime
      (fun p : List (List Bool) × List (List Bool) × List (List ℕ) =>
        solveLowDegree4ObstructionTable p.1 p.2.1 p.2.2)
      encObs4Table (encOption encEdgeList) ∧
    ∀ (adj links : List (List Bool)) (cost : List (List ℕ))
      (hd : 4 ≤ adj.length)
      (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B),
      (∀ comp ∈ (findChainDecompositionData (tableSimpleGraph adj)).1,
        componentDegree (tableSimpleGraph adj) comp.verts ≤ 2) →
      let inst := tableObstructionInst adj links cost hd hno5
      (solveLowDegree4ObstructionTable adj links cost = none ↔
        ¬ ∃ F, IsFeasibleObstructionCover inst F) ∧
      ∀ E, solveLowDegree4ObstructionTable adj links cost = some E →
        let F := edgeListToSym2Finset adj.length E
        IsFeasibleObstructionCover inst F ∧
        coverListCostTable cost E = coverCost inst F ∧
        ∀ F', IsFeasibleObstructionCover inst F' → coverCost inst F ≤ coverCost inst F' := by
  refine ⟨computableInPolyTime_solveLowDegree4ObstructionTable,
    fun adj links cost hd hno5 hdeg2 => ?_⟩
  have h := solveLowDegree4ObstructionTable_spec adj links cost hd hno5 hdeg2
  exact ⟨h.1, fun E hE => let ⟨_, _, hc, hf, ho⟩ := h.2 E hE; ⟨hf, hc, ho⟩⟩


end Papers.arxiv_2311_17010
