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


public import Papers.arxiv_2311_17010.Obstructions
public import Papers.arxiv_2311_17010.PolyTimeLowDegEq
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Table-Level End-to-End `3/2`-Approximation and Feasibility Checker Correspondence

Proves exact correspondence for the end-to-end table-level `3/2`-approximation algorithms
(`solve4ObstructionApproxTable`, `solveNodeConnAug4ApproxTable`) and polynomial-time feasibility
verifier (`checkFeasibleNodeConnAug4`) in `PolyTimeLowDeg.lean`, bridging `(n - 4)`-Node-
Connectivity Augmentation tables to `NodeConnAugInstance 4` via graph complementation.

## Main results

* `Papers.arxiv_2311_17010.solve4ObstructionApproxTable_spec`: exact `3/2`-approximation
  specification on table-level `4`-obstruction instances.
* `Papers.arxiv_2311_17010.solveNodeConnAug4ApproxTable_spec`: exact `3/2`-approximation
  specification on table-level `(n - 4)`-Node-Connectivity Augmentation instances.
* `Papers.arxiv_2311_17010.checkFeasibleNodeConnAug4_iff`: equivalence between
  `checkFeasibleNodeConnAug4` and `IsFeasibleNodeConnAug`.
-/

public section

namespace Papers.arxiv_2311_17010

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Cast Transport and End-to-End `3/2`-Approximation Specification -/

private lemma obstructionInst_cast_transport {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (I₁ : ObstructionCoverInstance 4) (I₂ : ObstructionCoverInstance 4)
    (h1 : I₁.n = n₁) (h2 : I₂.n = n₂)
    [d1 : DecidableRel I₁.graph.Adj] [d2 : DecidableRel I₂.graph.Adj]
    (hG : ∀ x y : Fin I₁.n, I₁.graph.Adj x y ↔
      I₂.graph.Adj (x.cast (by omega)) (y.cast (by omega)))
    (hL : ∀ x y : Fin I₁.n, s(x, y) ∈ I₁.links ↔
      s(x.cast (by omega), y.cast (by omega)) ∈ I₂.links)
    (hC : ∀ x y : Fin I₁.n, I₁.cost s(x, y) =
      I₂.cost s(x.cast (by omega), y.cast (by omega))) :
    ((∀ comp ∈ (findChainDecompositionData I₂.graph).1, componentDegree I₂.graph comp.verts ≤ 2) →
      ∀ comp ∈ (findChainDecompositionData I₁.graph).1, componentDegree I₁.graph comp.verts ≤ 2) ∧
    (∀ F : Finset (Sym2 (Fin I₁.n)),
      (IsFeasibleObstructionCover I₁ F ↔
        IsFeasibleObstructionCover I₂ (F.image (Sym2.map (Fin.cast (by omega))))) ∧
      coverCost I₁ F = coverCost I₂ (F.image (Sym2.map (Fin.cast (by omega))))) ∧
    (∀ F : Finset (Sym2 (Fin I₂.n)),
      ∃ F' : Finset (Sym2 (Fin I₁.n)),
        F'.image (Sym2.map (Fin.cast (by omega))) = F) := by
  rcases I₁ with ⟨n₁', hd₁, G₁, hno₁, L₁, hl₁, c₁⟩
  rcases I₂ with ⟨n₂', hd₂, G₂, hno₂, L₂, hl₂, c₂⟩
  dsimp only at h1 h2; subst h1; subst h2; subst hn
  have hGeq : G₁ = G₂ := SimpleGraph.ext (funext fun x => funext fun y => propext (hG x y))
  have hLeq : L₁ = L₂ := by
    ext e; refine Sym2.ind (fun x y => ?_) e; exact hL x y
  have hCeq : c₁ = c₂ := funext fun e => Sym2.ind (fun x y => hC x y) e
  subst hGeq; subst hLeq; subst hCeq
  obtain rfl : d1 = d2 := Subsingleton.elim _ _
  refine ⟨id, fun F => ?_, fun F => ⟨F, by simp [Finset.image_id]⟩⟩
  simp [Finset.image_id]

/-- Exact `3/2`-approximation specification of `solve4ObstructionApproxTable` on any valid
`4`-Obstruction Covering table instance. -/
theorem solve4ObstructionApproxTable_spec (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B) :
    let inst := tableObstructionInst adj links cost hd hno5
    (solve4ObstructionApproxTable adj links cost = none ↔
      ¬ ∃ opt, IsFeasibleObstructionCover inst opt) ∧
    ∀ E, solve4ObstructionApproxTable adj links cost = some E →
      (∀ e ∈ E, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 < e.2) ∧
      (E.map fun e => s(e.1, e.2)).Nodup ∧
      coverListCostTable cost E = coverCost inst (edgeListToSym2Finset adj.length E) ∧
      IsFeasibleObstructionCover inst (edgeListToSym2Finset adj.length E) ∧
      ∀ opt, IsFeasibleObstructionCover inst opt →
        2 * coverCost inst (edgeListToSym2Finset adj.length E) ≤ 3 * coverCost inst opt := by
  set inst := tableObstructionInst adj links cost hd hno5
  have hred := lemma_reducedegrees inst
  have hpc_eq := computePartialCoverTable_eq adj links cost hd hno5
  simp only [solve4ObstructionApproxTable_apply]
  cases hpc : computePartialCoverTable adj links cost with
  | none =>
    simp only [Option.bind_none, true_iff, reduceCtorEq, false_imp_iff, implies_true, and_true]
    exact hred.1 (by rw [← hpc_eq, hpc]; rfl)
  | some F₁T =>
    simp only [Option.bind_some]
    set F₁ := edgeListToSym2Finset adj.length F₁T
    have hpc_spec : computePartialCover inst = some F₁ := by rw [← hpc_eq, hpc]; rfl
    obtain ⟨hF1_sub, hF1_half, hF1_deg2, hF1_opt, hF1_lift⟩ := hred.2 F₁ hpc_spec
    have hF1_dom : ∀ e ∈ F₁T, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2 := by
      have hpc' := hpc; simp only [computePartialCoverTable_eq_map] at hpc'
      cases hs : solveNEdgeCoverTable _ _ _ with
      | none => rw [hs] at hpc'; cases hpc'
      | some pairs =>
        rw [hs, Option.map_some, Option.some.injEq] at hpc'
        intro e he; rw [← hpc'] at he
        split_ifs at he
        · have h := (canonicalizeEdges_dom_nd adj.length _).1 e he; exact ⟨h.1, h.2.1, by omega⟩
        · have h := (canonicalizeEdges_dom_nd adj.length _).1 e he; exact ⟨h.1, h.2.1, by omega⟩
    obtain ⟨hlen, hno5', hadj_iff, hlinks_iff, hcost_eq⟩ :=
      reducedInstanceTable_spec adj links cost hd hno5 F₁T
        (fun e he => ⟨(hF1_dom e he).1, (hF1_dom e he).2.1⟩)
    set red := reducedInstanceTable adj links cost F₁T
    set inst'' := tableObstructionInst red.1 red.2.1 red.2.2 (by omega) hno5'
    have htr := obstructionInst_cast_transport hlen inst'' (reducedInstance inst F₁) rfl rfl
      hadj_iff hlinks_iff hcost_eq
    have hdeg2'' := htr.1 hF1_deg2
    have hlow := solveLowDegree4ObstructionTable_spec red.1 red.2.1 red.2.2 (by omega) hno5' hdeg2''
    cases hsol2 : solveLowDegree4ObstructionTable red.1 red.2.1 red.2.2 with
    | none =>
      simp only [Option.map_none, true_iff, reduceCtorEq, false_imp_iff, implies_true, and_true]
      rintro ⟨opt, hopt⟩
      obtain ⟨opt'', hopt'', _⟩ := hF1_opt opt hopt
      obtain ⟨opt'', hcast⟩ := htr.2.2 opt''
      exact hlow.1.mp hsol2 ⟨opt'', (htr.2.1 opt'').1.mpr (hcast ▸ hopt'')⟩
    | some F₂T =>
      simp only [Option.map_some, reduceCtorEq, false_iff, not_not, Option.some.injEq]
      obtain ⟨hF2_dom, _, _, hF2_feas, hF2_opt⟩ := hlow.2 F₂T hsol2
      have hF2_cast_feas : IsFeasibleObstructionCover (reducedInstance inst F₁)
          ((edgeListToSym2Finset red.1.length F₂T).image (Sym2.map (Fin.cast hlen))) :=
        (htr.2.1 _).1.mp hF2_feas
      have hF2_dom2 : ∀ e ∈ F₂T, e.1 < 2 * adj.length ∧ e.2 < 2 * adj.length ∧
          (if e.1 < adj.length then e.1 else e.1 - adj.length) ≠
          (if e.2 < adj.length then e.2 else e.2 - adj.length) := by
        intro e he
        have hdm := hF2_dom e he
        have hmem2 : s(⟨e.1, hdm.1⟩, ⟨e.2, hdm.2.1⟩) ∈ edgeListToSym2Finset red.1.length F₂T := by
          simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap]
          exact ⟨e, he, by simp [hdm.1, hdm.2.1]⟩
        have hadj'' := inst''.links_subset_edges _
          (((isFeasibleObstructionCover_iff inst'' _).mp hF2_feas).1 hmem2)
        have hadj_red := (hadj_iff ⟨e.1, hdm.1⟩ ⟨e.2, hdm.2.1⟩).mp hadj''
        have hproj_adj : inst.graph.Adj (projVert (Fin.cast hlen ⟨e.1, hdm.1⟩))
            (projVert (Fin.cast hlen ⟨e.2, hdm.2.1⟩)) := hadj_red.1
        have hne_proj : (projVert (Fin.cast hlen ⟨e.1, hdm.1⟩)).1 ≠
            (projVert (Fin.cast hlen ⟨e.2, hdm.2.1⟩)).1 :=
          Fin.val_ne_of_ne (inst.graph.ne_of_adj hproj_adj)
        refine ⟨by omega, by omega, ?_⟩
        simp only [projVert_eq, Fin.val_cast] at hne_proj
        split_ifs at hne_proj ⊢ <;> exact hne_proj
      have hF2_img_eq : (edgeListToSym2Finset red.1.length F₂T).image (Sym2.map (Fin.cast hlen)) =
          edgeListToSym2Finset (2 * adj.length) F₂T := by
        ext s; refine Sym2.ind (fun u v => ?_) s
        simp only [Finset.mem_image, edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap]
        constructor
        · rintro ⟨s', ⟨e, he, hs'⟩, hEq⟩
          have hdm := hF2_dom e he
          simp only [hdm.1, hdm.2.1, and_self, ↓reduceDIte, Option.some.injEq] at hs'
          subst hs'
          refine ⟨e, he, ?_⟩
          rw [dite_eq_left ⟨by omega, by omega⟩]
          exact congrArg some hEq
        · rintro ⟨e, he, hs⟩
          have hdm := hF2_dom e he
          simp only [show e.1 < 2 * adj.length by omega, show e.2 < 2 * adj.length by omega,
            and_self, ↓reduceDIte, Option.some.injEq] at hs
          refine ⟨s(⟨e.1, hdm.1⟩, ⟨e.2, hdm.2.1⟩), ⟨e, he, by simp [hdm.1, hdm.2.1]⟩, ?_⟩
          simpa using hs
      have hlifted_eq := liftReducedCoverTable_eq adj links cost hd hno5 F₁T F₂T hF1_dom hF2_dom2
      rw [← hF2_img_eq] at hlifted_eq
      obtain ⟨hlift_feas0, hlift_cost0⟩ := hF1_lift _ hF2_cast_feas
      have hlift_feas : IsFeasibleObstructionCover inst
          (edgeListToSym2Finset adj.length (liftReducedCoverTable adj.length F₁T F₂T)) :=
        hlifted_eq.symm ▸ hlift_feas0
      have hlift_cost : coverCost inst
          (edgeListToSym2Finset adj.length (liftReducedCoverTable adj.length F₁T F₂T)) ≤
          coverCost (reducedInstance inst F₁)
            ((edgeListToSym2Finset red.1.length F₂T).image (Sym2.map (Fin.cast hlen))) +
          coverCost inst F₁ :=
        hlifted_eq.symm ▸ hlift_cost0
      refine ⟨⟨_, hlift_feas⟩, fun E hE => ?_⟩
      subst hE
      have hcan : (∀ e ∈ liftReducedCoverTable adj.length F₁T F₂T,
            e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 < e.2) ∧
          ((liftReducedCoverTable adj.length F₁T F₂T).map fun e => s(e.1, e.2)).Nodup :=
        canonicalizeEdges_dom_nd adj.length _
      have hcost_E : coverListCostTable cost (liftReducedCoverTable adj.length F₁T F₂T) =
          coverCost inst
            (edgeListToSym2Finset adj.length (liftReducedCoverTable adj.length F₁T F₂T)) :=
        coverListCostTable_eq adj links cost hd hno5 _
          (fun e he => ⟨(hcan.1 e he).1, (hcan.1 e he).2.1⟩) hcan.2
      refine ⟨hcan.1, hcan.2, hcost_E, hlift_feas, fun opt hopt => ?_⟩
      obtain ⟨opt'', hopt''_feas, hopt''_cost⟩ := hF1_opt opt hopt
      obtain ⟨opt''_pre, hpre_eq⟩ := htr.2.2 opt''
      have hpre_feas : IsFeasibleObstructionCover inst'' opt''_pre :=
        (htr.2.1 opt''_pre).1.mpr (hpre_eq ▸ hopt''_feas)
      have hF2_le : coverCost (reducedInstance inst F₁)
          ((edgeListToSym2Finset red.1.length F₂T).image (Sym2.map (Fin.cast hlen))) ≤
          coverCost inst opt := by
        rw [← (htr.2.1 _).2]
        have h1 := hF2_opt opt''_pre hpre_feas
        rw [(htr.2.1 opt''_pre).2, hpre_eq] at h1
        exact h1.trans hopt''_cost
      have hhalf := hF1_half opt hopt
      change 2 * coverCost inst _ ≤ 3 * coverCost inst opt
      omega

/-! ### Complement Bridge and `(n - 4)`-Node-Connectivity Augmentation Table Specification -/

/-- Construct a `NodeConnAugInstance 4` from adjacency table `base`, link table `links`, and cost
table `cost` when `4 ≤ base.length` and `tableSimpleGraph base` is `(n - 4)`-vertex-connected. -/
abbrev tableNodeConnAugInst (base links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ base.length)
    (hconn : (tableSimpleGraph base).IsVertexConnected (base.length - 4)) :
    NodeConnAugInstance 4 where
  n := base.length
  hd := hd
  base := tableSimpleGraph base
  base_connected := hconn
  links := (tableSimpleGraph base)ᶜ.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => tabLink (complAdjTable base) links u.1 v.1,
      fun u v => by
        apply Bool.eq_iff_iff.mpr
        simp only [tabLink_eq, cAdj_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq]
        tauto⟩ e = true
  links_subset_compl := fun e he => SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
  cost := Sym2.lift ⟨fun u v => symNatCostAt cost u.1 v.1,
    fun u v => by dsimp only [symNatCostAt_eq]; rw [min_comm, max_comm]⟩

/-- `complAdjTable base` has length `base.length` and represents `(tableSimpleGraph base)ᶜ`. -/
theorem complAdjTable_spec (base : List (List Bool)) :
    ∃ hlen : (complAdjTable base).length = base.length,
      ∀ u v : Fin (complAdjTable base).length,
        (tableSimpleGraph (complAdjTable base)).Adj u v ↔
          (tableSimpleGraph base)ᶜ.Adj (u.cast hlen) (v.cast hlen) := by
  have hlen : (complAdjTable base).length = base.length := by simp [complAdjTable_apply]
  refine ⟨hlen, fun u v => ?_⟩
  have hu : u.1 < base.length := by omega
  have hv : v.1 < base.length := by omega
  have hat : ∀ x y : Fin (complAdjTable base).length,
      adjAt (complAdjTable base) x.1 y.1 = (decide (x.1 ≠ y.1) && !(cAdj base x.1 y.1)) := by
    intro x y
    have hx : x.1 < base.length := by omega
    have hy : y.1 < base.length := by omega
    simp only [adjAt_eq, complAdjTable_apply, getD_map_range _ _ _ _ hx, getD_map_range _ _ _ _ hy]
  simp only [tableSimpleGraph_adj, SimpleGraph.compl_adj, hat, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, decide_eq_true_eq, ne_eq, Fin.ext_iff, Fin.val_cast]
  have hsym : cAdj base v.1 u.1 = cAdj base u.1 v.1 := by
    apply Bool.eq_iff_iff.mpr
    simp only [cAdj_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq]
    tauto
  have hc := cAdj_iff base (u.cast hlen) (v.cast hlen)
  simp only [tableSimpleGraph_adj, ne_eq, Fin.ext_iff, Fin.val_cast] at hc
  rw [hsym, hc]
  tauto

private lemma edgeListToSym2Finset_image_cast {n₁ n₂ : ℕ} (hlen : n₁ = n₂) (E : List (ℕ × ℕ)) :
    (edgeListToSym2Finset n₁ E).image (Sym2.map (Fin.cast hlen)) = edgeListToSym2Finset n₂ E := by
  subst hlen
  have h : Sym2.map (Fin.cast rfl : Fin n₁ → Fin n₁) = id := by
    funext s; refine Sym2.ind (fun _ _ => rfl) s
  rw [h, Finset.image_id]

private lemma no_obstruction5_compl (base links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ base.length)
    (hconn : (tableSimpleGraph base).IsVertexConnected (base.length - 4)) :
    ∀ A B : Finset (Fin (complAdjTable base).length),
      ¬ IsObstruction (tableSimpleGraph (complAdjTable base)) 5 A B := by
  set inst := tableNodeConnAugInst base links cost hd hconn
  obtain ⟨hlen, hadj_compl⟩ := complAdjTable_spec base
  set hobsInst := toObstructionCover (by omega : 2 ≤ 4) inst
  have hlen' : (complAdjTable base).length = hobsInst.n := hlen
  intro A B hobs
  refine hobsInst.no_larger_obstruction (A.image (Fin.cast hlen')) (B.image (Fin.cast hlen')) ?_
  obtain ⟨hA, hB, hdisj, hcard, hbip⟩ := hobs
  refine ⟨hA.image _, hB.image _, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro x hxA hxB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp hxB
    have hab : a = b := Fin.cast_injective hlen' hEq.symm
    subst hab; exact Finset.disjoint_left.mp hdisj ha hb
  · have hci : Function.Injective (Fin.cast hlen') := Fin.cast_injective hlen'
    rw [Finset.card_image_of_injective A hci, Finset.card_image_of_injective B hci]
    exact hcard
  · intro a ha b hb
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    exact (hadj_compl a' b').mp (hbip a' ha' b' hb')

/-- Exact `3/2`-approximation specification of `solveNodeConnAug4ApproxTable`. -/
theorem solveNodeConnAug4ApproxTable_spec (base links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ base.length)
    (hconn : (tableSimpleGraph base).IsVertexConnected (base.length - 4)) :
    let inst := tableNodeConnAugInst base links cost hd hconn
    (solveNodeConnAug4ApproxTable base links cost = none ↔ ¬ ∃ opt, IsFeasibleAug inst opt) ∧
    ∀ E, solveNodeConnAug4ApproxTable base links cost = some E →
      (∀ e ∈ E, e.1 < base.length ∧ e.2 < base.length ∧ e.1 < e.2) ∧
      (E.map fun e => s(e.1, e.2)).Nodup ∧
      coverListCostTable cost E = augCost inst (edgeListToSym2Finset base.length E) ∧
      IsFeasibleAug inst (edgeListToSym2Finset base.length E) ∧
      ∀ opt, IsFeasibleAug inst opt →
        2 * augCost inst (edgeListToSym2Finset base.length E) ≤ 3 * augCost inst opt := by
  set inst := tableNodeConnAugInst base links cost hd hconn
  obtain ⟨hlen, hadj_compl⟩ := complAdjTable_spec base
  set hobsInst := toObstructionCover (by omega : 2 ≤ 4) inst
  have hno5_compl := no_obstruction5_compl base links cost hd hconn
  set instC := tableObstructionInst (complAdjTable base) links cost (by omega) hno5_compl
  have hlinks_iff : ∀ x y : Fin (complAdjTable base).length,
      s(x, y) ∈ instC.links ↔ s(x.cast hlen, y.cast hlen) ∈ hobsInst.links := by
    intro x y
    rw [mem_tableObstructionInst_links_iff]
    change _ ↔ s(x.cast hlen, y.cast hlen) ∈ (tableSimpleGraph base)ᶜ.edgeFinset.filter _
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk, Fin.val_cast]
    constructor
    · intro h
      refine ⟨(hadj_compl x y).mp ((cAdj_iff (complAdjTable base) x y).mp
        (Bool.and_eq_true _ _ |>.mp h).1), h⟩
    · exact fun h => h.2
  have hcost_eq : ∀ x y : Fin (complAdjTable base).length,
      instC.cost s(x, y) = hobsInst.cost s(x.cast hlen, y.cast hlen) := by
    intro x y; rfl
  classical
  have htr := obstructionInst_cast_transport hlen instC hobsInst rfl rfl
    hadj_compl hlinks_iff hcost_eq
  have hspec := solve4ObstructionApproxTable_spec (complAdjTable base) links cost (by omega)
    hno5_compl
  have hlen' : (complAdjTable base).length = hobsInst.n := hlen
  have hedge_cast : ∀ E : List (ℕ × ℕ),
      (edgeListToSym2Finset (complAdjTable base).length E).image (Sym2.map (Fin.cast hlen')) =
        edgeListToSym2Finset base.length E := edgeListToSym2Finset_image_cast hlen'
  simp only [solveNodeConnAug4ApproxTable_apply]
  refine ⟨?_, fun E hE => ?_⟩
  · rw [hspec.1]
    constructor
    · rintro hno ⟨opt, hopt⟩
      obtain ⟨opt', hopt'_eq⟩ := htr.2.2 opt
      refine hno ⟨opt', (htr.2.1 opt').1.mpr ?_⟩
      rw [hopt'_eq]
      exact (isFeasibleAug_iff_isFeasibleObstructionCover (by omega) inst opt).mp hopt
    · rintro hno ⟨opt', hopt'⟩
      exact hno ⟨opt'.image (Sym2.map (Fin.cast hlen)),
        (isFeasibleAug_iff_isFeasibleObstructionCover (by omega) inst _).mpr
          ((htr.2.1 opt').1.mp hopt')⟩
  · obtain ⟨hdom, hnd, hcostE, hfeas, happrox⟩ := hspec.2 E hE
    have hfeas_aug : IsFeasibleAug inst (edgeListToSym2Finset base.length E) := by
      have h1 : IsFeasibleObstructionCover hobsInst (edgeListToSym2Finset base.length E) := by
        rw [← hedge_cast E]; exact (htr.2.1 _).1.mp hfeas
      exact (isFeasibleAug_iff_isFeasibleObstructionCover (by omega) inst _).mpr h1
    have hcost_eq_E : coverListCostTable cost E =
      augCost inst (edgeListToSym2Finset base.length E) := by
      have h1 : coverCost instC (edgeListToSym2Finset (complAdjTable base).length E) =
          coverCost hobsInst (edgeListToSym2Finset base.length E) := by
        rw [← hedge_cast E]; exact (htr.2.1 _).2
      rw [hcostE, h1, ← augCost_eq_coverCost (by omega) inst]
    refine ⟨fun e he => let h := hdom e he; ⟨by omega, by omega, h.2.2⟩, hnd, hcost_eq_E,
      hfeas_aug, fun opt hopt => ?_⟩
    obtain ⟨opt', hopt'_eq⟩ := htr.2.2 opt
    have hopt'_feas : IsFeasibleObstructionCover instC opt' :=
      (htr.2.1 opt').1.mpr (hopt'_eq ▸ (isFeasibleAug_iff_isFeasibleObstructionCover (by omega)
        inst opt).mp hopt)
    have hapx := happrox opt' hopt'_feas
    have hc1 : coverCost instC (edgeListToSym2Finset (complAdjTable base).length E) =
        augCost inst (edgeListToSym2Finset base.length E) := by
      have h1 := (htr.2.1 (edgeListToSym2Finset (complAdjTable base).length E)).2
      rw [hedge_cast E, ← augCost_eq_coverCost (by omega) inst] at h1; exact h1
    have hc2 : coverCost instC opt' = augCost inst opt := by
      have h1 := (htr.2.1 opt').2
      rw [hopt'_eq, ← augCost_eq_coverCost (by omega) inst] at h1; exact h1
    rw [hc1, hc2] at hapx
    exact hapx

/-- Exact equivalence between `checkFeasibleNodeConnAug4` and duplicate-free edge-list feasibility
for `(n - 4)`-Node-Connectivity Augmentation. -/
theorem checkFeasibleNodeConnAug4_iff (base links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ base.length)
    (hconn : (tableSimpleGraph base).IsVertexConnected (base.length - 4))
    (E : List (ℕ × ℕ)) :
    checkFeasibleNodeConnAug4 base links E = true ↔
      (∀ e ∈ E, e.1 < base.length ∧ e.2 < base.length ∧ e.1 ≠ e.2) ∧
      (E.map fun e => s(e.1, e.2)).Nodup ∧
      IsFeasibleAug (tableNodeConnAugInst base links cost hd hconn)
        (edgeListToSym2Finset base.length E) := by
  set inst := tableNodeConnAugInst base links cost hd hconn
  set g := complAdjTable base
  obtain ⟨hlen, hadj_compl⟩ := complAdjTable_spec base
  have hg_len : g.length = base.length := hlen
  set hobsInst := toObstructionCover (by omega : 2 ≤ 4) inst
  have hge4 : 4 ≤ g.length := by omega
  have hno5_compl : ∀ A B : Finset (Fin g.length), ¬ IsObstruction (tableSimpleGraph g) 5 A B :=
    no_obstruction5_compl base links cost hd hconn
  set instC := tableObstructionInst g links cost hge4 hno5_compl
  have hinstC_n : instC.n = g.length := rfl
  have hlinks_iff : ∀ x y : Fin g.length,
      s(x, y) ∈ instC.links ↔ s(x.cast hlen, y.cast hlen) ∈ hobsInst.links := by
    intro x y; rw [mem_tableObstructionInst_links_iff]
    change _ ↔ s(x.cast hlen, y.cast hlen) ∈ (tableSimpleGraph base)ᶜ.edgeFinset.filter _
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk, Fin.val_cast]
    exact ⟨fun h => ⟨(hadj_compl x y).mp ((cAdj_iff g x y).mp (Bool.and_eq_true _ _ |>.mp h).1), h⟩,
      fun h => h.2⟩
  classical
  have htr := obstructionInst_cast_transport hlen instC hobsInst rfl rfl
    hadj_compl hlinks_iff (fun _ _ => rfl)
  have hlen' : g.length = hobsInst.n := hlen
  have hedge_cast : (edgeListToSym2Finset g.length E).image (Sym2.map (Fin.cast hlen')) =
      edgeListToSym2Finset base.length E := edgeListToSym2Finset_image_cast hlen' E
  have hfeas_iff : IsFeasibleAug inst (edgeListToSym2Finset base.length E) ↔
      IsFeasibleObstructionCover instC (edgeListToSym2Finset g.length E) := by
    rw [isFeasibleAug_iff_isFeasibleObstructionCover (by omega) inst]
    change IsFeasibleObstructionCover hobsInst (edgeListToSym2Finset base.length E) ↔ _
    rw [← hedge_cast]
    exact (htr.2.1 _).1.symm
  rw [hfeas_iff, isFeasibleObstructionCover_four_iff instC]
  simp only [checkFeasibleNodeConnAug4_apply]
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  have hnd_sym2 :
      ((List.range E.length).all fun i =>
        (List.range E.length).all fun j =>
          let e₁ := E.getD i (0, 0)
          let e₂ := E.getD j (0, 0)
          (i == j) ||
            !((e₁.1 == e₂.1 && e₁.2 == e₂.2) || (e₁.1 == e₂.2 && e₁.2 == e₂.1))) = true ↔
      (E.map fun e => s(e.1, e.2)).Nodup := by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, Bool.and_eq_true, not_or]
    rw [List.nodup_iff_injective_getElem]
    constructor
    · intro h i j hEq
      have hi : i.1 < E.length := by simpa using i.2
      have hj : j.1 < E.length := by simpa using j.2
      simp only [List.getElem_map, Sym2.eq_iff] at hEq
      have h' := h i.1 hi j.1 hj
      rw [getD_eq_getElem_of_lt _ _ _ hi, getD_eq_getElem_of_lt _ _ _ hj] at h'
      rcases h' with heq | ⟨h1, h2⟩
      · exact Fin.ext heq
      · rcases hEq with hEq | hEq <;> [exact absurd hEq h1; exact absurd hEq h2]
    · intro h i hi j hj
      rw [getD_eq_getElem_of_lt _ _ _ hi, getD_eq_getElem_of_lt _ _ _ hj]
      by_cases hij : i = j
      · exact Or.inl hij
      · right
        have hne : s(E[i].1, E[i].2) ≠ s(E[j].1, E[j].2) := fun hEq => by
          have hfin : (⟨i, by simpa using hi⟩ : Fin (E.map fun e => s(e.1, e.2)).length) =
              ⟨j, by simpa using hj⟩ := h (by simpa only [List.getElem_map] using hEq)
          exact hij (congrArg Fin.val hfin)
        rw [ne_eq, Sym2.eq_iff, not_or] at hne
        exact hne
  constructor
  · rintro ⟨⟨⟨hE_all, hnd_cond⟩, hdeg3⟩, hsq4⟩
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hE_all
    simp only [List.all_eq_true, List.mem_range] at hdeg3 hsq4
    have hdom : ∀ e ∈ E, e.1 < base.length ∧ e.2 < base.length ∧ e.1 ≠ e.2 := by
      intro e he
      obtain ⟨⟨h1, h2⟩, hlk⟩ := hE_all e he
      have hne : e.1 ≠ e.2 := by
        have h1' := (Bool.and_eq_true _ _ |>.mp hlk).1
        exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1').1
      exact ⟨h1, h2, hne⟩
    have hdomG : ∀ e ∈ E, e.1 < g.length ∧ e.2 < g.length := fun e he => by
      have h := hdom e he; exact ⟨by omega, by omega⟩
    refine ⟨hdom, hnd_sym2.mp hnd_cond, ?_, ?_, ?_⟩
    · intro s hs
      simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap] at hs
      obtain ⟨e, he, hse⟩ := hs; have hd' := hdomG e he
      simp only [hd'.1, hd'.2, and_self, ↓reduceDIte, Option.some.injEq] at hse; subst hse
      exact (mem_tableObstructionInst_links_iff g links cost (by omega) hno5_compl _ _).mpr
        (hE_all e he).2
    · intro v hdv
      have hv := hdeg3 v.1 (by omega)
      have hd_eq : (tabDeg g v.1 == 3) = true := by
        rw [beq_iff_eq, tabDeg_eq g v]; exact hdv
      rw [ite_eq_left hd_eq] at hv
      obtain ⟨e, he, hve⟩ := List.any_eq_true.mp hv
      have hd' := hdomG e he
      refine ⟨s(⟨e.1, hd'.1⟩, ⟨e.2, hd'.2⟩), ?_, ?_⟩
      · simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap]
        exact ⟨e, he, by simp [hd'.1, hd'.2]⟩
      · rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hve; rw [Sym2.mem_iff]
        rcases hve with h1 | h2
        · exact Or.inl (Fin.ext h1.symm)
        · exact Or.inr (Fin.ext h2.symm)
    · intro a b c d hsq
      have hres := hsq4 a.1 (by omega) b.1 (by omega) c.1 (by omega) d.1 (by omega)
      have hcond : (decide (a.1 ≠ b.1) && decide (a.1 ≠ c.1) && decide (a.1 ≠ d.1) &&
          decide (b.1 ≠ c.1) && decide (b.1 ≠ d.1) && decide (c.1 ≠ d.1) &&
          cAdj g a.1 b.1 && cAdj g b.1 c.1 && cAdj g c.1 d.1 && cAdj g d.1 a.1) = true := by
        rcases hsq with ⟨hnd4, hab, hbc, hcd, hda⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true] at hnd4
        rcases hnd4 with ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩
        have hv1 : a.1 ≠ b.1 := fun h => h1 (Fin.ext h)
        have hv2 : a.1 ≠ c.1 := fun h => h2 (Fin.ext h)
        have hv3 : a.1 ≠ d.1 := fun h => h3 (Fin.ext h)
        have hv4 : b.1 ≠ c.1 := fun h => h4 (Fin.ext h)
        have hv5 : b.1 ≠ d.1 := fun h => h5 (Fin.ext h)
        have hv6 : c.1 ≠ d.1 := fun h => h6 (Fin.ext h)
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩, hv5⟩, hv6⟩,
          (cAdj_iff g a b).mpr hab⟩, (cAdj_iff g b c).mpr hbc⟩,
          (cAdj_iff g c d).mpr hcd⟩, (cAdj_iff g d a).mpr hda⟩
      rw [ite_eq_left hcond] at hres
      simp only [Bool.or_eq_true] at hres
      have e1 := edgeInListBool_iff E hdomG a b
      have e2 := edgeInListBool_iff E hdomG b c
      have e3 := edgeInListBool_iff E hdomG c d
      have e4 := edgeInListBool_iff E hdomG d a
      rcases hres with ((h' | h') | h') | h'
      · exact Or.inl (e1.mp h')
      · exact Or.inr (Or.inl (e2.mp h'))
      · exact Or.inr (Or.inr (Or.inl (e3.mp h')))
      · exact Or.inr (Or.inr (Or.inr (e4.mp h')))
  · rintro ⟨hdom, hnd, hsub, hdeg3, hsq4⟩
    have hdomG : ∀ e ∈ E, e.1 < g.length ∧ e.2 < g.length := fun e he => by
      have h := hdom e he; exact ⟨by omega, by omega⟩
    refine ⟨⟨⟨?_, hnd_sym2.mpr hnd⟩, ?_⟩, ?_⟩
    · simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      intro e he
      have hde := hdom e he
      have hmem : s(⟨e.1, by omega⟩, ⟨e.2, by omega⟩) ∈ edgeListToSym2Finset g.length E := by
        simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap]
        exact ⟨e, he, by simp [show e.1 < g.length by omega, show e.2 < g.length by omega]⟩
      exact ⟨⟨hde.1, hde.2.1⟩,
        (mem_tableObstructionInst_links_iff g links cost (by omega) hno5_compl _ _).mp (hsub hmem)⟩
    · simp only [List.all_eq_true, List.mem_range]
      intro v hv
      by_cases hd3 : (tabDeg g v == 3) = true
      · rw [ite_eq_left hd3]
        have hvG : v < g.length := by omega
        have hdv : instC.graph.degree ⟨v, hvG⟩ = 3 := by
          rw [← tabDeg_eq g ⟨v, hvG⟩]; exact beq_iff_eq.mp hd3
        obtain ⟨e, heF, hve⟩ := hdeg3 ⟨v, hvG⟩ hdv
        simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap] at heF
        obtain ⟨p, hp, hsp⟩ := heF; have hdp := hdomG p hp
        simp only [hdp.1, hdp.2, and_self, ↓reduceDIte, Option.some.injEq] at hsp; subst hsp
        refine List.any_eq_true.mpr ⟨p, hp, ?_⟩
        rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
        rcases Sym2.mem_iff.mp hve with h1 | h2
        · exact Or.inl (congrArg Fin.val h1).symm
        · exact Or.inr (congrArg Fin.val h2).symm
      · rw [ite_eq_right hd3]
    · simp only [List.all_eq_true, List.mem_range]
      intro a ha b hb c hc d hd'
      by_cases hcond : (decide (a ≠ b) && decide (a ≠ c) && decide (a ≠ d) &&
          decide (b ≠ c) && decide (b ≠ d) && decide (c ≠ d) &&
          cAdj g a b && cAdj g b c && cAdj g c d && cAdj g d a) = true
      · rw [ite_eq_left hcond]
        have haG : a < g.length := by omega
        have hbG : b < g.length := by omega
        have hcG : c < g.length := by omega
        have hdG : d < g.length := by omega
        have hsq : IsSquare instC.graph ⟨a, haG⟩ ⟨b, hbG⟩ ⟨c, hcG⟩ ⟨d, hdG⟩ := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hab⟩, hbc⟩, hcd⟩, hda⟩
          refine ⟨?_, (cAdj_iff g ⟨a, haG⟩ ⟨b, hbG⟩).mp hab,
            (cAdj_iff g ⟨b, hbG⟩ ⟨c, hcG⟩).mp hbc, (cAdj_iff g ⟨c, hcG⟩ ⟨d, hdG⟩).mp hcd,
            (cAdj_iff g ⟨d, hdG⟩ ⟨a, haG⟩).mp hda⟩
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true, Fin.ext_iff]
          exact ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩
        have hcov := hsq4 ⟨a, haG⟩ ⟨b, hbG⟩ ⟨c, hcG⟩ ⟨d, hdG⟩ hsq
        simp only [Bool.or_eq_true]
        have hab := edgeInListBool_iff E hdomG ⟨a, haG⟩ ⟨b, hbG⟩
        have hbc := edgeInListBool_iff E hdomG ⟨b, hbG⟩ ⟨c, hcG⟩
        have hcd := edgeInListBool_iff E hdomG ⟨c, hcG⟩ ⟨d, hdG⟩
        have hda := edgeInListBool_iff E hdomG ⟨d, hdG⟩ ⟨a, haG⟩
        rcases hcov with h' | h' | h' | h'
        · exact Or.inl (Or.inl (Or.inl (hab.mpr h')))
        · exact Or.inl (Or.inl (Or.inr (hbc.mpr h')))
        · exact Or.inl (Or.inr (hcd.mpr h'))
        · exact Or.inr (hda.mpr h')
      · rw [ite_eq_right hcond]

/-- Any edge list accepted by `checkFeasibleNodeConnAug4` has length at most `n * n` and every
endpoint strictly below `n`, with `coverListCostTable` matching `augCost`. -/
theorem checkFeasibleNodeConnAug4_props (base links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ base.length)
    (hconn : (tableSimpleGraph base).IsVertexConnected (base.length - 4))
    (E : List (ℕ × ℕ)) (h : checkFeasibleNodeConnAug4 base links E = true) :
    E.length ≤ base.length * base.length ∧
    (∀ e ∈ E, e.1 < base.length ∧ e.2 < base.length) ∧
    coverListCostTable cost E =
      augCost (tableNodeConnAugInst base links cost hd hconn)
        (edgeListToSym2Finset base.length E) := by
  obtain ⟨hdom, hnd, _⟩ := (checkFeasibleNodeConnAug4_iff base links cost hd hconn E).mp h
  have hlen_le : E.length ≤ base.length * base.length := by
    have hinj : Function.Injective (fun i : Fin E.length =>
        ((⟨(E[i]).1, (hdom E[i] (List.getElem_mem i.2)).1⟩ : Fin base.length),
         (⟨(E[i]).2, (hdom E[i] (List.getElem_mem i.2)).2.1⟩ : Fin base.length))) := by
      intro i j hEq
      have h1 : (E[i]).1 = (E[j]).1 := congrArg (fun p => p.1.1) hEq
      have h2 : (E[i]).2 = (E[j]).2 := congrArg (fun p => p.2.1) hEq
      have hs : (E.map fun e => s(e.1, e.2))[i.1]'(by simp) =
          (E.map fun e => s(e.1, e.2))[j.1]'(by simp) := by
        simp only [List.getElem_map]
        exact congrArg₂ Sym2.mk h1 h2
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hs)
    have hcard := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_fin, Fintype.card_prod] using hcard
  have hcost_aux : ∀ (L : List (ℕ × ℕ)),
      (∀ e ∈ L, e.1 < base.length ∧ e.2 < base.length) →
      (L.map fun e => s(e.1, e.2)).Nodup →
      coverListCostTable cost L =
        augCost (tableNodeConnAugInst base links cost hd hconn)
          (edgeListToSym2Finset base.length L) := by
    intro L; induction L with
    | nil => intro _ _; simp [coverListCostTable_apply, augCost_eq_sum, edgeListToSym2Finset_eq]
    | cons a r ihr =>
      intro hL_dom hL_nd
      have ha := hL_dom a List.mem_cons_self
      obtain ⟨ha_not, hr_nd⟩ := List.nodup_cons.mp hL_nd
      have hcons' : edgeListToSym2Finset base.length (a :: r) =
          insert s(⟨a.1, ha.1⟩, ⟨a.2, ha.2⟩) (edgeListToSym2Finset base.length r) := by
        simp [edgeListToSym2Finset_eq, ha.1, ha.2]
      have hnot' : s(⟨a.1, ha.1⟩, ⟨a.2, ha.2⟩) ∉ edgeListToSym2Finset base.length r := by
        intro hm; simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap] at hm
        obtain ⟨f, hf, hsf⟩ := hm; have hfd := hL_dom f (List.mem_cons_of_mem a hf)
        simp only [hfd.1, hfd.2, and_self, ↓reduceDIte, Option.some.injEq, Sym2.eq_iff,
          Fin.ext_iff] at hsf
        exact ha_not (List.mem_map.mpr ⟨f, hf, by rw [Sym2.eq_iff]; exact hsf⟩)
      simp only [coverListCostTable_apply]
      rw [List.map_cons, List.sum_cons, hcons', augCost_eq_sum, Finset.sum_insert hnot']
      exact congrArg (symNatCostAt cost a.1 a.2 + ·)
        (ihr (fun f hf => hL_dom f (List.mem_cons_of_mem a hf)) hr_nd)
  exact ⟨hlen_le, fun e he => ⟨(hdom e he).1, (hdom e he).2.1⟩,
    hcost_aux E (fun e he => ⟨(hdom e he).1, (hdom e he).2.1⟩) hnd⟩

end Papers.arxiv_2311_17010
