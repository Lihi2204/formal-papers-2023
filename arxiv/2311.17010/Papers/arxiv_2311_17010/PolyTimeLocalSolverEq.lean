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


public import Papers.arxiv_2311_17010.PolyTimeLocalSmallEq
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Exact Correspondence for Table-Level Ladder and Unified Local Component Solver

Proves exact correspondence between the table-level ladder dynamic program
`optLocalCoverLadderTable` and unified solver `optLocalCoverTable` / `optLocalCostTable`
(`PolyTimeLocalSolver.lean`) and the graph-level exact solver `optLocalCover` / `optLocalCost`
(`LocalComponentSolver.lean`, `LowDegreeSolverAux.lean`).

## Main results

* `Papers.arxiv_2311_17010.optLocalCoverTable_spec`: exact feasibility, optimality, and cost
  correspondence of `optLocalCoverTable`.
* `Papers.arxiv_2311_17010.optLocalCostTable_eq`: exact equality
  `optLocalCostTable adj links cost tc SL = optLocalCost inst c S`.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Exact Correspondence for `optLocalCoverLadderTable` -/

private lemma ladderDPBranch_congr_endList (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n))
    (u v : List (Fin inst.n)) (hu : 2 ≤ u.length) (hv : v.length = u.length)
    (eL₁ eL₂ : List (Sym2 (Fin inst.n))) (b0 blast : Bool)
    (heq : eL₁.toFinset = eL₂.toFinset) :
    ladderDPBranch inst c S u v hu hv eL₁ b0 blast =
      ladderDPBranch inst c S u v hu hv eL₂ b0 blast := by
  have hany : ∀ w : Fin inst.n,
      (eL₁.any fun e => decide (w ∈ e)) = (eL₂.any fun e => decide (w ∈ e)) := fun w => by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨e, he, hw⟩
      exact ⟨e, List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr he), hw⟩
    · rintro ⟨e, he, hw⟩
      exact ⟨e, List.mem_toFinset.mp (heq.symm ▸ List.mem_toFinset.mpr he), hw⟩
  simp only [ladderDPBranch_eq]
  simp only [heq, hany]

private lemma ladderDPBranch_go_eq_foldl (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n))
    (u v : List (Fin inst.n)) (hu : 2 ≤ u.length) (hv : v.length = u.length)
    (blast : Bool) (t0 : Fin 8 → Option (Finset (Sym2 (Fin inst.n)))) :
    ladderDPBranchGo inst c S u v hu hv blast 0 (by omega) t0 =
      (List.range (u.length - 1)).foldl
        (fun tbl i => if h : i + 1 < u.length then ladderDPStep inst c S u v hu hv blast i h tbl
          else tbl) t0 := by
  have haux : ∀ (d k : ℕ) (hk : k < u.length), u.length - 1 - k = d →
      ∀ tbl, ladderDPBranchGo inst c S u v hu hv blast k hk tbl =
        (List.range d).foldl (fun t j =>
          if h : k + j + 1 < u.length then ladderDPStep inst c S u v hu hv blast (k + j) h t
          else t) tbl := by
    intro d; induction d with
    | zero =>
      intro k hk hd tbl
      rw [ladderDPBranchGo_eq]
      have hnot : ¬ k + 1 < u.length := by omega
      simp [hnot]
    | succ d ih =>
      intro k hk hd tbl
      rw [ladderDPBranchGo_eq]
      have hlt : k + 1 < u.length := by omega
      simp only [hlt, ↓reduceDIte]
      rw [ih (k + 1) hlt (by omega), List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      simp only [Nat.add_zero, hlt, ↓reduceDIte]
      have hfn : (fun t j => if h : k + 1 + j + 1 < u.length then
            ladderDPStep inst c S u v hu hv blast (k + 1 + j) h t else t) =
          (fun t j => if h : k + (j + 1) + 1 < u.length then
            ladderDPStep inst c S u v hu hv blast (k + (j + 1)) h t else t) := by
        funext t j
        have heq : k + 1 + j = k + (j + 1) := by omega
        split_ifs with h1 h2
        · revert h1; rw [heq]; intro h1; rfl
        · omega
        · omega
        · rfl
      exact congrArg (fun f => (List.range d).foldl f
        (ladderDPStep inst c S u v hu hv blast k hlt tbl)) hfn
  have h0 := haux (u.length - 1) 0 (by omega) (by omega) t0
  rw [h0]
  refine congrArg (fun f => (List.range (u.length - 1)).foldl f t0)
    (funext fun t => funext fun j => ?_)
  split_ifs with h1 h2
  · revert h1; rw [Nat.zero_add]; intro h1; rfl
  · omega
  · omega
  · rfl

private lemma ladderDPBranchTable_sim (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (tc : TabComp) (hhex : tc.1 = false) (hge5 : 5 ≤ tc.2.1.length)
    (hlen : tc.2.2.length = tc.2.1.length)
    (htc_lt : ∀ x ∈ tabCompVerts tc, x < adj.length)
    (hc_val : (tabCompToChain adj.length tc).IsValid (tableSimpleGraph adj))
    (S : Finset (Fin adj.length)) (SL : List ℕ) (hSL : ∀ x : Fin adj.length, x.1 ∈ SL ↔ x ∈ S) :
    let inst := tableObstructionInst adj links cost hd hno5
    let u : List (Fin adj.length) :=
      tc.2.1.filterMap fun x => if h : x < adj.length then some ⟨x, h⟩ else none
    let v : List (Fin adj.length) :=
      tc.2.2.filterMap fun x => if h : x < adj.length then some ⟨x, h⟩ else none
    ∃ (hu2 : 2 ≤ u.length) (hvlen : v.length = u.length),
      5 ≤ u.length ∧
      let c := ChainComponent.ladder (u ++ v).toFinset u v
      let E_end := ladderEndLinksTable adj links tc.2.1 tc.2.2
      (∀ e ∈ E_end, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2) ∧
      edgeListToSym2Finset adj.length E_end =
        (ladderEndCandidates u v hu2 hvlen).toFinset ∩ internalLinks inst c ∧
      E_end.length ≤ 4 ∧
      ∀ (endMask : ℕ) (b0 blast : Bool),
        let eT := subOfMask4 E_end endMask
        let eS := ((ladderEndCandidates u v hu2 hvlen).filter fun e =>
          decide (e ∈ internalLinks inst c)).filter fun e =>
          decide (e ∈ edgeListToSym2Finset adj.length eT)
        eS ∈ ladderEndLinkSubsets inst c u v hu2 hvlen ∧
        (ladderDPBranchTable adj links cost tc.2.1 tc.2.2 SL endMask b0 blast).map
            (edgeListToSym2Finset adj.length) =
          ladderDPBranch inst c S u v hu2 hvlen eS b0 blast ∧
        ∀ E, ladderDPBranchTable adj links cost tc.2.1 tc.2.2 SL endMask b0 blast = some E →
          (∀ e ∈ E, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2) ∧
          (E.map fun e => s(e.1, e.2)).Nodup := by
  set inst := tableObstructionInst adj links cost hd hno5
  set uT := tc.2.1; set vT := tc.2.2
  set u : List (Fin adj.length) :=
    uT.filterMap fun x => if h : x < adj.length then some ⟨x, h⟩ else none
  set v : List (Fin adj.length) :=
    vT.filterMap fun x => if h : x < adj.length then some ⟨x, h⟩ else none
  have htc_eq : tabCompToChain adj.length tc = .ladder (u ++ v).toFinset u v := by
    simp [tabCompToChain_eq, hhex, u, v, uT, vT]
  have hu_lt : ∀ x ∈ uT, x < adj.length := fun x hx => htc_lt x (List.mem_append_left _ hx)
  have hv_lt : ∀ x ∈ vT, x < adj.length := fun x hx => htc_lt x (List.mem_append_right _ hx)
  have hmap_u : u.map Fin.val = uT := by
    have haux : ∀ (l : List ℕ), (∀ x ∈ l, x < adj.length) →
        (l.filterMap fun x => if h : x < adj.length then some ⟨x, h⟩ else none).map Fin.val =
          l := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a r ih =>
        intro hl; have ha := hl a List.mem_cons_self
        simp [ha, ih fun x hx => hl x (List.mem_cons_of_mem a hx)]
    exact haux uT hu_lt
  have hmap_v : v.map Fin.val = vT := by
    have haux : ∀ (l : List ℕ), (∀ x ∈ l, x < adj.length) →
        (l.filterMap fun x => if h : x < adj.length then some ⟨x, h⟩ else none).map Fin.val =
          l := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a r ih =>
        intro hl; have ha := hl a List.mem_cons_self
        simp [ha, ih fun x hx => hl x (List.mem_cons_of_mem a hx)]
    exact haux vT hv_lt
  have hulen : u.length = uT.length := by rw [← hmap_u, List.length_map]
  have hvlen_eq : v.length = vT.length := by rw [← hmap_v, List.length_map]
  have hu2 : 2 ≤ u.length := by omega
  have hvlen : v.length = u.length := by omega
  have hL : IsLadder inst.graph (u ++ v).toFinset u v := by
    rw [htc_eq] at hc_val; exact hc_val
  have hnd_uv := hL.2.2.1
  have hnd_u : u.Nodup := (List.nodup_append.mp hnd_uv).1
  have hnd_v : v.Nodup := (List.nodup_append.mp hnd_uv).2.1
  have hne_uv : ∀ (i j : ℕ) (hi : i < u.length) (hj : j < v.length), u[i]'hi ≠ v[j]'hj :=
    fun i j hi hj heq =>
      (List.nodup_append.mp hnd_uv).2.2 _ (List.getElem_mem hi) _ (List.getElem_mem hj) heq
  have hgetU : ∀ (i : ℕ) (hi : i < u.length), uT.getD i 0 = (u[i]'hi).1 := fun i hi => by
    have h1 := congrArg (fun l => l.getD i 0) hmap_u
    rw [← h1, getD_eq_getElem_of_lt _ _ _ (by rw [List.length_map]; exact hi), List.getElem_map]
  have hgetV : ∀ (i : ℕ) (hi : i < v.length), vT.getD i 0 = (v[i]'hi).1 := fun i hi => by
    have h1 := congrArg (fun l => l.getD i 0) hmap_v
    rw [← h1, getD_eq_getElem_of_lt _ _ _ (by rw [List.length_map]; exact hi), List.getElem_map]
  set c := ChainComponent.ladder (u ++ v).toFinset u v
  have hlink_mem : ∀ x y : Fin adj.length, x ∈ c.verts → y ∈ c.verts →
      (tabLink adj links x.1 y.1 = true ↔ s(x, y) ∈ internalLinks inst c) := fun x y hx hy => by
    rw [← mem_tableObstructionInst_links_iff adj links cost hd hno5 x y]
    exact ⟨fun h => Finset.mem_filter.mpr ⟨h, fun w hw => by
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩,
      fun h => (Finset.mem_filter.mp h).1⟩
  set u0 := u[0]'(by omega); set v0 := v[0]'(by omega)
  set ur := u[u.length - 1]'(by omega); set vr := v[v.length - 1]'(by omega)
  set eR0 := s(u0, v0); set eRl := s(ur, vr)
  let stepEdges : (i : ℕ) → (i + 1 < u.length) → Finset (Sym2 (Fin adj.length)) := fun i hi =>
    {s(u[i]'(by omega), u[i + 1]'hi), s(v[i]'(by omega), v[i + 1]'(by omega)),
     s(u[i + 1]'hi, v[i + 1]'(by omega))}
  let endCandSet : Finset (Sym2 (Fin adj.length)) := (ladderEndCandidates u v hu2 hvlen).toFinset
  let prefEdges : ℕ → Finset (Sym2 (Fin adj.length)) := fun k =>
    (endCandSet ∪ {eR0}) ∪ (Finset.range k).biUnion fun i =>
      if hi : i + 1 < u.length then stepEdges i hi else ∅
  have hstep_disj : ∀ (k : ℕ) (hk : k + 1 < u.length),
      Disjoint (prefEdges k) (stepEdges k hk) := by
    intro k hk; rw [Finset.disjoint_left]; intro e he_pref he_step
    simp only [stepEdges, Finset.mem_insert, Finset.mem_singleton] at he_step
    rcases Finset.mem_union.mp he_pref with hbase | hbi
    · rcases Finset.mem_union.mp hbase with hend | hr0
      · simp only [endCandSet, ladderEndCandidates_eq, List.mem_toFinset, List.mem_cons,
          List.not_mem_nil, or_false] at hend
        have hvf : v[v.length - 1]'(by omega) = v[u.length - 1]'(by omega) := by congr 1; omega
        rw [hvf] at hend
        rcases he_step with rfl | rfl | rfl <;> rcases hend with h | h | h | h <;>
          rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first
          | exact hne_uv _ _ _ _ h1 | exact hne_uv _ _ _ _ h1.symm
          | exact hne_uv _ _ _ _ h2 | exact hne_uv _ _ _ _ h2.symm
          | (have := (List.Nodup.getElem_inj_iff hnd_u).mp h1;
             have := (List.Nodup.getElem_inj_iff hnd_u).mp h2; omega)
          | (have := (List.Nodup.getElem_inj_iff hnd_v).mp h1;
             have := (List.Nodup.getElem_inj_iff hnd_v).mp h2; omega)
          | (have := (List.Nodup.getElem_inj_iff hnd_u).mp h1;
             have := (List.Nodup.getElem_inj_iff hnd_v).mp h2; omega)
      · rw [Finset.mem_singleton] at hr0
        rcases he_step with rfl | rfl | rfl <;> rw [Sym2.eq_iff] at hr0 <;>
          rcases hr0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first
          | exact hne_uv _ _ _ _ h1 | exact hne_uv _ _ _ _ h1.symm
          | exact hne_uv _ _ _ _ h2 | exact hne_uv _ _ _ _ h2.symm
          | (have := (List.Nodup.getElem_inj_iff hnd_u).mp h1; omega)
    · obtain ⟨i, hi_rng, hei⟩ := Finset.mem_biUnion.mp hbi
      have hik : i < k := Finset.mem_range.mp hi_rng
      have hi_lt : i + 1 < u.length := by omega
      simp only [hi_lt, ↓reduceDIte, stepEdges, Finset.mem_insert, Finset.mem_singleton] at hei
      rcases he_step with rfl | rfl | rfl <;> rcases hei with h | h | h <;>
        rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first
        | exact hne_uv _ _ _ _ h1 | exact hne_uv _ _ _ _ h1.symm
        | exact hne_uv _ _ _ _ h2 | exact hne_uv _ _ _ _ h2.symm
        | (have := (List.Nodup.getElem_inj_iff hnd_u).mp h1;
           have := (List.Nodup.getElem_inj_iff hnd_u).mp h2; omega)
        | (have := (List.Nodup.getElem_inj_iff hnd_v).mp h1;
           have := (List.Nodup.getElem_inj_iff hnd_v).mp h2; omega)
        | (have := (List.Nodup.getElem_inj_iff hnd_u).mp h1;
           have := (List.Nodup.getElem_inj_iff hnd_v).mp h2; omega)
  have hstep_ne : ∀ (k : ℕ) (hk : k + 1 < u.length),
      s(u[k]'(by omega), u[k + 1]'hk) ≠ s(v[k]'(by omega), v[k + 1]'(by omega)) ∧
      s(u[k]'(by omega), u[k + 1]'hk) ≠ s(u[k + 1]'hk, v[k + 1]'(by omega)) ∧
      s(v[k]'(by omega), v[k + 1]'(by omega)) ≠ s(u[k + 1]'hk, v[k + 1]'(by omega)) := by
    intro k hk
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
      | exact hne_uv _ _ _ _ h1 | exact hne_uv _ _ _ _ h1.symm
      | exact hne_uv _ _ _ _ h2 | exact hne_uv _ _ _ _ h2.symm
  set E_end := ladderEndLinksTable adj links uT vT
  have hE_end_dom : ∀ e ∈ E_end, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2 := by
    intro e he
    simp only [E_end, ladderEndLinksTable_apply, List.mem_filter, List.mem_cons, List.not_mem_nil,
      or_false] at he
    have hu0 : uT.getD 0 0 = u0.1 := hgetU 0 (by omega)
    have hv0 : vT.getD 0 0 = v0.1 := hgetV 0 (by omega)
    have hur : uT.getD (uT.length - 1) 0 = ur.1 := by
      rw [show uT.length - 1 = u.length - 1 by omega]; exact hgetU (u.length - 1) (by omega)
    have hvr : vT.getD (vT.length - 1) 0 = vr.1 := by
      rw [show vT.length - 1 = v.length - 1 by omega]; exact hgetV (v.length - 1) (by omega)
    rw [hu0, hv0, hur, hvr] at he
    rcases he.1 with rfl | rfl | rfl | rfl
    · exact ⟨u0.2, ur.2, fun h => by
        dsimp only at h
        have := (List.Nodup.getElem_inj_iff hnd_u).mp (Fin.ext h); omega⟩
    · exact ⟨u0.2, vr.2, fun h => by
        dsimp only at h
        exact hne_uv 0 (v.length - 1) (by omega) (by omega) (Fin.ext h)⟩
    · exact ⟨v0.2, ur.2, fun h => by
        dsimp only at h
        exact hne_uv (u.length - 1) 0 (by omega) (by omega) (Fin.ext h.symm)⟩
    · exact ⟨v0.2, vr.2, fun h => by
        dsimp only at h
        have := (List.Nodup.getElem_inj_iff hnd_v).mp (Fin.ext h); omega⟩
  have hE_end_nd : (E_end.map fun e => s(e.1, e.2)).Nodup := by
    have hcand_nd : ([(uT.getD 0 0, uT.getD (uT.length - 1) 0),
        (uT.getD 0 0, vT.getD (vT.length - 1) 0),
        (vT.getD 0 0, uT.getD (uT.length - 1) 0),
        (vT.getD 0 0, vT.getD (vT.length - 1) 0)].map fun e => s(e.1, e.2)).Nodup := by
      rw [hgetU 0 (by omega), hgetV 0 (by omega),
        show uT.length - 1 = u.length - 1 by omega, show vT.length - 1 = v.length - 1 by omega,
        hgetU (u.length - 1) (by omega), hgetV (v.length - 1) (by omega)]
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩ <;>
        rw [Sym2.eq_iff] at h <;>
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first
        | exact hne_uv _ _ _ _ (Fin.ext h1)
        | exact hne_uv _ _ _ _ (Fin.ext h2)
        | (have := (List.Nodup.getElem_inj_iff hnd_u).mp (Fin.ext h1); omega)
    exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hcand_nd
  have hE_end_set : edgeListToSym2Finset adj.length E_end = endCandSet ∩ internalLinks inst c := by
    have hu0 : uT.getD 0 0 = u0.1 := hgetU 0 (by omega)
    have hv0 : vT.getD 0 0 = v0.1 := hgetV 0 (by omega)
    have hur : uT.getD (uT.length - 1) 0 = ur.1 := by
      rw [show uT.length - 1 = u.length - 1 by omega]; exact hgetU (u.length - 1) (by omega)
    have hvr : vT.getD (vT.length - 1) 0 = vr.1 := by
      rw [show vT.length - 1 = v.length - 1 by omega]; exact hgetV (v.length - 1) (by omega)
    have hvf : v[v.length - 1]'(by omega) = vr := rfl
    have hu0m : u0 ∈ c.verts := List.mem_toFinset.mpr (List.mem_append_left _ (List.getElem_mem _))
    have hv0m : v0 ∈ c.verts := List.mem_toFinset.mpr (List.mem_append_right _ (List.getElem_mem _))
    have hurm : ur ∈ c.verts := List.mem_toFinset.mpr (List.mem_append_left _ (List.getElem_mem _))
    have hvrm : vr ∈ c.verts := List.mem_toFinset.mpr (List.mem_append_right _ (List.getElem_mem _))
    ext s
    simp only [edgeListToSym2Finset_eq, E_end, ladderEndLinksTable_apply, hu0, hv0, hur, hvr,
      List.mem_toFinset, List.mem_filterMap, List.mem_filter, List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_inter, endCandSet, ladderEndCandidates_eq, hvf]
    constructor
    · rintro ⟨p, ⟨hp, hlk⟩, hs⟩
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp only [u0.2, v0.2, ur.2, vr.2, and_self, ↓reduceDIte, Option.some.injEq] at hs <;>
        subst hs <;>
        refine ⟨by tauto, ?_⟩
      · exact (hlink_mem u0 ur hu0m hurm).mp hlk
      · exact (hlink_mem u0 vr hu0m hvrm).mp hlk
      · exact (hlink_mem v0 ur hv0m hurm).mp hlk
      · exact (hlink_mem v0 vr hv0m hvrm).mp hlk
    · rintro ⟨hcnd, hlk⟩
      rcases hcnd with rfl | rfl | rfl | rfl
      · exact ⟨(u0.1, ur.1), ⟨Or.inl rfl, (hlink_mem u0 ur hu0m hurm).mpr hlk⟩,
          by simp only [u0.2, ur.2, and_self, ↓reduceDIte]; rfl⟩
      · exact ⟨(v0.1, vr.1), ⟨Or.inr (Or.inr (Or.inr rfl)), (hlink_mem v0 vr hv0m hvrm).mpr hlk⟩,
          by simp only [v0.2, vr.2, and_self, ↓reduceDIte]; rfl⟩
      · exact ⟨(u0.1, vr.1), ⟨Or.inr (Or.inl rfl), (hlink_mem u0 vr hu0m hvrm).mpr hlk⟩,
          by simp only [u0.2, vr.2, and_self, ↓reduceDIte]; rfl⟩
      · exact ⟨(v0.1, ur.1), ⟨Or.inr (Or.inr (Or.inl rfl)), (hlink_mem v0 ur hv0m hurm).mpr hlk⟩,
          by simp only [v0.2, ur.2, and_self, ↓reduceDIte]; rfl⟩
  have hE_end_len : E_end.length ≤ 4 := List.length_filter_le _ _
  have hr0_not_end : eR0 ∉ endCandSet := by
    simp only [endCandSet, ladderEndCandidates_eq, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false, not_or]
    have hvf : v[v.length - 1]'(by omega) = vr := rfl
    rw [hvf]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
      | exact hne_uv _ _ _ _ h1
      | exact hne_uv _ _ _ _ h2.symm
      | (have := (List.Nodup.getElem_inj_iff hnd_u).mp h1; omega)
      | (have := (List.Nodup.getElem_inj_iff hnd_v).mp h2; omega)
  have hbr_sim : ∀ (endMask : ℕ) (b0 blast : Bool),
      let eT := subOfMask4 E_end endMask
      let eS := ((ladderEndCandidates u v hu2 hvlen).filter fun e =>
        decide (e ∈ internalLinks inst c)).filter fun e =>
        decide (e ∈ edgeListToSym2Finset adj.length eT)
      eS ∈ ladderEndLinkSubsets inst c u v hu2 hvlen ∧
      (ladderDPBranchTable adj links cost uT vT SL endMask b0 blast).map
          (edgeListToSym2Finset adj.length) =
        ladderDPBranch inst c S u v hu2 hvlen eS b0 blast ∧
      ∀ E, ladderDPBranchTable adj links cost uT vT SL endMask b0 blast = some E →
        (∀ e ∈ E, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2) ∧
        (E.map fun e => s(e.1, e.2)).Nodup := by
    intro endMask b0 blast
    set eT := subOfMask4 E_end endMask
    set eS := ((ladderEndCandidates u v hu2 hvlen).filter fun e =>
      decide (e ∈ internalLinks inst c)).filter fun e =>
      decide (e ∈ edgeListToSym2Finset adj.length eT)
    have heS_mem : eS ∈ ladderEndLinkSubsets inst c u v hu2 hvlen :=
      List.mem_sublists.mpr List.filter_sublist
    have heT_dom : ∀ e ∈ eT, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2 := fun e he =>
      hE_end_dom e (subOfMask4_mem_subset E_end endMask e he)
    have heT_nd : (eT.map fun e => s(e.1, e.2)).Nodup :=
      subOfMask4_nodup_sym2 E_end hE_end_nd endMask
    have heT_sub : edgeListToSym2Finset adj.length eT ⊆ endCandSet ∩ internalLinks inst c := by
      rw [← hE_end_set]
      intro s hs; simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap] at hs ⊢
      obtain ⟨e, he, hEq⟩ := hs; exact ⟨e, subOfMask4_mem_subset E_end endMask e he, hEq⟩
    have heS_finset : eS.toFinset = edgeListToSym2Finset adj.length eT := by
      ext e
      simp only [eS, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h =>
        ⟨⟨List.mem_toFinset.mp (Finset.mem_inter.mp (heT_sub h)).1,
          (Finset.mem_inter.mp (heT_sub h)).2⟩, h⟩⟩
    refine ⟨heS_mem, ?_⟩
    have hu0 : uT.getD 0 0 = u0.1 := hgetU 0 (by omega)
    have hv0 : vT.getD 0 0 = v0.1 := hgetV 0 (by omega)
    have hur : uT.getD (uT.length - 1) 0 = ur.1 := by
      rw [show uT.length - 1 = u.length - 1 by omega]; exact hgetU (u.length - 1) (by omega)
    have hvr : vT.getD (vT.length - 1) 0 = vr.1 := by
      rw [show vT.length - 1 = v.length - 1 by omega]; exact hgetV (v.length - 1) (by omega)
    have hu0m : u0 ∈ c.verts := List.mem_toFinset.mpr (List.mem_append_left _ (List.getElem_mem _))
    have hv0m : v0 ∈ c.verts := List.mem_toFinset.mpr (List.mem_append_right _ (List.getElem_mem _))
    have hurm : ur ∈ c.verts := List.mem_toFinset.mpr (List.mem_append_left _ (List.getElem_mem _))
    have hvrm : vr ∈ c.verts := List.mem_toFinset.mpr (List.mem_append_right _ (List.getElem_mem _))
    have hr0_eq : tabLink adj links u0.1 v0.1 = decide (eR0 ∈ internalLinks inst c) := by
      apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]; exact hlink_mem u0 v0 hu0m hv0m
    have hrl_eq : tabLink adj links ur.1 vr.1 = decide (eRl ∈ internalLinks inst c) := by
      apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]; exact hlink_mem ur vr hurm hvrm
    have hvf : v[v.length - 1]'(by omega) = vr := rfl
    simp only [ladderDPBranchTable_apply, ladderDPBranch_eq]
    simp only [hu0, hv0, hur, hvr, hvf, hr0_eq, hrl_eq]
    change (if (b0 && !decide (eR0 ∈ internalLinks inst c)) ||
        (blast && !decide (eRl ∈ internalLinks inst c)) then none else _).map _ =
      (if (b0 && !decide (eR0 ∈ internalLinks inst c)) ||
        (blast && !decide (eRl ∈ internalLinks inst c)) then none else _) ∧ _
    by_cases hbad : ((b0 && !decide (eR0 ∈ internalLinks inst c)) ||
        (blast && !decide (eRl ∈ internalLinks inst c))) = true
    · simp only [hbad, ↓reduceIte, Option.map_none]
      exact ⟨trivial, fun _ h => by cases h⟩
    · have hbadf := Bool.eq_false_iff.mpr hbad
      simp only [hbadf, Bool.false_eq_true, ↓reduceIte]
      rw [heS_finset]
      set fInitT := if b0 then (u0.1, v0.1) :: eT else eT
      set fInitS := if b0 then insert eR0 (edgeListToSym2Finset adj.length eT)
        else edgeListToSym2Finset adj.length eT
      have hfInit_dom : ∀ e ∈ fInitT, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2 := by
        intro e he; dsimp only [fInitT] at he
        split_ifs at he
        · rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨u0.2, v0.2, Fin.val_ne_of_ne (hne_uv 0 0 (by omega) (by omega))⟩
          · exact heT_dom e he'
        · exact heT_dom e he
      have hfInit_nd : (fInitT.map fun e => s(e.1, e.2)).Nodup := by
        dsimp only [fInitT]; split_ifs
        · rw [List.map_cons, List.nodup_cons]; refine ⟨fun hm => ?_, heT_nd⟩
          obtain ⟨e, he, hEq⟩ := List.mem_map.mp hm
          have hd' := heT_dom e he
          have heR0 : eR0 ∈ edgeListToSym2Finset adj.length eT := by
            simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap]
            refine ⟨e, he, ?_⟩
            simp only [hd'.1, hd'.2.1, and_self, ↓reduceDIte, Option.some.injEq, eR0,
              Sym2.eq_iff, Fin.ext_iff]
            exact Sym2.eq_iff.mp hEq
          exact hr0_not_end (Finset.mem_inter.mp (heT_sub heR0)).1
        · exact heT_nd
      have hfInit_set : edgeListToSym2Finset adj.length fInitT = fInitS := by
        dsimp only [fInitT, fInitS]; split_ifs
        · simp [edgeListToSym2Finset_eq, u0.2, v0.2, eR0]
        · rfl
      have hfInit_pref : fInitS ⊆ prefEdges 0 := by
        intro e he; dsimp only [fInitS] at he
        refine Finset.mem_union_left _ ?_
        split_ifs at he
        · rcases Finset.mem_insert.mp he with rfl | he'
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          · exact Finset.mem_union_left _ (Finset.mem_inter.mp (heT_sub he')).1
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp (heT_sub he)).1
      set fCloseT := if blast then (ur.1, vr.1) :: fInitT else fInitT
      set fCloseS := if blast then insert eRl fInitS else fInitS
      have hfClose_dom : ∀ e ∈ fCloseT, e.1 < adj.length ∧ e.2 < adj.length := fun e he => by
        dsimp only [fCloseT] at he; split_ifs at he
        · rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨ur.2, vr.2⟩
          · exact ⟨(hfInit_dom e he').1, (hfInit_dom e he').2.1⟩
        · exact ⟨(hfInit_dom e he).1, (hfInit_dom e he).2.1⟩
      have hfClose_set : edgeListToSym2Finset adj.length fCloseT = fCloseS := by
        dsimp only [fCloseT, fCloseS]; rw [← hfInit_set]; split_ifs
        · simp [edgeListToSym2Finset_eq, ur.2, vr.2, eRl]
        · rfl
      have hclose_eq : (([u0.1, v0.1, ur.1, vr.1].all fun a => [u0.1, v0.1, ur.1, vr.1].all fun b =>
          [u0.1, v0.1, ur.1, vr.1].all fun c' => [u0.1, v0.1, ur.1, vr.1].all fun d =>
          if decide (a ≠ b) && decide (a ≠ c') && decide (a ≠ d) &&
             decide (b ≠ c') && decide (b ≠ d) && decide (c' ≠ d) &&
             cAdj adj a b && cAdj adj b c' && cAdj adj c' d && cAdj adj d a then
            edgeInListBool fCloseT a b || edgeInListBool fCloseT b c' ||
              edgeInListBool fCloseT c' d || edgeInListBool fCloseT d a
          else true)) =
          ([u0, v0, ur, vr].all fun a => [u0, v0, ur, vr].all fun b =>
            [u0, v0, ur, vr].all fun c' => [u0, v0, ur, vr].all fun d =>
            if decide (a ≠ b ∧ a ≠ c' ∧ a ≠ d ∧ b ≠ c' ∧ b ≠ d ∧ c' ≠ d ∧
                inst.graph.Adj a b ∧ inst.graph.Adj b c' ∧
                inst.graph.Adj c' d ∧ inst.graph.Adj d a) then
              decide (s(a, b) ∈ fCloseS ∨ s(b, c') ∈ fCloseS ∨
                s(c', d) ∈ fCloseS ∨ s(d, a) ∈ fCloseS)
            else true) := by
        have hmap4 : [u0.1, v0.1, ur.1, vr.1] = [u0, v0, ur, vr].map Fin.val := rfl
        have hall_eq : ∀ {α : Type} (l : List α) (p q : α → Bool),
            (∀ x ∈ l, p x = q x) → l.all p = l.all q := by
          intro α l p q h; induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.all_cons, h x List.mem_cons_self,
              ih fun y hy => h y (List.mem_cons_of_mem x hy)]
        rw [hmap4]
        simp only [List.all_map]
        refine hall_eq _ _ _ fun a _ => hall_eq _ _ _ fun b _ =>
          hall_eq _ _ _ fun c' _ => hall_eq _ _ _ fun d _ => ?_
        simp only [Function.comp_apply]
        have hcond_eq : (decide (a.1 ≠ b.1) && decide (a.1 ≠ c'.1) && decide (a.1 ≠ d.1) &&
            decide (b.1 ≠ c'.1) && decide (b.1 ≠ d.1) && decide (c'.1 ≠ d.1) &&
            cAdj adj a.1 b.1 && cAdj adj b.1 c'.1 && cAdj adj c'.1 d.1 && cAdj adj d.1 a.1) =
            decide (a ≠ b ∧ a ≠ c' ∧ a ≠ d ∧ b ≠ c' ∧ b ≠ d ∧ c' ≠ d ∧
              inst.graph.Adj a b ∧ inst.graph.Adj b c' ∧
              inst.graph.Adj c' d ∧ inst.graph.Adj d a) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq, cAdj_iff, ne_eq, Fin.ext_iff]
          tauto
        rw [hcond_eq]
        split_ifs
        · apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, decide_eq_true_eq, edgeInListBool_iff fCloseT hfClose_dom,
            hfClose_set]
          exact ⟨fun h => by rcases h with ((h | h) | h) | h <;> simp [h],
            fun h => by rcases h with h | h | h | h <;> simp [h]⟩
        · rfl
      rw [hclose_eq]
      set closeOk := [u0, v0, ur, vr].all fun a => [u0, v0, ur, vr].all fun b =>
        [u0, v0, ur, vr].all fun c' => [u0, v0, ur, vr].all fun d =>
        if decide (a ≠ b ∧ a ≠ c' ∧ a ≠ d ∧ b ≠ c' ∧ b ≠ d ∧ c' ≠ d ∧
            inst.graph.Adj a b ∧ inst.graph.Adj b c' ∧
            inst.graph.Adj c' d ∧ inst.graph.Adj d a) then
          decide (s(a, b) ∈ fCloseS ∨ s(b, c') ∈ fCloseS ∨
            s(c', d) ∈ fCloseS ∨ s(d, a) ∈ fCloseS)
        else true
      change (if !closeOk then none else _).map _ = (if !closeOk then none else _) ∧ _
      by_cases hcl : closeOk = true
      · simp only [hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hany_eq : ∀ w : Fin adj.length,
            (eT.any fun e => e.1 == w.1 || e.2 == w.1) = (eS.any fun e => decide (w ∈ e)) := by
          intro w; apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
          constructor
          · rintro ⟨e, he, hw⟩
            have hd' := heT_dom e he
            refine ⟨s(⟨e.1, hd'.1⟩, ⟨e.2, hd'.2.1⟩), List.mem_toFinset.mp (by
              rw [heS_finset]; simp only [edgeListToSym2Finset_eq, List.mem_toFinset,
                List.mem_filterMap]
              exact ⟨e, he, by simp [hd'.1, hd'.2.1]⟩), ?_⟩
            rw [Sym2.mem_iff]; rcases hw with h1 | h2
            · exact Or.inl (Fin.ext h1.symm)
            · exact Or.inr (Fin.ext h2.symm)
          · rintro ⟨e, he, hw⟩
            have hm : e ∈ edgeListToSym2Finset adj.length eT := by
              rw [← heS_finset]; exact List.mem_toFinset.mpr he
            simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap] at hm
            obtain ⟨p, hp, hsp⟩ := hm; have hd' := heT_dom p hp
            simp only [hd'.1, hd'.2.1, and_self, ↓reduceDIte, Option.some.injEq] at hsp
            subst hsp
            refine ⟨p, hp, ?_⟩
            rcases Sym2.mem_iff.mp hw with h1 | h2
            · exact Or.inl (congrArg Fin.val h1).symm
            · exact Or.inr (congrArg Fin.val h2).symm
        rw [hany_eq u0, hany_eq v0, hany_eq ur, hany_eq vr]
        rw [ladderDPBranch_go_eq_foldl inst c S u v hu2 hvlen blast]
        rw [show uT.length - 1 = u.length - 1 by omega]
        set covU0 := b0 || eS.any fun e => decide (u0 ∈ e)
        set covV0 := b0 || eS.any fun e => decide (v0 ∈ e)
        set endCovU := blast || eS.any fun e => decide (ur ∈ e)
        set endCovV := blast || eS.any fun e => decide (vr ∈ e)
        let TblOk (k : ℕ) (tblT : List (Option (List (ℕ × ℕ))))
            (tblS : Fin 8 → Option (Finset (Sym2 (Fin adj.length)))) : Prop :=
          tblT.length = 8 ∧
          (∀ s : Fin 8, (tblT.getD s.1 none).map (edgeListToSym2Finset adj.length) = tblS s) ∧
          (∀ s : Fin 8, ∀ f, tblT.getD s.1 none = some f →
            (∀ e ∈ f, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2) ∧
            (f.map fun e => s(e.1, e.2)).Nodup ∧
            edgeListToSym2Finset adj.length f ⊆ prefEdges k)
        have hbetter_sim : ∀ (a b : Option (List (ℕ × ℕ))),
            (∀ f, a = some f → (∀ e ∈ f, e.1 < adj.length ∧ e.2 < adj.length) ∧
              (f.map fun e => s(e.1, e.2)).Nodup) →
            (∀ f, b = some f → (∀ e ∈ f, e.1 < adj.length ∧ e.2 < adj.length) ∧
              (f.map fun e => s(e.1, e.2)).Nodup) →
            (betterOptCoverTable cost a b).map (edgeListToSym2Finset adj.length) =
              betterOptCover inst (a.map (edgeListToSym2Finset adj.length))
                (b.map (edgeListToSym2Finset adj.length)) := by
          intro a b ha hb
          cases a with
          | none => rfl
          | some fa =>
            cases b with
            | none => rfl
            | some fb =>
              simp only [betterOptCoverTable_apply, betterOptCover_eq]
              obtain ⟨ha1, ha2⟩ := ha fa rfl; obtain ⟨hb1, hb2⟩ := hb fb rfl
              simp only [Option.elim_some, Option.map_some,
                coverListCostTable_eq adj links cost hd hno5 fa ha1 ha2,
                coverListCostTable_eq adj links cost hd hno5 fb hb1 hb2]
              dsimp only [inst]
              split_ifs <;>
                simp only [Bool.not_eq_true', decide_eq_false_iff_not] at * <;>
                first | rfl | omega
        have hstateIdx_eq : ∀ a b d : Bool, stateIdxNat a b d = (stateIdx a b d).1 := by
          intro a b d; cases a <;> cases b <;> cases d <;> rfl
        have ht0_ok : TblOk 0
            ((List.replicate 8 none).set (stateIdxNat covU0 covV0 b0) (some fInitT))
            (fun s => if s = stateIdx covU0 covV0 b0 then some fInitS else none) := by
          refine ⟨by simp, fun s => ?_, fun s f hf => ?_⟩
          · rw [hstateIdx_eq, getD_eq_getElem_of_lt _ _ _ (by simp)]
            by_cases hs : s = stateIdx covU0 covV0 b0
            · subst hs; simp [hfInit_set]
            · have hne : s.1 ≠ (stateIdx covU0 covV0 b0).1 := fun h => hs (Fin.ext h)
              rw [List.getElem_set_ne (by omega)]
              simp only [hs, ↓reduceIte, List.getElem_replicate, Option.map_none]
          · rw [hstateIdx_eq, getD_eq_getElem_of_lt _ _ _ (by simp)] at hf
            by_cases hs : s = stateIdx covU0 covV0 b0
            · subst hs; simp only [List.getElem_set_self, Option.some.injEq] at hf; subst hf
              exact ⟨hfInit_dom, hfInit_nd, hfInit_set.symm ▸ hfInit_pref⟩
            · have hne : s.1 ≠ (stateIdx covU0 covV0 b0).1 := fun h => hs (Fin.ext h)
              rw [List.getElem_set_ne (by omega), List.getElem_replicate] at hf
              cases hf
        have hstep_ok : ∀ (k : ℕ) (hk : k + 1 < u.length) tblT tblS,
            TblOk k tblT tblS →
            TblOk (k + 1) (ladderDPStepTable adj links cost SL uT vT blast tblT k)
              (ladderDPStep inst c S u v hu2 hvlen blast k hk tblS) := by
          intro k hk tblT tblS ⟨hlenT, hmapT, hinvT⟩
          have htrans_eq : ∀ covU covV hasRung pTop pBot pRung,
              ladderTransOkTable adj links SL uT vT blast k covU covV hasRung pTop pBot pRung =
                ladderTransOk inst c S u v hvlen blast k hk covU covV hasRung pTop pBot pRung := by
            intro covU covV hasRung pTop pBot pRung
            simp only [ladderTransOkTable_apply, ladderTransOk_eq]
            rw [hgetU k (by omega), hgetV k (by omega), hgetU (k + 1) hk,
              hgetV (k + 1) (by omega), tabDeg_eq adj (u[k]'(by omega)),
              tabDeg_eq adj (v[k]'(by omega)), show uT.length - 1 = u.length - 1 by omega]
            have hmemU : ∀ (i : ℕ) (hi : i < u.length), u[i]'hi ∈ c.verts := fun i hi =>
              List.mem_toFinset.mpr (List.mem_append_left _ (List.getElem_mem hi))
            have hmemV : ∀ (i : ℕ) (hi : i < v.length), v[i]'hi ∈ c.verts := fun i hi =>
              List.mem_toFinset.mpr (List.mem_append_right _ (List.getElem_mem hi))
            have h1 : tabLink adj links (u[k]'(by omega)).1 (u[k + 1]'hk).1 =
                decide (s(u[k]'(by omega), u[k + 1]'hk) ∈ internalLinks inst c) :=
              Bool.eq_iff_iff.mpr
                (by rw [decide_eq_true_eq]; exact hlink_mem _ _ (hmemU _ _) (hmemU _ _))
            have h2 : tabLink adj links (v[k]'(by omega)).1 (v[k + 1]'(by omega)).1 =
                decide (s(v[k]'(by omega), v[k + 1]'(by omega)) ∈ internalLinks inst c) :=
              Bool.eq_iff_iff.mpr
                (by rw [decide_eq_true_eq]; exact hlink_mem _ _ (hmemV _ _) (hmemV _ _))
            have h3 : tabLink adj links (u[k + 1]'hk).1 (v[k + 1]'(by omega)).1 =
                decide (s(u[k + 1]'hk, v[k + 1]'(by omega)) ∈ internalLinks inst c) :=
              Bool.eq_iff_iff.mpr
                (by rw [decide_eq_true_eq]; exact hlink_mem _ _ (hmemU _ _) (hmemV _ _))
            have h4 : ((inst.graph.degree (u[k]'(by omega)) == 3) &&
                !SL.contains (u[k]'(by omega)).1) =
                decide (inst.graph.degree (u[k]'(by omega)) = 3 ∧ u[k]'(by omega) ∉ S) := by
              apply Bool.eq_iff_iff.mpr
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
                decide_eq_false_iff_not, decide_eq_true_eq, hSL]
            have h5 : ((inst.graph.degree (v[k]'(by omega)) == 3) &&
                !SL.contains (v[k]'(by omega)).1) =
                decide (inst.graph.degree (v[k]'(by omega)) = 3 ∧ v[k]'(by omega) ∉ S) := by
              apply Bool.eq_iff_iff.mpr
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
                decide_eq_false_iff_not, decide_eq_true_eq, hSL]
            have h6 : (k + 1 == u.length - 1) = decide (k + 1 = u.length - 1) := by
              apply Bool.eq_iff_iff.mpr; simp
            have h7 : (pRung == blast) = decide (pRung = blast) := by
              apply Bool.eq_iff_iff.mpr; simp
            rw [h1, h2, h3, h4, h5, h6, h7]
          have htr_eq : allTransT = allTransitions := rfl
          simp only [ladderDPStepTable_apply, ladderDPStep_eq]
          rw [htr_eq]
          have hfold_tr : ∀ (ts : List ((Bool × Bool × Bool) × (Bool × Bool × Bool))) accT accS,
              TblOk (k + 1) accT accS →
              TblOk (k + 1)
                (ts.foldl (ladderDPStepOneTable adj links cost SL uT vT blast k tblT) accT)
                (ts.foldl (ladderDPStepOne inst c S u v hu2 hvlen blast k hk tblS) accS) := by
            intro ts; induction ts with
            | nil => intro accT accS hok; exact hok
            | cons tr rest ih =>
              intro accT accS ⟨hal, ham, hai⟩
              simp only [List.foldl_cons]
              refine ih _ _ ?_
              simp only [ladderDPStepOneTable_apply, ladderDPStepOne_eq]
              set sIn := stateIdx tr.1.1 tr.1.2.1 tr.1.2.2
              rw [hstateIdx_eq, ← hmapT sIn]
              cases hprev : tblT.getD sIn.1 none with
              | none => exact ⟨hal, ham, hai⟩
              | some fPrev =>
                simp only [Option.elim_some, Option.map_some, htrans_eq]
                by_cases hok_tr : ladderTransOk inst c S u v hvlen blast k hk tr.1.1 tr.1.2.1
                    tr.1.2.2 tr.2.1 tr.2.2.1 tr.2.2.2 = true
                · simp only [hok_tr, ↓reduceIte]
                  obtain ⟨hp_dom, hp_nd, hp_pref⟩ := hinvT sIn fPrev hprev
                  have hne_step := hstep_ne k hk
                  have hdisj_k := hstep_disj k hk
                  rw [hgetU k (by omega), hgetV k (by omega), hgetU (k + 1) hk,
                    hgetV (k + 1) (by omega)]
                  set ui := u[k]'(by omega); set vi := v[k]'(by omega)
                  set ui1 := u[k + 1]'hk; set vi1 := v[k + 1]'(by omega)
                  set f1 := if tr.2.1 then (ui.1, ui1.1) :: fPrev else fPrev
                  set f2 := if tr.2.2.1 then (vi.1, vi1.1) :: f1 else f1
                  set f3 := if tr.2.2.2 then (ui1.1, vi1.1) :: f2 else f2
                  set F1 := if tr.2.1 then insert s(ui, ui1) (edgeListToSym2Finset adj.length fPrev)
                    else edgeListToSym2Finset adj.length fPrev
                  set F2 := if tr.2.2.1 then insert s(vi, vi1) F1 else F1
                  set F3 := if tr.2.2.2 then insert s(ui1, vi1) F2 else F2
                  have hnot_in_prev : ∀ x y : Fin adj.length, s(x, y) ∈ stepEdges k hk →
                      s(x.1, y.1) ∉ fPrev.map fun e => s(e.1, e.2) := by
                    intro x y hxy hm
                    obtain ⟨e, he, hEq⟩ := List.mem_map.mp hm
                    have hd' := hp_dom e he
                    have hmemP : s(x, y) ∈ edgeListToSym2Finset adj.length fPrev := by
                      simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap]
                      refine ⟨e, he, ?_⟩
                      simp only [hd'.1, hd'.2.1, and_self, ↓reduceDIte, Option.some.injEq,
                        Sym2.eq_iff, Fin.ext_iff]
                      exact Sym2.eq_iff.mp hEq
                    exact Finset.disjoint_left.mp hdisj_k (hp_pref hmemP) hxy
                  have hf1_dom : ∀ e ∈ f1, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2 := by
                    intro e he; dsimp only [f1] at he; split_ifs at he
                    · rcases List.mem_cons.mp he with rfl | he'
                      · exact ⟨ui.2, ui1.2, fun h => by
                          have := (List.Nodup.getElem_inj_iff hnd_u).mp (Fin.ext h); omega⟩
                      · exact hp_dom e he'
                    · exact hp_dom e he
                  have hf2_dom : ∀ e ∈ f2, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2 := by
                    intro e he; dsimp only [f2] at he; split_ifs at he
                    · rcases List.mem_cons.mp he with rfl | he'
                      · exact ⟨vi.2, vi1.2, fun h => by
                          have := (List.Nodup.getElem_inj_iff hnd_v).mp (Fin.ext h); omega⟩
                      · exact hf1_dom e he'
                    · exact hf1_dom e he
                  have hf3_dom : ∀ e ∈ f3, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2 := by
                    intro e he; dsimp only [f3] at he; split_ifs at he
                    · rcases List.mem_cons.mp he with rfl | he'
                      · exact ⟨ui1.2, vi1.2, Fin.val_ne_of_ne (hne_uv _ _ _ _)⟩
                      · exact hf2_dom e he'
                    · exact hf2_dom e he
                  have hf1_nd : (f1.map fun e => s(e.1, e.2)).Nodup := by
                    dsimp only [f1]; split_ifs
                    · rw [List.map_cons, List.nodup_cons]
                      exact ⟨hnot_in_prev ui ui1 (by simp [stepEdges, ui, ui1]), hp_nd⟩
                    · exact hp_nd
                  have hf2_nd : (f2.map fun e => s(e.1, e.2)).Nodup := by
                    dsimp only [f2]; split_ifs
                    · rw [List.map_cons, List.nodup_cons]; refine ⟨fun hm => ?_, hf1_nd⟩
                      dsimp only [f1] at hm; split_ifs at hm
                      · rw [List.map_cons] at hm
                        rcases List.mem_cons.mp hm with h | h
                        · exact hne_step.1 (by
                            rw [Sym2.eq_iff] at h ⊢; rcases h with ⟨a, b⟩ | ⟨a, b⟩
                            · exact Or.inl ⟨Fin.ext a.symm, Fin.ext b.symm⟩
                            · exact Or.inr ⟨Fin.ext b.symm, Fin.ext a.symm⟩)
                        · exact hnot_in_prev vi vi1 (by simp [stepEdges, vi, vi1]) h
                      · exact hnot_in_prev vi vi1 (by simp [stepEdges, vi, vi1]) hm
                    · exact hf1_nd
                  have hf3_nd : (f3.map fun e => s(e.1, e.2)).Nodup := by
                    dsimp only [f3]; split_ifs
                    · rw [List.map_cons, List.nodup_cons]; refine ⟨fun hm => ?_, hf2_nd⟩
                      have hmem_f2 : ∀ z, z ∈ f2.map (fun e => s(e.1, e.2)) →
                          z = s(ui.1, ui1.1) ∨ z = s(vi.1, vi1.1) ∨
                            z ∈ fPrev.map (fun e => s(e.1, e.2)) := by
                        intro z hz
                        have hmem_f1 : ∀ w, w ∈ f1.map (fun e => s(e.1, e.2)) →
                            w = s(ui.1, ui1.1) ∨ w ∈ fPrev.map (fun e => s(e.1, e.2)) := by
                          intro w hw; dsimp only [f1] at hw
                          by_cases h1 : tr.2.1 = true
                          · simp only [h1, ↓reduceIte, List.map_cons, List.mem_cons] at hw
                            exact hw
                          · simp only [h1] at hw; exact Or.inr hw
                        dsimp only [f2] at hz
                        by_cases h2 : tr.2.2.1 = true
                        · simp only [h2, ↓reduceIte, List.map_cons, List.mem_cons] at hz
                          rcases hz with rfl | hz'
                          · exact Or.inr (Or.inl rfl)
                          · rcases hmem_f1 z hz' with h | h
                            · exact Or.inl h
                            · exact Or.inr (Or.inr h)
                        · simp only [h2] at hz
                          rcases hmem_f1 z hz with h | h
                          · exact Or.inl h
                          · exact Or.inr (Or.inr h)
                      rcases hmem_f2 _ hm with h | h | h
                      · exact hne_step.2.1 (by
                          rw [Sym2.eq_iff] at h ⊢; rcases h with ⟨a, b⟩ | ⟨a, b⟩
                          · exact Or.inl ⟨Fin.ext a.symm, Fin.ext b.symm⟩
                          · exact Or.inr ⟨Fin.ext b.symm, Fin.ext a.symm⟩)
                      · exact hne_step.2.2 (by
                          rw [Sym2.eq_iff] at h ⊢; rcases h with ⟨a, b⟩ | ⟨a, b⟩
                          · exact Or.inl ⟨Fin.ext a.symm, Fin.ext b.symm⟩
                          · exact Or.inr ⟨Fin.ext b.symm, Fin.ext a.symm⟩)
                      · exact hnot_in_prev ui1 vi1 (by simp [stepEdges, ui1, vi1]) h
                    · exact hf2_nd
                  have hf1_set : edgeListToSym2Finset adj.length f1 = F1 := by
                    dsimp only [f1, F1]; split_ifs
                    · simp [edgeListToSym2Finset_eq, ui.2, ui1.2]
                    · rfl
                  have hf2_set : edgeListToSym2Finset adj.length f2 = F2 := by
                    dsimp only [f2, F2]; rw [← hf1_set]; split_ifs
                    · simp [edgeListToSym2Finset_eq, vi.2, vi1.2]
                    · rfl
                  have hf3_set : edgeListToSym2Finset adj.length f3 = F3 := by
                    dsimp only [f3, F3]; rw [← hf2_set]; split_ifs
                    · simp [edgeListToSym2Finset_eq, ui1.2, vi1.2]
                    · rfl
                  have hf3_pref : F3 ⊆ prefEdges (k + 1) := by
                    have hmono : prefEdges k ⊆ prefEdges (k + 1) := by
                      intro e he; rcases Finset.mem_union.mp he with h1 | h2
                      · exact Finset.mem_union_left _ h1
                      · obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.mp h2
                        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                          ⟨j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), hej⟩)
                    have hst_sub : stepEdges k hk ⊆ prefEdges (k + 1) := fun e he =>
                      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                        ⟨k, Finset.mem_range.mpr (by omega), by simp [hk, he]⟩)
                    have hF1_sub : F1 ⊆ prefEdges (k + 1) := by
                      intro e he; dsimp only [F1] at he; split_ifs at he
                      · rcases Finset.mem_insert.mp he with rfl | hm
                        · exact hst_sub (by simp [stepEdges, ui, ui1])
                        · exact hmono (hp_pref hm)
                      · exact hmono (hp_pref he)
                    have hF2_sub : F2 ⊆ prefEdges (k + 1) := by
                      intro e he; dsimp only [F2] at he; split_ifs at he
                      · rcases Finset.mem_insert.mp he with rfl | hm
                        · exact hst_sub (by simp [stepEdges, vi, vi1])
                        · exact hF1_sub hm
                      · exact hF1_sub he
                    intro e he; dsimp only [F3] at he; split_ifs at he
                    · rcases Finset.mem_insert.mp he with rfl | hm
                      · exact hst_sub (by simp [stepEdges, ui1, vi1])
                      · exact hF2_sub hm
                    · exact hF2_sub he
                  set sOut := stateIdx (tr.2.1 || tr.2.2.2) (tr.2.2.1 || tr.2.2.2) tr.2.2.2
                  rw [hstateIdx_eq]
                  refine ⟨by rw [List.length_set, hal], fun s => ?_, fun s f hf => ?_⟩
                  · rw [getD_eq_getElem_of_lt _ _ _ (by rw [List.length_set, hal]; exact s.2)]
                    by_cases hs : s = sOut
                    · rw [hs]; simp only [sOut, List.getElem_set_self, ↓reduceIte]
                      rw [hbetter_sim _ (some f3)
                        (fun f hf =>
                          let h := hai sOut f hf
                          ⟨fun e he => ⟨(h.1 e he).1, (h.1 e he).2.1⟩, h.2.1⟩)
                        (fun f hf => by
                          cases Option.some.inj hf
                          exact ⟨fun e he => ⟨(hf3_dom e he).1, (hf3_dom e he).2.1⟩, hf3_nd⟩),
                        ham sOut, Option.map_some, hf3_set]
                    · have hne : s.1 ≠ sOut.1 := fun h => hs (Fin.ext h)
                      rw [List.getElem_set_ne (by omega),
                        ← getD_eq_getElem_of_lt accT s.1 none (by omega)]
                      simp only [hs, ↓reduceIte]
                      exact ham s
                  · rw [getD_eq_getElem_of_lt _ _ _ (by rw [List.length_set, hal]; exact s.2)] at hf
                    by_cases hs : s = sOut
                    · rw [hs] at hf; simp only [sOut, List.getElem_set_self] at hf
                      simp only [betterOptCoverTable_apply] at hf
                      cases hcur : accT.getD sOut.1 none with
                      | none =>
                        rw [hcur] at hf; cases Option.some.inj hf
                        exact ⟨hf3_dom, hf3_nd, hf3_set.symm ▸ hf3_pref⟩
                      | some fOld =>
                        rw [hcur] at hf; simp only [Option.elim_some] at hf
                        split_ifs at hf <;> cases Option.some.inj hf
                        · exact hai sOut f hcur
                        · exact ⟨hf3_dom, hf3_nd, hf3_set.symm ▸ hf3_pref⟩
                    · have hne : s.1 ≠ sOut.1 := fun h => hs (Fin.ext h)
                      rw [List.getElem_set_ne (by omega),
                        ← getD_eq_getElem_of_lt accT s.1 none (by omega)] at hf
                      exact hai s f hf
                · simp only [hok_tr]
                  exact ⟨hal, ham, hai⟩
          exact hfold_tr allTransitions (List.replicate 8 none) (fun _ => none)
            ⟨by simp,
              fun s => by
                rw [getD_eq_getElem_of_lt _ _ _ (by simp), List.getElem_replicate]; rfl,
              fun s f hf => by
                rw [getD_eq_getElem_of_lt _ _ _ (by simp), List.getElem_replicate] at hf
                cases hf⟩
        have hgo_ok : ∀ (m : ℕ) (hm : m ≤ u.length - 1),
            TblOk m
              ((List.range m).foldl (ladderDPStepTable adj links cost SL uT vT blast)
                ((List.replicate 8 none).set (stateIdxNat covU0 covV0 b0) (some fInitT)))
              ((List.range m).foldl (fun tbl i =>
                if h : i + 1 < u.length then ladderDPStep inst c S u v hu2 hvlen blast i h tbl
                else tbl) (fun s => if s =
                  stateIdx covU0 covV0 b0 then some fInitS else none)) := by
          intro m; induction m with
          | zero => intro _; exact ht0_ok
          | succ m ih =>
            intro hm
            rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons,
              List.foldl_cons, List.foldl_nil, List.foldl_nil]
            have hlt : m + 1 < u.length := by omega
            simp only [hlt, ↓reduceDIte]
            exact hstep_ok m hlt _ _ (ih (by omega))
        obtain ⟨hfin_len, hfin_map, hfin_inv⟩ := hgo_ok (u.length - 1) le_rfl
        set tFinT := (List.range (u.length - 1)).foldl
          (ladderDPStepTable adj links cost SL uT vT blast)
          ((List.replicate 8 none).set (stateIdxNat covU0 covV0 b0) (some fInitT))
        set tFinS := (List.range (u.length - 1)).foldl (fun tbl i =>
          if h : i + 1 < u.length then ladderDPStep inst c S u v hu2 hvlen blast i h tbl
          else tbl) (fun s => if s = stateIdx covU0 covV0 b0 then some fInitS else none)
        have hneedU_eq : ((tabDeg adj ur.1 == 3) && !SL.contains ur.1) =
            decide (inst.graph.degree ur = 3 ∧ ur ∉ S) := by
          apply Bool.eq_iff_iff.mpr
          dsimp only [inst]
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not, decide_eq_true_eq, tabDeg_eq adj ur, hSL ur]
        have hneedV_eq : ((tabDeg adj vr.1 == 3) && !SL.contains vr.1) =
            decide (inst.graph.degree vr = 3 ∧ vr ∉ S) := by
          apply Bool.eq_iff_iff.mpr
          dsimp only [inst]
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not, decide_eq_true_eq, tabDeg_eq adj vr, hSL vr]
        rw [hneedU_eq, hneedV_eq]
        have hb2_eq : allBools2T = allBools2 := rfl
        rw [hb2_eq]
        have hfin_fold : ∀ (bs : List (Bool × Bool)) accT accS,
            accT.map (edgeListToSym2Finset adj.length) = accS →
            (∀ f, accT = some f →
              (∀ e ∈ f, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2) ∧
              (f.map fun e => s(e.1, e.2)).Nodup) →
            let rT := bs.foldl (fun acc st =>
              if (!decide (inst.graph.degree ur = 3 ∧ ur ∉ S) || st.1 || endCovU) &&
                 (!decide (inst.graph.degree vr = 3 ∧ vr ∉ S) || st.2 || endCovV) then
                betterOptCoverTable cost acc (tFinT.getD (stateIdxNat st.1 st.2 blast) none)
              else acc) accT
            let rS := bs.foldl (ladderDPFinalStep inst
              (decide (inst.graph.degree ur = 3 ∧ ur ∉ S))
              (decide (inst.graph.degree vr = 3 ∧ vr ∉ S)) endCovU endCovV blast tFinS) accS
            rT.map (edgeListToSym2Finset adj.length) = rS ∧
            ∀ f, rT = some f →
              (∀ e ∈ f, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2) ∧
              (f.map fun e => s(e.1, e.2)).Nodup := by
          intro bs; induction bs with
          | nil => intro accT accS hm hi; exact ⟨hm, hi⟩
          | cons st rest ih =>
            intro accT accS hm hi
            simp only [List.foldl_cons]
            refine ih _ _ ?_ ?_
            · simp only [ladderDPFinalStep_eq]
              split_ifs
              · rw [hstateIdx_eq, hbetter_sim accT (tFinT.getD (stateIdx st.1 st.2 blast).1 none)
                  (fun f hf => let h := hi f hf; ⟨fun e he => ⟨(h.1 e he).1, (h.1 e he).2.1⟩, h.2⟩)
                  (fun f hf =>
                    let h := hfin_inv _ f hf
                    ⟨fun e he => ⟨(h.1 e he).1, (h.1 e he).2.1⟩, h.2.1⟩),
                  hm, hfin_map]
              · exact hm
            · intro f hf; split_ifs at hf
              · rw [hstateIdx_eq] at hf; simp only [betterOptCoverTable_apply] at hf
                cases accT with
                | none =>
                  have h := hfin_inv (stateIdx st.1 st.2 blast) f hf
                  exact ⟨h.1, h.2.1⟩
                | some f1 =>
                  cases h2 : tFinT.getD (stateIdx st.1 st.2 blast).1 none with
                  | none =>
                    rw [h2] at hf; simp only [Option.elim_some, Option.elim_none] at hf
                    cases Option.some.inj hf; exact hi f rfl
                  | some f2 =>
                    rw [h2] at hf; simp only [Option.elim_some] at hf
                    split_ifs at hf <;> cases Option.some.inj hf
                    · exact hi f rfl
                    · have h := hfin_inv (stateIdx st.1 st.2 blast) f h2; exact ⟨h.1, h.2.1⟩
              · exact hi f hf
        exact hfin_fold allBools2 none none rfl (fun _ h => by cases h)
      · have hclf := Bool.eq_false_iff.mpr hcl
        simp only [hclf, Bool.not_false, ↓reduceIte, Option.map_none]
        exact ⟨trivial, fun _ h => by cases h⟩
  exact ⟨hu2, hvlen, by omega, hE_end_dom, hE_end_set, hE_end_len, hbr_sim⟩

private lemma foldl_betterOptCover_some_mem {α : Type} (inst : ObstructionCoverInstance 4)
    (L : List α) (f : α → Option (Finset (Sym2 (Fin inst.n))))
    (init : Option (Finset (Sym2 (Fin inst.n)))) (F : Finset (Sym2 (Fin inst.n)))
    (h : L.foldl (fun acc x => betterOptCover inst acc (f x)) init = some F) :
    init = some F ∨ ∃ x ∈ L, f x = some F := by
  induction L generalizing init with
  | nil => exact Or.inl h
  | cons a r ih =>
    rw [List.foldl_cons] at h
    rcases ih _ h with hst | ⟨x, hx, hfx⟩
    · simp only [betterOptCover_eq] at hst
      cases init with
      | none => exact Or.inr ⟨a, List.mem_cons_self, hst⟩
      | some F₁ =>
        cases hfa : f a with
        | none => rw [hfa] at hst; exact Or.inl hst
        | some F₂ =>
          rw [hfa] at hst; dsimp only at hst; split_ifs at hst
          · exact Or.inl hst
          · exact Or.inr ⟨a, List.mem_cons_self, by rw [hfa]; exact hst⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, hfx⟩

private lemma optLocalCoverLadderTable_spec (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (tc : TabComp) (hhex : tc.1 = false) (hge5 : 5 ≤ tc.2.1.length)
    (hlen : tc.2.2.length = tc.2.1.length)
    (htc_lt : ∀ x ∈ tabCompVerts tc, x < adj.length)
    (hc_val : (tabCompToChain adj.length tc).IsValid (tableSimpleGraph adj))
    (S : Finset (Fin adj.length)) (SL : List ℕ) (hSL : ∀ x : Fin adj.length, x.1 ∈ SL ↔ x ∈ S) :
    let inst := tableObstructionInst adj links cost hd hno5
    let c := tabCompToChain adj.length tc
    (optLocalCoverLadderTable adj links cost tc.2.1 tc.2.2 SL = none ↔
      ¬ ∃ F, IsLocalCompCover inst c S F) ∧
    ∀ E, optLocalCoverLadderTable adj links cost tc.2.1 tc.2.2 SL = some E →
      (∀ e ∈ E, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2) ∧
      (E.map fun e => s(e.1, e.2)).Nodup ∧
      coverListCostTable cost E = coverCost inst (edgeListToSym2Finset adj.length E) ∧
      IsLocalCompCover inst c S (edgeListToSym2Finset adj.length E) ∧
      ∀ F', IsLocalCompCover inst c S F' →
        coverCost inst (edgeListToSym2Finset adj.length E) ≤ coverCost inst F' := by
  set inst := tableObstructionInst adj links cost hd hno5
  set uT := tc.2.1; set vT := tc.2.2
  set u : List (Fin adj.length) :=
    uT.filterMap fun x => if h : x < adj.length then some ⟨x, h⟩ else none
  set v : List (Fin adj.length) :=
    vT.filterMap fun x => if h : x < adj.length then some ⟨x, h⟩ else none
  have htc_eq : tabCompToChain adj.length tc = .ladder (u ++ v).toFinset u v := by
    simp [tabCompToChain_eq, hhex, u, v, uT, vT]
  set c := ChainComponent.ladder (u ++ v).toFinset u v
  have hL : IsLadder inst.graph (u ++ v).toFinset u v := by
    rw [htc_eq] at hc_val; exact hc_val
  set E_end := ladderEndLinksTable adj links uT vT
  obtain ⟨hu2, hvlen, hu5, hE_end_dom, hE_end_set, hE_end_len, hbr_sim⟩ :=
    ladderDPBranchTable_sim adj links cost hd hno5 tc hhex hge5 hlen htc_lt hc_val S SL hSL
  have hE_end_len' : E_end.length ≤ 4 := hE_end_len
  let endCandSet : Finset (Sym2 (Fin adj.length)) := (ladderEndCandidates u v hu2 hvlen).toFinset
  have hex_mask4 : ∀ endList ∈ ladderEndLinkSubsets inst c u v hu2 hvlen,
      ∃ m < 16, edgeListToSym2Finset adj.length (subOfMask4 E_end m) = endList.toFinset := by
    intro endList hend
    have hsub : endList.toFinset ⊆ endCandSet ∩ internalLinks inst c := by
      intro e he
      have hmem := (List.mem_sublists.mp hend).subset (List.mem_toFinset.mp he)
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hmem
      exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr h1, of_decide_eq_true h2⟩
    let I : Finset ℕ := (Finset.range E_end.length).filter fun i =>
      let e := E_end.getD i (0, 0)
      if h : e.1 < adj.length ∧ e.2 < adj.length then
        s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩) ∈ endList.toFinset else False
    have hI_lt : ∀ j ∈ I, j < 4 := fun j hj => by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
    refine ⟨∑ j ∈ I, 2 ^ j, sum_pow_two_lt 4 I hI_lt, ?_⟩
    ext s; refine Sym2.ind (fun a b => ?_) s
    simp only [edgeListToSym2Finset_eq, subOfMask4_apply, List.mem_toFinset, List.mem_filterMap,
      List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨e, ⟨ip, ⟨hip, hlt, hbit⟩, rfl⟩, hs⟩
      obtain ⟨_, hip2⟩ := (bitPairs4_mem_iff ip).mp hip
      rw [hip2, bit_div_pow_two_sum I ip.1] at hbit
      have hip_mem : ip.1 ∈ I := by by_contra h; simp [h] at hbit
      have hcond := (Finset.mem_filter.mp hip_mem).2
      have hdm := hE_end_dom (E_end.getD ip.1 (0, 0))
        (by rw [getD_eq_getElem_of_lt _ _ _ hlt]; exact List.getElem_mem hlt)
      simp only [hdm.1, hdm.2.1, and_self, ↓reduceDIte, Option.some.injEq] at hs hcond
      rw [← hs]; exact List.mem_toFinset.mp hcond
    · intro hab
      have hmemE : s(a, b) ∈ edgeListToSym2Finset adj.length E_end := by
        rw [hE_end_set]; exact hsub (List.mem_toFinset.mpr hab)
      simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap] at hmemE
      obtain ⟨e, heE, hse⟩ := hmemE
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heE
      have hdm := hE_end_dom E_end[i] heE
      have hi4 : i < 4 := by omega
      have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by
        rw [getD_eq_getElem_of_lt _ _ _ hi]
        simp only [hdm.1, hdm.2.1, and_self, ↓reduceDIte, Option.some.injEq] at hse ⊢
        rw [hse]; exact List.mem_toFinset.mpr hab⟩
      refine ⟨E_end.getD i (0, 0), ⟨(i, 2 ^ i), ⟨(bitPairs4_mem_iff (i, 2 ^ i)).mpr ⟨hi4, rfl⟩,
        hi, by rw [bit_div_pow_two_sum I i]; simp [hiI]⟩, rfl⟩, ?_⟩
      rw [getD_eq_getElem_of_lt _ _ _ hi]; exact hse
  have hspecL := optLocalCoverLadder_spec inst hL hu5 S
  let GoodL (E : List (ℕ × ℕ)) : Prop :=
    (∀ e ∈ E, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2) ∧
    (E.map fun e => s(e.1, e.2)).Nodup ∧
    IsLocalCompCover inst c S (edgeListToSym2Finset adj.length E)
  have hbr_good : ∀ br : ℕ × Bool × Bool, ∀ E,
      ladderDPBranchTable adj links cost uT vT SL br.1 br.2.1 br.2.2 = some E → GoodL E := by
    intro ⟨m, b0, blast⟩ E hE
    obtain ⟨heS_mem, hmap, hdom_nd⟩ := hbr_sim m b0 blast
    have hspec_eq := hmap.symm.trans (congrArg (Option.map (edgeListToSym2Finset adj.length)) hE)
    exact ⟨(hdom_nd E hE).1, (hdom_nd E hE).2, hspecL.2.2 _ heS_mem b0 blast _ hspec_eq⟩
  have hfold_out : ∀ (brs : List (ℕ × Bool × Bool)) (init : Option (List (ℕ × ℕ))),
      (∀ E, init = some E → GoodL E) →
      let res := brs.foldl (fun acc br =>
        betterOptCoverTable cost acc
          (ladderDPBranchTable adj links cost uT vT SL br.1 br.2.1 br.2.2)) init
      (∀ E, res = some E → GoodL E ∧
        (∀ E₀, init = some E₀ → coverListCostTable cost E ≤ coverListCostTable cost E₀) ∧
        (∀ br ∈ brs, ∀ E',
          ladderDPBranchTable adj links cost uT vT SL br.1 br.2.1 br.2.2 = some E' →
          coverListCostTable cost E ≤ coverListCostTable cost E')) ∧
      (res = none → init = none ∧
        ∀ br ∈ brs, ladderDPBranchTable adj links cost uT vT SL br.1 br.2.1 br.2.2 = none) := by
    intro brs; induction brs with
    | nil =>
      intro init hinit
      refine ⟨fun E hE => ⟨hinit E hE, fun E₀ h0 => by
        rw [List.foldl_nil] at hE; rw [hE] at h0; cases Option.some.inj h0; exact le_rfl,
        fun _ hb => by cases hb⟩, fun hn => ⟨hn, fun _ hb => by cases hb⟩⟩
    | cons br rest ih =>
      intro init hinit
      rw [List.foldl_cons]
      have hst_good : ∀ E, betterOptCoverTable cost init
          (ladderDPBranchTable adj links cost uT vT SL br.1 br.2.1 br.2.2) = some E →
          GoodL E := by
        intro E hE; simp only [betterOptCoverTable_apply] at hE
        cases h1 : init with
        | none => rw [h1] at hE; exact hbr_good br E hE
        | some E₁ =>
          rw [h1] at hE
          cases h2 : ladderDPBranchTable adj links cost uT vT SL br.1 br.2.1 br.2.2 with
          | none =>
            rw [h2] at hE; simp only [Option.elim_some, Option.elim_none] at hE
            cases Option.some.inj hE; exact hinit E h1
          | some E₂ =>
            rw [h2] at hE; simp only [Option.elim_some] at hE
            split_ifs at hE <;> cases Option.some.inj hE
            · exact hinit E h1
            · exact hbr_good br E h2
      obtain ⟨hs, hn⟩ := ih _ hst_good
      refine ⟨fun E hE => ?_, fun hnone => ?_⟩
      · obtain ⟨hg, hle1, hle2⟩ := hs E hE
        refine ⟨hg, fun E₀ h0 => ?_, fun br' hbr' E' hE' => ?_⟩
        · simp only [betterOptCoverTable_apply] at hle1; rw [h0] at hle1
          cases h2 : ladderDPBranchTable adj links cost uT vT SL br.1 br.2.1 br.2.2 with
          | none => rw [h2] at hle1; exact hle1 E₀ rfl
          | some E₂ =>
            rw [h2] at hle1; simp only [Option.elim_some] at hle1; split_ifs at hle1 with hlt
            · exact hle1 E₀ rfl
            · have := hle1 E₂ rfl
              simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hlt; omega
        · rcases List.mem_cons.mp hbr' with rfl | hrest
          · simp only [betterOptCoverTable_apply] at hle1; rw [hE'] at hle1
            cases init with
            | none => exact hle1 E' rfl
            | some E₁ =>
              simp only [Option.elim_some] at hle1; split_ifs at hle1 with hlt
              · have := hle1 E₁ rfl
                simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hlt; omega
              · exact hle1 E' rfl
          · exact hle2 br' hrest E' hE'
      · obtain ⟨h1, h2⟩ := hn hnone
        simp only [betterOptCoverTable_apply] at h1
        have hpair : init = none ∧
            ladderDPBranchTable adj links cost uT vT SL br.1 br.2.1 br.2.2 = none := by
          cases init with
          | none => exact ⟨rfl, h1⟩
          | some E₁ =>
            cases hb : ladderDPBranchTable adj links cost uT vT SL br.1 br.2.1 br.2.2 with
            | none => rw [hb] at h1; simp only [Option.elim_some, Option.elim_none] at h1; cases h1
            | some E₂ =>
              rw [hb] at h1; simp only [Option.elim_some] at h1; split_ifs at h1
        exact ⟨hpair.1, fun br' hbr' => by
          rcases List.mem_cons.mp hbr' with rfl | hrest
          · exact hpair.2
          · exact h2 br' hrest⟩
  have hcost_goodL : ∀ E, GoodL E →
      coverListCostTable cost E = coverCost inst (edgeListToSym2Finset adj.length E) :=
    fun E hG => coverListCostTable_eq adj links cost hd hno5 E
      (fun e he => ⟨(hG.1 e he).1, (hG.1 e he).2.1⟩) hG.2.1
  have hex_table_of_opt : ∀ F_opt, optLocalCoverLadder inst c S u v hu2 hvlen = some F_opt →
      ∃ br ∈ allLadderBranchesT, ∃ E_opt,
        ladderDPBranchTable adj links cost uT vT SL br.1 br.2.1 br.2.2 = some E_opt ∧
        edgeListToSym2Finset adj.length E_opt = F_opt := by
    intro F_opt hopt
    simp only [optLocalCoverLadder_eq] at hopt
    rcases foldl_betterOptCover_some_mem inst
        ((ladderEndLinkSubsets inst c u v hu2 hvlen).flatMap fun endList =>
          allBools2.map fun p => (endList, p.1, p.2))
        (fun br => ladderDPBranch inst c S u v hu2 hvlen br.1 br.2.1 br.2.2)
        none F_opt hopt with h0 | ⟨⟨eL, b0, blast⟩, hbr_m, hbr_eq⟩
    · cases h0
    · simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hbr_m
      obtain ⟨eL', heL', ⟨p1, p2⟩, hp, rfl, rfl, rfl⟩ := hbr_m
      obtain ⟨m, hm16, hmeq⟩ := hex_mask4 eL' heL'
      obtain ⟨_, hmap, _⟩ := hbr_sim m p1 p2
      have hcongr : ladderDPBranch inst c S u v hu2 hvlen
          (((ladderEndCandidates u v hu2 hvlen).filter fun e =>
            decide (e ∈ internalLinks inst c)).filter
              fun e => decide (e ∈ edgeListToSym2Finset adj.length (subOfMask4 E_end m))) p1 p2 =
          ladderDPBranch inst c S u v hu2 hvlen eL' p1 p2 := by
        refine ladderDPBranch_congr_endList inst c S u v hu2 hvlen _ _ p1 p2 ?_
        ext e; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hmeq]
        exact ⟨fun h => h.2, fun h =>
          ⟨by have hm := List.mem_filter.mp ((List.mem_sublists.mp heL').subset h)
              exact ⟨hm.1, of_decide_eq_true hm.2⟩, h⟩⟩
      rw [hcongr, hbr_eq] at hmap
      cases htb : ladderDPBranchTable adj links cost uT vT SL m p1 p2 with
      | none => rw [htb] at hmap; cases hmap
      | some E_opt =>
        rw [htb] at hmap; simp only [Option.map_some, Option.some.injEq] at hmap
        refine ⟨(m, p1, p2), List.mem_flatMap.mpr ⟨m, List.mem_range.mpr hm16,
          List.mem_map.mpr ⟨(p1, p2), by cases p1 <;> cases p2 <;> decide, rfl⟩⟩, E_opt, htb, hmap⟩
  obtain ⟨hs, hn⟩ := hfold_out allLadderBranchesT none (fun _ h => by cases h)
  rw [htc_eq]
  refine ⟨⟨fun hnone ⟨F', hF'⟩ => ?_, fun hno => ?_⟩, fun E hE => ?_⟩
  · cases hopt : optLocalCoverLadder inst c S u v hu2 hvlen with
    | none => exact (hspecL.1.mp hopt) ⟨F', hF'⟩
    | some F_opt =>
      obtain ⟨br, hbr, E_opt, hEopt, _⟩ := hex_table_of_opt F_opt hopt
      have := (hn hnone).2 br hbr; rw [hEopt] at this; cases this
  · cases hres : optLocalCoverLadderTable adj links cost uT vT SL with
    | none => rfl
    | some E => exact absurd ⟨_, (hs E hres).1.2.2⟩ hno
  · obtain ⟨hG, -, hmin⟩ := hs E hE
    refine ⟨hG.1, hG.2.1, hcost_goodL E hG, hG.2.2, fun F' hF' => ?_⟩
    cases hopt : optLocalCoverLadder inst c S u v hu2 hvlen with
    | none => exact absurd ⟨F', hF'⟩ (hspecL.1.mp hopt)
    | some F_opt =>
      obtain ⟨br, hbr, E_opt, hEopt, hEq⟩ := hex_table_of_opt F_opt hopt
      have hle1 := hmin br hbr E_opt hEopt
      rw [hcost_goodL E hG, hcost_goodL E_opt (hbr_good br E_opt hEopt), hEq] at hle1
      exact hle1.trans ((hspecL.2.1 F_opt hopt).2 F' hF')

/-! ### Unified `optLocalCoverTable` and `optLocalCostTable` Specifications -/

/-- Exact feasibility, optimality, and cost specification of `optLocalCoverTable` on any valid
chain component `tc` of `tableObstructionInst adj links cost hd hno5`. -/
theorem optLocalCoverTable_spec (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (tc : TabComp) (htc_lt : ∀ x ∈ tabCompVerts tc, x < adj.length)
    (htc_mem : ∀ x : Fin adj.length,
      x.1 ∈ tabCompVerts tc ↔ x ∈ (tabCompToChain adj.length tc).verts)
    (hc_val : (tabCompToChain adj.length tc).IsValid (tableSimpleGraph adj))
    (S : Finset (Fin adj.length)) (SL : List ℕ) (hSL : ∀ x : Fin adj.length, x.1 ∈ SL ↔ x ∈ S) :
    let inst := tableObstructionInst adj links cost hd hno5
    let c := tabCompToChain adj.length tc
    (optLocalCoverTable adj links cost tc SL = none ↔ ¬ ∃ F, IsLocalCompCover inst c S F) ∧
    ∀ E, optLocalCoverTable adj links cost tc SL = some E →
      (∀ e ∈ E, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2) ∧
      (E.map fun e => s(e.1, e.2)).Nodup ∧
      coverListCostTable cost E = coverCost inst (edgeListToSym2Finset adj.length E) ∧
      IsLocalCompCover inst c S (edgeListToSym2Finset adj.length E) ∧
      ∀ F', IsLocalCompCover inst c S F' →
        coverCost inst (edgeListToSym2Finset adj.length E) ≤ coverCost inst F' := by
  simp only [optLocalCoverTable_apply]
  cases hhex : tc.1 with
  | true =>
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hcard : (tabCompToChain adj.length tc).verts.card ≤ 8 := by
      simp only [tabCompToChain_eq] at hc_val ⊢
      simp only [hhex, ↓reduceIte] at hc_val ⊢
      cases hfm : tc.2.1.filterMap
          (fun v => if h : v < adj.length then some (⟨v, h⟩ : Fin adj.length) else none) with
      | nil => rw [hfm] at hc_val; simp [ChainComponent.isValid_ladder_iff, isLadder_iff] at hc_val
      | cons z t1 =>
        cases t1 with
        | nil => rw [hfm] at hc_val; simp [ChainComponent.isValid_ladder_iff,
          isLadder_iff] at hc_val
        | cons a₁ t2 =>
          cases t2 with
          | nil => rw [hfm] at hc_val; simp [ChainComponent.isValid_ladder_iff,
            isLadder_iff] at hc_val
          | cons a₂ t3 =>
            cases t3 with
            | nil => rw [hfm] at hc_val; simp [ChainComponent.isValid_ladder_iff,
              isLadder_iff] at hc_val
            | cons a₃ t4 =>
              cases t4 with
              | nil => rw [hfm] at hc_val; simp [ChainComponent.isValid_ladder_iff,
                isLadder_iff] at hc_val
              | cons b₁₂ t5 =>
                cases t5 with
                | nil => rw [hfm] at hc_val; simp [ChainComponent.isValid_ladder_iff,
                  isLadder_iff] at hc_val
                | cons b₂₃ t6 =>
                  cases t6 with
                  | nil => rw [hfm] at hc_val; simp [ChainComponent.isValid_ladder_iff,
                    isLadder_iff] at hc_val
                  | cons b₃₁ t7 =>
                    cases t7 with
                    | nil =>
                      simp only [ChainComponent.verts_hexagon]
                      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                              ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                                ((Finset.card_insert_le _ _).trans (by simp)))))))))))
                    | cons _ _ =>
                      rw [hfm] at hc_val; simp [ChainComponent.isValid_ladder_iff,
                        isLadder_iff] at hc_val
    exact optLocalCoverSmallTable_spec adj links cost hd hno5 tc htc_lt htc_mem hcard S SL hSL
  | false =>
    have hlen_u : (tc.2.1.filterMap fun x =>
        if h : x < adj.length then some (⟨x, h⟩ : Fin adj.length) else none).length =
        tc.2.1.length := by
      have haux : ∀ (l : List ℕ), (∀ x ∈ l, x < adj.length) →
          (l.filterMap fun x =>
            if h : x < adj.length then some (⟨x, h⟩ : Fin adj.length) else none).length =
            l.length := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a r ih => intro hl; simp [hl a List.mem_cons_self,
          ih fun x hx => hl x (List.mem_cons_of_mem a hx)]
      exact haux tc.2.1 fun x hx => htc_lt x (List.mem_append_left _ hx)
    have hlen_v : (tc.2.2.filterMap fun x =>
        if h : x < adj.length then some (⟨x, h⟩ : Fin adj.length) else none).length =
        tc.2.2.length := by
      have haux : ∀ (l : List ℕ), (∀ x ∈ l, x < adj.length) →
          (l.filterMap fun x =>
            if h : x < adj.length then some (⟨x, h⟩ : Fin adj.length) else none).length =
            l.length := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a r ih => intro hl; simp [hl a List.mem_cons_self,
          ih fun x hx => hl x (List.mem_cons_of_mem a hx)]
      exact haux tc.2.2 fun x hx => htc_lt x (List.mem_append_right _ hx)
    have hL : IsLadder (tableSimpleGraph adj)
        ((tc.2.1.filterMap fun x =>
            if h : x < adj.length then some (⟨x, h⟩ : Fin adj.length) else none) ++
          (tc.2.2.filterMap fun x =>
            if h : x < adj.length then some (⟨x, h⟩ : Fin adj.length) else none)).toFinset
        (tc.2.1.filterMap fun x =>
          if h : x < adj.length then some (⟨x, h⟩ : Fin adj.length) else none)
        (tc.2.2.filterMap fun x =>
          if h : x < adj.length then some (⟨x, h⟩ : Fin adj.length) else none) := by
      simp only [tabCompToChain_eq] at hc_val
      simp only [hhex, Bool.false_eq_true, ↓reduceIte] at hc_val; exact hc_val
    have hveq : tc.2.2.length = tc.2.1.length := by have := hL.2.1; omega
    by_cases h5 : 5 ≤ tc.2.1.length
    · simp only [Bool.not_false, Bool.true_and, h5, hveq, decide_true, beq_self_eq_true, ↓reduceIte]
      exact optLocalCoverLadderTable_spec adj links cost hd hno5 tc hhex h5 hveq
        htc_lt hc_val S SL hSL
    · simp only [Bool.not_false, Bool.true_and, h5, decide_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      have hcard : (tabCompToChain adj.length tc).verts.card ≤ 8 := by
        simp only [tabCompToChain_eq]
        simp only [hhex, Bool.false_eq_true, ↓reduceIte, ChainComponent.verts_ladder]
        have hle := List.toFinset_card_le
          ((tc.2.1.filterMap fun x =>
              if h : x < adj.length then some (⟨x, h⟩ : Fin adj.length) else none) ++
            (tc.2.2.filterMap fun x =>
              if h : x < adj.length then some (⟨x, h⟩ : Fin adj.length) else none))
        rw [List.length_append, hlen_u, hlen_v] at hle; omega
      exact optLocalCoverSmallTable_spec adj links cost hd hno5 tc htc_lt htc_mem hcard S SL hSL

/-- Exact equality `optLocalCostTable adj links cost tc SL = optLocalCost inst c S` on any valid
chain component `tc`. -/
theorem optLocalCostTable_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (tc : TabComp) (htc_lt : ∀ x ∈ tabCompVerts tc, x < adj.length)
    (htc_mem : ∀ x : Fin adj.length,
      x.1 ∈ tabCompVerts tc ↔ x ∈ (tabCompToChain adj.length tc).verts)
    (hc_val : (tabCompToChain adj.length tc).IsValid (tableSimpleGraph adj))
    (S : Finset (Fin adj.length)) (SL : List ℕ) (hSL : ∀ x : Fin adj.length, x.1 ∈ SL ↔ x ∈ S) :
    optLocalCostTable adj links cost tc SL =
      optLocalCost (tableObstructionInst adj links cost hd hno5)
        (tabCompToChain adj.length tc) S := by
  set inst := tableObstructionInst adj links cost hd hno5
  set c := tabCompToChain adj.length tc
  have htab := optLocalCoverTable_spec adj links cost hd hno5 tc htc_lt htc_mem hc_val S SL hSL
  simp only [optLocalCostTable_apply, optLocalCost_eq]
  cases hT : optLocalCoverTable adj links cost tc SL with
  | none =>
    cases hS : optLocalCover inst c S with
    | none => rfl
    | some F =>
      exact absurd ⟨F, (optLocalCover_some_spec inst hc_val S hS).1⟩ (htab.1.mp hT)
  | some E =>
    obtain ⟨_, _, hcost, hfeas, hmin⟩ := htab.2 E hT
    cases hS : optLocalCover inst c S with
    | none => exact absurd ⟨_, hfeas⟩ ((optLocalCover_none_iff inst hc_val S).mp hS)
    | some F =>
      obtain ⟨hFs, hFmin⟩ := optLocalCover_some_spec inst hc_val S hS
      simp only [Option.map_some, Option.some.injEq]
      have h1 : coverCost inst (edgeListToSym2Finset adj.length E) ≤ coverCost inst F :=
        hmin F hFs
      have h2 : coverCost inst F ≤ coverCost inst (edgeListToSym2Finset adj.length E) :=
        hFmin _ hfeas
      rw [hcost]
      exact_mod_cast le_antisymm h1 h2

end Papers.arxiv_2311_17010
