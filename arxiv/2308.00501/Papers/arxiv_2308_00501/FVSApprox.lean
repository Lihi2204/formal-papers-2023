module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.FVSApproxCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness and Polynomial-Time Certificate for `fvsApprox`

This module proves the 7-approximation guarantee `fvsApprox_spec` and the polynomial-time
computability certificate `computableInPolyTime_fvsApprox` for the local-ratio Feedback Vertex Set
algorithm defined in `FVSApproxCore.lean`.

## Main results

* `Papers.«arxiv-2308.00501».fvsApprox_spec`: `fvsApprox G` is duplicate-free, contained in
  `G.vertices`, a feedback vertex set of `G.induced`, and satisfies
  `(fvsApprox G).length ≤ 7 * graphFVN G`.
* `Papers.«arxiv-2308.00501».computableInPolyTime_fvsApprox`: `fvsApprox` is computable in
  polynomial time.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Helper lemmas for `lookupW`, `degInGraph`, `findIsoCycle`, and `fvsPruneBatch` -/

/-- `lookupW` on `vs.map (fun v => (v, f v))` recovers `f v` for `v ∈ vs` when `vs.Nodup`. -/
private theorem lookupW_map_of_nodup {vs : List ℕ} (hnd : vs.Nodup) (f : ℕ → ℕ)
    {v : ℕ} (hv : v ∈ vs) :
    lookupW (vs.map (fun u => (u, f u))) v = f v := by
  induction vs with
  | nil => cases hv
  | cons a rest ih =>
    have ⟨ha_not, hnd'⟩ := List.nodup_cons.mp hnd
    rw [lookupW_eq]
    simp only [List.map_cons, List.find?_cons]
    rcases List.mem_cons.mp hv with rfl | hv'
    · simp
    · have hne : (a == v) = false := beq_false_of_ne (fun h => ha_not (h ▸ hv'))
      simp only [hne]
      rw [← lookupW_eq]
      exact ih hnd' hv'

/-- `degInGraph G v` equals `G.induced.degree ⟨v, hv⟩` for every `v ∈ G.vertices`. -/
private theorem degInGraph_eq_degree {G : Graph} (v : { u // u ∈ G.vertices }) :
    degInGraph G v.1 = G.induced.degree v := by
  classical
  rw [degInGraph_eq]
  rw [← G.induced.card_neighborFinset_eq_degree]
  have himg : (G.induced.neighborFinset v).image Subtype.val =
      (G.distinctVertices.filter (fun u => G.adjBool v.1 u)).toFinset := by
    ext u
    simp only [Finset.mem_image, mem_neighborFinset, List.mem_toFinset, List.mem_filter,
      Graph.mem_distinctVertices, Graph.adjBool_eq_true_iff]
    exact ⟨fun ⟨w, hadj, h⟩ => h ▸ ⟨w.2, hadj⟩, fun ⟨huG, hadj⟩ => ⟨⟨u, huG⟩, hadj, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
    List.toFinset_card_of_nodup ((Graph.nodup_distinctVertices G).filter _)]

/-- Specification of `findIsoCycle` on a graph `G` with minimum degree at least `2`. -/
private theorem findIsoCycle_spec {G : Graph}
    (hmin2 : ∀ v : { u // u ∈ G.vertices }, 2 ≤ G.induced.degree v) :
    (∀ cyc, findIsoCycle G = some cyc →
      cyc.Nodup ∧ cyc ≠ [] ∧ (∀ v ∈ cyc, v ∈ G.vertices) ∧
      (∀ u ∈ cyc, ∀ w ∈ cyc,
        ∃ hu : u ∈ G.vertices, ∃ hw : w ∈ G.vertices, G.induced.Reachable ⟨u, hu⟩ ⟨w, hw⟩) ∧
      (∀ u ∈ cyc, ∀ w : { x // x ∈ G.vertices },
        (∃ hu : u ∈ G.vertices, G.induced.Adj ⟨u, hu⟩ w) → w.1 ∈ cyc) ∧
      (∀ v : { u // u ∈ G.vertices }, v.1 ∈ cyc → G.induced.degree v = 2)) ∧
    (findIsoCycle G = none →
      ∀ v : { u // u ∈ G.vertices }, ∃ w : { u // u ∈ G.vertices },
        G.induced.Reachable v w ∧ 3 ≤ G.induced.degree w) := by
  constructor
  · intro cyc hfind
    rw [findIsoCycle_eq] at hfind
    cases hf : G.distinctVertices.find? (fun v => isIsoCycleComp G v) with
    | none => rw [hf] at hfind; cases hfind
    | some v₀ =>
      rw [hf] at hfind
      simp only [Option.some.injEq] at hfind
      subst hfind
      have hv₀_mem : v₀ ∈ G.distinctVertices := List.mem_of_find?_eq_some hf
      have hv₀_G : v₀ ∈ G.vertices := Graph.mem_distinctVertices.mp hv₀_mem
      have hiso : isIsoCycleComp G v₀ = true := List.find?_some hf
      obtain ⟨hnd, hmem, hreach⟩ := compOf_spec hv₀_G
      rw [isIsoCycleComp_eq] at hiso
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true, beq_iff_eq] at hiso
      refine ⟨hnd, hiso.1, hmem, ?_, ?_, ?_⟩
      · intro u hu w hw
        refine ⟨hmem u hu, hmem w hw, ?_⟩
        exact ((hreach ⟨u, hmem u hu⟩).mp hu).symm.trans ((hreach ⟨w, hmem w hw⟩).mp hw)
      · rintro u hu w ⟨huG, hadj⟩
        exact (hreach w).mpr (((hreach ⟨u, huG⟩).mp hu).trans hadj.reachable)
      · intro v hv
        have h2 := hiso.2 v.1 hv
        rw [← degInGraph_eq, degInGraph_eq_degree v] at h2
        exact h2
  · intro hnone v
    rw [findIsoCycle_eq] at hnone
    cases hf : G.distinctVertices.find? (fun u => isIsoCycleComp G u) with
    | some v₀ => rw [hf] at hnone; cases hnone
    | none =>
      have hfalse := List.find?_eq_none.mp hf v.1 (Graph.mem_distinctVertices.mpr v.2)
      obtain ⟨_, hmem, hreach⟩ := compOf_spec v.2
      have hne : compOf G v.1 ≠ [] := by
        intro hnil
        have hv_in : v.1 ∈ compOf G v.1 := (hreach v).mpr SimpleGraph.Reachable.rfl
        rw [hnil] at hv_in; cases hv_in
      have hnot_all : ¬ (compOf G v.1).all
          (fun u => (G.distinctVertices.filter (fun w => G.adjBool u w)).length == 2) = true := by
        intro hall
        apply hfalse
        rw [isIsoCycleComp_eq]
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
        exact ⟨hne, hall⟩
      simp only [List.all_eq_true, beq_iff_eq, not_forall] at hnot_all
      obtain ⟨u, hu, hne2⟩ := hnot_all
      have huG : u ∈ G.vertices := hmem u hu
      have hdeg := hmin2 ⟨u, huG⟩
      have hdeg_eq : (G.distinctVertices.filter (fun w => G.adjBool u w)).length =
          G.induced.degree ⟨u, huG⟩ := by
        rw [← degInGraph_eq]; exact degInGraph_eq_degree ⟨u, huG⟩
      exact ⟨⟨u, huG⟩, (hreach ⟨u, huG⟩).mp hu, by omega⟩

/-- Pruning `Z` on top of a minimal FVS `D_sub` of `deleteVerts curG Z` yields a minimal FVS `D`
of `curG` with `D.Nodup`, `D ⊆ D_sub ∪ Z`, and `D \ Z = D_sub`. -/
private theorem fvsPruneBatch_spec {curG : Graph} {D_sub Z : List ℕ}
    (hDnd : D_sub.Nodup) (hDmem : ∀ v ∈ D_sub, v ∈ (deleteVerts curG Z).vertices)
    (hDacyc : (deleteVerts (deleteVerts curG Z) D_sub).induced.IsAcyclic)
    (hDmin : ∀ u ∈ D_sub,
      ¬ (deleteVerts (deleteVerts curG Z)
          (D_sub.filter (fun x => decide (x ≠ u)))).induced.IsAcyclic)
    (hZnd : Z.Nodup) (hZmem : ∀ v ∈ Z, v ∈ curG.vertices) :
    let D := fvsPruneBatch curG D_sub Z
    D.Nodup ∧ (∀ v ∈ D, v ∈ curG.vertices) ∧
    (∀ v ∈ D, v ∈ D_sub ∨ v ∈ Z) ∧
    (deleteVerts curG D).induced.IsAcyclic ∧
    (∀ u ∈ D, ¬ (deleteVerts curG (D.filter (fun x => decide (x ≠ u)))).induced.IsAcyclic) := by
  have hdisj : ∀ a ∈ D_sub, ∀ b ∈ Z, a ≠ b := fun a ha b hb heq =>
    (mem_deleteVerts_vertices.mp (hDmem a ha)).2 (heq ▸ hb)
  have hiso_union : ∀ (L : List ℕ),
      (deleteVerts curG (L ++ Z)).induced ≃g (deleteVerts (deleteVerts curG Z) L).induced := by
    intro L
    exact
      { toFun := fun v => ⟨v.1, by
          obtain ⟨hvG, hvNot⟩ := mem_deleteVerts_vertices.mp v.2
          exact mem_deleteVerts_vertices.mpr
            ⟨mem_deleteVerts_vertices.mpr ⟨hvG, fun h => hvNot (List.mem_append_right L h)⟩,
              fun h => hvNot (List.mem_append_left Z h)⟩⟩
        invFun := fun v => ⟨v.1, by
          obtain ⟨hv1, hvL⟩ := mem_deleteVerts_vertices.mp v.2
          obtain ⟨hvG, hvZ⟩ := mem_deleteVerts_vertices.mp hv1
          refine mem_deleteVerts_vertices.mpr ⟨hvG, fun h => ?_⟩
          rcases List.mem_append.mp h with h1 | h2
          · exact hvL h1
          · exact hvZ h2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by intro a b; simp only [deleteVerts_induced_adj_iff]; rfl }
  have hinit_acyc : (deleteVerts curG (D_sub ++ Z)).induced.IsAcyclic := by
    intro v p hp
    exact hDacyc (p.map (hiso_union D_sub).toHom) (hp.map (hiso_union D_sub).injective)
  have hinit_nd : (D_sub ++ Z).Nodup := List.nodup_append.mpr ⟨hDnd, hZnd, hdisj⟩
  -- Induction invariant over `zs` (suffix of `Z`):
  -- `acc` stays a sublist of `D_sub ++ Z`, contains all of `D_sub`, is an FVS of `curG`, and
  -- every `z ∈ acc ∩ (already processed)` is non-redundant in `curG`!
  have hfold : ∀ (zs : List ℕ) (proc acc : List ℕ),
      (∀ z ∈ zs, z ∈ Z) →
      acc.Nodup →
      (∀ v ∈ acc, v ∈ D_sub ∨ v ∈ Z) →
      (∀ v ∈ D_sub, v ∈ acc) →
      (deleteVerts curG acc).induced.IsAcyclic →
      (∀ u ∈ proc, u ∈ acc →
        ¬ (deleteVerts curG (acc.filter (fun x => decide (x ≠ u)))).induced.IsAcyclic) →
      let res := zs.foldl (fun a z =>
        let rest := a.filter (fun u => decide (u ≠ z))
        if isAcyclicBool (deleteVerts curG rest) then rest else a) acc
      res.Nodup ∧ (∀ v ∈ res, v ∈ D_sub ∨ v ∈ Z) ∧ (∀ v ∈ D_sub, v ∈ res) ∧
      (deleteVerts curG res).induced.IsAcyclic ∧
      (∀ u ∈ zs ++ proc, u ∈ res →
        ¬ (deleteVerts curG (res.filter (fun x => decide (x ≠ u)))).induced.IsAcyclic) := by
    intro zs
    induction zs with
    | nil =>
      intro proc acc _ hnd hsub hsup hacyc hmin
      exact ⟨hnd, hsub, hsup, hacyc, hmin⟩
    | cons z zs ih =>
      intro proc acc hzsZ hnd hsub hsup hacyc hmin
      rw [List.foldl_cons]
      have hzZ : z ∈ Z := hzsZ z (List.mem_cons_self ..)
      have hzNotD : z ∉ D_sub := fun h => hdisj z h z hzZ rfl
      set rest := acc.filter (fun u => decide (u ≠ z))
      by_cases hok : isAcyclicBool (deleteVerts curG rest) = true
      · have hstep : (let rest := acc.filter (fun u => decide (u ≠ z))
            if isAcyclicBool (deleteVerts curG rest) then rest else acc) = rest := by
          simp only [rest, hok, ↓reduceIte]
        rw [hstep]
        have hrest_acyc : (deleteVerts curG rest).induced.IsAcyclic :=
          (isAcyclicBool_eq_true_iff _).mp hok
        have hrest_nd : rest.Nodup := hnd.filter _
        have hrest_sub : ∀ v ∈ rest, v ∈ D_sub ∨ v ∈ Z := fun v hv =>
          hsub v (List.mem_filter.mp hv).1
        have hrest_sup : ∀ v ∈ D_sub, v ∈ rest := fun v hv =>
          List.mem_filter.mpr ⟨hsup v hv, by
            simp only [decide_eq_true_eq]; exact fun heq => hzNotD (heq ▸ hv)⟩
        have hrest_min : ∀ u ∈ z :: proc, u ∈ rest →
            ¬ (deleteVerts curG (rest.filter (fun x => decide (x ≠ u)))).induced.IsAcyclic := by
          intro u hu hu_rest
          rcases List.mem_cons.mp hu with rfl | hu'
          · have := (List.mem_filter.mp hu_rest).2; simp at this
          · intro hcyc_not
            have hu_acc : u ∈ acc := (List.mem_filter.mp hu_rest).1
            apply hmin u hu' hu_acc
            let emb : (deleteVerts curG (acc.filter (fun x => decide (x ≠ u)))).induced ↪g
                (deleteVerts curG (rest.filter (fun x => decide (x ≠ u)))).induced :=
              { toFun := fun v => ⟨v.1, by
                  obtain ⟨hvG, hvNot⟩ := mem_deleteVerts_vertices.mp v.2
                  refine mem_deleteVerts_vertices.mpr ⟨hvG, fun h => hvNot ?_⟩
                  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
                  exact List.mem_filter.mpr ⟨(List.mem_filter.mp h1).1, h2⟩⟩
                inj' := fun a b h =>
                  Subtype.ext (congrArg (Subtype.val :
                    { v // v ∈ (deleteVerts curG (rest.filter (fun x => decide (x ≠ u)))).vertices }
                    → ℕ) h)
                map_rel_iff' := by intro a b; simp only [deleteVerts_induced_adj_iff]; rfl }
            intro v p hp
            exact hcyc_not (p.map emb.toHom) (hp.map emb.injective)
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih (z :: proc) rest
          (fun w hw => hzsZ w (List.mem_cons_of_mem _ hw))
          hrest_nd hrest_sub hrest_sup hrest_acyc hrest_min
        refine ⟨h1, h2, h3, h4, fun u hu hu_res => h5 u ?_ hu_res⟩
        simp only [List.mem_append, List.mem_cons] at hu ⊢
        tauto
      · have hokf := Bool.eq_false_iff.mpr hok
        have hstep : (let rest := acc.filter (fun u => decide (u ≠ z))
            if isAcyclicBool (deleteVerts curG rest) then rest else acc) = acc := by
          simp only [rest, hokf, Bool.false_eq_true, ↓reduceIte]
        rw [hstep]
        have hz_min : ¬ (deleteVerts curG rest).induced.IsAcyclic := by
          intro ha; exact hok ((isAcyclicBool_eq_true_iff _).mpr ha)
        have hacc_min : ∀ u ∈ z :: proc, u ∈ acc →
            ¬ (deleteVerts curG (acc.filter (fun x => decide (x ≠ u)))).induced.IsAcyclic := by
          intro u hu hu_acc
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hz_min
          · exact hmin u hu' hu_acc
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih (z :: proc) acc
          (fun w hw => hzsZ w (List.mem_cons_of_mem _ hw))
          hnd hsub hsup hacyc hacc_min
        refine ⟨h1, h2, h3, h4, fun u hu hu_res => h5 u ?_ hu_res⟩
        simp only [List.mem_append, List.mem_cons] at hu ⊢
        tauto
  rw [fvsPruneBatch_eq]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hfold Z [] (D_sub ++ Z) (fun _ h => h)
    hinit_nd (fun v hv => List.mem_append.mp hv) (fun v hv => List.mem_append_left Z hv)
    hinit_acyc (fun _ h => by cases h)
  refine ⟨h1, fun v hv => ?_, h2, h4, fun u hu => ?_⟩
  · rcases h2 v hv with h | h
    · exact (mem_deleteVerts_vertices.mp (hDmem v h)).1
    · exact hZmem v h
  · rcases h2 u hu with huD | huZ
    · -- `u ∈ D_sub`: if `deleteVerts curG (D.filter (· ≠ u))` were acyclic, its induced subgraph
      -- `deleteVerts (deleteVerts curG Z) (D_sub.filter (· ≠ u))` would be acyclic, contradicting
      -- `hDmin u huD`!
      intro hacyc_u
      apply hDmin u huD
      let emb : (deleteVerts (deleteVerts curG Z) (D_sub.filter (fun x => decide (x ≠ u)))).induced
          ↪g (deleteVerts curG ((Z.foldl (fun a z =>
            let rest := a.filter (fun w => decide (w ≠ z))
            if isAcyclicBool (deleteVerts curG rest) then rest else a) (D_sub ++ Z)).filter
            (fun x => decide (x ≠ u)))).induced :=
        { toFun := fun v => ⟨v.1, by
            obtain ⟨hv1, hvNotD⟩ := mem_deleteVerts_vertices.mp v.2
            obtain ⟨hvG, hvNotZ⟩ := mem_deleteVerts_vertices.mp hv1
            refine mem_deleteVerts_vertices.mpr ⟨hvG, fun hmem => ?_⟩
            obtain ⟨hvRes, hne⟩ := List.mem_filter.mp hmem
            rcases h2 v.1 hvRes with hD' | hZ'
            · exact hvNotD (List.mem_filter.mpr ⟨hD', hne⟩)
            · exact hvNotZ hZ'⟩
          inj' := fun a b h =>
            Subtype.ext (congrArg (Subtype.val : { v // v ∈ (deleteVerts curG _).vertices } → ℕ) h)
          map_rel_iff' := by intro a b; simp only [deleteVerts_induced_adj_iff]; rfl }
      intro v p hp
      exact hacyc_u (p.map emb.toHom) (hp.map emb.injective)
    · exact h5 u (List.mem_append_left [] huZ) hu

/-- Helper: `fvsForwardStep` prepends onto `trace` without depending on the existing `trace`. -/
private theorem fvsForwardStep_trace_append (t : ℕ) (curG : Graph) (w : List (ℕ × ℕ))
    (tr : List (Graph × List ℕ)) :
    ((fvsForwardStep)^[t] (curG, w, tr)).2.2 =
      ((fvsForwardStep)^[t] (curG, w, [])).2.2 ++ tr := by
  induction t generalizing curG w tr with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : ∀ tr0,
        ∃ (G' : Graph) (w' : List (ℕ × ℕ)) (add : List (Graph × List ℕ)),
          fvsForwardStep (curG, w, tr0) = (G', w', add ++ tr0) ∧
          fvsForwardStep (curG, w, []) = (G', w', add) := by
      intro tr0
      rw [fvsForwardStep_eq, fvsForwardStep_eq]
      dsimp only
      split_ifs with h1
      · exact ⟨restrictToCore curG, w, [], rfl, rfl⟩
      · cases h2 : findIsoCycle (restrictToCore curG) with
        | some cyc =>
          refine ⟨_, _, [(restrictToCore curG, _)], rfl, rfl⟩
        | none =>
          refine ⟨_, _, [(restrictToCore curG, _)], rfl, rfl⟩
    obtain ⟨G', w', add, h1, h2⟩ := hstep tr
    rw [h1, h2, ih G' w' (add ++ tr), ih G' w' add, List.append_assoc]

/-- Local-ratio induction: for any `fuel ≥ curG.distinctVertices.length`, running `fuel` forward
steps followed by backward batch pruning produces a duplicate-free minimal FVS `D` of `curG`
satisfying `∑ v ∈ D, lookupW w v ≤ 7 * ∑ v ∈ F, lookupW w v.1` for every FVS `F` of `curG`. -/
private theorem fvsLocalRatio_spec : ∀ (fuel : ℕ) (curG : Graph) (w : List (ℕ × ℕ)),
    curG.distinctVertices.length ≤ fuel →
    let D := (((fvsForwardStep)^[fuel] (curG, w, [])).2.2).foldl
      (fun D_sub step => fvsPruneBatch step.1 D_sub step.2) []
    D.Nodup ∧ (∀ v ∈ D, v ∈ curG.vertices) ∧
    (deleteVerts curG D).induced.IsAcyclic ∧
    (∀ u ∈ D, ¬ (deleteVerts curG (D.filter (fun x => decide (x ≠ u)))).induced.IsAcyclic) ∧
    (∀ F : Finset { u // u ∈ curG.vertices },
      curG.induced.IsFeedbackVertexSet (F : Set { u // u ∈ curG.vertices }) →
      (D.map (lookupW w)).sum ≤ 7 * ∑ v ∈ F, lookupW w v.1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro curG w hlen
    have hnil : curG.distinctVertices = [] := List.length_eq_zero_iff.mp (by omega)
    have hVempty : ∀ v, v ∉ curG.vertices := fun v hv => by
      have : v ∈ curG.distinctVertices := Graph.mem_distinctVertices.mpr hv
      rw [hnil] at this; cases this
    have hacyc : (deleteVerts curG []).induced.IsAcyclic := by
      intro v; exact (hVempty v.1 (mem_deleteVerts_vertices.mp v.2).1).elim
    refine ⟨List.nodup_nil, (fun _ h => by cases h), hacyc, (fun _ h => by cases h),
      fun F _ => by simp⟩
  | succ fuel ih =>
    intro curG w hlen
    rw [Function.iterate_succ_apply]
    set coreG := restrictToCore curG
    set vs := coreG.distinctVertices
    have hcore_le : vs.length ≤ curG.distinctVertices.length := by
      dsimp only [vs, coreG]
      rw [restrictToCore_eq curG]
      exact length_distinctVertices_deleteVerts_le curG _
    have hcore_vert : ∀ v, v ∈ coreG.vertices → v ∈ curG.vertices := fun v hv => by
      rw [show coreG = _ from restrictToCore_eq curG] at hv
      exact (mem_deleteVerts_vertices.mp hv).1
    have hmin2 : ∀ v : { u // u ∈ coreG.vertices }, 2 ≤ coreG.induced.degree v :=
      restrictToCore_degree_ge_two curG
    by_cases hempty : vs.isEmpty = true
    · -- Core is empty: `curG` is already acyclic!
      have hvs_nil : vs = [] := List.isEmpty_iff.mp hempty
      have hcore_empty : ∀ v, v ∉ coreG.vertices := fun v hv => by
        have : v ∈ vs := Graph.mem_distinctVertices.mpr hv
        rw [hvs_nil] at this; cases this
      have hstep_eq : fvsForwardStep (curG, w, []) = (coreG, w, []) := by
        rw [fvsForwardStep_eq]; simp only [coreG, vs, hempty, ↓reduceIte]
      rw [hstep_eq]
      have hzero : vs.length ≤ fuel := by rw [hvs_nil]; simp
      obtain ⟨hnd, hmem, hacyc, _, _⟩ := ih coreG w hzero
      have hDnil : (((fvsForwardStep)^[fuel] (coreG, w, [])).2.2).foldl
          (fun D_sub step => fvsPruneBatch step.1 D_sub step.2) [] = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro v hv; exact hcore_empty v (hmem v hv)
      rw [hDnil]
      have hcur_acyc : (deleteVerts curG []).induced.IsAcyclic := by
        rw [isAcyclic_deleteVerts_iff_core curG [], ← restrictToCore_eq curG]
        intro v; exact (hcore_empty v.1 (mem_deleteVerts_vertices.mp v.2).1).elim
      exact ⟨List.nodup_nil, (fun _ h => by cases h), hcur_acyc, (fun _ h => by cases h),
        fun F _ => by simp⟩
    · have hempty_f := Bool.eq_false_iff.mpr hempty
      have hvs_ne : vs ≠ [] := List.isEmpty_eq_false_iff.mp hempty_f
      -- Helper to transfer FVS between `curG` and `coreG`
      have hF_to_core : ∀ F : Finset { u // u ∈ curG.vertices },
          curG.induced.IsFeedbackVertexSet (F : Set { u // u ∈ curG.vertices }) →
          ∃ F' : Finset { u // u ∈ coreG.vertices },
            coreG.induced.IsFeedbackVertexSet (F' : Set { u // u ∈ coreG.vertices }) ∧
            ∑ v ∈ F', lookupW w v.1 ≤ ∑ v ∈ F, lookupW w v.1 := by
        classical
        intro F hF
        let F' : Finset { u // u ∈ coreG.vertices } :=
          Finset.univ.filter (fun v => ⟨v.1, hcore_vert v.1 v.2⟩ ∈ F)
        refine ⟨F', ?_, ?_⟩
        · rw [isFeedbackVertexSet_iff] at hF ⊢
          let emb : coreG.induced.induce (F' : Set { u // u ∈ coreG.vertices })ᶜ ↪g
              curG.induced.induce (F : Set { u // u ∈ curG.vertices })ᶜ :=
            { toFun := fun v => ⟨⟨v.1.1, hcore_vert v.1.1 v.1.2⟩, fun h =>
                v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
              inj' := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) h))
              map_rel_iff' := by
                intro a b
                change curG.induced.Adj ⟨a.1.1, _⟩ ⟨b.1.1, _⟩ ↔ coreG.induced.Adj a.1 b.1
                have hadj_iff : ∀ (H : Graph) (hH : H = deleteVerts curG
                    (curG.distinctVertices.filter (fun v => !(coreVerts curG).any (· == v))))
                    (x y : { u // u ∈ H.vertices })
                    (hx : x.1 ∈ curG.vertices) (hy : y.1 ∈ curG.vertices),
                    H.induced.Adj x y ↔ curG.induced.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
                  rintro H rfl x y hx hy
                  exact deleteVerts_induced_adj_iff curG _ x y
                exact (hadj_iff (restrictToCore curG) (restrictToCore_eq curG) a.1 b.1 _ _).symm }
          intro v p hp
          exact hF (p.map emb.toHom) (hp.map emb.injective)
        · let lift : { u // u ∈ coreG.vertices } → { u // u ∈ curG.vertices } :=
            fun v => ⟨v.1, hcore_vert v.1 v.2⟩
          have hinj : Function.Injective lift := fun a b h =>
            Subtype.ext (congrArg (Subtype.val : { u // u ∈ curG.vertices } → ℕ) h)
          have hsub : F'.image lift ⊆ F := by
            intro x hx
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp hv).2
          calc ∑ v ∈ F', lookupW w v.1 = ∑ x ∈ F'.image lift, lookupW w x.1 := by
                rw [Finset.sum_image (fun a _ b _ h => hinj h)]
            _ ≤ ∑ x ∈ F, lookupW w x.1 := Finset.sum_le_sum_of_subset hsub
      -- Helper to lift `deleteVerts coreG D` minimality to `Finset` form for our core theorems
      have hD_finset : ∀ (D : List ℕ), D.Nodup → (∀ v ∈ D, v ∈ coreG.vertices) →
          (deleteVerts coreG D).induced.IsAcyclic →
          (∀ u ∈ D, ¬ (deleteVerts coreG (D.filter (fun x => decide (x ≠ u)))).induced.IsAcyclic) →
          let Df : Finset { u // u ∈ coreG.vertices } := Finset.univ.filter (fun v => v.1 ∈ D)
          coreG.induced.IsFeedbackVertexSet (Df : Set { u // u ∈ coreG.vertices }) ∧
          (∀ u ∈ Df, ¬ coreG.induced.IsFeedbackVertexSet
            ((Df.erase u : Finset { u // u ∈ coreG.vertices }) : Set { u // u ∈ coreG.vertices })) ∧
          (∀ f : ℕ → ℕ, (D.map f).sum = ∑ v ∈ Df, f v.1) := by
        classical
        intro D hDnd hDmem hDacyc hDmin
        let Df : Finset { u // u ∈ coreG.vertices } := Finset.univ.filter (fun v => v.1 ∈ D)
        have hDf_iso : coreG.induced.induce (Df : Set { u // u ∈ coreG.vertices })ᶜ ≃g
            (deleteVerts coreG D).induced :=
          { toFun := fun v => ⟨v.1.1, mem_deleteVerts_vertices.mpr ⟨v.1.2, fun h =>
              v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩
            invFun := fun v => ⟨⟨v.1, (mem_deleteVerts_vertices.mp v.2).1⟩, fun h =>
              (mem_deleteVerts_vertices.mp v.2).2 (Finset.mem_filter.mp h).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := by
              intro a b
              change (deleteVerts coreG D).induced.Adj ⟨a.1.1, _⟩ ⟨b.1.1, _⟩ ↔
                coreG.induced.Adj a.1 b.1
              exact deleteVerts_induced_adj_iff coreG D ⟨a.1.1, _⟩ ⟨b.1.1, _⟩ }
        refine ⟨?_, ?_, ?_⟩
        · rw [isFeedbackVertexSet_iff]
          intro v p hp
          exact hDacyc (p.map hDf_iso.toHom) (hp.map hDf_iso.injective)
        · intro u hu hnot
          rw [isFeedbackVertexSet_iff] at hnot
          have huD : u.1 ∈ D := (Finset.mem_filter.mp hu).2
          apply hDmin u.1 huD
          let hiso_u : (deleteVerts coreG (D.filter (fun x => decide (x ≠ u.1)))).induced ≃g
              coreG.induced.induce ((Df.erase u : Finset _) : Set _)ᶜ :=
            { toFun := fun v => ⟨⟨v.1, (mem_deleteVerts_vertices.mp v.2).1⟩, fun h => by
                obtain ⟨hne, hvDf⟩ := Finset.mem_erase.mp h
                have hvD : v.1 ∈ D := (Finset.mem_filter.mp hvDf).2
                have hne' : v.1 ≠ u.1 := fun heq => hne (Subtype.ext heq)
                exact (mem_deleteVerts_vertices.mp v.2).2
                  (List.mem_filter.mpr ⟨hvD, decide_eq_true hne'⟩)⟩
              invFun := fun v => ⟨v.1.1, mem_deleteVerts_vertices.mpr ⟨v.1.2, fun h => by
                obtain ⟨hvD, hne⟩ := List.mem_filter.mp h
                have hne' : v.1 ≠ u := fun heq => (of_decide_eq_true hne) (congrArg Subtype.val heq)
                exact v.2 (Finset.mem_erase.mpr ⟨hne',
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvD⟩⟩)⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := by
                intro a b
                change coreG.induced.Adj ⟨a.1, _⟩ ⟨b.1, _⟩ ↔
                  (deleteVerts coreG _).induced.Adj a b
                exact (deleteVerts_induced_adj_iff coreG _ a b).symm }
          intro v p hp
          exact hnot (p.map hiso_u.toHom) (hp.map hiso_u.injective)
        · intro f
          have himg : Df.image Subtype.val = D.toFinset := by
            ext v
            simp only [Df, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              List.mem_toFinset]
            exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hv => ⟨⟨v, hDmem v hv⟩, hv, rfl⟩⟩
          rw [← List.sum_toFinset _ hDnd, ← himg,
            Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
      -- Split on `findIsoCycle coreG`
      cases hcyc : findIsoCycle coreG with
      | some cyc =>
        set minW := cyc.foldl (fun acc v => min acc (lookupW w v)) (lookupW w (cyc.getD 0 0))
        set w' := vs.map (fun v =>
          (v, if cyc.any (· == v) then lookupW w v - minW else lookupW w v))
        set Z := vs.filter (fun v => lookupW w' v == 0)
        have hstep_eq : fvsForwardStep (curG, w, []) = (deleteVerts coreG Z, w', [(coreG, Z)]) := by
          rw [fvsForwardStep_eq]; simp only [coreG, vs, hempty_f, Bool.false_eq_true, ↓reduceIte,
            hcyc, minW, w', Z]
        rw [hstep_eq, fvsForwardStep_trace_append, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        obtain ⟨hcyc_nd, hcyc_ne, hcyc_mem, hcyc_conn, hcyc_closed, hcyc_deg2⟩ :=
          (findIsoCycle_spec hmin2).1 cyc hcyc
        -- `minW` is the minimum of `lookupW w` over `cyc`, attained at some `u0 ∈ cyc`
        have hminW_spec : (∀ v ∈ cyc, minW ≤ lookupW w v) ∧ (∃ u0 ∈ cyc, lookupW w u0 = minW) := by
          have hgen : ∀ (xs : List ℕ) (a : ℕ),
              let m := xs.foldl (fun acc v => min acc (lookupW w v)) a
              m ≤ a ∧ (∀ v ∈ xs, m ≤ lookupW w v) ∧ (m = a ∨ ∃ u ∈ xs, lookupW w u = m) := by
            intro xs
            induction xs with
            | nil => intro a; exact ⟨le_rfl, (fun _ h => by cases h), Or.inl rfl⟩
            | cons x xs ihx =>
              intro a
              dsimp only [List.foldl_cons]
              obtain ⟨h1, h2, h3⟩ := ihx (min a (lookupW w x))
              refine ⟨h1.trans (min_le_left _ _), fun v hv => ?_, ?_⟩
              · rcases List.mem_cons.mp hv with rfl | hv'
                · exact h1.trans (min_le_right _ _)
                · exact h2 v hv'
              · rcases h3 with heq | ⟨u, hu, hu_eq⟩
                · rcases min_choice a (lookupW w x) with hm | hm
                  · exact Or.inl (heq.trans hm)
                  · exact Or.inr ⟨x, List.mem_cons_self .., (heq.trans hm).symm⟩
                · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hu_eq⟩
          obtain ⟨h1, h2, h3⟩ := hgen cyc (lookupW w (cyc.getD 0 0))
          refine ⟨h2, ?_⟩
          rcases h3 with heq | ⟨u, hu, hu_eq⟩
          · have hpos : 0 < cyc.length := List.length_pos_of_ne_nil hcyc_ne
            refine ⟨cyc.getD 0 0, ?_, heq.symm⟩
            rw [List.getD_eq_getElem _ _ hpos]; exact List.getElem_mem hpos
          · exact ⟨u, hu, hu_eq⟩
        have hvs_nd : vs.Nodup := Graph.nodup_distinctVertices coreG
        have hw'_val : ∀ v ∈ vs, lookupW w' v =
            if cyc.any (· == v) then lookupW w v - minW else lookupW w v := fun v hv =>
          lookupW_map_of_nodup hvs_nd _ hv
        -- `Z` is nonempty (contains `u0`), so `(deleteVerts coreG Z)` has `< vs.length` vertices
        obtain ⟨u0, hu0_cyc, hu0_min⟩ := hminW_spec.2
        have hu0_vs : u0 ∈ vs := Graph.mem_distinctVertices.mpr (hcyc_mem u0 hu0_cyc)
        have hu0_Z : u0 ∈ Z := by
          refine List.mem_filter.mpr ⟨hu0_vs, ?_⟩
          rw [hw'_val u0 hu0_vs]
          have : cyc.any (· == u0) = true := List.any_eq_true.mpr ⟨u0, hu0_cyc, by simp⟩
          simp [this, hu0_min]
        have hnext_lt : (deleteVerts coreG Z).distinctVertices.length < vs.length := by
          have hsub : (deleteVerts coreG Z).distinctVertices.toFinset ⊂ vs.toFinset := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun v hv => ?_, fun heq => ?_⟩
            · have hv' := mem_deleteVerts_vertices.mp (Graph.mem_distinctVertices.mp
                (List.mem_toFinset.mp hv))
              exact List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr hv'.1)
            · have h1 : u0 ∈ (deleteVerts coreG Z).distinctVertices.toFinset := by
                rw [heq]; exact List.mem_toFinset.mpr hu0_vs
              exact (mem_deleteVerts_vertices.mp (Graph.mem_distinctVertices.mp
                (List.mem_toFinset.mp h1))).2 hu0_Z
          have hcard := Finset.card_lt_card hsub
          rwa [List.toFinset_card_of_nodup (Graph.nodup_distinctVertices _),
            List.toFinset_card_of_nodup hvs_nd] at hcard
        obtain ⟨hsub_nd, hsub_mem, hsub_acyc, hsub_min, hsub_wt⟩ :=
          ih (deleteVerts coreG Z) w' (by omega)
        set D_sub := (((fvsForwardStep)^[fuel] (deleteVerts coreG Z, w', [])).2.2).foldl
          (fun D_sub step => fvsPruneBatch step.1 D_sub step.2) []
        have hZnd : Z.Nodup := hvs_nd.filter _
        have hZmem : ∀ v ∈ Z, v ∈ coreG.vertices := fun v hv =>
          Graph.mem_distinctVertices.mp (List.mem_filter.mp hv).1
        obtain ⟨hDnd, hDmem, hDsub, hDacyc, hDmin⟩ :=
          fvsPruneBatch_spec hsub_nd hsub_mem hsub_acyc hsub_min hZnd hZmem
        set D := fvsPruneBatch coreG D_sub Z
        refine ⟨hDnd, fun v hv => hcore_vert v (hDmem v hv),
          (isAcyclic_deleteVerts_iff_core curG D).mpr (by rwa [← restrictToCore_eq curG]),
          fun u hu hnot =>
            hDmin u hu (by
              have h := (isAcyclic_deleteVerts_iff_core curG _).mp hnot
              rwa [← restrictToCore_eq curG] at h), ?_⟩
        intro F hF
        obtain ⟨Fc, hFc, hFc_wt⟩ := hF_to_core F hF
        obtain ⟨hDf_fvs, hDf_min, hDf_sum⟩ := hD_finset D hDnd hDmem hDacyc hDmin
        classical
        let Df : Finset { u // u ∈ coreG.vertices } := Finset.univ.filter (fun v => v.1 ∈ D)
        let Cf : Finset { u // u ∈ coreG.vertices } := Finset.univ.filter (fun v => v.1 ∈ cyc)
        have hCf_ne : Cf.Nonempty := by
          exact ⟨⟨u0, hcyc_mem u0 hu0_cyc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0_cyc⟩⟩
        have hCf_conn : ∀ u (hu : u ∈ Cf), ∀ v (hv : v ∈ Cf),
            (coreG.induced.induce (Cf : Set _)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
          intro u hu v hv
          have huC : u.1 ∈ cyc := (Finset.mem_filter.mp hu).2
          have hvC : v.1 ∈ cyc := (Finset.mem_filter.mp hv).2
          obtain ⟨_, _, hreach⟩ := hcyc_conn u.1 huC v.1 hvC
          obtain ⟨wk⟩ := hreach
          -- Lift `wk` into `coreG.induced.induce Cf` since `cyc` is closed under adjacency!
          have hlift : ∀ {a b : { x // x ∈ coreG.vertices }} (w0 : coreG.induced.Walk a b)
              (ha : a ∈ Cf) (hb : b ∈ Cf),
              (coreG.induced.induce (Cf : Set _)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
            intro a b w0
            induction w0 with
            | nil => intro ha hb; exact SimpleGraph.Reachable.rfl
            | @cons a' b' c' hadj tail ihw =>
              intro ha' hc'
              have haC : a'.1 ∈ cyc := (Finset.mem_filter.mp ha').2
              have hbC : b'.1 ∈ cyc := hcyc_closed a'.1 haC b' ⟨a'.2, hadj⟩
              have hb' : b' ∈ Cf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbC⟩
              have hadj' : (coreG.induced.induce (Cf : Set _)).Adj ⟨a', ha'⟩ ⟨b', hb'⟩ := hadj
              exact hadj'.reachable.trans (ihw hb' hc')
          exact hlift wk hu hv
        obtain ⟨hD_cap_le1, hF_cap_ge1⟩ := fvs_isolated_cycle_bounds coreG.induced hCf_ne hCf_conn
          (fun u hu v hadj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hcyc_closed u.1 (Finset.mem_filter.mp hu).2 v ⟨u.2, hadj⟩⟩)
          (fun u hu => hcyc_deg2 u (Finset.mem_filter.mp hu).2)
          hDf_fvs hDf_min hFc
        -- Restrict `Fc` to `deleteVerts coreG Z` for the inductive hypothesis `hsub_wt`
        let F_next : Finset { u // u ∈ (deleteVerts coreG Z).vertices } :=
          Finset.univ.filter (fun v => ⟨v.1, (mem_deleteVerts_vertices.mp v.2).1⟩ ∈ Fc)
        have hF_next_fvs : (deleteVerts coreG Z).induced.IsFeedbackVertexSet (F_next : Set _) := by
          rw [isFeedbackVertexSet_iff] at hFc ⊢
          let emb : (deleteVerts coreG Z).induced.induce (F_next : Set _)ᶜ ↪g
              coreG.induced.induce (Fc : Set _)ᶜ :=
            { toFun := fun v => ⟨⟨v.1.1, (mem_deleteVerts_vertices.mp v.1.2).1⟩, fun h =>
                v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
              inj' := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) h))
              map_rel_iff' := by
                intro a b
                change coreG.induced.Adj ⟨a.1.1, _⟩ ⟨b.1.1, _⟩ ↔
                  (deleteVerts coreG Z).induced.Adj a.1 b.1
                exact (deleteVerts_induced_adj_iff coreG Z a.1 b.1).symm }
          intro v p hp
          exact hFc (p.map emb.toHom) (hp.map emb.injective)
        have hwt_sub := hsub_wt F_next hF_next_fvs
        -- Compare `∑_{v ∈ Df} w'(v)` with `(D_sub.map (lookupW w')).sum` (using `w' = 0` on `Z`!)
        have hDw'_le : ∑ v ∈ Df, lookupW w' v.1 ≤ (D_sub.map (lookupW w')).sum := by
          rw [← hDf_sum (lookupW w'), ← List.sum_toFinset _ hDnd, ← List.sum_toFinset _ hsub_nd]
          have hzeroZ : ∀ v ∈ D.toFinset, v ∉ D_sub.toFinset → lookupW w' v = 0 := by
            intro v hv hvNot
            have hvD : v ∈ D := List.mem_toFinset.mp hv
            rcases hDsub v hvD with h1 | h2
            · exact (hvNot (List.mem_toFinset.mpr h1)).elim
            · exact beq_iff_eq.mp (List.mem_filter.mp h2).2
          calc ∑ v ∈ D.toFinset, lookupW w' v
              = ∑ v ∈ D.toFinset ∩ D_sub.toFinset, lookupW w' v := by
                symm
                refine Finset.sum_subset Finset.inter_subset_left fun v hv hvNot => ?_
                exact hzeroZ v hv (fun h => hvNot (Finset.mem_inter.mpr ⟨hv, h⟩))
            _ ≤ ∑ v ∈ D_sub.toFinset, lookupW w' v :=
                Finset.sum_le_sum_of_subset Finset.inter_subset_right
        have hFw'_le : ∑ v ∈ F_next, lookupW w' v.1 ≤ ∑ v ∈ Fc, lookupW w' v.1 := by
          let lift : { u // u ∈ (deleteVerts coreG Z).vertices } → { u // u ∈ coreG.vertices } :=
            fun v => ⟨v.1, (mem_deleteVerts_vertices.mp v.2).1⟩
          have hinj : Function.Injective lift := fun a b h =>
            Subtype.ext (congrArg (Subtype.val : { u // u ∈ coreG.vertices } → ℕ) h)
          have hsub : F_next.image lift ⊆ Fc := by
            intro x hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp hv).2
          calc ∑ v ∈ F_next, lookupW w' v.1 = ∑ x ∈ F_next.image lift, lookupW w' x.1 := by
                rw [Finset.sum_image (fun a _ b _ h => hinj h)]
            _ ≤ ∑ x ∈ Fc, lookupW w' x.1 := Finset.sum_le_sum_of_subset hsub
        -- Decompose `w(v) = w'(v) + minW * 1_{v ∈ Cf}` on both `Df` and `Fc`
        have hdecomp : ∀ (S : Finset { u // u ∈ coreG.vertices }),
            ∑ v ∈ S, lookupW w v.1 = ∑ v ∈ S, lookupW w' v.1 + minW * (S ∩ Cf).card := by
          intro S
          have hterm : ∀ v ∈ S, lookupW w v.1 =
              lookupW w' v.1 + (if v ∈ Cf then minW else 0) := by
            intro v _
            rw [hw'_val v.1 (Graph.mem_distinctVertices.mpr v.2)]
            by_cases hvC : v ∈ Cf
            · have hv_cyc : v.1 ∈ cyc := (Finset.mem_filter.mp hvC).2
              have hany : cyc.any (· == v.1) = true := List.any_eq_true.mpr ⟨v.1, hv_cyc, by simp⟩
              have hle := hminW_spec.1 v.1 hv_cyc
              simp only [hvC, hany, ↓reduceIte]
              omega
            · have hv_not : v.1 ∉ cyc := fun h => hvC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have hany : cyc.any (· == v.1) = false := by
                simp only [List.any_eq_false, beq_iff_eq]
                intro x hx hxv; exact hv_not (hxv ▸ hx)
              simp only [hvC, hany, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_ite, Finset.sum_const_zero, Nat.add_zero, Finset.sum_const, smul_eq_mul,
            mul_comm]
          simp only [Finset.filter_mem_eq_inter]
        rw [hDf_sum (lookupW w), hdecomp Df]
        have hF_decomp := hdecomp Fc
        nlinarith
      | none =>
        set u0 := vs.getD 0 0
        set uStar := vs.foldl (fun best v =>
          let wb := lookupW w best
          let db := degInGraph coreG best - 1
          let wv := lookupW w v
          let dv := degInGraph coreG v - 1
          if wv * db < wb * dv then v else best) u0
        set wu := lookupW w uStar
        set du := degInGraph coreG uStar - 1
        set w' := vs.map (fun v => (v, lookupW w v * du - wu * (degInGraph coreG v - 1)))
        set Z := vs.filter (fun v => lookupW w' v == 0)
        have hstep_eq : fvsForwardStep (curG, w, []) = (deleteVerts coreG Z, w', [(coreG, Z)]) := by
          rw [fvsForwardStep_eq]; simp only [coreG, vs, hempty_f, Bool.false_eq_true, ↓reduceIte,
            hcyc, u0, uStar, wu, du, w', Z]
        rw [hstep_eq, fvsForwardStep_trace_append, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        have hvs_nd : vs.Nodup := Graph.nodup_distinctVertices coreG
        have hvs_deg2 : ∀ v ∈ vs, 2 ≤ degInGraph coreG v := fun v hv => by
          have hvG : v ∈ coreG.vertices := Graph.mem_distinctVertices.mp hv
          rw [degInGraph_eq_degree ⟨v, hvG⟩]
          exact hmin2 ⟨v, hvG⟩
        have hu0_vs : u0 ∈ vs := by
          have hpos : 0 < vs.length := List.length_pos_of_ne_nil hvs_ne
          rw [show u0 = vs[0]'hpos from List.getD_eq_getElem vs 0 hpos]
          exact List.getElem_mem hpos
        -- `uStar ∈ vs` minimizes `w(v) / (deg(v) - 1)` across all `v ∈ vs`
        have huStar_spec : uStar ∈ vs ∧
            ∀ v ∈ vs, wu * (degInGraph coreG v - 1) ≤ lookupW w v * du := by
          have hgen : ∀ (xs : List ℕ) (best : ℕ),
              (∀ v ∈ xs, v ∈ vs) → best ∈ vs →
              let res := xs.foldl (fun b v =>
                if lookupW w v * (degInGraph coreG b - 1) < lookupW w b * (degInGraph coreG v - 1)
                then v else b) best
              res ∈ vs ∧
              lookupW w res * (degInGraph coreG best - 1) ≤
                lookupW w best * (degInGraph coreG res - 1) ∧
              (∀ v ∈ xs, lookupW w res * (degInGraph coreG v - 1) ≤
                lookupW w v * (degInGraph coreG res - 1)) := by
            intro xs
            induction xs with
            | nil =>
              intro best _ hbest
              exact ⟨hbest, le_rfl, fun _ h => by cases h⟩
            | cons x xs ihx =>
              intro best hxs hbest
              dsimp only [List.foldl_cons]
              have hx_vs : x ∈ vs := hxs x (List.mem_cons_self ..)
              have hdx : 1 ≤ degInGraph coreG x - 1 := by have := hvs_deg2 x hx_vs; omega
              have hdb : 1 ≤ degInGraph coreG best - 1 := by have := hvs_deg2 best hbest; omega
              by_cases hlt : lookupW w x * (degInGraph coreG best - 1) <
                  lookupW w best * (degInGraph coreG x - 1)
              · simp only [hlt, ↓reduceIte]
                obtain ⟨hr_vs, hr_x, hr_xs⟩ :=
                  ihx x (fun v hv => hxs v (List.mem_cons_of_mem _ hv)) hx_vs
                refine ⟨hr_vs, ?_, fun v hv => ?_⟩
                · -- Transitivity: `w(r)/d(r) ≤ w(x)/d(x) < w(best)/d(best)`
                  set r := xs.foldl (fun b v =>
                    if lookupW w v * (degInGraph coreG b - 1) <
                        lookupW w b * (degInGraph coreG v - 1)
                    then v else b) x
                  have h1 : lookupW w r * (degInGraph coreG best - 1) * (degInGraph coreG x - 1) ≤
                      lookupW w best * (degInGraph coreG r - 1) * (degInGraph coreG x - 1) := by
                    calc lookupW w r * (degInGraph coreG best - 1) * (degInGraph coreG x - 1)
                        = (lookupW w r * (degInGraph coreG x - 1)) *
                            (degInGraph coreG best - 1) := by ring
                      _ ≤ (lookupW w x * (degInGraph coreG r - 1)) * (degInGraph coreG best - 1) :=
                          Nat.mul_le_mul_right _ hr_x
                      _ = (lookupW w x * (degInGraph coreG best - 1)) *
                            (degInGraph coreG r - 1) := by ring
                      _ ≤ (lookupW w best * (degInGraph coreG x - 1)) * (degInGraph coreG r - 1) :=
                          Nat.mul_le_mul_right _ hlt.le
                      _ = lookupW w best * (degInGraph coreG r - 1) * (degInGraph coreG x - 1) := by
                          ring
                  exact Nat.le_of_mul_le_mul_right h1 hdx
                · rcases List.mem_cons.mp hv with rfl | hv'
                  · exact hr_x
                  · exact hr_xs v hv'
              · simp only [hlt, ↓reduceIte]
                obtain ⟨hr_vs, hr_b, hr_xs⟩ :=
                  ihx best (fun v hv => hxs v (List.mem_cons_of_mem _ hv)) hbest
                have hle : lookupW w best * (degInGraph coreG x - 1) ≤
                    lookupW w x * (degInGraph coreG best - 1) := Nat.le_of_not_lt hlt
                refine ⟨hr_vs, hr_b, fun v hv => ?_⟩
                rcases List.mem_cons.mp hv with hvx | hv'
                · subst hvx
                  set r := xs.foldl (fun b u =>
                    if lookupW w u * (degInGraph coreG b - 1) <
                        lookupW w b * (degInGraph coreG u - 1)
                    then u else b) best
                  have h1 : lookupW w r * (degInGraph coreG v - 1) * (degInGraph coreG best - 1) ≤
                      lookupW w v * (degInGraph coreG r - 1) * (degInGraph coreG best - 1) := by
                    calc lookupW w r * (degInGraph coreG v - 1) * (degInGraph coreG best - 1)
                        = (lookupW w r * (degInGraph coreG best - 1)) *
                            (degInGraph coreG v - 1) := by ring
                      _ ≤ (lookupW w best * (degInGraph coreG r - 1)) * (degInGraph coreG v - 1) :=
                          Nat.mul_le_mul_right _ hr_b
                      _ = (lookupW w best * (degInGraph coreG v - 1)) *
                            (degInGraph coreG r - 1) := by ring
                      _ ≤ (lookupW w v * (degInGraph coreG best - 1)) * (degInGraph coreG r - 1) :=
                          Nat.mul_le_mul_right _ hle
                      _ = lookupW w v * (degInGraph coreG r - 1) * (degInGraph coreG best - 1) := by
                          ring
                  exact Nat.le_of_mul_le_mul_right h1 hdb
                · exact hr_xs v hv'
          obtain ⟨h1, _, h3⟩ := hgen vs u0 (fun _ h => h) hu0_vs
          exact ⟨h1, h3⟩
        have hdu_pos : 1 ≤ du := by have := hvs_deg2 uStar huStar_spec.1; omega
        have hw'_val : ∀ v ∈ vs, lookupW w' v =
            lookupW w v * du - wu * (degInGraph coreG v - 1) := fun v hv =>
          lookupW_map_of_nodup hvs_nd _ hv
        have huStar_Z : uStar ∈ Z := by
          refine List.mem_filter.mpr ⟨huStar_spec.1, ?_⟩
          rw [hw'_val uStar huStar_spec.1]
          simp [wu, du]
        have hnext_lt : (deleteVerts coreG Z).distinctVertices.length < vs.length := by
          have hsub : (deleteVerts coreG Z).distinctVertices.toFinset ⊂ vs.toFinset := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun v hv => ?_, fun heq => ?_⟩
            · have hv' := mem_deleteVerts_vertices.mp (Graph.mem_distinctVertices.mp
                (List.mem_toFinset.mp hv))
              exact List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr hv'.1)
            · have h1 : uStar ∈ (deleteVerts coreG Z).distinctVertices.toFinset := by
                rw [heq]; exact List.mem_toFinset.mpr huStar_spec.1
              exact (mem_deleteVerts_vertices.mp (Graph.mem_distinctVertices.mp
                (List.mem_toFinset.mp h1))).2 huStar_Z
          have hcard := Finset.card_lt_card hsub
          rwa [List.toFinset_card_of_nodup (Graph.nodup_distinctVertices _),
            List.toFinset_card_of_nodup hvs_nd] at hcard
        obtain ⟨hsub_nd, hsub_mem, hsub_acyc, hsub_min, hsub_wt⟩ :=
          ih (deleteVerts coreG Z) w' (by omega)
        set D_sub := (((fvsForwardStep)^[fuel] (deleteVerts coreG Z, w', [])).2.2).foldl
          (fun D_sub step => fvsPruneBatch step.1 D_sub step.2) []
        have hZnd : Z.Nodup := hvs_nd.filter _
        have hZmem : ∀ v ∈ Z, v ∈ coreG.vertices := fun v hv =>
          Graph.mem_distinctVertices.mp (List.mem_filter.mp hv).1
        obtain ⟨hDnd, hDmem, hDsub, hDacyc, hDmin⟩ :=
          fvsPruneBatch_spec hsub_nd hsub_mem hsub_acyc hsub_min hZnd hZmem
        set D := fvsPruneBatch coreG D_sub Z
        refine ⟨hDnd, fun v hv => hcore_vert v (hDmem v hv),
          (isAcyclic_deleteVerts_iff_core curG D).mpr (by rwa [← restrictToCore_eq curG]),
          fun u hu hnot =>
            hDmin u hu (by
              have h := (isAcyclic_deleteVerts_iff_core curG _).mp hnot
              rwa [← restrictToCore_eq curG] at h), ?_⟩
        intro F hF
        obtain ⟨Fc, hFc, hFc_wt⟩ := hF_to_core F hF
        obtain ⟨hDf_fvs, hDf_min, hDf_sum⟩ := hD_finset D hDnd hDmem hDacyc hDmin
        classical
        let Df : Finset { u // u ∈ coreG.vertices } := Finset.univ.filter (fun v => v.1 ∈ D)
        have hno_iso := (findIsoCycle_spec hmin2).2 hcyc
        have hlr := fvs_local_ratio_bound coreG.induced hmin2 hno_iso hDf_fvs hDf_min hFc
        let F_next : Finset { u // u ∈ (deleteVerts coreG Z).vertices } :=
          Finset.univ.filter (fun v => ⟨v.1, (mem_deleteVerts_vertices.mp v.2).1⟩ ∈ Fc)
        have hF_next_fvs : (deleteVerts coreG Z).induced.IsFeedbackVertexSet (F_next : Set _) := by
          rw [isFeedbackVertexSet_iff] at hFc ⊢
          let emb : (deleteVerts coreG Z).induced.induce (F_next : Set _)ᶜ ↪g
              coreG.induced.induce (Fc : Set _)ᶜ :=
            { toFun := fun v => ⟨⟨v.1.1, (mem_deleteVerts_vertices.mp v.1.2).1⟩, fun h =>
                v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
              inj' := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) h))
              map_rel_iff' := by
                intro a b
                change coreG.induced.Adj ⟨a.1.1, _⟩ ⟨b.1.1, _⟩ ↔
                  (deleteVerts coreG Z).induced.Adj a.1 b.1
                exact (deleteVerts_induced_adj_iff coreG Z a.1 b.1).symm }
          intro v p hp
          exact hFc (p.map emb.toHom) (hp.map emb.injective)
        have hwt_sub := hsub_wt F_next hF_next_fvs
        have hDw'_le : ∑ v ∈ Df, lookupW w' v.1 ≤ (D_sub.map (lookupW w')).sum := by
          rw [← hDf_sum (lookupW w'), ← List.sum_toFinset _ hDnd, ← List.sum_toFinset _ hsub_nd]
          have hzeroZ : ∀ v ∈ D.toFinset, v ∉ D_sub.toFinset → lookupW w' v = 0 := by
            intro v hv hvNot
            rcases hDsub v (List.mem_toFinset.mp hv) with h1 | h2
            · exact (hvNot (List.mem_toFinset.mpr h1)).elim
            · exact beq_iff_eq.mp (List.mem_filter.mp h2).2
          calc ∑ v ∈ D.toFinset, lookupW w' v
              = ∑ v ∈ D.toFinset ∩ D_sub.toFinset, lookupW w' v := by
                symm
                refine Finset.sum_subset Finset.inter_subset_left fun v hv hvNot => ?_
                exact hzeroZ v hv (fun h => hvNot (Finset.mem_inter.mpr ⟨hv, h⟩))
            _ ≤ ∑ v ∈ D_sub.toFinset, lookupW w' v :=
                Finset.sum_le_sum_of_subset Finset.inter_subset_right
        have hFw'_le : ∑ v ∈ F_next, lookupW w' v.1 ≤ ∑ v ∈ Fc, lookupW w' v.1 := by
          let lift : { u // u ∈ (deleteVerts coreG Z).vertices } → { u // u ∈ coreG.vertices } :=
            fun v => ⟨v.1, (mem_deleteVerts_vertices.mp v.2).1⟩
          have hinj : Function.Injective lift := fun a b h =>
            Subtype.ext (congrArg (Subtype.val : { u // u ∈ coreG.vertices } → ℕ) h)
          have hsub : F_next.image lift ⊆ Fc := by
            intro x hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp hv).2
          calc ∑ v ∈ F_next, lookupW w' v.1 = ∑ x ∈ F_next.image lift, lookupW w' x.1 := by
                rw [Finset.sum_image (fun a _ b _ h => hinj h)]
            _ ≤ ∑ x ∈ Fc, lookupW w' x.1 := Finset.sum_le_sum_of_subset hsub
        have hdecomp : ∀ (S : Finset { u // u ∈ coreG.vertices }),
            du * ∑ v ∈ S, lookupW w v.1 =
              ∑ v ∈ S, lookupW w' v.1 + wu * ∑ v ∈ S, (coreG.induced.degree v - 1) := by
          intro S
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hv_vs : v.1 ∈ vs := Graph.mem_distinctVertices.mpr v.2
          rw [hw'_val v.1 hv_vs, ← degInGraph_eq_degree v]
          have hle := huStar_spec.2 v.1 hv_vs
          have hcomm : du * lookupW w v.1 = lookupW w v.1 * du := Nat.mul_comm ..
          omega
        have hmul_le : du * ∑ v ∈ Df, lookupW w v.1 ≤ du * (7 * ∑ v ∈ Fc, lookupW w v.1) := by
          rw [hdecomp Df, show du * (7 * ∑ v ∈ Fc, lookupW w v.1) =
              7 * (du * ∑ v ∈ Fc, lookupW w v.1) by ring, hdecomp Fc]
          have h1 : ∑ v ∈ Df, lookupW w' v.1 ≤ 7 * ∑ v ∈ Fc, lookupW w' v.1 :=
            hDw'_le.trans (hwt_sub.trans (Nat.mul_le_mul_left 7 hFw'_le))
          have h2 : wu * ∑ v ∈ Df, (coreG.induced.degree v - 1) ≤
              7 * (wu * ∑ v ∈ Fc, (coreG.induced.degree v - 1)) := by
            calc wu * ∑ v ∈ Df, (coreG.induced.degree v - 1)
                ≤ wu * (7 * ∑ v ∈ Fc, (coreG.induced.degree v - 1)) :=
                  Nat.mul_le_mul_left wu hlr
              _ = 7 * (wu * ∑ v ∈ Fc, (coreG.induced.degree v - 1)) := by ring
          omega
        rw [hDf_sum (lookupW w)]
        exact (Nat.le_of_mul_le_mul_left hmul_le hdu_pos).trans (Nat.mul_le_mul_left 7 hFc_wt)

/-- **Main correctness theorem for `fvsApprox`**: `fvsApprox G` is a duplicate-free subset of
`G.vertices` whose deletion makes `G.induced` acyclic, with
`(fvsApprox G).length ≤ 7 * graphFVN G`. -/
theorem fvsApprox_spec (G : Graph) :
    (fvsApprox G).Nodup ∧ (∀ v ∈ fvsApprox G, v ∈ G.vertices) ∧
    (deleteVerts G (fvsApprox G)).induced.IsAcyclic ∧
    (fvsApprox G).length ≤ 7 * graphFVN G := by
  classical
  rw [fvsApprox_eq]
  obtain ⟨hnd, hmem, hacyc, _, hwt⟩ :=
    fvsLocalRatio_spec G.distinctVertices.length G (G.distinctVertices.map (fun v => (v, 1))) le_rfl
  refine ⟨hnd, hmem, hacyc, ?_⟩
  set D := (((fvsForwardStep)^[G.distinctVertices.length]
    (G, G.distinctVertices.map (fun v => (v, 1)), [])).2.2).foldl
    (fun D_sub step => fvsPruneBatch step.1 D_sub step.2) []
  obtain ⟨S, hScard, hSfvs⟩ := SimpleGraph.feedbackVertexNum_exists G.induced
  let Sf : Finset { u // u ∈ G.vertices } := S.toFinset
  have hSf_fvs : G.induced.IsFeedbackVertexSet (Sf : Set { u // u ∈ G.vertices }) := by
    simpa [Sf] using hSfvs
  have hbound := hwt Sf hSf_fvs
  have h1 : ∀ v ∈ G.vertices, lookupW (G.distinctVertices.map (fun u => (u, 1))) v = 1 :=
    fun v hv => lookupW_map_of_nodup (Graph.nodup_distinctVertices G) (fun _ => 1)
      (Graph.mem_distinctVertices.mpr hv)
  have hL : (D.map (lookupW (G.distinctVertices.map (fun u => (u, 1))))).sum = D.length := by
    have hmap : D.map (lookupW (G.distinctVertices.map (fun u => (u, 1)))) =
        List.replicate D.length 1 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_replicate]
        exact h1 _ (hmem _ (List.getElem_mem (by simpa using hi1)))
    rw [hmap]; simp
  have hR : ∑ v ∈ Sf, lookupW (G.distinctVertices.map (fun u => (u, 1))) v.1 = Sf.card := by
    calc ∑ v ∈ Sf, lookupW (G.distinctVertices.map (fun u => (u, 1))) v.1
        = ∑ _v ∈ Sf, 1 := Finset.sum_congr rfl fun v _ => h1 v.1 v.2
      _ = Sf.card := by simp
  have hFVN : Sf.card = graphFVN G := by
    rw [graphFVN_eq, ← hScard]
    have hcoe : (Sf : Set { u // u ∈ G.vertices }) = S := by simp [Sf]
    rw [← hcoe, Set.encard_coe_eq_coe_finsetCard]
    simp
  omega

end Papers.arxiv_2308_00501
