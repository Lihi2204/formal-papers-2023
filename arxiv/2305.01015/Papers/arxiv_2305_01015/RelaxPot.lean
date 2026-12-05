module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.Encoding
public import Papers.arxiv_2305_01015.HorizontalFree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Potential Relaxation and Theorem 8 in `P`

This module defines the unified polynomial-time edge-potential relaxation `GridInstance.relaxPot`
(used both for `P` membership of Theorem 8 and for the `NP` verifier of Theorem 7) and proves:

* `GridInstance.relaxPot_spec`: exact soundness and completeness of potential relaxation and
  `checkPotEdges` on any valid `GridInstance`;
* `computableInPolyTime_relaxPot` and `computableInPolyTime_checkPotEdges`: native polynomial-time
  computability under `encGridInstance`;
* `theorem8_in_P`: `ContinuousCollisionFreeHorizSet ∈ Cslib.Complexity.P encGridInstance`.
-/

namespace Papers.arxiv_2305_01015

open Turing.MultiTapeTM

public section

attribute [local fun_prop] encGridInstance_positions_polyTime encGridInstance_edges_polyTime
  encGridInstance_numCouplings_polyTime encGridInstance_ops_polyTime encGridInstance_mk_polyTime

/-! ### Unified polynomial-time potential relaxation (`relaxPot`) -/

/-- Edge displacement `(dx, dy)` along `(u, v)` restricted to `cOpt` (`none` = all operations,
`some c` = coupling `c` only), guarded so `|dx| ≤ 1 ∧ |dy| ≤ 1` unconditionally. -/
@[expose] def GridInstance.edgeDeltaOpt (inst : GridInstance) (cOpt : Option ℕ)
    (u v : ℕ) : ℤ × ℤ :=
  match inst.findOp u v with
  | none => (0, 0)
  | some o =>
    let matchC : Bool := match cOpt with
      | none => true
      | some c => o.2.2 == c
    let pu := inst.positions.getD u (0, 0)
    let pv := inst.positions.getD v (0, 0)
    if matchC && gridAdjBool pu pv then
      if o.2.1 then (pv.1 - pu.1, pv.2 - pu.2) else (pu.1 - pv.1, pu.2 - pv.2)
    else (0, 0)

private theorem edgeDeltaOpt_abs_le_one (inst : GridInstance) (cOpt : Option ℕ) (u v : ℕ) :
    (inst.edgeDeltaOpt cOpt u v).1.natAbs ≤ 1 ∧ (inst.edgeDeltaOpt cOpt u v).2.natAbs ≤ 1 := by
  unfold GridInstance.edgeDeltaOpt
  cases inst.findOp u v with
  | none => simp
  | some o =>
    dsimp only
    split_ifs with h1 h2
    · have hg : gridAdjBool (inst.positions.getD u (0, 0)) (inst.positions.getD v (0, 0)) = true :=
        (Bool.and_eq_true _ _).mp h1 |>.2
      rw [gridAdjBool_eq_true_iff] at hg
      dsimp only; omega
    · have hg : gridAdjBool (inst.positions.getD u (0, 0)) (inst.positions.getD v (0, 0)) = true :=
        (Bool.and_eq_true _ _).mp h1 |>.2
      rw [gridAdjBool_eq_true_iff] at hg
      dsimp only; omega
    · simp

/-- Semantic agreement of `edgeDeltaOpt none` with `OpSystem.edgeDelta`. -/
theorem GridInstance.edgeDeltaOpt_none_eq (inst : GridInstance) (hv : inst.Valid)
    (u v : Fin (inst.toShape hv).n) :
    inst.edgeDeltaOpt none u.val v.val = (inst.toOpSystem hv).edgeDelta u v := by
  unfold GridInstance.edgeDeltaOpt
  rw [OpSystem.edgeDelta_eq, inst.toOpSystem_op hv u v]
  cases hf : inst.findOp u.val v.val with
  | none => rfl
  | some o =>
    have hadj : (inst.toShape hv).adj.Adj u v :=
      (inst.toOpSystem hv).op_adj u v (by rw [inst.toOpSystem_op hv]; simp [hf])
    have hga := (inst.toShape hv).adj_grid hadj
    have hpu : inst.positions.getD u.val (0, 0) = (inst.toShape hv).pos u := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem u.isLt]; rfl
    have hpv : inst.positions.getD v.val (0, 0) = (inst.toShape hv).pos v := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem v.isLt]; rfl
    have hgb : gridAdjBool (inst.positions.getD u.val (0, 0))
        (inst.positions.getD v.val (0, 0)) = true := by
      rw [hpu, hpv, gridAdjBool_eq_true_iff, ← gridAdj_iff]; exact hga
    dsimp only
    rw [hgb, hpu, hpv]
    simp only [Bool.and_true, ↓reduceIte]
    cases hob : o.2.1 <;> simp [hob]

/-- Semantic agreement of `edgeDeltaOpt (some c)` with `OpSystem.couplingEdgeDelta`. -/
theorem GridInstance.edgeDeltaOpt_some_eq (inst : GridInstance) (hv : inst.Valid)
    (c : Fin (inst.toOpSystem hv).numCouplings) (u v : Fin (inst.toShape hv).n) :
    inst.edgeDeltaOpt (some c.val) u.val v.val = (inst.toOpSystem hv).couplingEdgeDelta c u v := by
  rw [OpSystem.couplingEdgeDelta_eq]
  have hc_iff : (inst.toOpSystem hv).coupling u v = some c ↔
      (inst.findOp u.val v.val).map (fun o => o.2.2) = some c.val := by
    rw [← inst.toOpSystem_coupling_map hv u v]
    cases (inst.toOpSystem hv).coupling u v with
    | none => simp
    | some c' => simp [Fin.ext_iff]
  have hnone := inst.edgeDeltaOpt_none_eq hv u v
  unfold GridInstance.edgeDeltaOpt at hnone ⊢
  cases hf : inst.findOp u.val v.val with
  | none =>
    have hnc : (inst.toOpSystem hv).coupling u v ≠ some c := fun h => by
      rw [hc_iff, hf] at h; cases h
    simp [hnc]
  | some o =>
    rw [hf] at hnone hc_iff
    by_cases hco : o.2.2 = c.val
    · have hcc : (inst.toOpSystem hv).coupling u v = some c := hc_iff.mpr (by simp [hco])
      simp only [hcc, ↓reduceIte, hco, beq_self_eq_true, Bool.true_and]
      simpa using hnone
    · have hnc : (inst.toOpSystem hv).coupling u v ≠ some c := fun h => by
        rw [hc_iff] at h; simp [hco] at h
      have hb : (o.2.2 == c.val) = false := beq_false_of_ne hco
      simp only [hnc, ↓reduceIte, hb, Bool.false_and, Bool.false_eq_true]

/-- One potential-relaxation step on state `List (Bool × (ℤ × ℤ))`. -/
@[expose] def GridInstance.potStep (inst : GridInstance) (cOpt : Option ℕ)
    (st : List (Bool × (ℤ × ℤ))) : List (Bool × (ℤ × ℤ)) :=
  st.zipIdx.map fun p =>
    if p.1.1 then p.1
    else
      match inst.edges.find? fun e =>
        (e.2 == p.2 && (st.getD e.1 (false, (0, 0))).1) ||
        (e.1 == p.2 && (st.getD e.2 (false, (0, 0))).1) with
      | none => (false, (0, 0))
      | some e =>
        let nbr := if e.2 == p.2 && (st.getD e.1 (false, (0, 0))).1 then e.1 else e.2
        let np := (st.getD nbr (false, (0, 0))).2
        let d := inst.edgeDeltaOpt cOpt nbr p.2
        (true, (np.1 + d.1, np.2 + d.2))

/-- Initial potential state: anchor `0` known at `(0, 0)`, all other vertices unknown. -/
@[expose] def GridInstance.potInit (inst : GridInstance) : List (Bool × (ℤ × ℤ)) :=
  (true, (0, 0)) :: List.replicate (inst.positions.length - 1) (false, (0, 0))

/-- Full `n`-step relaxation potential for `cOpt`. -/
@[expose] def GridInstance.relaxPot (inst : GridInstance) (cOpt : Option ℕ) :
    List (Bool × (ℤ × ℤ)) :=
  (inst.potStep cOpt)^[inst.positions.length] inst.potInit

/-- Check whether a relaxed potential vector `pot` satisfies the edge-potential equation along
every edge of `inst`. -/
@[expose] def GridInstance.checkPotEdges (inst : GridInstance) (cOpt : Option ℕ)
    (pot : List (Bool × (ℤ × ℤ))) : Bool :=
  pot.all (fun p => p.1) &&
  inst.edges.all fun e =>
    let pu := (pot.getD e.1 (false, (0, 0))).2
    let pv := (pot.getD e.2 (false, (0, 0))).2
    let d := inst.edgeDeltaOpt cOpt e.1 e.2
    (pu.1 + d.1 == pv.1) && (pu.2 + d.2 == pv.2)

/-- Exact specification of `relaxPot` and `checkPotEdges` on any valid `GridInstance`:
if any consistent edge potential `pot'` with `pot' 0 = (0, 0)` exists, `relaxPot` recovers it
exactly; conversely, `checkPotEdges = true` guarantees `relaxPot` is a consistent potential. -/
theorem GridInstance.relaxPot_spec (inst : GridInstance) (hv : inst.Valid) (cOpt : Option ℕ)
    (hanti : ∀ u v : Fin (inst.toShape hv).n,
      vecAdd (inst.edgeDeltaOpt cOpt u.val v.val) (inst.edgeDeltaOpt cOpt v.val u.val) = (0, 0)) :
    let pot := inst.relaxPot cOpt
    pot.length = (inst.toShape hv).n ∧
    (∀ v : Fin (inst.toShape hv).n, (pot.getD v.val (false, (0, 0))).1 = true) ∧
    (pot.getD 0 (false, (0, 0))).2 = (0, 0) ∧
    (inst.checkPotEdges cOpt pot = true ↔
      ∃ f : Fin (inst.toShape hv).n → ℤ × ℤ,
        f (inst.toShape hv).anchor = (0, 0) ∧
        ∀ u v : Fin (inst.toShape hv).n, (inst.toShape hv).adj.Adj u v →
          vecAdd (f u) (inst.edgeDeltaOpt cOpt u.val v.val) = f v) ∧
    (inst.checkPotEdges cOpt pot = true →
      ∀ u v : Fin (inst.toShape hv).n, (inst.toShape hv).adj.Adj u v →
        vecAdd (pot.getD u.val (false, (0, 0))).2 (inst.edgeDeltaOpt cOpt u.val v.val) =
          (pot.getD v.val (false, (0, 0))).2) := by
  rcases inst.valid_parts hv with ⟨hn, _, hedges, _, _, _⟩
  let S := inst.toShape hv
  have hn_eq : S.n = inst.positions.length := rfl
  have hstep_pres : ∀ k,
      let st := (inst.potStep cOpt)^[k] inst.potInit
      st.length = S.n ∧
      (st.getD 0 (false, (0, 0))) = (true, (0, 0)) ∧
      (∀ (v : Fin S.n) (p : S.adj.Walk S.anchor v), p.length ≤ k →
        (st.getD v.val (false, (0, 0))).1 = true) ∧
      (∀ (f : Fin S.n → ℤ × ℤ), f S.anchor = (0, 0) →
        (∀ u v : Fin S.n, S.adj.Adj u v →
          vecAdd (f u) (inst.edgeDeltaOpt cOpt u.val v.val) = f v) →
        ∀ v : Fin S.n, (st.getD v.val (false, (0, 0))).1 = true →
          (st.getD v.val (false, (0, 0))).2 = f v) := by
    intro k
    induction k with
    | zero =>
      dsimp only [Function.iterate_zero, id_eq, GridInstance.potInit]
      refine ⟨by simp [S, hn_eq]; omega, rfl, fun v p hp => ?_, fun f hf0 _ v hv_t => ?_⟩
      · cases p with
        | nil => rfl
        | cons _ _ => simp at hp
      · cases hval : v.val with
        | zero =>
          have hv0 : v = S.anchor := Fin.ext hval
          subst hv0; exact hf0.symm
        | succ j =>
          rw [List.getD_eq_getElem?_getD, hval, List.getElem?_cons_succ, List.getElem?_replicate]
            at hv_t
          split_ifs at hv_t <;> simp at hv_t
    | succ k ih =>
      rcases ih with ⟨hlen, h0, hdist, hrec⟩
      rw [Function.iterate_succ_apply']
      set st := (inst.potStep cOpt)^[k] inst.potInit
      have hlen' : (inst.potStep cOpt st).length = S.n := by
        unfold GridInstance.potStep; simp [hlen]
      have hget : ∀ (v : Fin S.n), (inst.potStep cOpt st).getD v.val (false, (0, 0)) =
          if (st.getD v.val (false, (0, 0))).1 then st.getD v.val (false, (0, 0))
          else
            match inst.edges.find? fun e =>
              (e.2 == v.val && (st.getD e.1 (false, (0, 0))).1) ||
              (e.1 == v.val && (st.getD e.2 (false, (0, 0))).1) with
            | none => (false, (0, 0))
            | some e =>
              let nbr := if e.2 == v.val && (st.getD e.1 (false, (0, 0))).1 then e.1 else e.2
              let np := (st.getD nbr (false, (0, 0))).2
              let d := inst.edgeDeltaOpt cOpt nbr v.val
              (true, (np.1 + d.1, np.2 + d.2)) := by
        intro v
        unfold GridInstance.potStep
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simp [hlen, v.isLt]), Option.map_some, Option.getD_some,
          List.getElem_zipIdx]
        simp only [zero_add]
        have hst_v : st[v.val]'(hlen.symm ▸ v.isLt) = st.getD v.val (false, (0, 0)) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ v.isLt)]; rfl
        rw [hst_v]
      refine ⟨hlen', ?_, fun v p hp => ?_, fun f hf0 hf_edge v hv_t => ?_⟩
      · have h0' := hget S.anchor
        have hanc0 : S.anchor.val = 0 := rfl
        rw [hanc0, h0] at h0'
        exact h0'
      · rw [hget v]
        by_cases hprev : (st.getD v.val (false, (0, 0))).1 = true
        · simp only [hprev, ↓reduceIte]
        · simp only [hprev, Bool.false_eq_true, ↓reduceIte]
          cases hp_cases : p with
          | nil =>
            have h0t : (st.getD S.anchor.val (false, (0, 0))).1 = true := by
              change (st.getD 0 (false, (0, 0))).1 = true; rw [h0]
            exact absurd h0t hprev
          | cons _ _ =>
            cases hpr : p.reverse with
            | nil =>
              have := congrArg SimpleGraph.Walk.length hpr
              rw [SimpleGraph.Walk.length_reverse, hp_cases] at this; simp at this
            | @cons _ w _ hvw rest =>
              have hrest_len : rest.reverse.length ≤ k := by
                have h1 := congrArg SimpleGraph.Walk.length hpr
                rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at h1
                rw [SimpleGraph.Walk.length_reverse]; omega
              have hw_t : (st.getD w.val (false, (0, 0))).1 = true :=
                hdist w rest.reverse hrest_len
              have hadj_vw : inst.adjBool v.val w.val = true := hvw
              rw [GridInstance.adjBool_eq] at hadj_vw
              simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true,
                beq_iff_eq] at hadj_vw
              rcases hadj_vw.2 with ⟨e₀, he₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · have hex : ∃ e ∈ inst.edges,
                    ((e.2 == v.val && (st.getD e.1 (false, (0, 0))).1) ||
                     (e.1 == v.val && (st.getD e.2 (false, (0, 0))).1)) = true :=
                  ⟨e₀, he₀, by rw [h1, h2]; simp only [beq_self_eq_true, Bool.true_and, hw_t,
                    Bool.or_true]⟩
                rcases List.find?_isSome.mpr hex |> Option.isSome_iff_exists.mp with ⟨e, he⟩
                rw [he]
              · have hex : ∃ e ∈ inst.edges,
                    ((e.2 == v.val && (st.getD e.1 (false, (0, 0))).1) ||
                     (e.1 == v.val && (st.getD e.2 (false, (0, 0))).1)) = true :=
                  ⟨e₀, he₀, by rw [h1, h2]; simp only [beq_self_eq_true, Bool.true_and, hw_t,
                    Bool.true_or]⟩
                rcases List.find?_isSome.mpr hex |> Option.isSome_iff_exists.mp with ⟨e, he⟩
                rw [he]
      · rw [hget v] at hv_t ⊢
        by_cases hprev : (st.getD v.val (false, (0, 0))).1 = true
        · simp only [hprev, ↓reduceIte]
          exact hrec f hf0 hf_edge v hprev
        · simp only [hprev, Bool.false_eq_true, ↓reduceIte] at hv_t ⊢
          cases hfind : inst.edges.find? (fun e =>
            (e.2 == v.val && (st.getD e.1 (false, (0, 0))).1) ||
            (e.1 == v.val && (st.getD e.2 (false, (0, 0))).1)) with
          | none => rw [hfind] at hv_t; cases hv_t
          | some e =>
            have he_mem := List.mem_of_find?_eq_some hfind
            have he_p := List.find?_some hfind
            have he_ok := hedges e he_mem
            dsimp only
            by_cases hcond : (e.2 == v.val && (st.getD e.1 (false, (0, 0))).1) = true
            · simp only [hcond, ↓reduceIte]
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              let u : Fin S.n := ⟨e.1, he_ok.1⟩
              have hu_eq : (st.getD u.val (false, (0, 0))).2 = f u := hrec f hf0 hf_edge u hcond.2
              have huv : S.adj.Adj u v := by
                change inst.adjBool e.1 v.val = true
                rw [GridInstance.adjBool_eq]
                simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true,
                  beq_iff_eq]
                exact ⟨by have := he_ok.2.2.1; omega, e, he_mem, Or.inl ⟨rfl, hcond.1⟩⟩
              have hfuv := hf_edge u v huv
              rw [hu_eq]; exact hfuv
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              have hcf : (e.2 == v.val && (st.getD e.1 (false, (0, 0))).1) = false :=
                Bool.eq_false_iff.mpr hcond
              simp only [Bool.or_eq_true, hcf, Bool.false_eq_true, false_or,
                Bool.and_eq_true, beq_iff_eq] at he_p
              let u : Fin S.n := ⟨e.2, he_ok.2.1⟩
              have hu_eq : (st.getD u.val (false, (0, 0))).2 = f u := hrec f hf0 hf_edge u he_p.2
              have huv : S.adj.Adj u v := by
                change inst.adjBool e.2 v.val = true
                rw [GridInstance.adjBool_eq]
                simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true,
                  beq_iff_eq]
                exact ⟨by have := he_ok.2.2.1; omega, e, he_mem, Or.inr ⟨he_p.1, rfl⟩⟩
              have hfuv := hf_edge u v huv
              rw [hu_eq]; exact hfuv
  rcases hstep_pres S.n with ⟨hlen, h0, hdist, hrec⟩
  have hall_true : ∀ v : Fin S.n, ((inst.relaxPot cOpt).getD v.val (false, (0, 0))).1 = true := by
    intro v
    obtain ⟨w⟩ := S.connected S.anchor v
    let q := w.toPath
    have hq_len : q.1.length ≤ S.n := by
      have hnd := q.2.support_nodup
      have hcard : q.1.support.length ≤ Fintype.card (Fin S.n) := by
        simpa using List.Nodup.length_le_card hnd
      rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard; omega
    exact hdist v q.1 hq_len
  have hcheck_edges_imp : inst.checkPotEdges cOpt (inst.relaxPot cOpt) = true →
      ∀ u v : Fin S.n, S.adj.Adj u v →
        vecAdd ((inst.relaxPot cOpt).getD u.val (false, (0, 0))).2
          (inst.edgeDeltaOpt cOpt u.val v.val) =
          ((inst.relaxPot cOpt).getD v.val (false, (0, 0))).2 := by
    intro hc u v huv
    unfold GridInstance.checkPotEdges at hc
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
    have hadj : inst.adjBool u.val v.val = true := huv
    rw [GridInstance.adjBool_eq] at hadj
    simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hadj
    rcases hadj.2 with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rcases hc.2 e he with ⟨hx, hy⟩
      rw [h1, h2] at hx hy
      exact Prod.ext hx hy
    · rcases hc.2 e he with ⟨hx, hy⟩
      rw [h1, h2] at hx hy
      have ha := hanti u v
      have ha1 := congrArg Prod.fst ha
      have ha2 := congrArg Prod.snd ha
      simp only [vecAdd_fst, vecAdd_snd] at ha1 ha2
      exact Prod.ext (by rw [vecAdd_fst]; omega) (by rw [vecAdd_snd]; omega)
  refine ⟨hlen, hall_true, congrArg Prod.snd h0, ?_, hcheck_edges_imp⟩
  constructor
  · intro hc
    exact ⟨fun v => ((inst.relaxPot cOpt).getD v.val (false, (0, 0))).2,
      congrArg Prod.snd h0, hcheck_edges_imp hc⟩
  · rintro ⟨f, hf0, hf_edge⟩
    unfold GridInstance.checkPotEdges
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    constructor
    · intro p hp
      rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
      have hi' : i < S.n := hlen ▸ hi
      have ht := hall_true ⟨i, hi'⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at ht
      exact ht
    · intro e he
      have he_ok := hedges e he
      let u : Fin S.n := ⟨e.1, he_ok.1⟩
      let v : Fin S.n := ⟨e.2, he_ok.2.1⟩
      have hu : ((inst.relaxPot cOpt).getD u.val (false, (0, 0))).2 = f u :=
        hrec f hf0 hf_edge u (hall_true u)
      have hv' : ((inst.relaxPot cOpt).getD v.val (false, (0, 0))).2 = f v :=
        hrec f hf0 hf_edge v (hall_true v)
      have huv : S.adj.Adj u v := by
        change inst.adjBool e.1 e.2 = true
        rw [GridInstance.adjBool_eq]
        simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
        exact ⟨he_ok.2.2.1, e, he, Or.inl ⟨rfl, rfl⟩⟩
      have hfe := hf_edge u v huv
      rw [hu, hv']
      exact ⟨congrArg Prod.fst hfe, congrArg Prod.snd hfe⟩

/-! ### Polynomial-time computability of `relaxPot` and `checkPotEdges` -/

private theorem polyPair {α β₁ β₂ : Type} {encIn : α ↪ List Bool}
    {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {f : α → β₁} {g : α → β₂}
    (hf : ComputableInPolyTime f encIn enc₁) (hg : ComputableInPolyTime g encIn enc₂) :
    ComputableInPolyTime (fun x => (f x, g x)) encIn (encPair enc₁ enc₂) :=
  ComputableInPolyTime.pair hf hg

/-- `GridInstance.edgeDeltaOpt` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_edgeDeltaOpt :
    ComputableInPolyTime
      (fun p : (GridInstance × Option ℕ) × (ℕ × ℕ) => p.1.1.edgeDeltaOpt p.1.2 p.2.1 p.2.2)
      (encPair (encPair encGridInstance (encOption encNat)) (encPair encNat encNat))
      (encPair encIntBin encIntBin) := by
  let encIn := encPair (encPair encGridInstance (encOption encNat)) (encPair encNat encNat)
  let encOp := encPair (encPair encNat encNat) (encPair encBool encNat)
  let encQ := encPair encIn encOp
  have hfind : ComputableInPolyTime
      (fun p : (GridInstance × Option ℕ) × (ℕ × ℕ) => p.1.1.findOp p.2.1 p.2.2)
      encIn (encOption encOp) :=
    computableInPolyTime_findOp.comp (ComputableInPolyTime.pair (by fun_prop) (by fun_prop))
  have hpu : ComputableInPolyTime
      (fun q : ((GridInstance × Option ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) =>
        q.1.1.1.positions.getD q.1.2.1 (0, 0))
      encQ (encPair encIntBin encIntBin) :=
    ComputableInPolyTime.listGetD_binary ((0 : ℤ), (0 : ℤ))
      (l := fun q : ((GridInstance × Option ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) =>
        q.1.1.1.positions)
      (i := fun q => q.1.2.1) (by fun_prop) (by fun_prop)
  have hpv : ComputableInPolyTime
      (fun q : ((GridInstance × Option ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) =>
        q.1.1.1.positions.getD q.1.2.2 (0, 0))
      encQ (encPair encIntBin encIntBin) :=
    ComputableInPolyTime.listGetD_binary ((0 : ℤ), (0 : ℤ))
      (l := fun q : ((GridInstance × Option ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) =>
        q.1.1.1.positions)
      (i := fun q => q.1.2.2) (by fun_prop) (by fun_prop)
  have hmatch : ComputableInPolyTime
      (fun q : ((GridInstance × Option ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) =>
        match q.1.1.2 with | none => true | some c => q.2.2.2 == c)
      encQ encBool := by
    have hbody_m : ComputableInPolyTime
        (fun r : (((GridInstance × Option ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ))) × ℕ =>
          r.1.2.2.2 == r.2)
        (encPair encQ encNat) encBool :=
      ComputableInPolyTime.beq (encA := encPair encQ encNat) (encB := encNat)
        (left := fun r : (((GridInstance × Option ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ))) × ℕ =>
          r.1.2.2.2)
        (right := fun r => r.2) (by fun_prop) (by fun_prop)
    have helim := ComputableInPolyTime.optionElimWithInput (encA := encQ) (encB := encNat)
      (value := fun q : ((GridInstance × Option ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) =>
        q.1.1.2)
      (fallback := fun _ => true)
      (body := fun q c => q.2.2.2 == c)
      (by fun_prop) (ComputableInPolyTime.const true) hbody_m
    convert helim using 1
    funext q; cases q.1.1.2 <;> rfl
  have hadj : ComputableInPolyTime
      (fun q : ((GridInstance × Option ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) =>
        gridAdjBool (q.1.1.1.positions.getD q.1.2.1 (0, 0))
          (q.1.1.1.positions.getD q.1.2.2 (0, 0))) encQ encBool :=
    computableInPolyTime_gridAdjBool.comp (ComputableInPolyTime.pair hpu hpv)
  have hpu1 : ComputableInPolyTime
      (fun q : ((GridInstance × Option ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) =>
        (q.1.1.1.positions.getD q.1.2.1 (0, 0)).1) encQ encIntBin :=
    ComputableInPolyTime.fst' hpu
  have hpu2 : ComputableInPolyTime
      (fun q : ((GridInstance × Option ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) =>
        (q.1.1.1.positions.getD q.1.2.1 (0, 0)).2) encQ encIntBin :=
    ComputableInPolyTime.snd' hpu
  have hpv1 : ComputableInPolyTime
      (fun q : ((GridInstance × Option ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) =>
        (q.1.1.1.positions.getD q.1.2.2 (0, 0)).1) encQ encIntBin :=
    ComputableInPolyTime.fst' hpv
  have hpv2 : ComputableInPolyTime
      (fun q : ((GridInstance × Option ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) =>
        (q.1.1.1.positions.getD q.1.2.2 (0, 0)).2) encQ encIntBin :=
    ComputableInPolyTime.snd' hpv
  have hexp : ComputableInPolyTime
      (fun q : ((GridInstance × Option ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) =>
        ((q.1.1.1.positions.getD q.1.2.2 (0, 0)).1 - (q.1.1.1.positions.getD q.1.2.1 (0, 0)).1,
         (q.1.1.1.positions.getD q.1.2.2 (0, 0)).2 - (q.1.1.1.positions.getD q.1.2.1 (0, 0)).2))
      encQ (encPair encIntBin encIntBin) :=
    ComputableInPolyTime.pair (ComputableInPolyTime.intBin_sub' hpv1 hpu1)
      (ComputableInPolyTime.intBin_sub' hpv2 hpu2)
  have hcon : ComputableInPolyTime
      (fun q : ((GridInstance × Option ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) =>
        ((q.1.1.1.positions.getD q.1.2.1 (0, 0)).1 - (q.1.1.1.positions.getD q.1.2.2 (0, 0)).1,
         (q.1.1.1.positions.getD q.1.2.1 (0, 0)).2 - (q.1.1.1.positions.getD q.1.2.2 (0, 0)).2))
      encQ (encPair encIntBin encIntBin) :=
    ComputableInPolyTime.pair (ComputableInPolyTime.intBin_sub' hpu1 hpv1)
      (ComputableInPolyTime.intBin_sub' hpu2 hpv2)
  have hsome : ComputableInPolyTime
      (fun q : ((GridInstance × Option ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) =>
        let matchC := match q.1.1.2 with | none => true | some c => q.2.2.2 == c
        let pu := q.1.1.1.positions.getD q.1.2.1 (0, 0)
        let pv := q.1.1.1.positions.getD q.1.2.2 (0, 0)
        if matchC && gridAdjBool pu pv then
          if q.2.2.1 then (pv.1 - pu.1, pv.2 - pu.2) else (pu.1 - pv.1, pu.2 - pv.2)
        else (0, 0))
      encQ (encPair encIntBin encIntBin) :=
    ComputableInPolyTime.ite' (ComputableInPolyTime.bool_and' hmatch hadj)
      (ComputableInPolyTime.ite' (by fun_prop) hexp hcon)
      (ComputableInPolyTime.const ((0 : ℤ), (0 : ℤ)))
  have helim := ComputableInPolyTime.optionElimWithInput (encA := encIn) (encB := encOp)
    (value := fun p : (GridInstance × Option ℕ) × (ℕ × ℕ) => p.1.1.findOp p.2.1 p.2.2)
    (fallback := fun _ => ((0 : ℤ), (0 : ℤ)))
    (body := fun p o =>
      let matchC := match p.1.2 with | none => true | some c => o.2.2 == c
      let pu := p.1.1.positions.getD p.2.1 (0, 0)
      let pv := p.1.1.positions.getD p.2.2 (0, 0)
      if matchC && gridAdjBool pu pv then
        if o.2.1 then (pv.1 - pu.1, pv.2 - pu.2) else (pu.1 - pv.1, pu.2 - pv.2)
      else (0, 0))
    hfind (ComputableInPolyTime.const ((0 : ℤ), (0 : ℤ))) hsome
  convert helim using 1
  funext p; unfold GridInstance.edgeDeltaOpt; cases p.1.1.findOp p.2.1 p.2.2 <;> rfl

/-- `GridInstance.potStep` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_potStep :
    ComputableInPolyTime
      (fun p : (GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ)) => p.1.1.potStep p.1.2 p.2)
      (encPair (encPair encGridInstance (encOption encNat))
        (encList (encPair encBool (encPair encIntBin encIntBin))))
      (encList (encPair encBool (encPair encIntBin encIntBin))) := by
  unfold GridInstance.potStep
  let encPar := encPair encGridInstance (encOption encNat)
  let encEntry := encPair encBool (encPair encIntBin encIntBin)
  let encSt := encList encEntry
  let encEl := encPair encEntry encUnary
  let encQ := encPair (encPair encPar encSt) encEl
  let encR := encPair encQ (encPair encNat encNat)
  have hbody : ComputableInPolyTime
      (fun q : ((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
          ((Bool × (ℤ × ℤ)) × ℕ) =>
        if q.2.1.1 then q.2.1
        else
          match q.1.1.1.edges.find? fun e =>
            (e.2 == q.2.2 && (q.1.2.getD e.1 (false, (0, 0))).1) ||
            (e.1 == q.2.2 && (q.1.2.getD e.2 (false, (0, 0))).1) with
          | none => (false, (0, 0))
          | some e =>
            let nbr := if e.2 == q.2.2 && (q.1.2.getD e.1 (false, (0, 0))).1 then e.1 else e.2
            let np := (q.1.2.getD nbr (false, (0, 0))).2
            let d := q.1.1.1.edgeDeltaOpt q.1.1.2 nbr q.2.2
            (true, (np.1 + d.1, np.2 + d.2)))
      encQ encEntry := by
    have hfind : ComputableInPolyTime
        (fun q : ((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
            ((Bool × (ℤ × ℤ)) × ℕ) =>
          q.1.1.1.edges.find? fun e =>
            (e.2 == q.2.2 && (q.1.2.getD e.1 (false, (0, 0))).1) ||
            (e.1 == q.2.2 && (q.1.2.getD e.2 (false, (0, 0))).1))
        encQ (encOption (encPair encNat encNat)) := by
      have hpred : ComputableInPolyTime
          (fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
              ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) =>
            (r.2.2 == r.1.2.2 && (r.1.1.2.getD r.2.1 (false, (0, 0))).1) ||
            (r.2.1 == r.1.2.2 && (r.1.1.2.getD r.2.2 (false, (0, 0))).1))
          encR encBool := by
        have hu : ComputableInPolyTime
            (fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
                ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) => r.1.2.2) encR encNat :=
          ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
        have hg1 : ComputableInPolyTime
            (fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
                ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) => r.1.1.2.getD r.2.1 (false, (0, 0)))
            encR encEntry :=
          ComputableInPolyTime.listGetD_binary (false, ((0 : ℤ), (0 : ℤ)))
            (l := fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
                ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) => r.1.1.2)
            (i := fun r => r.2.1) (by fun_prop) (by fun_prop)
        have hg2 : ComputableInPolyTime
            (fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
                ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) => r.1.1.2.getD r.2.2 (false, (0, 0)))
            encR encEntry :=
          ComputableInPolyTime.listGetD_binary (false, ((0 : ℤ), (0 : ℤ)))
            (l := fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
                ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) => r.1.1.2)
            (i := fun r => r.2.2) (by fun_prop) (by fun_prop)
        have hb1 := ComputableInPolyTime.beq (encA := encR) (encB := encNat)
          (left := fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
              ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) => r.2.2) (by fun_prop) hu
        have hb2 := ComputableInPolyTime.beq (encA := encR) (encB := encNat)
          (left := fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
              ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) => r.2.1) (by fun_prop) hu
        exact ComputableInPolyTime.bool_or'
          (ComputableInPolyTime.bool_and' hb1 (ComputableInPolyTime.fst' hg1))
          (ComputableInPolyTime.bool_and' hb2 (ComputableInPolyTime.fst' hg2))
      exact ComputableInPolyTime.findWithInput (encIn := encQ)
        (list := fun q : ((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
            ((Bool × (ℤ × ℤ)) × ℕ) => q.1.1.1.edges)
        (test := fun q e =>
          (e.2 == q.2.2 && (q.1.2.getD e.1 (false, (0, 0))).1) ||
          (e.1 == q.2.2 && (q.1.2.getD e.2 (false, (0, 0))).1))
        (by fun_prop) hpred
    have hsome : ComputableInPolyTime
        (fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
            ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) =>
          let nbr := if r.2.2 == r.1.2.2 && (r.1.1.2.getD r.2.1 (false, (0, 0))).1
            then r.2.1 else r.2.2
          let np := (r.1.1.2.getD nbr (false, (0, 0))).2
          let d := r.1.1.1.1.edgeDeltaOpt r.1.1.1.2 nbr r.1.2.2
          (true, (np.1 + d.1, np.2 + d.2)))
        encR encEntry := by
      have hu : ComputableInPolyTime
          (fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
              ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) => r.1.2.2) encR encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hg1 : ComputableInPolyTime
          (fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
              ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) => r.1.1.2.getD r.2.1 (false, (0, 0)))
          encR encEntry :=
        ComputableInPolyTime.listGetD_binary (false, ((0 : ℤ), (0 : ℤ)))
          (l := fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
              ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) => r.1.1.2)
          (i := fun r => r.2.1) (by fun_prop) (by fun_prop)
      have hcond : ComputableInPolyTime
          (fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
              ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) =>
            r.2.2 == r.1.2.2 && (r.1.1.2.getD r.2.1 (false, (0, 0))).1)
          encR encBool := by
        have hb := ComputableInPolyTime.beq (encA := encR) (encB := encNat)
          (left := fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
              ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) => r.2.2) (by fun_prop) hu
        exact ComputableInPolyTime.bool_and' hb (ComputableInPolyTime.fst' hg1)
      have hnbr : ComputableInPolyTime
          (fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
              ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) =>
            if r.2.2 == r.1.2.2 && (r.1.1.2.getD r.2.1 (false, (0, 0))).1 then r.2.1 else r.2.2)
          encR encNat :=
        ComputableInPolyTime.ite' hcond (by fun_prop) (by fun_prop)
      have hnp : ComputableInPolyTime
          (fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
              ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) =>
            r.1.1.2.getD
              (if r.2.2 == r.1.2.2 && (r.1.1.2.getD r.2.1 (false, (0, 0))).1
                then r.2.1 else r.2.2)
              (false, (0, 0))) encR encEntry :=
        ComputableInPolyTime.listGetD_binary (false, ((0 : ℤ), (0 : ℤ)))
          (l := fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
              ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) => r.1.1.2)
          (by fun_prop) hnbr
      have hparR : ComputableInPolyTime
          (fun r : (((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
              ((Bool × (ℤ × ℤ)) × ℕ)) × (ℕ × ℕ) => r.1.1.1) encR encPar :=
        ComputableInPolyTime.fst' (ComputableInPolyTime.fst' (ComputableInPolyTime.fst'
          (ComputableInPolyTime.id' (encIn := encR))))
      have hd := computableInPolyTime_edgeDeltaOpt.comp
        (polyPair hparR (polyPair hnbr hu))
      have hnp2 := ComputableInPolyTime.snd' hnp
      exact polyPair (ComputableInPolyTime.const (encIn := encR) (encOut := encBool) true)
        (polyPair
          (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.fst' hnp2)
            (ComputableInPolyTime.fst' hd))
          (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.snd' hnp2)
            (ComputableInPolyTime.snd' hd)))
    have helse := ComputableInPolyTime.optionElimWithInput (encA := encQ)
      (encB := encPair encNat encNat)
      (value := fun q : ((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) ×
          ((Bool × (ℤ × ℤ)) × ℕ) =>
        q.1.1.1.edges.find? fun e =>
          (e.2 == q.2.2 && (q.1.2.getD e.1 (false, (0, 0))).1) ||
          (e.1 == q.2.2 && (q.1.2.getD e.2 (false, (0, 0))).1))
      (fallback := fun _ => (false, ((0 : ℤ), (0 : ℤ))))
      (body := fun q e =>
        let nbr := if e.2 == q.2.2 && (q.1.2.getD e.1 (false, (0, 0))).1 then e.1 else e.2
        let np := (q.1.2.getD nbr (false, (0, 0))).2
        let d := q.1.1.1.edgeDeltaOpt q.1.1.2 nbr q.2.2
        (true, (np.1 + d.1, np.2 + d.2)))
      hfind (ComputableInPolyTime.const (false, ((0 : ℤ), (0 : ℤ)))) hsome
    have hite := ComputableInPolyTime.ite'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' (ComputableInPolyTime.snd'
        (ComputableInPolyTime.id' (encIn := encQ)))))
      (ComputableInPolyTime.fst' (ComputableInPolyTime.snd'
        (ComputableInPolyTime.id' (encIn := encQ))))
      helse
    convert hite using 1
    funext q
    by_cases h1 : q.2.1.1 = true
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      cases q.1.1.1.edges.find? (fun e =>
        (e.2 == q.2.2 && (q.1.2.getD e.1 (false, (0, 0))).1) ||
        (e.1 == q.2.2 && (q.1.2.getD e.2 (false, (0, 0))).1)) <;> rfl
  exact ComputableInPolyTime.mapWith hbody (by fun_prop)
    ((ComputableInPolyTime.zipIdx _).comp (by fun_prop))

private theorem relax_list_length_le_encList {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a rest ih => simp; omega

/-- `GridInstance.relaxPot` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_relaxPot :
    ComputableInPolyTime (fun p : GridInstance × Option ℕ => p.1.relaxPot p.2)
      (encPair encGridInstance (encOption encNat))
      (encList (encPair encBool (encPair encIntBin encIntBin))) := by
  let encPar := encPair encGridInstance (encOption encNat)
  let encEntry := encPair encBool (encPair encIntBin encIntBin)
  let encSt := encList encEntry
  have hiter := ComputableInPolyTime.iterateWith_spec
    (encIn := encPar) (encState := encSt) (encPar := encPar)
    (par := id) (count := fun p => p.1.positions.length)
    (init := fun p => p.1.potInit) (step := fun p st => p.1.potStep p.2 st)
    (by fun_prop) (by fun_prop)
    (by unfold GridInstance.potInit; fun_prop)
    computableInPolyTime_potStep
    (invariant := fun p i st =>
      st.length ≤ p.1.positions.length + 1 ∧
      ∀ e ∈ st, e.2.1.natAbs ≤ i ∧ e.2.2.natAbs ≤ i)
    (hbase := fun p => by
      unfold GridInstance.potInit
      refine ⟨by simp, fun e he => ?_⟩
      simp only [List.mem_cons, List.mem_replicate] at he
      rcases he with rfl | ⟨_, rfl⟩ <;> simp)
    (hpreserve := fun p i st _ ⟨hlen, habs⟩ => by
      unfold GridInstance.potStep
      refine ⟨by simpa using hlen, fun e he => ?_⟩
      rcases List.mem_map.mp he with ⟨⟨cur, u⟩, hmem, rfl⟩
      have hcur_mem : cur ∈ st := by
        rcases List.getElem_of_mem hmem with ⟨idx, hidx, heq⟩
        rw [List.getElem_zipIdx] at heq
        have hc : st[idx]'(by simpa using hidx) = cur := congrArg Prod.fst heq
        rw [← hc]; exact List.getElem_mem _
      dsimp only [id_eq]
      by_cases h1 : cur.1 = true
      · simp only [h1, ↓reduceIte]
        have := habs cur hcur_mem; omega
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        cases hfind : p.1.edges.find? (fun e =>
          (e.2 == u && (st.getD e.1 (false, (0, 0))).1) ||
          (e.1 == u && (st.getD e.2 (false, (0, 0))).1)) with
        | none => simp
        | some ed =>
          dsimp only
          set nbr := if ed.2 == u && (st.getD ed.1 (false, (0, 0))).1 then ed.1 else ed.2
          have hnbr_abs : (st.getD nbr (false, (0, 0))).2.1.natAbs ≤ i ∧
              (st.getD nbr (false, (0, 0))).2.2.natAbs ≤ i := by
            by_cases hlt : nbr < st.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
              exact habs _ (List.getElem_mem hlt)
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
              simp
          have hd := edgeDeltaOpt_abs_le_one p.1 p.2 nbr u
          omega)
    (size := fun p => (p.1.positions.length + 1) * (16 * (p.1.positions.length + 2) + 20))
    (hsize := by
      refine PolyBounded.of_forall_le 60 2 fun p => ?_
      have h1 : p.1.positions.length ≤ (encGridPosList p.1.positions).length :=
        relax_list_length_le_encList _ p.1.positions
      have h2 := encGridInstance_positions_length_le p.1
      have h3 : (encGridInstance p.1).length ≤ (encPar p).length := by
        simp only [encPar, encPair_apply, List.length_append, length_frame]
        omega
      set L := (encPar p).length
      have hnL : p.1.positions.length ≤ L := le_trans h1 (le_trans h2 h3)
      nlinarith)
    (hbound := fun p i st hi ⟨hlen, habs⟩ => by
      have hel : ∀ e ∈ st, (encEntry e).length ≤ 8 * (p.1.positions.length + 2) + 9 := by
        intro e he
        rcases habs e he with ⟨hx, hy⟩
        have hxs : e.2.1.natAbs.size ≤ p.1.positions.length + 1 := by
          have := Nat.size_le_self e.2.1.natAbs; omega
        have hys : e.2.2.natAbs.size ≤ p.1.positions.length + 1 := by
          have := Nat.size_le_self e.2.2.natAbs; omega
        have hbx : (encBool e.1).length ≤ 1 := by cases e.1 <;> rfl
        have hix : (encIntBin e.2.1).length = e.2.1.natAbs.size + 1 := length_encIntBin _
        have hiy : (encIntBin e.2.2).length = e.2.2.natAbs.size + 1 := length_encIntBin _
        simp only [encEntry, encPair_apply, List.length_append, length_frame]
        omega
      have hl := length_encList_le encEntry st hel
      nlinarith)
  exact hiter.1

/-- `GridInstance.checkPotEdges` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkPotEdges :
    ComputableInPolyTime
      (fun p : (GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ)) =>
        p.1.1.checkPotEdges p.1.2 p.2)
      (encPair (encPair encGridInstance (encOption encNat))
        (encList (encPair encBool (encPair encIntBin encIntBin)))) encBool := by
  unfold GridInstance.checkPotEdges
  let encPar := encPair encGridInstance (encOption encNat)
  let encEntry := encPair encBool (encPair encIntBin encIntBin)
  let encSt := encList encEntry
  have hall1 : ComputableInPolyTime
      (fun p : (GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ)) => p.2.all (fun e => e.1))
      (encPair encPar encSt) encBool :=
    ComputableInPolyTime.allWith (encP := encBool) (encA := encEntry)
      (test := fun q : Bool × (Bool × (ℤ × ℤ)) => q.2.1)
      (list := fun p : (GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ)) => p.2)
      (by fun_prop) (ComputableInPolyTime.const false) (by fun_prop)
  have hall2 : ComputableInPolyTime
      (fun p : (GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ)) =>
        p.1.1.edges.all fun e =>
          let pu := (p.2.getD e.1 (false, (0, 0))).2
          let pv := (p.2.getD e.2 (false, (0, 0))).2
          let d := p.1.1.edgeDeltaOpt p.1.2 e.1 e.2
          (pu.1 + d.1 == pv.1) && (pu.2 + d.2 == pv.2))
      (encPair encPar encSt) encBool := by
    let encR := encPair (encPair encPar encSt) (encPair encNat encNat)
    have htest : ComputableInPolyTime
        (fun r : ((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) × (ℕ × ℕ) =>
          let pu := (r.1.2.getD r.2.1 (false, (0, 0))).2
          let pv := (r.1.2.getD r.2.2 (false, (0, 0))).2
          let d := r.1.1.1.edgeDeltaOpt r.1.1.2 r.2.1 r.2.2
          (pu.1 + d.1 == pv.1) && (pu.2 + d.2 == pv.2))
        encR encBool := by
      have hidR := ComputableInPolyTime.id' (encIn := encR)
      have hstR := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hidR)
      have hg1 : ComputableInPolyTime
          (fun r : ((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) × (ℕ × ℕ) =>
            r.1.2.getD r.2.1 (false, (0, 0))) encR encEntry :=
        ComputableInPolyTime.listGetD_binary (false, ((0 : ℤ), (0 : ℤ)))
          (l := fun r : ((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) × (ℕ × ℕ) => r.1.2)
          (i := fun r => r.2.1) hstR (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hidR))
      have hg2 : ComputableInPolyTime
          (fun r : ((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) × (ℕ × ℕ) =>
            r.1.2.getD r.2.2 (false, (0, 0))) encR encEntry :=
        ComputableInPolyTime.listGetD_binary (false, ((0 : ℤ), (0 : ℤ)))
          (l := fun r : ((GridInstance × Option ℕ) × List (Bool × (ℤ × ℤ))) × (ℕ × ℕ) => r.1.2)
          (i := fun r => r.2.2) hstR (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hidR))
      have hd := computableInPolyTime_edgeDeltaOpt.comp
        (polyPair
          (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hidR))
          (ComputableInPolyTime.snd' hidR))
      have hpu := ComputableInPolyTime.snd' hg1
      have hpv := ComputableInPolyTime.snd' hg2
      have h1 := ComputableInPolyTime.beq (encA := encR) (encB := encIntBin)
        (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.fst' hpu)
          (ComputableInPolyTime.fst' hd))
        (ComputableInPolyTime.fst' hpv)
      have h2 := ComputableInPolyTime.beq (encA := encR) (encB := encIntBin)
        (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.snd' hpu)
          (ComputableInPolyTime.snd' hd))
        (ComputableInPolyTime.snd' hpv)
      exact ComputableInPolyTime.bool_and' h1 h2
    exact ComputableInPolyTime.allWith htest
      (ComputableInPolyTime.id' (encIn := encPair encPar encSt))
      (encGridInstance_edges_polyTime (ComputableInPolyTime.fst'
        (ComputableInPolyTime.fst' (ComputableInPolyTime.id' (encIn := encPair encPar encSt)))))
  exact ComputableInPolyTime.bool_and' hall1 hall2

/-! ### Theorem 8 in `Cslib.Complexity.P` -/

/-- Boolean test for whether all scheduled operations in `inst` are horizontal. -/
@[expose] def GridInstance.checkAllHorizontal (inst : GridInstance) : Bool :=
  inst.ops.all fun o =>
    (inst.positions.getD o.1.1 (0, 0)).2 == (inst.positions.getD o.1.2 (0, 0)).2

/-- Formula for `GridInstance.checkAllHorizontal`. -/
theorem GridInstance.checkAllHorizontal_eq (inst : GridInstance) :
    inst.checkAllHorizontal = inst.ops.all fun o =>
      (inst.positions.getD o.1.1 (0, 0)).2 == (inst.positions.getD o.1.2 (0, 0)).2 := rfl

/-- Semantic agreement of `checkAllHorizontal` with `OpSystem.AllHorizontal`. -/
theorem GridInstance.checkAllHorizontal_iff (inst : GridInstance) (hv : inst.Valid) :
    inst.checkAllHorizontal = true ↔ (inst.toOpSystem hv).AllHorizontal := by
  have hops_range := (inst.valid_parts hv).2.2.2.2.1
  unfold GridInstance.checkAllHorizontal
  rw [OpSystem.allHorizontal_iff]
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro h u v hop
    rw [inst.toOpSystem_op hv] at hop
    cases hf : inst.findOp u.val v.val with
    | none => simp [hf] at hop
    | some o =>
      have ho := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
      have hy := h o ho
      have h1 : o.1.1 < inst.positions.length := (hops_range o ho).1
      have h2 : o.1.2 < inst.positions.length := (hops_range o ho).2.1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
        Option.getD_some, Option.getD_some] at hy
      rcases hp with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · simpa [inst.toShape_pos hv, h1', h2'] using hy
      · simpa [inst.toShape_pos hv, h1', h2'] using hy.symm
  · intro h o ho
    have h1 : o.1.1 < inst.positions.length := (hops_range o ho).1
    have h2 : o.1.2 < inst.positions.length := (hops_range o ho).2.1
    let u : Fin (inst.toShape hv).n := ⟨o.1.1, h1⟩
    let v : Fin (inst.toShape hv).n := ⟨o.1.2, h2⟩
    have hfind : (inst.findOp u.val v.val).isSome = true := by
      rw [GridInstance.findOp_eq, List.find?_isSome]
      exact ⟨o, ho, by simp [u, v]⟩
    have hop : ((inst.toOpSystem hv).op u v).isSome = true := by
      rw [inst.toOpSystem_op hv]; simpa using hfind
    have hy := h u v hop
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.getD_some, Option.getD_some]
    exact hy

/-- Boolean test checking whether two indices `u, v` form a contracting operation edge in `inst`. -/
@[expose] def GridInstance.isContractingEdge (inst : GridInstance) (u v : ℕ) : Bool :=
  match inst.findOp u v with
  | none => false
  | some o => !o.2.1

/-- Formula for `GridInstance.isContractingEdge`. -/
theorem GridInstance.isContractingEdge_eq (inst : GridInstance) (u v : ℕ) :
    inst.isContractingEdge u v = match inst.findOp u v with
      | none => false
      | some o => !o.2.1 := rfl

/-- `GridInstance.isContractingEdge` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isContractingEdge :
    ComputableInPolyTime (fun p : GridInstance × (ℕ × ℕ) => p.1.isContractingEdge p.2.1 p.2.2)
      (encPair encGridInstance (encPair encNat encNat)) encBool := by
  have helim := ComputableInPolyTime.optionElimWithInput computableInPolyTime_findOp
    (ComputableInPolyTime.const false)
    (body := fun (_ : GridInstance × (ℕ × ℕ)) (o : (ℕ × ℕ) × (Bool × ℕ)) => !o.2.1)
    (by fun_prop)
  convert helim using 1
  funext p; unfold GridInstance.isContractingEdge; cases p.1.findOp p.2.1 p.2.2 <;> rfl

/-- Polynomial-time decider for `ContinuousCollisionFreeHorizSet` (Theorem 8). -/
@[expose] def decideHorizFree (inst : GridInstance) : Bool :=
  if inst.checkValid && inst.checkAllHorizontal then
    let pot := inst.relaxPot none
    inst.checkPotEdges none pot &&
      inst.positions.zipIdx.all fun pu =>
        inst.positions.zipIdx.all fun pv =>
          if pu.1.2 == pv.1.2 && decide (pu.1.1 < pv.1.1) &&
              !(inst.isContractingEdge pu.2 pv.2) then
            decide (pu.1.1 + (pot.getD pu.2 (false, (0, 0))).2.1 + 1 ≤
              pv.1.1 + (pot.getD pv.2 (false, (0, 0))).2.1)
          else true
  else false

/-- `decideHorizFree` is computable in polynomial time under `encGridInstance`. -/
@[fun_prop]
theorem computableInPolyTime_decideHorizFree :
    ComputableInPolyTime decideHorizFree encGridInstance encBool := by
  unfold decideHorizFree
  have hallH : ComputableInPolyTime GridInstance.checkAllHorizontal encGridInstance encBool := by
    unfold GridInstance.checkAllHorizontal
    let encQ := encPair encGridInstance (encPair (encPair encNat encNat) (encPair encBool encNat))
    have htest : ComputableInPolyTime
        (fun q : GridInstance × ((ℕ × ℕ) × (Bool × ℕ)) =>
          (q.1.positions.getD q.2.1.1 (0, 0)).2 == (q.1.positions.getD q.2.1.2 (0, 0)).2)
        encQ encBool := by
      have hg1 : ComputableInPolyTime
          (fun q : GridInstance × ((ℕ × ℕ) × (Bool × ℕ)) => q.1.positions.getD q.2.1.1 (0, 0))
          encQ (encPair encIntBin encIntBin) :=
        ComputableInPolyTime.listGetD_binary ((0 : ℤ), (0 : ℤ))
          (l := fun q : GridInstance × ((ℕ × ℕ) × (Bool × ℕ)) => q.1.positions)
          (i := fun q => q.2.1.1) (by fun_prop) (by fun_prop)
      have hg2 : ComputableInPolyTime
          (fun q : GridInstance × ((ℕ × ℕ) × (Bool × ℕ)) => q.1.positions.getD q.2.1.2 (0, 0))
          encQ (encPair encIntBin encIntBin) :=
        ComputableInPolyTime.listGetD_binary ((0 : ℤ), (0 : ℤ))
          (l := fun q : GridInstance × ((ℕ × ℕ) × (Bool × ℕ)) => q.1.positions)
          (i := fun q => q.2.1.2) (by fun_prop) (by fun_prop)
      exact ComputableInPolyTime.beq (encA := encQ) (encB := encIntBin)
        (ComputableInPolyTime.snd' hg1) (ComputableInPolyTime.snd' hg2)
    exact ComputableInPolyTime.allWith htest (by fun_prop) (by fun_prop)
  have hpot : ComputableInPolyTime (fun inst : GridInstance => inst.relaxPot none)
      encGridInstance (encList (encPair encBool (encPair encIntBin encIntBin))) :=
    computableInPolyTime_relaxPot.comp
      (polyPair (ComputableInPolyTime.id' (encIn := encGridInstance))
        (ComputableInPolyTime.const (encIn := encGridInstance) (encOut := encOption encNat)
          (none : Option ℕ)))
  have hpe : ComputableInPolyTime
      (fun inst : GridInstance => inst.checkPotEdges none (inst.relaxPot none))
      encGridInstance encBool :=
    computableInPolyTime_checkPotEdges.comp
      (polyPair
        (polyPair (ComputableInPolyTime.id' (encIn := encGridInstance))
          (ComputableInPolyTime.const (encIn := encGridInstance) (encOut := encOption encNat)
            (none : Option ℕ)))
        hpot)
  let encEntry := encPair encBool (encPair encIntBin encIntBin)
  let encSt := encList encEntry
  let encItem := encPair (encPair encIntBin encIntBin) encUnary
  let encQ := encPair (encPair (encPair encGridInstance encSt) encItem) encItem
  have hinner : ComputableInPolyTime
      (fun q : ((GridInstance × List (Bool × (ℤ × ℤ))) × ((ℤ × ℤ) × ℕ)) × ((ℤ × ℤ) × ℕ) =>
        if q.1.2.1.2 == q.2.1.2 && decide (q.1.2.1.1 < q.2.1.1) &&
            !(q.1.1.1.isContractingEdge q.1.2.2 q.2.2) then
          decide (q.1.2.1.1 + (q.1.1.2.getD q.1.2.2 (false, (0, 0))).2.1 + 1 ≤
            q.2.1.1 + (q.1.1.2.getD q.2.2 (false, (0, 0))).2.1)
        else true)
      encQ encBool := by
    have hidQ := ComputableInPolyTime.id' (encIn := encQ)
    have hstQ := ComputableInPolyTime.snd'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hidQ))
    have hgiQ := ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hidQ))
    have huU := ComputableInPolyTime.snd'
      (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hidQ))
    have hvU := ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hidQ)
    have hu := ComputableInPolyTime.unary_to_binary.comp huU
    have hv := ComputableInPolyTime.unary_to_binary.comp hvU
    have hic := computableInPolyTime_isContractingEdge.comp (polyPair hgiQ (polyPair hu hv))
    have hg1 := ComputableInPolyTime.listGetDWithInput hstQ huU (false, ((0 : ℤ), (0 : ℤ)))
    have hg2 := ComputableInPolyTime.listGetDWithInput hstQ hvU (false, ((0 : ℤ), (0 : ℤ)))
    have hpu := ComputableInPolyTime.fst'
      (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hidQ))
    have hpv := ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hidQ)
    have hy := ComputableInPolyTime.beq (encA := encQ) (encB := encIntBin)
      (ComputableInPolyTime.snd' hpu) (ComputableInPolyTime.snd' hpv)
    have hx := ComputableInPolyTime.intBin_lt'
      (ComputableInPolyTime.fst' hpu) (ComputableInPolyTime.fst' hpv)
    have hcond := ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hy hx)
      (ComputableInPolyTime.bool_not.comp hic)
    have hlhs := ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.fst' hpu)
        (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hg1)))
      (ComputableInPolyTime.const (encIn := encQ) (encOut := encIntBin) (1 : ℤ))
    have hrhs := ComputableInPolyTime.intBin_add' (ComputableInPolyTime.fst' hpv)
      (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hg2))
    exact ComputableInPolyTime.ite' hcond (ComputableInPolyTime.intBin_le' hlhs hrhs)
      (ComputableInPolyTime.const (encIn := encQ) (encOut := encBool) true)
  have houter : ComputableInPolyTime
      (fun p : (GridInstance × List (Bool × (ℤ × ℤ))) × ((ℤ × ℤ) × ℕ) =>
        p.1.1.positions.zipIdx.all fun pv =>
          if p.2.1.2 == pv.1.2 && decide (p.2.1.1 < pv.1.1) &&
              !(p.1.1.isContractingEdge p.2.2 pv.2) then
            decide (p.2.1.1 + (p.1.2.getD p.2.2 (false, (0, 0))).2.1 + 1 ≤
              pv.1.1 + (p.1.2.getD pv.2 (false, (0, 0))).2.1)
          else true)
      (encPair (encPair encGridInstance encSt) encItem) encBool :=
    ComputableInPolyTime.allWith hinner (by fun_prop)
      ((ComputableInPolyTime.zipIdx _).comp (by fun_prop))
  have hall : ComputableInPolyTime
      (fun inst : GridInstance =>
        let pot := inst.relaxPot none
        inst.positions.zipIdx.all fun pu =>
          inst.positions.zipIdx.all fun pv =>
            if pu.1.2 == pv.1.2 && decide (pu.1.1 < pv.1.1) &&
                !(inst.isContractingEdge pu.2 pv.2) then
              decide (pu.1.1 + (pot.getD pu.2 (false, (0, 0))).2.1 + 1 ≤
                pv.1.1 + (pot.getD pv.2 (false, (0, 0))).2.1)
            else true)
      encGridInstance encBool :=
    ComputableInPolyTime.allWith houter (ComputableInPolyTime.pair ComputableInPolyTime.id' hpot)
      ((ComputableInPolyTime.zipIdx _).comp (by fun_prop))
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.bool_and' computableInPolyTime_checkValid hallH)
    (ComputableInPolyTime.bool_and' hpe hall)
    (ComputableInPolyTime.const false)

/-- **Theorem 8 in `P` (`th:cccs:polynomial`, `arXiv:2305.01015`, Section 4)**:
continuous-time **Collision-free Schedule** for horizontal operations belongs to
`Cslib.Complexity.P encGridInstance`. -/
theorem theorem8_in_P :
    ContinuousCollisionFreeHorizSet ∈ Cslib.Complexity.P encGridInstance := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨decideHorizFree, computableInPolyTime_decideHorizFree, fun inst => ?_⟩
  constructor
  · rintro ⟨hv, hH, hcf⟩
    unfold decideHorizFree
    have hcv : inst.checkValid = true := hv
    have hch : inst.checkAllHorizontal = true := (inst.checkAllHorizontal_iff hv).mpr hH
    simp only [hcv, hch, Bool.and_self, ↓reduceIte, Bool.and_eq_true, List.all_eq_true]
    have hanti : ∀ u v : Fin (inst.toShape hv).n,
        vecAdd (inst.edgeDeltaOpt none u.val v.val) (inst.edgeDeltaOpt none v.val u.val) =
          (0, 0) := by
      intro u v
      rw [inst.edgeDeltaOpt_none_eq hv u v, inst.edgeDeltaOpt_none_eq hv v u,
        (inst.toOpSystem hv).edgeDelta_symm u v]
      exact Prod.ext (by simp [vecAdd_fst, vecNeg_fst]) (by simp [vecAdd_snd, vecNeg_snd])
    rcases inst.relaxPot_spec hv none hanti with ⟨_, _, h0, hcheck_iff, hcheck_edges⟩
    rcases horizFreeCond_of_collisionFree hH hcf with ⟨disp, hd0, hdedge, hdrow⟩
    have hce : inst.checkPotEdges none (inst.relaxPot none) = true := by
      rw [hcheck_iff]
      refine ⟨disp, hd0, fun u v huv => ?_⟩
      rw [inst.edgeDeltaOpt_none_eq hv u v]; exact hdedge u v huv
    refine ⟨hce, fun pu hpu pv hpv => ?_⟩
    rcases List.getElem_of_mem hpu with ⟨iu, hiu, rfl⟩
    rcases List.getElem_of_mem hpv with ⟨iv, hiv, rfl⟩
    simp only [List.getElem_zipIdx, zero_add]
    have hiu' : iu < (inst.toShape hv).n := by rw [inst.toShape_n hv]; simpa using hiu
    have hiv' : iv < (inst.toShape hv).n := by rw [inst.toShape_n hv]; simpa using hiv
    let u : Fin (inst.toShape hv).n := ⟨iu, hiu'⟩
    let v : Fin (inst.toShape hv).n := ⟨iv, hiv'⟩
    split_ifs with hcond
    · simp only [beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      have hncp : (inst.toOpSystem hv).op u v ≠ some .contract := by
        rw [inst.toOpSystem_op hv]
        have hic := hcond.2
        unfold GridInstance.isContractingEdge at hic
        cases hf : inst.findOp u.val v.val with
        | none => simp
        | some o =>
          rw [hf] at hic
          cases hb : o.2.1 <;> simp [hb] at hic ⊢
      have hdisp_eq : ∀ w : Fin (inst.toShape hv).n,
          ((inst.relaxPot none).getD w.val (false, (0, 0))).2 = disp w := by
        intro w
        obtain ⟨p⟩ := (inst.toShape hv).connected (inst.toShape hv).anchor w
        have hwalk : ∀ {a b : Fin (inst.toShape hv).n} (q : (inst.toShape hv).adj.Walk a b),
            ((inst.relaxPot none).getD a.val (false, (0, 0))).2 = disp a →
            ((inst.relaxPot none).getD b.val (false, (0, 0))).2 = disp b := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons x y _ hxy rest ih =>
            intro hx
            apply ih
            have h1 := hcheck_edges hce x y hxy
            rw [inst.edgeDeltaOpt_none_eq hv x y, hx] at h1
            rw [← h1, hdedge x y hxy]
        exact hwalk p (h0.trans hd0.symm)
      rw [hdisp_eq u, hdisp_eq v]
      exact decide_eq_true (hdrow u v hcond.1.1 hcond.1.2 hncp)
    · rfl
  · intro hdec
    unfold decideHorizFree at hdec
    by_cases hvh : (inst.checkValid && inst.checkAllHorizontal) = true
    · simp only [hvh, ↓reduceIte, Bool.and_eq_true] at hdec
      simp only [Bool.and_eq_true] at hvh
      have hv : inst.Valid := hvh.1
      have hH : (inst.toOpSystem hv).AllHorizontal :=
        (inst.checkAllHorizontal_iff hv).mp hvh.2
      have hanti : ∀ u v : Fin (inst.toShape hv).n,
          vecAdd (inst.edgeDeltaOpt none u.val v.val) (inst.edgeDeltaOpt none v.val u.val) =
            (0, 0) := by
        intro u v
        rw [inst.edgeDeltaOpt_none_eq hv u v, inst.edgeDeltaOpt_none_eq hv v u,
          (inst.toOpSystem hv).edgeDelta_symm u v]
        exact Prod.ext (by simp [vecAdd_fst, vecNeg_fst]) (by simp [vecAdd_snd, vecNeg_snd])
      rcases inst.relaxPot_spec hv none hanti with ⟨_, _, h0, _, hcheck_edges⟩
      refine ⟨hv, hH, fun _ => 0, noCollision_simultaneous_of_horizFreeCond hH
        (disp := fun v => ((inst.relaxPot none).getD v.val (false, (0, 0))).2) ?_⟩
      refine ⟨h0, fun u v huv => ?_, fun u v hy hx hncp => ?_⟩
      · rw [← inst.edgeDeltaOpt_none_eq hv u v]; exact hcheck_edges hdec.1 u v huv
      · have hu_lt : u.val < inst.positions.length := by rw [← inst.toShape_n hv]; exact u.isLt
        have hv_lt : v.val < inst.positions.length := by rw [← inst.toShape_n hv]; exact v.isLt
        have hpu : (inst.positions[u.val], u.val) ∈ inst.positions.zipIdx := by
          rw [List.mem_iff_getElem]; exact ⟨u.val, by simp [hu_lt], by simp⟩
        have hpv : (inst.positions[v.val], v.val) ∈ inst.positions.zipIdx := by
          rw [List.mem_iff_getElem]; exact ⟨v.val, by simp [hv_lt], by simp⟩
        have hall := List.all_eq_true.mp (List.all_eq_true.mp hdec.2 _ hpu) _ hpv
        have hnic : inst.isContractingEdge u.val v.val = false := by
          unfold GridInstance.isContractingEdge
          rw [inst.toOpSystem_op hv] at hncp
          cases hf : inst.findOp u.val v.val with
          | none => rfl
          | some o =>
            rw [hf] at hncp
            cases hb : o.2.1
            · simp [hb] at hncp
            · simp [hb]
        rw [inst.toShape_pos hv, inst.toShape_pos hv] at hy hx
        dsimp only at hall
        have hcond : (((inst.positions[u.val].2 == inst.positions[v.val].2) = true ∧
            decide (inst.positions[u.val].1 < inst.positions[v.val].1) = true) ∧
            (!inst.isContractingEdge u.val v.val) = true) := by
          simp [hy, hx, hnic]
        simp only [hcond] at hall
        simpa [inst.toShape_pos hv] using hall
    · simp [hvh] at hdec

end

end Papers.arxiv_2305_01015
