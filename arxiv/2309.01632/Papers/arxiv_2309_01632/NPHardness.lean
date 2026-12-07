module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Hoppe, Michael T. Schaub,
   "Representing Edge Flows on Graphs via Sparse Cell Complexes", arXiv:2309.01632,
   https://arxiv.org/abs/2309.01632. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2309_01632.ReductionDef

import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Directed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of Decision Cell Selection (Theorem 1)

This module proves Theorem 1 (`main.tex:315-317`) of Josef Hoppe and
Michael T. Schaub, *Representing Edge Flows on Graphs via Sparse Cell Complexes*
(`arXiv:2309.01632`): the Decision Cell Selection (`DCS`) problem is NP-hard, even when restricted
to gradient-free (`B₁ f = 0`) single-flow instances with integer values and cell budget `n = 1`.

Rather than following the literal 1-in-3-SAT reduction in Appendix D (which admits a counterexample
proved separately in `AppendixDCounterexample.lean`), we establish Theorem 1 via the airtight
polynomial-time reduction `dirHamCycleToDCS` from `Cslib.Complexity.DirHamCycle`.

## Main results

- `Papers.arxiv_2309_01632.dirHamCycleToDCS_mem_iff`:
  `dirHamCycleToDCS D ∈ DCSLanguage ↔ D ∈ Cslib.Complexity.DirHamCycle`.
- `Papers.arxiv_2309_01632.dirHamCycleToDCS_mem_gradientFree_iff`:
  `dirHamCycleToDCS D ∈ DCSGradientFreeLanguage ↔ D ∈ Cslib.Complexity.DirHamCycle`.
- `Papers.arxiv_2309_01632.polyTimeReducible_DirHamCycle_DCS`:
  polynomial-time many-one reduction `DirHamCycle ≤_p DCSLanguage`.
- `Papers.arxiv_2309_01632.decisionCellSelection_npHard`:
  **Theorem 1**: `DCSLanguage` is NP-hard.
- `Papers.arxiv_2309_01632.decisionCellSelectionGradientFree_npHard`:
  **Theorem 1 (gradient-free refinement)**: `DCSGradientFreeLanguage` is NP-hard.
-/

public section

namespace Papers.arxiv_2309_01632

open scoped BigOperators
open Cslib.Complexity

section SmallCases

private theorem not_mem_dirHamCycle_of_length_zero {D : Cslib.Complexity.Graph}
    (h0 : D.distinctVertices.length = 0) : D ∉ DirHamCycle := by
  rintro ⟨p, -, hpV, hpne, -⟩
  cases p with
  | nil => exact hpne rfl
  | cons v vs =>
    have hv : v ∈ D.distinctVertices :=
      Cslib.Complexity.Graph.mem_distinctVertices.mpr ((hpV v).mp (List.mem_cons_self ..))
    have hnil : D.distinctVertices = [] := List.eq_nil_of_length_eq_zero h0
    rw [hnil] at hv
    cases hv

private theorem mem_dirHamCycle_iff_arc_of_length_one {D : Cslib.Complexity.Graph}
    (h1 : D.distinctVertices.length = 1) :
    D ∈ DirHamCycle ↔
      (D.distinctVertices.getD 0 0, D.distinctVertices.getD 0 0) ∈ D.edges := by
  have hget : D.distinctVertices.getD 0 0 = D.distinctVertices[0]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  set v₀ := D.distinctVertices.getD 0 0
  have hVeq : D.distinctVertices = [v₀] := by
    cases h : D.distinctVertices with
    | nil => simp [h] at h1
    | cons a l =>
      have hl : l = [] := List.eq_nil_of_length_eq_zero (by simpa [h] using h1)
      subst hl
      have ha : v₀ = a := by simp [v₀, h]
      rw [ha]
  have hmemV : ∀ v, v ∈ D.vertices ↔ v = v₀ := by
    intro v
    rw [← Cslib.Complexity.Graph.mem_distinctVertices, hVeq, List.mem_singleton]
  constructor
  · rintro ⟨p, hnodup, hpV, hpne, hchain⟩
    have hpeq : p = [v₀] := by
      cases p with
      | nil => exact absurd rfl hpne
      | cons a l =>
        have ha : a = v₀ := (hmemV a).mp ((hpV a).mp (List.mem_cons_self ..))
        subst ha
        cases l with
        | nil => rfl
        | cons b bs =>
          have hb : b = v₀ :=
            (hmemV b).mp ((hpV b).mp (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          subst hb
          have := (List.nodup_cons.mp hnodup).1 (List.mem_cons_self ..)
          exact absurd this (by decide)
    subst hpeq
    rw [Cycle.chain_coe_iff_isChain_append_take_one] at hchain
    simpa using hchain
  · intro harc
    refine ⟨[v₀], List.nodup_singleton v₀, fun v ↦ ?_, by simp, ?_⟩
    · rw [List.mem_singleton, hmemV]
    · rw [Cycle.chain_coe_iff_isChain_append_take_one]
      simpa using harc

end SmallCases

section GadgetEdges

private def redPathEdge {D : Cslib.Complexity.Graph}
    (i : Fin D.distinctVertices.length) (t : Fin (redPathLen D.distinctVertices.length)) :
    (redGraph D).induced.edgeSet :=
  ⟨s(redVertex D i.isLt (lt_redStride_of_lt_redPathLen t.isLt),
      redVertex D i.isLt (succ_lt_redStride t.isLt)),
    redGraph_adj_path i.isLt t.isLt⟩

private theorem redOrientation_dart_redPathEdge {D : Cslib.Complexity.Graph}
    (hm : 2 ≤ D.distinctVertices.length)
    (i : Fin D.distinctVertices.length) (t : Fin (redPathLen D.distinctVertices.length)) :
    (redOrientation D).dart (redPathEdge i t) =
      ⟨(redVertex D i.isLt (lt_redStride_of_lt_redPathLen t.isLt),
        redVertex D i.isLt (succ_lt_redStride t.isLt)),
        redGraph_adj_path i.isLt t.isLt⟩ := by
  set d := (redOrientation D).dart (redPathEdge i t)
  set d₀ : (redGraph D).induced.Dart :=
    ⟨(redVertex D i.isLt (lt_redStride_of_lt_redPathLen t.isLt),
      redVertex D i.isLt (succ_lt_redStride t.isLt)),
      redGraph_adj_path i.isLt t.isLt⟩
  have hedge : d₀.edge = (redPathEdge i t).1 := rfl
  rcases (redOrientation D).eq_or_eq_symm d₀ (redPathEdge i t) hedge with h | h
  · exact h.symm
  · exfalso
    have hmem1 : (d₀.fst.val, d₀.snd.val) ∈ (redGraph D).edges := by
      rw [mem_redEdges_iff]
      refine Or.inl ((mem_redPathEdges_iff D _).mpr ⟨i.val, i.isLt, t.val, t.isLt, ?_⟩)
      simp only [d₀, redVertex_val]
    have hmem2 : (d.fst.val, d.snd.val) ∈ (redGraph D).edges :=
      redOrientation_mem_edges D (redPathEdge i t)
    have hfst : d.fst = d₀.snd := by
      have := congrArg (fun x : (redGraph D).induced.Dart ↦ x.snd) h
      simpa [d] using this.symm
    have hsnd : d.snd = d₀.fst := by
      have := congrArg (fun x : (redGraph D).induced.Dart ↦ x.fst) h
      simpa [d] using this.symm
    rw [hfst, hsnd] at hmem2
    exact redEdges_no_reverse hm hmem1 hmem2

private theorem redFlow_redPathEdge {D : Cslib.Complexity.Graph}
    (hm : 2 ≤ D.distinctVertices.length)
    (i : Fin D.distinctVertices.length) (t : Fin (redPathLen D.distinctVertices.length)) :
    orientedFlowOfList (redGraph D) (redOrientation D) (redFlow D) (redPathEdge i t) = 1 := by
  rw [redFlow_apply hm]
  dsimp only
  rw [redOrientation_dart_redPathEdge hm i t]
  have hp : (redVid D.distinctVertices.length i.val t.val,
      redVid D.distinctVertices.length i.val (t.val + 1)) ∈ redPathEdges D :=
    (mem_redPathEdges_iff D _).mpr ⟨i.val, i.isLt, t.val, t.isLt, rfl⟩
  simp only [redVertex_val, hp, true_or, ↓reduceIte]

private theorem redPathEdge_injective {D : Cslib.Complexity.Graph}
    (hm : 2 ≤ D.distinctVertices.length) :
    Function.Injective (fun p : Fin D.distinctVertices.length ×
      Fin (redPathLen D.distinctVertices.length) ↦ redPathEdge (D := D) p.1 p.2) := by
  rintro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ h
  have hd := congrArg (redOrientation D).dart h
  rw [redOrientation_dart_redPathEdge hm i₁ t₁, redOrientation_dart_redPathEdge hm i₂ t₂] at hd
  have hfst : redVid D.distinctVertices.length i₁.val t₁.val =
      redVid D.distinctVertices.length i₂.val t₂.val := by
    have := congrArg (fun x : (redGraph D).induced.Dart ↦ x.fst.val) hd
    simpa [redVertex_val] using this
  obtain ⟨hi, ht⟩ := redVid_inj (lt_redStride_of_lt_redPathLen t₁.isLt)
    (lt_redStride_of_lt_redPathLen t₂.isLt) hfst
  exact Prod.ext (Fin.ext hi) (Fin.ext ht)

private theorem exists_stepDart_of_boundaryVec_eq_one {V : Type*} {G : SimpleGraph V}
    (O : EdgeOrientation G) (c : OrientedSimpleCycle G) {e : G.edgeSet}
    (h : c.boundaryVec O e = 1) :
    ∃ k : Fin c.verts.length, c.stepDart k = O.dart e := by
  by_cases hex : ∃ k : Fin c.verts.length, c.stepEdge k = e
  · obtain ⟨k, hk⟩ := hex
    rcases O.eq_or_eq_symm (c.stepDart k) e (congrArg Subtype.val hk) with hd | hd
    · exact ⟨k, hd⟩
    · exfalso
      have hneg := c.boundaryVec_apply_of_stepDart_symm O hd
      linarith
  · exfalso
    push Not at hex
    have h0 := c.boundaryVec_apply_of_not_mem O hex
    linarith

private theorem redVertex_internal_neighbors {D : Cslib.Complexity.Graph}
    {i t : ℕ} (hi : i < D.distinctVertices.length)
    (ht : t + 1 < redPathLen D.distinctVertices.length)
    (w : {v // v ∈ (redGraph D).vertices})
    (hadj : (redGraph D).induced.Adj
      (redVertex D hi (succ_lt_redStride
        (by omega : t < redPathLen D.distinctVertices.length))) w) :
    w = redVertex D (t := t) hi
      (lt_redStride_of_lt_redPathLen
        (by omega : t < redPathLen D.distinctVertices.length)) ∨
    w = redVertex D (t := t + 2) hi (succ_lt_redStride ht) := by
  have hwlt : w.val < D.distinctVertices.length * redStride D.distinctVertices.length :=
    (mem_redGraph_vertices_iff D w.val).mp w.2
  obtain ⟨hj, hs, hwEq⟩ := eq_redVid_div_mod hwlt
  have hwv : w = redVertex D hj hs := Subtype.ext (by rw [redVertex_val]; exact hwEq)
  rw [hwv, redGraph_adj_iff] at hadj
  rcases hadj with ⟨hiEq, h1⟩ | ⟨hiEq, h1⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ |
    ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩
  · right
    apply Subtype.ext
    rw [hwEq, redVertex_val, ← hiEq, h1]
  · left
    apply Subtype.ext
    have hsEq : w.val % redStride D.distinctVertices.length = t := by omega
    rw [hwEq, redVertex_val, ← hiEq, hsEq]
  · omega
  · omega
  · omega
  · omega

private theorem boundaryVec_redPathEdge_step {D : Cslib.Complexity.Graph}
    (hm : 2 ≤ D.distinctVertices.length) (c : OrientedSimpleCycle (redGraph D).induced)
    (i : Fin D.distinctVertices.length) {t : ℕ}
    (ht : t + 1 < redPathLen D.distinctVertices.length) :
    c.boundaryVec (redOrientation D) (redPathEdge i ⟨t, by omega⟩) =
      c.boundaryVec (redOrientation D) (redPathEdge i ⟨t + 1, ht⟩) := by
  set O := redOrientation D
  set e₁ := redPathEdge (D := D) i ⟨t, by omega⟩
  set e₂ := redPathEdge (D := D) i ⟨t + 1, ht⟩
  set u₁ := redVertex D i.isLt (lt_redStride_of_lt_redPathLen (by omega : t < redPathLen _))
  set v := redVertex D i.isLt (succ_lt_redStride (by omega : t < redPathLen _))
  set u₂ := redVertex D i.isLt (succ_lt_redStride ht)
  have hu₁₂ : u₁ ≠ u₂ := by
    intro heq
    have hval := congrArg Subtype.val heq
    simp only [u₁, u₂, redVertex_val] at hval
    have := (redVid_inj (lt_redStride_of_lt_redPathLen (by omega)) (succ_lt_redStride ht) hval).2
    omega
  have hd₁ : O.dart e₁ = ⟨(u₁, v), redGraph_adj_path i.isLt (by omega)⟩ :=
    redOrientation_dart_redPathEdge hm i ⟨t, by omega⟩
  have hd₂ : O.dart e₂ = ⟨(v, u₂), redGraph_adj_path i.isLt ht⟩ :=
    redOrientation_dart_redPathEdge hm i ⟨t + 1, ht⟩
  by_cases hv : v ∈ c.verts
  · obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hv
    let kFin : Fin c.verts.length := ⟨k, hk⟩
    let pFin : Fin c.verts.length :=
      ⟨(k + c.verts.length - 1) % c.verts.length, Nat.mod_lt _ c.length_pos⟩
    have hpnext : c.nextIdx pFin = kFin := by
      apply Fin.ext
      change ((k + c.verts.length - 1) % c.verts.length + 1) % c.verts.length = k
      rw [Nat.mod_add_mod]
      have hlen : 1 ≤ c.verts.length := by have := c.length_ge_three; omega
      have hadd : k + c.verts.length - 1 + 1 = k + c.verts.length := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    have hne_pn : pFin ≠ c.nextIdx kFin := by
      intro heq
      have hval := congrArg Fin.val heq
      change (k + c.verts.length - 1) % c.verts.length = (k + 1) % c.verts.length at hval
      have hlen := c.length_ge_three
      by_cases hk0 : k = 0
      · subst hk0
        simp only [zero_add] at hval
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · by_cases hkLast : k + 1 = c.verts.length
        · have h1 : (k + c.verts.length - 1) % c.verts.length = k - 1 := by
            have : k + c.verts.length - 1 = (k - 1) + c.verts.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, hkLast, Nat.mod_self] at hval
          omega
        · have h1 : (k + c.verts.length - 1) % c.verts.length = k - 1 := by
            have : k + c.verts.length - 1 = (k - 1) + c.verts.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, Nat.mod_eq_of_lt (by omega)] at hval
          omega
    have hne_verts : c.verts[pFin.val] ≠ c.verts[(c.nextIdx kFin).val] := by
      intro heq
      exact hne_pn ((List.nodup_iff_injective_getElem.mp c.nodup) heq)
    have hadj_prev : (redGraph D).induced.Adj v c.verts[pFin.val] := by
      have hadj := (c.adj_cycle pFin).symm
      have hnextv : c.verts[(pFin.val + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos) = v := by
        have hidx : (pFin.val + 1) % c.verts.length = k := congrArg Fin.val hpnext
        simp only [hidx, hvk]
      simpa only [Fin.getElem_fin, hnextv] using hadj
    have hadj_next : (redGraph D).induced.Adj v c.verts[(c.nextIdx kFin).val] := by
      have hadj := c.adj_cycle kFin
      simpa only [OrientedSimpleCycle.val_nextIdx, Fin.getElem_fin, kFin, hvk] using hadj
    rcases redVertex_internal_neighbors i.isLt ht _ hadj_prev with hp1 | hp2
    · rcases redVertex_internal_neighbors i.isLt ht _ hadj_next with hn1 | hn2
      · exact absurd (hp1.trans hn1.symm) hne_verts
      · have hsd1 : c.stepDart pFin = O.dart e₁ := by
          rw [hd₁]
          apply SimpleGraph.Dart.ext
          apply Prod.ext
          · simp only [c.stepDart_fst, Fin.getElem_fin, hp1, u₁]
          · simp only [c.stepDart_snd, Fin.getElem_fin, hpnext, kFin, hvk]
        have hsd2 : c.stepDart kFin = O.dart e₂ := by
          rw [hd₂]
          apply SimpleGraph.Dart.ext
          apply Prod.ext
          · simp only [c.stepDart_fst, Fin.getElem_fin, kFin, hvk]
          · simp only [c.stepDart_snd, Fin.getElem_fin, hn2, u₂]
        rw [c.boundaryVec_apply_of_stepDart_eq O hsd1, c.boundaryVec_apply_of_stepDart_eq O hsd2]
    · rcases redVertex_internal_neighbors i.isLt ht _ hadj_next with hn1 | hn2
      · have hsd1 : c.stepDart kFin = (O.dart e₁).symm := by
          rw [hd₁]
          apply SimpleGraph.Dart.ext
          apply Prod.ext
          · simp only [c.stepDart_fst, Fin.getElem_fin, kFin, hvk]; rfl
          · simp only [c.stepDart_snd, Fin.getElem_fin, hn1, u₁]; rfl
        have hsd2 : c.stepDart pFin = (O.dart e₂).symm := by
          rw [hd₂]
          apply SimpleGraph.Dart.ext
          apply Prod.ext
          · simp only [c.stepDart_fst, Fin.getElem_fin, hp2, u₂]; rfl
          · simp only [c.stepDart_snd, Fin.getElem_fin, hpnext, kFin, hvk]; rfl
        rw [c.boundaryVec_apply_of_stepDart_symm O hsd1,
          c.boundaryVec_apply_of_stepDart_symm O hsd2]
      · exact absurd (hp2.trans hn2.symm) hne_verts
  · have hnot1 : ∀ j : Fin c.verts.length, c.stepEdge j ≠ e₁ := by
      intro j heq
      have hmemv : v ∈ (c.stepEdge j).1 := by
        rw [heq]
        exact Sym2.mem_mk_right u₁ v
      rcases Sym2.mem_iff.mp hmemv with hv1 | hv2
      · rw [c.stepDart_fst] at hv1
        exact hv (hv1 ▸ List.getElem_mem j.isLt)
      · rw [c.stepDart_snd] at hv2
        exact hv (hv2 ▸ List.getElem_mem (c.nextIdx j).isLt)
    have hnot2 : ∀ j : Fin c.verts.length, c.stepEdge j ≠ e₂ := by
      intro j heq
      have hmemv : v ∈ (c.stepEdge j).1 := by
        rw [heq]
        exact Sym2.mem_mk_left v u₂
      rcases Sym2.mem_iff.mp hmemv with hv1 | hv2
      · rw [c.stepDart_fst] at hv1
        exact hv (hv1 ▸ List.getElem_mem j.isLt)
      · rw [c.stepDart_snd] at hv2
        exact hv (hv2 ▸ List.getElem_mem (c.nextIdx j).isLt)
    rw [c.boundaryVec_apply_of_not_mem O hnot1, c.boundaryVec_apply_of_not_mem O hnot2]

private theorem boundaryVec_redPathEdge_const {D : Cslib.Complexity.Graph}
    (hm : 2 ≤ D.distinctVertices.length) (c : OrientedSimpleCycle (redGraph D).induced)
    (i : Fin D.distinctVertices.length) (t : Fin (redPathLen D.distinctVertices.length)) :
    c.boundaryVec (redOrientation D) (redPathEdge i t) =
      c.boundaryVec (redOrientation D)
        (redPathEdge i ⟨0, by have := nine_le_redPathLen hm; omega⟩) := by
  rcases t with ⟨t, ht⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← boundaryVec_redPathEdge_step hm c i ht, ih (by omega)]

end GadgetEdges

section ForwardDirection

private theorem dirHamCycleToDCS_mem_of_dirHamCycle {D : Cslib.Complexity.Graph}
    (hm : 2 ≤ D.distinctVertices.length) (hD : D ∈ DirHamCycle) :
    dirHamCycleToDCS D ∈ DCSLanguage := by
  classical
  obtain ⟨p, hpnodup, hpV, -, hchain⟩ := hD
  set m := D.distinctVertices.length
  have hM : 9 ≤ redPathLen m := nine_le_redPathLen hm
  have hS : redStride m = redPathLen m + 1 := rfl
  have hSpos : 0 < redStride m := redStride_pos m
  have hp_mem_V : ∀ v, v ∈ p ↔ v ∈ D.distinctVertices := fun v ↦ by
    rw [hpV v, Cslib.Complexity.Graph.mem_distinctVertices]
  have hp_len : p.length = m := by
    have hset : p.toFinset = D.distinctVertices.toFinset := by
      ext v
      simp only [List.mem_toFinset, hp_mem_V]
    have hcard := congrArg Finset.card hset
    rwa [List.toFinset_card_of_nodup hpnodup,
      List.toFinset_card_of_nodup D.nodup_distinctVertices] at hcard
  have hex_q : ∀ r : Fin m, ∃ i : Fin m, D.distinctVertices.getD i.val 0 = p[r.val]'(by omega) := by
    intro r
    have hmem : p[r.val]'(by omega) ∈ D.distinctVertices :=
      (hp_mem_V _).mp (List.getElem_mem _)
    obtain ⟨i, hi, hiEq⟩ := List.getElem_of_mem hmem
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hiEq]
  let q : Fin m → Fin m := fun r ↦ (hex_q r).choose
  have hq_spec : ∀ r : Fin m, D.distinctVertices.getD (q r).val 0 = p[r.val]'(by omega) :=
    fun r ↦ (hex_q r).choose_spec
  have hq_inj : Function.Injective q := by
    intro r₁ r₂ heq
    have h1 := hq_spec r₁
    have h2 := hq_spec r₂
    rw [heq] at h1
    have hpEq : p[r₁.val]'(by omega) = p[r₂.val]'(by omega) := h1.symm.trans h2
    have hidx := (List.nodup_iff_injective_getElem.mp hpnodup)
      (a₁ := ⟨r₁.val, by omega⟩) (a₂ := ⟨r₂.val, by omega⟩) hpEq
    exact Fin.ext (by simpa using congrArg Fin.val hidx)
  have hq_surj : Function.Surjective q := Finite.surjective_of_injective hq_inj
  have hq_arc : ∀ r : Fin m,
      (D.distinctVertices.getD (q r).val 0,
        D.distinctVertices.getD (q ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩).val 0) ∈
        D.edges := by
    intro r
    rw [hq_spec, hq_spec]
    rw [Cycle.chain_coe_iff_isChain_append_take_one, List.isChain_iff_getElem] at hchain
    have htake : (p.take 1).length = 1 := by
      simp only [List.length_take, hp_len]
      omega
    have hlt : r.val + 1 < (p ++ p.take 1).length := by
      rw [List.length_append, hp_len, htake]; omega
    have hstep := hchain r.val hlt
    have hleft : (p ++ p.take 1)[r.val]'(by omega) = p[r.val]'(by omega) :=
      List.getElem_append_left (by omega)
    have hright : (p ++ p.take 1)[r.val + 1]'hlt =
        p[(r.val + 1) % m]'(by rw [hp_len]; exact Nat.mod_lt _ (by omega)) := by
      by_cases hlast : r.val + 1 = m
      · rw [List.getElem_append_right (by omega)]
        simp only [hp_len, hlast, Nat.sub_self, List.getElem_take, Nat.mod_self]
      · have hmod : (r.val + 1) % m = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [List.getElem_append_left (by omega)]
        simp only [hmod]
    rwa [hleft, hright] at hstep
  have hq_ne_next : ∀ r : Fin m,
      q r ≠ q ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro r heq
    have hr : r.val = (r.val + 1) % m := congrArg Fin.val (hq_inj heq)
    by_cases hlast : r.val + 1 = m
    · rw [hlast, Nat.mod_self] at hr; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hr; omega
  let cHam : OrientedSimpleCycle (redGraph D).induced :=
    { verts := (List.finRange (m * redStride m)).map fun idx ↦
        redVertex D (q ⟨idx.val / redStride m,
          Nat.div_lt_of_lt_mul (mul_comm m (redStride m) ▸ idx.isLt)⟩).isLt
          (Nat.mod_lt idx.val hSpos)
      length_ge_three := by
        simp only [List.length_map, List.length_finRange]
        nlinarith
      nodup := by
        refine List.Nodup.map (fun idx₁ idx₂ h ↦ ?_) (List.nodup_finRange _)
        have hval := congrArg Subtype.val h
        simp only [redVertex_val] at hval
        obtain ⟨hqi, hmod⟩ :=
          redVid_inj (Nat.mod_lt idx₁.val hSpos) (Nat.mod_lt idx₂.val hSpos) hval
        have hdiv : idx₁.val / redStride m = idx₂.val / redStride m :=
          congrArg Fin.val (hq_inj (Fin.ext hqi))
        apply Fin.ext
        have e1 := (Nat.div_add_mod idx₁.val (redStride m)).symm
        have e2 := (Nat.div_add_mod idx₂.val (redStride m)).symm
        rw [e1, e2, hdiv, hmod]
      adj_cycle := fun k ↦ by
        have hk : k.val < m * redStride m := by simpa using k.isLt
        have hkn : (k.val + 1) % (m * redStride m) < m * redStride m :=
          Nat.mod_lt _ (by positivity)
        simp only [Fin.getElem_fin, List.getElem_map, List.getElem_finRange, List.length_map,
          List.length_finRange]
        rw [redGraph_adj_iff]
        simp only [Fin.val_cast]
        set r := k.val / redStride m
        set t := k.val % redStride m
        have hr : r < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hk (mul_comm m (redStride m)))
        have ht : t < redStride m := Nat.mod_lt k.val hSpos
        have hk_eq : k.val = r * redStride m + t := by
          rw [mul_comm r (redStride m)]
          exact (Nat.div_add_mod k.val (redStride m)).symm
        by_cases hlast : t = redPathLen m
        · have hk1 : k.val + 1 = (r + 1) * redStride m := by
            rw [hk_eq, hlast, Nat.add_mul, one_mul, add_assoc]
            rfl
          have hmod_tot : (k.val + 1) % (m * redStride m) =
              ((r + 1) % m) * redStride m := by
            rw [hk1, Nat.mul_mod_mul_right]
          have hdiv_next : (k.val + 1) % (m * redStride m) / redStride m = (r + 1) % m := by
            rw [hmod_tot, Nat.mul_div_cancel _ hSpos]
          have hmod_next : (k.val + 1) % (m * redStride m) % redStride m = 0 := by
            rw [hmod_tot, Nat.mul_mod_left]
          have hq_next : (q ⟨(k.val + 1) % (m * redStride m) / redStride m,
              Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hkn (mul_comm m (redStride m)))⟩) =
              q ⟨(r + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
            congr 1
            exact Fin.ext hdiv_next
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, hlast, hmod_next, ?_⟩))))
          · rw [hq_next]
            intro heq
            exact hq_ne_next ⟨r, hr⟩ (Fin.ext heq)
          · rw [hq_next]
            exact hq_arc ⟨r, hr⟩
        · have ht_lt : t < redPathLen m := by omega
          have hk1_lt : k.val + 1 < m * redStride m := by
            have h1 : (r + 1) * redStride m ≤ m * redStride m := Nat.mul_le_mul_right _ hr
            have h2 : r * redStride m + (t + 1) < (r + 1) * redStride m := by
              rw [Nat.add_mul, one_mul]; omega
            omega
          have hmod_tot : (k.val + 1) % (m * redStride m) = r * redStride m + (t + 1) := by
            rw [Nat.mod_eq_of_lt hk1_lt, hk_eq, add_assoc]
          have hdiv_next : (k.val + 1) % (m * redStride m) / redStride m = r := by
            rw [hmod_tot, mul_comm, Nat.mul_add_div hSpos,
              Nat.div_eq_of_lt (succ_lt_redStride ht_lt), add_zero]
          have hmod_next : (k.val + 1) % (m * redStride m) % redStride m = t + 1 := by
            rw [hmod_tot, mul_comm, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (succ_lt_redStride ht_lt)]
          refine Or.inl ⟨?_, hmod_next⟩
          exact congrArg (fun x : Fin m ↦ (q x).val) (Fin.ext hdiv_next.symm) }
  have hcHam_len : cHam.verts.length = m * redStride m := by simp [cHam]
  have hcHam_step : ∀ (k : Fin cHam.verts.length),
      let r := k.val / redStride m
      let t := k.val % redStride m
      have hr : r < m := Nat.div_lt_of_lt_mul (mul_comm m (redStride m) ▸ (hcHam_len ▸ k.isLt))
      (cHam.stepDart k).fst.val = redVid m (q ⟨r, hr⟩).val t ∧
      (cHam.stepDart k).snd.val =
        if t < redPathLen m then redVid m (q ⟨r, hr⟩).val (t + 1)
        else redVid m (q ⟨(r + 1) % m, Nat.mod_lt _ (by omega)⟩).val 0 := by
    intro k
    dsimp only
    set r := k.val / redStride m
    set t := k.val % redStride m
    have hk : k.val < m * redStride m := hcHam_len ▸ k.isLt
    have hr : r < m := Nat.div_lt_of_lt_mul (mul_comm m (redStride m) ▸ hk)
    have ht : t < redStride m := Nat.mod_lt k.val hSpos
    have hk_eq : k.val = r * redStride m + t := by
      rw [mul_comm r (redStride m)]
      exact (Nat.div_add_mod k.val (redStride m)).symm
    rw [cHam.stepDart_fst, cHam.stepDart_snd]
    constructor
    · simp only [cHam, Fin.getElem_fin, List.getElem_map, List.getElem_finRange, redVertex_val,
        Fin.val_cast]
      rfl
    · simp only [Fin.getElem_fin, OrientedSimpleCycle.val_nextIdx]
      simp only [cHam, List.getElem_map, List.getElem_finRange, List.length_map,
        List.length_finRange, redVertex_val, Fin.val_cast]
      by_cases ht_lt : t < redPathLen m
      · simp only [ht_lt, ↓reduceIte]
        have hk1_lt : k.val + 1 < m * redStride m := by
          have h1 : (r + 1) * redStride m ≤ m * redStride m := Nat.mul_le_mul_right _ hr
          have h2 : r * redStride m + (t + 1) < (r + 1) * redStride m := by
            rw [Nat.add_mul, one_mul]; omega
          omega
        have hmod_tot : (k.val + 1) % (m * redStride m) = r * redStride m + (t + 1) := by
          rw [Nat.mod_eq_of_lt hk1_lt, hk_eq, add_assoc]
        have hdiv_next : (k.val + 1) % (m * redStride m) / redStride m = r := by
          rw [hmod_tot, mul_comm, Nat.mul_add_div hSpos,
            Nat.div_eq_of_lt (succ_lt_redStride ht_lt), add_zero]
        have hmod_next : (k.val + 1) % (m * redStride m) % redStride m = t + 1 := by
          rw [hmod_tot, mul_comm, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (succ_lt_redStride ht_lt)]
        rw [hmod_next]
        exact congrArg (fun x : Fin m ↦ redVid m (q x).val (t + 1)) (Fin.ext hdiv_next)
      · simp only [ht_lt, ↓reduceIte]
        have hlast : t = redPathLen m := by omega
        have hk1 : k.val + 1 = (r + 1) * redStride m := by
          rw [hk_eq, hlast, Nat.add_mul, one_mul, add_assoc]
          rfl
        have hmod_tot : (k.val + 1) % (m * redStride m) = ((r + 1) % m) * redStride m := by
          rw [hk1, Nat.mul_mod_mul_right]
        have hdiv_next : (k.val + 1) % (m * redStride m) / redStride m = (r + 1) % m := by
          rw [hmod_tot, Nat.mul_div_cancel _ hSpos]
        have hmod_next : (k.val + 1) % (m * redStride m) % redStride m = 0 := by
          rw [hmod_tot, Nat.mul_mod_left]
        rw [hmod_next]
        exact congrArg (fun x : Fin m ↦ redVid m (q x).val 0) (Fin.ext hdiv_next)
  rw [dirHamCycleToDCS_of_two_le hm, mem_DCSLanguage_iff_of_orientation _ (redOrientation D),
    cellSelectionFeasible_iff]
  let C : CellComplex2 (redGraph D).induced (redOrientation D) :=
    ⟨[cHam], List.nodup_singleton _⟩
  refine ⟨C, by simp [C], ?_⟩
  rw [DCSInstance.toFlows_eq]
  simp only [List.map_cons, List.map_nil, cellComplexLoss_singleton, Rat.cast_natCast]
  have hmpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  suffices hsq : ‖C.harmProj (orientedFlowOfList (redGraph D) (redOrientation D) (redFlow D))‖ ^ 2 <
      ((m + 1 : ℕ) : ℝ) ^ 2 by
    nlinarith [norm_nonneg (C.harmProj (orientedFlowOfList (redGraph D) (redOrientation D)
      (redFlow D)))]
  let f := orientedFlowOfList (redGraph D) (redOrientation D) (redFlow D)
  let b := cHam.boundaryVec (redOrientation D)
  let ξ : EuclideanSpace ℝ (Fin C.cells.length) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hB2 : C.boundaryLin2 ξ = b := by
    ext e
    rw [C.boundaryLin2_apply]
    have hlen1 : C.cells.length = 1 := rfl
    rw [Finset.sum_eq_single (⟨0, by simp [C]⟩ : Fin C.cells.length)]
    · change b e * 1 = b e
      ring
    · intro j _ hj
      exact absurd
        (Fin.ext (by have := j.isLt; simp only [C, List.length_singleton] at this; omega)) hj
    · intro h; exact absurd (Finset.mem_univ _) h
  have hle : ‖C.harmProj f‖ ^ 2 ≤ ‖f - b‖ ^ 2 := by
    rw [← hB2]
    exact C.norm_harmProj_sq_le f ξ
  let retEdge : Fin m → (redGraph D).induced.edgeSet := fun i ↦
    ⟨s(redVertex D i.isLt (redPathLen_lt_redStride m), redVertex D i.isLt hSpos),
      redGraph_adj_return hm i.isLt⟩
  let usedConn : Fin m → (redGraph D).induced.edgeSet := fun r ↦
    cHam.stepEdge ⟨r.val * redStride m + redPathLen m, by
      rw [hcHam_len]
      have h1 : (r.val + 1) * redStride m ≤ m * redStride m := Nat.mul_le_mul_right _ r.isLt
      have h2 : r.val * redStride m + redPathLen m < (r.val + 1) * redStride m := by
        rw [Nat.add_mul, one_mul, hS]; omega
      omega⟩
  let errSet : Finset (redGraph D).induced.edgeSet :=
    Finset.univ.image retEdge ∪ Finset.univ.image usedConn
  have hcard : errSet.card ≤ m + m := by
    calc errSet.card
        ≤ (Finset.univ.image retEdge).card + (Finset.univ.image usedConn).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin m)).card + (Finset.univ : Finset (Fin m)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = m + m := by simp
  have hconn_not_PR : ∀ a b : ℕ, (a, b) ∈ redConnEdges D →
      ¬ ((a, b) ∈ redPathEdges D ∨ (a, b) ∈ redReturnEdges D) := by
    intro a b hc hpr
    rw [mem_redConnEdges_iff] at hc
    obtain ⟨i₀, -, j₀, -, hneij, -, hEqC⟩ := hc
    rcases hpr with hp | hr
    · rw [mem_redPathEdges_iff] at hp
      obtain ⟨i₁, -, t₁, ht₁, hEqP⟩ := hp
      have h2 := congrArg Prod.snd (hEqP.symm.trans hEqC)
      have := (redVid_inj (succ_lt_redStride ht₁) hSpos h2).2
      omega
    · rw [mem_redReturnEdges_iff] at hr
      obtain ⟨i₁, -, hEqR⟩ := hr
      have h1 := (redVid_inj (redPathLen_lt_redStride m) (redPathLen_lt_redStride m)
        (congrArg Prod.fst (hEqR.symm.trans hEqC))).1
      have h2 := (redVid_inj hSpos hSpos (congrArg Prod.snd (hEqR.symm.trans hEqC))).1
      exact hneij (h1.symm.trans h2)
  have hpath_b_eq_one : ∀ (e : (redGraph D).induced.edgeSet),
      (((redOrientation D).dart e).fst.val, ((redOrientation D).dart e).snd.val) ∈ redPathEdges D →
      b e = 1 := by
    intro e hp
    set d := (redOrientation D).dart e
    rw [mem_redPathEdges_iff] at hp
    obtain ⟨i, hi, t, ht, hEq⟩ := hp
    have ht' : t < redPathLen m := ht
    obtain ⟨r, hrq⟩ := hq_surj ⟨i, hi⟩
    have hklt : r.val * redStride m + t < cHam.verts.length := by
      rw [hcHam_len]
      exact redVid_lt r.isLt (lt_redStride_of_lt_redPathLen ht')
    have hdart : cHam.stepDart ⟨r.val * redStride m + t, hklt⟩ = d := by
      have hst := hcHam_step ⟨r.val * redStride m + t, hklt⟩
      have hdiv : (r.val * redStride m + t) / redStride m = r.val := by
        rw [mul_comm, Nat.mul_add_div hSpos,
          Nat.div_eq_of_lt (lt_redStride_of_lt_redPathLen ht'), add_zero]
      have hmod : (r.val * redStride m + t) % redStride m = t := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_redStride_of_lt_redPathLen ht')]
      dsimp only at hst
      have hqEq : q ⟨(r.val * redStride m + t) / redStride m,
          Nat.div_lt_of_lt_mul (mul_comm m (redStride m) ▸ (hcHam_len ▸ hklt))⟩ = ⟨i, hi⟩ := by
        convert hrq using 2
        exact Fin.ext hdiv
      rw [hmod, hqEq] at hst
      simp only [ht', ↓reduceIte] at hst
      apply SimpleGraph.Dart.ext
      apply Prod.ext <;> apply Subtype.ext
      · exact hst.1.trans (congrArg Prod.fst hEq).symm
      · exact hst.2.trans (congrArg Prod.snd hEq).symm
    exact cHam.boundaryVec_apply_of_stepDart_eq (redOrientation D) hdart
  have hterm_zero : ∀ e : (redGraph D).induced.edgeSet, e ∉ errSet → (f e - b e) ^ 2 = 0 := by
    intro e he
    set d := (redOrientation D).dart e
    have hmem : (d.fst.val, d.snd.val) ∈ (redGraph D).edges := redOrientation_mem_edges D e
    rw [mem_redEdges_iff] at hmem
    rcases hmem with hp | hr | hc
    · have hf1 : f e = 1 := by
        rw [redFlow_apply hm e]
        simp only [d, hp, true_or, ↓reduceIte]
      rw [hf1, hpath_b_eq_one e hp]; ring
    · exfalso
      rw [mem_redReturnEdges_iff] at hr
      obtain ⟨i, hi, hEq⟩ := hr
      apply he
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩)
      apply Subtype.ext
      have hsym : s(d.fst, d.snd) = e.1 := (redOrientation D).dart_edge e
      rw [← hsym]
      have h1 : d.fst = redVertex D hi (redPathLen_lt_redStride m) :=
        Subtype.ext (by rw [redVertex_val]; exact congrArg Prod.fst hEq)
      have h2 : d.snd = redVertex D hi hSpos :=
        Subtype.ext (by rw [redVertex_val]; exact congrArg Prod.snd hEq)
      rw [h1, h2]
    · have hnotPR := hconn_not_PR d.fst.val d.snd.val hc
      have hf0 : f e = 0 := by
        rw [redFlow_apply hm e]
        simp only [d, hnotPR, ↓reduceIte]
      have hb0 : b e = 0 := by
        refine cHam.boundaryVec_apply_of_not_mem (redOrientation D) fun k hkEq ↦ ?_
        have hst := hcHam_step k
        dsimp only at hst
        set r := k.val / redStride m
        set t := k.val % redStride m
        have hr : r < m := Nat.div_lt_of_lt_mul (mul_comm m (redStride m) ▸ (hcHam_len ▸ k.isLt))
        have ht : t < redStride m := Nat.mod_lt k.val hSpos
        by_cases ht_lt : t < redPathLen m
        · simp only [ht_lt, ↓reduceIte] at hst
          rw [mem_redConnEdges_iff] at hc
          obtain ⟨i₀, -, j₀, -, hneij, -, hEq⟩ := hc
          have h1 : s((cHam.stepDart k).fst.val, (cHam.stepDart k).snd.val) =
              s(d.fst.val, d.snd.val) := by
            have hs : s((cHam.stepDart k).fst, (cHam.stepDart k).snd) = s(d.fst, d.snd) :=
              (congrArg Subtype.val hkEq).trans ((redOrientation D).dart_edge e).symm
            exact congrArg (Sym2.map Subtype.val) hs
          rw [hst.1, hst.2, (Prod.mk.inj hEq).1, (Prod.mk.inj hEq).2] at h1
          rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hi1 := (redVid_inj ht (redPathLen_lt_redStride m) ha).1
            have hi2 := (redVid_inj (succ_lt_redStride ht_lt) hSpos hb).1
            exact hneij (hi1.symm.trans hi2)
          · have hi1 := (redVid_inj ht hSpos ha).1
            have hi2 := (redVid_inj (succ_lt_redStride ht_lt) (redPathLen_lt_redStride m) hb).1
            exact hneij (hi2.symm.trans hi1)
        · have htEq : t = redPathLen m := by omega
          have hkEq' : k.val = r * redStride m + redPathLen m := by
            rw [← htEq, mul_comm]
            exact (Nat.div_add_mod k.val (redStride m)).symm
          apply he
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, ?_⟩)
          have hfin : (⟨r * redStride m + redPathLen m, by
              rw [hcHam_len]; exact redVid_lt hr (redPathLen_lt_redStride m)⟩ :
              Fin cHam.verts.length) = k := Fin.ext hkEq'.symm
          change cHam.stepEdge _ = e
          rw [hfin]
          exact hkEq
      rw [hf0, hb0]; ring
  have hterm_le : ∀ e : (redGraph D).induced.edgeSet, (f e - b e) ^ 2 ≤ 1 := by
    intro e
    set d := (redOrientation D).dart e
    have hmem : (d.fst.val, d.snd.val) ∈ (redGraph D).edges := redOrientation_mem_edges D e
    rw [mem_redEdges_iff] at hmem
    rcases hmem with hp | hr | hc
    · have hf1 : f e = 1 := by
        rw [redFlow_apply hm e]
        simp only [d, hp, true_or, ↓reduceIte]
      rw [hf1, hpath_b_eq_one e hp]
      norm_num
    · have hf1 : f e = 1 := by
        rw [redFlow_apply hm e]
        simp only [d, hr, or_true, ↓reduceIte]
      have hb0 : b e = 0 := by
        rw [mem_redReturnEdges_iff] at hr
        obtain ⟨i₀, -, hEq⟩ := hr
        refine cHam.boundaryVec_apply_of_not_mem (redOrientation D) fun k hkEq ↦ ?_
        have hst := hcHam_step k
        dsimp only at hst
        set r := k.val / redStride m
        set t := k.val % redStride m
        have hr' : r < m := Nat.div_lt_of_lt_mul (mul_comm m (redStride m) ▸ (hcHam_len ▸ k.isLt))
        have ht' : t < redStride m := Nat.mod_lt k.val hSpos
        have h1 : s((cHam.stepDart k).fst.val, (cHam.stepDart k).snd.val) =
            s(d.fst.val, d.snd.val) := by
          have hs : s((cHam.stepDart k).fst, (cHam.stepDart k).snd) = s(d.fst, d.snd) :=
            (congrArg Subtype.val hkEq).trans ((redOrientation D).dart_edge e).symm
          exact congrArg (Sym2.map Subtype.val) hs
        rw [(Prod.mk.inj hEq).1, (Prod.mk.inj hEq).2] at h1
        by_cases ht_lt : t < redPathLen m
        · simp only [ht_lt, ↓reduceIte] at hst
          rw [hst.1, hst.2] at h1
          rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have := (redVid_inj ht' (redPathLen_lt_redStride m) ha).2; omega
          · have := (redVid_inj (succ_lt_redStride ht_lt) (redPathLen_lt_redStride m) hb).2
            have := (redVid_inj ht' hSpos ha).2
            omega
        · simp only [ht_lt, ↓reduceIte] at hst
          rw [hst.1, hst.2] at h1
          rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hi1 := (redVid_inj ht' (redPathLen_lt_redStride m) ha).1
            have hi2 := (redVid_inj hSpos hSpos hb).1
            exact hq_ne_next ⟨r, hr'⟩ (Fin.ext (hi1.trans hi2.symm))
          · have := (redVid_inj ht' hSpos ha).2
            omega
      rw [hf1, hb0]
      norm_num
    · have hnotPR := hconn_not_PR d.fst.val d.snd.val hc
      have hf0 : f e = 0 := by
        rw [redFlow_apply hm e]
        simp only [d, hnotPR, ↓reduceIte]
      rw [hf0]
      rcases cHam.boundaryVec_apply_trichotomy (redOrientation D) e with hb | hb | hb <;>
        · rw [hb]; norm_num
  have hnorm_sq : ‖f - b‖ ^ 2 = ∑ e : (redGraph D).induced.edgeSet, (f e - b e) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hsum_le : ‖f - b‖ ^ 2 ≤ (errSet.card : ℝ) := by
    rw [hnorm_sq, ← Finset.sum_subset (Finset.subset_univ errSet) (fun e _ he ↦ hterm_zero e he)]
    calc ∑ e ∈ errSet, (f e - b e) ^ 2
        ≤ ∑ _e ∈ errSet, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ hterm_le e
      _ = (errSet.card : ℝ) := by simp
  have hcard_real : (errSet.card : ℝ) ≤ (m : ℝ) + (m : ℝ) := by exact_mod_cast hcard
  have hstrict : (m : ℝ) + (m : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith
  linarith

end ForwardDirection

section BackwardDirection

private theorem dirHamCycle_of_dirHamCycleToDCS_mem {D : Cslib.Complexity.Graph}
    (hm : 2 ≤ D.distinctVertices.length) (hmem : dirHamCycleToDCS D ∈ DCSLanguage) :
    D ∈ DirHamCycle := by
  classical
  set m := D.distinctVertices.length
  set M := redPathLen m
  set S := redStride m
  have hM : 9 ≤ M := nine_le_redPathLen hm
  have hS : S = M + 1 := rfl
  have hSpos : 0 < S := redStride_pos m
  have hMpos : 0 < M := by omega
  set O := redOrientation D
  set f := orientedFlowOfList (redGraph D) O (redFlow D)
  rw [dirHamCycleToDCS_of_two_le hm, mem_DCSLanguage_iff_of_orientation _ O,
    cellSelectionFeasible_iff] at hmem
  obtain ⟨C, hlen, hloss⟩ := hmem
  rw [DCSInstance.toFlows_eq] at hloss
  simp only [List.map_cons, List.map_nil, cellComplexLoss_singleton, Rat.cast_natCast] at hloss
  have hloss_sq : ‖C.harmProj f‖ ^ 2 < (M : ℝ) := by
    have h1 : ‖C.harmProj f‖ ^ 2 < ((m + 1 : ℕ) : ℝ) ^ 2 := by
      nlinarith [norm_nonneg (C.harmProj f)]
    have hMeq : (M : ℝ) = ((m + 1 : ℕ) : ℝ) ^ 2 := by
      change ((redPathLen m : ℕ) : ℝ) = _
      rw [redPathLen_eq]
      push_cast
      ring
    rwa [hMeq]
  have hf_gradFree : boundaryLin1 O f = 0 := by
    dsimp only [f, O]
    rw [redFlow_eq_sum_baseGadgetCycle hm, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    ext v
    have hv := congrFun (CellComplex2.boundaryMatrix1_mulVec_boundaryVec (redOrientation D)
      (baseGadgetCycle hm i)) v
    rw [boundaryLin1_apply]
    simpa [Matrix.mulVec, dotProduct] using hv
  have hcells_ne : C.cells ≠ [] := by
    intro hnil
    have hCeq : C = CellComplex2.skeleton (redGraph D).induced O := by
      ext
      rw [hnil, CellComplex2.skeleton_cells]
    rw [hCeq, CellComplex2.harmProj_skeleton_of_gradFree O hf_gradFree] at hloss_sq
    have hnorm_sq : ‖f‖ ^ 2 = ∑ e : (redGraph D).induced.edgeSet, (f e) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    let ePath : Fin M → (redGraph D).induced.edgeSet := fun t ↦ redPathEdge ⟨0, by omega⟩ t
    have hePath_inj : Function.Injective ePath := fun t₁ t₂ h ↦
      (Prod.mk.inj (redPathEdge_injective hm h)).2
    have hge : (M : ℝ) ≤ ‖f‖ ^ 2 := by
      rw [hnorm_sq]
      calc (M : ℝ)
          = ∑ _t : Fin M, (1 : ℝ) := by simp
        _ = ∑ t : Fin M, (f (ePath t)) ^ 2 := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [redFlow_redPathEdge hm ⟨0, by omega⟩ t]; norm_num
        _ = ∑ e ∈ Finset.univ.image ePath, (f e) ^ 2 :=
            (Finset.sum_image (f := fun e ↦ (f e) ^ 2) fun _ _ _ _ h ↦ hePath_inj h).symm
        _ ≤ ∑ e : (redGraph D).induced.edgeSet, (f e) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : OrientedSimpleCycle (redGraph D).induced, C.cells = [c₀] := by
    cases h : C.cells with
    | nil => exact absurd h hcells_ne
    | cons a l =>
      have hl : l = [] := by
        have hle1 : l.length + 1 ≤ 1 := by simpa [h] using hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hl
      exact ⟨a, rfl⟩
  obtain ⟨ξVec, hξEq⟩ := C.exists_coeff_norm_harmProj_sq_eq hf_gradFree
  set ξ : ℝ := ξVec ⟨0, by simp [hc₀]⟩
  have hB2_eq : C.boundaryLin2 ξVec = ξ • c₀.boundaryVec O := by
    ext e
    rw [C.boundaryLin2_apply]
    rw [Finset.sum_eq_single (⟨0, by simp [hc₀]⟩ : Fin C.cells.length)]
    · have hcget : C.cells[0]'(by simp [hc₀]) = c₀ := by simp [hc₀]
      simp only [Fin.getElem_fin, hcget, PiLp.smul_apply, smul_eq_mul, mul_comm]
      rfl
    · intro j _ hj
      exact absurd (Fin.ext (by
        have := j.isLt; simp only [hc₀, List.length_singleton] at this
        change j.val = 0; omega)) hj
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hξEq, hB2_eq] at hloss_sq
  have hdiff_sq : ∑ e : (redGraph D).induced.edgeSet,
      (f e - ξ * c₀.boundaryVec O e) ^ 2 < (M : ℝ) := by
    have hnorm : ‖f - ξ • c₀.boundaryVec O‖ ^ 2 =
        ∑ e : (redGraph D).induced.edgeSet, (f e - ξ * c₀.boundaryVec O e) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    rwa [← hnorm]
  let s : Fin m → ℝ := fun i ↦ c₀.boundaryVec O (redPathEdge i ⟨0, hMpos⟩)
  have hs_bound : ∀ i : Fin m, (1 - ξ * s i) ^ 2 < 1 := by
    intro i
    let ePath : Fin M → (redGraph D).induced.edgeSet := fun t ↦ redPathEdge i t
    have hePath_inj : Function.Injective ePath := fun t₁ t₂ h ↦
      (Prod.mk.inj (redPathEdge_injective hm h)).2
    have hsum_i : (M : ℝ) * (1 - ξ * s i) ^ 2 ≤
        ∑ e : (redGraph D).induced.edgeSet, (f e - ξ * c₀.boundaryVec O e) ^ 2 := by
      calc (M : ℝ) * (1 - ξ * s i) ^ 2
          = ∑ _t : Fin M, (1 - ξ * s i) ^ 2 := by simp
        _ = ∑ t : Fin M, (f (ePath t) - ξ * c₀.boundaryVec O (ePath t)) ^ 2 := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [redFlow_redPathEdge hm i t, boundaryVec_redPathEdge_const hm c₀ i t]
        _ = ∑ e ∈ Finset.univ.image ePath, (f e - ξ * c₀.boundaryVec O e) ^ 2 :=
            (Finset.sum_image (f := fun e ↦ (f e - ξ * c₀.boundaryVec O e) ^ 2)
              fun _ _ _ _ h ↦ hePath_inj h).symm
        _ ≤ ∑ e : (redGraph D).induced.edgeSet, (f e - ξ * c₀.boundaryVec O e) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hMreal : (0 : ℝ) < (M : ℝ) := by positivity
    nlinarith
  have hs_pm : ∀ i : Fin m, s i = 1 ∨ s i = -1 := by
    intro i
    rcases c₀.boundaryVec_apply_trichotomy O (redPathEdge i ⟨0, hMpos⟩) with h1 | h2 | h0
    · exact Or.inl h1
    · exact Or.inr h2
    · exfalso
      have hb := hs_bound i
      change (1 - ξ * c₀.boundaryVec O (redPathEdge i ⟨0, hMpos⟩)) ^ 2 < 1 at hb
      rw [h0] at hb
      linarith
  have hs_same : ∀ i j : Fin m, s i = s j := by
    intro i j
    rcases hs_pm i with hi | hi <;> rcases hs_pm j with hj | hj
    · exact hi.trans hj.symm
    · exfalso
      have bi := hs_bound i; rw [hi] at bi
      have bj := hs_bound j; rw [hj] at bj
      nlinarith
    · exfalso
      have bi := hs_bound i; rw [hi] at bi
      have bj := hs_bound j; rw [hj] at bj
      nlinarith
    · exact hi.trans hj.symm
  obtain ⟨c₁, hc₁_all⟩ : ∃ c₁ : OrientedSimpleCycle (redGraph D).induced,
      ∀ (i : Fin m) (t : Fin M), c₁.boundaryVec O (redPathEdge i t) = 1 := by
    rcases hs_pm ⟨0, by omega⟩ with hpos | hneg
    · refine ⟨c₀, fun i t ↦ ?_⟩
      rw [boundaryVec_redPathEdge_const hm c₀ i t]
      exact (hs_same i ⟨0, by omega⟩).trans hpos
    · refine ⟨c₀.reverse, fun i t ↦ ?_⟩
      rw [c₀.boundaryVec_reverse O, PiLp.neg_apply, boundaryVec_redPathEdge_const hm c₀ i t]
      have hsi : c₀.boundaryVec O (redPathEdge i ⟨0, hMpos⟩) = -1 :=
        (hs_same i ⟨0, by omega⟩).trans hneg
      rw [hsi, neg_neg]
  have hv0_mem : redVertex D (by omega : 0 < m) hSpos ∈ c₁.verts := by
    obtain ⟨k, hk⟩ := exists_stepDart_of_boundaryVec_eq_one O c₁ (hc₁_all ⟨0, by omega⟩ ⟨0, hMpos⟩)
    rw [redOrientation_dart_redPathEdge hm ⟨0, by omega⟩ ⟨0, hMpos⟩] at hk
    have hfst : c₁.verts[k.val] = redVertex D (by omega : 0 < m) hSpos := by
      have := congrArg (fun x : (redGraph D).induced.Dart ↦ x.fst) hk
      simpa only [c₁.stepDart_fst, Fin.getElem_fin] using this
    rw [← hfst]
    exact List.getElem_mem k.isLt
  obtain ⟨k₀, hk₀_lt, hk₀_eq⟩ := List.getElem_of_mem hv0_mem
  let c : OrientedSimpleCycle (redGraph D).induced := c₁.rotate k₀
  have hc_all : ∀ (i : Fin m) (t : Fin M), c.boundaryVec O (redPathEdge i t) = 1 := by
    intro i t
    rw [c₁.boundaryVec_rotate O k₀]
    exact hc₁_all i t
  have hc_verts0 : c.verts[0]'(c.length_pos) = redVertex D (by omega : 0 < m) hSpos := by
    change (c₁.verts.rotate k₀)[0]'(by simpa using c₁.length_pos) = _
    rw [List.getElem_rotate c₁.verts k₀ 0 (by simpa using c₁.length_pos)]
    simp only [zero_add, Nat.mod_eq_of_lt hk₀_lt, hk₀_eq]
  have hc_mem_all : ∀ (i : Fin m) (t : Fin S), redVertex D i.isLt t.isLt ∈ c.verts := by
    intro i t
    by_cases ht : t.val < M
    · obtain ⟨k, hk⟩ := exists_stepDart_of_boundaryVec_eq_one O c (hc_all i ⟨t.val, ht⟩)
      rw [redOrientation_dart_redPathEdge hm i ⟨t.val, ht⟩] at hk
      have hfst : c.verts[k.val] = redVertex D i.isLt t.isLt := by
        have := congrArg (fun x : (redGraph D).induced.Dart ↦ x.fst) hk
        simpa only [c.stepDart_fst, Fin.getElem_fin] using this
      rw [← hfst]
      exact List.getElem_mem k.isLt
    · have htEq : t.val = M := by omega
      have hMm1 : M - 1 < redPathLen D.distinctVertices.length := by change M - 1 < M; omega
      obtain ⟨k, hk⟩ := exists_stepDart_of_boundaryVec_eq_one O c
        (hc_all i ⟨M - 1, hMm1⟩)
      rw [redOrientation_dart_redPathEdge hm i ⟨M - 1, hMm1⟩] at hk
      have hsnd : c.verts[(c.nextIdx k).val] =
          redVertex D i.isLt (succ_lt_redStride hMm1) := by
        have := congrArg (fun x : (redGraph D).induced.Dart ↦ x.snd) hk
        simpa only [c.stepDart_snd, Fin.getElem_fin] using this
      have hvEq : redVertex D i.isLt t.isLt =
          redVertex D i.isLt (succ_lt_redStride hMm1) := by
        apply Subtype.ext
        simp only [redVertex_val]
        have : M - 1 + 1 = t.val := by omega
        rw [this]
      rw [hvEq, ← hsnd]
      exact List.getElem_mem (c.nextIdx k).isLt
  have hc_len : c.verts.length = m * S := by
    have hmap_nodup : (c.verts.map Subtype.val).Nodup :=
      List.Nodup.map (fun _ _ h ↦ Subtype.ext h) c.nodup
    have hset : (c.verts.map Subtype.val).toFinset = (List.range (m * S)).toFinset := by
      ext v
      simp only [List.mem_toFinset, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨w, -, rfl⟩
        exact (mem_redGraph_vertices_iff D w.val).mp w.2
      · intro hv
        obtain ⟨hi, ht, hvEq⟩ := eq_redVid_div_mod hv
        exact ⟨redVertex D hi ht, hc_mem_all ⟨v / S, hi⟩ ⟨v % S, ht⟩,
          by rw [redVertex_val]; exact hvEq.symm⟩
    have hcard := congrArg Finset.card hset
    rw [List.toFinset_card_of_nodup hmap_nodup, List.toFinset_card_of_nodup List.nodup_range,
      List.length_map, List.length_range] at hcard
    exact hcard
  have hc_step_forward : ∀ (k : Fin c.verts.length) {i t : ℕ} (hi : i < m) (ht : t < M),
      c.verts[k.val] = redVertex D hi (lt_redStride_of_lt_redPathLen ht) →
      c.verts[(c.nextIdx k).val] = redVertex D hi (succ_lt_redStride ht) := by
    intro k i t hi ht hkEq
    obtain ⟨k', hk'⟩ := exists_stepDart_of_boundaryVec_eq_one O c (hc_all ⟨i, hi⟩ ⟨t, ht⟩)
    rw [redOrientation_dart_redPathEdge hm ⟨i, hi⟩ ⟨t, ht⟩] at hk'
    have hfst := congrArg (fun x : (redGraph D).induced.Dart ↦ x.fst) hk'
    have hsnd := congrArg (fun x : (redGraph D).induced.Dart ↦ x.snd) hk'
    rw [c.stepDart_fst] at hfst
    rw [c.stepDart_snd] at hsnd
    have hkeq : k' = k := (List.nodup_iff_injective_getElem.mp c.nodup) (hfst.trans hkEq.symm)
    subst hkeq
    exact hsnd
  have hc_block_walk : ∀ (r : ℕ) (hr : r < m) (i : ℕ) (hi : i < m),
      c.verts[r * S]'(by rw [hc_len]; exact redVid_lt hr hSpos) = redVertex D hi hSpos →
      (∀ t (ht : t < S),
        c.verts[r * S + t]'(by rw [hc_len]; exact redVid_lt hr ht) = redVertex D hi ht) ∧
      ∃ j : ℕ, ∃ hj : j < m, j ≠ i ∧
        (D.distinctVertices.getD i 0, D.distinctVertices.getD j 0) ∈ D.edges ∧
        c.verts[((r + 1) % m) * S]'(by
          rw [hc_len]
          exact redVid_lt (Nat.mod_lt _ (by omega)) hSpos) = redVertex D hj hSpos := by
    intro r hr i hi hstart
    have hwalk : ∀ t (ht : t < S),
        c.verts[r * S + t]'(by rw [hc_len]; exact redVid_lt hr ht) = redVertex D hi ht := by
      intro t
      induction t with
      | zero =>
        intro ht
        simpa using hstart
      | succ t ih =>
        intro ht
        have htM : t < M := by omega
        have hprev := ih (lt_redStride_of_lt_redPathLen htM)
        have hlt1 : r * S + t < c.verts.length := by
          rw [hc_len]; exact redVid_lt hr (lt_redStride_of_lt_redPathLen htM)
        have hstep := hc_step_forward ⟨r * S + t, hlt1⟩ hi htM hprev
        have hnext_val : (c.nextIdx ⟨r * S + t, hlt1⟩).val = r * S + (t + 1) := by
          change (r * S + t + 1) % c.verts.length = r * S + (t + 1)
          rw [hc_len, add_assoc]
          exact Nat.mod_eq_of_lt (redVid_lt hr ht)
        simpa only [hnext_val] using hstep
    refine ⟨hwalk, ?_⟩
    have hltM : r * S + M < c.verts.length := by
      rw [hc_len]; exact redVid_lt hr (redPathLen_lt_redStride m)
    have hnext_idx : (r * S + M + 1) % c.verts.length = ((r + 1) % m) * S := by
      rw [hc_len, show r * S + M + 1 = (r + 1) * S by rw [Nat.add_mul, one_mul, hS]; omega,
        Nat.mul_mod_mul_right]
    have hadj := c.adj_cycle ⟨r * S + M, hltM⟩
    set w := c.verts[((r + 1) % m) * S]'(by
      rw [hc_len]; exact redVid_lt (Nat.mod_lt _ (by omega)) hSpos)
    have hadj' : (redGraph D).induced.Adj (redVertex D hi (redPathLen_lt_redStride m)) w := by
      have h1 : c.verts[r * S + M]'hltM = redVertex D hi (redPathLen_lt_redStride m) :=
        hwalk M (redPathLen_lt_redStride m)
      have h2 : c.verts[(r * S + M + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos) = w := by
        simp only [w, hnext_idx]
      simpa only [Fin.getElem_fin, h1, h2] using hadj
    have hwlt : w.val < m * S := (mem_redGraph_vertices_iff D w.val).mp w.2
    obtain ⟨hj, hs, hwEq⟩ := eq_redVid_div_mod hwlt
    set j := w.val / S
    set s' := w.val % S
    have hwv : w = redVertex D hj hs := Subtype.ext (by rw [redVertex_val]; exact hwEq)
    rw [hwv, redGraph_adj_iff] at hadj'
    rcases hadj' with ⟨hiEq, h1⟩ | ⟨hiEq, h1⟩ | ⟨hiEq, _, h2⟩ | ⟨_, h1, _⟩ |
      ⟨hne, _, h2, harc⟩ | ⟨_, h1, _, _⟩
    · omega
    · exfalso
      have hsEq : s' = M - 1 := by omega
      have hw_prev : w = c.verts[r * S + (M - 1)]'(by
          rw [hc_len]; exact redVid_lt hr (by omega)) := by
        rw [hwalk (M - 1) (by omega), hwv]
        apply Subtype.ext
        simp only [redVertex_val, ← hiEq, hsEq]
      have hidxEq := (List.nodup_iff_injective_getElem.mp c.nodup)
        (a₁ := ⟨((r + 1) % m) * S, by rw [hc_len]; exact redVid_lt (Nat.mod_lt _ (by omega)) hSpos⟩)
        (a₂ := ⟨r * S + (M - 1), by rw [hc_len]; exact redVid_lt hr (by omega)⟩) hw_prev
      have hvEq : ((r + 1) % m) * S = r * S + (M - 1) := congrArg Fin.val hidxEq
      have hmod0 : (((r + 1) % m) * S) % S = 0 := Nat.mul_mod_left _ _
      have hmod1 : (r * S + (M - 1)) % S = M - 1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hmodEq := congrArg (· % S) hvEq
      rw [hmod0, hmod1] at hmodEq
      omega
    · exfalso
      have hw_start : w = c.verts[r * S]'(by rw [hc_len]; exact redVid_lt hr hSpos) := by
        rw [hstart, hwv]
        apply Subtype.ext
        simp only [redVertex_val, ← hiEq, h2]
      have hidxEq := (List.nodup_iff_injective_getElem.mp c.nodup)
        (a₁ := ⟨((r + 1) % m) * S, by rw [hc_len]; exact redVid_lt (Nat.mod_lt _ (by omega)) hSpos⟩)
        (a₂ := ⟨r * S, by rw [hc_len]; exact redVid_lt hr hSpos⟩) hw_start
      have hvEq : ((r + 1) % m) * S = r * S := congrArg Fin.val hidxEq
      have hrEq : (r + 1) % m = r := Nat.eq_of_mul_eq_mul_right hSpos hvEq
      by_cases hlast : r + 1 = m
      · rw [hlast, Nat.mod_self] at hrEq; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hrEq; omega
    · omega
    · refine ⟨j, hj, hne.symm, harc, ?_⟩
      change w = redVertex D hj hSpos
      rw [hwv]
      apply Subtype.ext
      simp only [redVertex_val, h2]
    · omega
  have hmod_zero : ∀ r (hr : r < m),
      (c.verts[r * S]'(by rw [hc_len]; exact redVid_lt hr hSpos)).val % S = 0 := by
    intro r
    induction r with
    | zero =>
      intro hr
      have h0 : c.verts[0 * S]'(by rw [hc_len]; exact redVid_lt hr hSpos) =
          redVertex D (by omega : 0 < m) hSpos := by
        simpa using hc_verts0
      rw [h0, redVertex_val, redVid_mod hSpos]
    | succ r ih =>
      intro hr
      have hr' : r < m := by omega
      have hprev_mod := ih hr'
      set w := c.verts[r * S]'(by rw [hc_len]; exact redVid_lt hr' hSpos)
      have hwlt : w.val < m * S := (mem_redGraph_vertices_iff D w.val).mp w.2
      obtain ⟨hi, -, hwEq⟩ := eq_redVid_div_mod hwlt
      have hw_red : w = redVertex D hi hSpos := by
        apply Subtype.ext
        rw [redVertex_val, ← hprev_mod]
        exact hwEq
      obtain ⟨-, j, hj, -, -, hnext⟩ := hc_block_walk r hr' (w.val / S) hi hw_red
      have hrmod : (r + 1) % m = r + 1 := Nat.mod_eq_of_lt hr
      have hnext' : c.verts[(r + 1) * S]'(by rw [hc_len]; exact redVid_lt hr hSpos) =
          redVertex D hj hSpos := by
        simpa only [hrmod] using hnext
      rw [hnext', redVertex_val, redVid_mod hSpos]
  let blk : Fin m → Fin m := fun r ↦
    ⟨(c.verts[r.val * S]'(by rw [hc_len]; exact redVid_lt r.isLt hSpos)).val / S,
      Nat.div_lt_of_lt_mul (mul_comm m S ▸
        (mem_redGraph_vertices_iff D _).mp
          (c.verts[r.val * S]'(by rw [hc_len]; exact redVid_lt r.isLt hSpos)).2)⟩
  have hblk_vert : ∀ r : Fin m,
      c.verts[r.val * S]'(by rw [hc_len]; exact redVid_lt r.isLt hSpos) =
        redVertex D (blk r).isLt hSpos := by
    intro r
    set w := c.verts[r.val * S]'(by rw [hc_len]; exact redVid_lt r.isLt hSpos)
    have hwlt : w.val < m * S := (mem_redGraph_vertices_iff D w.val).mp w.2
    obtain ⟨-, -, hwEq⟩ := eq_redVid_div_mod hwlt
    apply Subtype.ext
    rw [redVertex_val]
    have hm0 : w.val % S = 0 := hmod_zero r.val r.isLt
    change w.val = redVid m (w.val / S) 0
    rw [← hm0]
    exact hwEq
  have hblk_inj : Function.Injective blk := by
    intro r₁ r₂ heq
    have hvEq : c.verts[r₁.val * S]'(by rw [hc_len]; exact redVid_lt r₁.isLt hSpos) =
        c.verts[r₂.val * S]'(by rw [hc_len]; exact redVid_lt r₂.isLt hSpos) := by
      rw [hblk_vert r₁, hblk_vert r₂]
      apply Subtype.ext
      simp only [redVertex_val, congrArg Fin.val heq]
    have hidxEq := (List.nodup_iff_injective_getElem.mp c.nodup)
      (a₁ := ⟨r₁.val * S, by rw [hc_len]; exact redVid_lt r₁.isLt hSpos⟩)
      (a₂ := ⟨r₂.val * S, by rw [hc_len]; exact redVid_lt r₂.isLt hSpos⟩) hvEq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hSpos (congrArg Fin.val hidxEq))
  have hblk_surj : Function.Surjective blk := Finite.surjective_of_injective hblk_inj
  have hblk_arc : ∀ r : Fin m,
      (D.distinctVertices.getD (blk r).val 0,
        D.distinctVertices.getD (blk ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩).val 0) ∈
        D.edges := by
    intro r
    obtain ⟨-, j, hj, -, harc, hnext⟩ := hc_block_walk r.val r.isLt (blk r).val (blk r).isLt
      (hblk_vert r)
    have hnext2 := hblk_vert ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hjEq : (blk ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩).val = j := by
      have hvEq : redVertex D (blk ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩).isLt hSpos =
          redVertex D hj hSpos := hnext2.symm.trans hnext
      have hval := congrArg Subtype.val hvEq
      simp only [redVertex_val] at hval
      exact (redVid_inj hSpos hSpos hval).1
    rwa [hjEq]
  let p : List ℕ := (List.finRange m).map fun r ↦ D.distinctVertices.getD (blk r).val 0
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · refine List.Nodup.map (fun r₁ r₂ h ↦ ?_) (List.nodup_finRange m)
    have h1 : D.distinctVertices[(blk r₁).val]'(blk r₁).isLt =
        D.distinctVertices[(blk r₂).val]'(blk r₂).isLt := by
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (blk r₁).isLt,
        List.getElem?_eq_getElem (blk r₂).isLt, Option.getD_some] using h
    exact hblk_inj ((List.nodup_iff_injective_getElem.mp D.nodup_distinctVertices) h1)
  · intro v
    rw [← Cslib.Complexity.Graph.mem_distinctVertices]
    simp only [p, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨r, rfl⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (blk r).isLt, Option.getD_some]
      exact List.getElem_mem (blk r).isLt
    · intro hv
      obtain ⟨i, hi, hiEq⟩ := List.getElem_of_mem hv
      obtain ⟨r, hr⟩ := hblk_surj ⟨i, hi⟩
      refine ⟨r, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (blk r).isLt, Option.getD_some]
      simp only [hr, hiEq]
  · intro hnil
    have hlen_p : p.length = m := by simp [p]
    rw [hnil] at hlen_p
    simp only [List.length_nil] at hlen_p
    omega
  · rw [Cycle.chain_coe_iff_isChain_append_take_one, List.isChain_iff_getElem]
    intro r hr
    have hplen : p.length = m := by simp [p]
    have htake : (p.take 1).length = 1 := by simp only [List.length_take, hplen]; omega
    have hr_lt : r < m := by rw [List.length_append, hplen, htake] at hr; omega
    have hleft : (p ++ p.take 1)[r]'(by omega) =
        D.distinctVertices.getD (blk ⟨r, hr_lt⟩).val 0 := by
      rw [List.getElem_append_left (by omega)]
      simp [p]
    have hright : (p ++ p.take 1)[r + 1]'hr =
        D.distinctVertices.getD (blk ⟨(r + 1) % m, Nat.mod_lt _ (by omega)⟩).val 0 := by
      by_cases hlast : r + 1 = m
      · rw [List.getElem_append_right (by omega)]
        simp only [hplen, hlast, Nat.sub_self, List.getElem_take, p, List.getElem_map,
          List.getElem_finRange]
        exact congrArg (fun x : Fin m ↦ D.distinctVertices.getD (blk x).val 0)
          (Fin.ext (by simp))
      · have hmod : (r + 1) % m = r + 1 := Nat.mod_eq_of_lt (by omega)
        rw [List.getElem_append_left (by omega)]
        simp only [p, List.getElem_map, List.getElem_finRange]
        exact congrArg (fun x : Fin m ↦ D.distinctVertices.getD (blk x).val 0)
          (Fin.ext (by simp [hmod]))
    rw [hleft, hright]
    exact hblk_arc ⟨r, hr_lt⟩

end BackwardDirection

section MainTheorem

/-- Correctness of the reduction `dirHamCycleToDCS` with respect to `DCSLanguage`. -/
theorem dirHamCycleToDCS_mem_iff (D : Cslib.Complexity.Graph) :
    dirHamCycleToDCS D ∈ DCSLanguage ↔ D ∈ DirHamCycle := by
  by_cases h0 : D.distinctVertices.length = 0
  · rw [dirHamCycleToDCS_of_length_zero h0]
    exact ⟨fun h ↦ absurd h dcsNoInstance_not_mem_DCSLanguage,
      fun h ↦ absurd h (not_mem_dirHamCycle_of_length_zero h0)⟩
  · by_cases h1 : D.distinctVertices.length = 1
    · rw [mem_dirHamCycle_iff_arc_of_length_one h1]
      by_cases harc : (D.distinctVertices.getD 0 0, D.distinctVertices.getD 0 0) ∈ D.edges
      · rw [dirHamCycleToDCS_of_length_one_arc h1 harc]
        exact ⟨fun _ ↦ harc, fun _ ↦ dcsYesInstance_mem_DCSLanguage⟩
      · rw [dirHamCycleToDCS_of_length_one_not_arc h1 harc]
        exact ⟨fun h ↦ absurd h dcsNoInstance_not_mem_DCSLanguage, fun h ↦ absurd h harc⟩
    · have hm : 2 ≤ D.distinctVertices.length := by omega
      exact ⟨dirHamCycle_of_dirHamCycleToDCS_mem hm, dirHamCycleToDCS_mem_of_dirHamCycle hm⟩

/-- Correctness of `dirHamCycleToDCS` with respect to `DCSGradientFreeLanguage`. -/
theorem dirHamCycleToDCS_mem_gradientFree_iff (D : Cslib.Complexity.Graph) :
    dirHamCycleToDCS D ∈ DCSGradientFreeLanguage ↔ D ∈ DirHamCycle := by
  rw [mem_DCSGradientFreeLanguage_iff, dirHamCycleToDCS_mem_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨dirHamCycleToDCS_isGradientFree D, h⟩⟩

/-- Polynomial-time many-one reduction `DirHamCycle ≤_p DCSLanguage`. -/
theorem polyTimeReducible_DirHamCycle_DCS :
    PolyTimeReducible encGraph encDCSInstance DirHamCycle DCSLanguage :=
  ⟨dirHamCycleToDCS, computableInPolyTime_dirHamCycleToDCS,
    fun D ↦ (dirHamCycleToDCS_mem_iff D).symm⟩

/-- Polynomial-time many-one reduction `DirHamCycle ≤_p DCSGradientFreeLanguage`. -/
theorem polyTimeReducible_DirHamCycle_DCSGradientFree :
    PolyTimeReducible encGraph encDCSInstance DirHamCycle DCSGradientFreeLanguage :=
  ⟨dirHamCycleToDCS, computableInPolyTime_dirHamCycleToDCS,
    fun D ↦ (dirHamCycleToDCS_mem_gradientFree_iff D).symm⟩

/-- **Theorem 1 (`main.tex:315-317`)**: Decision Cell Selection (`DCS`) is
NP-hard under polynomial-time many-one reductions. -/
theorem decisionCellSelection_npHard : NPHard encDCSInstance DCSLanguage :=
  DirHamCycle_npHard.trans polyTimeReducible_DirHamCycle_DCS

/-- **Theorem 1 (gradient-free strengthening, `main.tex:224, 256-258`)**: Decision Cell Selection
remains NP-hard even when all input edge flows are guaranteed to be gradient-free (`B₁ f = 0`). -/
theorem decisionCellSelectionGradientFree_npHard :
    NPHard encDCSInstance DCSGradientFreeLanguage :=
  DirHamCycle_npHard.trans polyTimeReducible_DirHamCycle_DCSGradientFree

end MainTheorem

end Papers.arxiv_2309_01632
