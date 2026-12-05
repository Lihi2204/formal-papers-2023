module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2310_04118.FreeConnexHypergraph
public import Papers.arxiv_2310_04118.FreeConnexLowerBase

import Mathlib.Tactic.Linarith

/-!
# Unified Triangle Reduction for Free-Connex CQ Conditional Lower Bounds

Reduces `TriangleDetectionConjecture` to `CDoLin` evaluation of any self-join-free inequality-free
CQ containing either a minimal uncovered 3-clique (`K_3`) or a chordless cycle (`C_l, l ≥ 4`).
-/

namespace Papers.arxiv_2310_04118

public section

local notation "opsB" => URAMOps.standard BoolSemiring

/-! ## 2. Unified Triangle Reduction (Chordless Cycles `C_l, l ≥ 4` and Uncovered `K_3`) -/

/-- Three-group variable partition of a CQ supporting a triangle-detection reduction. -/
structure TriangleGadget {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : CQ arity C Voc) where
  /-- Assignment of query variables to one of three triangle-vertex groups (or `none`). -/
  grp : Var → Option (Fin 3)
  no_all_three : ∀ a ∈ Q.atoms,
    ¬ (∃ v0 ∈ a.vars, grp v0 = some 0) ∨
    ¬ (∃ v1 ∈ a.vars, grp v1 = some 1) ∨
    ¬ (∃ v2 ∈ a.vars, grp v2 = some 2)
  edge01 : ∃ a ∈ Q.atoms, ∃ v0 ∈ a.vars, ∃ v1 ∈ a.vars, grp v0 = some 0 ∧ grp v1 = some 1
  edge12 : ∃ a ∈ Q.atoms, ∃ v1 ∈ a.vars, ∃ v2 ∈ a.vars, grp v1 = some 1 ∧ grp v2 = some 2
  edge20 : ∃ a ∈ Q.atoms, ∃ v2 ∈ a.vars, ∃ v0 ∈ a.vars, grp v2 = some 2 ∧ grp v0 = some 0
  unique_val : ∀ (ν : Var → ℕ+),
    (∀ a ∈ Q.atoms, ∀ x ∈ a.vars, ∀ y ∈ a.vars, grp x = grp y → grp x ≠ none → ν x = ν y) →
    ∃ u v w : ℕ+, ∀ x, match grp x with
      | some 0 => ν x = u | some 1 => ν x = v | some 2 => ν x = w | none => True

/-- Builds a `TriangleGadget` from an uncovered 3-clique `K` in the primal graph of `Q`. -/
noncomputable def triangleGadgetOfK3 {R C : Type*} {arity : R → ℕ} [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc)
    (K : Finset Var) (hK : IsMinUncoveredClique (fun i : Fin Q.atoms.length => (Q.atoms[i]).vars) K)
    (hcard : K.card = 3) : TriangleGadget Q := by
  classical
  let e : Fin 3 ≃ K := (K.equivFin.trans (finCongr hcard)).symm
  let x : Fin 3 → Var := fun i => (e i).val
  have hx_mem : ∀ i, x i ∈ K := fun i => (e i).property
  have hx_inj : Function.Injective x := fun i j h => e.injective (Subtype.ext h)
  let grp : Var → Option (Fin 3) := fun v =>
    if v = x 0 then some 0 else if v = x 1 then some 1 else if v = x 2 then some 2 else none
  have hgrp_eq : ∀ i : Fin 3, grp (x i) = some i := fun i => by
    fin_cases i
    · simp [grp]
    · simp [grp, (show x 1 ≠ x 0 from fun h => absurd (hx_inj h) (by decide))]
    · simp [grp, (show x 2 ≠ x 0 from fun h => absurd (hx_inj h) (by decide)),
        (show x 2 ≠ x 1 from fun h => absurd (hx_inj h) (by decide))]
  have hgrp_inv : ∀ v (i : Fin 3), grp v = some i → v = x i := fun v i h => by
    simp only [grp] at h
    split_ifs at h with h0 h1 h2
    · cases h; exact h0
    · cases h; exact h1
    · cases h; exact h2
  have hedge : ∀ (i j : Fin 3), i ≠ j →
      ∃ a ∈ Q.atoms, ∃ vi ∈ a.vars, ∃ vj ∈ a.vars, grp vi = some i ∧ grp vj = some j := by
    intro i j hij
    have hadj := hK.2.1 (x i) (hx_mem i) (x j) (hx_mem j) (fun h => hij (hx_inj h))
    rcases hadj.2 with ⟨idx, hi, hj⟩
    exact ⟨Q.atoms[idx], List.getElem_mem _, x i, hi, x j, hj, hgrp_eq i, hgrp_eq j⟩
  exact {
    grp := grp
    no_all_three := fun a ha => by
      by_contra h; push Not at h
      rcases h with ⟨⟨v0, hv0, hg0⟩, ⟨v1, hv1, hg1⟩, ⟨v2, hv2, hg2⟩⟩
      rw [hgrp_inv v0 0 hg0] at hv0
      rw [hgrp_inv v1 1 hg1] at hv1
      rw [hgrp_inv v2 2 hg2] at hv2
      rcases List.getElem_of_mem ha with ⟨idx, hidx, rfl⟩
      apply hK.2.2.1 ⟨idx, hidx⟩
      intro v hv
      have hall : ∀ k : Fin 3, x k ∈ (Q.atoms[idx]).vars := fun k => by
        fin_cases k <;> assumption
      have hev : x (e.symm ⟨v, hv⟩) = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
      rw [← hev]; exact hall (e.symm ⟨v, hv⟩)
    edge01 := hedge 0 1 (by decide)
    edge12 := hedge 1 2 (by decide)
    edge20 := hedge 2 0 (by decide)
    unique_val := fun ν _ => ⟨ν (x 0), ν (x 1), ν (x 2), fun v => by
      cases hg : grp v with
      | none => trivial
      | some i => rw [hgrp_inv v i hg]; fin_cases i <;> rfl⟩
  }

/-- Builds a `TriangleGadget` from a chordless cycle of length `l ≥ 4` in the primal graph. -/
noncomputable def triangleGadgetOfCycle {R C : Type*} {arity : R → ℕ} [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc)
    {l : ℕ} (hl : 4 ≤ l) (c : Fin l → Var)
    (hc : IsInducedCycleOn (primalGraph fun i : Fin Q.atoms.length => (Q.atoms[i]).vars)
      (bagVerts fun i : Fin Q.atoms.length => (Q.atoms[i]).vars) l hl c) :
    TriangleGadget Q := by
  classical
  let grp : Var → Option (Fin 3) := fun v =>
    if h : ∃ k : Fin l, c k = v then
      let k := Classical.choose h
      if k.val = 0 then some 0 else if k.val = 1 then some 1 else some 2
    else none
  have hgrp_c : ∀ k : Fin l, grp (c k) =
      if k.val = 0 then some 0 else if k.val = 1 then some 1 else some 2 := fun k => by
    have hex : ∃ j : Fin l, c j = c k := ⟨k, rfl⟩
    simp only [grp, hex, ↓reduceDIte]
    have hch : Classical.choose hex = k := hc.2.1 (Classical.choose_spec hex)
    rw [hch]
  have hgrp_inv : ∀ v i, grp v = some i →
      ∃ k : Fin l, c k = v ∧
        ((i = 0 ∧ k.val = 0) ∨ (i = 1 ∧ k.val = 1) ∨ (i = 2 ∧ 2 ≤ k.val)) := by
    intro v i hg
    simp only [grp] at hg
    split_ifs at hg with hex h0 h1
    · cases hg; exact ⟨Classical.choose hex, Classical.choose_spec hex, Or.inl ⟨rfl, h0⟩⟩
    · cases hg; exact ⟨Classical.choose hex, Classical.choose_spec hex, Or.inr (Or.inl ⟨rfl, h1⟩)⟩
    · cases hg; exact ⟨Classical.choose hex, Classical.choose_spec hex, Or.inr (Or.inr ⟨rfl,
      by omega⟩)⟩
  have hcyc_adj : ∀ k : Fin l,
      (primalGraph fun i : Fin Q.atoms.length => (Q.atoms[i]).vars).Adj
        (c k) (c ⟨(k.val + 1) % l, Nat.mod_lt _ (by omega)⟩) := fun k =>
    (hc.2.2 k ⟨(k.val + 1) % l, Nat.mod_lt _ (by omega)⟩).mpr (Or.inl rfl)
  exact {
    grp := grp
    no_all_three := fun a ha => by
      by_contra h; push Not at h
      rcases h with ⟨⟨v0, hv0, hg0⟩, ⟨v1, hv1, hg1⟩, ⟨v2, hv2, hg2⟩⟩
      rcases hgrp_inv v0 0 hg0 with ⟨k0, rfl, h0 | ⟨h, _⟩ | ⟨h, _⟩⟩
      · rcases hgrp_inv v1 1 hg1 with ⟨k1, rfl, ⟨h, _⟩ | h1 | ⟨h, _⟩⟩
        · cases h
        · rcases hgrp_inv v2 2 hg2 with ⟨k2, rfl, ⟨h, _⟩ | ⟨h, _⟩ | h2⟩
          · cases h
          · cases h
          · rcases List.getElem_of_mem ha with ⟨idx, hidx, rfl⟩
            have hadj02 : (primalGraph fun i : Fin Q.atoms.length => (Q.atoms[i]).vars).Adj
                (c k0) (c k2) :=
              ⟨fun heq => by have := hc.2.1 heq; omega, ⟨idx, hidx⟩, hv0, hv2⟩
            have hadj12 : (primalGraph fun i : Fin Q.atoms.length => (Q.atoms[i]).vars).Adj
                (c k1) (c k2) :=
              ⟨fun heq => by have := hc.2.1 heq; omega, ⟨idx, hidx⟩, hv1, hv2⟩
            have h02 := (hc.2.2 k0 k2).mp hadj02
            have h12 := (hc.2.2 k1 k2).mp hadj12
            have hk0 : k0.val = 0 := h0.2
            have hk1 : k1.val = 1 := h1.2
            have hk2 : 2 ≤ k2.val := h2.2
            have hk2_lt := k2.isLt
            rcases h02 with h | h
            · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h; omega
            · have hk2_last : k2.val = l - 1 := by
                by_contra hne; rw [Nat.mod_eq_of_lt (by omega)] at h; omega
              rcases h12 with h' | h'
              · rw [hk1, Nat.mod_eq_of_lt (by omega)] at h'; omega
              · rw [hk2_last, show l - 1 + 1 = l by omega, Nat.mod_self] at h'; omega
        · cases h
      · cases h
      · cases h
    edge01 := by
      rcases (hcyc_adj ⟨0, by omega⟩).2 with ⟨idx, h0, h1⟩
      exact ⟨Q.atoms[idx], List.getElem_mem _, _, h0, _, h1,
        by rw [hgrp_c]; simp,
        by rw [hgrp_c]; simp [Nat.mod_eq_of_lt (show 1 < l by omega)]⟩
    edge12 := by
      rcases (hcyc_adj ⟨1, by omega⟩).2 with ⟨idx, h1, h2⟩
      exact ⟨Q.atoms[idx], List.getElem_mem _, _, h1, _, h2,
        by rw [hgrp_c]; simp,
        by rw [hgrp_c]; simp [Nat.mod_eq_of_lt (show 2 < l by omega)]⟩
    edge20 := by
      rcases (hcyc_adj ⟨l - 1, by omega⟩).2 with ⟨idx, h2, h0⟩
      refine ⟨Q.atoms[idx], List.getElem_mem _, _, h2, _, h0, ?_, ?_⟩
      · rw [hgrp_c]; simp [show l - 1 ≠ 0 by omega, show l - 1 ≠ 1 by omega]
      · rw [hgrp_c]; simp [show (l - 1 + 1) % l = 0 by
          rw [show l - 1 + 1 = l by omega, Nat.mod_self]]
    unique_val := fun ν heq => by
      have hchain : ∀ m (hm : m < l), 2 ≤ m → ν (c ⟨m, hm⟩) = ν (c ⟨2, by omega⟩) := by
        intro m
        induction m with
        | zero => intro _ h; omega
        | succ m ih =>
          intro hm h2m
          by_cases hm2 : m + 1 = 2
          · have hfin : (⟨m + 1, hm⟩ : Fin l) = ⟨2, by omega⟩ := Fin.ext hm2
            rw [hfin]
          · have hm_ge : 2 ≤ m := by omega
            rcases (hcyc_adj ⟨m, by omega⟩).2 with ⟨idx, hm1, hm2'⟩
            have hmod : (m + 1) % l = m + 1 := Nat.mod_eq_of_lt hm
            have hm2'' : c ⟨m + 1, hm⟩ ∈ (Q.atoms[idx]).vars := by
              convert hm2' using 2; exact Fin.ext hmod.symm
            have hg1 : grp (c ⟨m, by omega⟩) = some 2 := by
              rw [hgrp_c]
              have h0 : ¬ ((⟨m, by omega⟩ : Fin l).val = 0) := by dsimp only; omega
              have h1 : ¬ ((⟨m, by omega⟩ : Fin l).val = 1) := by dsimp only; omega
              simp only [h0, h1, ↓reduceIte]
            have hg2 : grp (c ⟨m + 1, hm⟩) = some 2 := by
              rw [hgrp_c]
              have h0 : ¬ ((⟨m + 1, hm⟩ : Fin l).val = 0) := by dsimp only; omega
              have h1 : ¬ ((⟨m + 1, hm⟩ : Fin l).val = 1) := by dsimp only; omega
              simp only [h0, h1, ↓reduceIte]
            exact (heq Q.atoms[idx] (List.getElem_mem _) _ hm2'' _ hm1
              (hg2.trans hg1.symm) (by rw [hg2]; simp)).trans (ih (by omega) hm_ge)
      refine ⟨ν (c ⟨0, by omega⟩), ν (c ⟨1, by omega⟩), ν (c ⟨2, by omega⟩), fun v => ?_⟩
      cases hg : grp v with
      | none => trivial
      | some i =>
        rcases hgrp_inv v i hg with ⟨k, rfl, ⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩⟩
        · have hk : k = ⟨0, by omega⟩ := Fin.ext h0; rw [hk]
        · have hk : k = ⟨1, by omega⟩ := Fin.ext h1; rw [hk]
        · exact hchain k.val k.isLt h2
  }


private def triMkPairTup {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} {Q : CQ arity C Voc} (G : TriangleGadget Q)
    {ar : ℕ} (args : Fin ar → Var) (g1 g2 : Fin 3) (p : ℕ+ × ℕ+) (j : Fin ar) : ℕ+ :=
  if G.grp (args j) = some g1 then p.1
  else if G.grp (args j) = some g2 then p.2 else 1

private def triMkSingleTup {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} {Q : CQ arity C Voc} (G : TriangleGadget Q)
    {ar : ℕ} (args : Fin ar → Var) (g1 : Fin 3) (u : ℕ+) (j : Fin ar) : ℕ+ :=
  if G.grp (args j) = some g1 then u else 1

private noncomputable def triRelSet {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : CQ arity C Voc) (G : TriangleGadget Q) (dg : DigraphInst) :
    ∀ r, r ∈ Voc.rels → Finset (Fin (arity r) → ℕ+) := by
  classical
  exact fun r _ =>
    match relAtomOf Q r with
    | none => ∅
    | some args =>
      let outV : Finset ℕ+ := dg.edges.image Prod.fst
      let has0 := decide (∃ j, G.grp (args j) = some 0)
      let has1 := decide (∃ j, G.grp (args j) = some 1)
      let has2 := decide (∃ j, G.grp (args j) = some 2)
      if has0 && has1 then dg.edges.image (triMkPairTup G args 0 1)
      else if has1 && has2 then dg.edges.image (triMkPairTup G args 1 2)
      else if has2 && has0 then dg.edges.image (triMkPairTup G args 2 0)
      else if has0 then outV.image (triMkSingleTup G args 0)
      else if has1 then outV.image (triMkSingleTup G args 1)
      else if has2 then outV.image (triMkSingleTup G args 2)
      else {fun _ => 1}

private theorem triDb_size_le {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : CQ arity C Voc) (G : TriangleGadget Q) (dg : DigraphInst) :
    (mkBoolDb (triRelSet Q G dg)).size ≤
      (Voc.rels.attach.sum fun s => arity s.val + 1) * (dg.edges.card + 1) + Voc.consts.card := by
  classical
  refine mkBoolDb_size_le (triRelSet Q G dg) (dg.edges.card + 1) fun r hr => ?_
  dsimp only [triRelSet]
  cases relAtomOf Q r with
  | none => simp
  | some args =>
    dsimp only
    have hout : (dg.edges.image Prod.fst).card ≤ dg.edges.card := Finset.card_image_le
    cases decide (∃ j, G.grp (args j) = some 0) <;>
      cases decide (∃ j, G.grp (args j) = some 1) <;>
      cases decide (∃ j, G.grp (args j) = some 2) <;>
      first
      | (simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte];
         exact le_trans Finset.card_image_le (by omega))
      | (simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
           Finset.card_singleton]; omega)

private theorem triangleReduction_sem {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : CQ arity C Voc) (hno : Q.HasNoIneq) (hsjf : Q.IsSelfJoinFree)
    (G : TriangleGadget Q) (dg : DigraphInst) :
    (∃ p, p ∈ Q.ansEnum (mkBoolDb (triRelSet Q G dg))) ↔ dg.hasTriangle := by
  classical
  let outV : Finset ℕ+ := dg.edges.image Prod.fst
  let relSet := triRelSet Q G dg
  let db := mkBoolDb relSet
  constructor
  · rintro ⟨⟨d, v⟩, hp⟩
    rcases (cq_ansEnum_iff_exists_val Q hno db d v).mp hp with ⟨_, ν, _, hall⟩
    have hsame_grp : ∀ a ∈ Q.atoms, ∀ x ∈ a.vars, ∀ y ∈ a.vars,
        G.grp x = G.grp y → G.grp x ≠ none → ν x = ν y := by
      intro a ha x hx y hy hxy hne
      cases a with
      | le _ _ => exact absurd (hno _ ha) (by simp [CQAtom.isRel_eq])
      | rel r args =>
        have hr : r ∈ Voc.rels := Q.atoms_overVoc _ ha
        have h1 := hall r args hr ha
        have hmem : (fun j => ν (args j)) ∈ relSet r hr := by
          rw [mkBoolDb_relVal] at h1; split_ifs at h1 with hm
          · exact hm
          · exact absurd h1 zero_ne_one
        have hrat : relAtomOf Q r = some args := (relAtomOf_eq_some_iff Q hsjf r args).mpr ha
        rcases Finset.mem_image.mp hx with ⟨ix, _, hix⟩
        rcases Finset.mem_image.mp hy with ⟨iy, _, hiy⟩
        rw [← hix] at hxy hne ⊢
        rw [← hiy] at hxy ⊢
        simp only [relSet, triRelSet, hrat] at hmem
        split_ifs at hmem
        · rcases Finset.mem_image.mp hmem with ⟨p, _, hp⟩
          have hx' := congrFun hp ix; have hy' := congrFun hp iy
          dsimp only [triMkPairTup] at hx' hy'; rw [← hx', ← hy', hxy]
        · rcases Finset.mem_image.mp hmem with ⟨p, _, hp⟩
          have hx' := congrFun hp ix; have hy' := congrFun hp iy
          dsimp only [triMkPairTup] at hx' hy'; rw [← hx', ← hy', hxy]
        · rcases Finset.mem_image.mp hmem with ⟨p, _, hp⟩
          have hx' := congrFun hp ix; have hy' := congrFun hp iy
          dsimp only [triMkPairTup] at hx' hy'; rw [← hx', ← hy', hxy]
        · rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
          have hx' := congrFun hu ix; have hy' := congrFun hu iy
          dsimp only [triMkSingleTup] at hx' hy'; rw [← hx', ← hy', hxy]
        · rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
          have hx' := congrFun hu ix; have hy' := congrFun hu iy
          dsimp only [triMkSingleTup] at hx' hy'; rw [← hx', ← hy', hxy]
        · rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
          have hx' := congrFun hu ix; have hy' := congrFun hu iy
          dsimp only [triMkSingleTup] at hx' hy'; rw [← hx', ← hy', hxy]
        · rw [Finset.mem_singleton] at hmem
          rw [congrFun hmem ix, congrFun hmem iy]
    rcases G.unique_val ν hsame_grp with ⟨u, v', w, hval⟩
    have hexEdge : ∀ (g1 g2 : Fin 3) (x1 x2 : ℕ+),
        ((g1 = 0 ∧ g2 = 1 ∧ x1 = u ∧ x2 = v') ∨
         (g1 = 1 ∧ g2 = 2 ∧ x1 = v' ∧ x2 = w) ∨
         (g1 = 2 ∧ g2 = 0 ∧ x1 = w ∧ x2 = u)) →
        (∃ a ∈ Q.atoms, ∃ v1 ∈ a.vars, ∃ v2 ∈ a.vars,
          G.grp v1 = some g1 ∧ G.grp v2 = some g2) → (x1, x2) ∈ dg.edges := by
      rintro g1 g2 x1 x2 hcases ⟨a, ha, v1, hv1, v2, hv2, hg1, hg2⟩
      cases a with
      | le _ _ => exact absurd (hno _ ha) (by simp [CQAtom.isRel_eq])
      | rel r args =>
        have hr : r ∈ Voc.rels := Q.atoms_overVoc _ ha
        have h1 := hall r args hr ha
        have hmem : (fun j => ν (args j)) ∈ relSet r hr := by
          rw [mkBoolDb_relVal] at h1; split_ifs at h1 with hm
          · exact hm
          · exact absurd h1 zero_ne_one
        have hrat : relAtomOf Q r = some args := (relAtomOf_eq_some_iff Q hsjf r args).mpr ha
        rcases Finset.mem_image.mp hv1 with ⟨i1, _, hi1⟩
        rcases Finset.mem_image.mp hv2 with ⟨i2, _, hi2⟩
        have hno3 := G.no_all_three _ ha
        have hg1' : G.grp (args i1) = some g1 := hi1.symm ▸ hg1
        have hg2' : G.grp (args i2) = some g2 := hi2.symm ▸ hg2
        rcases hcases with ⟨rfl, rfl, hx1, hx2⟩ | ⟨rfl, rfl, hx1, hx2⟩ | ⟨rfl, rfl, hx1, hx2⟩
        · have h01 : (decide (∃ j, G.grp (args j) = some 0) &&
              decide (∃ j, G.grp (args j) = some 1)) = true := by
            simp [show ∃ j, G.grp (args j) = some 0 from ⟨i1, hg1'⟩,
              show ∃ j, G.grp (args j) = some 1 from ⟨i2, hg2'⟩]
          simp only [relSet, triRelSet, hrat, h01, ↓reduceIte] at hmem
          rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
          have hp1 := congrFun hpeq i1; have hp2 := congrFun hpeq i2
          simp only [triMkPairTup, hg1', hg2', ↓reduceIte,
            show some (1 : Fin 3) ≠ some 0 by decide] at hp1 hp2
          have hv1' : ν (args i1) = u := by have := hval (args i1); rwa [hg1'] at this
          have hv2' : ν (args i2) = v' := by have := hval (args i2); rwa [hg2'] at this
          rw [hx1, hx2]
          exact (Prod.ext (hp1.trans hv1') (hp2.trans hv2') : p = (u, v')) ▸ hp
        · have hno0 : ¬ ∃ j, G.grp (args j) = some 0 := by
            rintro ⟨j0, hj0⟩
            rcases hno3 with h | h | h
            · exact h ⟨args j0, Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, rfl⟩, hj0⟩
            · exact h ⟨v1, hv1, hg1⟩
            · exact h ⟨v2, hv2, hg2⟩
          have h01 : (decide (∃ j, G.grp (args j) = some 0) &&
              decide (∃ j, G.grp (args j) = some 1)) = false := by simp [hno0]
          have h12 : (decide (∃ j, G.grp (args j) = some 1) &&
              decide (∃ j, G.grp (args j) = some 2)) = true := by
            simp [show ∃ j, G.grp (args j) = some 1 from ⟨i1, hg1'⟩,
              show ∃ j, G.grp (args j) = some 2 from ⟨i2, hg2'⟩]
          simp only [relSet, triRelSet, hrat, h01, h12, Bool.false_eq_true, ↓reduceIte] at hmem
          rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
          have hp1 := congrFun hpeq i1; have hp2 := congrFun hpeq i2
          simp only [triMkPairTup, hg1', hg2', ↓reduceIte,
            show some (2 : Fin 3) ≠ some 1 by decide] at hp1 hp2
          have hv1' : ν (args i1) = v' := by have := hval (args i1); rwa [hg1'] at this
          have hv2' : ν (args i2) = w := by have := hval (args i2); rwa [hg2'] at this
          rw [hx1, hx2]
          exact (Prod.ext (hp1.trans hv1') (hp2.trans hv2') : p = (v', w)) ▸ hp
        · have hno1 : ¬ ∃ j, G.grp (args j) = some 1 := by
            rintro ⟨j1, hj1⟩
            rcases hno3 with h | h | h
            · exact h ⟨v2, hv2, hg2⟩
            · exact h ⟨args j1, Finset.mem_image.mpr ⟨j1, Finset.mem_univ _, rfl⟩, hj1⟩
            · exact h ⟨v1, hv1, hg1⟩
          have h01 : (decide (∃ j, G.grp (args j) = some 0) &&
              decide (∃ j, G.grp (args j) = some 1)) = false := by simp [hno1]
          have h12 : (decide (∃ j, G.grp (args j) = some 1) &&
              decide (∃ j, G.grp (args j) = some 2)) = false := by simp [hno1]
          have h20' : (decide (∃ j, G.grp (args j) = some 2) &&
              decide (∃ j, G.grp (args j) = some 0)) = true := by
            simp [show ∃ j, G.grp (args j) = some 2 from ⟨i1, hg1'⟩,
              show ∃ j, G.grp (args j) = some 0 from ⟨i2, hg2'⟩]
          simp only [relSet, triRelSet, hrat, h01, h12, h20',
            Bool.false_eq_true, ↓reduceIte] at hmem
          rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
          have hp1 := congrFun hpeq i1; have hp2 := congrFun hpeq i2
          simp only [triMkPairTup, hg1', hg2', ↓reduceIte,
            show some (0 : Fin 3) ≠ some 2 by decide] at hp1 hp2
          have hv1' : ν (args i1) = w := by have := hval (args i1); rwa [hg1'] at this
          have hv2' : ν (args i2) = u := by have := hval (args i2); rwa [hg2'] at this
          rw [hx1, hx2]
          exact (Prod.ext (hp1.trans hv1') (hp2.trans hv2') : p = (w, u)) ▸ hp
    exact ⟨u, v', w,
      hexEdge 0 1 u v' (Or.inl ⟨rfl, rfl, rfl, rfl⟩) G.edge01,
      hexEdge 1 2 v' w (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) G.edge12,
      hexEdge 2 0 w u (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) G.edge20⟩
  · rintro ⟨a, b, c, hab, hbc, hca⟩
    let ν : Var → ℕ+ := fun x =>
      match G.grp x with | some 0 => a | some 1 => b | some 2 => c | none => 1
    refine ⟨(fun i => ν (Q.headVars i), 1),
      (cq_ansEnum_iff_exists_val Q hno db _ 1).mpr ⟨rfl, ν, fun _ => rfl, ?_⟩⟩
    intro r args hr ha
    have hrat : relAtomOf Q r = some args := (relAtomOf_eq_some_iff Q hsjf r args).mpr ha
    rw [mkBoolDb_relVal]
    suffices (fun j => ν (args j)) ∈ relSet r hr by simp [this]
    have ha_out : a ∈ outV := Finset.mem_image.mpr ⟨(a, b), hab, rfl⟩
    have hb_out : b ∈ outV := Finset.mem_image.mpr ⟨(b, c), hbc, rfl⟩
    have hc_out : c ∈ outV := Finset.mem_image.mpr ⟨(c, a), hca, rfl⟩
    have hno3 := G.no_all_three _ ha
    simp only [relSet, triRelSet, hrat]
    split_ifs with h01 h12 h20' h0 h1 h2
    · refine Finset.mem_image.mpr ⟨(a, b), hab, funext fun j => ?_⟩
      dsimp only [triMkPairTup, ν]
      cases hj : G.grp (args j) with
      | none => rfl
      | some g =>
        fin_cases g
        · rfl
        · rfl
        · exfalso; rcases Bool.and_eq_true _ _ |>.mp h01 with ⟨h0', h1'⟩
          rcases of_decide_eq_true h0' with ⟨j0, hj0⟩
          rcases of_decide_eq_true h1' with ⟨j1, hj1⟩
          rcases hno3 with h | h | h
          · exact h ⟨args j0, Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, rfl⟩, hj0⟩
          · exact h ⟨args j1, Finset.mem_image.mpr ⟨j1, Finset.mem_univ _, rfl⟩, hj1⟩
          · exact h ⟨args j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hj⟩
    · refine Finset.mem_image.mpr ⟨(b, c), hbc, funext fun j => ?_⟩
      dsimp only [triMkPairTup, ν]
      cases hj : G.grp (args j) with
      | none => rfl
      | some g =>
        fin_cases g
        · exfalso; rcases Bool.and_eq_true _ _ |>.mp h12 with ⟨h1', h2'⟩
          rcases of_decide_eq_true h1' with ⟨j1, hj1⟩
          rcases of_decide_eq_true h2' with ⟨j2, hj2⟩
          rcases hno3 with h | h | h
          · exact h ⟨args j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hj⟩
          · exact h ⟨args j1, Finset.mem_image.mpr ⟨j1, Finset.mem_univ _, rfl⟩, hj1⟩
          · exact h ⟨args j2, Finset.mem_image.mpr ⟨j2, Finset.mem_univ _, rfl⟩, hj2⟩
        · rfl
        · rfl
    · refine Finset.mem_image.mpr ⟨(c, a), hca, funext fun j => ?_⟩
      dsimp only [triMkPairTup, ν]
      cases hj : G.grp (args j) with
      | none => rfl
      | some g =>
        fin_cases g
        · rfl
        · exfalso; rcases Bool.and_eq_true _ _ |>.mp h20' with ⟨h2', h0'⟩
          rcases of_decide_eq_true h2' with ⟨j2, hj2⟩
          rcases of_decide_eq_true h0' with ⟨j0, hj0⟩
          rcases hno3 with h | h | h
          · exact h ⟨args j0, Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, rfl⟩, hj0⟩
          · exact h ⟨args j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hj⟩
          · exact h ⟨args j2, Finset.mem_image.mpr ⟨j2, Finset.mem_univ _, rfl⟩, hj2⟩
        · rfl
    · refine Finset.mem_image.mpr ⟨a, ha_out, funext fun j => ?_⟩
      dsimp only [triMkSingleTup, ν]
      cases hj : G.grp (args j) with
      | none => rfl
      | some g =>
        fin_cases g
        · rfl
        · exfalso; exact h01 (by simp [h0, show ∃ j, G.grp (args j) = some 1 from ⟨j, hj⟩])
        · exfalso; exact h20' (by simp [h0, show ∃ j, G.grp (args j) = some 2 from ⟨j, hj⟩])
    · refine Finset.mem_image.mpr ⟨b, hb_out, funext fun j => ?_⟩
      dsimp only [triMkSingleTup, ν]
      cases hj : G.grp (args j) with
      | none => rfl
      | some g =>
        fin_cases g
        · exfalso; exact h01 (by simp [h1, show ∃ j, G.grp (args j) = some 0 from ⟨j, hj⟩])
        · rfl
        · exfalso; exact h12 (by simp [h1, show ∃ j, G.grp (args j) = some 2 from ⟨j, hj⟩])
    · refine Finset.mem_image.mpr ⟨c, hc_out, funext fun j => ?_⟩
      dsimp only [triMkSingleTup, ν]
      cases hj : G.grp (args j) with
      | none => rfl
      | some g =>
        fin_cases g
        · exfalso; exact h20' (by simp [h2, show ∃ j, G.grp (args j) = some 0 from ⟨j, hj⟩])
        · exfalso; exact h12 (by simp [h2, show ∃ j, G.grp (args j) = some 1 from ⟨j, hj⟩])
        · rfl
    · rw [Finset.mem_singleton]; funext j; dsimp only [ν]
      cases hj : G.grp (args j) with
      | none => rfl
      | some g =>
        fin_cases g
        · exact absurd (by simp [show ∃ j, G.grp (args j) = some 0 from ⟨j, hj⟩]) h0
        · exact absurd (by simp [show ∃ j, G.grp (args j) = some 1 from ⟨j, hj⟩]) h1
        · exact absurd (by simp [show ∃ j, G.grp (args j) = some 2 from ⟨j, hj⟩]) h2

private def triSlotOfAtom {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} {Q : CQ arity C Voc} (G : TriangleGadget Q)
    {ar : ℕ} (args : Fin ar → Var) (g1 : Fin 3) (og2 : Option (Fin 3)) (j : Fin ar) : Option ℕ :=
  if G.grp (args j) = some g1 then some 0
  else match og2 with
    | some g2 => if G.grp (args j) = some g2 then some 1 else none
    | none => none

private noncomputable def triRelStep {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (L : VocLayout Voc) (Q : CQ arity C Voc) (G : TriangleGadget Q)
    (shiftB : ℕ) (ri : Fin L.rels.length) : URAMStmt := by
  classical
  exact
    let r := L.rels[ri]
    match relAtomOf Q r with
    | none => .skip
    | some args =>
      let has0 := decide (∃ j, G.grp (args j) = some 0)
      let has1 := decide (∃ j, G.grp (args j) = some 1)
      let has2 := decide (∃ j, G.grp (args j) = some 2)
      if has0 && has1 then
        projectBankProg 2 0 3 2 (2 + shiftB) ri.val ((10 + ri.val) + shiftB) (arity r) true
          (triSlotOfAtom G args 0 (some 1))
      else if has1 && has2 then
        projectBankProg 2 0 3 2 (2 + shiftB) ri.val ((10 + ri.val) + shiftB) (arity r) true
          (triSlotOfAtom G args 1 (some 2))
      else if has2 && has0 then
        projectBankProg 2 0 3 2 (2 + shiftB) ri.val ((10 + ri.val) + shiftB) (arity r) true
          (triSlotOfAtom G args 2 (some 0))
      else if has0 then
        projectBankProg 12 1 15 1 (2 + shiftB) ri.val ((10 + ri.val) + shiftB) (arity r) true
          (triSlotOfAtom G args 0 none)
      else if has1 then
        projectBankProg 12 1 15 1 (2 + shiftB) ri.val ((10 + ri.val) + shiftB) (arity r) true
          (triSlotOfAtom G args 1 none)
      else if has2 then
        projectBankProg 12 1 15 1 (2 + shiftB) ri.val ((10 + ri.val) + shiftB) (arity r) true
          (triSlotOfAtom G args 2 none)
      else
        fillSingletonOnesProg (2 + shiftB) ri.val ((10 + ri.val) + shiftB) (arity r)

private theorem triRelStep_valid {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (L : VocLayout Voc) (Q : CQ arity C Voc) (G : TriangleGadget Q)
    (shiftB : ℕ) (ri : Fin L.rels.length) : (triRelStep L Q G shiftB ri).Valid opsB := by
  classical
  dsimp only [triRelStep]; cases relAtomOf Q L.rels[ri] with
  | none => trivial
  | some _ =>
    dsimp only
    split_ifs <;> first | exact projectBankProg_valid .. | exact fillSingletonOnesProg_valid ..

private theorem triRelStep_maxN {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (L : VocLayout Voc) (Q : CQ arity C Voc) (G : TriangleGadget Q)
    (shiftB : ℕ) (ri : Fin L.rels.length) : (triRelStep L Q G shiftB ri).maxDstNReg ≤ 20 := by
  classical
  dsimp only [triRelStep]; cases relAtomOf Q L.rels[ri] with
  | none => rw [URAMStmt.maxDstNReg_skip]; omega
  | some _ =>
    dsimp only
    split_ifs <;> first
      | exact le_trans (projectBankProg_maxDstNReg ..) (by omega)
      | exact le_trans (fillSingletonOnesProg_maxDstNReg ..) (by omega)

private theorem triRelStep_maxK {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (L : VocLayout Voc) (Q : CQ arity C Voc) (G : TriangleGadget Q)
    (shiftB : ℕ) (ri : Fin L.rels.length) : (triRelStep L Q G shiftB ri).maxDstKReg ≤ 20 := by
  classical
  dsimp only [triRelStep]; cases relAtomOf Q L.rels[ri] with
  | none => rw [URAMStmt.maxDstKReg_skip]; omega
  | some _ =>
    dsimp only
    split_ifs <;> first
      | exact le_trans (projectBankProg_maxDstKReg ..) (by omega)
      | exact le_trans (fillSingletonOnesProg_maxDstKReg ..) (by omega)

private def triSrcOk (lE : List (ℕ+ × ℕ+)) (outsV : List (Fin 1 → ℕ+))
    (τ : URAMState BoolSemiring) : Prop :=
  τ.nMem 2 0 = lE.length ∧
  (∀ t : Fin lE.length, τ.nMem 3 (t.val * 2) = lE[t].1.val ∧
    τ.nMem 3 (t.val * 2 + 1) = lE[t].2.val) ∧
  τ.nMem 12 1 = outsV.length ∧
  (∀ t : Fin outsV.length, τ.nMem 15 (t.val * 1 + 0) = (outsV[t] 0).val)

private theorem triRelStep_exec {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (L : VocLayout Voc) (Q : CQ arity C Voc) (G : TriangleGadget Q)
    (dg : DigraphInst) (maxAr : ℕ) (har_le : ∀ ri : Fin L.rels.length, arity L.rels[ri] ≤ maxAr)
    (lE : List (ℕ+ × ℕ+)) (hlE_nd : lE.Nodup) (hlE_mem : ∀ p, p ∈ lE ↔ p ∈ dg.edges)
    (outsV : List (Fin 1 → ℕ+)) (houtV_nd : outsV.Nodup)
    (houtV_iff : ∀ u : ℕ+, (fun _ : Fin 1 => u) ∈ outsV ↔ u ∈ dg.edges.image Prod.fst)
    (ri : Fin L.rels.length) (τ : URAMState BoolSemiring)
    (hsrc : triSrcOk lE outsV τ) (_ : True) (hcnt_ri : τ.nMem (2 + 20) ri.val = 0)
    (hhi : ∀ b ≥ 10 + L.rels.length, ∀ a, τ.nMem (b + 20) a = 0 ∧ τ.kMem (b + 20) a = 0)
    (hc : ∀ ci : Fin L.consts.length, τ.nMem (1 + 20) ci.val = 1) :
    ∃ τ₁ t₁, URAMExec opsB (triRelStep L Q G 20 ri) τ τ₁ t₁ ∧
      t₁ ≤ (6 * maxAr + 24) * (dg.edges.card + 1) ∧
      triSrcOk lE outsV τ₁ ∧ (∀ ri' : Fin L.rels.length, ri' ≠ ri → True → True) ∧
      (∀ b ≥ 10 + L.rels.length, ∀ a, τ₁.nMem (b + 20) a = 0 ∧ τ₁.kMem (b + 20) a = 0) ∧
      (∀ ci : Fin L.consts.length, τ₁.nMem (1 + 20) ci.val = 1) ∧
      (∀ ri' : Fin L.rels.length, ri' ≠ ri →
        τ₁.nMem (2 + 20) ri'.val = τ.nMem (2 + 20) ri'.val ∧
        τ₁.nMem ((10 + ri'.val) + 20) = τ.nMem ((10 + ri'.val) + 20) ∧
        τ₁.kMem ((10 + ri'.val) + 20) = τ.kMem ((10 + ri'.val) + 20)) ∧
      (let r := L.rels[ri]
       let hr := (L.rels_mem r).mp (List.getElem_mem _)
       ∃ ts : List (Fin (arity r) → ℕ+), ts.Nodup ∧
         (∀ d, d ∈ ts ↔ (mkBoolDb (triRelSet Q G dg)).relVal r hr d ≠ 0) ∧
         τ₁.nMem (2 + 20) ri.val = ts.length ∧
         ∀ t : Fin ts.length,
           τ₁.kMem ((10 + ri.val) + 20) t.val = (mkBoolDb (triRelSet Q G dg)).relVal r hr ts[t] ∧
           ∀ j : Fin (arity r),
             τ₁.nMem ((10 + ri.val) + 20) (t.val * arity r + j.val) = (ts[t] j).val) := by
  classical
  rcases hsrc with ⟨h20, h3, h121, h15⟩
  let outV : Finset ℕ+ := dg.edges.image Prod.fst
  have houtV_card : outV.card ≤ dg.edges.card := Finset.card_image_le
  let relSet := triRelSet Q G dg
  let db := mkBoolDb relSet
  let r := L.rels[ri]
  have hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem _)
  have har_ri : arity r ≤ maxAr := har_le ri
  have hmkPair_inj : ∀ (args : Fin (arity r) → Var) (g1 g2 : Fin 3), g1 ≠ g2 →
      (∃ j, G.grp (args j) = some g1) → (∃ j, G.grp (args j) = some g2) →
      Function.Injective (triMkPairTup G args g1 g2) := by
    rintro args g1 g2 hne ⟨j1, hj1⟩ ⟨j2, hj2⟩ ⟨a1, b1⟩ ⟨a2, b2⟩ heq
    have h1 := congrFun heq j1; have h2 := congrFun heq j2
    simp only [triMkPairTup, hj1, ↓reduceIte] at h1
    simp only [triMkPairTup, hj2,
      show some g2 ≠ some g1 from fun h => hne (Option.some.inj h).symm, ↓reduceIte] at h2
    exact Prod.ext h1 h2
  have hmkSingle_inj : ∀ (args : Fin (arity r) → Var) (g1 : Fin 3),
      (∃ j, G.grp (args j) = some g1) → Function.Injective (triMkSingleTup G args g1) := by
    rintro args g1 ⟨j1, hj1⟩ u1 u2 heq
    have h1 := congrFun heq j1; simpa [triMkSingleTup, hj1] using h1
  have doPair : ∀ (args : Fin (arity r) → Var) (g1 g2 : Fin 3), g1 ≠ g2 →
      (∃ j, G.grp (args j) = some g1) → (∃ j, G.grp (args j) = some g2) →
      relSet r hr = dg.edges.image (triMkPairTup G args g1 g2) →
      ∃ τ₁ t₁, URAMExec opsB (projectBankProg 2 0 3 2 (2 + 20) ri.val
          ((10 + ri.val) + 20) (arity r) true (triSlotOfAtom G args g1 (some g2))) τ τ₁ t₁ ∧
        t₁ ≤ (6 * maxAr + 24) * (dg.edges.card + 1) ∧ triSrcOk lE outsV τ₁ ∧
        (∀ ri' : Fin L.rels.length, ri' ≠ ri → True → True) ∧
        (∀ b ≥ 10 + L.rels.length, ∀ a, τ₁.nMem (b + 20) a = 0 ∧ τ₁.kMem (b + 20) a = 0) ∧
        (∀ ci : Fin L.consts.length, τ₁.nMem (1 + 20) ci.val = 1) ∧
        (∀ ri' : Fin L.rels.length, ri' ≠ ri →
          τ₁.nMem (2 + 20) ri'.val = τ.nMem (2 + 20) ri'.val ∧
          τ₁.nMem ((10 + ri'.val) + 20) = τ.nMem ((10 + ri'.val) + 20) ∧
          τ₁.kMem ((10 + ri'.val) + 20) = τ.kMem ((10 + ri'.val) + 20)) ∧
        ∃ ts : List (Fin (arity r) → ℕ+), ts.Nodup ∧ (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧
          τ₁.nMem (2 + 20) ri.val = ts.length ∧
          ∀ t : Fin ts.length, τ₁.kMem ((10 + ri.val) + 20) t.val = db.relVal r hr ts[t] ∧
            ∀ j : Fin (arity r),
              τ₁.nMem ((10 + ri.val) + 20) (t.val * arity r + j.val) = (ts[t] j).val := by
    intro args g1 g2 hne hg1 hg2 hrs
    rcases projectPair_relStep 2 0 3 20 ri.val (by omega) (by omega) lE hlE_nd dg.edges hlE_mem
        (triMkPairTup G args g1 g2) (hmkPair_inj args g1 g2 hne hg1 hg2)
        (triSlotOfAtom G args g1 (some g2))
        (fun p j => by dsimp only [triSlotOfAtom, triMkPairTup]; split_ifs <;> rfl)
        (fun j off h => by dsimp only [triSlotOfAtom] at h; split_ifs at h <;> cases h <;> simp)
        τ h20 h3 with ⟨τ₁, t₁, hex₁, ht₁, hnb₁, hkb₁, hco₁, ts, hnd_t, hmem_t, hlen_t, htups_t⟩
    refine ⟨τ₁, t₁, hex₁, by
        have h1 := Nat.mul_le_mul_right (dg.edges.card + 1)
          (show 6 * arity r + 12 ≤ 6 * maxAr + 12 by omega)
        have h2 : (6 * maxAr + 24) * (dg.edges.card + 1) =
            (6 * maxAr + 12) * (dg.edges.card + 1) + 12 * (dg.edges.card + 1) := by
          rw [show 6 * maxAr + 24 = (6 * maxAr + 12) + 12 by omega, Nat.add_mul]
        omega,
      ⟨by rw [hnb₁ 2 (by omega) (by omega), h20],
       fun t => by rw [hnb₁ 3 (by omega) (by omega)]; exact h3 t,
       by rw [hnb₁ 12 (by omega) (by omega), h121],
       fun t => by rw [hnb₁ 15 (by omega) (by omega)]; exact h15 t⟩,
      fun _ _ _ => trivial,
      fun b hb a => ⟨by rw [hnb₁ _ (by omega) (by omega)]; exact (hhi b hb a).1,
        by rw [hkb₁ _ (by omega)]; exact (hhi b hb a).2⟩,
      fun ci => by rw [hnb₁ _ (by omega) (by omega)]; exact hc ci,
      fun ri' hne' => ⟨hco₁ ri'.val (fun h => hne' (Fin.ext h)),
        hnb₁ _ (by omega) (by intro h; exact hne' (Fin.ext (by omega))),
        hkb₁ _ (by intro h; exact hne' (Fin.ext (by omega)))⟩,
      ts, hnd_t, fun d => by rw [hmem_t, ← hrs]; simp [db, mkBoolDb_relVal], hlen_t,
      fun t => ⟨by rw [(htups_t t).1]
                   have hm : ts[t] ∈ relSet r hr := by
                     rw [hrs]; exact (hmem_t ts[t]).mp (List.getElem_mem _)
                   rw [show db.relVal r hr ts[t] = if ts[t] ∈ relSet r hr then 1 else 0 from
                     mkBoolDb_relVal relSet hr ts[t]]
                   exact (ite_eq_left_iff.mpr fun h => absurd hm h).symm,
                (htups_t t).2⟩⟩
  have doSingle : ∀ (args : Fin (arity r) → Var) (g1 : Fin 3),
      (∃ j, G.grp (args j) = some g1) →
      relSet r hr = outV.image (triMkSingleTup G args g1) →
      ∃ τ₁ t₁, URAMExec opsB (projectBankProg 12 1 15 1 (2 + 20) ri.val
          ((10 + ri.val) + 20) (arity r) true (triSlotOfAtom G args g1 none)) τ τ₁ t₁ ∧
        t₁ ≤ (6 * maxAr + 24) * (dg.edges.card + 1) ∧ triSrcOk lE outsV τ₁ ∧
        (∀ ri' : Fin L.rels.length, ri' ≠ ri → True → True) ∧
        (∀ b ≥ 10 + L.rels.length, ∀ a, τ₁.nMem (b + 20) a = 0 ∧ τ₁.kMem (b + 20) a = 0) ∧
        (∀ ci : Fin L.consts.length, τ₁.nMem (1 + 20) ci.val = 1) ∧
        (∀ ri' : Fin L.rels.length, ri' ≠ ri →
          τ₁.nMem (2 + 20) ri'.val = τ.nMem (2 + 20) ri'.val ∧
          τ₁.nMem ((10 + ri'.val) + 20) = τ.nMem ((10 + ri'.val) + 20) ∧
          τ₁.kMem ((10 + ri'.val) + 20) = τ.kMem ((10 + ri'.val) + 20)) ∧
        ∃ ts : List (Fin (arity r) → ℕ+), ts.Nodup ∧ (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧
          τ₁.nMem (2 + 20) ri.val = ts.length ∧
          ∀ t : Fin ts.length, τ₁.kMem ((10 + ri.val) + 20) t.val = db.relVal r hr ts[t] ∧
            ∀ j : Fin (arity r),
              τ₁.nMem ((10 + ri.val) + 20) (t.val * arity r + j.val) = (ts[t] j).val := by
    intro args g1 hg1 hrs
    rcases projectSingle_relStep 12 1 15 20 ri.val (by omega) (by omega) outsV houtV_nd outV
        houtV_iff (triMkSingleTup G args g1) (hmkSingle_inj args g1 hg1)
        (triSlotOfAtom G args g1 none)
        (fun u j => by dsimp only [triSlotOfAtom, triMkSingleTup]; split_ifs <;> rfl)
        (fun j off h => by dsimp only [triSlotOfAtom] at h; split_ifs at h; cases h; rfl)
        τ h121 h15 with ⟨τ₁, t₁, hex₁, ht₁, hnb₁, hkb₁, hco₁, ts, hnd_t, hmem_t, hlen_t, htups_t⟩
    refine ⟨τ₁, t₁, hex₁, by
        have h1 := Nat.mul_le_mul_right (dg.edges.card + 1)
          (show 6 * arity r + 12 ≤ 6 * maxAr + 12 by omega)
        have h2 := Nat.mul_le_mul_left (6 * arity r + 12)
          (show outV.card + 1 ≤ dg.edges.card + 1 by omega)
        have h3 : (6 * maxAr + 24) * (dg.edges.card + 1) =
            (6 * maxAr + 12) * (dg.edges.card + 1) + 12 * (dg.edges.card + 1) := by
          rw [show 6 * maxAr + 24 = (6 * maxAr + 12) + 12 by omega, Nat.add_mul]
        omega,
      ⟨by rw [hnb₁ 2 (by omega) (by omega), h20],
       fun t => by rw [hnb₁ 3 (by omega) (by omega)]; exact h3 t,
       by rw [hnb₁ 12 (by omega) (by omega), h121],
       fun t => by rw [hnb₁ 15 (by omega) (by omega)]; exact h15 t⟩,
      fun _ _ _ => trivial,
      fun b hb a => ⟨by rw [hnb₁ _ (by omega) (by omega)]; exact (hhi b hb a).1,
        by rw [hkb₁ _ (by omega)]; exact (hhi b hb a).2⟩,
      fun ci => by rw [hnb₁ _ (by omega) (by omega)]; exact hc ci,
      fun ri' hne' => ⟨hco₁ ri'.val (fun h => hne' (Fin.ext h)),
        hnb₁ _ (by omega) (by intro h; exact hne' (Fin.ext (by omega))),
        hkb₁ _ (by intro h; exact hne' (Fin.ext (by omega)))⟩,
      ts, hnd_t, fun d => by rw [hmem_t, ← hrs]; simp [db, mkBoolDb_relVal], hlen_t,
      fun t => ⟨by rw [(htups_t t).1]
                   have hm : ts[t] ∈ relSet r hr := by
                     rw [hrs]; exact (hmem_t ts[t]).mp (List.getElem_mem _)
                   rw [show db.relVal r hr ts[t] = if ts[t] ∈ relSet r hr then 1 else 0 from
                     mkBoolDb_relVal relSet hr ts[t]]
                   exact (ite_eq_left_iff.mpr fun h => absurd hm h).symm,
                (htups_t t).2⟩⟩
  dsimp only [triRelStep]
  cases hrat : relAtomOf Q L.rels[ri] with
  | none =>
    refine ⟨τ, 0, .skip τ, Nat.zero_le _, ⟨h20, h3, h121, h15⟩, fun _ _ _ => trivial,
      hhi, hc, fun _ _ => ⟨rfl, rfl, rfl⟩, [], List.nodup_nil, fun d => ?_, hcnt_ri,
      fun t => nomatch t⟩
    have hre : relSet r hr = ∅ := by dsimp only [relSet, triRelSet, r]; rw [hrat]
    simp only [List.not_mem_nil, false_iff, ne_eq, not_not]
    change (mkBoolDb relSet).relVal r hr d = 0
    rw [mkBoolDb_relVal, hre]; rfl
  | some args =>
    dsimp only
    cases h0 : decide (∃ j, G.grp (args j) = some 0) <;>
      cases h1 : decide (∃ j, G.grp (args j) = some 1) <;>
      cases h2 : decide (∃ j, G.grp (args j) = some 2)
    · have hrs : relSet r hr = {fun _ => 1} := by
        dsimp only [relSet, triRelSet, r]; rw [hrat]; dsimp only; rw [h0, h1, h2]; rfl
      rcases fillSingletonOnesProg_exec (2 + 20) ri.val ((10 + ri.val) + 20)
          (arity r) (by omega) τ with
        ⟨τ₁, t₁, hex₁, ht₁, _, _, hnb₁, hkb₁, hco₁, hc₁, hk₁, hdst₁⟩
      refine ⟨τ₁, t₁, hex₁, by nlinarith,
        ⟨by rw [hnb₁ 2 (by omega) (by omega), h20],
         fun t => by rw [hnb₁ 3 (by omega) (by omega)]; exact h3 t,
         by rw [hnb₁ 12 (by omega) (by omega), h121],
         fun t => by rw [hnb₁ 15 (by omega) (by omega)]; exact h15 t⟩,
        fun _ _ _ => trivial,
        fun b hb a => ⟨by rw [hnb₁ _ (by omega) (by omega)]; exact (hhi b hb a).1,
          by rw [hkb₁ _ (by omega)]; exact (hhi b hb a).2⟩,
        fun ci => by rw [hnb₁ _ (by omega) (by omega)]; exact hc ci,
        fun ri' hne' => ⟨hco₁ ri'.val (fun h => hne' (Fin.ext h)),
          hnb₁ _ (by omega) (by intro h; exact hne' (Fin.ext (by omega))),
          hkb₁ _ (by intro h; exact hne' (Fin.ext (by omega)))⟩,
        [fun _ => 1], List.nodup_singleton _,
        fun d => by
          rw [mkBoolDb_relVal]
          change d ∈ [fun _ => 1] ↔ (if d ∈ relSet r hr then (1 : BoolSemiring) else 0) ≠ 0
          rw [hrs]; simp; rfl,
        hc₁, fun t => ?_⟩
      have ht0 : t = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp t.isLt)
      subst ht0
      refine ⟨by
          rw [hk₁, mkBoolDb_relVal]
          change (1 : BoolSemiring) = if (fun _ => 1) ∈ relSet r hr then 1 else 0
          rw [hrs]; simp,
        fun j => by simpa using hdst₁ j.val j.isLt⟩
    · exact doSingle args 2 (of_decide_eq_true h2)
        (by dsimp only [relSet, triRelSet, r]; rw [hrat]; dsimp only; rw [h0, h1, h2]; rfl)
    · exact doSingle args 1 (of_decide_eq_true h1)
        (by dsimp only [relSet, triRelSet, r]; rw [hrat]; dsimp only; rw [h0, h1, h2]; rfl)
    · exact doPair args 1 2 (by decide) (of_decide_eq_true h1) (of_decide_eq_true h2)
        (by dsimp only [relSet, triRelSet, r]; rw [hrat]; dsimp only; rw [h0, h1, h2]; rfl)
    · exact doSingle args 0 (of_decide_eq_true h0)
        (by dsimp only [relSet, triRelSet, r]; rw [hrat]; dsimp only; rw [h0, h1, h2]; rfl)
    · exact doPair args 2 0 (by decide) (of_decide_eq_true h2) (of_decide_eq_true h0)
        (by dsimp only [relSet, triRelSet, r]; rw [hrat]; dsimp only; rw [h0, h1, h2]; rfl)
    · exact doPair args 0 1 (by decide) (of_decide_eq_true h0) (of_decide_eq_true h1)
        (by dsimp only [relSet, triRelSet, r]; rw [hrat]; dsimp only; rw [h0, h1]; rfl)
    · exact doPair args 0 1 (by decide) (of_decide_eq_true h0) (of_decide_eq_true h1)
        (by dsimp only [relSet, triRelSet, r]; rw [hrat]; dsimp only; rw [h0, h1]; rfl)

/-- Unified triangle reduction: if a self-join-free inequality-free CQ `Q` has a `TriangleGadget`
and `CQEvalInCDOLIN opsB L Q`, then `TriangleDetectionConjecture` fails. -/
theorem triangleReduction {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (L : VocLayout Voc) (Q : CQ arity C Voc)
    (hno : Q.HasNoIneq) (hsjf : Q.IsSelfJoinFree) (G : TriangleGadget Q)
    (hQ : CQEvalInCDOLIN opsB L Q) : ¬ TriangleDetectionConjecture := by
  classical
  rcases hQ with ⟨A, C_p, C_d, hA⟩
  let shiftR : ℕ := 20
  let shiftB : ℕ := 20
  let relStep := triRelStep L Q G shiftB
  let buildProg : URAMStmt := URAMStmt.seqList [
    projectBankProg 2 0 3 2 12 0 14 1 false (fun _ => some 0),
    dedupTuplesProg 1 12 0 14 12 1 15 16,
    fillConstOnesProg (1 + shiftB) L.consts.length,
    URAMStmt.seqList ((List.finRange L.rels.length).map relStep)
  ]
  let fullProg : URAMStmt := .seq buildProg (.seq (A.preproc.shift shiftR shiftB)
    (enumFirstProg A shiftR shiftB 0))
  have hfull_valid : fullProg.Valid opsB :=
    ⟨URAMStmt.seqList_valid opsB fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact projectBankProg_valid ..
      · exact dedupTuplesProg_valid opsB ..
      · exact fillConstOnesProg_valid ..
      · exact URAMStmt.seqList_valid opsB fun t ht => by
          rcases List.mem_map.mp ht with ⟨ri, _, rfl⟩; exact triRelStep_valid L Q G shiftB ri,
      URAMStmt.shift_valid shiftR shiftB A.preproc_valid, enumFirstProg_valid A ..⟩
  let maxAr := L.rels.foldl (fun acc r => max acc (arity r)) 0
  have har_le : ∀ ri : Fin L.rels.length, arity L.rels[ri] ≤ maxAr :=
    fun ri => (maxAr_bound arity L.rels 0).2 L.rels[ri] (List.getElem_mem _)
  let C_step := 6 * maxAr + 24
  let szMult := ∑ s ∈ Voc.rels.attach, (arity s.1 + 1)
  let C_tot := 120 + 4 * L.consts.length + L.rels.length * C_step +
    C_p * (szMult + Voc.consts.card + 2) + 2 * C_d + 10
  intro hconj; apply hconj
  refine ⟨fullProg, C_tot, 0, hfull_valid, fun dg σ_in hEnc => ?_⟩
  rcases hEnc with ⟨hnr0, hkr0, hhi0, lE, hlE_nd, hlE_mem, hlE_len, hlE_tups⟩
  have hlE_card : lE.length = dg.edges.card := by
    rw [← List.toFinset_card_of_nodup hlE_nd]; congr 1; ext e
    rw [List.mem_toFinset]; exact hlE_mem e
  let outV : Finset ℕ+ := dg.edges.image Prod.fst
  let relSet := triRelSet Q G dg
  let db : Database BoolSemiring Voc := mkBoolDb relSet
  -- Precompute `outV` into bank 15 (count in `12[1]`) and constants in `1 + shiftB`
  rcases projectBankProg_exec 2 0 3 2 12 0 14 1 false (fun _ => some 0)
      (by omega) (by omega) (by omega) σ_in with
    ⟨σ1, t1, hex1, ht1, hrg1, hkr1, hnb1, _, hkm1, _, hcnt1, _, hdst1⟩
  have hkm1' : σ1.kMem = σ_in.kMem := hkm1 rfl
  let rawV : List (Fin 1 → ℕ+) := lE.map fun p _ => p.1
  have hcnt1' : σ1.nMem 12 0 = rawV.length := by rw [hcnt1, hlE_len]; simp [rawV]
  have htups1 : ∀ (t : Fin rawV.length) (j : Fin 1),
      σ1.nMem 14 (t.val * 1 + j.val) = (rawV[t] j).val := fun t j => by
    have ht_lt : t.val < lE.length := by simpa [rawV] using t.isLt
    have h1 := hdst1 t.val (by rw [hlE_len]; exact ht_lt) j
    simpa [rawV, hlE_tups ⟨t.val, ht_lt⟩] using h1
  rcases dedupTuplesProg_exec opsB (by omega : 0 < 1) 12 0 14 12 1 15 16
      (by omega) (by omega) (by omega) (fun _ _ => by omega) (fun _ _ => by omega)
      (fun _ _ => by omega) rawV σ1 hcnt1' htups1 (fun j hj a => by
        rw [hnb1 (16 + j) (by omega) (by omega)]; exact (hhi0 (16 + j) (by omega) a).1) with
    ⟨σ2, t2, outsV, hex2, ht2, hkm2, hkr2, hnb2, houtV_nd, houtV_mem, hcnt2, houtV_tups⟩
  rcases fillConstOnesProg_exec (1 + shiftB) L.consts.length σ2 with
    ⟨σ3, t3, hex3, ht3, hkm3, hkr3, hrg3, hnb3, hconst3⟩
  have hsrc3 : triSrcOk lE outsV σ3 :=
    ⟨by rw [hnb3 2 (by omega), hnb2 2 (by omega) (by omega) (fun _ _ => by omega),
        hnb1 2 (by omega) (by omega), hlE_len],
     fun t => by rw [hnb3 3 (by omega), hnb2 3 (by omega) (by omega) (fun _ _ => by omega),
        hnb1 3 (by omega) (by omega)]; exact hlE_tups t,
     by rw [hnb3 12 (by omega), hcnt2],
     fun t => by rw [hnb3 15 (by omega)]; exact houtV_tups t 0⟩
  have hcnt3 : ∀ ri : Fin L.rels.length, σ3.nMem (2 + shiftB) ri.val = 0 := fun ri => by
    rw [hnb3 _ (by omega), hnb2 _ (by omega) (by omega) (fun _ _ => by omega),
      hnb1 _ (by omega) (by omega)]; exact (hhi0 _ (by omega) ri.val).1
  have hhi3 : ∀ b ≥ 10 + L.rels.length, ∀ a,
      σ3.nMem (b + shiftB) a = 0 ∧ σ3.kMem (b + shiftB) a = 0 := fun b hb a =>
    ⟨by rw [hnb3 _ (by omega), hnb2 _ (by omega) (by omega) (fun _ _ => by omega),
        hnb1 _ (by omega) (by omega)]; exact (hhi0 _ (by omega) a).1,
     by rw [hkm3, hkm2, hkm1']; exact (hhi0 _ (by omega) a).2⟩
  have hnr3 : ∀ r ≥ shiftR, σ3.nReg r = 0 := fun r hr => by
    rw [hrg3 r (by omega), hex2.nReg_ge_eq r (le_trans (dedupTuplesProg_maxDstNReg ..) (by omega)),
      hrg1 r (by omega), hnr0 r]
  have hkr3 : ∀ r ≥ shiftR, σ3.kReg r = 0 := fun r hr => by
    rw [hkr3, hkr2, hkr1 r (by omega), hkr0 r]
  have houtV_iff : ∀ u : ℕ+, (fun _ : Fin 1 => u) ∈ outsV ↔ u ∈ outV := fun u => by
    rw [houtV_mem]; simp only [rawV, List.mem_map, outV, Finset.mem_image]
    exact ⟨fun ⟨p, hp, hfun⟩ => ⟨p, (hlE_mem p).mp hp, congrFun hfun 0⟩,
      fun ⟨p, hp, hpeq⟩ => ⟨p, (hlE_mem p).mpr hp, funext fun _ => hpeq⟩⟩
  rcases runRelBuilders L shiftR shiftB C_step dg.edges.card relStep db (fun _ _ => rfl)
      (triSrcOk lE outsV) (fun _ _ => True)
      (triRelStep_exec L Q G dg maxAr har_le lE hlE_nd hlE_mem outsV houtV_nd houtV_iff)
      (triRelStep_maxN L Q G shiftB) (triRelStep_maxK L Q G shiftB)
      σ3 hsrc3 (fun _ => trivial) hcnt3 hhi3 (fun ci => hconst3 ci.val ci.isLt) hnr3 hkr3 with
    ⟨σ4, t4, hex4, ht4, hEnc_db⟩
  have hbuild : URAMExec opsB buildProg σ_in σ4 (t1 + (t2 + (t3 + t4))) :=
    .seq hex1 (.seq hex2 (.seq hex3 hex4))
  -- Run shifted `A.preproc` and `enumFirstProg`
  rcases hA db (σ4.shiftedView shiftR shiftB) hEnc_db with
    ⟨σ₀, t_p, outs, hex_p, ht_p, htr, _, houts_mem⟩
  have hsh_p := hex_p.shift_from shiftR shiftB
  let σ5 := σ4.spliceShift shiftR shiftB σ₀
  have hview5 : σ5.shiftedView shiftR shiftB = σ₀ := by
    ext r
    · simp [σ5, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
    · simp [σ5, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
    · simp [σ5, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
    · simp [σ5, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
  rcases enumFirstProg_exec A shiftR shiftB 0 (C_d * (1 + 1)) (by omega)
      (hview5.symm ▸ htr) with ⟨σ6, t_e, hex_e, ht_e, hans_iff⟩
  -- Semantic equivalence: `outs ≠ [] ↔ dg.hasTriangle`
  have hsem : outs ≠ [] ↔ dg.hasTriangle := by
    have hne_iff : outs ≠ [] ↔ ∃ p, p ∈ Q.ansEnum db := by
      constructor
      · intro hne
        cases h : outs with
        | nil => exact absurd h hne
        | cons p _ => exact ⟨p, (houts_mem p).mp (h ▸ List.mem_cons_self)⟩
      · rintro ⟨p, hp⟩ hnil
        have := (houts_mem p).mpr hp; rw [hnil] at this; exact List.not_mem_nil this
    exact hne_iff.trans (triangleReduction_sem Q hno hsjf G dg)
  -- Bound `db.size` and total steps
  have hdb_sz : db.size ≤ szMult * (dg.edges.card + 1) + Voc.consts.card :=
    triDb_size_le Q G dg
  refine ⟨σ6, (t1 + (t2 + (t3 + t4))) + (t_p + t_e),
    .seq hbuild (.seq hsh_p hex_e), ?_, hans_iff.trans hsem⟩
  have h1' : t1 ≤ 18 * (dg.edges.card + 1) + 10 := by
    rw [hlE_len, hlE_card] at ht1; exact ht1
  have h2' : t2 ≤ 60 * (dg.edges.card + 1) := by
    have : rawV.length = dg.edges.card := by simp [rawV, hlE_card]
    rw [this] at ht2; exact ht2
  have hsz_le : db.size + 1 ≤ (szMult + Voc.consts.card + 2) * (dg.edges.card + 1) := by
    have hmul : (szMult + Voc.consts.card + 2) * (dg.edges.card + 1) =
        szMult * (dg.edges.card + 1) + Voc.consts.card * (dg.edges.card + 1) +
        2 * (dg.edges.card + 1) := by simp only [Nat.add_mul]
    have hvc : Voc.consts.card ≤ Voc.consts.card * (dg.edges.card + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have htp_le : t_p ≤ C_p * (szMult + Voc.consts.card + 2) * (dg.edges.card + 1) := by
    calc t_p ≤ C_p * (db.size + 1) := ht_p
      _ ≤ C_p * ((szMult + Voc.consts.card + 2) * (dg.edges.card + 1)) :=
          Nat.mul_le_mul_left _ hsz_le
      _ = _ := (Nat.mul_assoc ..).symm
  dsimp only [C_tot]; nlinarith


end

end Papers.arxiv_2310_04118
