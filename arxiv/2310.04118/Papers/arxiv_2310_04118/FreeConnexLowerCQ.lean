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


public import Papers.arxiv_2310_04118.FreeConnexLowerTri
public import Papers.arxiv_2310_04118.FreeConnexLowerHyper

import Mathlib.Tactic.Linarith

/-!
# Free-Connex CQ Conditional Lower Bounds (Section 6.1 & Appendix B)

Proves the Free-Path → Sparse-BMM reduction and combines it with the Triangle and Hyperclique
reductions to establish:

- `theo_cqNotIneq_free_connex_cde_lower`: Every self-join-free inequality-free CQ in `CDoLin` over
  `BoolSemiring` is free-connex (assuming `SparseBMMConjecture`, `TriangleDetectionConjecture`, and
  `∀ k hk, HypercliqueConjecture k hk`).
- `thm_cq_semiring_lower_bound` / `theo_lower_bound_free_connex_body`: Extension to
  constant-disjoint CQs (with inequalities) over any nontrivial commutative semiring with
  zero-sum-free prime subsemiring.
-/

namespace Papers.arxiv_2310_04118

public section

local notation "opsB" => URAMOps.standard BoolSemiring

/-! ## 2. Free-Path Reduction (Acyclic Non-Free-Connex CQs → Sparse BMM) -/

private theorem mem_bodyVars_exists_atom {R C : Type*} {arity : R → ℕ}
    {as : List (CQAtom arity C)} {x : Var}
    (hx : x ∈ as.foldr (fun a s => a.vars ∪ s) ∅) : ∃ a ∈ as, x ∈ a.vars := by
  induction as with
  | nil => simp at hx
  | cons a rest ih =>
    simp only [List.foldr_cons, Finset.mem_union] at hx
    rcases hx with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · rcases ih h with ⟨b, hb, hxb⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, hxb⟩

private def fpGrp (w : List Var) (w0 wLast : Var) (v : Var) : Option (Fin 3) :=
  if v = w0 then some 0
  else if v = wLast then some 2
  else if v ∈ w then some 1
  else none

private def fpMkPair {ar : ℕ} (grp : Var → Option (Fin 3)) (args : Fin ar → Var)
    (g1 g2 : Fin 3) (p : ℕ+ × ℕ+) (j : Fin ar) : ℕ+ :=
  if grp (args j) = some g1 then p.1
  else if grp (args j) = some g2 then p.2 else 1

private def fpMkSingle {ar : ℕ} (grp : Var → Option (Fin 3)) (args : Fin ar → Var)
    (g : Fin 3) (u : ℕ+) (j : Fin ar) : ℕ+ :=
  if grp (args j) = some g then u else 1

private noncomputable def fpRelSet {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : CQ arity C Voc) (grp : Var → Option (Fin 3))
    (inst : SparseBMMInst) (r : R) (_ : r ∈ Voc.rels) : Finset (Fin (arity r) → ℕ+) :=
  match relAtomOf Q r with
  | none => ∅
  | some args =>
    if (decide (∃ j, grp (args j) = some 0) && decide (∃ j, grp (args j) = some 1)) then
      inst.A.image (fpMkPair grp args 0 1)
    else if (decide (∃ j, grp (args j) = some 1) && decide (∃ j, grp (args j) = some 2)) then
      inst.B.image (fpMkPair grp args 1 2)
    else if decide (∃ j, grp (args j) = some 0) then
      (inst.A.image Prod.fst).image (fpMkSingle grp args 0)
    else if decide (∃ j, grp (args j) = some 1) then
      (inst.A.image Prod.snd).image (fpMkSingle grp args 1)
    else if decide (∃ j, grp (args j) = some 2) then
      (inst.B.image Prod.snd).image (fpMkSingle grp args 2)
    else {fun _ => 1}

private theorem fpRelSet_card_le {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : CQ arity C Voc) (grp : Var → Option (Fin 3))
    (inst : SparseBMMInst) (r : R) (hr : r ∈ Voc.rels) :
    (fpRelSet Q grp inst r hr).card ≤ inst.A.card + inst.B.card + 1 := by
  classical
  unfold fpRelSet
  cases relAtomOf Q r with
  | none => simp
  | some args =>
    dsimp only
    split_ifs
    · exact le_trans Finset.card_image_le (by omega)
    · exact le_trans Finset.card_image_le (by omega)
    · exact le_trans Finset.card_image_le (le_trans Finset.card_image_le (by omega))
    · exact le_trans Finset.card_image_le (le_trans Finset.card_image_le (by omega))
    · exact le_trans Finset.card_image_le (le_trans Finset.card_image_le (by omega))
    · simp

private theorem freePathSem {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : CQ arity C Voc)
    (hno : Q.HasNoIneq) (hsjf : Q.IsSelfJoinFree)
    (w : List Var) (hlen : 3 ≤ w.length) (hnd_w : w.Nodup)
    (hw_ne : w[0]'(by omega) ≠ w[w.length - 1]'(by omega))
    (hnot_adj : ¬ (primalGraph fun i : Fin Q.atoms.length => (Q.atoms[i]).vars).Adj
      (w[0]'(by omega)) (w[w.length - 1]'(by omega)))
    (hint_bound : ∀ k (hk : k < w.length), 0 < k → k < w.length - 1 → w[k] ∉ Q.freeVars)
    (hadj_w : ∀ k (hk : k + 1 < w.length),
      (primalGraph fun i : Fin Q.atoms.length => (Q.atoms[i]).vars).Adj
        (w[k]'(by omega)) w[k + 1])
    (pos0 posLast : Fin (arity Q.head))
    (hpos0 : Q.headVars pos0 = w[0]'(by omega))
    (hposLast : Q.headVars posLast = w[w.length - 1]'(by omega))
    (inst : SparseBMMInst) :
    let w0 := w[0]'(by omega)
    let wLast := w[w.length - 1]'(by omega)
    let grp := fpGrp w w0 wLast
    let db := mkBoolDb (fpRelSet Q grp inst)
    (∀ (d : Fin (arity Q.head) → ℕ+) (v : BoolSemiring), (d, v) ∈ Q.ansEnum db →
      v = 1 ∧ (d pos0, d posLast) ∈ inst.prod ∧
      ∀ i : Fin (arity Q.head), d i = if Q.headVars i = w0 then d pos0
              else if Q.headVars i = wLast then d posLast else 1) ∧
    (∀ p ∈ inst.prod, ∃ q ∈ Q.ansEnum db, (q.1 pos0, q.1 posLast) = p) := by
  classical
  intro w0 wLast grp db
  have hgrp_w0 : grp w0 = some 0 := by simp [grp, fpGrp]
  have hgrp_wL : grp wLast = some 2 := by
    simp only [grp, fpGrp, show wLast ≠ w0 from hw_ne.symm, ↓reduceIte]
  have hgrp_int : ∀ k (hk : k < w.length), 0 < k → k < w.length - 1 → grp w[k] = some 1 := by
    intro k hk h0 hlt
    have hne0 : w[k] ≠ w0 := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd_w).mp h; omega
    have hneL : w[k] ≠ wLast := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd_w).mp h; omega
    simp [grp, fpGrp, hne0, hneL, List.getElem_mem hk]
  have hno02 : ∀ a ∈ Q.atoms, ¬ ((∃ v0 ∈ a.vars, grp v0 = some 0) ∧
      (∃ v2 ∈ a.vars, grp v2 = some 2)) := by
    rintro a ha ⟨⟨v0, hv0, hg0⟩, ⟨v2, hv2, hg2⟩⟩
    have hv0_eq : v0 = w0 := by
      simp only [grp, fpGrp] at hg0
      split_ifs at hg0 with h1 h2 h3
      · exact h1
      · cases hg0
      · cases hg0
    have hv2_eq : v2 = wLast := by
      simp only [grp, fpGrp] at hg2
      split_ifs at hg2 with h1 h2 h3
      · cases hg2
      · exact h2
      · cases hg2
    rcases List.getElem_of_mem ha with ⟨idx, hidx, rfl⟩
    exact hnot_adj ⟨hw_ne, ⟨idx, hidx⟩, by dsimp only [w0] at hv0_eq; rwa [← hv0_eq],
      by dsimp only [wLast] at hv2_eq; rwa [← hv2_eq]⟩
  constructor
  · intro d v hp
    rcases (cq_ansEnum_iff_exists_val Q hno db d v).mp hp with ⟨hv1, ν, hhead, hall⟩
    have hatom_eq : ∀ a ∈ Q.atoms,
        (∀ x ∈ a.vars, ∀ y ∈ a.vars, grp x = grp y → grp x ≠ none → ν x = ν y) ∧
        (∀ x ∈ a.vars, grp x = none → ν x = 1) := by
      intro a ha
      have hrel := hno a ha
      cases a with
      | le _ _ => simp [CQAtom.isRel_eq] at hrel
      | rel r args =>
        have hr : r ∈ Voc.rels := Q.atoms_overVoc _ ha
        have h1 := hall r args hr ha
        rw [mkBoolDb_relVal] at h1
        have hmem : (fun j => ν (args j)) ∈ fpRelSet Q grp inst r hr := by
          by_contra hm; simp [hm] at h1
        have hrat : relAtomOf Q r = some args := (relAtomOf_eq_some_iff Q hsjf r args).mpr ha
        simp only [fpRelSet, hrat] at hmem
        constructor
        · intro x hx y hy hgeq _
          rcases Finset.mem_image.mp hx with ⟨ix, _, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨iy, _, rfl⟩
          split_ifs at hmem with h01 h12 h0 h1 h2
          · rcases Finset.mem_image.mp hmem with ⟨p, _, hfeq⟩
            have hix := congrFun hfeq ix; have hiy := congrFun hfeq iy
            simp only [fpMkPair, hgeq] at hix hiy; exact hix.symm.trans hiy
          · rcases Finset.mem_image.mp hmem with ⟨p, _, hfeq⟩
            have hix := congrFun hfeq ix; have hiy := congrFun hfeq iy
            simp only [fpMkPair, hgeq] at hix hiy; exact hix.symm.trans hiy
          · rcases Finset.mem_image.mp hmem with ⟨u, _, hfeq⟩
            have hix := congrFun hfeq ix; have hiy := congrFun hfeq iy
            simp only [fpMkSingle, hgeq] at hix hiy; exact hix.symm.trans hiy
          · rcases Finset.mem_image.mp hmem with ⟨u, _, hfeq⟩
            have hix := congrFun hfeq ix; have hiy := congrFun hfeq iy
            simp only [fpMkSingle, hgeq] at hix hiy; exact hix.symm.trans hiy
          · rcases Finset.mem_image.mp hmem with ⟨u, _, hfeq⟩
            have hix := congrFun hfeq ix; have hiy := congrFun hfeq iy
            simp only [fpMkSingle, hgeq] at hix hiy; exact hix.symm.trans hiy
          · rw [Finset.mem_singleton] at hmem
            exact (congrFun hmem ix).trans (congrFun hmem iy).symm
        · intro x hx hgn
          rcases Finset.mem_image.mp hx with ⟨ix, _, rfl⟩
          split_ifs at hmem with h01 h12 h0 h1 h2
          · rcases Finset.mem_image.mp hmem with ⟨p, _, hfeq⟩
            have hix := congrFun hfeq ix; simpa [fpMkPair, hgn] using hix.symm
          · rcases Finset.mem_image.mp hmem with ⟨p, _, hfeq⟩
            have hix := congrFun hfeq ix; simpa [fpMkPair, hgn] using hix.symm
          · rcases Finset.mem_image.mp hmem with ⟨u, _, hfeq⟩
            have hix := congrFun hfeq ix; simpa [fpMkSingle, hgn] using hix.symm
          · rcases Finset.mem_image.mp hmem with ⟨u, _, hfeq⟩
            have hix := congrFun hfeq ix; simpa [fpMkSingle, hgn] using hix.symm
          · rcases Finset.mem_image.mp hmem with ⟨u, _, hfeq⟩
            have hix := congrFun hfeq ix; simpa [fpMkSingle, hgn] using hix.symm
          · rw [Finset.mem_singleton] at hmem
            exact congrFun hmem ix
    have hint_eq : ∀ k (hk : k < w.length), 1 ≤ k → k < w.length - 1 →
        ν w[k] = ν (w[1]'(by omega)) := by
      intro k
      induction k with
      | zero => intro _ h1 _; omega
      | succ k ih =>
        intro hk h1k hlt
        by_cases hk1 : k + 1 = 1
        · have hk0 : k = 0 := by omega
          subst hk0; rfl
        · have hk_ge : 1 ≤ k := by omega
          rcases (hadj_w k hk).2 with ⟨idx, hk_mem, hk1_mem⟩
          have hg1 := hgrp_int k (by omega) (by omega) (by omega)
          have hg2 := hgrp_int (k + 1) hk (by omega) hlt
          exact ((hatom_eq Q.atoms[idx] (List.getElem_mem _)).1 _ hk1_mem _ hk_mem
            (hg2.trans hg1.symm) (by rw [hg2]; simp)).trans (ih (by omega) hk_ge (by omega))
    have hA_mem : (ν w0, ν (w[1]'(by omega))) ∈ inst.A := by
      rcases (hadj_w 0 (by omega)).2 with ⟨idx, hv0, hv1⟩
      have ha : Q.atoms[idx] ∈ Q.atoms := List.getElem_mem _
      have hrel := hno _ ha
      cases hat : Q.atoms[idx] with
      | le _ _ => rw [hat] at hrel; simp [CQAtom.isRel_eq] at hrel
      | rel r args =>
        have ha' : CQAtom.rel r args ∈ Q.atoms := hat ▸ ha
        have hr : r ∈ Voc.rels := Q.atoms_overVoc _ ha'
        have h1 := hall r args hr ha'
        rw [mkBoolDb_relVal] at h1
        have hmem : (fun j => ν (args j)) ∈ fpRelSet Q grp inst r hr := by
          by_contra hm; simp [hm] at h1
        have hrat : relAtomOf Q r = some args := (relAtomOf_eq_some_iff Q hsjf r args).mpr ha'
        dsimp only at hv0 hv1; rw [hat, CQAtom.vars_eq] at hv0 hv1
        rcases Finset.mem_image.mp hv0 with ⟨i0, _, hi0⟩
        rcases Finset.mem_image.mp hv1 with ⟨i1, _, hi1⟩
        have hg0 : grp (args i0) = some 0 := hi0.symm ▸ hgrp_w0
        have hg1 : grp (args i1) = some 1 := hi1.symm ▸ hgrp_int 1 (by omega) (by omega) (by omega)
        have h01 : (decide (∃ j, grp (args j) = some 0) &&
            decide (∃ j, grp (args j) = some 1)) = true := by
          simp [show ∃ j, grp (args j) = some 0 from ⟨i0, hg0⟩,
            show ∃ j, grp (args j) = some 1 from ⟨i1, hg1⟩]
        simp only [fpRelSet, hrat, h01, ↓reduceIte] at hmem
        rcases Finset.mem_image.mp hmem with ⟨p, hp, hfeq⟩
        have hp0 := congrFun hfeq i0; have hp1 := congrFun hfeq i1
        simp only [fpMkPair, hg0, hg1, ↓reduceIte,
          show some (1 : Fin 3) ≠ some 0 by decide] at hp0 hp1
        have hpeq : p = (ν w0, ν (w[1]'(by omega))) :=
          Prod.ext (hp0.trans (congrArg ν hi0)) (hp1.trans (congrArg ν hi1))
        exact hpeq ▸ hp
    have hB_mem : (ν (w[1]'(by omega)), ν wLast) ∈ inst.B := by
      have hadjL := hadj_w (w.length - 2) (by omega)
      rcases hadjL.2 with ⟨idx, hv1, hv2⟩
      have ha : Q.atoms[idx] ∈ Q.atoms := List.getElem_mem _
      have hrel := hno _ ha
      cases hat : Q.atoms[idx] with
      | le _ _ => rw [hat] at hrel; simp [CQAtom.isRel_eq] at hrel
      | rel r args =>
        have ha' : CQAtom.rel r args ∈ Q.atoms := hat ▸ ha
        have hr : r ∈ Voc.rels := Q.atoms_overVoc _ ha'
        have h1 := hall r args hr ha'
        rw [mkBoolDb_relVal] at h1
        have hmem : (fun j => ν (args j)) ∈ fpRelSet Q grp inst r hr := by
          by_contra hm; simp [hm] at h1
        have hrat : relAtomOf Q r = some args := (relAtomOf_eq_some_iff Q hsjf r args).mpr ha'
        dsimp only at hv1 hv2; rw [hat, CQAtom.vars_eq] at hv1 hv2
        rcases Finset.mem_image.mp hv1 with ⟨i1, _, hi1⟩
        rcases Finset.mem_image.mp hv2 with ⟨i2, _, hi2⟩
        have hwL_idx : w[w.length - 2 + 1]'(by omega) = wLast := by
          dsimp only [wLast]; congr 1; omega
        have hi2' : args i2 = wLast := hi2.trans hwL_idx
        have hg1 : grp (args i1) = some 1 :=
          hi1.symm ▸ hgrp_int (w.length - 2) (by omega) (by omega) (by omega)
        have hg2 : grp (args i2) = some 2 := hi2'.symm ▸ hgrp_wL
        have hno0 : ¬ ∃ j, grp (args j) = some 0 := fun ⟨j0, hj0⟩ =>
          hno02 _ ha' ⟨⟨args j0, Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, rfl⟩, hj0⟩,
            ⟨args i2, Finset.mem_image.mpr ⟨i2, Finset.mem_univ _, rfl⟩, hg2⟩⟩
        have h01 : (decide (∃ j, grp (args j) = some 0) &&
            decide (∃ j, grp (args j) = some 1)) = false := by simp [hno0]
        have h12 : (decide (∃ j, grp (args j) = some 1) &&
            decide (∃ j, grp (args j) = some 2)) = true := by
          simp [show ∃ j, grp (args j) = some 1 from ⟨i1, hg1⟩,
            show ∃ j, grp (args j) = some 2 from ⟨i2, hg2⟩]
        simp only [fpRelSet, hrat, h01, h12, Bool.false_eq_true, ↓reduceIte] at hmem
        rcases Finset.mem_image.mp hmem with ⟨p, hp, hfeq⟩
        have hp1 := congrFun hfeq i1; have hp2 := congrFun hfeq i2
        simp only [fpMkPair, hg1, hg2, ↓reduceIte,
          show some (2 : Fin 3) ≠ some 1 by decide] at hp1 hp2
        have hy_eq : ν (w[w.length - 2]'(by omega)) = ν (w[1]'(by omega)) :=
          hint_eq (w.length - 2) (by omega) (by omega) (by omega)
        have hpeq : p = (ν (w[1]'(by omega)), ν wLast) :=
          Prod.ext (hp1.trans ((congrArg ν hi1).trans hy_eq)) (hp2.trans (congrArg ν hi2'))
        exact hpeq ▸ hp
    refine ⟨hv1, ?_, fun i => ?_⟩
    · rw [← hhead pos0, ← hhead posLast, hpos0, hposLast]
      exact Finset.mem_biUnion.mpr ⟨(ν w0, ν (w[1]'(by omega))), hA_mem,
        Finset.mem_image.mpr ⟨(ν (w[1]'(by omega)), ν wLast),
          Finset.mem_filter.mpr ⟨hB_mem, rfl⟩, rfl⟩⟩
    · rw [← hhead i, ← hhead pos0, ← hhead posLast, hpos0, hposLast]
      split_ifs with hi0 hiL
      · rw [hi0]
      · rw [hiL]
      · have hi_fv : Q.headVars i ∈ Q.freeVars := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        have hi_not_w : Q.headVars i ∉ w := fun hw_m => by
          rcases List.getElem_of_mem hw_m with ⟨k, hk, hwk⟩
          by_cases hk0 : k = 0
          · subst hk0; exact hi0 hwk.symm
          · by_cases hkL : k = w.length - 1
            · subst hkL; exact hiL hwk.symm
            · exact hint_bound k hk (by omega) (by omega) (hwk.symm ▸ hi_fv)
        have hgn : grp (Q.headVars i) = none := by simp [grp, fpGrp, hi0, hiL, hi_not_w]
        have hi_bv : Q.headVars i ∈ Q.bodyVars := by
          rw [CQ.freeVars_eq, Q.headVars_eq_free, Finset.mem_sdiff] at hi_fv; exact hi_fv.1
        rcases mem_bodyVars_exists_atom hi_bv with ⟨a, ha, hxa⟩
        exact (hatom_eq a ha).2 _ hxa hgn
  · intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨a, haA, hfa⟩
    rcases Finset.mem_image.mp hfa with ⟨b, hbF, rfl⟩
    rcases Finset.mem_filter.mp hbF with ⟨hbB, hab⟩
    let ν : Var → ℕ+ := fun x =>
      match grp x with | some 0 => a.1 | some 1 => a.2 | some 2 => b.2 | none => 1
    refine ⟨(fun i => ν (Q.headVars i), 1),
      (cq_ansEnum_iff_exists_val Q hno db _ 1).mpr ⟨rfl, ν, fun _ => rfl, ?_⟩, ?_⟩
    · intro r args hr ha
      have hrat : relAtomOf Q r = some args := (relAtomOf_eq_some_iff Q hsjf r args).mpr ha
      rw [mkBoolDb_relVal]
      suffices (fun j => ν (args j)) ∈ fpRelSet Q grp inst r hr by rw [ite_eq_left this]
      have ha1 : a.1 ∈ inst.A.image Prod.fst := Finset.mem_image.mpr ⟨a, haA, rfl⟩
      have ha2 : a.2 ∈ inst.A.image Prod.snd := Finset.mem_image.mpr ⟨a, haA, rfl⟩
      have hb2 : b.2 ∈ inst.B.image Prod.snd := Finset.mem_image.mpr ⟨b, hbB, rfl⟩
      simp only [fpRelSet, hrat]
      split_ifs with h01 h12 h0 h1 h2
      · refine Finset.mem_image.mpr ⟨a, haA, funext fun j => ?_⟩
        dsimp only [fpMkPair, ν]
        cases hj : grp (args j) with
        | none => rfl
        | some g =>
          fin_cases g
          · rfl
          · rfl
          · exfalso
            have ⟨h0', _⟩ := Bool.and_eq_true _ _ |>.mp h01
            rcases of_decide_eq_true h0' with ⟨j0, hj0⟩
            exact hno02 _ ha ⟨⟨args j0, Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, rfl⟩, hj0⟩,
              ⟨args j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hj⟩⟩
      · refine Finset.mem_image.mpr ⟨b, hbB, funext fun j => ?_⟩
        dsimp only [fpMkPair, ν]
        cases hj : grp (args j) with
        | none => rfl
        | some g =>
          fin_cases g
          · exfalso
            have ⟨_, h2'⟩ := Bool.and_eq_true _ _ |>.mp h12
            rcases of_decide_eq_true h2' with ⟨j2, hj2⟩
            exact hno02 _ ha ⟨⟨args j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hj⟩,
              ⟨args j2, Finset.mem_image.mpr ⟨j2, Finset.mem_univ _, rfl⟩, hj2⟩⟩
          · exact hab.symm
          · rfl
      · refine Finset.mem_image.mpr ⟨a.1, ha1, funext fun j => ?_⟩
        dsimp only [fpMkSingle, ν]
        cases hj : grp (args j) with
        | none => rfl
        | some g =>
          fin_cases g
          · rfl
          · exfalso; exact h01 (by simp [h0, show ∃ j, grp (args j) = some 1 from ⟨j, hj⟩])
          · exfalso
            rcases of_decide_eq_true h0 with ⟨j0, hj0⟩
            exact hno02 _ ha ⟨⟨args j0, Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, rfl⟩, hj0⟩,
              ⟨args j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hj⟩⟩
      · refine Finset.mem_image.mpr ⟨a.2, ha2, funext fun j => ?_⟩
        dsimp only [fpMkSingle, ν]
        cases hj : grp (args j) with
        | none => rfl
        | some g =>
          fin_cases g
          · exfalso; exact h01 (by simp [h1, show ∃ j, grp (args j) = some 0 from ⟨j, hj⟩])
          · rfl
          · exfalso; exact h12 (by simp [h1, show ∃ j, grp (args j) = some 2 from ⟨j, hj⟩])
      · refine Finset.mem_image.mpr ⟨b.2, hb2, funext fun j => ?_⟩
        dsimp only [fpMkSingle, ν]
        cases hj : grp (args j) with
        | none => rfl
        | some g =>
          fin_cases g
          · exfalso
            rcases of_decide_eq_true h2 with ⟨j2, hj2⟩
            exact hno02 _ ha ⟨⟨args j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hj⟩,
              ⟨args j2, Finset.mem_image.mpr ⟨j2, Finset.mem_univ _, rfl⟩, hj2⟩⟩
          · exfalso; exact h12 (by simp [h2, show ∃ j, grp (args j) = some 1 from ⟨j, hj⟩])
          · rfl
      · rw [Finset.mem_singleton]; funext j; dsimp only [ν]
        cases hj : grp (args j) with
        | none => rfl
        | some g =>
          fin_cases g
          · exact absurd (by simp [show ∃ j, grp (args j) = some 0 from ⟨j, hj⟩]) h0
          · exact absurd (by simp [show ∃ j, grp (args j) = some 1 from ⟨j, hj⟩]) h1
          · exact absurd (by simp [show ∃ j, grp (args j) = some 2 from ⟨j, hj⟩]) h2
    · exact Prod.ext
        (by dsimp only [ν]; rw [hpos0]; change (match grp w0 with | _ => _) = _; rw [hgrp_w0])
        (by dsimp only [ν]; rw [hposLast]; change (match grp wLast with | _ => _) = _; rw [hgrp_wL])

private theorem colDedup_exec (srcCntB srcCntA srcB rawCntB rawB outCntB outB trieB : ℕ)
    (col : ℕ) (hcol : col = 0 ∨ col = 1)
    (lP : List (ℕ+ × ℕ+)) (hnd : lP.Nodup)
    (Pset : Finset (ℕ+ × ℕ+)) (hP_mem : ∀ p, p ∈ lP ↔ p ∈ Pset)
    (hne_rs : rawB ≠ srcB) (hne_cs : rawCntB ≠ srcB) (hne_rc : rawCntB ≠ rawB)
    (hne_oc_r : outCntB ≠ rawB) (hne_oc_o : outCntB ≠ outB) (hne_o_r : outB ≠ rawB)
    (hne_tr : trieB ≠ rawB) (hne_to : trieB ≠ outB) (hne_toc : trieB ≠ outCntB)
    (hne_trc : trieB ≠ rawCntB)
    (τ : URAMState BoolSemiring)
    (hcnt : τ.nMem srcCntB srcCntA = lP.length)
    (htups : ∀ t : Fin lP.length, τ.nMem srcB (t.val * 2) = lP[t].1.val ∧
      τ.nMem srcB (t.val * 2 + 1) = lP[t].2.val)
    (htz : ∀ a, τ.nMem trieB a = 0) :
    ∃ (τ' : URAMState BoolSemiring) (t : ℕ) (lV : List (Fin 1 → ℕ+)),
      URAMExec opsB (.seq (projectBankProg srcCntB srcCntA srcB 2 rawCntB 0 rawB 1 false
        (fun _ => some col)) (dedupTuplesProg 1 rawCntB 0 rawB outCntB 0 outB trieB)) τ τ' t ∧
      t ≤ 80 * (Pset.card + 1) + 10 ∧
      τ'.kMem = τ.kMem ∧
      (∀ r ≥ 12, τ'.nReg r = τ.nReg r) ∧
      (∀ r ≥ 1, τ'.kReg r = τ.kReg r) ∧
      (∀ b, b ≠ rawCntB → b ≠ rawB → b ≠ outCntB → b ≠ outB → b ≠ trieB →
        τ'.nMem b = τ.nMem b) ∧
      lV.Nodup ∧
      (∀ u : ℕ+, (fun _ : Fin 1 => u) ∈ lV ↔
        u ∈ Pset.image (fun p => if col = 0 then p.1 else p.2)) ∧
      τ'.nMem outCntB 0 = lV.length ∧
      ∀ idx : Fin lV.length, τ'.nMem outB (idx.val * 1 + 0) = (lV[idx] 0).val := by
  have hlP_card : lP.length = Pset.card := by
    rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext p
    rw [List.mem_toFinset]; exact hP_mem p
  rcases projectBankProg_exec srcCntB srcCntA srcB 2 rawCntB 0 rawB 1 false (fun _ => some col)
      hne_rc hne_rs.symm hne_cs.symm τ with
    ⟨τ1, t1, hex1, ht1, hnr1, hkr1, hnb1, _, hkm1, _, hc1, _, hdst1⟩
  rw [hcnt] at ht1 hc1 hdst1
  let rawL : List (Fin 1 → ℕ+) := lP.map fun p _ => if col = 0 then p.1 else p.2
  have hraw_len : rawL.length = lP.length := List.length_map ..
  have htups1 : ∀ (t : Fin rawL.length) (j : Fin 1),
      τ1.nMem rawB (t.val * 1 + j.val) = (rawL[t] j).val := by
    intro t j
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    have ht_lt : t.val < lP.length := hraw_len ▸ t.isLt
    rw [hdst1 t.val ht_lt 0]
    simp only [Fin.getElem_fin, rawL, List.getElem_map]
    rcases hcol with rfl | rfl
    · simpa using (htups ⟨t.val, ht_lt⟩).1
    · simpa using (htups ⟨t.val, ht_lt⟩).2
  rcases dedupTuplesProg_exec opsB (by omega : 0 < 1) rawCntB 0 rawB outCntB 0 outB trieB
      hne_oc_r hne_oc_o hne_o_r (fun j hj => by omega) (fun j hj => by omega)
      (fun j hj => by omega) rawL τ1 (by rw [hc1, hraw_len]) htups1
      (fun j hj a => by
        have hj0 : j = 0 := by omega
        subst hj0; rw [Nat.add_zero, hnb1 trieB hne_trc hne_tr]; exact htz a) with
    ⟨τ2, t2, lV, hex2, ht2, hkm2, _, hnb2, hlV_nd, hlV_mem, hcnt2, hlV_tups⟩
  have hnr2 : ∀ r ≥ 12, τ2.nReg r = τ1.nReg r := fun r hr =>
    hex2.nReg_ge_eq r (le_trans (dedupTuplesProg_maxDstNReg ..) hr)
  have hkr2 : ∀ r ≥ 1, τ2.kReg r = τ1.kReg r := fun r hr =>
    hex2.kReg_ge_eq r (le_trans (dedupTuplesProg_maxDstKReg ..) (by omega))
  refine ⟨τ2, t1 + t2, lV, .seq hex1 hex2, ?_, hkm2.trans (hkm1 rfl),
    fun r hr => (hnr2 r hr).trans (hnr1 r (by omega)), fun r hr => (hkr2 r hr).trans (hkr1 r hr),
    fun b h1 h2 h3 h4 h5 => (hnb2 b h3 h4 (fun j hj => by omega)).trans (hnb1 b h1 h2),
    hlV_nd, fun u => ?_, hcnt2, fun idx => hlV_tups idx 0⟩
  · rw [hraw_len, hlP_card] at ht2; rw [hlP_card] at ht1; omega
  · rw [hlV_mem]; simp only [rawL, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, hfeq⟩
      exact ⟨p, (hP_mem p).mp hp, congrFun hfeq 0⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, (hP_mem p).mpr hp, rfl⟩

private theorem fp_time_arith
    {A B P szMult nCLen nCCard nRels C_step C_p C_d dbSz t1 t2 t3 t4 t5 t_p t_e : ℕ}
    (ht1 : t1 ≤ 80 * A + 90) (ht2 : t2 ≤ 80 * A + 90) (ht3 : t3 ≤ 80 * B + 90)
    (ht4 : t4 ≤ 4 * nCLen + 6)
    (ht5 : t5 ≤ nRels * (C_step * (A + B + 1)))
    (hdb : dbSz ≤ szMult * (A + B + 1) + nCCard)
    (htp : t_p ≤ C_p * (dbSz + 1))
    (hte : t_e ≤ (P + 1) * (C_d * (1 + 1) + 15) + 5) :
    (t1 + (t2 + (t3 + (t4 + t5)))) + (t_p + t_e) ≤
      (300 + 4 * nCLen + nRels * C_step + C_p * (szMult + nCCard + 2) + (2 * C_d + 25)) *
        (A + B + P + 1) := by
  let N := A + B + 1
  let M := P + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have hM1 : 1 ≤ M := Nat.succ_pos _
  have hsz_le : dbSz + 1 ≤ (szMult + nCCard + 2) * N := by
    change dbSz ≤ szMult * N + nCCard at hdb
    have h1 : nCCard ≤ nCCard * N := Nat.le_mul_of_pos_right _ hN1
    have hmul : (szMult + nCCard + 2) * N = szMult * N + nCCard * N + 2 * N := by
      simp only [Nat.add_mul]
    omega
  have htp_le : t_p ≤ C_p * (szMult + nCCard + 2) * N := by
    rw [Nat.mul_assoc]; exact le_trans htp (Nat.mul_le_mul_left _ hsz_le)
  have ht123 : t1 + t2 + t3 ≤ 270 * N := by omega
  have ht4' : t4 ≤ 4 * nCLen * N + 10 * N := by
    have h1 : 4 * nCLen ≤ 4 * nCLen * N := Nat.le_mul_of_pos_right _ hN1
    omega
  have ht5' : t5 ≤ nRels * C_step * N := by rw [Nat.mul_assoc]; exact ht5
  have hte' : t_e ≤ (2 * C_d + 25) * M := by
    change t_e ≤ M * (C_d * (1 + 1) + 15) + 5 at hte
    have h2 : M * (C_d * (1 + 1) + 15) = (2 * C_d + 15) * M := by
      rw [Nat.mul_comm]; congr 1; omega
    have h3 : (2 * C_d + 25) * M = (2 * C_d + 15) * M + 10 * M := by rw [← Nat.add_mul]
    omega
  let B0 := 300 + 4 * nCLen + nRels * C_step + C_p * (szMult + nCCard + 2)
  have hsum : (t1 + (t2 + (t3 + (t4 + t5)))) + (t_p + t_e) ≤ B0 * N + (2 * C_d + 25) * M := by
    have hexp : B0 * N =
        300 * N + 4 * nCLen * N + nRels * C_step * N + C_p * (szMult + nCCard + 2) * N := by
      simp only [B0, Nat.add_mul]
    omega
  have htot : (B0 + (2 * C_d + 25)) * (A + B + P + 1) =
      (B0 + (2 * C_d + 25)) * N + (B0 + (2 * C_d + 25)) * P := by
    rw [← Nat.mul_add]; congr 1; omega
  have h2 : (2 * C_d + 25) * M = (2 * C_d + 25) * P + (2 * C_d + 25) := by
    dsimp only [M]; rw [Nat.mul_add, Nat.mul_one]
  have h3 : (2 * C_d + 25) * P ≤ (B0 + (2 * C_d + 25)) * P :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have h5 : (2 * C_d + 25) ≤ (2 * C_d + 25) * N := Nat.le_mul_of_pos_right _ hN1
  have h6 : (B0 + (2 * C_d + 25)) * N = B0 * N + (2 * C_d + 25) * N := Nat.add_mul ..
  rw [htot, h6]; omega

/-- **Free-Path Reduction**: If a self-join-free inequality-free CQ `Q` has a free-path
`w = [w₀, ..., w_{L-1}]` (`L ≥ 3`) in its bag hypergraph and `CQEvalInCDOLIN opsB L Q`, then
`SparseBMMConjecture` fails. -/
public theorem freePathReduction {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (L : VocLayout Voc) (Q : CQ arity C Voc)
    (hno : Q.HasNoIneq) (hsjf : Q.IsSelfJoinFree)
    (w : List Var)
    (hw : IsFreePath (fun i : Fin Q.atoms.length => (Q.atoms[i]).vars) Q.freeVars w)
    (hQ : CQEvalInCDOLIN opsB L Q) : ¬ SparseBMMConjecture := by
  classical
  rcases hQ with ⟨A, C_p, C_d, hA⟩
  rcases hw with ⟨hlen, hnd_w, hw0_free, hwL_free, hw_ne, hnot_adj, hint_bound, hadj_w⟩
  let w0 : Var := w[0]'(by omega)
  let wLast : Var := w[w.length - 1]'(by omega)
  rcases Finset.mem_image.mp hw0_free with ⟨pos0, _, hpos0⟩
  rcases Finset.mem_image.mp hwL_free with ⟨posLast, _, hposLast⟩
  let grp : Var → Option (Fin 3) := fpGrp w w0 wLast
  -- Slot functions & tuple constructors
  let slotPair : ∀ {ar : ℕ} (args : Fin ar → Var) (g1 g2 : Fin 3), Fin ar → Option ℕ :=
    fun args g1 g2 j =>
      if grp (args j) = some g1 then some 0
      else if grp (args j) = some g2 then some 1 else none
  let slotSingle : ∀ {ar : ℕ} (args : Fin ar → Var) (g : Fin 3), Fin ar → Option ℕ :=
    fun args g j => if grp (args j) = some g then some 0 else none
  let mkPairTup : ∀ {ar : ℕ} (args : Fin ar → Var) (g1 g2 : Fin 3), ℕ+ × ℕ+ → Fin ar → ℕ+ :=
    fun args g1 g2 => fpMkPair grp args g1 g2
  let mkSingleTup : ∀ {ar : ℕ} (args : Fin ar → Var) (g : Fin 3), ℕ+ → Fin ar → ℕ+ :=
    fun args g => fpMkSingle grp args g
  -- Bank layout:
  -- 10 = outLenBank, 11 = outPairBank
  -- (12,13,14,15,16) = domX, (17,18,19,20,21) = domY, (22,23,24,25,26) = domZ
  let shiftR : ℕ := 20
  let shiftB : ℕ := 30
  let outLenBank : ℕ := 10
  let outPairBank : ℕ := 11
  let prepX : URAMStmt := .seq
    (projectBankProg 2 0 3 2 12 0 13 1 false (fun _ => some 0))
    (dedupTuplesProg 1 12 0 13 14 0 15 16)
  let prepY : URAMStmt := .seq
    (projectBankProg 2 0 3 2 17 0 18 1 false (fun _ => some 1))
    (dedupTuplesProg 1 17 0 18 19 0 20 21)
  let prepZ : URAMStmt := .seq
    (projectBankProg 2 1 4 2 22 0 23 1 false (fun _ => some 1))
    (dedupTuplesProg 1 22 0 23 24 0 25 26)
  let relStep : Fin L.rels.length → URAMStmt := fun ri =>
    let r := L.rels[ri]
    match relAtomOf Q r with
    | none => .skip
    | some args =>
      if (decide (∃ j, grp (args j) = some 0) && decide (∃ j, grp (args j) = some 1)) then
        projectBankProg 2 0 3 2 (2 + shiftB) ri.val ((10 + ri.val) + shiftB) (arity r) true
          (slotPair args 0 1)
      else if (decide (∃ j, grp (args j) = some 1) && decide (∃ j, grp (args j) = some 2)) then
        projectBankProg 2 1 4 2 (2 + shiftB) ri.val ((10 + ri.val) + shiftB) (arity r) true
          (slotPair args 1 2)
      else if decide (∃ j, grp (args j) = some 0) then
        projectBankProg 14 0 15 1 (2 + shiftB) ri.val ((10 + ri.val) + shiftB) (arity r) true
          (slotSingle args 0)
      else if decide (∃ j, grp (args j) = some 1) then
        projectBankProg 19 0 20 1 (2 + shiftB) ri.val ((10 + ri.val) + shiftB) (arity r) true
          (slotSingle args 1)
      else if decide (∃ j, grp (args j) = some 2) then
        projectBankProg 24 0 25 1 (2 + shiftB) ri.val ((10 + ri.val) + shiftB) (arity r) true
          (slotSingle args 2)
      else
        fillSingletonOnesProg (2 + shiftB) ri.val ((10 + ri.val) + shiftB) (arity r)
  let buildProg : URAMStmt := URAMStmt.seqList [
    prepX, prepY, prepZ, fillConstOnesProg (1 + shiftB) L.consts.length,
    URAMStmt.seqList ((List.finRange L.rels.length).map relStep)
  ]
  let fullProg : URAMStmt := .seq buildProg (.seq (A.preproc.shift shiftR shiftB)
    (enumPairsProg A shiftR shiftB outLenBank outPairBank pos0 posLast))
  have hrelStep_valid : ∀ ri, (relStep ri).Valid opsB := fun ri => by
    dsimp only [relStep]; cases relAtomOf Q L.rels[ri] with
    | none => trivial
    | some _ =>
      dsimp only
      split_ifs <;> first | exact projectBankProg_valid .. | exact fillSingletonOnesProg_valid ..
  have hfull_valid : fullProg.Valid opsB :=
    ⟨URAMStmt.seqList_valid opsB fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact ⟨projectBankProg_valid .., dedupTuplesProg_valid opsB ..⟩
      · exact ⟨projectBankProg_valid .., dedupTuplesProg_valid opsB ..⟩
      · exact ⟨projectBankProg_valid .., dedupTuplesProg_valid opsB ..⟩
      · exact fillConstOnesProg_valid ..
      · exact URAMStmt.seqList_valid opsB fun t ht => by
          rcases List.mem_map.mp ht with ⟨ri, _, rfl⟩; exact hrelStep_valid ri,
     URAMStmt.shift_valid shiftR shiftB A.preproc_valid, enumPairsProg_valid A ..⟩
  have hrelStep_maxN : ∀ ri, (relStep ri).maxDstNReg ≤ shiftR := fun ri => by
    dsimp only [relStep]; cases relAtomOf Q L.rels[ri] with
    | none => rw [URAMStmt.maxDstNReg_skip]; omega
    | some _ =>
      dsimp only
      split_ifs <;>
        first | exact le_trans (projectBankProg_maxDstNReg ..) (by omega)
              | exact le_trans (fillSingletonOnesProg_maxDstNReg ..) (by omega)
  have hrelStep_maxK : ∀ ri, (relStep ri).maxDstKReg ≤ shiftR := fun ri => by
    dsimp only [relStep]; cases relAtomOf Q L.rels[ri] with
    | none => rw [URAMStmt.maxDstKReg_skip]; omega
    | some _ =>
      dsimp only
      split_ifs <;>
        first | exact le_trans (projectBankProg_maxDstKReg ..) (by omega)
              | exact le_trans (fillSingletonOnesProg_maxDstKReg ..) (by omega)
  let maxAr := L.rels.foldl (fun acc r => max acc (arity r)) 0
  have har_le : ∀ ri : Fin L.rels.length, arity L.rels[ri] ≤ maxAr :=
    fun ri => (maxAr_bound arity L.rels 0).2 L.rels[ri] (List.getElem_mem _)
  let C_step := 6 * maxAr + 25
  let szMult := ∑ s ∈ Voc.rels.attach, (arity s.1 + 1)
  let C_tot := 300 + 4 * L.consts.length + L.rels.length * C_step +
    C_p * (szMult + Voc.consts.card + 2) + (2 * C_d + 25)
  intro hconj; apply hconj
  refine ⟨fullProg, C_tot, outLenBank, outPairBank, hfull_valid, fun inst σ_in hEnc => ?_⟩
  rcases hEnc with ⟨hnr0, hkr0, hhi0, lA, lB, hlA_nd, hlA_mem, hlB_nd, hlB_mem,
    hlA_len, hlB_len, hlA_tups, hlB_tups⟩
  have hlA_card : lA.length = inst.A.card := by
    rw [← List.toFinset_card_of_nodup hlA_nd]; congr 1; ext p; simpa using hlA_mem p
  have hlB_card : lB.length = inst.B.card := by
    rw [← List.toFinset_card_of_nodup hlB_nd]; congr 1; ext p; simpa using hlB_mem p
  let domX : Finset ℕ+ := inst.A.image Prod.fst
  let domY : Finset ℕ+ := inst.A.image Prod.snd
  let domZ : Finset ℕ+ := inst.B.image Prod.snd
  -- Precompute `domX`, `domY`, `domZ` into banks `(14,15)`, `(19,20)`, `(24,25)`
  rcases colDedup_exec 2 0 3 12 13 14 15 16 0 (Or.inl rfl) lA hlA_nd inst.A hlA_mem
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) σ_in hlA_len hlA_tups (fun a => (hhi0 16 (by decide) a).1)
    with ⟨σ1, t1, lX, hex1, ht1, hkm1, hnr1, hkr1, hnb1, hlX_nd, hlX_mem, hlX_len, hlX_tups⟩
  rcases colDedup_exec 2 0 3 17 18 19 20 21 1 (Or.inr rfl) lA hlA_nd inst.A hlA_mem
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) σ1
      (by rw [hnb1 2 (by decide) (by decide) (by decide) (by decide) (by decide), hlA_len])
      (fun t => by
        rw [hnb1 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hlA_tups t)
      (fun a => by
        rw [hnb1 21 (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact (hhi0 21 (by decide) a).1)
    with ⟨σ2, t2, lY, hex2, ht2, hkm2, hnr2, hkr2, hnb2, hlY_nd, hlY_mem, hlY_len, hlY_tups⟩
  rcases colDedup_exec 2 1 4 22 23 24 25 26 1 (Or.inr rfl) lB hlB_nd inst.B hlB_mem
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) σ2
      (by
        rw [hnb2 2 (by decide) (by decide) (by decide) (by decide) (by decide),
          hnb1 2 (by decide) (by decide) (by decide) (by decide) (by decide), hlB_len])
      (fun t => by
        rw [hnb2 4 (by decide) (by decide) (by decide) (by decide) (by decide),
          hnb1 4 (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hlB_tups t)
      (fun a => by
        rw [hnb2 26 (by decide) (by decide) (by decide) (by decide) (by decide),
          hnb1 26 (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact (hhi0 26 (by decide) a).1)
    with ⟨σ3, t3, lZ, hex3, ht3, hkm3, hnr3, hkr3, hnb3, hlZ_nd, hlZ_mem, hlZ_len, hlZ_tups⟩
  rcases fillConstOnesProg_exec (1 + shiftB) L.consts.length σ3 with
    ⟨σ4, t4, hex4, ht4, hkm4, hkr4, hrg4, hnb4, hconst4⟩
  -- Target database `db`
  let relSet : ∀ r, r ∈ Voc.rels → Finset (Fin (arity r) → ℕ+) := fpRelSet Q grp inst
  let db : Database BoolSemiring Voc := mkBoolDb relSet
  let SrcOk : URAMState BoolSemiring → Prop := fun τ =>
    τ.nMem 2 0 = lA.length ∧ τ.nMem 2 1 = lB.length ∧
    (∀ t : Fin lA.length, τ.nMem 3 (t.val * 2) = lA[t].1.val ∧
      τ.nMem 3 (t.val * 2 + 1) = lA[t].2.val) ∧
    (∀ t : Fin lB.length, τ.nMem 4 (t.val * 2) = lB[t].1.val ∧
      τ.nMem 4 (t.val * 2 + 1) = lB[t].2.val) ∧
    τ.nMem 14 0 = lX.length ∧ (∀ t : Fin lX.length, τ.nMem 15 (t.val * 1 + 0) = (lX[t] 0).val) ∧
    τ.nMem 19 0 = lY.length ∧ (∀ t : Fin lY.length, τ.nMem 20 (t.val * 1 + 0) = (lY[t] 0).val) ∧
    τ.nMem 24 0 = lZ.length ∧ (∀ t : Fin lZ.length, τ.nMem 25 (t.val * 1 + 0) = (lZ[t] 0).val)
  have hmkPair_inj : ∀ {ar : ℕ} (args : Fin ar → Var) (g1 g2 : Fin 3), g1 ≠ g2 →
      (∃ j, grp (args j) = some g1) → (∃ j, grp (args j) = some g2) →
      Function.Injective (mkPairTup args g1 g2) := by
    rintro ar args g1 g2 hne ⟨j1, hj1⟩ ⟨j2, hj2⟩ p1 p2 heq
    have h1 := congrFun heq j1; have h2 := congrFun heq j2
    simp only [mkPairTup, fpMkPair, hj1, hj2, ↓reduceIte,
      show some g2 ≠ some g1 from fun h => hne (Option.some.inj h).symm] at h1 h2
    exact Prod.ext h1 h2
  have hmkSingle_inj : ∀ {ar : ℕ} (args : Fin ar → Var) (g : Fin 3),
      (∃ j, grp (args j) = some g) → Function.Injective (mkSingleTup args g) := by
    rintro ar args g ⟨j, hj⟩ u1 u2 heq
    have h1 := congrFun heq j; simpa [mkSingleTup, fpMkSingle, hj] using h1
  have hstep : ∀ (ri : Fin L.rels.length) (τ : URAMState BoolSemiring),
      SrcOk τ → True → τ.nMem (2 + shiftB) ri.val = 0 →
      (∀ b ≥ 10 + L.rels.length, ∀ a, τ.nMem (b + shiftB) a = 0 ∧ τ.kMem (b + shiftB) a = 0) →
      (∀ ci : Fin L.consts.length, τ.nMem (1 + shiftB) ci.val = 1) →
      ∃ τ₁ t₁, URAMExec opsB (relStep ri) τ τ₁ t₁ ∧
        t₁ ≤ C_step * (inst.A.card + inst.B.card + 1) ∧
        SrcOk τ₁ ∧ (∀ ri' : Fin L.rels.length, ri' ≠ ri → True → True) ∧
        (∀ b ≥ 10 + L.rels.length, ∀ a, τ₁.nMem (b + shiftB) a = 0 ∧ τ₁.kMem (b + shiftB) a = 0) ∧
        (∀ ci : Fin L.consts.length, τ₁.nMem (1 + shiftB) ci.val = 1) ∧
        (∀ ri' : Fin L.rels.length, ri' ≠ ri →
          τ₁.nMem (2 + shiftB) ri'.val = τ.nMem (2 + shiftB) ri'.val ∧
          τ₁.nMem ((10 + ri'.val) + shiftB) = τ.nMem ((10 + ri'.val) + shiftB) ∧
          τ₁.kMem ((10 + ri'.val) + shiftB) = τ.kMem ((10 + ri'.val) + shiftB)) ∧
        (let r := L.rels[ri]
         let hr := (L.rels_mem r).mp (List.getElem_mem _)
         ∃ ts : List (Fin (arity r) → ℕ+), ts.Nodup ∧
           (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧
           τ₁.nMem (2 + shiftB) ri.val = ts.length ∧
           ∀ t : Fin ts.length, τ₁.kMem ((10 + ri.val) + shiftB) t.val = db.relVal r hr ts[t] ∧
             ∀ j : Fin (arity r),
               τ₁.nMem ((10 + ri.val) + shiftB) (t.val * arity r + j.val) = (ts[t] j).val) := by
    intro ri τ hsrc _ hcnt_ri hhi hc
    let r := L.rels[ri]
    have hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem _)
    have har_ri : arity r ≤ maxAr := har_le ri
    have hwrap : ∀ (τ₁ : URAMState BoolSemiring) (t₁ : ℕ) (S : Finset (Fin (arity r) → ℕ+))
        (ts : List (Fin (arity r) → ℕ+)), relSet r hr = S →
        t₁ ≤ C_step * (inst.A.card + inst.B.card + 1) →
        (∀ b, b ≠ 2 + shiftB → b ≠ (10 + ri.val) + shiftB → τ₁.nMem b = τ.nMem b) →
        (∀ b ≠ (10 + ri.val) + shiftB, τ₁.kMem b = τ.kMem b) →
        (∀ a ≠ ri.val, τ₁.nMem (2 + shiftB) a = τ.nMem (2 + shiftB) a) →
        ts.Nodup → (∀ d, d ∈ ts ↔ d ∈ S) → τ₁.nMem (2 + shiftB) ri.val = ts.length →
        (∀ t : Fin ts.length, τ₁.kMem ((10 + ri.val) + shiftB) t.val = 1 ∧
          ∀ j : Fin (arity r), τ₁.nMem ((10 + ri.val) + shiftB) (t.val * arity r + j.val) =
              ((ts[t.val]'t.isLt) j).val) →
        URAMExec opsB (relStep ri) τ τ₁ t₁ →
        ∃ τ₁' t₁', URAMExec opsB (relStep ri) τ τ₁' t₁' ∧
          t₁' ≤ C_step * (inst.A.card + inst.B.card + 1) ∧
          SrcOk τ₁' ∧ (∀ ri' : Fin L.rels.length, ri' ≠ ri → True → True) ∧
          (∀ b ≥ 10 + L.rels.length, ∀ a,
            τ₁'.nMem (b + shiftB) a = 0 ∧ τ₁'.kMem (b + shiftB) a = 0) ∧
          (∀ ci : Fin L.consts.length, τ₁'.nMem (1 + shiftB) ci.val = 1) ∧
          (∀ ri' : Fin L.rels.length, ri' ≠ ri →
            τ₁'.nMem (2 + shiftB) ri'.val = τ.nMem (2 + shiftB) ri'.val ∧
            τ₁'.nMem ((10 + ri'.val) + shiftB) = τ.nMem ((10 + ri'.val) + shiftB) ∧
            τ₁'.kMem ((10 + ri'.val) + shiftB) = τ.kMem ((10 + ri'.val) + shiftB)) ∧
          ∃ ts' : List (Fin (arity r) → ℕ+), ts'.Nodup ∧
            (∀ d, d ∈ ts' ↔ db.relVal r hr d ≠ 0) ∧
            τ₁'.nMem (2 + shiftB) ri.val = ts'.length ∧
            ∀ t : Fin ts'.length,
              τ₁'.kMem ((10 + ri.val) + shiftB) t.val = db.relVal r hr (ts'[t.val]'t.isLt) ∧
              ∀ j : Fin (arity r), τ₁'.nMem ((10 + ri.val) + shiftB) (t.val * arity r + j.val) =
                  ((ts'[t.val]'t.isLt) j).val := by
      intro τ₁ t₁ S ts hS ht₁ hnb hkb hco hnd hm hc_eq htups hex
      have hsrc' : SrcOk τ₁ := by
        rcases hsrc with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
        refine ⟨by rw [hnb 2 (by omega) (by omega), a1], by rw [hnb 2 (by omega) (by omega), a2],
          fun t => by rw [hnb 3 (by omega) (by omega)]; exact a3 t,
          fun t => by rw [hnb 4 (by omega) (by omega)]; exact a4 t,
          by rw [hnb 14 (by omega) (by omega), a5],
          fun t => by rw [hnb 15 (by omega) (by omega)]; exact a6 t,
          by rw [hnb 19 (by omega) (by omega), a7],
          fun t => by rw [hnb 20 (by omega) (by omega)]; exact a8 t,
          by rw [hnb 24 (by omega) (by omega), a9],
          fun t => by rw [hnb 25 (by omega) (by omega)]; exact a10 t⟩
      refine ⟨τ₁, t₁, hex, ht₁, hsrc', fun _ _ _ => trivial,
        fun b hb a => ⟨by rw [hnb _ (by omega) (by omega)]; exact (hhi b hb a).1,
          by rw [hkb _ (by omega)]; exact (hhi b hb a).2⟩,
        fun ci => by rw [hnb _ (by omega) (by omega)]; exact hc ci,
        fun ri' hne' => ⟨hco ri'.val (fun h => hne' (Fin.ext h)),
          hnb _ (by omega) (fun h => hne' (Fin.ext (by omega))),
          hkb _ (fun h => hne' (Fin.ext (by omega)))⟩,
        ts, hnd, fun d => by rw [hm, mkBoolDb_relVal, hS]; split_ifs with hd <;> simp [hd], hc_eq,
        fun t => ⟨by rw [(htups t).1, mkBoolDb_relVal, hS]; simp [(hm _).mp (List.getElem_mem _)],
          (htups t).2⟩⟩
    cases hrat : relAtomOf Q r with
    | none =>
      have hex : URAMExec opsB (relStep ri) τ τ 0 := by
        dsimp only [relStep]; rw [hrat]; exact .skip τ
      exact hwrap τ 0 ∅ [] (by simp [relSet, fpRelSet, hrat]) (Nat.zero_le _)
        (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        List.nodup_nil (fun _ => by simp) hcnt_ri (fun t => nomatch t) hex
    | some args =>
      have hstep_bound : ∀ {t₁ m : ℕ}, t₁ ≤ (6 * arity r + 12) * (m + 1) + 10 →
          m ≤ inst.A.card + inst.B.card → t₁ ≤ C_step * (inst.A.card + inst.B.card + 1) := by
        intro t₁ m ht hm
        have h1 : (6 * arity r + 12) * (m + 1) ≤
            (6 * maxAr + 12) * (inst.A.card + inst.B.card + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h13 : 10 ≤ 13 * (inst.A.card + inst.B.card + 1) :=
          le_trans (by decide) (Nat.le_mul_of_pos_right 13 (Nat.succ_pos _))
        have h2 : (6 * maxAr + 12) * (inst.A.card + inst.B.card + 1) + 10 ≤
            C_step * (inst.A.card + inst.B.card + 1) := by
          calc (6 * maxAr + 12) * (inst.A.card + inst.B.card + 1) + 10
              ≤ (6 * maxAr + 12) * (inst.A.card + inst.B.card + 1) +
                  13 * (inst.A.card + inst.B.card + 1) := Nat.add_le_add_left h13 _
            _ = (6 * maxAr + 12 + 13) * (inst.A.card + inst.B.card + 1) := (Nat.add_mul ..).symm
            _ = C_step * (inst.A.card + inst.B.card + 1) := rfl
        exact le_trans ht (le_trans (Nat.add_le_add_right h1 10) h2)
      have hrat' : relAtomOf Q L.rels[ri] = some args := hrat
      by_cases h01 : (decide (∃ j, grp (args j) = some 0) &&
          decide (∃ j, grp (args j) = some 1)) = true
      · have ⟨h0', h1'⟩ := Bool.and_eq_true _ _ |>.mp h01
        rcases projectPair_relStep 2 0 3 shiftB ri.val (by omega) (by omega) lA hlA_nd inst.A
            hlA_mem (mkPairTup args 0 1)
            (hmkPair_inj args 0 1 (by decide) (of_decide_eq_true h0') (of_decide_eq_true h1'))
            (slotPair args 0 1)
            (fun p j => by dsimp only [slotPair, mkPairTup, fpMkPair]; split_ifs <;> rfl)
            (fun j off h => by
              dsimp only [slotPair] at h; split_ifs at h <;> cases h <;> simp)
            τ hsrc.1 hsrc.2.2.1 with
          ⟨τ₁, t₁, hex₁, ht₁, hnb, hkb, hco, ts, hnd, hm, hc_eq, htups⟩
        have hS : relSet r hr = inst.A.image (mkPairTup args 0 1) := by
          simp [relSet, fpRelSet, hrat, h01, mkPairTup]
        have hstep_le : t₁ ≤ C_step * (inst.A.card + inst.B.card + 1) :=
          hstep_bound ht₁ (by omega)
        exact hwrap τ₁ t₁ _ ts hS hstep_le hnb hkb hco hnd hm hc_eq htups
          (by dsimp only [relStep]; rw [hrat']; dsimp only [r] at h01 ⊢
              simp only [h01, ↓reduceIte]; exact hex₁)
      · by_cases h12 : (decide (∃ j, grp (args j) = some 1) &&
            decide (∃ j, grp (args j) = some 2)) = true
        · have ⟨h1', h2'⟩ := Bool.and_eq_true _ _ |>.mp h12
          rcases projectPair_relStep 2 1 4 shiftB ri.val (by omega) (by omega) lB hlB_nd inst.B
              hlB_mem (mkPairTup args 1 2)
              (hmkPair_inj args 1 2 (by decide) (of_decide_eq_true h1') (of_decide_eq_true h2'))
              (slotPair args 1 2)
              (fun p j => by dsimp only [slotPair, mkPairTup, fpMkPair]; split_ifs <;> rfl)
              (fun j off h => by
                dsimp only [slotPair] at h; split_ifs at h <;> cases h <;> simp)
              τ hsrc.2.1 hsrc.2.2.2.1 with
            ⟨τ₁, t₁, hex₁, ht₁, hnb, hkb, hco, ts, hnd, hm, hc_eq, htups⟩
          have hS : relSet r hr = inst.B.image (mkPairTup args 1 2) := by
            simp [relSet, fpRelSet, hrat, h01, h12, mkPairTup]
          have hstep_le : t₁ ≤ C_step * (inst.A.card + inst.B.card + 1) :=
            hstep_bound ht₁ (by omega)
          exact hwrap τ₁ t₁ _ ts hS hstep_le hnb hkb hco hnd hm hc_eq htups (by
            dsimp only [relStep]; rw [hrat']; dsimp only [r] at h01 h12 ⊢
            simp only [h01, Bool.false_eq_true, ↓reduceIte]
            simp only [h12, ↓reduceIte]; exact hex₁)
        · by_cases h0 : decide (∃ j, grp (args j) = some 0) = true
          · have hdom_le : domX.card ≤ inst.A.card := Finset.card_image_le
            rcases projectSingle_relStep 14 0 15 shiftB ri.val (by omega) (by omega) lX hlX_nd domX
                (fun u => by simpa [domX] using hlX_mem u) (mkSingleTup args 0)
                (hmkSingle_inj args 0 (of_decide_eq_true h0)) (slotSingle args 0)
                (fun u j => by dsimp only [slotSingle, mkSingleTup, fpMkSingle]; split_ifs <;> rfl)
                (fun j off h => by dsimp only [slotSingle] at h; split_ifs at h; cases h; rfl)
                τ hsrc.2.2.2.2.1 hsrc.2.2.2.2.2.1 with
              ⟨τ₁, t₁, hex₁, ht₁, hnb, hkb, hco, ts, hnd, hm, hc_eq, htups⟩
            have hS : relSet r hr = domX.image (mkSingleTup args 0) := by
              simp only [relSet, fpRelSet, hrat]; simp only [h01, Bool.false_eq_true, ↓reduceIte]
              simp only [h12, Bool.false_eq_true, ↓reduceIte]; simp only [h0, ↓reduceIte]; rfl
            have hstep_le : t₁ ≤ C_step * (inst.A.card + inst.B.card + 1) :=
              hstep_bound ht₁ (by omega)
            exact hwrap τ₁ t₁ _ ts hS hstep_le hnb hkb hco hnd hm hc_eq htups (by
              dsimp only [relStep]; rw [hrat']; dsimp only [r] at h01 h12 h0 ⊢
              simp only [h01, Bool.false_eq_true, ↓reduceIte]
              simp only [h12, Bool.false_eq_true, ↓reduceIte]
              simp only [h0, ↓reduceIte]; exact hex₁)
          · by_cases h1 : decide (∃ j, grp (args j) = some 1) = true
            · have hdom_le : domY.card ≤ inst.A.card := Finset.card_image_le
              rcases projectSingle_relStep 19 0 20 shiftB ri.val (by omega) (by omega) lY hlY_nd
                  domY (fun u => by simpa [domY] using hlY_mem u) (mkSingleTup args 1)
                  (hmkSingle_inj args 1 (of_decide_eq_true h1)) (slotSingle args 1)
                  (fun u j => by
                    dsimp only [slotSingle, mkSingleTup, fpMkSingle]; split_ifs <;> rfl)
                  (fun j off h => by
                    dsimp only [slotSingle] at h; split_ifs at h; cases h; rfl)
                  τ hsrc.2.2.2.2.2.2.1 hsrc.2.2.2.2.2.2.2.1 with
                ⟨τ₁, t₁, hex₁, ht₁, hnb, hkb, hco, ts, hnd, hm, hc_eq, htups⟩
              have hS : relSet r hr = domY.image (mkSingleTup args 1) := by
                simp only [relSet, fpRelSet, hrat]; simp only [h01, Bool.false_eq_true, ↓reduceIte]
                simp only [h12, Bool.false_eq_true, ↓reduceIte]
                simp only [h0, Bool.false_eq_true, ↓reduceIte]; simp only [h1, ↓reduceIte]; rfl
              have hstep_le : t₁ ≤ C_step * (inst.A.card + inst.B.card + 1) :=
                hstep_bound ht₁ (by omega)
              exact hwrap τ₁ t₁ _ ts hS hstep_le hnb hkb hco hnd hm hc_eq htups (by
                dsimp only [relStep]; rw [hrat']; dsimp only [r] at h01 h12 h0 h1 ⊢
                simp only [h01, Bool.false_eq_true, ↓reduceIte]
                simp only [h12, Bool.false_eq_true, ↓reduceIte]
                simp only [h0, Bool.false_eq_true, ↓reduceIte]
                simp only [h1, ↓reduceIte]; exact hex₁)
            · by_cases h2 : decide (∃ j, grp (args j) = some 2) = true
              · have hdom_le : domZ.card ≤ inst.B.card := Finset.card_image_le
                rcases projectSingle_relStep 24 0 25 shiftB ri.val (by omega) (by omega) lZ hlZ_nd
                    domZ (fun u => by simpa [domZ] using hlZ_mem u) (mkSingleTup args 2)
                    (hmkSingle_inj args 2 (of_decide_eq_true h2)) (slotSingle args 2)
                    (fun u j => by
                      dsimp only [slotSingle, mkSingleTup, fpMkSingle]; split_ifs <;> rfl)
                    (fun j off h => by
                      dsimp only [slotSingle] at h; split_ifs at h; cases h; rfl)
                    τ hsrc.2.2.2.2.2.2.2.2.1 hsrc.2.2.2.2.2.2.2.2.2 with
                  ⟨τ₁, t₁, hex₁, ht₁, hnb, hkb, hco, ts, hnd, hm, hc_eq, htups⟩
                have hS : relSet r hr = domZ.image (mkSingleTup args 2) := by
                  simp only [relSet, fpRelSet, hrat]
                  simp only [h01, Bool.false_eq_true, ↓reduceIte]
                  simp only [h12, Bool.false_eq_true, ↓reduceIte]
                  simp only [h0, Bool.false_eq_true, ↓reduceIte]
                  simp only [h1, Bool.false_eq_true, ↓reduceIte]; simp only [h2, ↓reduceIte]; rfl
                have hstep_le : t₁ ≤ C_step * (inst.A.card + inst.B.card + 1) :=
                  hstep_bound ht₁ (by omega)
                exact hwrap τ₁ t₁ _ ts hS hstep_le hnb hkb hco hnd hm hc_eq htups (by
                  dsimp only [relStep]; rw [hrat']; dsimp only [r] at h01 h12 h0 h1 h2 ⊢
                  simp only [h01, Bool.false_eq_true, ↓reduceIte]
                  simp only [h12, Bool.false_eq_true, ↓reduceIte]
                  simp only [h0, Bool.false_eq_true, ↓reduceIte]
                  simp only [h1, Bool.false_eq_true, ↓reduceIte]
                  simp only [h2, ↓reduceIte]; exact hex₁)
              · rcases fillSingletonOnesProg_exec (2 + shiftB) ri.val ((10 + ri.val) + shiftB)
                    (arity r) (by omega) τ with
                  ⟨τ₁, t₁, hex₁, ht₁, _, _, hnb, hkb, hco, hc₁, hk₁, hdst₁⟩
                have hS : relSet r hr = {fun _ => 1} := by
                  simp only [relSet, fpRelSet, hrat]
                  simp only [h01, Bool.false_eq_true, ↓reduceIte]
                  simp only [h12, Bool.false_eq_true, ↓reduceIte]
                  simp only [h0, Bool.false_eq_true, ↓reduceIte]
                  simp only [h1, Bool.false_eq_true, ↓reduceIte]
                  simp only [h2, Bool.false_eq_true, ↓reduceIte]
                have hstep_le : t₁ ≤ C_step * (inst.A.card + inst.B.card + 1) := by
                  have hC : C_step ≤ C_step * (inst.A.card + inst.B.card + 1) :=
                    Nat.le_mul_of_pos_right C_step (Nat.succ_pos _)
                  dsimp only [C_step] at hC ⊢; omega
                refine hwrap τ₁ t₁ _ [fun _ => 1] hS hstep_le hnb hkb hco
                  (List.nodup_singleton _) (fun d => by simp) hc₁ (fun t => ?_) (by
                    dsimp only [relStep]; rw [hrat']; dsimp only [r] at h01 h12 h0 h1 h2 ⊢
                    simp only [h01, Bool.false_eq_true, ↓reduceIte]
                    simp only [h12, Bool.false_eq_true, ↓reduceIte]
                    simp only [h0, Bool.false_eq_true, ↓reduceIte]
                    simp only [h1, Bool.false_eq_true, ↓reduceIte]
                    simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact hex₁)
                have ht0 : t = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp t.isLt)
                subst ht0
                refine ⟨hk₁, fun j => by simpa using hdst₁ j.val j.isLt⟩
  -- Run `runRelBuilders` from `σ4`
  have hnb1234 : ∀ b, b < 12 ∨ 27 ≤ b → b ≠ 1 + shiftB → σ4.nMem b = σ_in.nMem b := by
    intro b hb hne
    rw [hnb4 b hne, hnb3 b (by omega) (by omega) (by omega) (by omega) (by omega),
      hnb2 b (by omega) (by omega) (by omega) (by omega) (by omega),
      hnb1 b (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hsrc4 : SrcOk σ4 :=
    ⟨by rw [hnb1234 2 (Or.inl (by decide)) (by decide), hlA_len],
     by rw [hnb1234 2 (Or.inl (by decide)) (by decide), hlB_len],
     fun t => by rw [hnb1234 3 (Or.inl (by decide)) (by decide)]; exact hlA_tups t,
     fun t => by rw [hnb1234 4 (Or.inl (by decide)) (by decide)]; exact hlB_tups t,
     by rw [hnb4 14 (by decide),
          hnb3 14 (by decide) (by decide) (by decide) (by decide) (by decide),
          hnb2 14 (by decide) (by decide) (by decide) (by decide) (by decide), hlX_len], fun t => by
       rw [hnb4 15 (by decide), hnb3 15 (by decide) (by decide) (by decide) (by decide) (by decide),
         hnb2 15 (by decide) (by decide) (by decide) (by decide) (by decide)]
       exact hlX_tups t, by rw [hnb4 19 (by decide),
          hnb3 19 (by decide) (by decide) (by decide) (by decide) (by decide), hlY_len], fun t => by
       rw [hnb4 20 (by decide), hnb3 20 (by decide) (by decide) (by decide) (by decide) (by decide)]
       exact hlY_tups t, by rw [hnb4 24 (by decide), hlZ_len],
     fun t => by rw [hnb4 25 (by decide)]; exact hlZ_tups t⟩
  rcases runRelBuilders L shiftR shiftB C_step (inst.A.card + inst.B.card) relStep db
      (fun _ _ => rfl) SrcOk (fun _ _ => True) hstep hrelStep_maxN hrelStep_maxK σ4 hsrc4
      (fun _ => trivial)
      (fun ri => by rw [hnb1234 _ (Or.inr (by omega)) (by omega)]; exact (hhi0 _ (by omega) _).1)
      (fun b hb a => ⟨by rw [hnb1234 _ (Or.inr (by omega)) (by omega)]
                         exact (hhi0 _ (by omega) a).1,
        by rw [hkm4, hkm3, hkm2, hkm1]; exact (hhi0 _ (by omega) a).2⟩)
      (fun ci => hconst4 ci.val ci.isLt)
      (fun r hr => by
        rw [hrg4 r (by omega), hnr3 r (by omega), hnr2 r (by omega), hnr1 r (by omega), hnr0 r])
      (fun r hr => by
        rw [hkr4, hkr3 r (by omega), hkr2 r (by omega), hkr1 r (by omega), hkr0 r]) with
    ⟨σ5, t5, hex5, ht5, hEnc_db⟩
  have hbuild : URAMExec opsB buildProg σ_in σ5 (t1 + (t2 + (t3 + (t4 + t5)))) :=
    .seq hex1 (.seq hex2 (.seq hex3 (.seq hex4 hex5)))
  rcases hA db (σ5.shiftedView shiftR shiftB) hEnc_db with
    ⟨σp_v, t_p, outs, hex_p, ht_p, htr, houts_nd, houts_mem⟩
  have hsh_p := hex_p.shift_from shiftR shiftB
  let σ6 := σ5.spliceShift shiftR shiftB σp_v
  have hview6 : σ6.shiftedView shiftR shiftB = σp_v := by
    ext r <;> simp [σ6, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
  rw [← hview6] at htr
  rcases enumPairsProg_exec A shiftR shiftB outLenBank outPairBank pos0 posLast
      (by omega) (by omega) (by omega) (by omega) (C_d * (1 + 1)) htr with
    ⟨σ7, t_e, hex_e, ht_e, hlen7, hpair7⟩
  -- Semantics: `(d, v) ∈ Q.ansEnum db ↔ v = 1 ∧ (d pos0, d posLast) ∈ inst.prod ∧ ∀ i, ...`
  rcases freePathSem Q hno hsjf w hlen hnd_w hw_ne hnot_adj hint_bound hadj_w pos0 posLast
      hpos0 hposLast inst with ⟨hsem_fwd, hsem_bwd⟩
  -- Bijection between `outs` and `inst.prod`
  let outsP : List (ℕ+ × ℕ+) := outs.map fun p => (p.1 pos0, p.1 posLast)
  have houtsP_nd : outsP.Nodup := by
    refine List.Nodup.map_on (fun q1 hq1 q2 hq2 heq => ?_) houts_nd
    rcases hsem_fwd q1.1 q1.2 ((houts_mem q1).mp hq1) with ⟨hv1, _, hd1⟩
    rcases hsem_fwd q2.1 q2.2 ((houts_mem q2).mp hq2) with ⟨hv2, _, hd2⟩
    have h0 : q1.1 pos0 = q2.1 pos0 := congrArg Prod.fst heq
    have hL : q1.1 posLast = q2.1 posLast := congrArg Prod.snd heq
    refine Prod.ext (funext fun i => ?_) (hv1.trans hv2.symm)
    rw [hd1 i, hd2 i, h0, hL]
  have houtsP_mem : ∀ p, p ∈ outsP ↔ p ∈ inst.prod := fun p => by
    simp only [outsP, List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (hsem_fwd q.1 q.2 ((houts_mem q).mp hq)).2.1
    · intro hp
      rcases hsem_bwd p hp with ⟨q, hq, hq_eq⟩
      exact ⟨q, (houts_mem q).mpr hq, hq_eq⟩
  have houts_card : outs.length = inst.prod.card := by
    have h1 : outsP.length = inst.prod.card := by
      rw [← List.toFinset_card_of_nodup houtsP_nd]; congr 1; ext p
      rw [List.mem_toFinset]; exact houtsP_mem p
    simpa [outsP] using h1
  have hdb_sz : db.size ≤ szMult * (inst.A.card + inst.B.card + 1) + Voc.consts.card :=
    mkBoolDb_size_le relSet (inst.A.card + inst.B.card + 1) fun r hr =>
      fpRelSet_card_le Q grp inst r hr
  refine ⟨σ7, (t1 + (t2 + (t3 + (t4 + t5)))) + (t_p + t_e),
    .seq hbuild (.seq hsh_p hex_e), ?_, outsP, by simp [outsP, hlen7], houtsP_nd, houtsP_mem,
    fun idx => ?_⟩
  · exact fp_time_arith ht1 ht2 ht3 ht4 ht5 hdb_sz ht_p (by rwa [houts_card] at ht_e)
  · have hlt : idx.val < outs.length := by simpa [outsP] using idx.isLt
    simpa [outsP] using hpair7 ⟨idx.val, hlt⟩

/-! ## 3. Main Free-Connex CQ Lower Bounds (`theo:cqNotIneq-free-connex-cde`,
  `thm:cq-semiring-lower-bound`) -/

/-- **Theorem (`theo:cqNotIneq-free-connex-cde`, lower-bound direction)**: Under the Sparse BMM,
Triangle Detection, and `(k, k+1)`-Hyperclique conjectures, every self-join-free inequality-free
CQ `Q` in `CDoLin` over `BoolSemiring` is free-connex. -/
public theorem theo_cqNotIneq_free_connex_cde_lower
    {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (L : VocLayout Voc) (Q : CQ arity C Voc)
    (hno : Q.HasNoIneq) (hsjf : Q.IsSelfJoinFree)
    (hBMM : SparseBMMConjecture) (hTri : TriangleDetectionConjecture)
    (hHyp : ∀ k (hk : 3 ≤ k), HypercliqueConjecture k hk)
    (hQ : CQEvalInCDOLIN opsB L Q) : Q.IsFreeConnex := by
  by_contra hnotfc
  by_cases hacyc : Q.IsAcyclic
  · rcases acyclic_not_freeConnex_has_freePath Q hacyc hnotfc with ⟨w, hw⟩
    exact freePathReduction L Q hno hsjf w hw hQ hBMM
  · rcases not_acyclic_dichotomy Q hacyc with ⟨l, hl, c, hc⟩ | ⟨K, hK⟩
    · exact triangleReduction L Q hno hsjf (triangleGadgetOfCycle Q hl c hc) hQ hTri
    · have hcard3 : 3 ≤ K.card := hK.2.1
      by_cases h3 : K.card = 3
      · exact triangleReduction L Q hno hsjf (triangleGadgetOfK3 Q K hK.2 h3) hQ hTri
      · exact hypercliqueReduction L Q hno hsjf K hK.2 (K.card - 1) (by omega) (by omega) hQ
          (hHyp (K.card - 1) (by omega))

/-- Every CQ consisting solely of inequality atoms is trivially free-connex (every bag has size 1,
so the primal graph has no edges). -/
public theorem CQ.HasOnlyIneq.isFreeConnex {R C : Type*} {arity : R → ℕ} [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} {Q : CQ arity C Voc} (honly : Q.HasOnlyIneq) :
    Q.IsFreeConnex := by
  have hno_edge : ∀ u v : Var,
      ¬ (primalGraph fun i : Fin Q.atoms.length => (Q.atoms[i]).vars).Adj u v := by
    rintro u v ⟨hne, i, hu, hv⟩
    have ha := honly Q.atoms[i] (List.getElem_mem _)
    dsimp only at hu hv
    cases hat : Q.atoms[i] with
    | rel _ _ => rw [hat] at ha; simp [CQAtom.isRel_eq] at ha
    | le x c =>
      rw [hat, CQAtom.vars_eq] at hu hv
      exact hne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)
  have hacyc : Q.IsAcyclic := by
    by_contra hna
    rcases not_acyclic_dichotomy Q hna with ⟨l, hl, c, hc⟩ | ⟨K, hK⟩
    · exact hno_edge _ _ ((hc.2.2 ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl (by
        simp [Nat.mod_eq_of_lt (show 1 < l by omega)])))
    · have h1 : 1 < K.card := by have := hK.2.1; omega
      rcases Finset.one_lt_card.mp h1 with ⟨u, hu, v, hv, hne⟩
      exact hno_edge u v (hK.2.2.1 u hu v hv hne)
  by_contra hnotfc
  rcases acyclic_not_freeConnex_has_freePath Q hacyc hnotfc with ⟨w, hlen, _, _, _, _, _, _, hadj⟩
  exact hno_edge _ _ (hadj 0 (by omega))

/-! ### Option-head vocabulary lift (guarantees a fresh head symbol for `Qrel`) -/

private def optArity {R : Type*} (arity : R → ℕ) (nRel : ℕ) : Option R → ℕ
  | some r => arity r
  | none => nRel

private def optVoc {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    (Voc : Vocab arity C) (nRel : ℕ) : Vocab (optArity arity nRel) C where
  rels := Voc.rels.image some
  consts := Voc.consts
  one_mem := Voc.one_mem

private def optAtom {R C : Type*} {arity : R → ℕ} (nRel : ℕ) :
    CQAtom arity C → CQAtom (optArity arity nRel) C
  | .rel r args => .rel (some r) args
  | .le x c => .le x c

private def optFormula {R C : Type*} {arity : R → ℕ} (nRel : ℕ) :
    FOFormula arity C → FOFormula (optArity arity nRel) C
  | .rel r args => .rel (some r) args
  | .le x c => .le x c
  | .and φ₁ φ₂ => .and (optFormula nRel φ₁) (optFormula nRel φ₂)
  | .or φ₁ φ₂ => .or (optFormula nRel φ₁) (optFormula nRel φ₂)
  | .ex x φ => .ex x (optFormula nRel φ)

private def optDb {K R C : Type*} [CommSemiring K] {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (nRel : ℕ) (db : Database K Voc) : Database K (optVoc Voc nRel) where
  constVal c hc := db.constVal c hc
  constVal_one := db.constVal_one
  relVal
    | some r, hr => db.relVal r (by
        rcases Finset.mem_image.mp hr with ⟨r', hr', heq⟩; cases heq; exact hr')
    | none, hr => absurd hr (by simp [optVoc])

private def optLayout {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (L : VocLayout Voc) (nRel : ℕ) : VocLayout (optVoc Voc nRel) where
  rels := L.rels.map some
  rels_nodup := L.rels_nodup.map (fun _ _ h => Option.some.inj h)
  rels_mem := fun r => by
    cases r with
    | none => simp [optVoc]
    | some r => simp [optVoc, L.rels_mem]
  consts := L.consts
  consts_nodup := L.consts_nodup
  consts_mem := L.consts_mem

private theorem optFormula_freeVars {R C : Type*} {arity : R → ℕ} (nRel : ℕ) :
    ∀ φ : FOFormula arity C, (optFormula nRel φ).freeVars = φ.freeVars
  | .rel _ _ => rfl
  | .le _ _ => rfl
  | .and φ₁ φ₂ => by simp [optFormula, FOFormula.freeVars, optFormula_freeVars nRel φ₁,
      optFormula_freeVars nRel φ₂]
  | .or φ₁ φ₂ => by simp [optFormula, FOFormula.freeVars, optFormula_freeVars nRel φ₁,
      optFormula_freeVars nRel φ₂]
  | .ex x φ => by simp [optFormula, FOFormula.freeVars, optFormula_freeVars nRel φ]

private theorem optFormula_eval {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (nRel : ℕ) (db : Database K Voc) :
    ∀ (φ : FOFormula arity C) (ν : Var → ℕ+),
      (optFormula nRel φ).eval (optDb nRel db) ν = φ.eval db ν
  | .rel r args, ν => by
    have hmem : (some r ∈ (optVoc Voc nRel).rels) ↔ r ∈ Voc.rels := by simp [optVoc]
    change (if hr' : some r ∈ (optVoc Voc nRel).rels then
        (optDb nRel db).relVal (some r) hr' (ν ∘ args) else 0) =
      (if hr : r ∈ Voc.rels then db.relVal r hr (ν ∘ args) else 0)
    by_cases hr : r ∈ Voc.rels
    · simp [hr, hmem.mpr hr, optDb]; rfl
    · simp [hr, mt hmem.mp hr]
  | .le x c, ν => by
    simp only [optFormula, FOFormula.eval_le]; rfl
  | .and φ₁ φ₂, ν => by
    simp only [optFormula, FOFormula.eval_and,
      optFormula_eval nRel db φ₁, optFormula_eval nRel db φ₂]
  | .or φ₁ φ₂, ν => by
    simp only [optFormula,
      FOFormula.eval_or, optFormula_eval nRel db φ₁, optFormula_eval nRel db φ₂]
  | .ex x φ, ν => by
    simp only [optFormula,
      FOFormula.eval_ex, optFormula_freeVars]
    split_ifs
    · exact finsum_congr fun d => optFormula_eval nRel db φ _
    · exact optFormula_eval nRel db φ ν

private def optCQ {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : CQ arity C Voc) (nRel : ℕ)
      : CQ (optArity arity nRel) C (optVoc Voc nRel) where
  head := some Q.head
  head_not_mem := by
    intro hm; rcases Finset.mem_image.mp hm with ⟨r, hr, heq⟩
    cases heq; exact Q.head_not_mem hr
  headVars := Q.headVars
  boundVars := Q.boundVars
  atoms := Q.atoms.map (optAtom nRel)
  atoms_nonempty := by simp [Q.atoms_nonempty]
  atoms_overVoc := fun a ha => by
    rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
    cases a₀ with
    | rel r args => exact Finset.mem_image.mpr ⟨r, Q.atoms_overVoc _ ha₀, rfl⟩
    | le x c => exact Q.atoms_overVoc _ ha₀
  headVars_eq_free := by
    have hbv : (Q.atoms.map (optAtom nRel)).foldr (fun a s => a.vars ∪ s) ∅ = Q.bodyVars := by
      rw [CQ.bodyVars_eq]; induction Q.atoms with
      | nil => rfl
      | cons a rest ih =>
        have hv : (optAtom nRel a).vars = a.vars := by cases a <;> rfl
        simp [hv, ih]
    change Finset.univ.image Q.headVars =
      (Q.atoms.map (optAtom nRel)).foldr (fun a s => a.vars ∪ s) ∅ \ Q.boundVars.toFinset
    rw [hbv]; exact Q.headVars_eq_free

private theorem optDb_size {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (nRel : ℕ) (db : Database K Voc) :
    (optDb nRel db).size = db.size := by
  rw [Database.size_eq]
  congr 1
  refine (Finset.sum_nbij
    (fun s : {r // r ∈ Voc.rels} =>
      (⟨some s.1, Finset.mem_image.mpr ⟨s.1, s.2, rfl⟩⟩ : {r // r ∈ (optVoc Voc nRel).rels}))
    ?_ ?_ ?_ ?_).symm
  · intro s _; exact Finset.mem_attach _ _
  · intro s₁ _ s₂ _ heq; exact Subtype.ext (Option.some.inj (congrArg Subtype.val heq))
  · intro t _
    rcases Finset.mem_image.mp t.2 with ⟨r, hr, hrt⟩
    exact ⟨⟨r, hr⟩, Finset.mem_attach _ _, Subtype.ext hrt⟩
  · intro s _; rfl

private theorem optCQ_ansEnum_eq {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc) (nRel : ℕ)
    (db : Database K Voc) :
    (optCQ Q nRel).ansEnum (optDb nRel db) = Q.ansEnum db := by
  have hatoms : ∀ as : List (CQAtom arity C),
      CQ.atomsFormula (as.map (optAtom nRel)) = optFormula nRel (CQ.atomsFormula as) := by
    intro as; induction as with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => cases a <;> rfl
      | cons b bs =>
        have ha : (optAtom nRel a).toFormula = optFormula nRel a.toFormula := by cases a <;> rfl
        simp only [List.map_cons,
          CQ.atomsFormula_cons_cons, optFormula, ha]
        rw [← List.map_cons, ih]
  have hex : ∀ (ys : List Var) (φ : FOFormula arity C),
      FOFormula.exList ys (optFormula nRel φ) = optFormula nRel (FOFormula.exList ys φ) := by
    intro ys φ; induction ys with
    | nil => rfl
    | cons y rest ih => simp [optFormula, ih]
  have hbody : (optCQ Q nRel).bodyFormula = optFormula nRel Q.bodyFormula := by
    simp only [CQ.bodyFormula_eq, optCQ, hatoms, hex]
  ext ⟨d, v⟩
  have hhead : (optCQ Q nRel).toFOQuery.evalHead (optDb nRel db) d = Q.toFOQuery.evalHead db d := by
    have h1 := FOQuery.evalHead_apply (optCQ Q nRel).toFOQuery (optDb nRel db) d
    have h2 := FOQuery.evalHead_apply Q.toFOQuery db d
    rw [h1, h2]
    split_ifs with h₁ h₂ h₂
    · change (optCQ Q nRel).bodyFormula.eval (optDb nRel db) _ = _
      rw [hbody, optFormula_eval]
      rfl
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · rfl
  change (optCQ Q nRel).toFOQuery.evalHead (optDb nRel db) d = v ∧ v ≠ 0 ↔
    Q.toFOQuery.evalHead db d = v ∧ v ≠ 0
  rw [hhead]

/-- **Theorem (`thm:cq-semiring-lower-bound`, Section 6.1 & Appendix B)**: Let `K` be any
nontrivial commutative semiring whose prime subsemiring is zero-sum-free, let `ops : URAMOps K`
have `ops.extraBin = []`, and let `Q` be a self-join-free, constant-disjoint CQ (with arbitrary
inequalities). Under `SparseBMMConjecture`, `TriangleDetectionConjecture`, and
`∀ k hk, HypercliqueConjecture k hk`, if `Eval(Q, Voc, K) ∈ CDoLin`, then `Q` is free-connex. -/
public theorem thm_cq_semiring_lower_bound
    {K R C : Type} [CommSemiring K] [Nontrivial K] (hzsf : HasZeroSumFreePrimeSubsemiring K)
    {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (hextra : ops.extraBin = []) (L : VocLayout Voc) (Q : CQ arity C Voc)
    (hsjf : Q.IsSelfJoinFree) (hcd : Q.IsConstantDisjoint)
    (hBMM : SparseBMMConjecture) (hTri : TriangleDetectionConjecture)
    (hHyp : ∀ k (hk : 3 ≤ k), HypercliqueConjecture k hk)
    (hQ : CQEvalInCDOLIN ops L Q) : Q.IsFreeConnex := by
  classical
  -- Step 1: reduce from `K` to `BoolSemiring`
  have hQB : CQEvalInCDOLIN opsB L Q :=
    prop_enumeration_of_bool_using_zsf_semiring hzsf ops hextra L Q hQ
  -- Step 2: handle pure-inequality CQs directly
  by_cases honly : Q.HasOnlyIneq
  · exact honly.isFreeConnex
  -- Step 3: lift to `Option R` so `none` is a fresh head symbol of arity `|relFvs|`
  let relFvs : List Var := ({x ∈ Q.freeVars | Q.IsCoveredVar x}).toList
  let nRel : ℕ := relFvs.length
  let Q' := optCQ Q nRel
  let L' := optLayout L nRel
  have hQ'_cdolin : CQEvalInCDOLIN opsB L' Q' := by
    rcases hQB with ⟨A, C_p, C_d, hA⟩
    refine ⟨A, C_p, C_d, fun db' σ_in hEnc' => ?_⟩
    -- Unlift `db'` back to `Database BoolSemiring Voc`
    let db : Database BoolSemiring Voc := {
      constVal := fun c hc => db'.constVal c hc
      constVal_one := db'.constVal_one
      relVal := fun r hr => db'.relVal (some r) (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
    }
    have hdb'_eq : db' = optDb nRel db := by
      cases db'; congr; funext r hr; cases r with
      | none => exact absurd hr (by simp [optVoc])
      | some r => rfl
    have hEnc : (Database.sparseEncoding L).Encodes db σ_in := by
      rcases hEnc' with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, ?_, h4, fun ri => ?_⟩
      · simpa [L', optLayout] using h3
      · let ri' : Fin L'.rels.length := ⟨ri.val, by simp [L', optLayout]⟩
        have hri := h5 ri'
        have hget : L'.rels[ri'] = some L.rels[ri] := by
          dsimp only [L', optLayout, ri']; exact List.getElem_map ..
        have htr : ∀ (r0 : Option R) (hr0 : r0 ∈ (optVoc Voc nRel).rels), r0 = some L.rels[ri] →
            (∃ ts : List (Fin (optArity arity nRel r0) → ℕ+),
              ts.Nodup ∧ (∀ d, d ∈ ts ↔ db'.relVal r0 hr0 d ≠ 0) ∧
              σ_in.nMem 2 ri.val = ts.length ∧
              ∀ t : Fin ts.length, σ_in.kMem (10 + ri.val) t.val = db'.relVal r0 hr0 ts[t] ∧
                ∀ j : Fin (optArity arity nRel r0),
                  σ_in.nMem (10 + ri.val) (t.val * optArity arity nRel r0 + j.val) =
                    (ts[t] j).val) →
            (∃ ts : List (Fin (arity L.rels[ri]) → ℕ+),
              ts.Nodup ∧ (∀ d, d ∈ ts ↔ db.relVal L.rels[ri]
                ((L.rels_mem _).mp (List.getElem_mem _)) d ≠ 0) ∧
              σ_in.nMem 2 ri.val = ts.length ∧
              ∀ t : Fin ts.length, σ_in.kMem (10 + ri.val) t.val =
                  db.relVal L.rels[ri] ((L.rels_mem _).mp (List.getElem_mem _)) ts[t] ∧
                ∀ j : Fin (arity L.rels[ri]),
                  σ_in.nMem (10 + ri.val) (t.val * arity L.rels[ri] + j.val) = (ts[t] j).val) := by
          rintro _ hr0 rfl h; exact h
        exact htr _ _ hget hri
    rcases hA db σ_in hEnc with ⟨σ₀, t_p, outs, hex, ht, htr, hnd, hmem⟩
    have hsz : db'.size = db.size := by rw [hdb'_eq, optDb_size]
    refine ⟨σ₀, t_p, outs, hex, ?_, htr, hnd, fun p => ?_⟩
    · change t_p ≤ C_p * (db'.size + 1); rw [hsz]; exact ht
    · have hp : p ∈ outs ↔ p ∈ Q.ansEnum db := hmem p
      rw [hdb'_eq, optCQ_ansEnum_eq]; exact hp
  have hrel_ne : (Q'.atoms.filter fun a => a.isRel) ≠ [] := by
    intro hemp
    apply honly; intro a ha
    have hmem' : optAtom nRel a ∈ Q'.atoms := List.mem_map.mpr ⟨a, ha, rfl⟩
    by_contra hne
    have htrue : (optAtom nRel a).isRel = true := by
      cases a with
      | rel _ _ => rfl
      | le _ _ => exact absurd rfl hne
    have := List.mem_filter.mpr ⟨hmem', htrue⟩
    rw [hemp] at this; exact List.not_mem_nil this
  let relAtoms := Q'.atoms.filter fun a => a.isRel
  let relBodyVars := relAtoms.foldr (fun a s => a.vars ∪ s) ∅
  have hcov_iff : ∀ x, Q'.IsCoveredVar x ↔ Q.IsCoveredVar x := fun x => by
    constructor
    · rintro ⟨a, ha, hrel, hx⟩
      rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
      refine ⟨a₀, ha₀, ?_, ?_⟩
      · cases a₀ <;> exact hrel
      · cases a₀ <;> exact hx
    · rintro ⟨a₀, ha₀, hrel, hx⟩
      refine ⟨optAtom nRel a₀, List.mem_map.mpr ⟨a₀, ha₀, rfl⟩, ?_, ?_⟩
      · cases a₀ <;> exact hrel
      · cases a₀ <;> exact hx
  have hfv_eq : Q'.freeVars = Q.freeVars := rfl
  have hrel_bv : ∀ x, x ∈ relBodyVars ↔ Q.IsCoveredVar x := fun x => by
    constructor
    · intro hx
      rcases mem_bodyVars_exists_atom hx with ⟨a, ha, hxa⟩
      rcases List.mem_filter.mp ha with ⟨ha', hrel⟩
      exact (hcov_iff x).mp ⟨a, ha', hrel, hxa⟩
    · intro hx
      rcases (hcov_iff x).mpr hx with ⟨a, ha, hrel, hxa⟩
      exact mem_foldr_vars_of_mem (List.mem_filter.mpr ⟨ha, hrel⟩) hxa
  let Qrel : CQ (optArity arity nRel) C (optVoc Voc nRel) := {
    head := none
    head_not_mem := by simp [optVoc]
    headVars := fun i => relFvs[i]
    boundVars := (relBodyVars \ {x ∈ Q.freeVars | Q.IsCoveredVar x}).toList
    atoms := relAtoms
    atoms_nonempty := hrel_ne
    atoms_overVoc := fun a ha => Q'.atoms_overVoc a (List.mem_filter.mp ha).1
    headVars_eq_free := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff, List.mem_toFinset,
        Finset.mem_toList, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩
        have hm := Finset.mem_toList.mp (List.getElem_mem i.isLt)
        rw [Finset.mem_filter] at hm
        exact ⟨(hrel_bv _).mpr hm.2, fun h => h.2 hm⟩
      · rintro ⟨hx, hnot⟩
        have hmem : x ∈ {y ∈ Q.freeVars | Q.IsCoveredVar y} := by
          by_contra hn; exact hnot ⟨hx, fun h => hn (Finset.mem_filter.mpr h)⟩
        rcases List.getElem_of_mem (Finset.mem_toList.mpr hmem) with ⟨k, hk, hkx⟩
        exact ⟨⟨k, hk⟩, hkx⟩
  }
  have hrel_part : IsRelPart Q' Qrel := ⟨List.Perm.refl _, fun x => by
    change x ∈ Finset.univ.image (fun i : Fin nRel => relFvs[i]) ↔ _
    rw [Finset.mem_image, hfv_eq, hcov_iff]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem i.isLt))
    · rintro ⟨h1, h2⟩
      rcases List.getElem_of_mem (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨h1, h2⟩))
        with ⟨k, hk, hkx⟩
      exact ⟨⟨k, hk⟩, Finset.mem_univ _, hkx⟩⟩
  have hcd' : Q'.IsConstantDisjoint := by
    constructor
    · intro x c hx hcov
      rcases List.mem_map.mp hx with ⟨ax, hax, hax_eq⟩
      cases ax with
      | rel _ _ => simp [optAtom] at hax_eq
      | le x' c' =>
        simp only [optAtom, CQAtom.le.injEq] at hax_eq
        rcases hax_eq with ⟨rfl, rfl⟩
        exact hcd.1 x' c' hax ((hcov_iff x').mp hcov)
    · intro x c y d hx hcov hy huncov hcd_eq
      rcases List.mem_map.mp hx with ⟨ax, hax, hax_eq⟩
      rcases List.mem_map.mp hy with ⟨ay, hay, hay_eq⟩
      cases ax with
      | rel _ _ => simp [optAtom] at hax_eq
      | le x' c' =>
        cases ay with
        | rel _ _ => simp [optAtom] at hay_eq
        | le y' d' =>
          simp only [optAtom, CQAtom.le.injEq] at hax_eq hay_eq
          rcases hax_eq with ⟨rfl, rfl⟩; rcases hay_eq with ⟨rfl, rfl⟩
          exact hcd.2 x' c' y' d' hax ((hcov_iff x').mp hcov) hay
            (fun h => huncov ((hcov_iff y').mpr h)) hcd_eq
  have hQrel_cdolin : CQEvalInCDOLIN opsB L' Qrel :=
    prop_ineq_enum_implies_relational_enum L' Q' Qrel hrel_part hcd' hQ'_cdolin
  have hQrel_no : Qrel.HasNoIneq := fun a ha => (List.mem_filter.mp ha).2
  have hQrel_sjf : Qrel.IsSelfJoinFree := by
    have hsyms : ∀ as : List (CQAtom arity C),
        ((as.map (optAtom nRel)).filter fun a => a.isRel).filterMap
          (fun a => match a with | .rel r _ => some r | .le _ _ => none) =
        (as.filterMap fun a => match a with | .rel r _ => some r | .le _ _ => none).map some := by
      intro as; induction as with
      | nil => rfl
      | cons a rest ih =>
        cases a with
        | rel r args =>
          simp only [List.map_cons, optAtom, List.filter_cons, CQAtom.isRel_eq, ↓reduceIte,
            List.filterMap_cons]
          exact congrArg (some r :: ·) ih
        | le x c =>
          simp only [List.map_cons, optAtom, List.filter_cons, CQAtom.isRel_eq,
            Bool.false_eq_true, ↓reduceIte, List.filterMap_cons]
          exact ih
    have hrel_eq : Qrel.relSymbols = Q.relSymbols.map some := by
      dsimp only [CQ.relSymbols_eq, Qrel, relAtoms, Q', optCQ]
      convert hsyms Q.atoms using 1
      · congr 1; funext a; cases a <;> rfl
      · rfl
    change Qrel.relSymbols.Nodup
    rw [hrel_eq]
    exact hsjf.map (fun _ _ h => Option.some.inj h)
  have hQrel_fc : Qrel.IsFreeConnex :=
    theo_cqNotIneq_free_connex_cde_lower L' Qrel hQrel_no hQrel_sjf hBMM hTri hHyp hQrel_cdolin
  have hQ'_fc : Q'.IsFreeConnex := (prop_free_connex_equivalence Q' Qrel hrel_part).mpr hQrel_fc
  -- Transport `Q'.IsFreeConnex` back to `Q.IsFreeConnex` (identical bags and free variables!)
  have hlen : Q'.atoms.length = Q.atoms.length := List.length_map ..
  let e : Fin Q'.atoms.length ≃ Fin Q.atoms.length := finCongr hlen
  let e1 : Fin (Q'.atoms.length + 1) ≃ Fin (Q.atoms.length + 1) := finCongr (by omega)
  have hbags : ∀ i : Fin Q'.atoms.length, (Q'.atoms[i]).vars = (Q.atoms[e i]).vars := fun i => by
    have hlt : i.val < Q.atoms.length := hlen ▸ i.isLt
    have hm : Q'.atoms[i] = optAtom nRel (Q.atoms[i.val]'hlt) := List.getElem_map ..
    have he_val : (e i).val = i.val := rfl
    rw [hm]
    change (optAtom nRel (Q.atoms[i.val]'hlt)).vars = (Q.atoms[(e i).val]).vars
    simp only [he_val]
    cases Q.atoms[i.val]'hlt <;> rfl
  have hhe : ∀ i : Fin (Q'.atoms.length + 1), Q'.headExtBags i = Q.headExtBags (e1 i) := fun i => by
    have he1_val : (e1 i).val = i.val := rfl
    dsimp only [CQ.headExtBags_eq, Fin.snoc, cast_eq]
    split_ifs with h1 h2 h2
    · exact hbags ⟨i.val, h1⟩
    · exfalso; omega
    · exfalso; omega
    · exact hfv_eq
  rcases hQ'_fc with ⟨⟨T, hT⟩, ⟨T', hT'⟩⟩
  refine ⟨⟨T.map e.toEmbedding, ?_⟩, ⟨T'.map e1.toEmbedding, ?_⟩⟩
  · rw [← isJoinTreeOn_iff_cq]
    have h := (isJoinTreeOn_iff_cq.mpr hT).mapEquiv e
    convert h using 1; funext j; exact (hbags (e.symm j)).symm.trans (by simp)
  · rw [← isJoinTreeOn_iff_cq]
    have h := (isJoinTreeOn_iff_cq.mpr hT').mapEquiv e1
    convert h using 1; funext j; exact (hhe (e1.symm j)).symm.trans (by simp)

/-- **Theorem (`theo:lower-bound-free-connex`, CQ body statement, Section 6.1)**: Self-join-free
constant-disjoint CQs in `CDoLin` over any nontrivial commutative semiring with zero-sum-free
prime subsemiring are free-connex under the three fine-grained complexity conjectures. -/
public theorem theo_lower_bound_free_connex_body
    {K R C : Type} [CommSemiring K] [Nontrivial K] (hzsf : HasZeroSumFreePrimeSubsemiring K)
    {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (hextra : ops.extraBin = []) (L : VocLayout Voc) (Q : CQ arity C Voc)
    (hsjf : Q.IsSelfJoinFree) (hcd : Q.IsConstantDisjoint)
    (hBMM : SparseBMMConjecture) (hTri : TriangleDetectionConjecture)
    (hHyp : ∀ k (hk : 3 ≤ k), HypercliqueConjecture k hk)
    (hQ : CQEvalInCDOLIN ops L Q) : Q.IsFreeConnex :=
  thm_cq_semiring_lower_bound hzsf ops hextra L Q hsjf hcd hBMM hTri hHyp hQ

end

end Papers.arxiv_2310_04118

