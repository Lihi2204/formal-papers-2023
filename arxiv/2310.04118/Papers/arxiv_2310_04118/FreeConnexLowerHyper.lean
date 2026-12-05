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
public import Papers.arxiv_2310_04118.FreeConnexSplit

import Mathlib.Tactic.Linarith


/-!
# Hyperclique Reduction for Free-Connex CQ Conditional Lower Bounds

Reduces `(k, k+1)`-Hyperclique detection (`k ≥ 3`) to `CDoLin` evaluation of any self-join-free
inequality-free CQ containing a minimal uncovered clique `K` of size `k + 1`.
-/

namespace Papers.arxiv_2310_04118

public section

local notation "opsB" => URAMOps.standard BoolSemiring

private noncomputable def hyperOmitOf {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : CQ arity C Voc) (K : Finset Var)
    (hK : IsMinUncoveredClique (fun i : Fin Q.atoms.length => (Q.atoms[i]).vars) K)
    {k : ℕ} (kv : Fin (k + 1) → Var) (hkv_surj : ∀ v ∈ K, ∃ i, kv i = v)
    (r : R) (args : Fin (arity r) → Var) (ha : CQAtom.rel r args ∈ Q.atoms) : Fin (k + 1) :=
  Classical.choose (show ∃ i0 : Fin (k + 1), ∀ j : Fin (arity r), args j ≠ kv i0 by
    rcases List.getElem_of_mem ha with ⟨idx, hidx, heq⟩
    by_contra hall; push Not at hall
    apply hK.2.2.1 ⟨idx, hidx⟩
    intro v hv
    rcases hkv_surj v hv with ⟨i, rfl⟩
    rcases hall i with ⟨j, hj⟩
    change kv i ∈ (Q.atoms[idx]'hidx).vars
    rw [heq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)

private theorem hyperOmitOf_spec {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : CQ arity C Voc) (K : Finset Var)
    (hK : IsMinUncoveredClique (fun i : Fin Q.atoms.length => (Q.atoms[i]).vars) K)
    {k : ℕ} (kv : Fin (k + 1) → Var) (hkv_surj : ∀ v ∈ K, ∃ i, kv i = v)
    (r : R) (args : Fin (arity r) → Var) (ha : CQAtom.rel r args ∈ Q.atoms)
    (j : Fin (arity r)) : args j ≠ kv (hyperOmitOf Q K hK kv hkv_surj r args ha) :=
  Classical.choose_spec (show ∃ i0 : Fin (k + 1), ∀ j : Fin (arity r), args j ≠ kv i0 by
    rcases List.getElem_of_mem ha with ⟨idx, hidx, heq⟩
    by_contra hall; push Not at hall
    apply hK.2.2.1 ⟨idx, hidx⟩
    intro v hv
    rcases hkv_surj v hv with ⟨i, rfl⟩
    rcases hall i with ⟨j, hj⟩
    change kv i ∈ (Q.atoms[idx]'hidx).vars
    rw [heq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩) j

private noncomputable def hyperProjTup {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : CQ arity C Voc) (K : Finset Var)
    (hK : IsMinUncoveredClique (fun i : Fin Q.atoms.length => (Q.atoms[i]).vars) K)
    {k : ℕ} (kv : Fin (k + 1) → Var) (hkv_surj : ∀ v ∈ K, ∃ i, kv i = v)
    (r : R) (args : Fin (arity r) → Var) (ha : CQAtom.rel r args ∈ Q.atoms)
    (h : Fin k → ℕ+) (j : Fin (arity r)) : ℕ+ := by
  classical
  let i0 := hyperOmitOf Q K hK kv hkv_surj r args ha
  exact if hm : ∃ m : Fin k, args j = kv (i0.succAbove m) then h (Classical.choose hm) else 1

private noncomputable def hyperRelSet {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : CQ arity C Voc) (hsjf : Q.IsSelfJoinFree) (K : Finset Var)
    (hK : IsMinUncoveredClique (fun i : Fin Q.atoms.length => (Q.atoms[i]).vars) K)
    {k : ℕ} (kv : Fin (k + 1) → Var) (hkv_surj : ∀ v ∈ K, ∃ i, kv i = v)
    (H : HypergraphInst k) (r : R) (_ : r ∈ Voc.rels) : Finset (Fin (arity r) → ℕ+) := by
  classical
  exact if hrat : (relAtomOf Q r).isSome then
    let args := (relAtomOf Q r).get hrat
    have ha : CQAtom.rel r args ∈ Q.atoms :=
      (relAtomOf_eq_some_iff Q hsjf r args).mp (Option.some_get hrat).symm
    if ∃ j : Fin (arity r), args j ∈ K then
      H.edges.image (hyperProjTup Q K hK kv hkv_surj r args ha)
    else {fun _ => 1}
  else ∅

private theorem hypercliqueReduction_sem {R C : Type} {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : CQ arity C Voc) (hno : Q.HasNoIneq) (hsjf : Q.IsSelfJoinFree)
    (K : Finset Var)
    (hK : IsMinUncoveredClique (fun i : Fin Q.atoms.length => (Q.atoms[i]).vars) K)
    {k : ℕ} (hk : 3 ≤ k) (kv : Fin (k + 1) → Var)
    (hkv_mem : ∀ i, kv i ∈ K) (hkv_inj : Function.Injective kv)
    (hkv_surj : ∀ v ∈ K, ∃ i, kv i = v) (H : HypergraphInst k) :
    (∃ p, p ∈ Q.ansEnum (mkBoolDb (hyperRelSet Q hsjf K hK kv hkv_surj H))) ↔
      H.hasHyperclique := by
  classical
  let omitOf := hyperOmitOf Q K hK kv hkv_surj
  let homit_spec := hyperOmitOf_spec Q K hK kv hkv_surj
  let projTup := hyperProjTup Q K hK kv hkv_surj
  let relSet := hyperRelSet Q hsjf K hK kv hkv_surj H
  let db : Database BoolSemiring Voc := mkBoolDb relSet
  constructor
  · rintro ⟨⟨d, val⟩, hp⟩
    rcases (cq_ansEnum_iff_exists_val Q hno db d val).mp hp with ⟨_, ν, _, hall⟩
    refine ⟨fun i => ν (kv i), fun i0 => ?_⟩
    rcases hK.2.2.2 (K.erase (kv i0)) (Finset.erase_ssubset (hkv_mem i0)) with ⟨idx, hsub⟩
    have ha : Q.atoms[idx] ∈ Q.atoms := List.getElem_mem _
    have hr_is : (Q.atoms[idx]).isRel = true := hno _ ha
    cases hat : Q.atoms[idx] with
    | le _ _ => rw [hat] at hr_is; simp [CQAtom.isRel_eq] at hr_is
    | rel r args =>
      have ha' : CQAtom.rel r args ∈ Q.atoms := hat ▸ ha
      have hr : r ∈ Voc.rels := Q.atoms_overVoc _ ha'
      have hrat : relAtomOf Q r = some args := (relAtomOf_eq_some_iff Q hsjf r args).mpr ha'
      have hsub' : K.erase (kv i0) ⊆ Finset.univ.image args := by
        simpa [hat, CQAtom.vars_eq] using hsub
      have hmem0 : kv (i0.succAbove ⟨0, by omega⟩) ∈ Finset.univ.image args :=
        hsub' (Finset.mem_erase.mpr ⟨fun h => Fin.succAbove_ne i0 _ (hkv_inj h), hkv_mem _⟩)
      rcases Finset.mem_image.mp hmem0 with ⟨j0, _, hj0⟩
      have hhit : ∃ j : Fin (arity r), args j ∈ K := ⟨j0, hj0 ▸ hkv_mem _⟩
      have homit_eq : omitOf r args ha' = i0 := by
        by_contra hne
        have hmem_om : kv (omitOf r args ha') ∈ Finset.univ.image args :=
          hsub' (Finset.mem_erase.mpr ⟨fun h => hne (hkv_inj h), hkv_mem _⟩)
        rcases Finset.mem_image.mp hmem_om with ⟨j, _, hj⟩
        exact homit_spec r args ha' j hj
      have h1 := hall r args hr ha'
      rw [mkBoolDb_relVal] at h1
      have hmem_rs : (fun j => ν (args j)) ∈ relSet r hr := by
        by_cases hm : (fun j => ν (args j)) ∈ relSet r hr
        · exact hm
        · simp [hm] at h1
      have hrat_some : (relAtomOf Q r).isSome = true := by simp [hrat]
      have hget : (relAtomOf Q r).get hrat_some = args := by simp [hrat]
      have hmem_img : (fun j => ν (args j)) ∈ H.edges.image (projTup r args ha') := by
        dsimp only [relSet, hyperRelSet] at hmem_rs
        rw [dite_eq_left hrat_some] at hmem_rs
        have hproj_eq : ∀ (a : Fin (arity r) → Var) (ha1 : CQAtom.rel r a ∈ Q.atoms),
            a = args → projTup r a ha1 = projTup r args ha' := by
          rintro _ _ rfl; rfl
        have h1' := hproj_eq ((relAtomOf Q r).get hrat_some)
          ((relAtomOf_eq_some_iff Q hsjf r _).mp (Option.some_get hrat_some).symm) hget
        dsimp only [projTup] at h1'
        simp only [hget, hhit, ↓reduceIte] at hmem_rs
        rwa [h1'] at hmem_rs
      rcases Finset.mem_image.mp hmem_img with ⟨h, hh, hfeq⟩
      have hEq : (fun m : Fin k => ν (kv (i0.succAbove m))) = h := funext fun m => by
        have hm_mem : kv (i0.succAbove m) ∈ Finset.univ.image args :=
          hsub' (Finset.mem_erase.mpr ⟨fun heq => Fin.succAbove_ne i0 m (hkv_inj heq), hkv_mem _⟩)
        rcases Finset.mem_image.mp hm_mem with ⟨j, _, hj⟩
        have hj_eq := congrFun hfeq j
        dsimp only [projTup, hyperProjTup] at hj_eq
        have hexm : ∃ m' : Fin k, args j = kv ((omitOf r args ha').succAbove m') :=
          ⟨m, hj.trans (by rw [homit_eq])⟩
        rw [dite_eq_left hexm] at hj_eq
        have hch : Classical.choose hexm = m := by
          have hspec : args j = kv (i0.succAbove (Classical.choose hexm)) :=
            (Classical.choose_spec hexm).trans
              (congrArg (fun a => kv (a.succAbove (Classical.choose hexm))) homit_eq)
          exact Fin.succAbove_right_injective (hkv_inj (hspec.symm.trans hj))
        rw [← hj, ← hj_eq, hch]
      rw [hEq]; exact hh
  · rintro ⟨v, hv⟩
    let ν : Var → ℕ+ := fun x =>
      if h : ∃ i : Fin (k + 1), kv i = x then v (Classical.choose h) else 1
    have hν_kv : ∀ i, ν (kv i) = v i := fun i => by
      have hex : ∃ j : Fin (k + 1), kv j = kv i := ⟨i, rfl⟩
      simp only [ν, hex, ↓reduceDIte]
      rw [hkv_inj (Classical.choose_spec hex)]
    refine ⟨(fun i => ν (Q.headVars i), 1),
      (cq_ansEnum_iff_exists_val Q hno db _ 1).mpr ⟨rfl, ν, fun _ => rfl, ?_⟩⟩
    intro r args hr ha
    have hrat : relAtomOf Q r = some args := (relAtomOf_eq_some_iff Q hsjf r args).mpr ha
    have hrat_some : (relAtomOf Q r).isSome = true := by simp [hrat]
    have hget : (relAtomOf Q r).get hrat_some = args := by simp [hrat]
    subst hget
    rw [mkBoolDb_relVal]
    suffices (fun j => ν ((relAtomOf Q r).get hrat_some j)) ∈ relSet r hr by simp [this]
    dsimp only [relSet, hyperRelSet]; rw [dite_eq_left hrat_some]
    split_ifs with hhit
    · let i0 := omitOf r ((relAtomOf Q r).get hrat_some) ha
      refine Finset.mem_image.mpr ⟨fun m => v (i0.succAbove m), hv i0, funext fun j => ?_⟩
      dsimp only [hyperProjTup]
      split_ifs with hm
      · have hspec := Classical.choose_spec hm
        conv_rhs => rw [hspec]
        rw [hν_kv]
      · dsimp only [ν]
        split_ifs with hx
        · exfalso
          let i := Classical.choose hx
          have hi : kv i = (relAtomOf Q r).get hrat_some j := Classical.choose_spec hx
          have hne : i ≠ i0 := fun heq =>
            homit_spec r ((relAtomOf Q r).get hrat_some) ha j (hi.symm.trans (heq ▸ rfl))
          rcases Fin.exists_succAbove_eq hne with ⟨m, hm'⟩
          exact hm ⟨m, hi.symm.trans (congrArg kv hm'.symm)⟩
        · rfl
    · rw [Finset.mem_singleton]; funext j; dsimp only [ν]
      split_ifs with hx
      · exfalso
        exact hhit ⟨j, (Classical.choose_spec hx) ▸ hkv_mem _⟩
      · rfl

/-- `(k, k+1)`-Hyperclique reduction: if a self-join-free inequality-free CQ `Q` has a minimal
uncovered clique `K` of size `k + 1` (`k ≥ 3`) and `CQEvalInCDOLIN opsB L Q`, then
`HypercliqueConjecture k hk` fails. -/
public theorem hypercliqueReduction {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (L : VocLayout Voc) (Q : CQ arity C Voc)
    (hno : Q.HasNoIneq) (hsjf : Q.IsSelfJoinFree)
    (K : Finset Var)
    (hK : IsMinUncoveredClique (fun i : Fin Q.atoms.length => (Q.atoms[i]).vars) K)
    (k : ℕ) (hk : 3 ≤ k) (hcard : K.card = k + 1)
    (hQ : CQEvalInCDOLIN opsB L Q) : ¬ HypercliqueConjecture k hk := by
  classical
  rcases hQ with ⟨A, C_p, C_d, hA⟩
  let e : Fin (k + 1) ≃ K := (K.equivFin.trans (finCongr hcard)).symm
  let kv : Fin (k + 1) → Var := fun i => (e i).val
  have hkv_mem : ∀ i, kv i ∈ K := fun i => (e i).property
  have hkv_inj : Function.Injective kv := fun i j h => e.injective (Subtype.ext h)
  have hkv_surj : ∀ v ∈ K, ∃ i, kv i = v := fun v hv =>
    ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩
  let omitOf := hyperOmitOf Q K hK kv hkv_surj
  let projTup := hyperProjTup Q K hK kv hkv_surj
  let slotOf : ∀ (r : R) (args : Fin (arity r) → Var), CQAtom.rel r args ∈ Q.atoms →
      (Fin (arity r) → Option ℕ) := fun r args ha j =>
    let i0 := omitOf r args ha
    if h : ∃ m : Fin k, args j = kv (i0.succAbove m) then some (Classical.choose h).val else none
  let maxAr := L.rels.foldl (fun acc r => max acc (arity r)) 1
  have har_le : ∀ ri : Fin L.rels.length, arity L.rels[ri] ≤ maxAr :=
    fun ri => (maxAr_bound arity L.rels 1).2 L.rels[ri] (List.getElem_mem _)
  let scratchBase : Fin L.rels.length → ℕ := fun ri => 20 + ri.val * (maxAr + 2)
  let shiftR : ℕ := 20
  let shiftB : ℕ := 20 + L.rels.length * (maxAr + 2) + 5
  let relStep : Fin L.rels.length → URAMStmt := fun ri =>
    let r := L.rels[ri]
    if hrat : (relAtomOf Q r).isSome then
      let args := (relAtomOf Q r).get hrat
      have ha : CQAtom.rel r args ∈ Q.atoms :=
        (relAtomOf_eq_some_iff Q hsjf r args).mp (Option.some_get hrat).symm
      if ∃ j : Fin (arity r), args j ∈ K then
        URAMStmt.seqList [
          projectBankProg 2 0 3 k (scratchBase ri) 0 (scratchBase ri + 1) (arity r) false
            (slotOf r args ha),
          dedupTuplesProg (arity r) (scratchBase ri) 0 (scratchBase ri + 1)
            (scratchBase ri) 1 ((10 + ri.val) + shiftB) (scratchBase ri + 2),
          copyNWordProg (scratchBase ri) 1 (2 + shiftB) ri.val,
          fillKOnesProg (2 + shiftB) ri.val ((10 + ri.val) + shiftB)
        ]
      else
        fillSingletonOnesProg (2 + shiftB) ri.val ((10 + ri.val) + shiftB) (arity r)
    else .skip
  let buildProg : URAMStmt := .seq (fillConstOnesProg (1 + shiftB) L.consts.length)
    (URAMStmt.seqList ((List.finRange L.rels.length).map relStep))
  let fullProg : URAMStmt := .seq buildProg (.seq (A.preproc.shift shiftR shiftB)
    (enumFirstProg A shiftR shiftB 0))
  have hrelStep_valid : ∀ ri, (relStep ri).Valid opsB := fun ri => by
    dsimp only [relStep]; split_ifs
    · exact ⟨projectBankProg_valid .., dedupTuplesProg_valid opsB ..,
        copyNWordProg_valid opsB .., fillKOnesProg_valid ..⟩
    · exact fillSingletonOnesProg_valid ..
    · trivial
  have hfull_valid : fullProg.Valid opsB :=
    ⟨⟨fillConstOnesProg_valid ..,
      URAMStmt.seqList_valid opsB fun t ht => by
        rcases List.mem_map.mp ht with ⟨ri, _, rfl⟩; exact hrelStep_valid ri⟩,
      URAMStmt.shift_valid shiftR shiftB A.preproc_valid, enumFirstProg_valid A ..⟩
  have hrelStep_maxN : ∀ ri, (relStep ri).maxDstNReg ≤ shiftR := fun ri => by
    dsimp only [relStep]; split_ifs
    · apply seqList_maxDstNReg_le; intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact le_trans (projectBankProg_maxDstNReg ..) (by omega)
      · exact le_trans (dedupTuplesProg_maxDstNReg ..) (by omega)
      · exact le_trans (copyNWordProg_maxDstNReg ..) (by omega)
      · exact le_trans (fillKOnesProg_maxDstNReg ..) (by omega)
    · exact le_trans (fillSingletonOnesProg_maxDstNReg ..) (by omega)
    · rw [URAMStmt.maxDstNReg_skip]; omega
  have hrelStep_maxK : ∀ ri, (relStep ri).maxDstKReg ≤ shiftR := fun ri => by
    dsimp only [relStep]; split_ifs
    · apply seqList_maxDstKReg_le; intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact le_trans (projectBankProg_maxDstKReg ..) (by omega)
      · exact le_trans (dedupTuplesProg_maxDstKReg ..) (by omega)
      · exact le_trans (copyNWordProg_maxDstKReg ..) (by omega)
      · exact le_trans (fillKOnesProg_maxDstKReg ..) (by omega)
    · exact le_trans (fillSingletonOnesProg_maxDstKReg ..) (by omega)
    · rw [URAMStmt.maxDstKReg_skip]; omega
  let C_step := 40 * maxAr + 80
  let szMult := ∑ s ∈ Voc.rels.attach, (arity s.1 + 1)
  let C_tot := 4 * L.consts.length + L.rels.length * C_step +
    C_p * (szMult + Voc.consts.card + 2) + 2 * C_d + 30
  intro hconj; apply hconj
  refine ⟨fullProg, C_tot, 0, hfull_valid, fun H σ_in hEnc => ?_⟩
  rcases hEnc with ⟨hnr0, hkr0, hhi0, lH, hlH_nd, hlH_mem, hlH_len, hlH_tups⟩
  have hlH_card : lH.length = H.edges.card := by
    rw [← List.toFinset_card_of_nodup hlH_nd]; congr 1; ext x
    rw [List.mem_toFinset]; exact hlH_mem x
  let relSet := hyperRelSet Q hsjf K hK kv hkv_surj H
  let db : Database BoolSemiring Voc := mkBoolDb relSet
  rcases fillConstOnesProg_exec (1 + shiftB) L.consts.length σ_in with
    ⟨σ1, t1, hex1, ht1, hkm1, hkr1, hrg1, hnb1, hconst1⟩
  let SrcOk : URAMState BoolSemiring → Prop := fun τ =>
    τ.nMem 2 0 = lH.length ∧
    ∀ (t : Fin lH.length) (j : Fin k), τ.nMem 3 (t.val * k + j.val) = (lH[t] j).val
  let ScratchZero : Fin L.rels.length → URAMState BoolSemiring → Prop := fun ri τ =>
    ∀ off < maxAr + 2, ∀ a, τ.nMem (scratchBase ri + off) a = 0
  have hscr_disj : ∀ (ri ri' : Fin L.rels.length), ri ≠ ri' →
      ∀ o1 < maxAr + 2, ∀ o2 < maxAr + 2, scratchBase ri + o1 ≠ scratchBase ri' + o2 := by
    intro ri ri' hne o1 ho1 o2 ho2 heq
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · have : (ri.val + 1) * (maxAr + 2) ≤ ri'.val * (maxAr + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; dsimp only [scratchBase] at heq; omega
    · have : (ri'.val + 1) * (maxAr + 2) ≤ ri.val * (maxAr + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; dsimp only [scratchBase] at heq; omega
  have hscr_lt_sh : ∀ (ri : Fin L.rels.length) (o : ℕ), o < maxAr + 2 →
      scratchBase ri + o < shiftB := by
    intro ri o ho
    have : (ri.val + 1) * (maxAr + 2) ≤ L.rels.length * (maxAr + 2) :=
      Nat.mul_le_mul_right _ ri.isLt
    rw [Nat.add_mul, Nat.one_mul] at this; dsimp only [scratchBase, shiftB]; omega
  have hstep : ∀ (ri : Fin L.rels.length) (τ : URAMState BoolSemiring),
      SrcOk τ → ScratchZero ri τ → τ.nMem (2 + shiftB) ri.val = 0 →
      (∀ b ≥ 10 + L.rels.length, ∀ a, τ.nMem (b + shiftB) a = 0 ∧ τ.kMem (b + shiftB) a = 0) →
      (∀ ci : Fin L.consts.length, τ.nMem (1 + shiftB) ci.val = 1) →
      ∃ τ₁ t₁, URAMExec opsB (relStep ri) τ τ₁ t₁ ∧ t₁ ≤ C_step * (H.edges.card + 1) ∧
        SrcOk τ₁ ∧
        (∀ ri' : Fin L.rels.length, ri' ≠ ri → ScratchZero ri' τ → ScratchZero ri' τ₁) ∧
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
           ∀ t : Fin ts.length,
             τ₁.kMem ((10 + ri.val) + shiftB) t.val = db.relVal r hr ts[t] ∧
             ∀ j : Fin (arity r),
               τ₁.nMem ((10 + ri.val) + shiftB) (t.val * arity r + j.val) = (ts[t] j).val) := by
    intro ri τ ⟨h20, h3⟩ hscr hcnt_ri hhi hc
    let r := L.rels[ri]
    have hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem _)
    have har_ri : arity r ≤ maxAr := har_le ri
    dsimp only [relStep]
    by_cases hrat : (relAtomOf Q r).isSome
    · rw [dite_eq_left hrat]
      let args := (relAtomOf Q r).get hrat
      have ha : CQAtom.rel r args ∈ Q.atoms :=
        (relAtomOf_eq_some_iff Q hsjf r args).mp (Option.some_get hrat).symm
      by_cases hhit : ∃ j : Fin (arity r), args j ∈ K
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hhit)]
        rcases hhit with ⟨j0, hj0⟩
        have har_pos : 0 < arity r := Nat.lt_of_le_of_lt (Nat.zero_le _) j0.isLt
        have hsb_lt0 := hscr_lt_sh ri 0 (by omega)
        have hsb_lt1 := hscr_lt_sh ri 1 (by omega)
        rcases projectBankProg_exec 2 0 3 k (scratchBase ri) 0 (scratchBase ri + 1) (arity r)
            false (slotOf r args ha) (by omega) (by dsimp only [scratchBase]; omega)
            (by dsimp only [scratchBase]; omega) τ with
          ⟨τ1, tp, hexp, htp, _, _, hnb1, _, hkm1, _, hcnt1, _, hdst1⟩
        have hkm1' : τ1.kMem = τ.kMem := hkm1 rfl
        rw [h20] at htp hcnt1 hdst1
        let rawList : List (Fin (arity r) → ℕ+) := lH.map (projTup r args ha)
        have hcnt1' : τ1.nMem (scratchBase ri) 0 = rawList.length := by
          rw [hcnt1]; simp [rawList]
        have htups1 : ∀ (t : Fin rawList.length) (j : Fin (arity r)),
            τ1.nMem (scratchBase ri + 1) (t.val * arity r + j.val) = (rawList[t] j).val := by
          intro t j
          have ht_lt : t.val < lH.length := by simpa [rawList] using t.isLt
          rw [hdst1 t.val ht_lt j]
          simp only [Fin.getElem_fin, rawList, List.getElem_map]
          dsimp only [slotOf, projTup, hyperProjTup]
          split_ifs with hm
          · exact h3 ⟨t.val, ht_lt⟩ (Classical.choose hm)
          · rfl
        rcases dedupTuplesProg_exec opsB har_pos (scratchBase ri) 0 (scratchBase ri + 1)
            (scratchBase ri) 1 ((10 + ri.val) + shiftB) (scratchBase ri + 2)
            (by omega) (by omega) (by omega)
            (fun j hj => by omega)
            (fun j hj => by have := hscr_lt_sh ri (2 + j) (by omega); omega)
            (fun j hj => by omega)
            rawList τ1 hcnt1' htups1 (fun j hj a => by
              rw [hnb1 _ (by omega) (by omega)]
              have := hscr (2 + j) (by omega) a
              simpa [Nat.add_assoc] using this) with
          ⟨τ2, td, outs, hexd, htd, hkm2, _, hnb2, hout_nd, hout_mem, hcnt2, hout_tups⟩
        rcases copyNWordProg_exec opsB (scratchBase ri) 1 (2 + shiftB) ri.val τ2 with
          ⟨τ3, hexc, hkm3, hnb3, hco3, hc3⟩
        have hc3' : τ3.nMem (2 + shiftB) ri.val = outs.length := hc3.trans hcnt2
        rcases fillKOnesProg_exec (2 + shiftB) ri.val ((10 + ri.val) + shiftB) τ3 with
          ⟨τ4, tk, hexk, htk, hnm4, _, _, hkb4, hk4⟩
        rw [hc3'] at htk hk4
        have hout_len_le : outs.length ≤ lH.length := by
          have hsub : outs.toFinset ⊆ rawList.toFinset := fun x hx => by
            rw [List.mem_toFinset] at hx ⊢; exact (hout_mem x).mp hx
          calc outs.length = outs.toFinset.card := (List.toFinset_card_of_nodup hout_nd).symm
            _ ≤ rawList.toFinset.card := Finset.card_le_card hsub
            _ ≤ rawList.length := List.toFinset_card_le _
            _ = lH.length := by simp [rawList]
        have hnm_other : ∀ b, b ≠ 2 + shiftB → b ≠ (10 + ri.val) + shiftB →
            (∀ o < maxAr + 2, b ≠ scratchBase ri + o) → τ4.nMem b = τ.nMem b := fun b h1 h2 ho => by
          rw [hnm4, hnb3 b h1, hnb2 b (ho 0 (by omega)) h2 (fun j hj => by
                have := ho (2 + j) (by omega); omega),
            hnb1 b (ho 0 (by omega)) (ho 1 (by omega))]
        have hkm_other : ∀ b ≠ (10 + ri.val) + shiftB, τ4.kMem b = τ.kMem b := fun b hb => by
          rw [hkb4 b hb, hkm3, hkm2, hkm1']
        have hcnt_other : ∀ a ≠ ri.val, τ4.nMem (2 + shiftB) a = τ.nMem (2 + shiftB) a := by
          intro a ha'
          rw [hnm4, hco3 a ha', hnb2 (2 + shiftB) (by omega) (by omega)
            (fun j hj => by have := hscr_lt_sh ri (2 + j) (by omega); omega),
            hnb1 (2 + shiftB) (by omega) (by omega)]
        have hrs_img : relSet r hr = H.edges.image (projTup r args ha) := by
          dsimp only [relSet, hyperRelSet]
          rw [dite_eq_left hrat, ite_eq_left_of_eq_true _ _ (eq_true ⟨j0, hj0⟩)]
        have hrel_mem_iff : ∀ d, d ∈ outs ↔ db.relVal r hr d ≠ 0 := fun d => by
          rw [hout_mem, mkBoolDb_relVal, hrs_img]
          simp only [rawList, List.mem_map]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hm : projTup r args ha x ∈ H.edges.image (projTup r args ha) :=
              Finset.mem_image.mpr ⟨x, (hlH_mem x).mp hx, rfl⟩
            rw [ite_eq_left hm]; exact one_ne_zero
          · intro hne
            split_ifs at hne with hm
            · rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
              exact ⟨x, (hlH_mem x).mpr hx, rfl⟩
            · exact absurd rfl hne
        have hfull_exec : URAMExec opsB (URAMStmt.seqList [
            projectBankProg 2 0 3 k (scratchBase ri) 0 (scratchBase ri + 1) (arity r) false
              (slotOf r args ha),
            dedupTuplesProg (arity r) (scratchBase ri) 0 (scratchBase ri + 1)
              (scratchBase ri) 1 ((10 + ri.val) + shiftB) (scratchBase ri + 2),
            copyNWordProg (scratchBase ri) 1 (2 + shiftB) ri.val,
            fillKOnesProg (2 + shiftB) ri.val ((10 + ri.val) + shiftB)])
            τ τ4 (tp + (td + (4 + tk))) :=
          .seq hexp (.seq hexd (.seq hexc hexk))
        have htime_le : tp + (td + (4 + tk)) ≤ C_step * (H.edges.card + 1) := by
          have hrl : rawList.length = H.edges.card := by simp [rawList, hlH_card]
          rw [hlH_card] at htp hout_len_le
          rw [hrl] at htd
          have h1 : (6 * arity r + 12) * (H.edges.card + 1) ≤
              (6 * maxAr + 12) * (H.edges.card + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : (30 * arity r + 30) * (H.edges.card + 1) ≤
              (30 * maxAr + 30) * (H.edges.card + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          dsimp only [C_step]; nlinarith
        refine ⟨τ4, tp + (td + (4 + tk)), hfull_exec, htime_le,
          ⟨by rw [hnm_other 2 (by omega) (by omega) (fun o _ => by dsimp only [scratchBase]; omega),
                h20],
           fun t j => by
            rw [hnm_other 3 (by omega) (by omega) (fun o _ => by dsimp only [scratchBase]; omega)]
            exact h3 t j⟩,
          fun ri' hne' hscr' o ho a => by
            have hlt' := hscr_lt_sh ri' o ho
            rw [hnm_other _ (by omega) (by omega)
              (fun o1 ho1 => (hscr_disj ri ri' hne'.symm o1 ho1 o ho).symm)]
            exact hscr' o ho a,
          fun b hb a =>
            ⟨by rw [hnm_other _ (by omega) (by omega)
                  (fun o ho => by have := hscr_lt_sh ri o ho; omega)]
                exact (hhi b hb a).1,
             by rw [hkm_other _ (by omega)]; exact (hhi b hb a).2⟩,
          fun ci => by
            rw [hnm_other _ (by omega) (by omega)
              (fun o ho => by have := hscr_lt_sh ri o ho; omega)]
            exact hc ci,
          fun ri' hne' => ⟨hcnt_other ri'.val (fun h => hne' (Fin.ext h)),
            hnm_other _ (by omega) (fun h => hne' (Fin.ext (by omega)))
              (fun o ho => by have := hscr_lt_sh ri o ho; omega),
            hkm_other _ (fun h => hne' (Fin.ext (by omega)))⟩,
          outs, hout_nd, hrel_mem_iff, by rw [hnm4, hc3'], fun t => ?_⟩
        refine ⟨?_, fun j => ?_⟩
        · rw [hk4 t.val t.isLt]
          have hne := (hrel_mem_iff outs[t]).mp (List.getElem_mem _)
          exact ((BoolSemiring.eq_zero_or_eq_one _).resolve_left hne).symm
        · rw [hnm4, hnb3 _ (by omega)]
          exact hout_tups t j
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hhit)]
        have hrs : relSet r hr = {fun _ => 1} := by
          dsimp only [relSet, hyperRelSet]
          rw [dite_eq_left hrat, ite_eq_right_of_eq_false _ _ (eq_false hhit)]
        rcases fillSingletonOnesProg_exec (2 + shiftB) ri.val ((10 + ri.val) + shiftB)
            (arity r) (by omega) τ with
          ⟨τ₁, t₁, hex₁, ht₁, _, _, hnb₁, hkb₁, hco₁, hc₁, hk₁, hdst₁⟩
        refine ⟨τ₁, t₁, hex₁, by dsimp only [C_step]; nlinarith,
          ⟨by rw [hnb₁ 2 (by omega) (by omega), h20],
           fun t j => by rw [hnb₁ 3 (by omega) (by omega)]; exact h3 t j⟩,
          fun ri' hne' hscr' o ho a => by
            have := hscr_lt_sh ri' o ho
            rw [hnb₁ _ (by omega) (by omega)]; exact hscr' o ho a,
          fun b hb a => ⟨by rw [hnb₁ _ (by omega) (by omega)]; exact (hhi b hb a).1,
            by rw [hkb₁ _ (by omega)]; exact (hhi b hb a).2⟩,
          fun ci => by rw [hnb₁ _ (by omega) (by omega)]; exact hc ci,
          fun ri' hne' => ⟨hco₁ ri'.val (fun h => hne' (Fin.ext h)),
            hnb₁ _ (by omega) (fun h => hne' (Fin.ext (by omega))),
            hkb₁ _ (by omega)⟩,
          [fun _ => 1], List.nodup_singleton _,
          fun d => by
            change d ∈ [fun _ => 1] ↔ (mkBoolDb relSet).relVal r hr d ≠ 0
            rw [mkBoolDb_relVal, hrs]
            simp only [List.mem_singleton, Finset.mem_singleton, ne_eq, ite_eq_right_iff,
              one_ne_zero, imp_false, Decidable.not_not]
            exact Iff.rfl,
          hc₁, fun t => ?_⟩
        have ht0 : t = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp t.isLt)
        subst ht0
        refine ⟨by
          change τ₁.kMem ((10 + ri.val) + shiftB) 0 = (mkBoolDb relSet).relVal r hr (fun _ => 1)
          rw [hk₁, mkBoolDb_relVal, hrs]; simp, fun j => ?_⟩
        simpa using hdst₁ j.val j.isLt
    · rw [dite_eq_right hrat]
      have hrs : relSet r hr = ∅ := by
        dsimp only [relSet, hyperRelSet]; rw [dite_eq_right hrat]
      refine ⟨τ, 0, .skip τ, Nat.zero_le _, ⟨h20, h3⟩, fun _ _ h => h,
        hhi, hc, fun _ _ => ⟨rfl, rfl, rfl⟩, [], List.nodup_nil,
        fun d => by
          change d ∈ [] ↔ (mkBoolDb relSet).relVal r hr d ≠ 0
          rw [mkBoolDb_relVal, hrs]; simp,
        hcnt_ri, fun t => nomatch t⟩
  rcases runRelBuilders L shiftR shiftB C_step H.edges.card relStep db (fun _ _ => rfl)
      SrcOk ScratchZero hstep hrelStep_maxN hrelStep_maxK σ1
      ⟨by rw [hnb1 2 (by omega), hlH_len],
       fun t j => by rw [hnb1 3 (by omega)]; exact hlH_tups t j⟩
      (fun ri o ho a => by
        have := hscr_lt_sh ri o ho
        rw [hnb1 _ (by omega)]; exact (hhi0 _ (by dsimp only [scratchBase]; omega) a).1)
      (fun ri => by rw [hnb1 _ (by omega)]; exact (hhi0 _ (by omega) ri.val).1)
      (fun b hb a => ⟨by rw [hnb1 _ (by omega)]; exact (hhi0 _ (by omega) a).1,
        by rw [hkm1]; exact (hhi0 _ (by omega) a).2⟩)
      (fun ci => hconst1 ci.val ci.isLt)
      (fun r hr => by rw [hrg1 r (by omega), hnr0 r])
      (fun r _ => by rw [hkr1, hkr0 r]) with
    ⟨σ2, t2, hex2, ht2, hEnc_db⟩
  have hbuild : URAMExec opsB buildProg σ_in σ2 (t1 + t2) := .seq hex1 hex2
  rcases hA db (σ2.shiftedView shiftR shiftB) hEnc_db with
    ⟨σp_v, t_p, outs, hex_p, ht_p, htr, _, hmem⟩
  have hsh_p := hex_p.shift_from shiftR shiftB
  let σ3 := σ2.spliceShift shiftR shiftB σp_v
  have hview3 : σ3.shiftedView shiftR shiftB = σp_v := by
    ext r <;> simp [σ3, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
  rw [← hview3] at htr
  rcases enumFirstProg_exec A shiftR shiftB 0 (C_d * (1 + 1)) (by omega) htr with
    ⟨σ4, t_e, hex_e, ht_e, hans_nz⟩
  have hans_iff : σ4.nReg 0 ≠ 0 ↔ ∃ p, p ∈ Q.ansEnum db := by
    rw [hans_nz]
    constructor
    · intro hne
      cases outs with
      | nil => exact absurd rfl hne
      | cons p _ => exact ⟨p, (hmem p).mp List.mem_cons_self⟩
    · rintro ⟨p, hp⟩ hnil
      have := (hmem p).mpr hp; rw [hnil] at this; exact List.not_mem_nil this
  have hsem : (∃ p, p ∈ Q.ansEnum db) ↔ H.hasHyperclique :=
    hypercliqueReduction_sem Q hno hsjf K hK hk kv hkv_mem hkv_inj hkv_surj H
  have hdb_sz : db.size ≤ szMult * (H.edges.card + 1) + Voc.consts.card := by
    refine mkBoolDb_size_le relSet (H.edges.card + 1) fun r hr => ?_
    dsimp only [relSet, hyperRelSet]; split_ifs
    · exact le_trans Finset.card_image_le (by omega)
    · simp
    · simp
  refine ⟨σ4, (t1 + t2) + (t_p + t_e), .seq hbuild (.seq hsh_p hex_e), ?_, hans_iff.trans hsem⟩
  have hsz_le : db.size + 1 ≤ (szMult + Voc.consts.card + 2) * (H.edges.card + 1) := by
    have hmul : (szMult + Voc.consts.card + 2) * (H.edges.card + 1) =
        szMult * (H.edges.card + 1) + Voc.consts.card * (H.edges.card + 1) +
        2 * (H.edges.card + 1) := by simp only [Nat.add_mul]
    have hvc : Voc.consts.card ≤ Voc.consts.card * (H.edges.card + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have htp_le : t_p ≤ C_p * (szMult + Voc.consts.card + 2) * (H.edges.card + 1) := by
    calc t_p ≤ C_p * (db.size + 1) := ht_p
      _ ≤ C_p * ((szMult + Voc.consts.card + 2) * (H.edges.card + 1)) :=
          Nat.mul_le_mul_left _ hsz_le
      _ = _ := (Nat.mul_assoc ..).symm
  dsimp only [C_tot]; nlinarith


end

end Papers.arxiv_2310_04118
