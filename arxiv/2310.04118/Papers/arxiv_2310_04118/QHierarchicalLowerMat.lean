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

public import Papers.arxiv_2310_04118.QHierarchicalLowerCQ
public import Papers.arxiv_2310_04118.FreeConnexLowerMat
public import Papers.arxiv_2310_04118.QHierarchicalCQ
public import Papers.arxiv_2310_04118.QHierarchicalCombine

/-!
# Dynamic Maintenance Lower Bound for `conj-MATLANG` (`theo:lower-bound-q-hierarchical-matrix`)

This module proves the conditional dynamic-maintenance lower bound for `conj-MATLANG` queries
(Section 6.2 `cor:lower-bound-qh-matrix` and Appendix C `theo:lower-bound-q-hierarchical-matrix`):
under the OMv conjecture (`OMvConjecture`), over any nontrivial commutative semiring `K` with a
zero-sum-free prime subsemiring (`ops.extraBin = []`), any `conj-MATLANG` query `mQ` with guarded
dimensions (`mQ.HasGuardedDims`) and no repeated matrix symbols (`mQ.NoRepeatMat`) that is
dynamically maintainable (`MatMaintainable ops LM mQ`) is equivalent over every commutative semiring
to a `qh-MATLANG` query `mQ'`.

## Main Results
- `toMatInstance_applyUpdate`: single-tuple database updates over `esVoc Sch H` commute with
  `(esEncBase Sch hH).toMatInstance` unconditionally (including out-of-bounds tuples).
- `matMaintainable_to_cqMaintainable`: transfers `MatMaintainable ops LM mQ` to
  `CQMaintainable ops (esLayout LM mQ.head) 2 hmax Q'` for the covered domain-bound completion `Q'`.
- `theo_lower_bound_q_hierarchical_matrix` / `cor_lower_bound_qh_matrix`: conditional `qh-MATLANG`
  completeness under `OMvConjecture`.
-/

namespace Papers.arxiv_2310_04118

public section

section MatDynLower

variable {K M S : Type} [CommSemiring K] [DecidableEq M] [DecidableEq S]

/-! ## 1. Database-to-Matrix Update Commutation -/

/-- Translate a single-tuple update over `esVoc Sch H` into the corresponding single-entry
`MatUpdate` over `Sch`. -/
@[expose] public def dbUpdateToMatUpdate {Sch : MatSchema M S} {H : M} (hH : H ∉ Sch.mats)
    (u : Database.Update K (esVoc Sch H)) : MatUpdate K Sch :=
  let enc := esEncBase Sch hH
  match u with
  | .insert r hr t k =>
    let p := enc.tupleToCoords r t
    .addEntry r hr p.1 p.2 k
  | .delete r hr t =>
    let p := enc.tupleToCoords r t
    .delEntry r hr p.1 p.2

private theorem esEncBase_coordsToTuple_eq_iff {Sch : MatSchema M S} {H : M} (hH : H ∉ Sch.mats)
    (db : Database K (esVoc Sch H)) {A : M} (hA : A ∈ Sch.mats)
    (t : Fin (esArity Sch H A) → ℕ+)
    (r : Fin (((esEncBase Sch hH).toMatInstance db).dim (Sch.typeOf A).1 (Sch.type_mem A hA).1))
    (c : Fin (((esEncBase Sch hH).toMatInstance db).dim (Sch.typeOf A).2 (Sch.type_mem A hA).2)) :
    (esEncBase Sch hH).coordsToTuple A (succPNat r.val) (succPNat c.val) = t ↔
      r.val + 1 = ((esEncBase Sch hH).tupleToCoords A t).1.val ∧
      c.val + 1 = ((esEncBase Sch hH).tupleToCoords A t).2.val := by
  let enc := esEncBase Sch hH
  have hne : A ≠ H := fun h => hH (h ▸ hA)
  have hdim_one : ∀ {α : SizeSym S} (hα : α ∈ Sch.sizes), α = .one →
      (((esEncBase Sch hH).toMatInstance db).dim α hα).val = 1 := by
    intro α hα h1; subst h1
    change (((esEncBase Sch hH).toMatInstance db).sizeVal .one Sch.one_mem).val = 1
    rw [((esEncBase Sch hH).toMatInstance db).sizeVal_one]; rfl
  by_cases h1 : (Sch.typeOf A).1 = .one
  · by_cases h2 : (Sch.typeOf A).2 = .one
    · have har : esArity Sch H A = 0 := by simp [esArity_eq, hne, h1, h2]
      have hr0 : r.val = 0 := by
        have hlt := r.isLt; have hd := hdim_one (Sch.type_mem A hA).1 h1; omega
      have hc0 : c.val = 0 := by
        have hlt := c.isLt; have hd := hdim_one (Sch.type_mem A hA).2 h2; omega
      rw [enc.tupleToCoords_zero har]
      simp only [PNat.val_ofNat, hr0, hc0, zero_add, and_self, iff_true]
      funext k; exact absurd k.isLt (by omega)
    · have har : esArity Sch H A = 1 := by simp [esArity_eq, hne, h1, h2]
      have hr0 : r.val = 0 := by
        have hlt := r.isLt; have hd := hdim_one (Sch.type_mem A hA).1 h1; omega
      rw [enc.tupleToCoords_one har]
      have hmat : enc.matOf A = A := rfl
      simp only [hmat, h2, ↓reduceIte, PNat.val_ofNat, hr0, zero_add, true_and]
      constructor
      · intro h
        have h0 := congrFun h ⟨0, by omega⟩
        simp only [SchemaEncoding.coordsToTuple_eq, har, ↓reduceIte,
          esEncBase_matOf, id_eq, h2] at h0
        exact congrArg PNat.val h0
      · intro hc
        funext k
        have hk : k = ⟨0, by omega⟩ := Fin.ext (by have := k.isLt; omega)
        rw [hk]
        simp only [SchemaEncoding.coordsToTuple_eq, har, ↓reduceIte,
          esEncBase_matOf, id_eq, h2]
        exact Subtype.ext hc
  · by_cases h2 : (Sch.typeOf A).2 = .one
    · have har : esArity Sch H A = 1 := by simp [esArity_eq, hne, h1, h2]
      have hc0 : c.val = 0 := by
        have hlt := c.isLt; have hd := hdim_one (Sch.type_mem A hA).2 h2; omega
      rw [enc.tupleToCoords_one har]
      have hmat : enc.matOf A = A := rfl
      simp only [hmat, h2, ↓reduceIte, PNat.val_ofNat, hc0, zero_add, and_true]
      constructor
      · intro h
        have h0 := congrFun h ⟨0, by omega⟩
        simp only [SchemaEncoding.coordsToTuple_eq, har, ↓reduceIte,
          esEncBase_matOf, id_eq, h2] at h0
        exact congrArg PNat.val h0
      · intro hr
        funext k
        have hk : k = ⟨0, by omega⟩ := Fin.ext (by have := k.isLt; omega)
        rw [hk]
        simp only [SchemaEncoding.coordsToTuple_eq, har, ↓reduceIte,
          esEncBase_matOf, id_eq, h2]
        exact Subtype.ext hr
    · have har : esArity Sch H A = 2 := by simp [esArity_eq, hne, h1, h2]
      rw [enc.tupleToCoords_two har]
      constructor
      · intro h
        have h0 := congrFun h ⟨0, by omega⟩
        have h1' := congrFun h ⟨1, by omega⟩
        simp only [SchemaEncoding.coordsToTuple_eq, har, OfNat.ofNat_ne_one, ↓reduceIte,
          Nat.one_ne_zero] at h0 h1'
        exact ⟨congrArg PNat.val h0, congrArg PNat.val h1'⟩
      · rintro ⟨hr, hc⟩
        funext k
        by_cases hk0 : k.val = 0
        · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
          rw [hk]
          simp only [SchemaEncoding.coordsToTuple_eq, har, OfNat.ofNat_ne_one, ↓reduceIte]
          exact Subtype.ext hr
        · have hk : k = ⟨1, by omega⟩ := Fin.ext (by have := k.isLt; change k.val = 1; omega)
          rw [hk]
          simp only [SchemaEncoding.coordsToTuple_eq, har, OfNat.ofNat_ne_one, ↓reduceIte,
            Nat.one_ne_zero]
          exact Subtype.ext hc

omit [CommSemiring K] in
private theorem matInstance_ext {Sch : MatSchema M S}
    {I₁ I₂ : MatInstance K Sch}
    (hs : ∀ s hs, I₁.sizeVal s hs = I₂.sizeVal s hs)
    (hm : ∀ A hA (r : Fin (I₁.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1).val)
      (c : Fin (I₁.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2).val),
      I₁.matVal A hA r c = I₂.matVal A hA
        ⟨r.val, (hs _ _).symm ▸ r.isLt⟩ ⟨c.val, (hs _ _).symm ▸ c.isLt⟩) :
    I₁ = I₂ := by
  cases I₁ with | mk s1 o1 m1 => cases I₂ with | mk s2 o2 m2 =>
  have hse : s1 = s2 := funext fun s => funext fun hs' => hs s hs'
  subst hse; congr 1; funext A hA; ext r c; exact hm A hA r c

/-- Single-tuple database updates over `esVoc Sch H` commute unconditionally with
`(esEncBase Sch hH).toMatInstance`. -/
public theorem toMatInstance_applyUpdate {Sch : MatSchema M S} {H : M} (hH : H ∉ Sch.mats)
    (db : Database K (esVoc Sch H)) (u : Database.Update K (esVoc Sch H)) :
    (esEncBase Sch hH).toMatInstance (db.applyUpdate u) =
      ((esEncBase Sch hH).toMatInstance db).applyUpdate (dbUpdateToMatUpdate hH u) := by
  cases u with
  | insert A₀ hA₀ t₀ k =>
    refine matInstance_ext (fun _ _ => rfl) fun A hA r c => ?_
    change (db.applyUpdate (.insert A₀ hA₀ t₀ k)).relVal A hA
        ((esEncBase Sch hH).coordsToTuple A (succPNat r.val) (succPNat c.val)) =
      if A = A₀ then
        if r.val + 1 = ((esEncBase Sch hH).tupleToCoords A₀ t₀).1.val ∧
           c.val + 1 = ((esEncBase Sch hH).tupleToCoords A₀ t₀).2.val then
          db.relVal A hA ((esEncBase Sch hH).coordsToTuple A (succPNat r.val) (succPNat c.val)) + k
        else db.relVal A hA ((esEncBase Sch hH).coordsToTuple A (succPNat r.val) (succPNat c.val))
      else db.relVal A hA ((esEncBase Sch hH).coordsToTuple A (succPNat r.val) (succPNat c.val))
    by_cases hAA : A = A₀
    · rcases hAA with rfl
      simp only [Database.applyUpdate_eq, ↓reduceDIte, ↓reduceIte, Finsupp.add_apply,
        Finsupp.single_apply]
      have hiff := esEncBase_coordsToTuple_eq_iff hH db hA t₀ r c
      by_cases hrc : r.val + 1 = ((esEncBase Sch hH).tupleToCoords A t₀).1.val ∧
          c.val + 1 = ((esEncBase Sch hH).tupleToCoords A t₀).2.val
      · rw [ite_eq_left hrc, ite_eq_left (hiff.mpr hrc).symm]
      · rw [ite_eq_right hrc, ite_eq_right (fun heq => hrc (hiff.mp heq.symm)), add_zero]
    · simp [Database.applyUpdate_eq, hAA]
  | delete A₀ hA₀ t₀ =>
    refine matInstance_ext (fun _ _ => rfl) fun A hA r c => ?_
    change (db.applyUpdate (.delete A₀ hA₀ t₀)).relVal A hA
        ((esEncBase Sch hH).coordsToTuple A (succPNat r.val) (succPNat c.val)) =
      if A = A₀ then
        if r.val + 1 = ((esEncBase Sch hH).tupleToCoords A₀ t₀).1.val ∧
           c.val + 1 = ((esEncBase Sch hH).tupleToCoords A₀ t₀).2.val then
          0
        else db.relVal A hA ((esEncBase Sch hH).coordsToTuple A (succPNat r.val) (succPNat c.val))
      else db.relVal A hA ((esEncBase Sch hH).coordsToTuple A (succPNat r.val) (succPNat c.val))
    by_cases hAA : A = A₀
    · rcases hAA with rfl
      simp only [Database.applyUpdate_eq, ↓reduceDIte, ↓reduceIte, Finsupp.erase_apply]
      have hiff := esEncBase_coordsToTuple_eq_iff hH db hA t₀ r c
      by_cases hrc : r.val + 1 = ((esEncBase Sch hH).tupleToCoords A t₀).1.val ∧
          c.val + 1 = ((esEncBase Sch hH).tupleToCoords A t₀).2.val
      · rw [ite_eq_left hrc, ite_eq_left (hiff.mpr hrc)]
      · rw [ite_eq_right hrc, ite_eq_right (fun heq => hrc (hiff.mp heq))]
    · simp [Database.applyUpdate_eq, hAA]

/-! ## 2. Constant-Time `URAM` Update Dispatch Program -/

/-- Copy `(kind, matIdx, i, j, k)` from unshifted input registers `(nReg 0, nReg 1, nReg 2..3,
kReg 0)` into `A`'s shifted matrix-update registers in the exact order of `loadMatUpdate`. -/
@[expose] public def matUpdateLoadOne {ops : URAMOps K} (A : URAMDynAlg ops 2 2) (shiftR : ℕ)
    (mode : Fin 4) : URAMStmt :=
  let setI : URAMInstr := match mode.val with
    | 0 => .nConst (A.updArgRegs 0 + shiftR) 1
    | 1 => .nCopy (A.updArgRegs 0 + shiftR) 2
    | 2 => .nConst (A.updArgRegs 0 + shiftR) 1
    | _ => .nCopy (A.updArgRegs 0 + shiftR) 2
  let setJ : URAMInstr := match mode.val with
    | 0 => .nConst (A.updArgRegs 1 + shiftR) 1
    | 1 => .nConst (A.updArgRegs 1 + shiftR) 1
    | 2 => .nCopy (A.updArgRegs 1 + shiftR) 2
    | _ => .nCopy (A.updArgRegs 1 + shiftR) 3
  URAMStmt.seqList [
    .instr (.nCopy (A.updKindReg + shiftR) 0),
    .instr (.nCopy (A.updRelReg + shiftR) 1),
    .instr setI,
    .instr setJ,
    .instr (.kCopy (A.updKReg + shiftR) 0)]

private theorem matUpdateLoadOne_valid {ops : URAMOps K} (A : URAMDynAlg ops 2 2) (shiftR : ℕ)
    (mode : Fin 4) : (matUpdateLoadOne A shiftR mode).Valid ops := by
  fin_cases mode <;> simp [matUpdateLoadOne, URAMInstr.Valid_eq]

/-- Dispatch over `(matIdx, filterMode)` entries matching `nReg 1` and invoke `matUpdateLoadOne`. -/
@[expose] public def matUpdateSwitch {ops : URAMOps K} (A : URAMDynAlg ops 2 2) (shiftR : ℕ) :
    List (ℕ × Fin 4) → URAMStmt
  | [] => .skip
  | (mi, mode) :: rest =>
    URAMStmt.seqList [
      .instr (.nConst 5 mi),
      .instr (.nBin .eq 6 1 5),
      .ifnz 6 (matUpdateLoadOne A shiftR mode) (matUpdateSwitch A shiftR rest)]

private theorem matUpdateSwitch_valid {ops : URAMOps K} (A : URAMDynAlg ops 2 2) (shiftR : ℕ)
    (entries : List (ℕ × Fin 4)) : (matUpdateSwitch A shiftR entries).Valid ops := by
  induction entries with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨mi, mode⟩
    exact ⟨trivial, trivial, ⟨matUpdateLoadOne_valid A shiftR mode, ih⟩⟩

private theorem matUpdateLoadOne_exec {ops : URAMOps K} (A : URAMDynAlg ops 2 2)
    {Sch : MatSchema M S} (LM : MatSchemaLayout Sch) {H : M} (hH : H ∉ Sch.mats)
    (shiftR shiftB : ℕ) (hshR : 16 ≤ shiftR)
    (u : Database.Update K (esVoc Sch H))
    (σ : URAMState K)
    (h0 : σ.nReg 0 = match u with | .insert _ _ _ _ => 1 | .delete _ _ _ => 0)
    (h1 : σ.nReg 1 = match u with
      | .insert r _ _ _ => LM.mats.idxOf r
      | .delete r _ _ => LM.mats.idxOf r)
    (hk0 : σ.kReg 0 = match u with | .insert _ _ _ k => k | .delete _ _ _ => 0)
    (h23 : match u with
      | .insert r _ t _ =>
        let p := (esEncBase Sch hH).tupleToCoords r t
        let m := matFilterMode Sch r
        (m.val = 0 → p.1.val = 1 ∧ p.2.val = 1) ∧
        (m.val = 1 → σ.nReg 2 = p.1.val ∧ p.2.val = 1) ∧
        (m.val = 2 → p.1.val = 1 ∧ σ.nReg 2 = p.2.val) ∧
        (m.val = 3 → σ.nReg 2 = p.1.val ∧ σ.nReg 3 = p.2.val)
      | .delete r _ t =>
        let p := (esEncBase Sch hH).tupleToCoords r t
        let m := matFilterMode Sch r
        (m.val = 0 → p.1.val = 1 ∧ p.2.val = 1) ∧
        (m.val = 1 → σ.nReg 2 = p.1.val ∧ p.2.val = 1) ∧
        (m.val = 2 → p.1.val = 1 ∧ σ.nReg 2 = p.2.val) ∧
        (m.val = 3 → σ.nReg 2 = p.1.val ∧ σ.nReg 3 = p.2.val)) :
    let r₀ : M := match u with | .insert r _ _ _ => r | .delete r _ _ => r
    ∃ σ' t, URAMExec ops (matUpdateLoadOne A shiftR (matFilterMode Sch r₀)) σ σ' t ∧
      t ≤ 5 ∧
      σ'.shiftedView shiftR shiftB =
        loadMatUpdate LM A.updKindReg A.updRelReg (A.updArgRegs 0) (A.updArgRegs 1) A.updKReg
          (dbUpdateToMatUpdate hH u) (σ.shiftedView shiftR shiftB) := by
  -- Simplified direct proof by matching `u` and `matFilterMode Sch r₀`.
  have hgen : ∀ (kindVal mi iVal jVal : ℕ) (kVal : K) (mode : Fin 4),
      σ.nReg 0 = kindVal → σ.nReg 1 = mi → σ.kReg 0 = kVal →
      (mode.val = 0 → iVal = 1 ∧ jVal = 1) →
      (mode.val = 1 → σ.nReg 2 = iVal ∧ jVal = 1) →
      (mode.val = 2 → iVal = 1 ∧ σ.nReg 2 = jVal) →
      (mode.val = 3 → σ.nReg 2 = iVal ∧ σ.nReg 3 = jVal) →
      ∃ σ' t, URAMExec ops (matUpdateLoadOne A shiftR mode) σ σ' t ∧ t ≤ 5 ∧
        σ'.shiftedView shiftR shiftB =
          (((((σ.shiftedView shiftR shiftB).setNReg A.updKindReg kindVal).setNReg
            A.updRelReg mi).setNReg (A.updArgRegs 0) iVal).setNReg
            (A.updArgRegs 1) jVal).setKReg A.updKReg kVal := by
    intro kindVal mi iVal jVal kVal mode hk hmi hkv hm0 hm1 hm2 hm3
    let setI : URAMInstr := match mode.val with
      | 0 => .nConst (A.updArgRegs 0 + shiftR) 1
      | 1 => .nCopy (A.updArgRegs 0 + shiftR) 2
      | 2 => .nConst (A.updArgRegs 0 + shiftR) 1
      | _ => .nCopy (A.updArgRegs 0 + shiftR) 2
    let setJ : URAMInstr := match mode.val with
      | 0 => .nConst (A.updArgRegs 1 + shiftR) 1
      | 1 => .nConst (A.updArgRegs 1 + shiftR) 1
      | 2 => .nCopy (A.updArgRegs 1 + shiftR) 2
      | _ => .nCopy (A.updArgRegs 1 + shiftR) 3
    let s1 := (URAMInstr.nCopy (A.updKindReg + shiftR) 0).step ops σ
    let s2 := (URAMInstr.nCopy (A.updRelReg + shiftR) 1).step ops s1
    let s3 := setI.step ops s2
    let s4 := setJ.step ops s3
    let s5 := (URAMInstr.kCopy (A.updKReg + shiftR) 0).step ops s4
    have hex : URAMExec ops (matUpdateLoadOne A shiftR mode) σ s5 (1 + (1 + (1 + (1 + 1)))) :=
      .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))))
    have hs1_1 : s1.nReg 1 = mi := by
      simp [s1, URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (by omega : (1 : ℕ) ≠ A.updKindReg + shiftR), hmi]
    have hs2_2 : s2.nReg 2 = σ.nReg 2 := by
      simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (by omega : (2 : ℕ) ≠ A.updRelReg + shiftR),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ A.updKindReg + shiftR)]
    have hs2_3 : s2.nReg 3 = σ.nReg 3 := by
      simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (by omega : (3 : ℕ) ≠ A.updRelReg + shiftR),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ A.updKindReg + shiftR)]
    have hs1_v : s1.shiftedView shiftR shiftB =
        (σ.shiftedView shiftR shiftB).setNReg A.updKindReg kindVal := by
      ext r
      · simp only [s1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.shiftedView_eq,
          Function.update_apply, hk]
        by_cases hr : r = A.updKindReg
        · subst hr; simp
        · simp [hr]
      · rfl
      · rfl
      · rfl
    have hs2_v : s2.shiftedView shiftR shiftB =
        (s1.shiftedView shiftR shiftB).setNReg A.updRelReg mi := by
      ext r
      · simp only [s2, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.shiftedView_eq,
          Function.update_apply, hs1_1]
        by_cases hr : r = A.updRelReg
        · subst hr; simp
        · simp [hr]
      · rfl
      · rfl
      · rfl
    have hs3_23 : s3.nReg 2 = σ.nReg 2 ∧ s3.nReg 3 = σ.nReg 3 := by
      fin_cases mode <;> simp [s3, setI, URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (by omega : (2 : ℕ) ≠ A.updArgRegs 0 + shiftR),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ A.updArgRegs 0 + shiftR), hs2_2, hs2_3]
    have hs3_v : s3.shiftedView shiftR shiftB =
        (s2.shiftedView shiftR shiftB).setNReg (A.updArgRegs 0) iVal := by
      fin_cases mode
      · have hi := (hm0 rfl).1
        ext r
        · simp only [s3, setI, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.shiftedView_eq,
            Function.update_apply, hi]
          by_cases hr : r = A.updArgRegs 0
          · subst hr; simp
          · simp [hr]
        · rfl
        · rfl
        · rfl
      · have hi := (hm1 rfl).1
        ext r
        · simp only [s3, setI, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.shiftedView_eq,
            Function.update_apply, hs2_2, hi]
          by_cases hr : r = A.updArgRegs 0
          · subst hr; simp
          · simp [hr]
        · rfl
        · rfl
        · rfl
      · have hi := (hm2 rfl).1
        ext r
        · simp only [s3, setI, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.shiftedView_eq,
            Function.update_apply, hi]
          by_cases hr : r = A.updArgRegs 0
          · subst hr; simp
          · simp [hr]
        · rfl
        · rfl
        · rfl
      · have hi := (hm3 rfl).1
        ext r
        · simp only [s3, setI, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.shiftedView_eq,
            Function.update_apply, hs2_2, hi]
          by_cases hr : r = A.updArgRegs 0
          · subst hr; simp
          · simp [hr]
        · rfl
        · rfl
        · rfl
    have hs4_v : s4.shiftedView shiftR shiftB =
        (s3.shiftedView shiftR shiftB).setNReg (A.updArgRegs 1) jVal := by
      fin_cases mode
      · have hj := (hm0 rfl).2
        ext r
        · simp only [s4, setJ, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.shiftedView_eq,
            Function.update_apply, hj]
          by_cases hr : r = A.updArgRegs 1
          · subst hr; simp
          · simp [hr]
        · rfl
        · rfl
        · rfl
      · have hj := (hm1 rfl).2
        ext r
        · simp only [s4, setJ, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.shiftedView_eq,
            Function.update_apply, hj]
          by_cases hr : r = A.updArgRegs 1
          · subst hr; simp
          · simp [hr]
        · rfl
        · rfl
        · rfl
      · have hj := (hm2 rfl).2
        ext r
        · simp only [s4, setJ, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.shiftedView_eq,
            Function.update_apply, hs3_23.1, hj]
          by_cases hr : r = A.updArgRegs 1
          · subst hr; simp
          · simp [hr]
        · rfl
        · rfl
        · rfl
      · have hj := (hm3 rfl).2
        ext r
        · simp only [s4, setJ, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.shiftedView_eq,
            Function.update_apply, hs3_23.2, hj]
          by_cases hr : r = A.updArgRegs 1
          · subst hr; simp
          · simp [hr]
        · rfl
        · rfl
        · rfl
    have hs4_k0 : s4.kReg 0 = kVal := by
      fin_cases mode <;> simp [s4, s3, s2, s1, setI, setJ, URAMInstr.step_eq, URAMState.setNReg_eq,
        hkv]
    have hs5_v : s5.shiftedView shiftR shiftB =
        (s4.shiftedView shiftR shiftB).setKReg A.updKReg kVal := by
      ext r
      · rfl
      · simp only [s5, URAMInstr.step_eq, URAMState.setKReg_eq, URAMState.shiftedView_eq,
          Function.update_apply, hs4_k0]
        by_cases hr : r = A.updKReg
        · subst hr; simp
        · simp [hr]
      · rfl
      · rfl
    refine ⟨s5, _, hex, by omega, ?_⟩
    rw [hs5_v, hs4_v, hs3_v, hs2_v, hs1_v]
  cases u with
  | insert r hr t k =>
    rcases h23 with ⟨hm0, hm1, hm2, hm3⟩
    exact hgen 1 (LM.mats.idxOf r) ((esEncBase Sch hH).tupleToCoords r t).1.val
      ((esEncBase Sch hH).tupleToCoords r t).2.val k (matFilterMode Sch r) h0 h1 hk0
      hm0 hm1 hm2 hm3
  | delete r hr t =>
    rcases h23 with ⟨hm0, hm1, hm2, hm3⟩
    exact hgen 0 (LM.mats.idxOf r) ((esEncBase Sch hH).tupleToCoords r t).1.val
      ((esEncBase Sch hH).tupleToCoords r t).2.val 0 (matFilterMode Sch r) h0 h1 hk0
      hm0 hm1 hm2 hm3

private theorem matUpdateSwitch_exec {ops : URAMOps K} (A : URAMDynAlg ops 2 2)
    (shiftR shiftB : ℕ) (hshR : 16 ≤ shiftR)
    (entries : List (ℕ × Fin 4)) (mi : ℕ) (mode : Fin 4)
    (hmem : (mi, mode) ∈ entries)
    (huniq : ∀ p ∈ entries, p.1 = mi → p.2 = mode)
    (σ : URAMState K) (h1 : σ.nReg 1 = mi)
    {σ_done : URAMState K} {t_done : ℕ}
    (hload : ∀ τ : URAMState K,
      τ.nReg 0 = σ.nReg 0 → τ.nReg 1 = σ.nReg 1 →
      τ.nReg 2 = σ.nReg 2 → τ.nReg 3 = σ.nReg 3 →
      τ.kReg 0 = σ.kReg 0 →
      τ.shiftedView shiftR shiftB = σ.shiftedView shiftR shiftB →
      ∃ τ', URAMExec ops (matUpdateLoadOne A shiftR mode) τ τ' t_done ∧
        τ'.shiftedView shiftR shiftB = σ_done.shiftedView shiftR shiftB) :
    ∃ σ' t, URAMExec ops (matUpdateSwitch A shiftR entries) σ σ' t ∧
      t ≤ 3 * entries.length + t_done ∧
      σ'.shiftedView shiftR shiftB = σ_done.shiftedView shiftR shiftB := by
  induction entries generalizing σ with
  | nil => exact absurd hmem (by simp)
  | cons p rest ih =>
    rcases p with ⟨mi', mode'⟩
    let s1 := (URAMInstr.nConst 5 mi').step ops σ
    let s2 := (URAMInstr.nBin .eq 6 1 5).step ops s1
    have hs2_regs : s2.nReg 0 = σ.nReg 0 ∧ s2.nReg 1 = σ.nReg 1 ∧
        s2.nReg 2 = σ.nReg 2 ∧ s2.nReg 3 = σ.nReg 3 ∧ s2.kReg 0 = σ.kReg 0 := by
      refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;>
        simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq]
    have hs2_v : s2.shiftedView shiftR shiftB = σ.shiftedView shiftR shiftB := by
      ext r <;> simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.shiftedView_eq,
        Function.update_of_ne (by omega : r + shiftR ≠ 6),
        Function.update_of_ne (by omega : r + shiftR ≠ 5)]
    have hs2_6 : s2.nReg 6 = if mi = mi' then 1 else 0 := by
      simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h1]
    by_cases heq : mi = mi'
    · have hmode : mode' = mode := huniq (mi', mode') (List.mem_cons_self ..) heq.symm
      subst hmode
      have hnz : s2.nReg 6 ≠ 0 := by rw [hs2_6, ite_eq_left heq]; exact one_ne_zero
      rcases hload s2 hs2_regs.1 hs2_regs.2.1 hs2_regs.2.2.1 hs2_regs.2.2.2.1 hs2_regs.2.2.2.2
          hs2_v with ⟨σ', hex'⟩
      refine ⟨σ', 1 + (1 + (t_done + 1)),
        .seq (.instr _ _) (.seq (.instr _ _) (.ifnz_true hnz hex'.1)),
        by simp only [List.length_cons]; omega, hex'.2⟩
    · have hmem' : (mi, mode) ∈ rest := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd (Prod.mk.inj h).1 heq
        · exact h
      have huniq' : ∀ q ∈ rest, q.1 = mi → q.2 = mode :=
        fun q hq => huniq q (List.mem_cons_of_mem _ hq)
      have hz : s2.nReg 6 = 0 := by rw [hs2_6, ite_eq_right heq]
      have hload' : ∀ τ : URAMState K,
          τ.nReg 0 = s2.nReg 0 → τ.nReg 1 = s2.nReg 1 →
          τ.nReg 2 = s2.nReg 2 → τ.nReg 3 = s2.nReg 3 →
          τ.kReg 0 = s2.kReg 0 →
          τ.shiftedView shiftR shiftB = s2.shiftedView shiftR shiftB →
          ∃ τ', URAMExec ops (matUpdateLoadOne A shiftR mode) τ τ' t_done ∧
            τ'.shiftedView shiftR shiftB = σ_done.shiftedView shiftR shiftB := by
        intro τ h0' h1' h2' h3' hk' hv'
        exact hload τ (h0'.trans hs2_regs.1) (h1'.trans hs2_regs.2.1) (h2'.trans hs2_regs.2.2.1)
          (h3'.trans hs2_regs.2.2.2.1) (hk'.trans hs2_regs.2.2.2.2) (hv'.trans hs2_v)
      rcases ih hmem' huniq' s2 (hs2_regs.2.1.trans h1) hload' with ⟨σ', t', hex', ht', hv'⟩
      refine ⟨σ', 1 + (1 + (t' + 1)),
        .seq (.instr _ _) (.seq (.instr _ _) (.ifnz_false hz hex')),
        by simp only [List.length_cons]; omega, hv'⟩

/-! ## 3. Transferring `MatMaintainable` to `CQMaintainable` -/

private theorem enumTrace_shift {ops : URAMOps K} {outAr : ℕ} {next : URAMStmt}
    {doneReg outKReg delayBound shiftR shiftB : ℕ} {outRegs : Fin outAr → ℕ}
    {σ : URAMState K} {outs : List ((Fin outAr → ℕ+) × K)}
    (htr : EnumTrace ops next doneReg outRegs outKReg delayBound
      (σ.shiftedView shiftR shiftB) outs) :
    EnumTrace ops (next.shift shiftR shiftB) (doneReg + shiftR)
      (fun j => outRegs j + shiftR) (outKReg + shiftR) delayBound σ outs := by
  generalize hτ : σ.shiftedView shiftR shiftB = τ at htr
  induction htr generalizing σ with
  | @stop τ₀ τ₁ t hex ht hdone =>
    let σ' := σ.spliceShift shiftR shiftB τ₁
    have hex' : URAMExec ops (next.shift shiftR shiftB) σ σ' t :=
      (hτ ▸ hex).shift_from shiftR shiftB
    have hdn : σ'.nReg (doneReg + shiftR) ≠ 0 := by
      simpa [σ', URAMState.spliceShift_eq, show ¬ doneReg + shiftR < shiftR by omega] using hdone
    exact .stop hex' ht hdn
  | @emit τ₀ τ₁ t rest hex ht hnot hpos _ ih =>
    let σ' := σ.spliceShift shiftR shiftB τ₁
    have hex' : URAMExec ops (next.shift shiftR shiftB) σ σ' t :=
      (hτ ▸ hex).shift_from shiftR shiftB
    have hview' : σ'.shiftedView shiftR shiftB = τ₁ := by
      ext r <;> simp [σ', URAMState.shiftedView_eq, URAMState.spliceShift_eq]
    have hnt : σ'.nReg (doneReg + shiftR) = 0 := by
      simpa [σ', URAMState.spliceShift_eq, show ¬ doneReg + shiftR < shiftR by omega] using hnot
    have hregs : ∀ j, σ'.nReg (outRegs j + shiftR) = τ₁.nReg (outRegs j) := fun j => by
      simp [σ', URAMState.spliceShift_eq, show ¬ outRegs j + shiftR < shiftR by omega]
    have hk : σ'.kReg (outKReg + shiftR) = τ₁.kReg outKReg := by
      simp [σ', URAMState.spliceShift_eq, show ¬ outKReg + shiftR < shiftR by omega]
    have hpos' : ∀ j, 0 < σ'.nReg (outRegs j + shiftR) := fun j => by
      rw [hregs j]; exact hpos j
    have heq : ((fun j => (⟨σ'.nReg (outRegs j + shiftR), hpos' j⟩ : ℕ+)),
        σ'.kReg (outKReg + shiftR)) =
        ((fun j => (⟨τ₁.nReg (outRegs j), hpos j⟩ : ℕ+)), τ₁.kReg outKReg) := by
      refine Prod.ext (funext fun j => Subtype.ext (hregs j)) hk
    convert EnumTrace.emit hex' ht hnt hpos' (ih hview') using 2
    exact heq.symm

omit [CommSemiring K] in
private theorem mat_mpr_apply {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂)
    (h : Matrix (Fin m₁) (Fin n₁) K = Matrix (Fin m₂) (Fin n₂) K)
    (mat : Matrix (Fin m₁) (Fin n₁) K) (i : Fin m₂) (j : Fin n₂) :
    (cast h mat) i j = mat ⟨i.val, hm ▸ i.isLt⟩ ⟨j.val, hn ▸ j.isLt⟩ := by
  subst hm; subst hn; rfl

/-- Transfer `MatMaintainable ops LM mQ` to `CQMaintainable ops (esLayout LM mQ.head) 2 hmax Q'`
for the covered domain-bound completion `Q'` of `mQ`. -/
public theorem matMaintainable_to_cqMaintainable {Sch : MatSchema M S}
    (ops : URAMOps K) (LM : MatSchemaLayout Sch) (mQ : SumMatlangQuery M S Sch)
    (Q Q' : CQ (esArity Sch mQ.head) S (esVoc Sch mQ.head)) (hHq : Q.head = mQ.head)
    (hHq' : Q'.head = Q.head)
    (hmax : ∀ r ∈ (esVoc Sch mQ.head).rels, esArity Sch mQ.head r ≤ 2)
    (hsim : Q.toFOQuery.SimulatesMat K mQ
      ((esEncExt mQ).castVoc (congrArg (Vocab.extend (esVoc Sch mQ.head)) hHq.symm))
      (esEncBase Sch mQ.head_not_mem))
    (heval : ∀ (db : Database K (esVoc Sch mQ.head))
      (d : Fin (esArity Sch mQ.head Q'.head) → ℕ+),
      Q'.toFOQuery.evalHead db d =
        Q.toFOQuery.evalHead
          ((esEncBase Sch mQ.head_not_mem).toDatabase
            ((esEncBase Sch mQ.head_not_mem).toMatInstance db))
          (cast (by simp [CQ.toFOQuery, hHq']) d))
    (hM : MatMaintainable ops LM mQ) :
    CQMaintainable ops (esLayout LM mQ.head) 2 hmax Q' := by
  classical
  rcases hM with ⟨A, C_p, C_u, C_d, Inv, hp, hu, he, hpres⟩
  let shiftR : ℕ := 16
  let shiftB : ℕ := 10 + LM.mats.length
  let entries : List (ℕ × Fin 4) := LM.mats.mapIdx fun mi r => (mi, matFilterMode Sch r)
  have harQ : esArity Sch mQ.head Q.head = 2 := by rw [hHq]; simp [esArity_eq]
  have harQ' : esArity Sch mQ.head Q'.head = 2 := by rw [hHq', hHq]; simp [esArity_eq]
  let A' : URAMDynAlg ops (esArity Sch mQ.head Q'.head) 2 :=
    { preproc := .seq (dbToMatProg LM shiftB) (A.preproc.shift shiftR shiftB)
      update := .seq (matUpdateSwitch A shiftR entries) (A.update.shift shiftR shiftB)
      enumInit := A.enumInit.shift shiftR shiftB
      enumNext := A.enumNext.shift shiftR shiftB
      preproc_valid :=
        ⟨dbToMatProg_valid ops LM shiftB, URAMStmt.shift_valid shiftR shiftB A.preproc_valid⟩
      update_valid :=
        ⟨matUpdateSwitch_valid A shiftR entries, URAMStmt.shift_valid shiftR shiftB A.update_valid⟩
      enumInit_valid := URAMStmt.shift_valid shiftR shiftB A.enumInit_valid
      enumNext_valid := URAMStmt.shift_valid shiftR shiftB A.enumNext_valid
      updKindReg := 0
      updRelReg := 1
      updArgRegs := fun k => 2 + k.val
      updKReg := 0
      doneReg := A.doneReg + shiftR
      outRegs := fun j => A.outRegs ⟨j.val, by omega⟩ + shiftR
      outKReg := A.outKReg + shiftR }
  let C_conv : ℕ := 3 * LM.sizes.length + 22 * LM.mats.length + 22
  let C_u' : ℕ := 3 * LM.mats.length + 5 + C_u
  refine ⟨A', C_conv + 3 * C_p, C_u', C_d,
    fun db σ => Inv ((esEncBase Sch mQ.head_not_mem).toMatInstance db)
      (σ.shiftedView shiftR shiftB), ?_, ?_, ?_, ?_⟩
  · -- 1. Preprocessing
    intro db σ_in _ hEnc
    rcases dbToMatProg_exec ops LM mQ.head_not_mem shiftB le_rfl db σ_in hEnc with
      ⟨σ1, t1, hex1, ht1, hEncI⟩
    let I := (esEncBase Sch mQ.head_not_mem).toMatInstance db
    rcases hp I (σ1.shiftedView shiftR shiftB) hEncI with ⟨τ₀, t2, hex2, ht2, hinv0⟩
    let σ2 := σ1.spliceShift shiftR shiftB τ₀
    have hview2 : σ2.shiftedView shiftR shiftB = τ₀ := by
      ext r <;> simp [σ2, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
    have hszI : I.size ≤ 3 * db.size := size_toMatInstance_le mQ.head_not_mem db
    have h2_le : t2 ≤ C_p * (3 * db.size + 1) :=
      le_trans ht2 (Nat.mul_le_mul_left C_p (by omega))
    have h3_le : C_p * (3 * db.size + 1) ≤ (3 * C_p) * (db.size + 1) := by
      calc C_p * (3 * db.size + 1) ≤ C_p * (3 * (db.size + 1)) :=
            Nat.mul_le_mul_left C_p (by omega)
        _ = (3 * C_p) * (db.size + 1) := by rw [← Nat.mul_assoc, Nat.mul_comm C_p 3]
    have hsum : t1 + t2 ≤ C_conv * (db.size + 1) + (3 * C_p) * (db.size + 1) :=
      Nat.add_le_add ht1 (le_trans h2_le h3_le)
    rw [← Nat.add_mul] at hsum
    exact ⟨σ2, t1 + t2, .seq hex1 (hex2.shift_from shiftR shiftB), hsum, by
      change Inv I (σ2.shiftedView shiftR shiftB); rw [hview2]; exact hinv0⟩
  · -- 2. Update
    intro db σ u _ _ hinv
    let σ_load := loadDbUpdate (esLayout LM mQ.head) hmax A'.updKindReg A'.updRelReg
      A'.updArgRegs A'.updKReg u σ
    have hview_load : σ_load.shiftedView shiftR shiftB = σ.shiftedView shiftR shiftB := by
      cases u with
      | insert r hr t k =>
        ext reg
        · simp only [σ_load, loadDbUpdate_eq, URAMState.shiftedView_eq, URAMState.setNReg_eq,
            URAMState.setKReg_eq, Function.update_apply, A']
          have hne1 : reg + shiftR ≠ 1 := by omega
          have hno : ¬ ∃ j : Fin (esArity Sch mQ.head r), 2 + j.val = reg + shiftR := by
            rintro ⟨j, hj⟩; have := j.isLt; have := hmax r hr; omega
          simp [hne1, hno]
        · simp only [σ_load, loadDbUpdate_eq, URAMState.shiftedView_eq, URAMState.setNReg_eq,
            URAMState.setKReg_eq, Function.update_apply, A']
          rw [ite_eq_right (by omega : reg + shiftR ≠ 0)]
        · rfl
        · rfl
      | delete r hr t =>
        ext reg
        · simp only [σ_load, loadDbUpdate_eq, URAMState.shiftedView_eq, URAMState.setNReg_eq,
            URAMState.setKReg_eq, Function.update_apply, A']
          have hne1 : reg + shiftR ≠ 1 := by omega
          have hno : ¬ ∃ j : Fin (esArity Sch mQ.head r), 2 + j.val = reg + shiftR := by
            rintro ⟨j, hj⟩; have := j.isLt; have := hmax r hr; omega
          simp [hne1, hno]
        · simp only [σ_load, loadDbUpdate_eq, URAMState.shiftedView_eq, URAMState.setNReg_eq,
            URAMState.setKReg_eq, Function.update_apply, A']
          rw [ite_eq_right (by omega : reg + shiftR ≠ 0)]
        · rfl
        · rfl
    have harg_val : ∀ (r : M) (hr : r ∈ (esVoc Sch mQ.head).rels)
        (t : Fin (esArity Sch mQ.head r) → ℕ+) (j : Fin (esArity Sch mQ.head r)),
        (if h : ∃ j' : Fin (esArity Sch mQ.head r), 2 + j'.val = 2 + j.val then
            (t (Classical.choose h)).val else σ.nReg (2 + j.val)) = (t j).val := by
      intro r hr t j
      have hex : ∃ j' : Fin (esArity Sch mQ.head r), 2 + j'.val = 2 + j.val := ⟨j, rfl⟩
      rw [dite_eq_left hex]
      have hj' : Classical.choose hex = j := Fin.ext (by have := Classical.choose_spec hex; omega)
      rw [hj']
    have hcoords : ∀ (r : M) (hr : r ∈ (esVoc Sch mQ.head).rels)
        (t : Fin (esArity Sch mQ.head r) → ℕ+),
        let p := (esEncBase Sch mQ.head_not_mem).tupleToCoords r t
        let m := matFilterMode Sch r
        let r2 := if h : ∃ j : Fin (esArity Sch mQ.head r), 2 + j.val = 2 then
          (t (Classical.choose h)).val else σ.nReg 2
        let r3 := if h : ∃ j : Fin (esArity Sch mQ.head r), 2 + j.val = 3 then
          (t (Classical.choose h)).val else σ.nReg 3
        (m.val = 0 → p.1.val = 1 ∧ p.2.val = 1) ∧
        (m.val = 1 → r2 = p.1.val ∧ p.2.val = 1) ∧
        (m.val = 2 → p.1.val = 1 ∧ r2 = p.2.val) ∧
        (m.val = 3 → r2 = p.1.val ∧ r3 = p.2.val) := by
      intro r hr t
      have hne : r ≠ mQ.head := fun h => mQ.head_not_mem (h ▸ hr)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hm0
        have hs : (Sch.typeOf r).1 = .one ∧ (Sch.typeOf r).2 = .one := by
          simp only [matFilterMode_eq] at hm0; split_ifs at hm0 with h1 h2 h3
          · exact h1
          · simp at hm0
          · simp at hm0
          · simp at hm0
        have har : esArity Sch mQ.head r = 0 := by simp [esArity_eq, hne, hs.1, hs.2]
        rw [(esEncBase Sch mQ.head_not_mem).tupleToCoords_zero har]; exact ⟨rfl, rfl⟩
      · intro hm1
        have hs : ¬ ((Sch.typeOf r).1 = .one ∧ (Sch.typeOf r).2 = .one) ∧
            (Sch.typeOf r).2 = .one := by
          simp only [matFilterMode_eq] at hm1; split_ifs at hm1 with h1 h2 h3
          · simp at hm1
          · exact ⟨h1, h2⟩
          · simp at hm1
          · simp at hm1
        have har : esArity Sch mQ.head r = 1 := by
          simp only [esArity_eq]
          rw [ite_eq_right hne, ite_eq_right hs.1, ite_eq_left (Or.inr hs.2)]
        rw [(esEncBase Sch mQ.head_not_mem).tupleToCoords_one har]
        have hmat : (esEncBase Sch mQ.head_not_mem).matOf r = r := rfl
        simp only [hmat, hs.2, ↓reduceIte, PNat.val_ofNat, and_true]
        exact harg_val r hr t ⟨0, by omega⟩
      · intro hm2
        have hs : ¬ ((Sch.typeOf r).1 = .one ∧ (Sch.typeOf r).2 = .one) ∧
            (Sch.typeOf r).2 ≠ .one ∧ (Sch.typeOf r).1 = .one := by
          simp only [matFilterMode_eq] at hm2; split_ifs at hm2 with h1 h2 h3
          · simp at hm2
          · simp at hm2
          · exact ⟨h1, h2, h3⟩
          · simp at hm2
        have har : esArity Sch mQ.head r = 1 := by
          simp only [esArity_eq]
          rw [ite_eq_right hne, ite_eq_right hs.1, ite_eq_left (Or.inl hs.2.2)]
        rw [(esEncBase Sch mQ.head_not_mem).tupleToCoords_one har]
        have hmat : (esEncBase Sch mQ.head_not_mem).matOf r = r := rfl
        simp only [hmat, hs.2.1, ↓reduceIte, PNat.val_ofNat, true_and]
        exact harg_val r hr t ⟨0, by omega⟩
      · intro hm3
        have hs : (Sch.typeOf r).1 ≠ .one ∧ (Sch.typeOf r).2 ≠ .one := by
          simp only [matFilterMode_eq] at hm3; split_ifs at hm3 with h1 h2 h3
          · simp at hm3
          · simp at hm3
          · simp at hm3
          · exact ⟨h3, h2⟩
        have har : esArity Sch mQ.head r = 2 := by simp [esArity_eq, hne, hs.1, hs.2]
        rw [(esEncBase Sch mQ.head_not_mem).tupleToCoords_two har]
        exact ⟨harg_val r hr t ⟨0, by omega⟩, harg_val r hr t ⟨1, by omega⟩⟩
    let r₀ : M := match u with | .insert r _ _ _ => r | .delete r _ _ => r
    have hr₀_mem : r₀ ∈ Sch.mats := by cases u <;> assumption
    let mi : ℕ := LM.mats.idxOf r₀
    have hmi_lt : mi < LM.mats.length :=
      List.idxOf_lt_length_iff.mpr ((LM.mats_mem r₀).mpr hr₀_mem)
    have hget_r₀ : LM.mats[mi]'hmi_lt = r₀ := List.getElem_idxOf hmi_lt
    have hentry_mem : (mi, matFilterMode Sch r₀) ∈ entries := by
      have hlen : mi < entries.length := by simp [entries, hmi_lt]
      have hge : entries[mi]'hlen = (mi, matFilterMode Sch r₀) := by
        simp [entries, hget_r₀]
      rw [← hge]; exact List.getElem_mem hlen
    have hentry_uniq : ∀ p ∈ entries, p.1 = mi → p.2 = matFilterMode Sch r₀ := by
      intro p hp hp1
      rcases List.getElem_of_mem hp with ⟨k, hk, rfl⟩
      have hk' : k < LM.mats.length := by simpa [entries] using hk
      have hge : entries[k]'hk = (k, matFilterMode Sch (LM.mats[k]'hk')) := by simp [entries]
      rw [hge] at hp1 ⊢
      dsimp only at hp1 ⊢
      subst hp1; rw [hget_r₀]
    have hσ_load_0 : σ_load.nReg 0 = match u with | .insert _ _ _ _ => 1 | .delete _ _ _ => 0 := by
      cases u <;> simp [σ_load, loadDbUpdate_eq, URAMState.setNReg_eq, URAMState.setKReg_eq, A']
    have hσ_load_1 : σ_load.nReg 1 = mi := by
      cases u <;> simp [σ_load, loadDbUpdate_eq, URAMState.setNReg_eq, URAMState.setKReg_eq, A',
        esLayout_rels, mi, r₀]
    have hσ_load_k0 : σ_load.kReg 0 =
        match u with | .insert _ _ _ k => k | .delete _ _ _ => 0 := by
      cases u <;> simp [σ_load, loadDbUpdate_eq, URAMState.setNReg_eq, URAMState.setKReg_eq, A']
    have hload_one : ∀ τ : URAMState K,
        τ.nReg 0 = σ_load.nReg 0 → τ.nReg 1 = σ_load.nReg 1 →
        τ.nReg 2 = σ_load.nReg 2 → τ.nReg 3 = σ_load.nReg 3 →
        τ.kReg 0 = σ_load.kReg 0 →
        τ.shiftedView shiftR shiftB = σ_load.shiftedView shiftR shiftB →
        ∃ τ', URAMExec ops (matUpdateLoadOne A shiftR (matFilterMode Sch r₀)) τ τ' 5 ∧
          τ'.shiftedView shiftR shiftB =
            loadMatUpdate LM A.updKindReg A.updRelReg (A.updArgRegs 0) (A.updArgRegs 1) A.updKReg
              (dbUpdateToMatUpdate mQ.head_not_mem u) (σ.shiftedView shiftR shiftB) := by
      intro τ h0' h1' h2' h3' hk' hv'
      have hload_aux : ∃ τ' t', URAMExec ops (matUpdateLoadOne A shiftR (matFilterMode Sch r₀))
          τ τ' t' ∧ t' ≤ 5 ∧
          τ'.shiftedView shiftR shiftB =
            loadMatUpdate LM A.updKindReg A.updRelReg (A.updArgRegs 0) (A.updArgRegs 1) A.updKReg
              (dbUpdateToMatUpdate mQ.head_not_mem u) (τ.shiftedView shiftR shiftB) := by
        cases u with
        | insert r hr t k =>
          rcases hcoords r hr t with ⟨hc0, hc1, hc2, hc3⟩
          have ht2 : τ.nReg 2 = if h : ∃ j : Fin (esArity Sch mQ.head r), 2 + j.val = 2 then
              (t (Classical.choose h)).val else σ.nReg 2 := by
            rw [h2']; simp [σ_load, loadDbUpdate_eq, URAMState.setNReg_eq, URAMState.setKReg_eq, A']
          have ht3 : τ.nReg 3 = if h : ∃ j : Fin (esArity Sch mQ.head r), 2 + j.val = 3 then
              (t (Classical.choose h)).val else σ.nReg 3 := by
            rw [h3']; simp [σ_load, loadDbUpdate_eq, URAMState.setNReg_eq, URAMState.setKReg_eq, A']
          exact matUpdateLoadOne_exec A LM mQ.head_not_mem shiftR shiftB le_rfl
            (.insert r hr t k) τ (h0'.trans hσ_load_0) (h1'.trans hσ_load_1)
            (hk'.trans hσ_load_k0) ⟨hc0, fun hm1 => by rw [ht2]; exact hc1 hm1,
              fun hm2 => by rw [ht2]; exact hc2 hm2,
              fun hm3 => by rw [ht2, ht3]; exact hc3 hm3⟩
        | delete r hr t =>
          rcases hcoords r hr t with ⟨hc0, hc1, hc2, hc3⟩
          have ht2 : τ.nReg 2 = if h : ∃ j : Fin (esArity Sch mQ.head r), 2 + j.val = 2 then
              (t (Classical.choose h)).val else σ.nReg 2 := by
            rw [h2']; simp [σ_load, loadDbUpdate_eq, URAMState.setNReg_eq, URAMState.setKReg_eq, A']
          have ht3 : τ.nReg 3 = if h : ∃ j : Fin (esArity Sch mQ.head r), 2 + j.val = 3 then
              (t (Classical.choose h)).val else σ.nReg 3 := by
            rw [h3']; simp [σ_load, loadDbUpdate_eq, URAMState.setNReg_eq, URAMState.setKReg_eq, A']
          exact matUpdateLoadOne_exec A LM mQ.head_not_mem shiftR shiftB le_rfl
            (.delete r hr t) τ (h0'.trans hσ_load_0) (h1'.trans hσ_load_1)
            (hk'.trans hσ_load_k0) ⟨hc0, fun hm1 => by rw [ht2]; exact hc1 hm1,
              fun hm2 => by rw [ht2]; exact hc2 hm2,
              fun hm3 => by rw [ht2, ht3]; exact hc3 hm3⟩
      rcases hload_aux with ⟨τ', t', hex', _, htv'⟩
      have ht5 : t' = 5 := by
        cases hex' with
        | seq h1s h2345 =>
          cases h1s; cases h2345 with
          | seq h2s h345 =>
            cases h2s; cases h345 with
            | seq h3s h45 =>
              cases h3s; cases h45 with
              | seq h4s h5s => cases h4s; cases h5s; rfl
      subst ht5
      rw [hv', hview_load] at htv'
      exact ⟨τ', hex', htv'⟩
    let σ_done : URAMState K :=
      σ.spliceShift shiftR shiftB
        (loadMatUpdate LM A.updKindReg A.updRelReg (A.updArgRegs 0) (A.updArgRegs 1) A.updKReg
          (dbUpdateToMatUpdate mQ.head_not_mem u) (σ.shiftedView shiftR shiftB))
    have hσ_done_v : σ_done.shiftedView shiftR shiftB =
        loadMatUpdate LM A.updKindReg A.updRelReg (A.updArgRegs 0) (A.updArgRegs 1) A.updKReg
          (dbUpdateToMatUpdate mQ.head_not_mem u) (σ.shiftedView shiftR shiftB) := by
      ext r <;> simp [σ_done, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
    rcases matUpdateSwitch_exec A shiftR shiftB le_rfl entries mi (matFilterMode Sch r₀)
        hentry_mem hentry_uniq σ_load hσ_load_1 (σ_done := σ_done) (t_done := 5)
        (fun τ h0' h1' h2' h3' hk' hv' => by
          rcases hload_one τ h0' h1' h2' h3' hk' hv' with ⟨τ', hex', htv'⟩
          exact ⟨τ', hex', htv'.trans hσ_done_v.symm⟩) with
      ⟨σ1, t1, hex1, ht1, hview1⟩
    let I := (esEncBase Sch mQ.head_not_mem).toMatInstance db
    let uM := dbUpdateToMatUpdate mQ.head_not_mem u
    rcases hu I (σ.shiftedView shiftR shiftB) uM hinv with ⟨τ2, t2, hex2, ht2, hinv2⟩
    let σ2 := σ1.spliceShift shiftR shiftB τ2
    have h1eq : σ1.shiftedView shiftR shiftB =
        loadMatUpdate LM A.updKindReg A.updRelReg (A.updArgRegs 0) (A.updArgRegs 1) A.updKReg
          uM (σ.shiftedView shiftR shiftB) := hview1.trans hσ_done_v
    have hex2' : URAMExec ops (A.update.shift shiftR shiftB) σ1 σ2 t2 :=
      (h1eq.symm ▸ hex2).shift_from shiftR shiftB
    have hview2 : σ2.shiftedView shiftR shiftB = τ2 := by
      ext r <;> simp [σ2, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
    have hlen_e : entries.length = LM.mats.length := by simp [entries]
    refine ⟨σ2, t1 + t2, .seq hex1 hex2', ?_, ?_⟩
    · rw [hlen_e] at ht1
      change t1 + t2 ≤ C_u' * (1 + 1)
      dsimp only [C_u']; omega
    · change Inv ((esEncBase Sch mQ.head_not_mem).toMatInstance (db.applyUpdate u))
        (σ2.shiftedView shiftR shiftB)
      rw [hview2, toMatInstance_applyUpdate mQ.head_not_mem db u]
      exact hinv2
  · -- 3. Enumeration
    intro db σ _ hinv
    let I := (esEncBase Sch mQ.head_not_mem).toMatInstance db
    rcases he I (σ.shiftedView shiftR shiftB) hinv with
      ⟨τ_e, t_i, outs, hex_i, ht_i, htr, hnd, hmem⟩
    let σ_e := σ.spliceShift shiftR shiftB τ_e
    have hex_i' : URAMExec ops A'.enumInit σ σ_e t_i := hex_i.shift_from shiftR shiftB
    have hview_e : σ_e.shiftedView shiftR shiftB = τ_e := by
      ext r <;> simp [σ_e, URAMState.shiftedView_eq, URAMState.spliceShift_eq]
    have htr_sh := enumTrace_shift (hview_e.symm ▸ htr)
    let castTup : (Fin 2 → ℕ+) → (Fin (esArity Sch mQ.head Q'.head) → ℕ+) :=
      fun d j => d ⟨j.val, by omega⟩
    have hcast_inj : Function.Injective castTup := fun d₁ d₂ h => by
      funext j; exact congrFun h ⟨j.val, by omega⟩
    let outs' : List ((Fin (esArity Sch mQ.head Q'.head) → ℕ+) × K) :=
      outs.map fun p => (castTup p.1, p.2)
    have htr' : EnumTrace ops A'.enumNext A'.doneReg A'.outRegs A'.outKReg (C_d * (1 + 1))
        σ_e outs' := by
      have haux : ∀ (τ : URAMState K) (l : List ((Fin 2 → ℕ+) × K)),
          EnumTrace ops (A.enumNext.shift shiftR shiftB) (A.doneReg + shiftR)
            (fun j => A.outRegs j + shiftR) (A.outKReg + shiftR) C_d τ l →
          EnumTrace ops A'.enumNext A'.doneReg A'.outRegs A'.outKReg (C_d * (1 + 1)) τ
            (l.map fun p => (castTup p.1, p.2)) := by
        intro τ l h
        induction h with
        | stop hex ht hdone => exact .stop hex (by omega) hdone
        | emit hex ht hnot hpos _ ih =>
          exact .emit hex (by omega) hnot (fun j => hpos ⟨j.val, by omega⟩) ih
      exact haux σ_e outs htr_sh
    have hnd' : outs'.Nodup :=
      hnd.map fun p₁ p₂ h => Prod.ext (hcast_inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
    have hmem' : ∀ p, p ∈ outs' ↔ p ∈ Q'.ansEnum db := by
      intro ⟨d, v⟩
      have hmQ_mem : mQ.head ∈ (Sch.extend mQ.head mQ.outType mQ.wellTyped.sizes_mem.1
          mQ.wellTyped.sizes_mem.2).mats := Finset.mem_insert_self _ _
      have hhead_eq : Q'.toFOQuery.evalHead db d =
          (mQ.eval I).entry mQ.head hmQ_mem (d ⟨0, by omega⟩) (d ⟨1, by omega⟩) := by
        rw [heval db d]
        let encExt := (esEncExt mQ).castVoc (congrArg (Vocab.extend (esVoc Sch mQ.head)) hHq.symm)
        let dQ : Fin (esArity Sch mQ.head Q.head) → ℕ+ := fun j => d ⟨j.val, by omega⟩
        have hsimI := hsim I
        have hrel := congrFun (congrArg (fun D => D.relVal Q.head (Finset.mem_insert_self _ _))
          hsimI) dQ
        have h1 : (Q.toFOQuery.eval ((esEncBase Sch mQ.head_not_mem).toDatabase I)).relVal Q.head
            (Finset.mem_insert_self _ _) dQ =
            Q.toFOQuery.evalHead ((esEncBase Sch mQ.head_not_mem).toDatabase I) dQ := by
          rw [FOQuery.eval_eq, Database.extend_eq]; simp only [CQ.toFOQuery_head, ↓reduceDIte]; rfl
        have h2 : (encExt.toDatabase (mQ.eval I)).relVal Q.head (Finset.mem_insert_self _ _) dQ =
            (mQ.eval I).entry mQ.head hmQ_mem (d ⟨0, by omega⟩) (d ⟨1, by omega⟩) := by
          refine (SchemaEncoding.toDatabase_relVal_apply encExt (mQ.eval I)
            (Finset.mem_insert_self _ _) dQ).trans ?_
          rw [encExt.tupleToCoords_two harQ]
          have hmat : encExt.matOf Q.head = mQ.head := by
            simp only [encExt, SchemaEncoding.castVoc_matOf, esEncExt_matOf]
            exact hHq
          have hentry_congr : ∀ {A₁ A₂ : M} (h₁ : A₁ ∈ mQ.extSchema.mats)
              (h₂ : A₂ ∈ mQ.extSchema.mats) (i j : ℕ+),
              A₁ = A₂ → (mQ.eval I).entry A₁ h₁ i j = (mQ.eval I).entry A₂ h₂ i j := by
            rintro _ _ _ _ _ _ rfl; rfl
          exact hentry_congr _ _ _ _ hmat
        have hcast_gen : ∀ {n m : ℕ} (h : n = m) (f : Fin n → ℕ+) (j : Fin m),
            cast (congrArg (fun k => Fin k → ℕ+) h) f j = f ⟨j.val, h ▸ j.isLt⟩ := by
          rintro _ _ rfl _ _; rfl
        have harg_eq :
            cast (by simp [hHq']; rfl :
                (Fin (esArity Sch mQ.head Q'.head) → ℕ+) =
                  (Fin (esArity Sch mQ.head Q.toFOQuery.head) → ℕ+)) d = dQ := by
          funext j
          exact hcast_gen (congrArg (esArity Sch mQ.head) hHq') d j
        exact (congrArg (Q.toFOQuery.evalHead
          ((esEncBase Sch mQ.head_not_mem).toDatabase I)) harg_eq).trans
          ((h1.symm.trans hrel.symm).trans h2)
      have hans_iff : ∀ (i j : ℕ+) (w : K),
          ((i, j), w) ∈ mQ.ansEnum I ↔
            (mQ.eval I).entry mQ.head hmQ_mem i j = w ∧ w ≠ 0 := by
        intro i j w
        have hentry_eval : (mQ.eval I).entry mQ.head hmQ_mem i j =
            if i.val - 1 < (I.sizeVal mQ.outType.1 mQ.wellTyped.sizes_mem.1).val then
              if j.val - 1 < (I.sizeVal mQ.outType.2 mQ.wellTyped.sizes_mem.2).val then
                SumMatlangExpr.evalEntry I (SumMatlangExpr.emptyVecVal K S) mQ.body i j
              else 0
            else 0 := by
          have hdim1 :
              ((mQ.eval I).dim (mQ.extSchema.typeOf mQ.head).1
                (mQ.extSchema.type_mem mQ.head hmQ_mem).1).val =
              (I.sizeVal mQ.outType.1 mQ.wellTyped.sizes_mem.1).val := by
            simp [SumMatlangQuery.eval_eq, MatInstance.dim_eq, MatInstance.extend_sizeVal,
              SumMatlangQuery.extSchema_eq, MatSchema.extend_eq]
          have hdim2 :
              ((mQ.eval I).dim (mQ.extSchema.typeOf mQ.head).2
                (mQ.extSchema.type_mem mQ.head hmQ_mem).2).val =
              (I.sizeVal mQ.outType.2 mQ.wellTyped.sizes_mem.2).val := by
            simp [SumMatlangQuery.eval_eq, MatInstance.dim_eq, MatInstance.extend_sizeVal,
              SumMatlangQuery.extSchema_eq, MatSchema.extend_eq]
          refine (MatInstance.entry_eq (mQ.eval I) mQ.head hmQ_mem i j).trans ?_
          by_cases hi' : i.val - 1 < (I.sizeVal mQ.outType.1 mQ.wellTyped.sizes_mem.1).val
          · have hi'' : i.val - 1 <
                ((mQ.eval I).dim (mQ.extSchema.typeOf mQ.head).1
                  (mQ.extSchema.type_mem mQ.head hmQ_mem).1).val := hdim1.symm ▸ hi'
            by_cases hj' : j.val - 1 < (I.sizeVal mQ.outType.2 mQ.wellTyped.sizes_mem.2).val
            · have hj'' : j.val - 1 <
                  ((mQ.eval I).dim (mQ.extSchema.typeOf mQ.head).2
                    (mQ.extSchema.type_mem mQ.head hmQ_mem).2).val := hdim2.symm ▸ hj'
              simp only [hi'', hj'', hi', hj', ↓reduceDIte, ↓reduceIte]
              simp only [SumMatlangQuery.eval_eq, MatInstance.extend_matVal_self,
                SumMatlangExpr.evalMat_eq]
              refine (mat_mpr_apply hdim1.symm hdim2.symm _ _ _ _).trans ?_
              change SumMatlangExpr.evalEntry I (SumMatlangExpr.emptyVecVal K S) mQ.body
                (succPNat (i.val - 1)) (succPNat (j.val - 1)) = _
              rw [succPNat_pred, succPNat_pred]
            · have hj'' : ¬ j.val - 1 <
                  ((mQ.eval I).dim (mQ.extSchema.typeOf mQ.head).2
                    (mQ.extSchema.type_mem mQ.head hmQ_mem).2).val := hdim2.symm ▸ hj'
              simp only [hi'', hj'', hi', hj', ↓reduceDIte, ↓reduceIte]
          · have hi'' : ¬ i.val - 1 <
                ((mQ.eval I).dim (mQ.extSchema.typeOf mQ.head).1
                  (mQ.extSchema.type_mem mQ.head hmQ_mem).1).val := hdim1.symm ▸ hi'
            simp only [hi'', hi', ↓reduceDIte, ↓reduceIte]
        rw [hentry_eval]
        simp only [SumMatlangQuery.ansEnum_eq, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hi, hj, hv, hnz⟩
          have hi' : i.val - 1 < (I.sizeVal mQ.outType.1 mQ.wellTyped.sizes_mem.1).val := by
            have := i.pos
            change i.val ≤ (I.sizeVal mQ.outType.1 mQ.wellTyped.sizes_mem.1).val at hi; omega
          have hj' : j.val - 1 < (I.sizeVal mQ.outType.2 mQ.wellTyped.sizes_mem.2).val := by
            have := j.pos
            change j.val ≤ (I.sizeVal mQ.outType.2 mQ.wellTyped.sizes_mem.2).val at hj; omega
          simp only [hi', hj', ↓reduceIte]; exact ⟨hv, hnz⟩
        · rintro ⟨hv, hnz⟩
          by_cases hi' : i.val - 1 < (I.sizeVal mQ.outType.1 mQ.wellTyped.sizes_mem.1).val
          · by_cases hj' : j.val - 1 < (I.sizeVal mQ.outType.2 mQ.wellTyped.sizes_mem.2).val
            · simp only [hi', hj', ↓reduceIte] at hv
              have hi : i.val ≤ (I.sizeVal mQ.outType.1 mQ.wellTyped.sizes_mem.1).val := by
                have := i.pos; omega
              have hj : j.val ≤ (I.sizeVal mQ.outType.2 mQ.wellTyped.sizes_mem.2).val := by
                have := j.pos; omega
              exact ⟨hi, hj, hv, hnz⟩
            · simp only [hi', hj', ↓reduceIte] at hv; exact absurd hv.symm hnz
          · simp only [hi', ↓reduceIte] at hv; exact absurd hv.symm hnz
      simp only [outs', List.mem_map, hmem, CQ.ansEnum_eq, FOQuery.ansEnum_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨d₀, v₀⟩, hp, rfl, rfl⟩
        rcases (hans_iff (d₀ 0) (d₀ 1) v₀).mp hp with ⟨hv₀, hnz₀⟩
        exact ⟨hhead_eq.trans hv₀, hnz₀⟩
      · rintro ⟨hv, hnz⟩
        refine ⟨(fun j => d ⟨j.val, by omega⟩, v), ?_, ?_, rfl⟩
        · exact (hans_iff (d ⟨0, by omega⟩) (d ⟨1, by omega⟩) v).mpr
            ⟨hhead_eq.symm.trans hv, hnz⟩
        · funext j; rfl
    exact ⟨σ_e, t_i, outs', hex_i', by change t_i ≤ C_d * (1 + 1); omega, htr', hnd', hmem'⟩
  · -- 4. Enumeration preserves `Inv`
    intro db σ σ' t _ hinv hex
    rcases hex with hex | hex
    · exact hpres _ _ _ t hinv (Or.inl hex.unshift.1)
    · exact hpres _ _ _ t hinv (Or.inr hex.unshift.1)

/-! ## 4. Main Matrix-Query Lower Bound Theorems -/

/-- **Theorem (`theo:lower-bound-q-hierarchical-matrix`, Appendix C)**: Let `mQ` be a
`conj-MATLANG` query over `Sch` with guarded dimensions and no repeated matrix symbols, and let `K`
be a nontrivial commutative semiring with a zero-sum-free prime subsemiring and `ops.extraBin = []`.
Under `OMvConjecture`, if `DynEval(mQ, Sch, K) ∈ Maintainable`, then `mQ` is equivalent (over every
`CommSemiring`) to a `qh-MATLANG` query. -/
public theorem theo_lower_bound_q_hierarchical_matrix
    [Nontrivial K] (hzsf : HasZeroSumFreePrimeSubsemiring K)
    {Sch : MatSchema M S} (ops : URAMOps K) (hextra : ops.extraBin = [])
    (LM : MatSchemaLayout Sch) (mQ : SumMatlangQuery M S Sch)
    (hconj : mQ.IsConj) (hguard : mQ.HasGuardedDims) (hnr : mQ.NoRepeatMat)
    (hOMv : OMvConjecture)
    (hM : MatMaintainable ops LM mQ) :
    ∃ (mQ' : MatlangQuery M S Sch) (heqH : mQ'.head = mQ.head) (heqt : mQ'.outType = mQ.outType),
      mQ'.IsQh ∧
      ∀ (K' : Type) [CommSemiring K'] (I : MatInstance K' Sch),
        mQ'.toSumQuery.eval I =
          (by
            have hsch : mQ'.toSumQuery.extSchema = mQ.extSchema := by
              simp only [MatlangQuery.toSumQuery, SumMatlangQuery.extSchema, heqH, heqt]
            exact hsch.symm ▸ mQ.eval I) := by
  classical
  rcases cq_domIneq_completion_coveredQH mQ hconj hguard hnr with
    ⟨Q, Q', hHq, hHq', τ, hbinQ, hwtQ, _, hQ'_sjf, hQ'_cd, hcov_iff, hsimQ, hevalQ'⟩
  have hmax : ∀ r ∈ (esVoc Sch mQ.head).rels, esArity Sch mQ.head r ≤ 2 := fun r _ => by
    simp only [esArity_eq]; split_ifs <;> omega
  have hQ'_maint : CQMaintainable ops (esLayout LM mQ.head) 2 hmax Q' :=
    matMaintainable_to_cqMaintainable ops LM mQ Q Q' hHq hHq' hmax (hsimQ K) (hevalQ' K) hM
  have hQ'_cov : Q'.IsCoveredQHierarchical :=
    theo_lower_bound_q_hierarchical hzsf ops hextra (esLayout LM mQ.head) 2 hmax Q'
      hQ'_sjf hQ'_cd hOMv hQ'_maint
  have hQ_cov : Q.IsCoveredQHierarchical := hcov_iff.mp hQ'_cov
  let encBase := esEncBase Sch mQ.head_not_mem
  let encExt := (esEncExt mQ).castVoc (congrArg (Vocab.extend (esVoc Sch mQ.head)) hHq.symm)
  have hmatOf_head : encExt.matOf Q.head = mQ.head := by
    have haux : ∀ (H' : M) (h : H' = mQ.head),
        ((esEncExt mQ).castVoc (congrArg (Vocab.extend (esVoc Sch mQ.head)) h.symm)).matOf H' =
          mQ.head := by
      rintro _ rfl; rfl
    exact haux Q.head hHq
  rcases (theo_qhLang_equiv_q_hierarchical_cq (Sch := Sch) (Voc := esVoc Sch mQ.head)).2
      Q hbinQ hQ_cov mQ.head mQ.outType mQ.wellTyped.sizes_mem.1 mQ.wellTyped.sizes_mem.2
      mQ.head_not_mem encExt encBase (SchemaEncoding.castVoc_hres _ ⟨rfl, rfl, rfl, rfl⟩)
      hmatOf_head τ hwtQ with
    ⟨mQ', heqH, heqt, hmQ'_qh, hsimM'⟩
  refine ⟨mQ', heqH, heqt, hmQ'_qh, fun K' _ I => ?_⟩
  have h1 := hsimQ K' I
  have h2 := hsimM' K' (encBase.toDatabase I) (encBase.toDatabase_isConsistent I)
  rw [← h1, encBase.toMatInstance_toDatabase I] at h2
  have htrans : ∀ {Sch₁ Sch₂ : MatSchema M S} (h : Sch₁ = Sch₂)
      (e : SchemaEncoding Sch₂ Q.toFOQuery.extVoc) (J : MatInstance K' Sch₂),
      (h.symm ▸ e).toMatInstance (e.toDatabase J) = h.symm ▸ J := by
    rintro _ _ rfl e J; exact e.toMatInstance_toDatabase J
  have hsch : mQ'.toSumQuery.extSchema = mQ.extSchema := by
    simp only [MatlangQuery.toSumQuery_head, MatlangQuery.toSumQuery_outType,
      SumMatlangQuery.extSchema_eq, heqH, heqt]
  exact h2.symm.trans (htrans hsch encExt (mQ.eval I))

/-- **Corollary (`cor:lower-bound-qh-matrix`, Section 6.2)**: Conditional dynamic maintainability
lower bound for `conj-MATLANG` queries with guarded dimensions and no repeated matrix symbols. -/
public theorem cor_lower_bound_qh_matrix
    [Nontrivial K] (hzsf : HasZeroSumFreePrimeSubsemiring K)
    {Sch : MatSchema M S} (ops : URAMOps K) (hextra : ops.extraBin = [])
    (LM : MatSchemaLayout Sch) (mQ : SumMatlangQuery M S Sch)
    (hconj : mQ.IsConj) (hguard : mQ.HasGuardedDims) (hnr : mQ.NoRepeatMat)
    (hOMv : OMvConjecture)
    (hM : MatMaintainable ops LM mQ) :
    ∃ (mQ' : MatlangQuery M S Sch) (heqH : mQ'.head = mQ.head) (heqt : mQ'.outType = mQ.outType),
      mQ'.IsQh ∧
      ∀ (K' : Type) [CommSemiring K'] (I : MatInstance K' Sch),
        mQ'.toSumQuery.eval I =
          (by
            have hsch : mQ'.toSumQuery.extSchema = mQ.extSchema := by
              simp only [MatlangQuery.toSumQuery, SumMatlangQuery.extSchema, heqH, heqt]
            exact hsch.symm ▸ mQ.eval I) :=
  theo_lower_bound_q_hierarchical_matrix hzsf ops hextra LM mQ hconj hguard hnr hOMv hM

end MatDynLower

end

end Papers.arxiv_2310_04118
