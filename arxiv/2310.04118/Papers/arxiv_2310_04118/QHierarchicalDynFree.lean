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

public import Papers.arxiv_2310_04118.QHierarchicalDynCore

import Mathlib.Tactic.Linarith

/-!
# Free-Node and Root Dynamic Update `URAM` Programs for q-Hierarchical Maintenance

This module implements `checkActiveProg`, `updateFreeNodeProg`, and `updateRootProg`, completing
the bottom-up constant-time node-update primitives over the `QHVTree` memory invariant
`PartialVTreeInv` from `QHierarchicalDynCore`.
-/

namespace Papers.arxiv_2310_04118

public section

namespace QHVTree

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
variable {Q : CQ arity C Voc} (T : QHVTree Q)

/-- Shared activity-check loop for a node `u`: sets `nReg (S0 + 3)` to `1` iff `kReg S0 ≠ 0` and
every `c ∈ T.freeChildren u` has `nMem (cntBank B0 c) (nReg S0) ≠ 0`, writing zero memory. -/
@[expose] public noncomputable def checkActiveProg (B0 : ℕ) (u : Option (Fin T.vars.length))
    (S0 : ℕ) : URAMStmt :=
  let childSteps : List URAMStmt := (T.freeChildren u).map fun c =>
    .seq (.instr (.nLoad (S0 + 5) (T.cntBank B0 c) S0))
      (.ifnz (S0 + 5) .skip (.instr (.nConst (S0 + 3) 0)))
  .seq (.instr (.kIsZero (S0 + 5) S0))
    (.seq (.ifnz (S0 + 5) (.instr (.nConst (S0 + 3) 0)) (.instr (.nConst (S0 + 3) 1)))
      (seqFold childSteps))

public theorem checkActiveProg_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (B0 : ℕ) (u : Option (Fin T.vars.length)) (S0 : ℕ) :
    (T.checkActiveProg B0 u S0).Valid ops := by
  refine ⟨trivial, ⟨trivial, trivial⟩, seqFold_valid ops fun s hs => ?_⟩
  rcases List.mem_map.mp hs with ⟨_, _, rfl⟩
  exact ⟨trivial, trivial, trivial⟩

public theorem checkActiveProg_exec {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (S : SumMaintainable ops) (B0 : ℕ)
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K)
    {done : Finset (Option (Fin T.vars.length))}
    (u : Option (Fin T.vars.length)) (hu : T.isAnc u (T.owner a₀))
    (hfc_done : ∀ c ∈ T.freeChildren u, T.isAnc (some c) (T.owner a₀) → some c ∈ done)
    (S0 : ℕ) {σ : URAMState K}
    (hinv : T.PartialVTreeInv hno hqh S B0 A (T.singleAtomUpdate A a₀ κ₀ v) done σ)
    (hnS0 : σ.nReg S0 = encodePNatTuple (T.restrictTuple hu κ₀))
    (hkS0 : σ.kReg S0 = T.localW (T.singleAtomUpdate A a₀ κ₀ v) u (T.restrictTuple hu κ₀)) :
    let A' := T.singleAtomUpdate A a₀ κ₀ v
    let κu := T.restrictTuple hu κ₀
    ∃ σ' t, URAMExec ops (T.checkActiveProg B0 u S0) σ σ' t ∧
      t ≤ 3 * (T.freeChildren u).length + 3 ∧
      σ'.nReg (S0 + 3) = @ite _ (T.isActive A' u κu) (Classical.propDecidable _) 1 0 ∧
      σ'.nReg S0 = encodePNatTuple κu ∧
      σ'.kReg = σ.kReg ∧ σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧
      (∀ r < S0, σ'.nReg r = σ.nReg r) := by
  classical
  intro A' κu
  let σ1 := (URAMInstr.kIsZero (S0 + 5) S0).step ops σ
  have h1_step : ∃ σ2, URAMExec ops
      (.ifnz (S0 + 5) (.instr (.nConst (S0 + 3) 0)) (.instr (.nConst (S0 + 3) 1))) σ1 σ2 2 ∧
      σ2.nReg (S0 + 3) = (if T.localW A' u κu ≠ 0 then 1 else 0) ∧
      σ2.nReg S0 = encodePNatTuple κu ∧
      σ2.kReg = σ.kReg ∧ σ2.nMem = σ.nMem ∧ σ2.kMem = σ.kMem ∧
      (∀ r < S0, σ2.nReg r = σ.nReg r) := by
    by_cases hlw : T.localW A' u κu = 0
    · have hf : σ1.nReg (S0 + 5) = 1 := by
        simp only [σ1, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self, hkS0]
        change (if T.localW A' u κu = 0 then 1 else 0) = 1
        simp only [hlw, ↓reduceIte]
      let σ2 := (URAMInstr.nConst (S0 + 3) 0).step ops σ1
      refine ⟨σ2, .ifnz_true (by omega) (.instr _ _), by simp [σ2, URAMInstr.step_eq,
        URAMState.setNReg_eq, hlw], ?_, rfl, rfl, rfl, fun r hr => ?_⟩
      · simp [σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq, hnS0]; rfl
      · simp [σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (by omega : r ≠ S0 + 3),
          Function.update_of_ne (by omega : r ≠ S0 + 5)]
    · have hf : σ1.nReg (S0 + 5) = 0 := by
        simp only [σ1, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self, hkS0]
        change (if T.localW A' u κu = 0 then 1 else 0) = 0
        simp only [hlw, ↓reduceIte]
      let σ2 := (URAMInstr.nConst (S0 + 3) 1).step ops σ1
      refine ⟨σ2, .ifnz_false hf (.instr _ _), by simp [σ2, URAMInstr.step_eq,
        URAMState.setNReg_eq, hlw], ?_, rfl, rfl, rfl, fun r hr => ?_⟩
      · simp [σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq, hnS0]; rfl
      · simp [σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (by omega : r ≠ S0 + 3),
          Function.update_of_ne (by omega : r ≠ S0 + 5)]
  rcases h1_step with ⟨σ2, hex2, h2_flag, h2_nS0, h2_kr, h2_nm, h2_km, h2_nr⟩
  -- Loop over `T.freeChildren u`
  have hloop : ∀ (cs : List (Fin T.vars.length))
      (hcs : ∀ c ∈ cs, c ∈ T.freeChildren u) (τ : URAMState K) (P : Prop),
      τ.nReg (S0 + 3) = (if P then 1 else 0) →
      τ.nReg S0 = encodePNatTuple κu →
      τ.kReg = σ.kReg → τ.nMem = σ.nMem → τ.kMem = σ.kMem → (∀ r < S0, τ.nReg r = σ.nReg r) →
      ∃ τ' tc, URAMExec ops (seqFold (cs.map fun c =>
          .seq (.instr (.nLoad (S0 + 5) (T.cntBank B0 c) S0))
            (.ifnz (S0 + 5) .skip (.instr (.nConst (S0 + 3) 0))))) τ τ' tc ∧
        tc ≤ 3 * cs.length ∧
        τ'.nReg (S0 + 3) = (if P ∧ ∀ c (hc : c ∈ cs),
          ∃ x : ℕ+, T.isActiveIdx A' c
            (T.childTuple c (T.parent_of_mem_freeChildren (hcs c hc)) κu x) then 1 else 0) ∧
        τ'.nReg S0 = encodePNatTuple κu ∧
        τ'.kReg = σ.kReg ∧ τ'.nMem = σ.nMem ∧ τ'.kMem = σ.kMem ∧
        (∀ r < S0, τ'.nReg r = σ.nReg r) := by
    intro cs
    induction cs with
    | nil =>
      intro _ τ P hf hnS0' hkr hnm hkm hnr
      exact ⟨τ, 0, .skip τ, by simp, by simpa using hf, hnS0', hkr, hnm, hkm, hnr⟩
    | cons c rest ih =>
      intro hcs τ P hf hnS0' hkr hnm hkm hnr
      have hc_mem : c ∈ T.freeChildren u := hcs c List.mem_cons_self
      have hpc : T.parent c = u := T.parent_of_mem_freeChildren hc_mem
      have hfc : T.isFreeNode (some c) = true := T.isFree_of_mem_freeChildren hc_mem
      have hc_fvn : c ∈ T.freeVarNodes := T.mem_freeVarNodes_iff.mpr hfc
      rcases List.mem_iff_getElem.mp hc_fvn with ⟨idx_n, hidx_lt, hidx_eq⟩
      let idx : Fin T.freeVarNodes.length := ⟨idx_n, hidx_lt⟩
      have hcnt_inv : ∀ pκ, σ.nMem (T.cntBank B0 c) (encodePNatTuple pκ) =
          T.activeCount (if some c ∈ done then A' else A) c rfl pκ := by
        have haux : ∀ (x y : Fin T.vars.length), x = y →
            (∀ pκ, σ.nMem (T.cntBank B0 x) (encodePNatTuple pκ) =
              T.activeCount (if some x ∈ done then A' else A) x rfl pκ) →
            ∀ pκ, σ.nMem (T.cntBank B0 y) (encodePNatTuple pκ) =
              T.activeCount (if some y ∈ done then A' else A) y rfl pκ := by
          rintro x _ rfl h; exact h
        exact haux T.freeVarNodes[idx] c hidx_eq (hinv.2.2.1 idx).2.1
      let pκ : Fin (T.anc (T.parent c)).length → ℕ+ := fun r => κu (Fin.cast (by rw [hpc]) r)
      have hcnt_val : σ.nMem (T.cntBank B0 c) (encodePNatTuple κu) =
          T.activeCount A' c hpc κu := by
        have h1 := hcnt_inv pκ
        have hlen_c : (T.anc (T.parent c)).length = (T.anc u).length := by rw [hpc]
        rw [← encodePNatTuple_cast hlen_c κu, h1]
        have hst_eq : T.activeCount (if some c ∈ done then A' else A) c rfl pκ =
            T.activeCount A' c rfl pκ := by
          by_cases hmem : some c ∈ done
          · simp [hmem]
          · simp only [hmem, ↓reduceIte]
            have hnot : ¬ T.isAnc (some c) (T.owner a₀) := fun h => hmem (hfc_done c hc_mem h)
            simp only [activeCount_eq]; congr 1; ext x
            exact (T.isActiveIdx_singleAtomUpdate_of_not_onPath A a₀ κ₀ v c _
              (T.not_onPath_of_not_isAnc _ hnot)).symm
        rw [hst_eq]
        have hcast_cnt : ∀ {u' : Option (Fin T.vars.length)} (h : T.parent c = u')
            (κ' : Fin (T.anc u').length → ℕ+),
            T.activeCount A' c rfl (fun r => κ' (Fin.cast (by rw [h]) r)) =
              T.activeCount A' c h κ' := by
          rintro _ rfl _; rfl
        exact hcast_cnt hpc κu
      let τ1 := (URAMInstr.nLoad (S0 + 5) (T.cntBank B0 c) S0).step ops τ
      have hτ1_5 : τ1.nReg (S0 + 5) = T.activeCount A' c hpc κu := by
        simp [τ1, URAMInstr.step_eq, URAMState.setNReg_eq, hnm, hnS0', hcnt_val]
      have hex_iff : T.activeCount A' c hpc κu ≠ 0 ↔
          ∃ x : ℕ+, T.isActiveIdx A' c (T.childTuple c hpc κu x) := by
        rw [← Nat.pos_iff_ne_zero]
        exact T.activeCount_pos_iff hno hqh A' c hpc κu
      have hstep : ∃ τ2 t2,
          URAMExec ops (.ifnz (S0 + 5) .skip (.instr (.nConst (S0 + 3) 0))) τ1 τ2 t2 ∧
          t2 ≤ 2 ∧
          τ2.nReg (S0 + 3) = (if P ∧ ∃ x : ℕ+, T.isActiveIdx A' c (T.childTuple c hpc κu x)
            then 1 else 0) ∧
          τ2.nReg S0 = encodePNatTuple κu ∧
          τ2.kReg = σ.kReg ∧ τ2.nMem = σ.nMem ∧ τ2.kMem = σ.kMem ∧
          (∀ r < S0, τ2.nReg r = σ.nReg r) := by
        by_cases hnz : T.activeCount A' c hpc κu = 0
        · have hno_ex : ¬ ∃ x : ℕ+, T.isActiveIdx A' c (T.childTuple c hpc κu x) :=
            fun h => hex_iff.mpr h hnz
          let τ2 := (URAMInstr.nConst (S0 + 3) 0).step ops τ1
          refine ⟨τ2, 2, .ifnz_false (by rw [hτ1_5, hnz]) (.instr _ _), le_rfl,
            by simp [τ2, URAMInstr.step_eq, URAMState.setNReg_eq, hno_ex], ?_, hkr, hnm, hkm,
            fun r hr => ?_⟩
          · simp [τ2, τ1, URAMInstr.step_eq, URAMState.setNReg_eq, hnS0']
          · simp [τ2, τ1, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne (by omega : r ≠ S0 + 3),
              Function.update_of_ne (by omega : r ≠ S0 + 5), hnr r hr]
        · have hex_c : ∃ x : ℕ+, T.isActiveIdx A' c (T.childTuple c hpc κu x) :=
            hex_iff.mp hnz
          refine ⟨τ1, 1, .ifnz_true (by rw [hτ1_5]; exact hnz) (.skip τ1), by omega, ?_, ?_,
            hkr, hnm, hkm, fun r hr => ?_⟩
          · simp [τ1, URAMInstr.step_eq, URAMState.setNReg_eq, hf, hex_c]
          · simp [τ1, URAMInstr.step_eq, URAMState.setNReg_eq, hnS0']
          · simp [τ1, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne (by omega : r ≠ S0 + 5), hnr r hr]
      rcases hstep with ⟨τ2, t2, hex2', ht2', h2_f, h2_n, h2_kr, h2_nm, h2_km, h2_nr⟩
      rcases ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) τ2
          (P ∧ ∃ x : ℕ+, T.isActiveIdx A' c (T.childTuple c hpc κu x))
          (by rw [h2_f]; by_cases h : (P ∧ ∃ x, T.isActiveIdx A' c (T.childTuple c hpc κu x)) <;>
            simp [h])
          h2_n h2_kr h2_nm h2_km h2_nr with
        ⟨τ', tre, hexre, htre, hre_f, hre_n, hre_kr, hre_nm, hre_km, hre_nr⟩
      refine ⟨τ', (1 + t2) + tre, .seq (.seq (.instr _ _) hex2') hexre,
        by simp only [List.length_cons]; omega, ?_, hre_n, hre_kr, hre_nm, hre_km, hre_nr⟩
      rw [hre_f]
      congr 1; apply propext
      constructor
      · rintro ⟨⟨hP, hex1⟩, hrest⟩
        refine ⟨hP, fun c' hc' => ?_⟩
        rcases List.mem_cons.mp hc' with rfl | hmr
        · exact hex1
        · exact hrest c' hmr
      · rintro ⟨hP, hall⟩
        exact ⟨⟨hP, hall c List.mem_cons_self⟩, fun c' hm => hall c' (List.mem_cons_of_mem _ hm)⟩
  rcases hloop (T.freeChildren u) (fun _ h => h) σ2 (T.localW A' u κu ≠ 0)
      (by rw [h2_flag]; by_cases h : T.localW A' u κu ≠ 0 <;> simp [h])
      h2_nS0 h2_kr h2_nm h2_km h2_nr with
    ⟨σ3, tc, hexc, htc, h3_f, h3_nS0, h3_kr, h3_nm, h3_km, h3_nr⟩
  have hact_iff : T.isActive A' u κu ↔
      T.localW A' u κu ≠ 0 ∧ ∀ c (hc : c ∈ T.freeChildren u),
        ∃ x : ℕ+, T.isActiveIdx A' c
          (T.childTuple c (T.parent_of_mem_freeChildren hc) κu x) := by
    cases u with
    | none =>
      have hκ : κu = Fin.elim0 := funext fun r => nomatch r
      rw [hκ]; rfl
    | some i => exact T.isActiveIdx_iff A' i κu
  refine ⟨σ3, 1 + (2 + tc), .seq (.instr _ _) (.seq hex2 hexc), by omega, ?_, h3_nS0, h3_kr,
    h3_nm, h3_km, h3_nr⟩
  rw [h3_f]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hact_iff.mpr h1) h2
  · exact absurd (hact_iff.mp h2) h1
  · rfl

/-- Update a free variable node `idx : Fin T.freeVarNodes.length` (`i := T.freeVarNodes[idx]`):
recompute `localW` & `isActive`, update `actBank`, `cntBank`, and `freeDLBase idx`. -/
@[expose] public noncomputable def updateFreeNodeProg {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (B0 : ℕ) (S : SumMaintainable ops) (idx : Fin T.freeVarNodes.length)
    (baseR : ℕ) : URAMStmt :=
  let i := T.freeVarNodes[idx]
  let S0 := baseR + T.vars.length
  let pLen := (T.anc (T.parent i)).length
  let pKeyRegs : Fin pLen → ℕ := fun r => baseR + r.val
  let valRegs : Fin 1 → ℕ := fun _ => baseR + pLen
  .seq (T.computeLocalWProg B0 S (some i) baseR)
    (.seq (T.checkActiveProg B0 (some i) S0)
      (.seq (.instr (.nLoad (S0 + 2) (T.actBank B0 i) S0))
        (.seq (.instr (.nStore (T.actBank B0 i) S0 (S0 + 3)))
          (.seq (progEncodeTuple pKeyRegs (S0 + 1) (S0 + 6) (S0 + 7))
            (.seq (.instr (.nLoad (S0 + 4) (T.cntBank B0 i) (S0 + 1)))
              (.seq (.instr (.nBin .add (S0 + 4) (S0 + 4) (S0 + 3)))
                (.seq (.instr (.nBin .sub (S0 + 4) (S0 + 4) (S0 + 2)))
                  (.seq (.instr (.nStore (T.cntBank B0 i) (S0 + 1) (S0 + 4)))
                    (.seq (.ifnz (S0 + 3) (.instr (.kCopy (S0 + 2) S0)) (.instr (.kZero (S0 + 2))))
                      (dlSetProg (T.freeDLBase B0 S.bankWidth idx)
                        pKeyRegs valRegs (S0 + 2) (S0 + 8)))))))))))

public theorem updateFreeNodeProg_valid {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (B0 : ℕ) (S : SumMaintainable ops) (idx : Fin T.freeVarNodes.length) (baseR : ℕ) :
    (T.updateFreeNodeProg B0 S idx baseR).Valid ops :=
  ⟨T.computeLocalWProg_valid B0 S _ baseR, T.checkActiveProg_valid ops B0 _ _,
    trivial, trivial, progEncodeTuple_valid ops _ _ _ _,
    trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩,
    dlSetProg_valid ops _ _ _ _ _⟩

/-- Step bound for `updateFreeNodeProg` at free variable node `idx`. -/
@[expose] public noncomputable def updateFreeNodeBound {K : Type*} [CommSemiring K]
  {ops : URAMOps K}
    (S : SumMaintainable ops) (idx : Fin T.freeVarNodes.length) : ℕ :=
  let i := T.freeVarNodes[idx]
  T.computeLocalWBound S (some i) + 3 * (T.freeChildren (some i)).length +
    14 * (T.anc (T.parent i)).length + 52

public theorem updateFreeNodeProg_exec {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (S : SumMaintainable ops) (B0 : ℕ)
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K)
    {done : Finset (Option (Fin T.vars.length))}
    (idx : Fin T.freeVarNodes.length)
    (hi : T.isAnc (some T.freeVarNodes[idx]) (T.owner a₀))
    (hnot_done : some T.freeVarNodes[idx] ∉ done)
    (hbc_done : ∀ c ∈ T.boundChildren (some T.freeVarNodes[idx]),
      T.isAnc (some c) (T.owner a₀) → some c ∈ done)
    (hfc_done : ∀ c ∈ T.freeChildren (some T.freeVarNodes[idx]),
      T.isAnc (some c) (T.owner a₀) → some c ∈ done)
    (baseR : ℕ) {σ : URAMState K}
    (hinv : T.PartialVTreeInv hno hqh S B0 A (T.singleAtomUpdate A a₀ κ₀ v) done σ)
    (hregs : ∀ r : Fin (T.anc (some T.freeVarNodes[idx])).length,
      σ.nReg (baseR + r.val) = (T.restrictTuple hi κ₀ r).val) :
    let S0 := baseR + T.vars.length
    ∃ σ' t, URAMExec ops (T.updateFreeNodeProg B0 S idx baseR) σ σ' t ∧
      t ≤ T.updateFreeNodeBound S idx ∧
      T.PartialVTreeInv hno hqh S B0 A (T.singleAtomUpdate A a₀ κ₀ v)
        (insert (some T.freeVarNodes[idx]) done) σ' ∧
      (∀ r < S0, σ'.nReg r = σ.nReg r) ∧
      (∀ b, b < B0 → σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  classical
  intro S0
  set i := T.freeVarNodes[idx] with hi_def
  let A' := T.singleAtomUpdate A a₀ κ₀ v
  let κi := T.restrictTuple hi κ₀
  let pκ := T.parentTuple i κi
  let pLen := (T.anc (T.parent i)).length
  have hp_len : pLen + 1 = (T.anc (some i)).length := by
    change (T.anc (T.parent i)).length + 1 = (T.ancIdx i).length
    rw [T.ancIdx_eq i]; simp
  have hanc_le : (T.anc (some i)).length ≤ T.vars.length := by
    have hnodup := T.anc_nodup (some i)
    have hcard := Finset.card_le_card (Finset.subset_univ (T.anc (some i)).toFinset)
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_fin] at hcard; exact hcard
  -- Step 1: compute `localW A' (some i) κi`
  rcases T.computeLocalWProg_exec hno hqh S B0 A a₀ κ₀ v (some i) hi hbc_done baseR hinv hregs with
    ⟨σ1, t1, hex1, ht1, h1_nS0, h1_kS0, h1_nr, h1_nm, h1_km⟩
  -- Step 2: check `isActive A' (some i) κi`
  have hinv1 : T.PartialVTreeInv hno hqh S B0 A A' done σ1 := by
    rcases hinv with ⟨hat, hbd, hfr, hrt⟩
    exact ⟨by simpa [h1_km] using hat,
      fun j hbj => ⟨by simpa [h1_km] using (hbd j hbj).1,
        sumShiftedInv_frame S (σ₁ := σ) _ _
          (fun b _ _ => ⟨congrFun h1_nm.symm b, congrFun h1_km.symm b⟩) (hbd j hbj).2⟩,
      fun jdx => ⟨by simpa [h1_nm] using (hfr jdx).1, by simpa [h1_nm] using (hfr jdx).2.1,
        let ⟨rep⟩ := (hfr jdx).2.2
        ⟨rep.frame fun b _ _ => ⟨congrFun h1_nm.symm b, congrFun h1_km.symm b⟩⟩⟩,
      let ⟨rep⟩ := hrt
      ⟨rep.frame fun b _ _ => ⟨congrFun h1_nm.symm b, congrFun h1_km.symm b⟩⟩⟩
  rcases T.checkActiveProg_exec hno hqh S B0 A a₀ κ₀ v (some i) hi hfc_done S0 hinv1
      h1_nS0 h1_kS0 with
    ⟨σ2, t2, hex2, ht2, h2_act, h2_nS0, h2_kr, h2_nm, h2_km, h2_nr⟩
  have h2_nr' : ∀ r < S0, σ2.nReg r = σ.nReg r := fun r hr => (h2_nr r hr).trans (h1_nr r hr)
  have h2_nm' : σ2.nMem = σ.nMem := h2_nm.trans h1_nm
  have h2_km' : σ2.kMem = σ.kMem := h2_km.trans h1_km
  -- Step 3: update `actBank B0 i`
  let σ3 := (URAMInstr.nLoad (S0 + 2) (T.actBank B0 i) S0).step ops σ2
  let σ4 := (URAMInstr.nStore (T.actBank B0 i) S0 (S0 + 3)).step ops σ3
  have h3_oldAct : σ3.nReg (S0 + 2) = if T.isActiveIdx A i κi then 1 else 0 := by
    simp only [σ3, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self, h2_nm', h2_nS0]
    have h : σ.nMem (T.actBank B0 i) (encodePNatTuple κi) =
        if T.isActiveIdx (if some i ∈ done then A' else A) i κi then 1 else 0 :=
      (hinv.2.2.1 idx).1 κi
    simp only [hnot_done, ↓reduceIte] at h
    exact h
  have h4_actBank : ∀ κ, σ4.nMem (T.actBank B0 i) (encodePNatTuple κ) =
      if T.isActiveIdx A' i κ then 1 else 0 := by
    intro κ
    simp only [σ4, σ3, URAMInstr.step_eq, URAMState.setNMem_eq, Function.update_self,
      URAMState.setNReg_eq, Function.update_of_ne (by omega : S0 ≠ S0 + 2),
      Function.update_of_ne (by omega : S0 + 3 ≠ S0 + 2), h2_nS0, h2_act, Function.update_apply]
    by_cases hκ : κ = κi
    · subst hκ; simp only [κi, ↓reduceIte]; rfl
    · have hne : encodePNatTuple κ ≠ encodePNatTuple (T.restrictTuple hi κ₀) :=
        fun h => hκ (encodePNatTuple_injective _ h)
      simp only [hne, ↓reduceIte]; rw [h2_nm']
      have h : σ.nMem (T.actBank B0 i) (encodePNatTuple κ) =
          if T.isActiveIdx (if some i ∈ done then A' else A) i κ then 1 else 0 :=
        (hinv.2.2.1 idx).1 κ
      simp only [hnot_done, ↓reduceIte] at h
      rw [h]
      have heq := T.isActiveIdx_singleAtomUpdate_of_not_onPath A a₀ κ₀ v i κ
        fun ⟨_, he⟩ => hκ he
      by_cases hc : T.isActiveIdx A i κ
      · have hc' : T.isActiveIdx A' i κ := heq.mpr hc
        simp only [hc, hc', ↓reduceIte]
      · have hc' : ¬ T.isActiveIdx A' i κ := mt heq.mp hc
        simp only [hc, hc', ↓reduceIte]
  -- Step 4: encode `pκ` into `nReg (S0 + 1)`
  let pKeyRegs : Fin pLen → ℕ := fun r => baseR + r.val
  let valRegs : Fin 1 → ℕ := fun _ => baseR + pLen
  rcases progEncodeTuple_exec ops pKeyRegs (dst := S0 + 1) (t₁ := S0 + 6) (t₂ := S0 + 7)
      (by omega) (by omega) (by omega)
      (fun r => ⟨by dsimp [pKeyRegs, S0]; omega, by dsimp [pKeyRegs, S0]; omega,
        by dsimp [pKeyRegs, S0]; omega⟩) σ4 with
    ⟨σ5, hex5, h5_dst, h5_nm, h5_km, h5_kr, h5_reg⟩
  have h5_pκ : σ5.nReg (S0 + 1) = encodePNatTuple pκ := by
    rw [h5_dst]; dsimp only [encodePNatTuple_eq]; congr 1; funext r
    change σ4.nReg (baseR + r.val) = _
    have hr_lt : baseR + r.val < S0 := by dsimp [S0]; omega
    have h4_r : σ4.nReg (baseR + r.val) = σ2.nReg (baseR + r.val) := by
      simp [σ4, σ3, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
        Function.update_of_ne (by omega : baseR + r.val ≠ S0 + 2)]
    rw [h4_r, h2_nr' _ hr_lt]
    exact hregs ⟨r.val, by simp only [← hi_def]; omega⟩
  have h5_oldAct : σ5.nReg (S0 + 2) = if T.isActiveIdx A i κi then 1 else 0 := by
    rw [h5_reg (S0 + 2) (by omega) (by omega) (by omega)]; exact h3_oldAct
  have h5_newAct : σ5.nReg (S0 + 3) = if T.isActiveIdx A' i κi then 1 else 0 := by
    rw [h5_reg (S0 + 3) (by omega) (by omega) (by omega)]
    have h4_r : σ4.nReg (S0 + 3) = σ2.nReg (S0 + 3) := by
      simp [σ4, σ3, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq]
    rw [h4_r, h2_act]; rfl
  have h5_nr : ∀ r < S0, σ5.nReg r = σ.nReg r := fun r hr => by
    rw [h5_reg r (by omega) (by omega) (by omega)]
    have h4_r : σ4.nReg r = σ2.nReg r := by
      simp [σ4, σ3, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
        Function.update_of_ne (by omega : r ≠ S0 + 2)]
    rw [h4_r, h2_nr' r hr]
  -- Step 5: update `cntBank B0 i`
  let σ6 := (URAMInstr.nLoad (S0 + 4) (T.cntBank B0 i) (S0 + 1)).step ops σ5
  let σ7 := (URAMInstr.nBin .add (S0 + 4) (S0 + 4) (S0 + 3)).step ops σ6
  let σ8 := (URAMInstr.nBin .sub (S0 + 4) (S0 + 4) (S0 + 2)).step ops σ7
  let σ9 := (URAMInstr.nStore (T.cntBank B0 i) (S0 + 1) (S0 + 4)).step ops σ8
  have h6_oldCnt : σ6.nReg (S0 + 4) = T.activeCount A i rfl pκ := by
    simp only [σ6, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self, h5_nm, h5_pκ]
    have hne_ac : T.cntBank B0 i ≠ T.actBank B0 i := by simp only [cntBank_eq, actBank_eq]; omega
    simp only [σ4, σ3, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
      Function.update_of_ne hne_ac, h2_nm']
    have h : σ.nMem (T.cntBank B0 i) (encodePNatTuple pκ) =
        T.activeCount (if some i ∈ done then A' else A) i rfl pκ :=
      (hinv.2.2.1 idx).2.1 pκ
    simp only [hnot_done, ↓reduceIte] at h
    exact h
  have hpκ_eq : pκ = T.restrictTuple
      (T.isAnc_trans (T.isAnc_of_isAnc_parent (T.isAnc_refl (T.parent i))) hi) κ₀ := by
    have h1 := T.restrictTuple_trans
      (T.isAnc_of_isAnc_parent (T.isAnc_refl (T.parent i))) hi κ₀
    have h2 : T.parentTuple i κi =
        T.restrictTuple (T.isAnc_of_isAnc_parent (T.isAnc_refl (T.parent i))) κi :=
      (T.restrictTuple_parent i κi).symm
    exact h2.trans h1
  have h8_newCnt : σ8.nReg (S0 + 4) = T.activeCount A' i rfl pκ := by
    have hcnt_rel := T.activeCount_singleAtomUpdate_at_child hno hqh A a₀ κ₀ v i rfl hi pκ hpκ_eq
    have h6_2 : σ6.nReg (S0 + 2) = if T.isActiveIdx A i κi then 1 else 0 := by
      simp [σ6, URAMInstr.step_eq, URAMState.setNReg_eq, h5_oldAct]
    have h6_3 : σ6.nReg (S0 + 3) = if T.isActiveIdx A' i κi then 1 else 0 := by
      simp [σ6, URAMInstr.step_eq, URAMState.setNReg_eq, h5_newAct]
    simp only [σ8, σ7, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
      Function.update_self,
      Function.update_of_ne (by omega : S0 + 2 ≠ S0 + 4), h6_2, h6_3, h6_oldCnt]
    dsimp only [A', κi] at hcnt_rel ⊢
    omega
  have h9_cntBank : ∀ pκ', σ9.nMem (T.cntBank B0 i) (encodePNatTuple pκ') =
      T.activeCount A' i rfl pκ' := by
    intro pκ'
    have h8_pκ : σ8.nReg (S0 + 1) = encodePNatTuple pκ := by
      simp [σ8, σ7, σ6, URAMInstr.step_eq, URAMState.setNReg_eq, h5_pκ]
    simp only [σ9, URAMInstr.step_eq, URAMState.setNMem_eq, Function.update_self, h8_pκ, h8_newCnt,
      Function.update_apply]
    by_cases hp' : pκ' = pκ
    · subst hp'; simp
    · have hne : encodePNatTuple pκ' ≠ encodePNatTuple pκ :=
        fun h => hp' (encodePNatTuple_injective _ h)
      simp only [hne, ↓reduceIte]
      have h8_nm : σ8.nMem (T.cntBank B0 i) = σ.nMem (T.cntBank B0 i) := by
        change σ5.nMem (T.cntBank B0 i) = _
        rw [h5_nm]
        have hne_ac : T.cntBank B0 i ≠ T.actBank B0 i := by
          simp only [cntBank_eq, actBank_eq]; omega
        simp [σ4, σ3, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
          Function.update_of_ne hne_ac, h2_nm']
      rw [h8_nm]
      have h : σ.nMem (T.cntBank B0 i) (encodePNatTuple pκ') =
          T.activeCount (if some i ∈ done then A' else A) i rfl pκ' :=
        (hinv.2.2.1 idx).2.1 pκ'
      simp only [hnot_done, ↓reduceIte] at h
      rw [h]
      have hnot_op : ¬ T.onPath (T.parent i) pκ' a₀ κ₀ :=
        fun ⟨_, heq⟩ => hp' (heq.trans hpκ_eq.symm)
      exact (T.activeCount_singleAtomUpdate_of_not_onPath A a₀ κ₀ v i rfl pκ' hnot_op).symm
  -- Step 6: compute `activeWeight A' (some i) κi` into `kReg (S0 + 2)`
  have h9_newAct : σ9.nReg (S0 + 3) = if T.isActiveIdx A' i κi then 1 else 0 := by
    simp [σ9, σ8, σ7, σ6, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq, h5_newAct]
  have h9_kS0 : σ9.kReg S0 = T.localW A' (some i) κi := by
    change σ5.kReg S0 = _; rw [h5_kr]; exact (congrFun h2_kr S0).trans h1_kS0
  have h9_nr : ∀ r < S0, σ9.nReg r = σ.nReg r := fun r hr => by
    have h9_r : σ9.nReg r = σ5.nReg r := by
      simp [σ9, σ8, σ7, σ6, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
        Function.update_of_ne (by omega : r ≠ S0 + 4)]
    rw [h9_r, h5_nr r hr]
  have h9_nm_other : ∀ b, b ≠ T.actBank B0 i → b ≠ T.cntBank B0 i → σ9.nMem b = σ.nMem b := by
    intro b h1 h2
    have h9_b : σ9.nMem b = σ5.nMem b := by
      simp [σ9, σ8, σ7, σ6, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
        Function.update_of_ne h2]
    rw [h9_b, h5_nm]
    simp [σ4, σ3, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
      Function.update_of_ne h1, h2_nm']
  have h9_km : σ9.kMem = σ.kMem := h5_km.trans h2_km'
  have hactW_step : ∃ σ10,
      URAMExec ops (.ifnz (S0 + 3) (.instr (.kCopy (S0 + 2) S0)) (.instr (.kZero (S0 + 2))))
        σ9 σ10 2 ∧
      σ10.kReg (S0 + 2) = T.activeWeight A' (some i) κi ∧
      σ10.nReg = σ9.nReg ∧ σ10.nMem = σ9.nMem ∧ σ10.kMem = σ.kMem := by
    by_cases hact : T.isActiveIdx A' i κi
    · let σ10 := (URAMInstr.kCopy (S0 + 2) S0).step ops σ9
      refine ⟨σ10, .ifnz_true (by rw [h9_newAct]; simp only [hact, ↓reduceIte]; omega) (.instr _ _),
        ?_, rfl, rfl, h9_km⟩
      simp [σ10, URAMInstr.step_eq, URAMState.setKReg_eq, h9_kS0, activeWeight_eq,
        isActive_some, hact]
    · let σ10 := (URAMInstr.kZero (S0 + 2)).step ops σ9
      refine ⟨σ10, .ifnz_false (by rw [h9_newAct]; simp only [hact, ↓reduceIte]) (.instr _ _), ?_,
        rfl, rfl, h9_km⟩
      simp [σ10, URAMInstr.step_eq, URAMState.setKReg_eq, activeWeight_eq,
        isActive_some, hact]
  rcases hactW_step with ⟨σ10, hex10, h10_k, h10_nr, h10_nm, h10_km⟩
  -- Step 7: call `dlSetProg` on `freeDLBase B0 S.bankWidth idx`
  have hdl_old : DLInv (T.freeDLBase B0 S.bankWidth idx) pLen 1 (T.freeDLMap A i) σ10 := by
    have h := (hinv.2.2.1 idx).2.2
    rw [← hi_def] at h
    simp only [hnot_done, ↓reduceIte] at h
    rcases h with ⟨rep⟩
    refine ⟨rep.frame fun b hb1 _ => ?_⟩
    exact ⟨by rw [h10_nm, h9_nm_other b
        (by simp only [freeDLBase_eq, rootDLBase_eq, actBank_eq] at *; omega)
        (by simp only [freeDLBase_eq, rootDLBase_eq, cntBank_eq] at *; omega)],
      by rw [h10_km]⟩
  rcases hdl_old with ⟨rep_old⟩
  have hkey_regs10 : ∀ r : Fin pLen, σ10.nReg (pKeyRegs r) = (pκ r).val := fun r => by
    rw [h10_nr, h9_nr (baseR + r.val) (by dsimp [S0]; omega)]
    exact hregs ⟨r.val, by simp only [← hi_def]; omega⟩
  have hval_regs10 : ∀ j : Fin 1, σ10.nReg (valRegs j) =
      ((fun _ : Fin 1 => T.selfVal i κi) j).val := fun _ => by
    rw [h10_nr, h9_nr (baseR + pLen) (by dsimp [S0]; omega)]
    exact hregs ⟨pLen, by simp only [← hi_def]; omega⟩
  rcases dlSetProg_exec ops (B := T.freeDLBase B0 S.bankWidth idx) (keyRegs := pKeyRegs)
      (valRegs := valRegs) (kSrc := S0 + 2) (s0 := S0 + 8)
      (fun r => by dsimp [pKeyRegs, S0]; omega)
      (fun _ => by dsimp [valRegs, S0]; omega)
      rep_old hkey_regs10 hval_regs10 with
    ⟨σ11, t_dl, hex_dl, ht_dl, hdl_new, _, h11_nr, h11_mem⟩
  have hmap_new : Function.update (T.freeDLMap A i) pκ
      (Function.update (T.freeDLMap A i pκ) (fun _ => T.selfVal i κi) (σ10.kReg (S0 + 2))) =
      T.freeDLMap A' i := by
    funext pκ' x
    by_cases hp' : pκ' = pκ
    · subst hp'
      simp only [Function.update_self]
      by_cases hx : x = fun _ => T.selfVal i κi
      · subst hx
        simp only [Function.update_self, h10_k, freeDLMap_eq]
        exact congrArg (T.activeWeight A' (some i)) (T.snocTuple_parentTuple_selfVal i κi).symm
      · rw [Function.update_of_ne hx]
        simp only [freeDLMap_eq, activeWeight_eq, isActive_some]
        have hne_x : x 0 ≠ T.selfVal i κi := fun h => hx (funext fun j => by
          have hj : j = 0 := Subsingleton.elim _ _; rw [hj, h])
        have hne_κ : T.snocTuple i pκ (x 0) ≠ κi := fun heq => hne_x (by
          have := congrArg (T.selfVal i) heq; rwa [T.selfVal_snocTuple] at this)
        have hact_eq := T.isActiveIdx_singleAtomUpdate_of_not_onPath A a₀ κ₀ v i
          (T.snocTuple i pκ (x 0)) fun ⟨_, he⟩ => hne_κ he
        have hlw_eq := T.localW_singleAtomUpdate_of_not_onPath A a₀ κ₀ v (some i)
          (T.snocTuple i pκ (x 0)) fun ⟨_, he⟩ => hne_κ he
        dsimp only [A']
        by_cases hc : T.isActiveIdx A i (T.snocTuple i pκ (x 0))
        · have hc' := hact_eq.mpr hc
          simp only [hc, hc', ↓reduceIte, hlw_eq]
        · have hc' := mt hact_eq.mp hc
          simp only [hc, hc', ↓reduceIte]
    · rw [Function.update_of_ne hp']
      simp only [freeDLMap_eq, activeWeight_eq, isActive_some]
      have hne_κ : T.snocTuple i pκ' (x 0) ≠ κi := fun heq => hp' (by
        have := congrArg (T.parentTuple i) heq; rwa [T.parentTuple_snocTuple] at this)
      have hact_eq := T.isActiveIdx_singleAtomUpdate_of_not_onPath A a₀ κ₀ v i
        (T.snocTuple i pκ' (x 0)) fun ⟨_, he⟩ => hne_κ he
      have hlw_eq := T.localW_singleAtomUpdate_of_not_onPath A a₀ κ₀ v (some i)
        (T.snocTuple i pκ' (x 0)) fun ⟨_, he⟩ => hne_κ he
      dsimp only [A']
      by_cases hc : T.isActiveIdx A i (T.snocTuple i pκ' (x 0))
      · have hc' := hact_eq.mpr hc
        simp only [hc, hc', ↓reduceIte, hlw_eq]
      · have hc' := mt hact_eq.mp hc
        simp only [hc, hc', ↓reduceIte]
  rw [hmap_new] at hdl_new
  -- Assemble full execution and `PartialVTreeInv`
  have h11_nr' : ∀ r < S0, σ11.nReg r = σ.nReg r := fun r hr =>
    (h11_nr r (by omega)).trans (h10_nr ▸ h9_nr r hr)
  have h11_nMem_other : ∀ b, b ≠ T.actBank B0 i → b ≠ T.cntBank B0 i →
      (b < T.freeDLBase B0 S.bankWidth idx ∨
        T.freeDLBase B0 S.bankWidth idx + dlWidth 1 ≤ b) →
      σ11.nMem b = σ.nMem b := fun b ha hc hdl' =>
    (h11_mem b hdl').1.trans (h10_nm ▸ h9_nm_other b ha hc)
  have h11_kMem_other : ∀ b, (b < T.freeDLBase B0 S.bankWidth idx ∨
        T.freeDLBase B0 S.bankWidth idx + dlWidth 1 ≤ b) →
      σ11.kMem b = σ.kMem b := fun b hdl' =>
    (h11_mem b hdl').2.trans (h10_km ▸ rfl)
  refine ⟨σ11, _, .seq hex1 (.seq hex2 (.seq (.instr _ _) (.seq (.instr _ _)
    (.seq hex5 (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
      (.seq (.instr _ _) (.seq hex10 hex_dl))))))))), ?_, ?_, h11_nr', ?_⟩
  · dsimp only [updateFreeNodeBound]; simp only [← hi_def]; omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a κ
      rw [h11_kMem_other (atomBank B0 a) (Or.inl (by
        simp only [atomBank_eq, freeDLBase_eq, rootDLBase_eq]; omega))]
      exact hinv.1 a κ
    · intro j hbj
      have hne : some j ≠ some i := fun h => by
        have hji : j = i := Option.some.inj h
        have hfree : T.isFreeNode (some i) = true := T.mem_freeVarNodes_iff.mp (by simp [hi_def])
        rw [hji, hfree] at hbj; exact nomatch hbj
      rcases hinv.2.1 j hbj with ⟨hvj, hsj⟩
      refine ⟨fun κ => ?_, ?_⟩
      · simp only [Finset.mem_insert, hne, false_or]
        rw [h11_kMem_other (T.valBank B0 j)
          (Or.inl (by simp only [valBank_eq, freeDLBase_eq, rootDLBase_eq]; omega))]
        exact hvj κ
      · simp only [Finset.mem_insert, hne, false_or]
        refine sumShiftedInv_frame S (σ₁ := σ) (T.sumBase B0 S.bankWidth j) _
          (fun b hb1 hb2 => ?_) hsj
        have hlt := T.sumBase_lt_rootDLBase B0 S.bankWidth j
        have hlt_dl : b < T.freeDLBase B0 S.bankWidth idx := by simp only [freeDLBase_eq]; omega
        exact ⟨(h11_nMem_other b (by simp only [sumBase_eq, actBank_eq] at *; omega)
            (by simp only [sumBase_eq, cntBank_eq] at *; omega) (Or.inl hlt_dl)).symm,
          (h11_kMem_other b (Or.inl hlt_dl)).symm⟩
    · intro jdx
      by_cases hje : jdx = idx
      · subst hje
        refine ⟨fun κ => ?_, fun pκ' => ?_, ?_⟩
        · simp only [← hi_def, Finset.mem_insert_self, ↓reduceIte]
          have h1 := (h11_mem (T.actBank B0 i)
            (Or.inl (by simp only [actBank_eq, freeDLBase_eq, rootDLBase_eq]; omega))).1
          rw [h1, h10_nm]
          have hne_ac : T.actBank B0 i ≠ T.cntBank B0 i := by
            simp only [actBank_eq, cntBank_eq]; omega
          have h9a : σ9.nMem (T.actBank B0 i) = σ4.nMem (T.actBank B0 i) := by
            simp [σ9, σ8, σ7, σ6, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
              Function.update_of_ne hne_ac, h5_nm]
          rw [h9a]; exact h4_actBank κ
        · simp only [← hi_def, Finset.mem_insert_self, ↓reduceIte]
          have h1 := (h11_mem (T.cntBank B0 i)
            (Or.inl (by simp only [cntBank_eq, freeDLBase_eq, rootDLBase_eq]; omega))).1
          rw [h1, h10_nm]; exact h9_cntBank pκ'
        · simp only [← hi_def, Finset.mem_insert_self, ↓reduceIte]; exact hdl_new
      · have hj_ne_i : T.freeVarNodes[jdx] ≠ i := fun h => hje (Fin.ext (by
          have hnd := T.freeVarNodes_nodup
          rw [hi_def] at h
          exact (List.Nodup.getElem_inj_iff hnd).mp h))
        have hne : some T.freeVarNodes[jdx] ≠ some i :=
          fun h => hj_ne_i (Option.some.inj h)
        rcases hinv.2.2.1 jdx with ⟨hact, hcnt, hdl⟩
        refine ⟨fun κ => ?_, fun pκ' => ?_, ?_⟩
        · simp only [Finset.mem_insert, hne, false_or]
          rw [h11_nMem_other (T.actBank B0 T.freeVarNodes[jdx])
            (by simp only [actBank_eq]; intro h; exact hj_ne_i (Fin.ext (by omega)))
            (by simp only [actBank_eq, cntBank_eq]; omega)
            (Or.inl (by simp only [actBank_eq, freeDLBase_eq, rootDLBase_eq]; omega))]
          exact hact κ
        · simp only [Finset.mem_insert, hne, false_or]
          rw [h11_nMem_other (T.cntBank B0 T.freeVarNodes[jdx])
            (by simp only [cntBank_eq, actBank_eq]; omega)
            (by simp only [cntBank_eq]; intro h; exact hj_ne_i (Fin.ext (by omega)))
            (Or.inl (by simp only [cntBank_eq, freeDLBase_eq, rootDLBase_eq]; omega))]
          exact hcnt pκ'
        · simp only [Finset.mem_insert, hne, false_or]
          rcases hdl with ⟨rep⟩
          refine ⟨rep.frame fun b hb1 hb2 => ?_⟩
          have hdisj := T.freeDLBase_disjoint B0 S.bankWidth hje hb1 hb2
          exact ⟨(h11_nMem_other b (by
            simp only [freeDLBase_eq, rootDLBase_eq, actBank_eq] at *; omega)
              (by simp only [freeDLBase_eq, rootDLBase_eq, cntBank_eq] at *; omega) hdisj).symm,
            (h11_kMem_other b hdisj).symm⟩
    · simp only [Finset.mem_insert, reduceCtorEq, false_or]
      rcases hinv.2.2.2 with ⟨rep⟩
      refine ⟨rep.frame fun b hb1 hb2 => ?_⟩
      have hlt_dl : b < T.freeDLBase B0 S.bankWidth idx := by simp only [freeDLBase_eq]; omega
      exact ⟨(h11_nMem_other b (by simp only [rootDLBase_eq, actBank_eq] at *; omega)
          (by simp only [rootDLBase_eq, cntBank_eq] at *; omega) (Or.inl hlt_dl)).symm,
        (h11_kMem_other b (Or.inl hlt_dl)).symm⟩
  · intro b hb'
    exact ⟨h11_nMem_other b (by simp only [actBank_eq]; omega) (by simp only [cntBank_eq]; omega)
        (Or.inl (by simp only [freeDLBase_eq, rootDLBase_eq]; omega)),
      h11_kMem_other b (Or.inl (by simp only [freeDLBase_eq, rootDLBase_eq]; omega))⟩

/-- Update the root node `none`: recompute `localW` & `isActiveRoot`, and update `rootDLBase`. -/
@[expose] public noncomputable def updateRootProg {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (B0 : ℕ) (S : SumMaintainable ops) (baseR : ℕ) : URAMStmt :=
  let S0 := baseR + T.vars.length
  .seq (T.computeLocalWProg B0 S none baseR)
    (.seq (T.checkActiveProg B0 none S0)
      (.seq (.ifnz (S0 + 3) (.instr (.kCopy (S0 + 2) S0)) (.instr (.kZero (S0 + 2))))
        (dlSetProg (T.rootDLBase B0 S.bankWidth) Fin.elim0 Fin.elim0 (S0 + 2) (S0 + 8))))

public theorem updateRootProg_valid {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (B0 : ℕ) (S : SumMaintainable ops) (baseR : ℕ) :
    (T.updateRootProg B0 S baseR).Valid ops :=
  ⟨T.computeLocalWProg_valid B0 S none baseR, T.checkActiveProg_valid ops B0 none _,
    ⟨trivial, trivial⟩, dlSetProg_valid ops _ _ _ _ _⟩

/-- Step bound for `updateRootProg`. -/
@[expose] public noncomputable def updateRootBound {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (S : SumMaintainable ops) : ℕ :=
  T.computeLocalWBound S none + 3 * (T.freeChildren none).length + 38

public theorem updateRootProg_exec {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (S : SumMaintainable ops) (B0 : ℕ)
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K)
    {done : Finset (Option (Fin T.vars.length))} (hnot_done : none ∉ done)
    (hbc_done : ∀ c ∈ T.boundChildren none, T.isAnc (some c) (T.owner a₀) → some c ∈ done)
    (hfc_done : ∀ c ∈ T.freeChildren none, T.isAnc (some c) (T.owner a₀) → some c ∈ done)
    (baseR : ℕ) {σ : URAMState K}
    (hinv : T.PartialVTreeInv hno hqh S B0 A (T.singleAtomUpdate A a₀ κ₀ v) done σ) :
    let S0 := baseR + T.vars.length
    ∃ σ' t, URAMExec ops (T.updateRootProg B0 S baseR) σ σ' t ∧
      t ≤ T.updateRootBound S ∧
      T.PartialVTreeInv hno hqh S B0 A (T.singleAtomUpdate A a₀ κ₀ v) (insert none done) σ' ∧
      (∀ r < S0, σ'.nReg r = σ.nReg r) ∧
      (∀ b, b < B0 → σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  classical
  intro S0
  let A' := T.singleAtomUpdate A a₀ κ₀ v
  have hregs0 : ∀ r : Fin (T.anc none).length,
      σ.nReg (baseR + r.val) = (T.restrictTuple (u := none) trivial κ₀ r).val :=
    fun r => nomatch r
  rcases T.computeLocalWProg_exec hno hqh S B0 A a₀ κ₀ v none trivial hbc_done baseR hinv
      hregs0 with
    ⟨σ1, t1, hex1, ht1, h1_nS0, h1_kS0, h1_nr, h1_nm, h1_km⟩
  have hinv1 : T.PartialVTreeInv hno hqh S B0 A A' done σ1 := by
    rcases hinv with ⟨hat, hbd, hfr, hrt⟩
    exact ⟨by simpa [h1_km] using hat,
      fun j hbj => ⟨by simpa [h1_km] using (hbd j hbj).1,
        sumShiftedInv_frame S (σ₁ := σ) _ _
          (fun b _ _ => ⟨congrFun h1_nm.symm b, congrFun h1_km.symm b⟩) (hbd j hbj).2⟩,
      fun jdx => ⟨by simpa [h1_nm] using (hfr jdx).1, by simpa [h1_nm] using (hfr jdx).2.1,
        let ⟨rep⟩ := (hfr jdx).2.2
        ⟨rep.frame fun b _ _ => ⟨congrFun h1_nm.symm b, congrFun h1_km.symm b⟩⟩⟩,
      let ⟨rep⟩ := hrt
      ⟨rep.frame fun b _ _ => ⟨congrFun h1_nm.symm b, congrFun h1_km.symm b⟩⟩⟩
  rcases T.checkActiveProg_exec hno hqh S B0 A a₀ κ₀ v none trivial hfc_done S0 hinv1
      h1_nS0 h1_kS0 with
    ⟨σ2, t2, hex2, ht2, h2_act, _, h2_kr, h2_nm, h2_km, h2_nr⟩
  have h2_nr' : ∀ r < S0, σ2.nReg r = σ.nReg r := fun r hr => (h2_nr r hr).trans (h1_nr r hr)
  have h2_nm' : σ2.nMem = σ.nMem := h2_nm.trans h1_nm
  have h2_km' : σ2.kMem = σ.kMem := h2_km.trans h1_km
  have h2_kS0 : σ2.kReg S0 = T.localW A' none Fin.elim0 := by
    rw [congrFun h2_kr S0, h1_kS0]
    exact congrArg (T.localW A' none) (funext fun r => nomatch r)
  have hactW_step : ∃ σ3,
      URAMExec ops (.ifnz (S0 + 3) (.instr (.kCopy (S0 + 2) S0)) (.instr (.kZero (S0 + 2))))
        σ2 σ3 2 ∧
      σ3.kReg (S0 + 2) = T.activeWeight A' none Fin.elim0 ∧
      σ3.nReg = σ2.nReg ∧ σ3.nMem = σ.nMem ∧ σ3.kMem = σ.kMem := by
    have h2_act' : σ2.nReg (S0 + 3) = if T.isActiveRoot A' then 1 else 0 := h2_act
    by_cases hact : T.isActiveRoot A'
    · let σ3 := (URAMInstr.kCopy (S0 + 2) S0).step ops σ2
      refine ⟨σ3, .ifnz_true (by rw [h2_act']; simp only [hact, ↓reduceIte]; omega) (.instr _ _),
        ?_, rfl, h2_nm', h2_km'⟩
      rw [T.activeWeight_eq A' none Fin.elim0, T.isActive_none A' Fin.elim0, ite_eq_left hact]
      simp [σ3, URAMInstr.step_eq, URAMState.setKReg_eq, h2_kS0]
    · let σ3 := (URAMInstr.kZero (S0 + 2)).step ops σ2
      refine ⟨σ3, .ifnz_false (by rw [h2_act']; simp only [hact, ↓reduceIte]) (.instr _ _), ?_,
        rfl, h2_nm', h2_km'⟩
      rw [T.activeWeight_eq A' none Fin.elim0, T.isActive_none A' Fin.elim0, ite_eq_right hact]
      simp [σ3, URAMInstr.step_eq, URAMState.setKReg_eq]
  rcases hactW_step with ⟨σ3, hex3, h3_k, h3_nr, h3_nm, h3_km⟩
  have hdl_old : DLInv (T.rootDLBase B0 S.bankWidth) 0 0 (T.rootDLMap A) σ3 := by
    have h := hinv.2.2.2; simp only [hnot_done, ↓reduceIte] at h
    rcases h with ⟨rep⟩
    exact ⟨rep.frame fun b _ _ => ⟨congrFun h3_nm.symm b, congrFun h3_km.symm b⟩⟩
  rcases hdl_old with ⟨rep_old⟩
  rcases dlSetProg_exec ops (B := T.rootDLBase B0 S.bankWidth) (keyRegs := Fin.elim0)
      (valRegs := Fin.elim0) (kSrc := S0 + 2) (s0 := S0 + 8)
      (fun r => nomatch r) (fun r => nomatch r)
      rep_old (k := Fin.elim0) (v := Fin.elim0) (fun r => nomatch r) (fun r => nomatch r) with
    ⟨σ4, t_dl, hex_dl, ht_dl, hdl_new, _, h4_nr, h4_mem⟩
  have hmap_new : Function.update (T.rootDLMap A) Fin.elim0
      (Function.update (T.rootDLMap A Fin.elim0) Fin.elim0 (σ3.kReg (S0 + 2))) =
      T.rootDLMap A' := by
    funext k v
    have hk : k = Fin.elim0 := Subsingleton.elim _ _
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    subst hk; subst hv; simp [h3_k, rootDLMap_eq]
  rw [hmap_new] at hdl_new
  have h4_mem' : ∀ b, b < T.rootDLBase B0 S.bankWidth ∨
      T.rootDLBase B0 S.bankWidth + dlWidth 0 ≤ b →
      σ4.nMem b = σ.nMem b ∧ σ4.kMem b = σ.kMem b := fun b hb =>
    ⟨(h4_mem b hb).1.trans (h3_nm ▸ rfl), (h4_mem b hb).2.trans (h3_km ▸ rfl)⟩
  refine ⟨σ4, _, .seq hex1 (.seq hex2 (.seq hex3 hex_dl)), ?_, ?_,
    fun r hr => (h4_nr r (by omega)).trans (h3_nr ▸ h2_nr' r hr),
    fun b hb => h4_mem' b (Or.inl (by simp only [rootDLBase_eq]; omega))⟩
  · dsimp only [updateRootBound]; omega
  · refine ⟨?_, ?_, ?_, by simpa using hdl_new⟩
    · intro a κ
      rw [(h4_mem' (atomBank B0 a) (Or.inl (by simp only [atomBank_eq, rootDLBase_eq]; omega))).2]
      exact hinv.1 a κ
    · intro j hbj
      rcases hinv.2.1 j hbj with ⟨hvj, hsj⟩
      simp only [Finset.mem_insert, reduceCtorEq, false_or]
      refine ⟨fun κ => ?_, ?_⟩
      · rw [(h4_mem' (T.valBank B0 j) (Or.inl (by simp only [valBank_eq, rootDLBase_eq]; omega))).2]
        exact hvj κ
      · refine sumShiftedInv_frame S (T.sumBase B0 S.bankWidth j) _ (fun b hb1 hb2 => ?_) hsj
        have hlt := T.sumBase_lt_rootDLBase B0 S.bankWidth j
        have h := h4_mem' b (Or.inl (by omega))
        exact ⟨h.1.symm, h.2.symm⟩
    · intro idx
      rcases hinv.2.2.1 idx with ⟨hact, hcnt, hdl⟩
      simp only [Finset.mem_insert, reduceCtorEq, false_or]
      refine ⟨fun κ => ?_, fun pκ => ?_, ?_⟩
      · rw [(h4_mem' (T.actBank B0 T.freeVarNodes[idx])
          (Or.inl (by simp only [actBank_eq, rootDLBase_eq]; omega))).1]
        exact hact κ
      · rw [(h4_mem' (T.cntBank B0 T.freeVarNodes[idx])
          (Or.inl (by simp only [cntBank_eq, rootDLBase_eq]; omega))).1]
        exact hcnt pκ
      · rcases hdl with ⟨rep⟩
        refine ⟨rep.frame fun b hb1 _ => ?_⟩
        have h := h4_mem' b (Or.inr (by simp only [freeDLBase_eq] at hb1; omega))
        exact ⟨h.1.symm, h.2.symm⟩

end QHVTree

end

end Papers.arxiv_2310_04118
