module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.HardnessTrace
import Mathlib.Tactic.Ring

/-!
# Forward Correctness of the `AEXPSPACE → TwoPlayerSynth` Reduction

Proves the forward direction of the `AEXPSPACE` hardness reduction: whenever the space- and
time-bounded alternating Turing machine `atm` accepts input `w`, System has a finite-state winning
strategy in `atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w` that faithfully simulates an accepting
computation tree of `atm` and streams all `2^m` tape cells per configuration.

## Main results

* `Papers.arxiv_2307_05076.atmToTwoPlayerGame_systemWins_of_accepts`: forward soundness of
  `atmToTwoPlayerGame`.
-/

namespace Papers.arxiv_2307_05076

open Turing

public section

section Forward

variable {k : ℕ} {Q : Type} [Fintype Q]

/-- System's winning existential move selector on bounded configuration `fc` with budget `rem`. -/
private noncomputable def pickWinMove (atm : MultiTapeATM k Bool Q) (w : List Bool) {m : ℕ}
    (rem : ℕ) (fc : FinCfg k Q w.length m) : Bool :=
  let _ := Classical.propDecidable
  if atm.AcceptsWithin rem (atm.next false fc.toCfg) then false else true

/-- Finite memory of System's honest-simulation winning strategy. -/
private abbrev SysMem (k : ℕ) (Q : Type) (n m T : ℕ) : Type :=
  CoreState k Q × Fin (n + 2) × Fin (m + 2) × FinCfg k Q n m × Fin (T + 1) × Fin (2 ^ m) × Bool

/-- Initial memory state for System's honest-simulation strategy. -/
private def sysInitMem (atm : MultiTapeATM k Bool Q) (deg c₁ c₂ T : ℕ) (w : List Bool) :
    SysMem k Q w.length (atmAddrBits deg c₁ c₂ w.length) T :=
  let m := atmAddrBits deg c₁ c₂ w.length
  (.chooseHeads atm.toPTM.toNTM.q₀ .empty true, ⟨1, by omega⟩, ⟨0, by omega⟩,
    FinCfg.init atm.toPTM.toNTM.q₀ w.length m (atmAddrBits_ge_four deg c₁ c₂ w.length),
    ⟨T, Nat.lt_succ_self T⟩, ⟨0, Nat.two_pow_pos m⟩, false)

/-- Action played by System from memory state `st`. -/
private noncomputable def sysAct (atm : MultiTapeATM k Bool Q) (w : List Bool) {m T : ℕ}
    (st : SysMem k Q w.length m T) : SysAct k :=
  let c := st.1
  let bitIdx := st.2.2.1
  let fc := st.2.2.2.1
  let rem := st.2.2.2.2.1
  let addr := st.2.2.2.2.2.1
  match c with
  | .chooseHeads _ _ _ => (false, fun r => (fc.tape r (fc.head r), false))
  | .chooseMove _ _ _ _ => (pickWinMove atm w (rem.val - 1) fc, fun _ => (none, false))
  | .cellBit .. =>
    if bitIdx.val < m then
      (addr.val.testBit bitIdx.val, fun _ => (none, false))
    else
      (false, fun r => (fc.tape r addr, decide (fc.head r = addr)))
  | _ => (false, fun _ => (none, false))

/-- Deterministic state update of System's finite-state memory. -/
private def sysNext (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool) (T : ℕ)
    (st : SysMem k Q w.length (atmAddrBits deg c₁ c₂ w.length) T)
    (α : (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure.ActionProfile) :
    SysMem k Q w.length (atmAddrBits deg c₁ c₂ w.length) T :=
  let m := atmAddrBits deg c₁ c₂ w.length
  let c := st.1
  let ipos := st.2.1
  let bitIdx := st.2.2.1
  let fc := st.2.2.2.1
  let rem := st.2.2.2.2.1
  let addr := st.2.2.2.2.2.1
  let curMove := st.2.2.2.2.2.2
  let a0 := decodeSysAct atm eCore eAct1 deg c₁ c₂ w α
  let a1 := decodeEnvAct atm eCore eAct1 deg c₁ c₂ w α
  let inSym : Option Bool :=
    if ipos.val = 0 then none
    else if ipos.val = w.length + 1 then none
    else some (w.getD (ipos.val - 1) false)
  let res := coreStep atm c a0 a1 inSym (bitIdx.val == m - 1) (bitIdx.val == m)
  let nextIpos : Fin (w.length + 2) :=
    if res.2.1 == 0 then
      ⟨if ipos.val == 0 then 0 else ipos.val - 1, by split_ifs <;> have := ipos.isLt <;> omega⟩
    else if res.2.1 == 2 then
      ⟨if ipos.val == w.length + 1 then w.length + 1 else ipos.val + 1, by
        split_ifs with h <;> have := ipos.isLt <;> simp only [beq_iff_eq] at h <;> omega⟩
    else ipos
  let nextBit : Fin (m + 2) :=
    if res.2.2 == 0 then ⟨0, by omega⟩
    else ⟨if bitIdx.val + 1 < m + 2 then bitIdx.val + 1 else m + 1, by split_ifs <;> omega⟩
  match c with
  | .chooseMove q _ _ _ =>
    let b := if atm.universal q then a1 else a0.1
    (res.1, nextIpos, nextBit, fc, rem, ⟨0, Nat.two_pow_pos m⟩, b)
  | .cellEmit _ _ _ _ _ _ _ _ _ _ isLast =>
    if !isLast then
      let nextAddr : Fin (2 ^ m) :=
        ⟨if addr.val + 1 < 2 ^ m then addr.val + 1 else 0, by
          have := Nat.two_pow_pos m; split_ifs <;> omega⟩
      (res.1, nextIpos, nextBit, fc, rem, nextAddr, curMove)
    else
      let nextRem : Fin (T + 1) := ⟨rem.val - 1, by have := rem.isLt; omega⟩
      (res.1, nextIpos, nextBit, fc.step atm w curMove, nextRem, ⟨0, Nat.two_pow_pos m⟩, curMove)
  | _ => (res.1, nextIpos, nextBit, fc, rem, addr, curMove)

/-- System's finite-state honest-simulation strategy. -/
private noncomputable def sysStrategy (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ T : ℕ) (w : List Bool) :
    Strategy (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure 0 :=
  Strategy.ofFintype (i := (0 : Fin 2))
    (sysNext atm eCore eAct1 deg c₁ c₂ w T)
    (fun st => encodeSysAct atm eCore eAct1 deg c₁ c₂ w (sysAct atm w st))
    (sysInitMem atm deg c₁ c₂ T w)

/-- Exact cell-sweep simulation for `sysStrategy` across all `2 ^ m` addresses of `fc`. -/
private theorem forward_cell_sweep
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ T : ℕ) (w : List Bool)
    (σ₁ : Strategy (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure 1)
    {τ₀ : ℕ} {coins : List Bool} {fc : FinCfg k Q w.length (atmAddrBits deg c₁ c₂ w.length)}
    {q : Q} {b : Bool} {isInit : Bool} {rem : Fin (T + 1)}
    (hmatch : fc.Matches (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)))
    (hfcq : fc.state = some q)
    (hinit : isInit = true → fc = FinCfg.init q w.length (atmAddrBits deg c₁ c₂ w.length)
      (atmAddrBits_ge_four deg c₁ c₂ w.length)) :
    let G := atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w
    let m := atmAddrBits deg c₁ c₂ w.length
    let ρ := runOf G.toArenaStructure (G.mkProfile (sysStrategy atm eCore eAct1 deg c₁ c₂ T w) σ₁)
    let mem : ℕ → SysMem k Q w.length m T :=
      Nat.rec (sysInitMem atm deg c₁ c₂ T w)
        (fun t st => sysNext atm eCore eAct1 deg c₁ c₂ w T st (ρ.actions t))
    let inSym : Option Bool :=
      if fc.inputPos.val = 0 then none
      else if fc.inputPos.val = w.length + 1 then none
      else some (w.getD (fc.inputPos.val - 1) false)
    let hs : Fin k → Option Bool := fun r => fc.tape r (fc.head r)
    let act := atm.action q inSym hs b
    let nextIpos := moveInputPos fc.inputPos act.inputTape
    let fc' := fc.step atm w b
    (ρ.states τ₀ = atmStateOf atm eCore eAct1 deg c₁ c₂ w
      (.cellBit act.state (fc.out.push act.output) isInit hs act.workTapes
        (fun _ => false) (fun _ => false) true true true true true false false)
      nextIpos ⟨0, by omega⟩) →
    (mem τ₀ = (.cellBit act.state (fc.out.push act.output) isInit hs act.workTapes
        (fun _ => false) (fun _ => false) true true true true true false false,
      nextIpos, ⟨0, by omega⟩, fc, rem, ⟨0, Nat.two_pow_pos m⟩, b)) →
    (∀ a (ha : a < 2 ^ m),
      let τa := τ₀ + a * (m + 2)
      let aFin : Fin (2 ^ m) := ⟨a, ha⟩
      (∀ j (hj : j ≤ m),
        ρ.states (τa + j) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
          (.cellBit act.state (fc.out.push act.output) isInit hs act.workTapes
            (fun r => decide ((fc.head r).val < a))
            (fun r => decide (0 < a ∧ (fc.head r).val + 1 = a))
            (decide (a = 0))
            (carryAt a.testBit j) (allZeroAt a.testBit j)
            (allOnesAt a.testBit j) (isCenterAt m a.testBit j)
            (if j = 0 then false else a.testBit (j - 1))
            (if j = 0 then false else expBitAt a.testBit (j - 1)))
          nextIpos ⟨j, by omega⟩) ∧
      ρ.states (τa + m + 1) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
        (.cellEmit act.state (fc.out.push act.output) isInit hs act.workTapes
          (fun r => decide ((fc.head r).val ≤ a))
          (fun r => decide (fc.head r = aFin))
          (fun r => fc.tape r aFin)
          (fun r => fc'.tape r aFin)
          (fun r => match (act.workTapes r).2 with
            | .pos => decide (0 < a ∧ (fc.head r).val + 1 = a)
            | .zero => decide (fc.head r = aFin)
            | .neg => false)
          (decide (a = 2 ^ m - 1)))
        nextIpos ⟨m + 1, by omega⟩) ∧
    (ρ.states (τ₀ + 2 ^ m * (m + 2)) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
      (match act.state with
       | some qnext => .chooseHeads qnext (fc.out.push act.output) false
       | none => if fc.out.push act.output = .oneTrue then .audit false else .reject)
      nextIpos ⟨0, by omega⟩ ∧
     mem (τ₀ + 2 ^ m * (m + 2)) =
      (match act.state with
       | some qnext => .chooseHeads qnext (fc.out.push act.output) false
       | none => if fc.out.push act.output = .oneTrue then .audit false else .reject,
       nextIpos, ⟨0, by omega⟩, fc', ⟨rem.val - 1, by have := rem.isLt; omega⟩,
       ⟨0, Nat.two_pow_pos m⟩, b)) := by
  intro G m ρ mem inSym hs act nextIpos fc' hst0 hmem0
  have hmEq : atmAddrBits deg c₁ c₂ w.length = m := rfl
  have hm4 : 4 ≤ m := atmAddrBits_ge_four deg c₁ c₂ w.length
  have hact0 : ∀ t, decodeSysAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions t) =
      sysAct atm w (mem t) := by
    intro t
    apply decodeSysAct_encodeSysAct
    have hacts : ρ.actions =
        profileAction (G.mkProfile (sysStrategy atm eCore eAct1 deg c₁ c₂ T w) σ₁) :=
      funext fun t' => runOf_actions _ _ t'
    dsimp only [mem]
    rw [hacts, profileAction_eq_runStateAt]
    have hmk : G.mkProfile (sysStrategy atm eCore eAct1 deg c₁ c₂ T w) σ₁ 0 =
        sysStrategy atm eCore eAct1 deg c₁ c₂ T w := G.mkProfile_zero _ _
    rw [hmk]
    unfold sysStrategy
    exact Strategy.ofFintype_act_runStateAt (Q := SysMem k Q w.length m T) _ _ _ _ t
  -- Helper: given valid start of cell `a`, step through all `m` address bits and the emit step.
  have hstepCell : ∀ (a : ℕ) (ha : a < 2 ^ m),
      let τa := τ₀ + a * (m + 2)
      let aFin : Fin (2 ^ m) := ⟨a, ha⟩
      (ρ.states τa = atmStateOf atm eCore eAct1 deg c₁ c₂ w
        (.cellBit act.state (fc.out.push act.output) isInit hs act.workTapes
          (fun r => decide ((fc.head r).val < a))
          (fun r => decide (0 < a ∧ (fc.head r).val + 1 = a))
          (decide (a = 0)) true true true true false false)
        nextIpos ⟨0, by omega⟩ ∧
       mem τa = (.cellBit act.state (fc.out.push act.output) isInit hs act.workTapes
          (fun r => decide ((fc.head r).val < a))
          (fun r => decide (0 < a ∧ (fc.head r).val + 1 = a))
          (decide (a = 0)) true true true true false false,
        nextIpos, ⟨0, by omega⟩, fc, rem, aFin, b)) →
      (∀ j (hj : j ≤ m),
        ρ.states (τa + j) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
          (.cellBit act.state (fc.out.push act.output) isInit hs act.workTapes
            (fun r => decide ((fc.head r).val < a))
            (fun r => decide (0 < a ∧ (fc.head r).val + 1 = a))
            (decide (a = 0))
            (carryAt a.testBit j) (allZeroAt a.testBit j)
            (allOnesAt a.testBit j) (isCenterAt m a.testBit j)
            (if j = 0 then false else a.testBit (j - 1))
            (if j = 0 then false else expBitAt a.testBit (j - 1)))
          nextIpos ⟨j, by omega⟩) ∧
       ρ.states (τa + m + 1) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
        (.cellEmit act.state (fc.out.push act.output) isInit hs act.workTapes
          (fun r => decide ((fc.head r).val ≤ a))
          (fun r => decide (fc.head r = aFin))
          (fun r => fc.tape r aFin)
          (fun r => fc'.tape r aFin)
          (fun r => match (act.workTapes r).2 with
            | .pos => decide (0 < a ∧ (fc.head r).val + 1 = a)
            | .zero => decide (fc.head r = aFin)
            | .neg => false)
          (decide (a = 2 ^ m - 1)))
        nextIpos ⟨m + 1, by omega⟩ ∧
       mem (τa + m + 1) =
        (.cellEmit act.state (fc.out.push act.output) isInit hs act.workTapes
          (fun r => decide ((fc.head r).val ≤ a))
          (fun r => decide (fc.head r = aFin))
          (fun r => fc.tape r aFin)
          (fun r => fc'.tape r aFin)
          (fun r => match (act.workTapes r).2 with
            | .pos => decide (0 < a ∧ (fc.head r).val + 1 = a)
            | .zero => decide (fc.head r = aFin)
            | .neg => false)
          (decide (a = 2 ^ m - 1)),
         nextIpos, ⟨m + 1, by omega⟩, fc, rem, aFin, b) := by
    intro a ha τa aFin ⟨hsa, hma⟩
    have hbits : ∀ j (hj : j ≤ m),
        ρ.states (τa + j) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
          (.cellBit act.state (fc.out.push act.output) isInit hs act.workTapes
            (fun r => decide ((fc.head r).val < a))
            (fun r => decide (0 < a ∧ (fc.head r).val + 1 = a))
            (decide (a = 0))
            (carryAt a.testBit j) (allZeroAt a.testBit j)
            (allOnesAt a.testBit j) (isCenterAt m a.testBit j)
            (if j = 0 then false else a.testBit (j - 1))
            (if j = 0 then false else expBitAt a.testBit (j - 1)))
          nextIpos ⟨j, by omega⟩ ∧
        mem (τa + j) =
          (.cellBit act.state (fc.out.push act.output) isInit hs act.workTapes
            (fun r => decide ((fc.head r).val < a))
            (fun r => decide (0 < a ∧ (fc.head r).val + 1 = a))
            (decide (a = 0))
            (carryAt a.testBit j) (allZeroAt a.testBit j)
            (allOnesAt a.testBit j) (isCenterAt m a.testBit j)
            (if j = 0 then false else a.testBit (j - 1))
            (if j = 0 then false else expBitAt a.testBit (j - 1)),
           nextIpos, ⟨j, by omega⟩, fc, rem, aFin, b) := by
      intro j hj
      induction j with
      | zero => exact ⟨hsa, hma⟩
      | succ j ih =>
        have hjlt : j < m := by omega
        obtain ⟨hsj, hmj⟩ := ih (by omega)
        have hdec : decodeSysAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τa + j)) =
            (a.testBit j, fun _ => (none, false)) := by
          rw [hact0 (τa + j), hmj]
          simp [sysAct, hjlt, aFin]
        have hneM : (j == m) = false := beq_false_of_ne (by omega)
        constructor
        · rw [show τa + (j + 1) = (τa + j) + 1 by omega, ρ.state_succ, hsj, atmArena_trans_eq]
          dsimp only
          rw [hdec, coreStep_cellBit]
          simp only [hmEq, hneM, Bool.not_false, ↓reduceIte, beq_iff_eq,
            show ¬ ((1 : ℕ) = 0) by omega, show ¬ ((1 : ℕ) = 2) by omega,
            show j + 1 < m + 2 by omega]
          rfl
        · rw [show τa + (j + 1) = (τa + j) + 1 by omega]
          change sysNext atm eCore eAct1 deg c₁ c₂ w T (mem (τa + j)) (ρ.actions (τa + j)) = _
          rw [hmj]
          unfold sysNext
          dsimp only
          rw [hdec, coreStep_cellBit]
          simp only [hmEq, hneM, Bool.not_false, ↓reduceIte, beq_iff_eq,
            show ¬ ((1 : ℕ) = 0) by omega, show ¬ ((1 : ℕ) = 2) by omega,
            show j + 1 < m + 2 by omega]
          rfl
    obtain ⟨hsm, hmm⟩ := hbits m le_rfl
    have hdecm : decodeSysAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τa + m)) =
        (false, fun r => (fc.tape r aFin, decide (fc.head r = aFin))) := by
      rw [hact0 (τa + m), hmm]
      simp [sysAct]
    have hzero : allZeroAt a.testBit m = decide (a = 0) := by
      cases hz : allZeroAt a.testBit m
      · symm; rw [decide_eq_false_iff_not]
        intro h0
        have := (bitsToNat_eq_zero_iff a.testBit m).mp (by rw [bitsToNat_testBit_of_lt ha, h0])
        rw [this] at hz; exact Bool.noConfusion hz
      · symm; rw [decide_eq_true_eq]
        rw [← bitsToNat_testBit_of_lt ha]
        exact (bitsToNat_eq_zero_iff a.testBit m).mpr hz
    have hones : allOnesAt a.testBit m = decide (a = 2 ^ m - 1) := by
      cases ho : allOnesAt a.testBit m
      · symm; rw [decide_eq_false_iff_not]
        intro h1
        have := (bitsToNat_eq_allOnes_iff a.testBit m).mp
          (by rw [bitsToNat_testBit_of_lt ha, h1])
        rw [this] at ho; exact Bool.noConfusion ho
      · symm; rw [decide_eq_true_eq]
        rw [← bitsToNat_testBit_of_lt ha]
        exact (bitsToNat_eq_allOnes_iff a.testBit m).mpr ho
    have h1m : 1 ≤ m := by dsimp only [m]; have := atmAddrBits_ge_four deg c₁ c₂ w.length; omega
    have hcenter : isCenterAt m a.testBit m = decide (a = 2 ^ (m - 1)) := by
      cases hc : isCenterAt m a.testBit m
      · symm; rw [decide_eq_false_iff_not]
        intro h1
        have := (bitsToNat_eq_half_iff h1m a.testBit).mp
          (by rw [bitsToNat_testBit_of_lt ha, h1])
        rw [this] at hc; exact Bool.noConfusion hc
      · symm; rw [decide_eq_true_eq]
        rw [← bitsToNat_testBit_of_lt ha]
        exact (bitsToNat_eq_half_iff h1m a.testBit).mpr hc
    have hokFirst : (!(decide (a = 0)) || allZeroAt a.testBit m) = true := by
      rw [hzero]; cases decide (a = 0) <;> rfl
    have hokInit : (!isInit || decide (∀ r, fc.tape r aFin = none ∧
        decide (fc.head r = aFin) = isCenterAt m a.testBit m)) = true := by
      cases hi : isInit
      · rfl
      · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
        intro r
        have hfc0 := hinit hi
        rw [hfc0, hcenter]
        refine ⟨rfl, ?_⟩
        simp only [FinCfg.init_head, Fin.ext_iff, aFin, hmEq]
        by_cases h : 2 ^ (m - 1) = a
        · simp [h]
        · simp [h, Ne.symm h]
    have hokHeads : decide (∀ r, decide (fc.head r = aFin) = true →
        !(allZeroAt a.testBit m || allOnesAt a.testBit m) = true ∧
        decide ((fc.head r).val < a) = false ∧ fc.tape r aFin = hs r) = true := by
      rw [decide_eq_true_eq]
      intro r hhr
      rw [decide_eq_true_eq] at hhr
      have hbd1 : 1 ≤ (fc.head r).val := (hmatch.2.2.2.1 r).2.1
      have hbd2 : (fc.head r).val + 1 < 2 ^ m := (hmatch.2.2.2.1 r).2.2
      have hva : (fc.head r).val = a := congrArg Fin.val hhr
      rw [hzero, hones]
      refine ⟨?_, by simp [hva], by rw [← hhr]⟩
      have hne0 : a ≠ 0 := by omega
      have hne1 : a ≠ 2 ^ m - 1 := by omega
      simp [hne0, hne1]
    have hseenEq : (fun r => decide ((fc.head r).val < a) || decide (fc.head r = aFin)) =
        (fun r => decide ((fc.head r).val ≤ a)) := by
      funext r
      by_cases hlt : (fc.head r).val < a
      · simp [hlt, Nat.le_of_lt hlt]
      · by_cases heq : (fc.head r).val = a
        · have hfeq : fc.head r = aFin := Fin.ext heq
          simp [hfeq, aFin]
        · have hne : fc.head r ≠ aFin := fun h => heq (congrArg Fin.val h)
          have hnotle : ¬ (fc.head r).val ≤ a := by omega
          simp [hlt, hne, hnotle]
    have hexpSymEq : (fun r => if decide (fc.head r = aFin) = true then
          (act.workTapes r).1.getD (fc.tape r aFin) else fc.tape r aFin) =
        (fun r => fc'.tape r aFin) := by
      funext r
      dsimp only [fc']
      rw [FinCfg.step_tape_of_some atm w fc b hfcq]
      by_cases hhr : fc.head r = aFin
      · simp [hhr, inSym, hs, act]
      · have hne : aFin ≠ fc.head r := Ne.symm hhr
        simp [hhr, hne]
    refine ⟨fun j hj => (hbits j hj).1, ?_, ?_⟩
    · rw [show τa + m + 1 = (τa + m) + 1 by omega, ρ.state_succ, hsm, atmArena_trans_eq]
      dsimp only
      rw [hdecm, coreStep_cellBit]
      simp only [hmEq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hokFirst, hokInit, hokHeads, Bool.and_self]
      simp only [hseenEq, hexpSymEq, hones, beq_iff_eq, show ¬ ((1 : ℕ) = 0) by omega,
        show ¬ ((1 : ℕ) = 2) by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
      rfl
    · rw [show τa + m + 1 = (τa + m) + 1 by omega]
      change sysNext atm eCore eAct1 deg c₁ c₂ w T (mem (τa + m)) (ρ.actions (τa + m)) = _
      rw [hmm]
      unfold sysNext
      dsimp only
      rw [hdecm, coreStep_cellBit]
      simp only [hmEq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hokFirst, hokInit, hokHeads, Bool.and_self]
      simp only [hseenEq, hexpSymEq, hones, beq_iff_eq, show ¬ ((1 : ℕ) = 0) by omega,
        show ¬ ((1 : ℕ) = 2) by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
      rfl
  -- Induct over `a < 2^m`.
  have hcell : ∀ a (ha : a < 2 ^ m),
      let τa := τ₀ + a * (m + 2)
      let aFin : Fin (2 ^ m) := ⟨a, ha⟩
      (∀ j (hj : j ≤ m),
        ρ.states (τa + j) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
          (.cellBit act.state (fc.out.push act.output) isInit hs act.workTapes
            (fun r => decide ((fc.head r).val < a))
            (fun r => decide (0 < a ∧ (fc.head r).val + 1 = a))
            (decide (a = 0))
            (carryAt a.testBit j) (allZeroAt a.testBit j)
            (allOnesAt a.testBit j) (isCenterAt m a.testBit j)
            (if j = 0 then false else a.testBit (j - 1))
            (if j = 0 then false else expBitAt a.testBit (j - 1)))
          nextIpos ⟨j, by omega⟩) ∧
       ρ.states (τa + m + 1) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
        (.cellEmit act.state (fc.out.push act.output) isInit hs act.workTapes
          (fun r => decide ((fc.head r).val ≤ a))
          (fun r => decide (fc.head r = aFin))
          (fun r => fc.tape r aFin)
          (fun r => fc'.tape r aFin)
          (fun r => match (act.workTapes r).2 with
            | .pos => decide (0 < a ∧ (fc.head r).val + 1 = a)
            | .zero => decide (fc.head r = aFin)
            | .neg => false)
          (decide (a = 2 ^ m - 1)))
        nextIpos ⟨m + 1, by omega⟩ ∧
       mem (τa + m + 1) =
        (.cellEmit act.state (fc.out.push act.output) isInit hs act.workTapes
          (fun r => decide ((fc.head r).val ≤ a))
          (fun r => decide (fc.head r = aFin))
          (fun r => fc.tape r aFin)
          (fun r => fc'.tape r aFin)
          (fun r => match (act.workTapes r).2 with
            | .pos => decide (0 < a ∧ (fc.head r).val + 1 = a)
            | .zero => decide (fc.head r = aFin)
            | .neg => false)
          (decide (a = 2 ^ m - 1)),
         nextIpos, ⟨m + 1, by omega⟩, fc, rem, aFin, b) := by
    intro a ha
    induction a with
    | zero =>
      refine hstepCell 0 ha ?_
      simpa using And.intro hst0 hmem0
    | succ a ih =>
      obtain ⟨-, hse, hme⟩ := ih (by omega)
      have hneLast : decide (a = 2 ^ m - 1) = false := decide_eq_false (by omega)
      have hseenEq : (fun r => decide ((fc.head r).val ≤ a)) =
          (fun r => decide ((fc.head r).val < a + 1)) := by
        funext r; simp
      have hprevEq : (fun r => decide (fc.head r = (⟨a, by omega⟩ : Fin (2 ^ m)))) =
          (fun r => decide (0 < a + 1 ∧ (fc.head r).val + 1 = a + 1)) := by
        funext r; simp [Fin.ext_iff]
      have htau : τ₀ + (a + 1) * (m + 2) = (τ₀ + a * (m + 2) + m + 1) + 1 := by ring
      refine hstepCell (a + 1) ha ⟨?_, ?_⟩
      · rw [htau, ρ.state_succ, hse, atmArena_trans_eq]
        dsimp only
        rw [coreStep_cellEmit]
        simp only [hneLast, Bool.not_false, ↓reduceIte, beq_iff_eq,
          show ¬ ((1 : ℕ) = 0) by omega, show ¬ ((1 : ℕ) = 2) by omega,
          hseenEq, hprevEq, show decide (a + 1 = 0) = false by simp]
      · rw [htau]
        change sysNext atm eCore eAct1 deg c₁ c₂ w T
          (mem (τ₀ + a * (m + 2) + m + 1)) (ρ.actions (τ₀ + a * (m + 2) + m + 1)) = _
        rw [hme]
        unfold sysNext
        dsimp only
        rw [coreStep_cellEmit]
        simp only [hmEq, hneLast, Bool.not_false, ↓reduceIte, beq_iff_eq,
          show ¬ ((1 : ℕ) = 0) by omega, show ¬ ((1 : ℕ) = 2) by omega,
          hseenEq, hprevEq, show decide (a + 1 = 0) = false by simp, ha]
  refine ⟨fun a ha => ⟨(hcell a ha).1, (hcell a ha).2.1⟩, ?_⟩
  have hlastLt : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos
  obtain ⟨-, hse, hme⟩ := hcell (2 ^ m - 1) hlastLt
  have htauEnd : τ₀ + 2 ^ m * (m + 2) = (τ₀ + (2 ^ m - 1) * (m + 2) + m + 1) + 1 := by
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    calc τ₀ + 2 ^ m * (m + 2) = τ₀ + ((2 ^ m - 1) + 1) * (m + 2) := by rw [Nat.sub_add_cancel hpow]
      _ = (τ₀ + (2 ^ m - 1) * (m + 2) + m + 1) + 1 := by ring
  have hseenAll : decide (∀ r : Fin k, decide ((fc.head r).val ≤ 2 ^ m - 1) = true) = true := by
    rw [decide_eq_true_eq]
    intro r
    rw [decide_eq_true_eq]
    have hlt : (fc.head r).val < 2 ^ m := (fc.head r).isLt
    omega
  constructor
  · rw [htauEnd, ρ.state_succ, hse, atmArena_trans_eq]
    dsimp only
    rw [coreStep_cellEmit]
    simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hseenAll]
    cases hst : act.state
    · by_cases ho : fc.out.push act.output = .oneTrue <;> simp [ho]
    · simp
  · rw [htauEnd]
    change sysNext atm eCore eAct1 deg c₁ c₂ w T
      (mem (τ₀ + (2 ^ m - 1) * (m + 2) + m + 1))
      (ρ.actions (τ₀ + (2 ^ m - 1) * (m + 2) + m + 1)) = _
    rw [hme]
    unfold sysNext
    dsimp only
    rw [coreStep_cellEmit]
    simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hseenAll]
    cases hst : act.state
    · by_cases ho : fc.out.push act.output = .oneTrue <;> simp [ho, fc']
    · simp [fc']

/-- **Forward soundness**: if `atm` accepts `w` within space `S` (`S + 1 < 2^(m - 1)`) and finite
time `T`, then System has a finite-state winning strategy in `atmToTwoPlayerGame`. -/
theorem atmToTwoPlayerGame_systemWins_of_accepts
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ S T : ℕ) (w : List Bool)
    (hwin : S + 1 < 2 ^ (atmAddrBits deg c₁ c₂ w.length - 1))
    (hS : atm.toPTM.toNTM.RunsInSpace w S)
    (hT : atm.toPTM.toNTM.RunsInTime w T)
    (hacc : atm.Accepts w) :
    (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).SystemWins := by
  set G := atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w
  set m := atmAddrBits deg c₁ c₂ w.length
  have hm4 : 4 ≤ m := atmAddrBits_ge_four deg c₁ c₂ w.length
  have haccT : atm.AcceptsWithin T (atm.toPTM.toNTM.initCfg w) :=
    (MultiTapeATM.accepts_iff_acceptsWithin hT).mp hacc
  let fc0 := FinCfg.init (k := k) atm.toPTM.toNTM.q₀ w.length m hm4
  rw [TwoPlayerGame.systemWins_iff]
  refine ⟨sysStrategy atm eCore eAct1 deg c₁ c₂ T w, fun σ₁ => ?_⟩
  rw [atmRun_satisfies_iff]
  set ρ := runOf G.toArenaStructure (G.mkProfile (sysStrategy atm eCore eAct1 deg c₁ c₂ T w) σ₁)
  set mem : ℕ → SysMem k Q w.length m T :=
    Nat.rec (sysInitMem atm deg c₁ c₂ T w)
      (fun t st => sysNext atm eCore eAct1 deg c₁ c₂ w T st (ρ.actions t))
  have hact0 : ∀ t, decodeSysAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions t) =
      sysAct atm w (mem t) := by
    intro t
    apply decodeSysAct_encodeSysAct
    have hacts : ρ.actions =
        profileAction (G.mkProfile (sysStrategy atm eCore eAct1 deg c₁ c₂ T w) σ₁) :=
      funext fun t' => runOf_actions _ _ t'
    dsimp only [mem]
    rw [hacts, profileAction_eq_runStateAt]
    have hmk : G.mkProfile (sysStrategy atm eCore eAct1 deg c₁ c₂ T w) σ₁ 0 =
        sysStrategy atm eCore eAct1 deg c₁ c₂ T w := G.mkProfile_zero _ _
    rw [hmk]
    unfold sysStrategy
    exact Strategy.ofFintype_act_runStateAt (Q := SysMem k Q w.length m T) _ _ _ _ t
  -- One-block specification for configuration `t`.
  let BlockSpec (t : ℕ) (fc : FinCfg k Q w.length m) (fc' : FinCfg k Q w.length m)
      (b : Bool) : Prop :=
    ∃ (q : Q), fc.state = some q ∧
      let inSym : Option Bool :=
        if fc.inputPos.val = 0 then none
        else if fc.inputPos.val = w.length + 1 then none
        else some (w.getD (fc.inputPos.val - 1) false)
      let hs : Fin k → Option Bool := fun r => fc.tape r (fc.head r)
      let act := atm.action q inSym hs b
      let nextIpos := moveInputPos fc.inputPos act.inputTape
      let τ := t * atmBlockLen m
      fc' = fc.step atm w b ∧
      ρ.states τ = atmStateOf atm eCore eAct1 deg c₁ c₂ w
        (.chooseHeads q fc.out (decide (t = 0))) fc.inputPos ⟨0, by omega⟩ ∧
      ρ.states (τ + 1) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
        (.chooseMove q fc.out (decide (t = 0)) hs) fc.inputPos ⟨0, by omega⟩ ∧
      (∀ a (ha : a < 2 ^ m),
        let τa := τ + 2 + a * (m + 2)
        let aFin : Fin (2 ^ m) := ⟨a, ha⟩
        (∀ j (hj : j ≤ m),
          ρ.states (τa + j) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
            (.cellBit act.state (fc.out.push act.output) (decide (t = 0)) hs act.workTapes
              (fun r => decide ((fc.head r).val < a))
              (fun r => decide (0 < a ∧ (fc.head r).val + 1 = a))
              (decide (a = 0))
              (carryAt a.testBit j) (allZeroAt a.testBit j)
              (allOnesAt a.testBit j) (isCenterAt m a.testBit j)
              (if j = 0 then false else a.testBit (j - 1))
              (if j = 0 then false else expBitAt a.testBit (j - 1)))
            nextIpos ⟨j, by omega⟩) ∧
        ρ.states (τa + m + 1) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
          (.cellEmit act.state (fc.out.push act.output) (decide (t = 0)) hs act.workTapes
            (fun r => decide ((fc.head r).val ≤ a))
            (fun r => decide (fc.head r = aFin))
            (fun r => fc.tape r aFin)
            (fun r => fc'.tape r aFin)
            (fun r => match (act.workTapes r).2 with
              | .pos => decide (0 < a ∧ (fc.head r).val + 1 = a)
              | .zero => decide (fc.head r = aFin)
              | .neg => false)
            (decide (a = 2 ^ m - 1)))
          nextIpos ⟨m + 1, by omega⟩)
  -- Recursive trace construction from any running configuration accepting within `rem`.
  have htrace : ∀ (rem t : ℕ) (hrem : rem ≤ T) (coins : List Bool)
      (fc : FinCfg k Q w.length m) (q : Q) (prevB : Bool),
      fc.Matches (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)) →
      fc.state = some q →
      (t = 0 → fc = fc0) →
      atm.AcceptsWithin rem (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)) →
      ρ.states (t * atmBlockLen m) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
        (.chooseHeads q fc.out (decide (t = 0))) fc.inputPos ⟨0, by omega⟩ →
      mem (t * atmBlockLen m) =
        (.chooseHeads q fc.out (decide (t = 0)), fc.inputPos, ⟨0, by omega⟩,
         fc, ⟨rem, by omega⟩, ⟨0, Nat.two_pow_pos m⟩, prevB) →
      ∃ (tEnd : ℕ) (fcs : ℕ → FinCfg k Q w.length m) (bs : ℕ → Bool)
          (iposEnd : Fin (w.length + 2)),
        t < tEnd ∧ fcs t = fc ∧
        (∀ s, t ≤ s → s < tEnd → BlockSpec s (fcs s) (fcs (s + 1)) (bs s)) ∧
        (∀ s, t ≤ s → s < tEnd →
          ∀ r, 1 ≤ (fcs s |>.head r).val ∧ (fcs s |>.head r).val + 1 < 2 ^ m) ∧
        (∀ r, 1 ≤ (fcs tEnd |>.head r).val ∧ (fcs tEnd |>.head r).val + 1 < 2 ^ m) ∧
        ρ.states (tEnd * atmBlockLen m) =
          atmStateOf atm eCore eAct1 deg c₁ c₂ w (.audit false) iposEnd ⟨0, by omega⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro t _ coins fc q _ hmatch hfcq _ hacc0 _ _
      exact absurd hacc0 (atm.not_acceptsWithin_zero (hmatch.1.symm.trans hfcq))
    | succ rem ih =>
      intro t hrem coins fc q prevB hmatch hfcq hinit0 haccR hst hmem
      set τ := t * atmBlockLen m
      set inSym : Option Bool :=
        if fc.inputPos.val = 0 then none
        else if fc.inputPos.val = w.length + 1 then none
        else some (w.getD (fc.inputPos.val - 1) false)
      set hs : Fin k → Option Bool := fun r => fc.tape r (fc.head r)
      have hdec0 : decodeSysAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions τ) =
          (false, fun r => (fc.tape r (fc.head r), false)) := by
        rw [hact0 τ, hmem]; rfl
      have hnotRej0 : (decide (t = 0) && decide (∃ r, hs r ≠ none)) = false := by
        cases ht0 : decide (t = 0)
        · rfl
        · have ht : t = 0 := of_decide_eq_true ht0
          have hfc := hinit0 ht
          have : ∀ r, hs r = none := fun r => by simp [hs, hfc, fc0, FinCfg.init_tape]
          simp [this]
      have hst1 : ρ.states (τ + 1) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
          (.chooseMove q fc.out (decide (t = 0)) hs) fc.inputPos ⟨0, by omega⟩ := by
        rw [ρ.state_succ, hst, atmArena_trans_eq]
        dsimp only; rw [hdec0, coreStep_chooseHeads]; simp [hnotRej0, hs]
      have hmem1 : mem (τ + 1) =
          (.chooseMove q fc.out (decide (t = 0)) hs, fc.inputPos, ⟨0, by omega⟩,
           fc, ⟨rem + 1, by omega⟩, ⟨0, Nat.two_pow_pos m⟩, prevB) := by
        change sysNext atm eCore eAct1 deg c₁ c₂ w T (mem τ) (ρ.actions τ) = _
        rw [hmem]; unfold sysNext; dsimp only; rw [hdec0, coreStep_chooseHeads]
        simp [hnotRej0, hs]
      have hdec1 : decodeSysAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τ + 1)) =
          (pickWinMove atm w rem fc, fun _ => (none, false)) := by
        rw [hact0 (τ + 1), hmem1]; simp [sysAct]
      set b : Bool := if atm.universal q then
        decodeEnvAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τ + 1))
        else pickWinMove atm w rem fc
      set act := atm.action q inSym hs b
      set nextIpos := moveInputPos fc.inputPos act.inputTape
      have hst2 : ρ.states (τ + 2) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
          (.cellBit act.state (fc.out.push act.output) (decide (t = 0)) hs act.workTapes
            (fun _ => false) (fun _ => false) true true true true true false false)
          nextIpos ⟨0, by omega⟩ := by
        rw [show τ + 2 = (τ + 1) + 1 by omega, ρ.state_succ, hst1, atmArena_trans_eq]
        dsimp only; rw [hdec1, coreStep_chooseMove]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [← moveInputPos_eq_code fc.inputPos]
      have hmem2 : mem (τ + 2) =
          (.cellBit act.state (fc.out.push act.output) (decide (t = 0)) hs act.workTapes
            (fun _ => false) (fun _ => false) true true true true true false false,
           nextIpos, ⟨0, by omega⟩, fc, ⟨rem + 1, by omega⟩, ⟨0, Nat.two_pow_pos m⟩, b) := by
        rw [show τ + 2 = (τ + 1) + 1 by omega]
        change sysNext atm eCore eAct1 deg c₁ c₂ w T (mem (τ + 1)) (ρ.actions (τ + 1)) = _
        rw [hmem1]; unfold sysNext; dsimp only; rw [hdec1, coreStep_chooseMove]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [← moveInputPos_eq_code fc.inputPos]
      have hinitArg : decide (t = 0) = true → fc = FinCfg.init q w.length m hm4 := by
        intro ht0
        have hfc := hinit0 (of_decide_eq_true ht0)
        have hq0 : q = atm.toPTM.toNTM.q₀ := by
          have : some q = some atm.toPTM.toNTM.q₀ := by rw [← hfcq, hfc]; rfl
          exact Option.some.inj this
        subst hq0; exact hfc
      have ⟨hsweep, hstEnd, hmemEnd⟩ := forward_cell_sweep atm eCore eAct1 deg c₁ c₂ T w
        σ₁ hmatch hfcq hinitArg hst2 hmem2
      set fc' := fc.step atm w b
      have hcnext : atm.toPTM.stepCoins (coins ++ [b]) (atm.toPTM.toNTM.initCfg w) =
          atm.next b (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)) := by
        rw [MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons,
          MultiTapePTM.stepCoins_nil]; rfl
      have hmatch' : fc'.Matches
          (atm.toPTM.stepCoins (coins ++ [b]) (atm.toPTM.toNTM.initCfg w)) := by
        rw [hcnext]; exact FinCfg.step_matches atm hm4 hwin hS coins hmatch b
      have hacc' : atm.AcceptsWithin rem
          (atm.toPTM.stepCoins (coins ++ [b]) (atm.toPTM.toNTM.initCfg w)) := by
        rw [hcnext]
        have hcq : (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)).state = some q :=
          hmatch.1.symm.trans hfcq
        cases hu : atm.universal q
        · rw [atm.acceptsWithin_succ_of_existential hcq hu] at haccR
          have hbEq : b = pickWinMove atm w rem fc := by simp [b, hu]
          rw [hbEq]
          obtain ⟨bw, hbw⟩ := haccR
          have hiff0 := FinCfg.toCfg_next_acceptsWithin_iff atm hm4 hwin hS coins (rem := rem)
            hmatch false
          unfold pickWinMove
          split_ifs with hf
          · exact hiff0.mp hf
          · cases bw
            · exact absurd (hiff0.mpr hbw) hf
            · exact hbw
        · rw [atm.acceptsWithin_succ_of_universal hcq hu] at haccR
          exact haccR b
      have htauNext : τ + 2 + 2 ^ m * (m + 2) = (t + 1) * atmBlockLen m := by
        dsimp only [τ]; rw [atmBlockLen_eq]; ring
      change ρ.states (τ + 2 + 2 ^ m * (m + 2)) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
        (match act.state with
         | some qnext => .chooseHeads qnext (fc.out.push act.output) false
         | none => if fc.out.push act.output = .oneTrue then .audit false else .reject)
        nextIpos ⟨0, by omega⟩ at hstEnd
      change mem (τ + 2 + 2 ^ m * (m + 2)) =
        (match act.state with
         | some qnext => .chooseHeads qnext (fc.out.push act.output) false
         | none => if fc.out.push act.output = .oneTrue then .audit false else .reject,
         nextIpos, ⟨0, by omega⟩, fc', ⟨rem, by omega⟩, ⟨0, Nat.two_pow_pos m⟩, b) at hmemEnd
      rw [htauNext] at hstEnd hmemEnd
      have hfc'State : fc'.state = act.state := FinCfg.step_state_of_some atm w fc b hfcq
      have hfc'Out : fc'.out = fc.out.push act.output := FinCfg.step_out_of_some atm w fc b hfcq
      have hfc'Ipos : fc'.inputPos = nextIpos := FinCfg.step_inputPos_of_some atm w fc b hfcq
      have hblockT : BlockSpec t fc fc' b := ⟨q, hfcq, rfl, hst, hst1, hsweep⟩
      rcases hq' : act.state with _ | qnext
      · have hc'None : (atm.toPTM.stepCoins (coins ++ [b])
            (atm.toPTM.toNTM.initCfg w)).state = none := hmatch'.1.symm.trans (hfc'State.trans hq')
        have hc'Out : (atm.toPTM.stepCoins (coins ++ [b])
            (atm.toPTM.toNTM.initCfg w)).output = [true] :=
          (atm.acceptsWithin_of_halted hc'None).mp hacc'
        have houtTrue : fc.out.push act.output = .oneTrue := by
          rw [← hfc'Out, hmatch'.2.2.1, hc'Out]; rfl
        simp only [hq', houtTrue, ↓reduceIte] at hstEnd
        refine ⟨t + 1, fun s => if s = t then fc else fc', fun _ => b, nextIpos,
          by omega, by simp, ?_, ?_, ?_, hstEnd⟩
        · intro s hts hst'
          have hseq : s = t := by omega
          subst hseq; have hne : s + 1 ≠ s := by omega
          simpa [hne] using hblockT
        · intro s hts hst' r
          have hseq : s = t := by omega
          subst hseq; simpa using (hmatch.2.2.2.1 r).2
        · intro r
          have hne : t + 1 ≠ t := by omega
          simpa [hne] using (hmatch'.2.2.2.1 r).2
      · rw [hq'] at hstEnd hmemEnd
        have hfc'q : fc'.state = some qnext := hfc'State.trans hq'
        have hnot0 : decide (t + 1 = 0) = false := decide_eq_false (by omega)
        rw [← hfc'Out, ← hfc'Ipos, ← hnot0] at hstEnd hmemEnd
        obtain ⟨tEnd, fcs, bs, iposEnd, htlt, hfcst1, hblocks, hheads, hheadEnd, haud⟩ :=
          ih (t + 1) (by omega) (coins ++ [b]) fc' qnext b hmatch' hfc'q
            (fun h => absurd h (by omega)) hacc' hstEnd hmemEnd
        refine ⟨tEnd, fun s => if s = t then fc else fcs s,
          fun s => if s = t then b else bs s, iposEnd, by omega, by simp, ?_, ?_, ?_, haud⟩
        · intro s hts hst'
          by_cases hstEq : s = t
          · subst hstEq; have hne : s + 1 ≠ s := by omega
            simpa [hne, hfcst1] using hblockT
          · have hne1 : s + 1 ≠ t := by omega
            simpa [hstEq, hne1] using hblocks s (by omega) hst'
        · intro s hts hst' r
          by_cases hstEq : s = t
          · subst hstEq; simpa using (hmatch.2.2.2.1 r).2
          · simpa [hstEq] using hheads s (by omega) hst' r
        · intro r
          have hne : tEnd ≠ t := by omega
          simpa [hne] using hheadEnd r
  -- Launch `htrace` from `t = 0`, `rem = T`.
  have hst0 : ρ.states (0 * atmBlockLen m) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
      (.chooseHeads atm.toPTM.toNTM.q₀ fc0.out (decide (0 = 0))) fc0.inputPos ⟨0, by omega⟩ := by
    simpa [ρ, fc0, FinCfg.init_out, FinCfg.init_inputPos] using
      atmStateOf_s0 atm eCore eAct1 deg c₁ c₂ w
  have hmem0 : mem (0 * atmBlockLen m) =
      (.chooseHeads atm.toPTM.toNTM.q₀ fc0.out (decide (0 = 0)), fc0.inputPos, ⟨0, by omega⟩,
       fc0, ⟨T, by omega⟩, ⟨0, Nat.two_pow_pos m⟩, false) := by
    rw [Nat.zero_mul]; rfl
  obtain ⟨tEnd, fcs, bs, iposEnd, htEndPos, _, hblocks, hheads, _, haud⟩ :=
    htrace T 0 le_rfl [] fc0 atm.toPTM.toNTM.q₀ false (FinCfg.init_matches atm w hm4) rfl
      (fun _ => rfl) haccT hst0 hmem0
  set τ_audit := tEnd * atmBlockLen m
  have ⟨haudPhase, haudAcc⟩ := atmRun_audit_phase atm eCore eAct1 deg c₁ c₂ w ρ τ_audit iposEnd haud
  -- Classify every time `u < τ_audit` into its unique block `s < tEnd` and offset.
  have hbeforeAudit : ∀ u < τ_audit, ∀ j < m,
      ¬ LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) u (.var (propAuditBit k j)) := by
    intro u hu j hj
    set s := u / atmBlockLen m
    set off := u % atmBlockLen m
    have hblPos : 0 < atmBlockLen m := by rw [atmBlockLen_eq]; omega
    have hsLt : s < tEnd := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have huEq : u = s * atmBlockLen m + off := by
      have := Nat.div_add_mod u (atmBlockLen m); dsimp only [s, off]; rw [Nat.mul_comm] at this
      omega
    have hoffLt : off < atmBlockLen m := Nat.mod_lt u hblPos
    obtain ⟨q, _, _, hstS, hstS1, hsweepS⟩ := hblocks s (Nat.zero_le s) hsLt
    rw [huEq]
    by_cases h0 : off = 0
    · rw [h0, Nat.add_zero, atmTrace_sat_auditBit_iff atm eCore eAct1 deg c₁ c₂ w ρ hstS hj]
      rintro ⟨hc, -⟩; exact absurd hc (fun h => by cases h)
    · by_cases h1 : off = 1
      · rw [h1, atmTrace_sat_auditBit_iff atm eCore eAct1 deg c₁ c₂ w ρ hstS1 hj]
        rintro ⟨hc, -⟩; exact absurd hc (fun h => by cases h)
      · set remOff := off - 2
        set a := remOff / (m + 2)
        set d := remOff % (m + 2)
        have haLt : a < 2 ^ m := by
          have hremLt : remOff < 2 ^ m * (m + 2) := by rw [atmBlockLen_eq] at hoffLt; omega
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hdLt : d < m + 2 := Nat.mod_lt remOff (by omega)
        have hoffEq : s * atmBlockLen m + off = s * atmBlockLen m + 2 + a * (m + 2) + d := by
          have := Nat.div_add_mod remOff (m + 2); dsimp only [a, d]; rw [Nat.mul_comm] at this
          omega
        rw [hoffEq]
        obtain ⟨hbitsS, hemitS⟩ := hsweepS a haLt
        by_cases hdm : d ≤ m
        · rw [atmTrace_sat_auditBit_iff atm eCore eAct1 deg c₁ c₂ w ρ (hbitsS d hdm) hj]
          rintro ⟨hc, -⟩; exact absurd hc (fun h => by cases h)
        · have hdEq : d = m + 1 := by omega
          rw [hdEq, show s * atmBlockLen m + 2 + a * (m + 2) + (m + 1) =
              s * atmBlockLen m + 2 + a * (m + 2) + m + 1 by omega,
            atmTrace_sat_auditBit_iff atm eCore eAct1 deg c₁ c₂ w ρ hemitS hj]
          rintro ⟨hc, -⟩; exact absurd hc (fun h => by cases h)
  -- Characterize `propCellStart` across the entire infinite run `ρ`.
  have hcellStart_iff : ∀ u,
      LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) u (.var propCellStart) ↔
        ∃ s < tEnd, ∃ a < 2 ^ m, u = s * atmBlockLen m + 2 + a * (m + 2) := by
    intro u
    constructor
    · intro hcs
      by_cases hu : u < τ_audit
      · set s := u / atmBlockLen m
        set off := u % atmBlockLen m
        have hblPos : 0 < atmBlockLen m := by rw [atmBlockLen_eq]; omega
        have hsLt : s < tEnd := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have huEq : u = s * atmBlockLen m + off := by
          have := Nat.div_add_mod u (atmBlockLen m); dsimp only [s, off]; rw [Nat.mul_comm] at this
          omega
        have hoffLt : off < atmBlockLen m := Nat.mod_lt u hblPos
        obtain ⟨q, _, _, hstS, hstS1, hsweepS⟩ := hblocks s (Nat.zero_le s) hsLt
        rw [huEq] at hcs
        by_cases h0 : off = 0
        · rw [h0, Nat.add_zero,
            atmTrace_sat_cellStart_iff atm eCore eAct1 deg c₁ c₂ w ρ hstS] at hcs
          exact hcs.1.elim
        · by_cases h1 : off = 1
          · rw [h1, atmTrace_sat_cellStart_iff atm eCore eAct1 deg c₁ c₂ w ρ hstS1] at hcs
            exact hcs.1.elim
          · set remOff := off - 2
            set a := remOff / (m + 2)
            set d := remOff % (m + 2)
            have haLt : a < 2 ^ m := by
              have hremLt : remOff < 2 ^ m * (m + 2) := by rw [atmBlockLen_eq] at hoffLt; omega
              exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
            have hdLt : d < m + 2 := Nat.mod_lt remOff (by omega)
            have hoffEq : s * atmBlockLen m + off = s * atmBlockLen m + 2 + a * (m + 2) + d := by
              have := Nat.div_add_mod remOff (m + 2); dsimp only [a, d]; rw [Nat.mul_comm] at this
              omega
            rw [hoffEq] at hcs
            obtain ⟨hbitsS, hemitS⟩ := hsweepS a haLt
            by_cases hdm : d ≤ m
            · rw [atmTrace_sat_cellStart_iff atm eCore eAct1 deg c₁ c₂ w ρ (hbitsS d hdm)] at hcs
              have hd0 : d = 0 := hcs.2
              refine ⟨s, hsLt, a, haLt, ?_⟩
              rw [huEq, hoffEq, hd0, Nat.add_zero]
            · have hdEq : d = m + 1 := by omega
              rw [hdEq, show s * atmBlockLen m + 2 + a * (m + 2) + (m + 1) =
                  s * atmBlockLen m + 2 + a * (m + 2) + m + 1 by omega,
                atmTrace_sat_cellStart_iff atm eCore eAct1 deg c₁ c₂ w ρ hemitS] at hcs
              exact hcs.1.elim
      · by_cases hle : u ≤ τ_audit + m
        · set r := u - τ_audit
          have heq : u = τ_audit + r := by omega
          rw [heq, atmTrace_sat_cellStart_iff atm eCore eAct1 deg c₁ c₂ w ρ
            (haudPhase r (by omega))] at hcs
          exact hcs.1.elim
        · set d' := u - (τ_audit + m + 1)
          have heq : u = τ_audit + m + 1 + d' := by omega
          rw [heq, atmTrace_sat_cellStart_iff atm eCore eAct1 deg c₁ c₂ w ρ (haudAcc d')] at hcs
          exact hcs.1.elim
    · rintro ⟨s, hsLt, a, haLt, rfl⟩
      obtain ⟨_, _, _, _, _, hsweepS⟩ := hblocks s (Nat.zero_le s) hsLt
      have hbit0 := (hsweepS a haLt).1 0 (Nat.zero_le m)
      have hbit0' : ρ.states (s * atmBlockLen m + 2 + a * (m + 2)) = _ := hbit0
      rw [atmTrace_sat_cellStart_iff atm eCore eAct1 deg c₁ c₂ w ρ hbit0']
      exact ⟨trivial, rfl⟩
  -- Prove the 3 conjuncts of `atmWinFormula k m`.
  rw [atmWinFormula_eq]
  simp only [LTL.sat_and]
  refine ⟨?_, ?_, ?_⟩
  · -- Conjunct 1: `F accepted`.
    rw [LTL.sat_eventually_iff]
    refine ⟨τ_audit + m + 1, Nat.zero_le _, ?_⟩
    rw [atmTrace_sat_accepted_iff atm eCore eAct1 deg c₁ c₂ w ρ (by simpa using haudAcc 0)]
  · -- Conjunct 2: `ltlIncCounter m`.
    rw [ltlIncCounter_eq, LTL.sat_always_iff]
    intro τ _
    rw [LTL.sat_imp, LTL.sat_and, LTL.sat_neg, LTL.sat_nextPow_iff]
    rintro ⟨hcs, hnotLast⟩
    obtain ⟨s, hsLt, a, haLt, rfl⟩ := (hcellStart_iff τ).mp hcs
    obtain ⟨_, _, _, _, _, hsweepS⟩ := hblocks s (Nat.zero_le s) hsLt
    have hbitM := (hsweepS a haLt).1 m le_rfl
    rw [atmTrace_sat_isLastCell_cellBit atm eCore eAct1 deg c₁ c₂ w ρ hbitM rfl] at hnotLast
    have haNotLast : a < 2 ^ m - 1 := by
      by_contra hge
      have haEq : a = 2 ^ m - 1 := by omega
      apply hnotLast
      exact (bitsToNat_eq_allOnes_iff a.testBit m).mp (by rw [bitsToNat_testBit_of_lt haLt, haEq])
    have hallOnesFalse : allOnesAt a.testBit m = false := by
      cases h : allOnesAt a.testBit m
      · rfl
      · exact absurd h hnotLast
    rw [LTL.sat_bigAnd_iff]
    intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨j, hjMem, rfl⟩ := hφ
    have hj : j < m := List.mem_range.mp hjMem
    rw [LTL.sat_iff, LTL.sat_nextPow_iff, LTL.sat_nextPow_iff]
    have hstep1 : s * atmBlockLen m + 2 + a * (m + 2) + (m + 3 + j) =
        s * atmBlockLen m + 2 + (a + 1) * (m + 2) + (j + 1) := by ring
    rw [hstep1]
    have hbitNext := (hsweepS (a + 1) (by omega)).1 (j + 1) (by omega)
    have hbitCur := (hsweepS a haLt).1 (j + 1) (by omega)
    rw [atmTrace_sat_addrBit_cellBit atm eCore eAct1 deg c₁ c₂ w ρ hbitNext
        (Nat.succ_pos j) (Nat.succ_le_of_lt hj),
      atmTrace_sat_expNextBit_cellBit atm eCore eAct1 deg c₁ c₂ w ρ hbitCur
        (Nat.succ_pos j) (Nat.succ_le_of_lt hj)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hexp := expBitAt_eq_succ_testBit hallOnesFalse hj
    rw [bitsToNat_testBit_of_lt haLt] at hexp
    rw [hexp]
  · -- Conjunct 3: `ltlMemConsistent k m`.
    set e : ℕ → Bool := fun j =>
      decodeEnvAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τ_audit + j))
    set addrStar : ℕ := bitsToNat e m
    have haddrStarLt : addrStar < 2 ^ m := bitsToNat_lt e m
    have hatTarget_iff : ∀ s (hs : s < tEnd) a (ha : a < 2 ^ m),
        LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ)
          (s * atmBlockLen m + 2 + a * (m + 2)) (ltlAtTarget k m) ↔ a = addrStar := by
      intro s hsLt a haLt
      obtain ⟨_, _, _, _, _, hsweepS⟩ := hblocks s (Nat.zero_le s) hsLt
      have hltAud : s * atmBlockLen m + 2 + a * (m + 2) ≤ τ_audit := by
        have h1 : 2 + a * (m + 2) ≤ atmBlockLen m := by
          rw [atmBlockLen_eq]
          have : a * (m + 2) ≤ 2 ^ m * (m + 2) := Nat.mul_le_mul_right _ (Nat.le_of_lt haLt)
          omega
        calc s * atmBlockLen m + 2 + a * (m + 2)
            ≤ s * atmBlockLen m + atmBlockLen m := by omega
          _ = (s + 1) * atmBlockLen m := by ring
          _ ≤ tEnd * atmBlockLen m := Nat.mul_le_mul_right _ hsLt
      rw [ltlAtTarget_eq, LTL.sat_bigAnd_iff]
      constructor
      · intro hall
        rw [← bitsToNat_testBit_of_lt haLt]
        dsimp only [addrStar]
        rw [bitsToNat_eq_iff]
        intro j hj
        have hφ := hall _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
        rw [LTL.sat_iff, LTL.sat_nextPow_iff,
          atmTrace_sat_addrBit_cellBit atm eCore eAct1 deg c₁ c₂ w ρ
            ((hsweepS a haLt).1 (j + 1) (by omega)) (Nat.succ_pos j) (Nat.succ_le_of_lt hj),
          atmTrace_sat_auditBit_eventually_iff atm eCore eAct1 deg c₁ c₂ w ρ
            haud hbeforeAudit hltAud hj] at hφ
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at hφ
        change a.testBit j = true ↔ e j = true at hφ
        cases h1 : a.testBit j <;> cases h2 : e j <;> simp [h1, h2] at hφ ⊢
      · intro haEq φ hφ
        rw [List.mem_map] at hφ
        obtain ⟨j, hjMem, rfl⟩ := hφ
        have hj : j < m := List.mem_range.mp hjMem
        rw [LTL.sat_iff, LTL.sat_nextPow_iff,
          atmTrace_sat_addrBit_cellBit atm eCore eAct1 deg c₁ c₂ w ρ
            ((hsweepS a haLt).1 (j + 1) (by omega)) (Nat.succ_pos j) (Nat.succ_le_of_lt hj),
          atmTrace_sat_auditBit_eventually_iff atm eCore eAct1 deg c₁ c₂ w ρ
            haud hbeforeAudit hltAud hj]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [haEq, testBit_bitsToNat hj]
    have hnextTarget : ∀ (s : ℕ) (hs : s < tEnd) (ψ : LTL ℕ),
        (s + 1 < tEnd →
          LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ)
            ((s + 1) * atmBlockLen m + 2 + addrStar * (m + 2)) ψ) →
        LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ)
          (s * atmBlockLen m + 2 + addrStar * (m + 2)) (ltlNextTargetMatches k m ψ) := by
      intro s hsLt ψ hψ
      rw [ltlNextTargetMatches_eq, LTL.sat_next, LTL.sat_unt_iff]
      set τ0 := s * atmBlockLen m + 2 + addrStar * (m + 2)
      by_cases hs1 : s + 1 < tEnd
      · set τ1 := (s + 1) * atmBlockLen m + 2 + addrStar * (m + 2)
        have hlt01 : τ0 + 1 ≤ τ1 := by
          dsimp only [τ0, τ1]
          rw [atmBlockLen_eq]
          have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          nlinarith
        refine ⟨τ1, hlt01, ?_, ?_⟩
        · rw [LTL.sat_or]
          right
          rw [LTL.sat_and, LTL.sat_and]
          exact ⟨(hcellStart_iff τ1).mpr ⟨s + 1, hs1, addrStar, haddrStarLt, rfl⟩,
            (hatTarget_iff (s + 1) hs1 addrStar haddrStarLt).mpr rfl, hψ hs1⟩
        · intro u hu1 hu2
          rw [LTL.sat_neg, LTL.sat_and]
          rintro ⟨hcs, hat⟩
          obtain ⟨s', hs'Lt, a', ha'Lt, huEq⟩ := (hcellStart_iff u).mp hcs
          rw [huEq] at hat
          have ha'Eq : a' = addrStar := (hatTarget_iff s' hs'Lt a' ha'Lt).mp hat
          subst ha'Eq
          have hblPos : 0 < atmBlockLen m := by rw [atmBlockLen_eq]; omega
          have hgt : s * atmBlockLen m < s' * atmBlockLen m := by omega
          have hlt' : s' * atmBlockLen m < (s + 1) * atmBlockLen m := by omega
          have h1 : s < s' := by nlinarith
          have h2 : s' < s + 1 := by nlinarith
          omega
      · have hsEq : s + 1 = tEnd := by omega
        have hltAud : τ0 + 1 ≤ τ_audit + m + 1 := by
          have h1 : 2 + addrStar * (m + 2) ≤ atmBlockLen m := by
            rw [atmBlockLen_eq]
            have : addrStar * (m + 2) ≤ 2 ^ m * (m + 2) :=
              Nat.mul_le_mul_right _ (Nat.le_of_lt haddrStarLt)
            omega
          calc τ0 + 1 = s * atmBlockLen m + (2 + addrStar * (m + 2)) + 1 := by
                dsimp only [τ0]; omega
            _ ≤ s * atmBlockLen m + atmBlockLen m + 1 := by omega
            _ = (s + 1) * atmBlockLen m + 1 := by ring
            _ = τ_audit + 1 := by rw [hsEq]
            _ ≤ τ_audit + m + 1 := by omega
        refine ⟨τ_audit + m + 1, hltAud, ?_, ?_⟩
        · rw [LTL.sat_or]
          left
          rw [atmTrace_sat_accepted_iff atm eCore eAct1 deg c₁ c₂ w ρ (by simpa using haudAcc 0)]
        · intro u hu1 hu2
          rw [LTL.sat_neg, LTL.sat_and]
          rintro ⟨hcs, hat⟩
          obtain ⟨s', hs'Lt, a', ha'Lt, huEq⟩ := (hcellStart_iff u).mp hcs
          rw [huEq] at hat
          have ha'Eq : a' = addrStar := (hatTarget_iff s' hs'Lt a' ha'Lt).mp hat
          subst ha'Eq
          have hblPos : 0 < atmBlockLen m := by rw [atmBlockLen_eq]; omega
          have hgt : s * atmBlockLen m < s' * atmBlockLen m := by omega
          have h1 : s < s' := by nlinarith
          omega
    rw [ltlMemConsistent_eq, LTL.sat_always_iff]
    intro τ _
    rw [LTL.sat_imp, LTL.sat_and]
    rintro ⟨hcs, hat⟩
    obtain ⟨s, hsLt, a, haLt, rfl⟩ := (hcellStart_iff τ).mp hcs
    have haEq : a = addrStar := (hatTarget_iff s hsLt a haLt).mp hat
    subst haEq
    rw [LTL.sat_bigAnd_iff]
    intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨r, -, rfl⟩ := hφ
    obtain ⟨q, hfcq, hstepEq, -, -, hsweepS⟩ := hblocks s (Nat.zero_le s) hsLt
    set aFin : Fin (2 ^ m) := ⟨addrStar, haddrStarLt⟩
    have hemitS := (hsweepS addrStar haddrStarLt).2
    set τ0 := s * atmBlockLen m + 2 + addrStar * (m + 2)
    set inSym : Option Bool :=
      if (fcs s).inputPos.val = 0 then none
      else if (fcs s).inputPos.val = w.length + 1 then none
      else some (w.getD ((fcs s).inputPos.val - 1) false)
    set hs : Fin k → Option Bool := fun r' => (fcs s).tape r' ((fcs s).head r')
    set act := atm.action q inSym hs (bs s)
    have hheadUpd : (fcs (s + 1)).head r =
        match (act.workTapes r).2 with
        | .neg => ⟨if ((fcs s).head r).val = 0 then 0 else ((fcs s).head r).val - 1,
            by have := ((fcs s).head r).isLt; split_ifs <;> omega⟩
        | .zero => (fcs s).head r
        | .pos => ⟨if ((fcs s).head r).val + 1 < 2 ^ m then ((fcs s).head r).val + 1
              else 2 ^ m - 1,
            by
              have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
              split_ifs with h
              · exact h
              · omega⟩ := by
      rw [hstepEq]; exact FinCfg.step_head_of_some atm w (fcs s) (bs s) hfcq r
    have hbdS := hheads s (Nat.zero_le s) hsLt r
    rw [ltlTapeConsistent_eq, LTL.sat_bigAnd_iff]
    intro ψ hψ
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with ⟨sym0, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · rw [LTL.sat_imp, LTL.sat_nextPow_iff]
      intro hexp
      rw [show τ0 + (m + 1) = τ0 + m + 1 by omega,
        atmTrace_sat_emit_expSymIs atm eCore eAct1 deg c₁ c₂ w ρ hemitS r sym0] at hexp
      refine hnextTarget s hsLt _ fun hs1 => ?_
      obtain ⟨_, _, _, _, _, hsweepS1⟩ := hblocks (s + 1) (Nat.zero_le _) hs1
      rw [LTL.sat_nextPow_iff, show (s + 1) * atmBlockLen m + 2 + addrStar * (m + 2) + (m + 1) =
          (s + 1) * atmBlockLen m + 2 + addrStar * (m + 2) + m + 1 by omega,
        atmTrace_sat_emit_symIs atm eCore eAct1 deg c₁ c₂ w ρ
          (hsweepS1 addrStar haddrStarLt).2 r sym0]
      exact hexp
    · rw [LTL.sat_imp, LTL.sat_and, LTL.sat_nextPow_iff, LTL.sat_neg, LTL.sat_nextPow_iff]
      rintro ⟨hnotNeg, hexpH⟩
      rw [show τ0 + (m + 1) = τ0 + m + 1 by omega] at hnotNeg hexpH
      rw [atmTrace_sat_emit_dirIsNeg atm eCore eAct1 deg c₁ c₂ w ρ hemitS r] at hnotNeg
      rw [atmTrace_sat_emit_expHeadLocal atm eCore eAct1 deg c₁ c₂ w ρ hemitS r] at hexpH
      refine hnextTarget s hsLt _ fun hs1 => ?_
      obtain ⟨_, _, _, _, _, hsweepS1⟩ := hblocks (s + 1) (Nat.zero_le _) hs1
      rw [LTL.sat_nextPow_iff, show (s + 1) * atmBlockLen m + 2 + addrStar * (m + 2) + (m + 1) =
          (s + 1) * atmBlockLen m + 2 + addrStar * (m + 2) + m + 1 by omega,
        atmTrace_sat_emit_headAt atm eCore eAct1 deg c₁ c₂ w ρ
          (hsweepS1 addrStar haddrStarLt).2 r, decide_eq_true_eq]
      cases hd : (act.workTapes r).2 with
      | neg => exact absurd hd hnotNeg
      | zero =>
        simp only [hd, decide_eq_true_eq] at hexpH
        rw [hheadUpd, hd]; exact hexpH
      | pos =>
        simp only [hd, decide_eq_true_eq] at hexpH
        rw [hheadUpd, hd]
        apply Fin.ext
        have hlt1 : ((fcs s).head r).val + 1 < 2 ^ m := hbdS.2
        simp only [hlt1, ↓reduceIte]
        exact hexpH.2
    · rw [LTL.sat_imp, LTL.sat_and, LTL.sat_nextPow_iff, LTL.sat_neg, LTL.sat_nextPow_iff,
        LTL.sat_neg]
      rintro ⟨hnotNeg, hnotExpH⟩
      rw [show τ0 + (m + 1) = τ0 + m + 1 by omega] at hnotNeg hnotExpH
      rw [atmTrace_sat_emit_dirIsNeg atm eCore eAct1 deg c₁ c₂ w ρ hemitS r] at hnotNeg
      rw [atmTrace_sat_emit_expHeadLocal atm eCore eAct1 deg c₁ c₂ w ρ hemitS r] at hnotExpH
      refine hnextTarget s hsLt _ fun hs1 => ?_
      obtain ⟨_, _, _, _, _, hsweepS1⟩ := hblocks (s + 1) (Nat.zero_le _) hs1
      rw [LTL.sat_nextPow_iff, LTL.sat_neg,
        show (s + 1) * atmBlockLen m + 2 + addrStar * (m + 2) + (m + 1) =
          (s + 1) * atmBlockLen m + 2 + addrStar * (m + 2) + m + 1 by omega,
        atmTrace_sat_emit_headAt atm eCore eAct1 deg c₁ c₂ w ρ
          (hsweepS1 addrStar haddrStarLt).2 r, decide_eq_true_eq]
      intro hheq
      apply hnotExpH
      cases hd : (act.workTapes r).2 with
      | neg => exact absurd hd hnotNeg
      | zero =>
        simp only [decide_eq_true_eq]
        rw [hheadUpd, hd] at hheq; exact hheq
      | pos =>
        simp only [decide_eq_true_eq]
        rw [hheadUpd, hd] at hheq
        have hv := congrArg Fin.val hheq
        have hlt1 : ((fcs s).head r).val + 1 < 2 ^ m := hbdS.2
        simp only [hlt1, ↓reduceIte] at hv
        exact ⟨by omega, hv⟩
    · rw [LTL.sat_imp, LTL.sat_and, LTL.sat_nextPow_iff, LTL.sat_nextPow_iff]
      rintro ⟨hneg, hlast⟩
      rw [show τ0 + (m + 1) = τ0 + m + 1 by omega] at hneg hlast
      rw [atmTrace_sat_emit_dirIsNeg atm eCore eAct1 deg c₁ c₂ w ρ hemitS r] at hneg
      rw [atmTrace_sat_emit_isLastCell atm eCore eAct1 deg c₁ c₂ w ρ hemitS,
        decide_eq_true_eq] at hlast
      refine hnextTarget s hsLt _ fun hs1 => ?_
      obtain ⟨_, _, _, _, _, hsweepS1⟩ := hblocks (s + 1) (Nat.zero_le _) hs1
      rw [LTL.sat_nextPow_iff, LTL.sat_neg,
        show (s + 1) * atmBlockLen m + 2 + addrStar * (m + 2) + (m + 1) =
          (s + 1) * atmBlockLen m + 2 + addrStar * (m + 2) + m + 1 by omega,
        atmTrace_sat_emit_headAt atm eCore eAct1 deg c₁ c₂ w ρ
          (hsweepS1 addrStar haddrStarLt).2 r, decide_eq_true_eq]
      intro hheq
      have hv := congrArg Fin.val hheq
      have hbdNext := hheads (s + 1) (Nat.zero_le _) hs1 r
      dsimp only [aFin] at hv
      omega
    · rw [LTL.sat_imp, LTL.sat_and, LTL.sat_and, LTL.sat_nextPow_iff, LTL.sat_nextPow_iff,
        LTL.sat_neg, LTL.sat_nextPow_iff]
      rintro ⟨⟨hneg, hnotLast⟩, hnextH⟩
      rw [show τ0 + (m + 1) = τ0 + m + 1 by omega] at hneg hnotLast
      rw [atmTrace_sat_emit_dirIsNeg atm eCore eAct1 deg c₁ c₂ w ρ hemitS r] at hneg
      rw [atmTrace_sat_emit_isLastCell atm eCore eAct1 deg c₁ c₂ w ρ hemitS,
        decide_eq_true_eq] at hnotLast
      have ha1Lt : addrStar + 1 < 2 ^ m := by omega
      have htau2 : τ0 + (2 * m + 3) =
          s * atmBlockLen m + 2 + (addrStar + 1) * (m + 2) + m + 1 := by dsimp only [τ0]; ring
      rw [htau2, atmTrace_sat_emit_headAt atm eCore eAct1 deg c₁ c₂ w ρ
        (hsweepS (addrStar + 1) ha1Lt).2 r, decide_eq_true_eq] at hnextH
      refine hnextTarget s hsLt _ fun hs1 => ?_
      obtain ⟨_, _, _, _, _, hsweepS1⟩ := hblocks (s + 1) (Nat.zero_le _) hs1
      rw [LTL.sat_nextPow_iff, show (s + 1) * atmBlockLen m + 2 + addrStar * (m + 2) + (m + 1) =
          (s + 1) * atmBlockLen m + 2 + addrStar * (m + 2) + m + 1 by omega,
        atmTrace_sat_emit_headAt atm eCore eAct1 deg c₁ c₂ w ρ
          (hsweepS1 addrStar haddrStarLt).2 r, decide_eq_true_eq]
      rw [hheadUpd, hneg]
      apply Fin.ext
      have hv := congrArg Fin.val hnextH
      dsimp only [aFin] at hv ⊢
      simp [hv]
    · rw [LTL.sat_imp, LTL.sat_and, LTL.sat_and, LTL.sat_nextPow_iff, LTL.sat_nextPow_iff,
        LTL.sat_neg, LTL.sat_nextPow_iff, LTL.sat_neg]
      rintro ⟨⟨hneg, hnotLast⟩, hnextH⟩
      rw [show τ0 + (m + 1) = τ0 + m + 1 by omega] at hneg hnotLast
      rw [atmTrace_sat_emit_dirIsNeg atm eCore eAct1 deg c₁ c₂ w ρ hemitS r] at hneg
      rw [atmTrace_sat_emit_isLastCell atm eCore eAct1 deg c₁ c₂ w ρ hemitS,
        decide_eq_true_eq] at hnotLast
      have ha1Lt : addrStar + 1 < 2 ^ m := by omega
      have htau2 : τ0 + (2 * m + 3) =
          s * atmBlockLen m + 2 + (addrStar + 1) * (m + 2) + m + 1 := by dsimp only [τ0]; ring
      rw [htau2, atmTrace_sat_emit_headAt atm eCore eAct1 deg c₁ c₂ w ρ
        (hsweepS (addrStar + 1) ha1Lt).2 r, decide_eq_true_eq] at hnextH
      refine hnextTarget s hsLt _ fun hs1 => ?_
      obtain ⟨_, _, _, _, _, hsweepS1⟩ := hblocks (s + 1) (Nat.zero_le _) hs1
      rw [LTL.sat_nextPow_iff, LTL.sat_neg,
        show (s + 1) * atmBlockLen m + 2 + addrStar * (m + 2) + (m + 1) =
          (s + 1) * atmBlockLen m + 2 + addrStar * (m + 2) + m + 1 by omega,
        atmTrace_sat_emit_headAt atm eCore eAct1 deg c₁ c₂ w ρ
          (hsweepS1 addrStar haddrStarLt).2 r, decide_eq_true_eq]
      intro hheq
      apply hnextH
      rw [hheadUpd, hneg] at hheq
      have hv := congrArg Fin.val hheq
      have hne0 : ((fcs s).head r).val ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at hv
      apply Fin.ext
      dsimp only [aFin] at hv ⊢
      omega

end Forward

end

end Papers.arxiv_2307_05076
