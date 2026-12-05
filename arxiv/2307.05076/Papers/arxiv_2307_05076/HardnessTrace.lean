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

public import Papers.arxiv_2307_05076.HardnessBase

/-!
# Proposition-Decoding and Post-Mortem Audit Trace Lemmas for `atmToTwoPlayerGame`

Provides clean, `let`-free proposition satisfaction equivalences for every atomic proposition of
`atmToTwoPlayerGame` (`accepted`, `cell_start`, `addr_bit`, `exp_next_bit`, `is_last_cell`,
`sym_is`, `head_at`, `exp_sym_is`, `exp_head_local`, `dir_is_neg`, and `audit_bit`), together with
the Phase-2 `F (audit_bit j)` characterization reused in both directions of the `2EXPTIME`-hardness
proof.

## Main definitions

* `Papers.arxiv_2307_05076.atmBlockLen`: exact step count `2 + 2^m * (m + 2)` of one simulated
  ATM configuration block.
* `Papers.arxiv_2307_05076.atmTrace`: lifted `ℕ`-indexed proposition trace of a run of
  `atmToTwoPlayerGame`.

## Main results

* `Papers.arxiv_2307_05076.atmRun_satisfies_iff`: reduces `Run.Satisfies` on `atmToTwoPlayerGame`
  to `LTL.Sat (atmTrace ...) 0 (atmWinFormula k m)`.
* `Papers.arxiv_2307_05076.atmTrace_sat_auditBit_eventually_iff`: post-mortem audit equivalence
  for `F (audit_bit j)` prior to entering Phase 2.
-/

namespace Papers.arxiv_2307_05076

open Turing

public section

/-- Exact number of game transitions occupied by one ATM configuration block. -/
@[expose] def atmBlockLen (m : ℕ) : ℕ := 2 + 2 ^ m * (m + 2)

theorem atmBlockLen_eq (m : ℕ) : atmBlockLen m = 2 + 2 ^ m * (m + 2) := rfl

/-- Lifted `ℕ`-indexed trace matching `TwoPlayerGame.sat_interpretLTL`. -/
@[expose] def atmTrace {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure) :
    ℕ → Set ℕ :=
  fun τ =>
    (fun q : ℕ =>
      (⟨q % ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).propsMinusOne + 1),
        Nat.mod_lt q (Nat.succ_pos _)⟩ :
        Fin ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).propsMinusOne + 1))) ⁻¹' ρ.trace τ

theorem atmTrace_apply {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure) (τ : ℕ) :
    atmTrace atm eCore eAct1 deg c₁ c₂ w ρ τ =
      (fun q : ℕ =>
        (⟨q % ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).propsMinusOne + 1),
          Nat.mod_lt q (Nat.succ_pos _)⟩ :
          Fin ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).propsMinusOne + 1))) ⁻¹'
        ρ.trace τ := rfl

theorem atmRun_satisfies_iff {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure) :
    ρ.Satisfies ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).interpretLTL
      (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).goal) ↔
      LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) 0
        (atmWinFormula k (atmAddrBits deg c₁ c₂ w.length)) := by
  have hgoal := (atmToTwoPlayerGame_dims atm eCore eAct1 deg c₁ c₂ w).2.2.2.2
  rw [Run.satisfies_iff, hgoal]
  exact TwoPlayerGame.sat_interpretLTL _ ρ.trace 0 _

/-- Base proposition satisfaction (`p < 5 + 9 * k`) directly in terms of `coreLabelBase`. -/
theorem atmTrace_sat_base_iff {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    {τ : ℕ} {c : CoreState k Q} {ipos : Fin (w.length + 2)}
    {bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2)}
    (hs : ρ.states τ = atmStateOf atm eCore eAct1 deg c₁ c₂ w c ipos bitIdx)
    (p : ℕ) (hp0 : p < 5 + 9 * k) :
    LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) τ (.var p) ↔
      coreLabelBase c (bitIdx.val == 0)
        (decide (1 ≤ bitIdx.val) && decide (bitIdx.val ≤ atmAddrBits deg c₁ c₂ w.length))
        (bitIdx.val == atmAddrBits deg c₁ c₂ w.length) ⟨p, hp0⟩ = true := by
  have h := atmRun_sat_var_iff atm eCore eAct1 deg c₁ c₂ w ρ τ c ipos bitIdx hs p (by omega)
  dsimp only at h
  simp only [hp0, ↓reduceDIte] at h
  exact h

theorem atmTrace_sat_accepted_iff {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    {τ : ℕ} {c : CoreState k Q} {ipos : Fin (w.length + 2)}
    {bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2)}
    (hs : ρ.states τ = atmStateOf atm eCore eAct1 deg c₁ c₂ w c ipos bitIdx) :
    LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) τ (.var propAccepted) ↔ c = .accepted := by
  have h0 : propAccepted < 5 + 9 * k := by rw [propAccepted_eq]; omega
  rw [atmTrace_sat_base_iff atm eCore eAct1 deg c₁ c₂ w ρ hs propAccepted h0]
  cases c <;> simp [coreLabelBase_reject, coreLabelBase_accepted, coreLabelBase_chooseHeads,
    coreLabelBase_chooseMove, coreLabelBase_cellBit, coreLabelBase_cellEmit, coreLabelBase_audit,
    propAccepted_eq]

theorem atmTrace_sat_cellStart_iff {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    {τ : ℕ} {c : CoreState k Q} {ipos : Fin (w.length + 2)}
    {bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2)}
    (hs : ρ.states τ = atmStateOf atm eCore eAct1 deg c₁ c₂ w c ipos bitIdx) :
    LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) τ (.var propCellStart) ↔
      (match c with | .cellBit .. => True | _ => False) ∧ bitIdx.val = 0 := by
  have h0 : propCellStart < 5 + 9 * k := by rw [propCellStart_eq]; omega
  rw [atmTrace_sat_base_iff atm eCore eAct1 deg c₁ c₂ w ρ hs propCellStart h0]
  cases c <;> simp [coreLabelBase_reject, coreLabelBase_accepted, coreLabelBase_chooseHeads,
    coreLabelBase_chooseMove, coreLabelBase_cellBit, coreLabelBase_cellEmit, coreLabelBase_audit,
    propCellStart_eq]

theorem atmTrace_sat_addrBit_cellBit {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    {τ : ℕ} {q' : Option Q} {out' : OutTrack} {isInit : Bool}
    {hsf : Fin k → Option Bool} {wAct : Fin k → Option (Option Bool) × SignType}
    {seenHead prevHead : Fin k → Bool}
    {firstCell carry allZero allOnes isCenter lastBit lastExpBit : Bool}
    {ipos : Fin (w.length + 2)} {bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2)}
    (hs : ρ.states τ = atmStateOf atm eCore eAct1 deg c₁ c₂ w
      (.cellBit q' out' isInit hsf wAct seenHead prevHead
        firstCell carry allZero allOnes isCenter lastBit lastExpBit) ipos bitIdx)
    (hb1 : 1 ≤ bitIdx.val) (hb2 : bitIdx.val ≤ atmAddrBits deg c₁ c₂ w.length) :
    LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) τ (.var propAddrBit) ↔ lastBit = true := by
  have h0 : propAddrBit < 5 + 9 * k := by rw [propAddrBit_eq]; omega
  rw [atmTrace_sat_base_iff atm eCore eAct1 deg c₁ c₂ w ρ hs propAddrBit h0]
  simp [coreLabelBase_cellBit, propAddrBit_eq, hb1, hb2]

theorem atmTrace_sat_expNextBit_cellBit {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    {τ : ℕ} {q' : Option Q} {out' : OutTrack} {isInit : Bool}
    {hsf : Fin k → Option Bool} {wAct : Fin k → Option (Option Bool) × SignType}
    {seenHead prevHead : Fin k → Bool}
    {firstCell carry allZero allOnes isCenter lastBit lastExpBit : Bool}
    {ipos : Fin (w.length + 2)} {bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2)}
    (hs : ρ.states τ = atmStateOf atm eCore eAct1 deg c₁ c₂ w
      (.cellBit q' out' isInit hsf wAct seenHead prevHead
        firstCell carry allZero allOnes isCenter lastBit lastExpBit) ipos bitIdx)
    (hb1 : 1 ≤ bitIdx.val) (hb2 : bitIdx.val ≤ atmAddrBits deg c₁ c₂ w.length) :
    LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) τ (.var propExpNextBit) ↔
      lastExpBit = true := by
  have h0 : propExpNextBit < 5 + 9 * k := by rw [propExpNextBit_eq]; omega
  rw [atmTrace_sat_base_iff atm eCore eAct1 deg c₁ c₂ w ρ hs propExpNextBit h0]
  simp [coreLabelBase_cellBit, propExpNextBit_eq, hb1, hb2]

theorem atmTrace_sat_isLastCell_cellBit {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    {τ : ℕ} {q' : Option Q} {out' : OutTrack} {isInit : Bool}
    {hsf : Fin k → Option Bool} {wAct : Fin k → Option (Option Bool) × SignType}
    {seenHead prevHead : Fin k → Bool}
    {firstCell carry allZero allOnes isCenter lastBit lastExpBit : Bool}
    {ipos : Fin (w.length + 2)} {bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2)}
    (hs : ρ.states τ = atmStateOf atm eCore eAct1 deg c₁ c₂ w
      (.cellBit q' out' isInit hsf wAct seenHead prevHead
        firstCell carry allZero allOnes isCenter lastBit lastExpBit) ipos bitIdx)
    (hbm : bitIdx.val = atmAddrBits deg c₁ c₂ w.length) :
    LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) τ (.var propIsLastCell) ↔
      allOnes = true := by
  have h0 : propIsLastCell < 5 + 9 * k := by rw [propIsLastCell_eq]; omega
  rw [atmTrace_sat_base_iff atm eCore eAct1 deg c₁ c₂ w ρ hs propIsLastCell h0]
  simp [coreLabelBase_cellBit, propIsLastCell_eq, hbm]

theorem atmTrace_sat_emit_isLastCell {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    {τ : ℕ} {q' : Option Q} {out' : OutTrack} {isInit : Bool}
    {hsf : Fin k → Option Bool} {wAct : Fin k → Option (Option Bool) × SignType}
    {seenHead' curHead : Fin k → Bool} {sym expSym : Fin k → Option Bool}
    {expHeadLocal : Fin k → Bool} {isLast : Bool}
    {ipos : Fin (w.length + 2)} {bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2)}
    (hs : ρ.states τ = atmStateOf atm eCore eAct1 deg c₁ c₂ w
      (.cellEmit q' out' isInit hsf wAct seenHead' curHead sym expSym expHeadLocal isLast)
      ipos bitIdx) :
    LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) τ (.var propIsLastCell) ↔ isLast = true := by
  have h0 : propIsLastCell < 5 + 9 * k := by rw [propIsLastCell_eq]; omega
  rw [atmTrace_sat_base_iff atm eCore eAct1 deg c₁ c₂ w ρ hs propIsLastCell h0]
  simp [coreLabelBase_cellEmit, propIsLastCell_eq]

theorem atmTrace_sat_emit_symIs {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    {τ : ℕ} {q' : Option Q} {out' : OutTrack} {isInit : Bool}
    {hsf : Fin k → Option Bool} {wAct : Fin k → Option (Option Bool) × SignType}
    {seenHead' curHead : Fin k → Bool} {sym expSym : Fin k → Option Bool}
    {expHeadLocal : Fin k → Bool} {isLast : Bool}
    {ipos : Fin (w.length + 2)} {bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2)}
    (hs : ρ.states τ = atmStateOf atm eCore eAct1 deg c₁ c₂ w
      (.cellEmit q' out' isInit hsf wAct seenHead' curHead sym expSym expHeadLocal isLast)
      ipos bitIdx)
    (r : Fin k) (s : Option Bool) :
    LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) τ (.var (propSymIs r s)) ↔ sym r = s := by
  have hsLt : optBoolIdx s < 3 := by cases s with | none => decide | some b => cases b <;> decide
  have h0 : propSymIs r s < 5 + 9 * k := by rw [propSymIs_eq]; have := r.isLt; omega
  rw [atmTrace_sat_base_iff atm eCore eAct1 deg c₁ c₂ w ρ hs (propSymIs r s) h0]
  simp only [coreLabelBase_cellEmit, propSymIs_eq]
  have hne4 : ¬ (5 + 9 * r.val + optBoolIdx s == 4) = true := by simp; omega
  have hge5 : 5 ≤ 5 + 9 * r.val + optBoolIdx s := by omega
  have hsub : 5 + 9 * r.val + optBoolIdx s - 5 = 9 * r.val + optBoolIdx s := by omega
  have hdiv : (9 * r.val + optBoolIdx s) / 9 = r.val := by omega
  have hmod : (9 * r.val + optBoolIdx s) % 9 = optBoolIdx s := by omega
  simp only [hne4, Bool.false_eq_true, ↓reduceIte, hge5, hsub, hdiv, hmod, r.isLt, ↓reduceDIte,
    hsLt, Fin.eta, beq_iff_eq]
  cases hsr : sym r with
  | none =>
    cases s with
    | none => simp [optBoolIdx_none]
    | some b => cases b <;> simp [optBoolIdx_none, optBoolIdx_some_false, optBoolIdx_some_true]
  | some a =>
    cases s with
    | none => cases a <;> simp [optBoolIdx_none, optBoolIdx_some_false, optBoolIdx_some_true]
    | some b => cases a <;> cases b <;> simp [optBoolIdx_some_false, optBoolIdx_some_true]

theorem atmTrace_sat_emit_headAt {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    {τ : ℕ} {q' : Option Q} {out' : OutTrack} {isInit : Bool}
    {hsf : Fin k → Option Bool} {wAct : Fin k → Option (Option Bool) × SignType}
    {seenHead' curHead : Fin k → Bool} {sym expSym : Fin k → Option Bool}
    {expHeadLocal : Fin k → Bool} {isLast : Bool}
    {ipos : Fin (w.length + 2)} {bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2)}
    (hs : ρ.states τ = atmStateOf atm eCore eAct1 deg c₁ c₂ w
      (.cellEmit q' out' isInit hsf wAct seenHead' curHead sym expSym expHeadLocal isLast)
      ipos bitIdx)
    (r : Fin k) :
    LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) τ (.var (propHeadAt r)) ↔
      curHead r = true := by
  have h0 : propHeadAt r < 5 + 9 * k := by rw [propHeadAt_eq]; have := r.isLt; omega
  rw [atmTrace_sat_base_iff atm eCore eAct1 deg c₁ c₂ w ρ hs (propHeadAt r) h0]
  simp only [coreLabelBase_cellEmit, propHeadAt_eq]
  have hne4 : ¬ (5 + 9 * r.val + 3 == 4) = true := by simp; omega
  have hge5 : 5 ≤ 5 + 9 * r.val + 3 := by omega
  have hsub : 5 + 9 * r.val + 3 - 5 = 9 * r.val + 3 := by omega
  have hdiv : (9 * r.val + 3) / 9 = r.val := by omega
  have hmod : (9 * r.val + 3) % 9 = 3 := by omega
  simp [hne4, hge5, hsub, hdiv, hmod, r.isLt]

theorem atmTrace_sat_emit_expSymIs {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    {τ : ℕ} {q' : Option Q} {out' : OutTrack} {isInit : Bool}
    {hsf : Fin k → Option Bool} {wAct : Fin k → Option (Option Bool) × SignType}
    {seenHead' curHead : Fin k → Bool} {sym expSym : Fin k → Option Bool}
    {expHeadLocal : Fin k → Bool} {isLast : Bool}
    {ipos : Fin (w.length + 2)} {bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2)}
    (hs : ρ.states τ = atmStateOf atm eCore eAct1 deg c₁ c₂ w
      (.cellEmit q' out' isInit hsf wAct seenHead' curHead sym expSym expHeadLocal isLast)
      ipos bitIdx)
    (r : Fin k) (s : Option Bool) :
    LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) τ (.var (propExpSymIs r s)) ↔
      expSym r = s := by
  have hsLt : optBoolIdx s < 3 := by cases s with | none => decide | some b => cases b <;> decide
  have h0 : propExpSymIs r s < 5 + 9 * k := by rw [propExpSymIs_eq]; have := r.isLt; omega
  rw [atmTrace_sat_base_iff atm eCore eAct1 deg c₁ c₂ w ρ hs (propExpSymIs r s) h0]
  simp only [coreLabelBase_cellEmit, propExpSymIs_eq]
  have hne4 : ¬ (5 + 9 * r.val + 4 + optBoolIdx s == 4) = true := by simp; omega
  have hge5 : 5 ≤ 5 + 9 * r.val + 4 + optBoolIdx s := by omega
  have hsub : 5 + 9 * r.val + 4 + optBoolIdx s - 5 = 9 * r.val + (4 + optBoolIdx s) := by omega
  have hdiv : (9 * r.val + (4 + optBoolIdx s)) / 9 = r.val := by omega
  have hmod : (9 * r.val + (4 + optBoolIdx s)) % 9 = 4 + optBoolIdx s := by omega
  have hnotlt3 : ¬ 4 + optBoolIdx s < 3 := by omega
  have hne3 : ¬ (4 + optBoolIdx s == 3) = true := by simp; omega
  have hlt7 : 4 + optBoolIdx s < 7 := by omega
  have hsub4 : 4 + optBoolIdx s - 4 = optBoolIdx s := by omega
  simp only [hne4, Bool.false_eq_true, ↓reduceIte, hge5, hsub, hdiv, hmod, r.isLt, ↓reduceDIte,
    hnotlt3, hne3, hlt7, hsub4, Fin.eta, beq_iff_eq]
  cases hsr : expSym r with
  | none =>
    cases s with
    | none => simp [optBoolIdx_none]
    | some b => cases b <;> simp [optBoolIdx_none, optBoolIdx_some_false, optBoolIdx_some_true]
  | some a =>
    cases s with
    | none => cases a <;> simp [optBoolIdx_none, optBoolIdx_some_false, optBoolIdx_some_true]
    | some b => cases a <;> cases b <;> simp [optBoolIdx_some_false, optBoolIdx_some_true]

theorem atmTrace_sat_emit_expHeadLocal {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    {τ : ℕ} {q' : Option Q} {out' : OutTrack} {isInit : Bool}
    {hsf : Fin k → Option Bool} {wAct : Fin k → Option (Option Bool) × SignType}
    {seenHead' curHead : Fin k → Bool} {sym expSym : Fin k → Option Bool}
    {expHeadLocal : Fin k → Bool} {isLast : Bool}
    {ipos : Fin (w.length + 2)} {bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2)}
    (hs : ρ.states τ = atmStateOf atm eCore eAct1 deg c₁ c₂ w
      (.cellEmit q' out' isInit hsf wAct seenHead' curHead sym expSym expHeadLocal isLast)
      ipos bitIdx)
    (r : Fin k) :
    LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) τ (.var (propExpHeadLocal r)) ↔
      expHeadLocal r = true := by
  have h0 : propExpHeadLocal r < 5 + 9 * k := by rw [propExpHeadLocal_eq]; have := r.isLt; omega
  rw [atmTrace_sat_base_iff atm eCore eAct1 deg c₁ c₂ w ρ hs (propExpHeadLocal r) h0]
  simp only [coreLabelBase_cellEmit, propExpHeadLocal_eq]
  have hne4 : ¬ (5 + 9 * r.val + 7 == 4) = true := by simp
  have hge5 : 5 ≤ 5 + 9 * r.val + 7 := by omega
  have hsub : 5 + 9 * r.val + 7 - 5 = 9 * r.val + 7 := by omega
  have hdiv : (9 * r.val + 7) / 9 = r.val := by omega
  have hmod : (9 * r.val + 7) % 9 = 7 := by omega
  simp [hne4, hge5, hsub, hdiv, hmod, r.isLt]

theorem atmTrace_sat_emit_dirIsNeg {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    {τ : ℕ} {q' : Option Q} {out' : OutTrack} {isInit : Bool}
    {hsf : Fin k → Option Bool} {wAct : Fin k → Option (Option Bool) × SignType}
    {seenHead' curHead : Fin k → Bool} {sym expSym : Fin k → Option Bool}
    {expHeadLocal : Fin k → Bool} {isLast : Bool}
    {ipos : Fin (w.length + 2)} {bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2)}
    (hs : ρ.states τ = atmStateOf atm eCore eAct1 deg c₁ c₂ w
      (.cellEmit q' out' isInit hsf wAct seenHead' curHead sym expSym expHeadLocal isLast)
      ipos bitIdx)
    (r : Fin k) :
    LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) τ (.var (propDirIsNeg r)) ↔
      (wAct r).2 = .neg := by
  have h0 : propDirIsNeg r < 5 + 9 * k := by rw [propDirIsNeg_eq]; have := r.isLt; omega
  rw [atmTrace_sat_base_iff atm eCore eAct1 deg c₁ c₂ w ρ hs (propDirIsNeg r) h0]
  simp only [coreLabelBase_cellEmit, propDirIsNeg_eq]
  have hne4 : ¬ (5 + 9 * r.val + 8 == 4) = true := by simp
  have hge5 : 5 ≤ 5 + 9 * r.val + 8 := by omega
  have hsub : 5 + 9 * r.val + 8 - 5 = 9 * r.val + 8 := by omega
  have hdiv : (9 * r.val + 8) / 9 = r.val := by omega
  have hmod : (9 * r.val + 8) % 9 = 8 := by omega
  simp [hne4, hge5, hsub, hdiv, hmod, r.isLt]

theorem atmTrace_sat_auditBit_iff {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    {τ : ℕ} {c : CoreState k Q} {ipos : Fin (w.length + 2)}
    {bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2)}
    (hs : ρ.states τ = atmStateOf atm eCore eAct1 deg c₁ c₂ w c ipos bitIdx)
    {j : ℕ} (hj : j < atmAddrBits deg c₁ c₂ w.length) :
    LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) τ (.var (propAuditBit k j)) ↔
      c = .audit true ∧ bitIdx.val = j + 1 := by
  have hp : propAuditBit k j < 5 + 9 * k + atmAddrBits deg c₁ c₂ w.length := by
    rw [propAuditBit_eq]; omega
  have hnot0 : ¬ propAuditBit k j < 5 + 9 * k := by rw [propAuditBit_eq]; omega
  have h := atmRun_sat_var_iff atm eCore eAct1 deg c₁ c₂ w ρ τ c ipos bitIdx hs
    (propAuditBit k j) hp
  dsimp only at h
  simp only [hnot0, ↓reduceDIte] at h
  change LTL.Sat (fun τ =>
    (fun q : ℕ =>
      (⟨q % ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).propsMinusOne + 1),
        Nat.mod_lt q (Nat.succ_pos _)⟩ :
        Fin ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).propsMinusOne + 1))) ⁻¹' ρ.trace τ)
    τ (.var (propAuditBit k j)) ↔ _
  rw [h]
  simp only [propAuditBit_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    coreIsAuditTrue_eq_true_iff]
  constructor
  · rintro ⟨⟨hc, h1, h2⟩, h3⟩; exact ⟨hc, by omega⟩
  · rintro ⟨hc, h1⟩; exact ⟨⟨hc, by omega, by omega⟩, by omega⟩

/-- If `ρ` never visits `.audit true` before `τ_audit` and enters `(.audit false, ipos, 0)` at
`τ_audit`, then at every time `τ ≤ τ_audit`, `F (audit_bit j)` holds iff Environment played `true`
at step `τ_audit + j`. -/
theorem atmTrace_sat_auditBit_eventually_iff {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    {τ_audit : ℕ} {ipos : Fin (w.length + 2)}
    (haud : ρ.states τ_audit = atmStateOf atm eCore eAct1 deg c₁ c₂ w (.audit false) ipos
      ⟨0, by omega⟩)
    (hbefore : ∀ u < τ_audit, ∀ (j : ℕ), j < atmAddrBits deg c₁ c₂ w.length →
      ¬ LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) u (.var (propAuditBit k j)))
    {τ j : ℕ} (hτ : τ ≤ τ_audit) (hj : j < atmAddrBits deg c₁ c₂ w.length) :
    LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) τ
        (LTL.eventually (.var (propAuditBit k j))) ↔
      decodeEnvAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τ_audit + j)) = true := by
  have ⟨hphase, hacc⟩ := atmRun_audit_phase atm eCore eAct1 deg c₁ c₂ w ρ τ_audit ipos haud
  rw [LTL.sat_eventually_iff]
  constructor
  · rintro ⟨t', ht', hd⟩
    by_cases hlt : t' < τ_audit
    · exact absurd hd (hbefore t' hlt j hj)
    · by_cases hle : t' ≤ τ_audit + atmAddrBits deg c₁ c₂ w.length
      · set r := t' - τ_audit
        have hrle : r ≤ atmAddrBits deg c₁ c₂ w.length := by omega
        have heq : t' = τ_audit + r := by omega
        rw [heq] at hd
        have hst := hphase r hrle
        rw [atmTrace_sat_auditBit_iff atm eCore eAct1 deg c₁ c₂ w ρ hst hj] at hd
        rcases hd with ⟨hc, hbit⟩
        change r = j + 1 at hbit
        have hrpos : r ≠ 0 := by omega
        simp only [hrpos, ↓reduceIte, CoreState.audit.injEq] at hc
        have hrj : r - 1 = j := by omega
        rw [hrj] at hc
        exact hc
      · set d' := t' - (τ_audit + atmAddrBits deg c₁ c₂ w.length + 1)
        have heq : t' = τ_audit + atmAddrBits deg c₁ c₂ w.length + 1 + d' := by omega
        rw [heq] at hd
        have hst := hacc d'
        rw [atmTrace_sat_auditBit_iff atm eCore eAct1 deg c₁ c₂ w ρ hst hj] at hd
        exact absurd hd.1 (fun h => by cases h)
  · intro he
    refine ⟨τ_audit + j + 1, by omega, ?_⟩
    have hst := hphase (j + 1) (by omega)
    rw [show τ_audit + j + 1 = τ_audit + (j + 1) by omega,
      atmTrace_sat_auditBit_iff atm eCore eAct1 deg c₁ c₂ w ρ hst hj]
    simp [he]

end

end Papers.arxiv_2307_05076
