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

public import Papers.arxiv_2307_05076.SynthToNE
public import Papers.arxiv_2307_05076.TwoExpTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating Exponential-Space Turing Machine to 2-Player LTL Synthesis Reduction

Constructs a polynomial-time computable 2-player finite-state LTL synthesis game
`atmToTwoPlayerGame` simulating a fixed `AEXPSPACE` alternating multi-tape Turing machine
`atm : MultiTapeATM k Bool Q` via the Pnueli–Rosner post-mortem address-audit protocol:

1. **Phase 1 (Simulation)**: System streams each configuration `C_t` cell-by-cell over `2^m`
   work-tape addresses (`addr = 0, …, 2^m - 1`), preceded by `chooseHeads` (declaring head
   symbols) and `chooseMove` (existential player or universal Environment picking `b ∈ Bool`).
   A 1-bit `carry` counter in the arena together with an `O(m^2)` LTL formula enforces consecutive
   addresses `0, 1, …, 2^m - 1`, while local arena checks enforce boundary non-occupancy,
   single-head uniqueness, initial blank tape with centered heads at `2^(m-1)`, and output
   tracking (`[]`, `[true]`, or ruined).
2. **Phase 2 (Post-Mortem Audit)**: Once the ATM halts with output `[true]`, Environment emits
   the `m` bits of a secret target address `addr* : Fin (2^m)` (`audit_bit_0, …, audit_bit_{m-1}`)
   and enters absorbing `accepted`. Because Environment sends no hint of `addr*` during Phase 1,
   the `O(k * m^2)` LTL formula `MemConsistent` simultaneously audits every address `addr*`.

## Main definitions

* `Papers.arxiv_2307_05076.OutTrack`: 3-state tracker for exact output equality `output = [true]`.
* `Papers.arxiv_2307_05076.CoreState`: input-independent finite control core of the reduction.
* `Papers.arxiv_2307_05076.atmWinFormula`: `O(k * m^2)` LTL winning specification.
* `Papers.arxiv_2307_05076.atmToTwoPlayerGame`: concrete `TwoPlayerGame` built from `(atm, w)`.

## Main results

* `Papers.arxiv_2307_05076.stepCoins_workTapePos_natAbs_lt`,
  `Papers.arxiv_2307_05076.stepCoins_workTapes_eq_none`: space-window bounds for `RunsInSpace`.
* `Papers.arxiv_2307_05076.atmToTwoPlayerGame_trans_eq`,
  `Papers.arxiv_2307_05076.atmToTwoPlayerGame_label_eq`: exact transition and labelling
  equations for `atmToTwoPlayerGame`.
-/

namespace Papers.arxiv_2307_05076

open Cslib.Complexity Turing Turing.MultiTapeTM

public section

/-! ### Space-Window Bounds for `MultiTapeATM` -/

private theorem step_workTapePos_abs_sub_le {k : ℕ} {Q : Type}
    (atm : MultiTapeATM k Bool Q) {w : List Bool} {c₁ c₂ : Cfg k Bool Q w}
    (hstep : atm.toPTM.toNTM.Step c₁ c₂) (r : Fin k) :
    |c₂.workTapePos r - c₁.workTapePos r| ≤ 1 := by
  obtain ⟨b, rfl⟩ := (atm.toPTM.step_toNTM_iff).mp hstep
  change |(atm.next b c₁).workTapePos r - c₁.workTapePos r| ≤ 1
  rcases hs : c₁.state with _ | q
  · rw [atm.next_of_halted hs]
    simp
  · rw [atm.next_of_state hs]
    exact workTapePos_apply_le _ c₁ r

private theorem mem_visitedByTapeHead_of_between {k : ℕ} {Q : Type}
    (atm : MultiTapeATM k Bool Q) {w : List Bool}
    (p : atm.toPTM.toNTM.RunPath w) (r : Fin k) (u : ℤ)
    (hlo : min (p.head.workTapePos r) (p.last.workTapePos r) ≤ u)
    (hhi : u ≤ max (p.head.workTapePos r) (p.last.workTapePos r)) :
    u ∈ p.visitedByTapeHead r := by
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    have hu : u = c.workTapePos r := by
      simp only [RelSeries.head_singleton, RelSeries.last_singleton, min_self, max_self] at hlo hhi
      omega
    subst hu
    exact Finset.mem_image.mpr ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _, rfl⟩
  | snoc p c hc ih =>
    simp only [RelSeries.head_snoc, RelSeries.last_snoc] at hlo hhi
    by_cases huc : u = c.workTapePos r
    · subst huc
      refine Finset.mem_image.mpr ⟨Fin.last (p.length + 1), Finset.mem_univ _, ?_⟩
      change (p.snoc c hc).last.workTapePos r = c.workTapePos r
      rw [RelSeries.last_snoc]
    · have hdiff := step_workTapePos_abs_sub_le atm hc r
      rw [abs_le] at hdiff
      have hlo' : min (p.head.workTapePos r) (p.last.workTapePos r) ≤ u := by omega
      have hhi' : u ≤ max (p.head.workTapePos r) (p.last.workTapePos r) := by omega
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (ih hlo' hhi')
      refine Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, ?_⟩
      exact (congrArg (fun cfg => cfg.workTapePos r) (RelSeries.snoc_castSucc p c hc j)).trans hj

/-- Under `RunsInSpace w S`, every reachable configuration has every work head strictly inside
`(-S, S)`. -/
theorem stepCoins_workTapePos_natAbs_lt {k : ℕ} {Q : Type}
    (atm : MultiTapeATM k Bool Q) {w : List Bool} {S : ℕ}
    (hS : atm.toPTM.toNTM.RunsInSpace w S) (coins : List Bool) (r : Fin k) :
    ((atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)).workTapePos r).natAbs < S := by
  obtain ⟨p, hhead, _, hlast⟩ :=
    (atm.toPTM.exists_runPath_toNTM_iff (c := atm.toPTM.toNTM.initCfg w)).mpr
      ⟨coins, rfl, rfl⟩
  set c := atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)
  set z := c.workTapePos r
  have hz_head : p.head.workTapePos r = 0 := by
    rw [hhead]; rfl
  have hz_last : p.last.workTapePos r = z := by
    rw [hlast]
  have hsub : Finset.Icc (min 0 z) (max 0 z) ⊆ p.visitedByTapeHead r := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    exact mem_visitedByTapeHead_of_between atm p r u (by rw [hz_head, hz_last]; exact hu.1)
      (by rw [hz_head, hz_last]; exact hu.2)
  have hcard_icc : (Finset.Icc (min (0 : ℤ) z) (max 0 z)).card = z.natAbs + 1 := by
    rw [Int.card_Icc]
    omega
  have hle_space : (p.visitedByTapeHead r).card ≤ p.space := by
    unfold MultiTapeNTM.RunPath.space MultiTapeNTM.RunPath.spaceUsedByTape
    exact Finset.single_le_sum (f := fun i => (p.visitedByTapeHead i).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  have hspace : p.space ≤ S := hS ⟨p, hhead⟩
  have hcard_le : z.natAbs + 1 ≤ S :=
    (hcard_icc ▸ Finset.card_le_card hsub).trans (hle_space.trans hspace)
  omega

/-- Under `RunsInSpace w S`, every work-tape cell at distance `≥ S` from `0` remains blank. -/
theorem stepCoins_workTapes_eq_none {k : ℕ} {Q : Type}
    (atm : MultiTapeATM k Bool Q) {w : List Bool} {S : ℕ}
    (hS : atm.toPTM.toNTM.RunsInSpace w S) (coins : List Bool) (r : Fin k) (z : ℤ)
    (hz : S ≤ z.natAbs) :
    (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)).workTapes r z = none := by
  induction coins using List.reverseRecOn with
  | nil => rfl
  | append_singleton pref b ih =>
    rw [MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons, MultiTapePTM.stepCoins_nil]
    set c := atm.toPTM.stepCoins pref (atm.toPTM.toNTM.initCfg w)
    change (atm.next b c).workTapes r z = none
    rcases hs : c.state with _ | q
    · rw [atm.next_of_halted hs]
      exact ih
    · rw [atm.next_of_state hs, Action.apply_workTapes_eq_ite]
      have hpos : (c.workTapePos r).natAbs < S := stepCoins_workTapePos_natAbs_lt atm hS pref r
      have hne : z ≠ c.workTapePos r := by intro h; rw [h] at hz; omega
      rw [ite_eq_right (fun h => absurd h hne)]
      exact ih

/-- Concrete window exponent `m = (n + 1)^deg + c₁ + c₂ + 4` guaranteeing `S + 1 < 2^(m - 1)`. -/
@[expose] def atmAddrBits (deg c₁ c₂ n : ℕ) : ℕ :=
  (n + 1) ^ deg + c₁ + c₂ + 4

theorem atmAddrBits_eq (deg c₁ c₂ n : ℕ) :
    atmAddrBits deg c₁ c₂ n = (n + 1) ^ deg + c₁ + c₂ + 4 := rfl

theorem atmAddrBits_ge_four (deg c₁ c₂ n : ℕ) : 4 ≤ atmAddrBits deg c₁ c₂ n := by
  unfold atmAddrBits; omega

theorem space_add_one_lt_half_window (deg c₁ c₂ n : ℕ) :
    c₁ * 2 ^ (n ^ deg) + c₂ + 1 < 2 ^ (atmAddrBits deg c₁ c₂ n - 1) := by
  unfold atmAddrBits
  set E := (n + 1) ^ deg
  have h1 : n ^ deg ≤ E := Nat.pow_le_pow_left (Nat.le_succ n) deg
  have h2 : 2 ^ (n ^ deg) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) h1
  have hc1 : c₁ ≤ 2 ^ c₁ := Nat.lt_two_pow_self.le
  have hc2 : c₂ + 1 ≤ 2 ^ (c₂ + 1) := Nat.lt_two_pow_self.le
  have hterm1 : c₁ * 2 ^ (n ^ deg) ≤ 2 ^ (E + c₁ + c₂ + 1) := by
    calc c₁ * 2 ^ (n ^ deg)
        ≤ 2 ^ c₁ * 2 ^ E := Nat.mul_le_mul hc1 h2
      _ = 2 ^ (c₁ + E) := by rw [← pow_add]
      _ ≤ 2 ^ (E + c₁ + c₂ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hterm2 : c₂ + 1 ≤ 2 ^ (E + c₁ + c₂ + 1) :=
    hc2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsum : c₁ * 2 ^ (n ^ deg) + c₂ + 1 ≤ 2 ^ (E + c₁ + c₂ + 2) := by
    calc c₁ * 2 ^ (n ^ deg) + c₂ + 1
        = c₁ * 2 ^ (n ^ deg) + (c₂ + 1) := by omega
      _ ≤ 2 ^ (E + c₁ + c₂ + 1) + 2 ^ (E + c₁ + c₂ + 1) := Nat.add_le_add hterm1 hterm2
      _ = 2 ^ (E + c₁ + c₂ + 2) := by rw [← two_mul, ← pow_succ']
  have hstrict : 2 ^ (E + c₁ + c₂ + 2) < 2 ^ (E + c₁ + c₂ + 3) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have heq : E + c₁ + c₂ + 4 - 1 = E + c₁ + c₂ + 3 := by omega
  rw [heq]
  exact hsum.trans_lt hstrict

/-! ### Output Tracker and Input-Independent Finite Core -/

/-- Exact 3-state tracker for whether an ATM's write-only output tape is `[]`, `[true]`, or
already incompatible with `[true]`. -/
inductive OutTrack : Type
  | empty
  | oneTrue
  | ruined
  deriving DecidableEq

instance : Fintype OutTrack where
  elems := {.empty, .oneTrue, .ruined}
  complete := fun x => by cases x <;> simp

namespace OutTrack

/-- Append an optional output bit to `OutTrack`. -/
@[expose] def push : OutTrack → Option Bool → OutTrack
  | o, none => o
  | .empty, some true => .oneTrue
  | _, some _ => .ruined

/-- Project a concrete output list to `OutTrack`. -/
@[expose] def ofList : List Bool → OutTrack
  | [] => .empty
  | [true] => .oneTrue
  | _ => .ruined

theorem ofList_append_option (l : List Bool) (opt : Option Bool) :
    ofList (l ++ opt.toList) = (ofList l).push opt := by
  cases opt with
  | none => simp [push]
  | some b =>
    cases l with
    | nil => cases b <;> rfl
    | cons x xs =>
      cases x <;> cases xs <;> cases b <;> rfl

theorem ofList_eq_oneTrue_iff (l : List Bool) : ofList l = .oneTrue ↔ l = [true] := by
  cases l with
  | nil => simp [ofList]
  | cons x xs =>
    cases x <;> cases xs <;> simp [ofList]

end OutTrack

/-- Constant-size System action type: a bit (for moves and address streaming) plus a cell payload
`(symbol, hasHead)` for every work tape `r : Fin k`. -/
abbrev SysAct (k : ℕ) : Type := Bool × (Fin k → Option Bool × Bool)

/-- Finite control-state core of the post-mortem audit arena, independent of input length `n` and
address bit-width `m`. -/
inductive CoreState (k : ℕ) (Q : Type) : Type
  | reject
  | accepted
  | chooseHeads (q : Q) (out : OutTrack) (isInit : Bool)
  | chooseMove (q : Q) (out : OutTrack) (isInit : Bool) (hs : Fin k → Option Bool)
  | cellBit (q' : Option Q) (out' : OutTrack) (isInit : Bool)
      (hs : Fin k → Option Bool) (wAct : Fin k → Option (Option Bool) × SignType)
      (seenHead prevHead : Fin k → Bool)
      (firstCell carry allZero allOnes isCenter lastBit lastExpBit : Bool)
  | cellEmit (q' : Option Q) (out' : OutTrack) (isInit : Bool)
      (hs : Fin k → Option Bool) (wAct : Fin k → Option (Option Bool) × SignType)
      (seenHead' curHead : Fin k → Bool)
      (sym expSym : Fin k → Option Bool) (expHeadLocal : Fin k → Bool) (isLast : Bool)
  | audit (lastBit : Bool)
  deriving DecidableEq

/-- Explicit equivalence `SignType ≃ Fin 3` for finite-type enumeration. -/
def signTypeEquivFin3 : SignType ≃ Fin 3 where
  toFun
    | .neg => ⟨0, by decide⟩
    | .zero => ⟨1, by decide⟩
    | .pos => ⟨2, by decide⟩
  invFun
    | ⟨0, _⟩ => .neg
    | ⟨1, _⟩ => .zero
    | ⟨2, _⟩ => .pos
  left_inv := fun s => by cases s <;> rfl
  right_inv := fun i => by
    rcases i with ⟨_ | _ | _ | _, _⟩ <;> [rfl; rfl; rfl; omega]

/-- Explicit finite-sum equivalence witnessing `Fintype (CoreState k Q)`. -/
def coreStateEquivSum (k : ℕ) (Q : Type) :
    CoreState k Q ≃
      Bool ⊕
      (Q × OutTrack × Bool) ⊕
      (Q × OutTrack × Bool × (Fin k → Option Bool)) ⊕
      (Option Q × OutTrack × Bool × (Fin k → Option Bool) ×
        (Fin k → Option (Option Bool) × Fin 3) × (Fin k → Bool) × (Fin k → Bool) ×
        Bool × Bool × Bool × Bool × Bool × Bool × Bool) ⊕
      (Option Q × OutTrack × Bool × (Fin k → Option Bool) ×
        (Fin k → Option (Option Bool) × Fin 3) × (Fin k → Bool) × (Fin k → Bool) ×
        (Fin k → Option Bool) × (Fin k → Option Bool) × (Fin k → Bool) × Bool) ⊕
      Bool where
  toFun
    | .reject => .inl false
    | .accepted => .inl true
    | .chooseHeads q o i => .inr (.inl (q, o, i))
    | .chooseMove q o i hs => .inr (.inr (.inl (q, o, i, hs)))
    | .cellBit q' o' i hs w s p fc ca az ao ic lb le =>
      .inr (.inr (.inr (.inl (q', o', i, hs,
        fun r => ((w r).1, signTypeEquivFin3 (w r).2),
        s, p, fc, ca, az, ao, ic, lb, le))))
    | .cellEmit q' o' i hs w s ch sym es eh il =>
      .inr (.inr (.inr (.inr (.inl (q', o', i, hs,
        fun r => ((w r).1, signTypeEquivFin3 (w r).2),
        s, ch, sym, es, eh, il)))))
    | .audit lb => .inr (.inr (.inr (.inr (.inr lb))))
  invFun
    | .inl false => .reject
    | .inl true => .accepted
    | .inr (.inl (q, o, i)) => .chooseHeads q o i
    | .inr (.inr (.inl (q, o, i, hs))) => .chooseMove q o i hs
    | .inr (.inr (.inr (.inl (q', o', i, hs, w, s, p, fc, ca, az, ao, ic, lb, le)))) =>
      .cellBit q' o' i hs (fun r => ((w r).1, signTypeEquivFin3.symm (w r).2))
        s p fc ca az ao ic lb le
    | .inr (.inr (.inr (.inr (.inl (q', o', i, hs, w, s, ch, sym, es, eh, il))))) =>
      .cellEmit q' o' i hs (fun r => ((w r).1, signTypeEquivFin3.symm (w r).2))
        s ch sym es eh il
    | .inr (.inr (.inr (.inr (.inr lb)))) => .audit lb
  left_inv := fun x => by
    cases x with
    | cellBit _ _ _ _ w _ _ _ _ _ _ _ _ _ => simp
    | cellEmit _ _ _ _ w _ _ _ _ _ _ => simp
    | _ => rfl
  right_inv := fun x => by
    rcases x with b | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ |
      ⟨_, _, _, _, w, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, w, _, _, _, _, _, _⟩ | _
    · cases b <;> rfl
    · rfl
    · rfl
    · simp
    · simp
    · rfl

instance instFintypeCoreState {k : ℕ} {Q : Type} [Fintype Q] : Fintype (CoreState k Q) := by
  have : Fintype (Fin k → Option Bool) := inferInstance
  have : Fintype (Fin k → Option (Option Bool) × Fin 3) := inferInstance
  have : Fintype (Fin k → Bool) := inferInstance
  have : Fintype (Bool × Bool × Bool × Bool × Bool × Bool × Bool) := inferInstance
  have : Fintype (Q × OutTrack × Bool) := inferInstance
  have : Fintype (Q × OutTrack × Bool × (Fin k → Option Bool)) := inferInstance
  have : Fintype (Option Q × OutTrack × Bool × (Fin k → Option Bool) ×
      (Fin k → Option (Option Bool) × Fin 3) × (Fin k → Bool) × (Fin k → Bool) ×
      Bool × Bool × Bool × Bool × Bool × Bool × Bool) := inferInstance
  have : Fintype (Option Q × OutTrack × Bool × (Fin k → Option Bool) ×
      (Fin k → Option (Option Bool) × Fin 3) × (Fin k → Bool) × (Fin k → Bool) ×
      (Fin k → Option Bool) × (Fin k → Option Bool) × (Fin k → Bool) × Bool) := inferInstance
  exact Fintype.ofEquiv _ (coreStateEquivSum k Q).symm

instance instNonemptyCoreState {k : ℕ} {Q : Type} : Nonempty (CoreState k Q) := ⟨.reject⟩

/-! ### Core Transition and Labelling Functions -/

/-- Decode `Fin 3` to `Option Bool` (`0 ↦ none`, `1 ↦ some false`, `2 ↦ some true`). -/
@[expose] def optBoolOfFin3 : Fin 3 → Option Bool
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => some false
  | ⟨2, _⟩ => some true

/-- Encode `Option Bool` as `0 | 1 | 2`. -/
@[expose] def optBoolIdx : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

theorem optBoolIdx_none : optBoolIdx none = 0 := rfl
theorem optBoolIdx_some_false : optBoolIdx (some false) = 1 := rfl
theorem optBoolIdx_some_true : optBoolIdx (some true) = 2 := rfl

/-- Encode `SignType` as `0` (`-1`), `1` (`0`), `2` (`+1`). -/
@[expose] def signTypeCode : SignType → ℕ
  | .neg => 0
  | .zero => 1
  | .pos => 2

theorem signTypeCode_neg : signTypeCode .neg = 0 := rfl
theorem signTypeCode_zero : signTypeCode .zero = 1 := rfl
theorem signTypeCode_pos : signTypeCode .pos = 2 := rfl

/-- Pure finite-domain transition of `CoreState k Q`, returning
`(nextCore, iposDeltaCode, bitOpCode)` where `iposDeltaCode ∈ {0, 1, 2}` encodes `SignType` and
`bitOpCode = 0` resets `bitIdx := 0` while `bitOpCode = 1` increments `bitIdx := bitIdx + 1`. -/
@[expose] def coreStep {k : ℕ} {Q : Type}
    (atm : MultiTapeATM k Bool Q) (c : CoreState k Q) (a0 : SysAct k) (a1 : Bool)
    (inSym : Option Bool) (isBitMMinus1 isBitM : Bool) : CoreState k Q × ℕ × ℕ :=
  match c with
  | .reject => (.reject, 1, 0)
  | .accepted => (.accepted, 1, 0)
  | .chooseHeads q out isInit =>
    let hs : Fin k → Option Bool := fun r => (a0.2 r).1
    if isInit && decide (∃ r, hs r ≠ none) then (.reject, 1, 0)
    else (.chooseMove q out isInit hs, 1, 0)
  | .chooseMove q out isInit hs =>
    let b : Bool := if atm.universal q then a1 else a0.1
    let act := atm.action q inSym hs b
    (.cellBit act.state (out.push act.output) isInit hs act.workTapes
      (fun _ => false) (fun _ => false) true true true true true false false,
      signTypeCode act.inputTape, 0)
  | .cellBit q' out' isInit hs wAct seenHead prevHead
      firstCell carry allZero allOnes isCenter _ _ =>
    if !isBitM then
      let b := a0.1
      (.cellBit q' out' isInit hs wAct seenHead prevHead
        firstCell (carry && b) (allZero && !b) (allOnes && b)
        (isCenter && (b == isBitMMinus1)) b (b ^^ carry), 1, 1)
    else
      let sym : Fin k → Option Bool := fun r => (a0.2 r).1
      let curHead : Fin k → Bool := fun r => (a0.2 r).2
      let okFirst : Bool := !firstCell || allZero
      let okInit : Bool := !isInit || decide (∀ r, sym r = none ∧ curHead r = isCenter)
      let okHeads : Bool :=
        decide (∀ r, curHead r = true →
          !(allZero || allOnes) = true ∧ seenHead r = false ∧ sym r = hs r)
      if okFirst && okInit && okHeads then
        let seenHead' : Fin k → Bool := fun r => seenHead r || curHead r
        let expSym : Fin k → Option Bool := fun r =>
          if curHead r then (wAct r).1.getD (sym r) else sym r
        let expHeadLocal : Fin k → Bool := fun r =>
          match (wAct r).2 with
          | .pos => prevHead r
          | .zero => curHead r
          | .neg => false
        (.cellEmit q' out' isInit hs wAct seenHead' curHead sym expSym expHeadLocal allOnes, 1, 1)
      else
        (.reject, 1, 0)
  | .cellEmit q' out' isInit hs wAct seenHead' curHead _ _ _ isLast =>
    if !isLast then
      (.cellBit q' out' isInit hs wAct seenHead' curHead
        false true true true true false false, 1, 0)
    else if decide (∀ r, seenHead' r = true) then
      match q' with
      | some qnext => (.chooseHeads qnext out' false, 1, 0)
      | none => if out' = .oneTrue then (.audit false, 1, 0) else (.reject, 1, 0)
    else
      (.reject, 1, 0)
  | .audit _ =>
    if !isBitM then (.audit a1, 1, 1)
    else (.accepted, 1, 0)

theorem coreStep_reject {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q) (a0 : SysAct k)
    (a1 : Bool) (inSym : Option Bool) (isBitMMinus1 isBitM : Bool) :
    coreStep atm .reject a0 a1 inSym isBitMMinus1 isBitM = (.reject, 1, 0) := rfl

theorem coreStep_accepted {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q) (a0 : SysAct k)
    (a1 : Bool) (inSym : Option Bool) (isBitMMinus1 isBitM : Bool) :
    coreStep atm .accepted a0 a1 inSym isBitMMinus1 isBitM = (.accepted, 1, 0) := rfl

theorem coreStep_chooseHeads {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q)
    (q : Q) (out : OutTrack) (isInit : Bool) (a0 : SysAct k) (a1 : Bool)
    (inSym : Option Bool) (isBitMMinus1 isBitM : Bool) :
    coreStep atm (.chooseHeads q out isInit) a0 a1 inSym isBitMMinus1 isBitM =
      let hs : Fin k → Option Bool := fun r => (a0.2 r).1
      if isInit && decide (∃ r, hs r ≠ none) then (.reject, 1, 0)
      else (.chooseMove q out isInit hs, 1, 0) := rfl

theorem coreStep_chooseMove {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q)
    (q : Q) (out : OutTrack) (isInit : Bool) (hs : Fin k → Option Bool) (a0 : SysAct k)
    (a1 : Bool) (inSym : Option Bool) (isBitMMinus1 isBitM : Bool) :
    coreStep atm (.chooseMove q out isInit hs) a0 a1 inSym isBitMMinus1 isBitM =
      let b : Bool := if atm.universal q then a1 else a0.1
      let act := atm.action q inSym hs b
      (.cellBit act.state (out.push act.output) isInit hs act.workTapes
        (fun _ => false) (fun _ => false) true true true true true false false,
        signTypeCode act.inputTape, 0) := rfl

theorem coreStep_cellBit {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q)
    (q' : Option Q) (out' : OutTrack) (isInit : Bool) (hs : Fin k → Option Bool)
    (wAct : Fin k → Option (Option Bool) × SignType) (seenHead prevHead : Fin k → Bool)
    (firstCell carry allZero allOnes isCenter lastBit lastExpBit : Bool) (a0 : SysAct k)
    (a1 : Bool) (inSym : Option Bool) (isBitMMinus1 isBitM : Bool) :
    coreStep atm (.cellBit q' out' isInit hs wAct seenHead prevHead
        firstCell carry allZero allOnes isCenter lastBit lastExpBit)
      a0 a1 inSym isBitMMinus1 isBitM =
      if !isBitM then
        let b := a0.1
        (.cellBit q' out' isInit hs wAct seenHead prevHead
          firstCell (carry && b) (allZero && !b) (allOnes && b)
          (isCenter && (b == isBitMMinus1)) b (b ^^ carry), 1, 1)
      else
        let sym : Fin k → Option Bool := fun r => (a0.2 r).1
        let curHead : Fin k → Bool := fun r => (a0.2 r).2
        let okFirst : Bool := !firstCell || allZero
        let okInit : Bool := !isInit || decide (∀ r, sym r = none ∧ curHead r = isCenter)
        let okHeads : Bool :=
          decide (∀ r, curHead r = true →
            !(allZero || allOnes) = true ∧ seenHead r = false ∧ sym r = hs r)
        if okFirst && okInit && okHeads then
          let seenHead' : Fin k → Bool := fun r => seenHead r || curHead r
          let expSym : Fin k → Option Bool := fun r =>
            if curHead r then (wAct r).1.getD (sym r) else sym r
          let expHeadLocal : Fin k → Bool := fun r =>
            match (wAct r).2 with
            | .pos => prevHead r
            | .zero => curHead r
            | .neg => false
          (.cellEmit q' out' isInit hs wAct seenHead' curHead sym expSym expHeadLocal allOnes, 1, 1)
        else
          (.reject, 1, 0) := rfl

theorem coreStep_cellEmit {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q)
    (q' : Option Q) (out' : OutTrack) (isInit : Bool) (hs : Fin k → Option Bool)
    (wAct : Fin k → Option (Option Bool) × SignType) (seenHead' curHead : Fin k → Bool)
    (sym expSym : Fin k → Option Bool) (expHeadLocal : Fin k → Bool) (isLast : Bool)
    (a0 : SysAct k) (a1 : Bool) (inSym : Option Bool) (isBitMMinus1 isBitM : Bool) :
    coreStep atm (.cellEmit q' out' isInit hs wAct seenHead' curHead
        sym expSym expHeadLocal isLast)
      a0 a1 inSym isBitMMinus1 isBitM =
      if !isLast then
        (.cellBit q' out' isInit hs wAct seenHead' curHead
          false true true true true false false, 1, 0)
      else if decide (∀ r, seenHead' r = true) then
        match q' with
        | some qnext => (.chooseHeads qnext out' false, 1, 0)
        | none => if out' = .oneTrue then (.audit false, 1, 0) else (.reject, 1, 0)
      else
        (.reject, 1, 0) := rfl

theorem coreStep_audit {k : ℕ} {Q : Type} (atm : MultiTapeATM k Bool Q) (lb : Bool)
    (a0 : SysAct k) (a1 : Bool) (inSym : Option Bool) (isBitMMinus1 isBitM : Bool) :
    coreStep atm (.audit lb) a0 a1 inSym isBitMMinus1 isBitM =
      if !isBitM then (.audit a1, 1, 1) else (.accepted, 1, 0) := rfl

/-! ### Proposition Indices and Core Labelling -/

/-- Index of proposition `accepted`. -/
@[expose] def propAccepted : ℕ := 0
/-- Index of proposition `cell_start`. -/
@[expose] def propCellStart : ℕ := 1
/-- Index of proposition `addr_bit`. -/
@[expose] def propAddrBit : ℕ := 2
/-- Index of proposition `exp_next_bit`. -/
@[expose] def propExpNextBit : ℕ := 3
/-- Index of proposition `is_last_cell`. -/
@[expose] def propIsLastCell : ℕ := 4
/-- Index of proposition `sym_is r s`. -/
@[expose] def propSymIs {k : ℕ} (r : Fin k) (s : Option Bool) : ℕ := 5 + 9 * r.val + optBoolIdx s
/-- Index of proposition `head_at r`. -/
@[expose] def propHeadAt {k : ℕ} (r : Fin k) : ℕ := 5 + 9 * r.val + 3
/-- Index of proposition `exp_sym_is r s`. -/
@[expose] def propExpSymIs {k : ℕ} (r : Fin k) (s : Option Bool) : ℕ :=
  5 + 9 * r.val + 4 + optBoolIdx s
/-- Index of proposition `exp_head_local r`. -/
@[expose] def propExpHeadLocal {k : ℕ} (r : Fin k) : ℕ := 5 + 9 * r.val + 7
/-- Index of proposition `dir_is_neg r`. -/
@[expose] def propDirIsNeg {k : ℕ} (r : Fin k) : ℕ := 5 + 9 * r.val + 8
/-- Index of proposition `audit_bit j`. -/
@[expose] def propAuditBit (k j : ℕ) : ℕ := 5 + 9 * k + j

theorem propAccepted_eq : propAccepted = 0 := rfl
theorem propCellStart_eq : propCellStart = 1 := rfl
theorem propAddrBit_eq : propAddrBit = 2 := rfl
theorem propExpNextBit_eq : propExpNextBit = 3 := rfl
theorem propIsLastCell_eq : propIsLastCell = 4 := rfl
theorem propSymIs_eq {k : ℕ} (r : Fin k) (s : Option Bool) :
    propSymIs r s = 5 + 9 * r.val + optBoolIdx s := rfl
theorem propHeadAt_eq {k : ℕ} (r : Fin k) : propHeadAt r = 5 + 9 * r.val + 3 := rfl
theorem propExpSymIs_eq {k : ℕ} (r : Fin k) (s : Option Bool) :
    propExpSymIs r s = 5 + 9 * r.val + 4 + optBoolIdx s := rfl
theorem propExpHeadLocal_eq {k : ℕ} (r : Fin k) : propExpHeadLocal r = 5 + 9 * r.val + 7 := rfl
theorem propDirIsNeg_eq {k : ℕ} (r : Fin k) : propDirIsNeg r = 5 + 9 * r.val + 8 := rfl
theorem propAuditBit_eq (k j : ℕ) : propAuditBit k j = 5 + 9 * k + j := rfl

/-- Pure finite-domain labelling for the first `5 + 9 * k` base propositions. -/
@[expose] def coreLabelBase {k : ℕ} {Q : Type} (c : CoreState k Q)
    (isBitZero isBitIn1ToM isBitM : Bool) (p : Fin (5 + 9 * k)) : Bool :=
  match c with
  | .accepted => p.val == 0
  | .cellBit _ _ _ _ _ _ _ _ _ _ allOnes _ lastBit lastExpBit =>
    if p.val == 1 then isBitZero
    else if p.val == 2 then isBitIn1ToM && lastBit
    else if p.val == 3 then isBitIn1ToM && lastExpBit
    else if p.val == 4 then isBitM && allOnes
    else false
  | .cellEmit _ _ _ _ wAct _ curHead sym expSym expHeadLocal isLast =>
    if p.val == 4 then isLast
    else if 5 ≤ p.val then
      let off := p.val - 5
      let rIdx := off / 9
      let rem := off % 9
      if hr : rIdx < k then
        let r : Fin k := ⟨rIdx, hr⟩
        if rem < 3 then optBoolIdx (sym r) == rem
        else if rem == 3 then curHead r
        else if rem < 7 then optBoolIdx (expSym r) == (rem - 4)
        else if rem == 7 then expHeadLocal r
        else (wAct r).2 == .neg
      else false
    else false
  | _ => false

theorem coreLabelBase_reject {k : ℕ} {Q : Type} (b0 b1 bm : Bool) (p : Fin (5 + 9 * k)) :
    coreLabelBase (.reject : CoreState k Q) b0 b1 bm p = false := rfl

theorem coreLabelBase_accepted {k : ℕ} {Q : Type} (b0 b1 bm : Bool) (p : Fin (5 + 9 * k)) :
    coreLabelBase (.accepted : CoreState k Q) b0 b1 bm p = (p.val == 0) := rfl

theorem coreLabelBase_chooseHeads {k : ℕ} {Q : Type} (q : Q) (out : OutTrack) (isInit : Bool)
    (b0 b1 bm : Bool) (p : Fin (5 + 9 * k)) :
    coreLabelBase (.chooseHeads q out isInit) b0 b1 bm p = false := rfl

theorem coreLabelBase_chooseMove {k : ℕ} {Q : Type} (q : Q) (out : OutTrack) (isInit : Bool)
    (hs : Fin k → Option Bool) (b0 b1 bm : Bool) (p : Fin (5 + 9 * k)) :
    coreLabelBase (.chooseMove q out isInit hs) b0 b1 bm p = false := rfl

theorem coreLabelBase_cellBit {k : ℕ} {Q : Type} (q' : Option Q) (out' : OutTrack)
    (isInit : Bool) (hs : Fin k → Option Bool) (wAct : Fin k → Option (Option Bool) × SignType)
    (seenHead prevHead : Fin k → Bool)
    (firstCell carry allZero allOnes isCenter lastBit lastExpBit b0 b1 bm : Bool)
    (p : Fin (5 + 9 * k)) :
    coreLabelBase (.cellBit q' out' isInit hs wAct seenHead prevHead
        firstCell carry allZero allOnes isCenter lastBit lastExpBit) b0 b1 bm p =
      if p.val == 1 then b0
      else if p.val == 2 then b1 && lastBit
      else if p.val == 3 then b1 && lastExpBit
      else if p.val == 4 then bm && allOnes
      else false := rfl

theorem coreLabelBase_cellEmit {k : ℕ} {Q : Type} (q' : Option Q) (out' : OutTrack)
    (isInit : Bool) (hs : Fin k → Option Bool) (wAct : Fin k → Option (Option Bool) × SignType)
    (seenHead' curHead : Fin k → Bool) (sym expSym : Fin k → Option Bool)
    (expHeadLocal : Fin k → Bool) (isLast b0 b1 bm : Bool) (p : Fin (5 + 9 * k)) :
    coreLabelBase (.cellEmit q' out' isInit hs wAct seenHead' curHead
        sym expSym expHeadLocal isLast) b0 b1 bm p =
      if p.val == 4 then isLast
      else if 5 ≤ p.val then
        let off := p.val - 5
        let rIdx := off / 9
        let rem := off % 9
        if hr : rIdx < k then
          let r : Fin k := ⟨rIdx, hr⟩
          if rem < 3 then optBoolIdx (sym r) == rem
          else if rem == 3 then curHead r
          else if rem < 7 then optBoolIdx (expSym r) == (rem - 4)
          else if rem == 7 then expHeadLocal r
          else (wAct r).2 == .neg
        else false
      else false := rfl

theorem coreLabelBase_audit {k : ℕ} {Q : Type} (lb b0 b1 bm : Bool) (p : Fin (5 + 9 * k)) :
    coreLabelBase (.audit lb : CoreState k Q) b0 b1 bm p = false := rfl

/-- Whether `c` is `.audit true` (emitting `audit_bit (bitIdx - 1)` when `1 ≤ bitIdx ≤ m`). -/
@[expose] def coreIsAuditTrue {k : ℕ} {Q : Type} : CoreState k Q → Bool
  | .audit true => true
  | _ => false

theorem coreIsAuditTrue_eq_true_iff {k : ℕ} {Q : Type} (c : CoreState k Q) :
    coreIsAuditTrue c = true ↔ c = .audit true := by
  cases c with
  | audit b => cases b <;> simp [coreIsAuditTrue]
  | _ => simp [coreIsAuditTrue]

/-! ### `O(k * m^2)` LTL Winning Specification -/

/-- `AtTarget k m`: the current cell's `m`-bit address equals the post-mortem audit address
`addr*`. -/
@[expose] def ltlAtTarget (k m : ℕ) : LTL ℕ :=
  LTL.bigAnd <| (List.range m).map fun j =>
    LTL.iff (LTL.nextPow (j + 1) (.var propAddrBit))
      (LTL.eventually (.var (propAuditBit k j)))

theorem ltlAtTarget_eq (k m : ℕ) :
    ltlAtTarget k m =
      LTL.bigAnd ((List.range m).map fun j =>
        LTL.iff (LTL.nextPow (j + 1) (.var propAddrBit))
          (LTL.eventually (.var (propAuditBit k j)))) := rfl

/-- `NextTargetMatches k m ψ`: at the next occurrence of `cell_start ∧ AtTarget` (unless
`accepted` is reached first), formula `ψ` holds. -/
@[expose] def ltlNextTargetMatches (k m : ℕ) (ψ : LTL ℕ) : LTL ℕ :=
  LTL.next (LTL.unt (LTL.neg (LTL.and (.var propCellStart) (ltlAtTarget k m)))
    (LTL.or (.var propAccepted)
      (LTL.and (.var propCellStart) (LTL.and (ltlAtTarget k m) ψ))))

theorem ltlNextTargetMatches_eq (k m : ℕ) (ψ : LTL ℕ) :
    ltlNextTargetMatches k m ψ =
      LTL.next (LTL.unt (LTL.neg (LTL.and (.var propCellStart) (ltlAtTarget k m)))
        (LTL.or (.var propAccepted)
          (LTL.and (.var propCellStart) (LTL.and (ltlAtTarget k m) ψ)))) := rfl

/-- `IncCounter m`: every non-last cell is immediately followed by the cell with address `+1`. -/
@[expose] def ltlIncCounter (m : ℕ) : LTL ℕ :=
  LTL.always <| LTL.imp
    (LTL.and (.var propCellStart) (LTL.neg (LTL.nextPow m (.var propIsLastCell))))
    (LTL.bigAnd <| (List.range m).map fun j =>
      LTL.iff (LTL.nextPow (m + 3 + j) (.var propAddrBit))
        (LTL.nextPow (j + 1) (.var propExpNextBit)))

theorem ltlIncCounter_eq (m : ℕ) :
    ltlIncCounter m =
      LTL.always (LTL.imp
        (LTL.and (.var propCellStart) (LTL.neg (LTL.nextPow m (.var propIsLastCell))))
        (LTL.bigAnd ((List.range m).map fun j =>
          LTL.iff (LTL.nextPow (m + 3 + j) (.var propAddrBit))
            (LTL.nextPow (j + 1) (.var propExpNextBit))))) := rfl

/-- Memory-consistency obligations for a single work tape `r : Fin k`. -/
@[expose] def ltlTapeConsistent (k m : ℕ) (r : Fin k) : LTL ℕ :=
  let nextMatch := ltlNextTargetMatches k m
  let emit := fun φ => LTL.nextPow (m + 1) φ
  let nextEmit := fun φ => LTL.nextPow (2 * m + 3) φ
  let fSym := [none, some false, some true].map fun s =>
    LTL.imp (emit (.var (propExpSymIs r s))) (nextMatch (emit (.var (propSymIs r s))))
  let fHeadPos := LTL.imp
    (LTL.and (emit (LTL.neg (.var (propDirIsNeg r)))) (emit (.var (propExpHeadLocal r))))
    (nextMatch (emit (.var (propHeadAt r))))
  let fHeadNeg := LTL.imp
    (LTL.and (emit (LTL.neg (.var (propDirIsNeg r))))
      (emit (LTL.neg (.var (propExpHeadLocal r)))))
    (nextMatch (emit (LTL.neg (.var (propHeadAt r)))))
  let fLeftLast := LTL.imp
    (LTL.and (emit (.var (propDirIsNeg r))) (emit (.var propIsLastCell)))
    (nextMatch (emit (LTL.neg (.var (propHeadAt r)))))
  let fLeftTrue := LTL.imp
    (LTL.and (LTL.and (emit (.var (propDirIsNeg r))) (emit (LTL.neg (.var propIsLastCell))))
      (nextEmit (.var (propHeadAt r))))
    (nextMatch (emit (.var (propHeadAt r))))
  let fLeftFalse := LTL.imp
    (LTL.and (LTL.and (emit (.var (propDirIsNeg r))) (emit (LTL.neg (.var propIsLastCell))))
      (nextEmit (LTL.neg (.var (propHeadAt r)))))
    (nextMatch (emit (LTL.neg (.var (propHeadAt r)))))
  LTL.bigAnd (fSym ++ [fHeadPos, fHeadNeg, fLeftLast, fLeftTrue, fLeftFalse])

theorem ltlTapeConsistent_eq (k m : ℕ) (r : Fin k) :
    ltlTapeConsistent k m r =
      let nextMatch := ltlNextTargetMatches k m
      let emit := fun φ => LTL.nextPow (m + 1) φ
      let nextEmit := fun φ => LTL.nextPow (2 * m + 3) φ
      let fSym := [none, some false, some true].map fun s =>
        LTL.imp (emit (.var (propExpSymIs r s))) (nextMatch (emit (.var (propSymIs r s))))
      let fHeadPos := LTL.imp
        (LTL.and (emit (LTL.neg (.var (propDirIsNeg r)))) (emit (.var (propExpHeadLocal r))))
        (nextMatch (emit (.var (propHeadAt r))))
      let fHeadNeg := LTL.imp
        (LTL.and (emit (LTL.neg (.var (propDirIsNeg r))))
          (emit (LTL.neg (.var (propExpHeadLocal r)))))
        (nextMatch (emit (LTL.neg (.var (propHeadAt r)))))
      let fLeftLast := LTL.imp
        (LTL.and (emit (.var (propDirIsNeg r))) (emit (.var propIsLastCell)))
        (nextMatch (emit (LTL.neg (.var (propHeadAt r)))))
      let fLeftTrue := LTL.imp
        (LTL.and (LTL.and (emit (.var (propDirIsNeg r))) (emit (LTL.neg (.var propIsLastCell))))
          (nextEmit (.var (propHeadAt r))))
        (nextMatch (emit (.var (propHeadAt r))))
      let fLeftFalse := LTL.imp
        (LTL.and (LTL.and (emit (.var (propDirIsNeg r))) (emit (LTL.neg (.var propIsLastCell))))
          (nextEmit (LTL.neg (.var (propHeadAt r)))))
        (nextMatch (emit (LTL.neg (.var (propHeadAt r)))))
      LTL.bigAnd (fSym ++ [fHeadPos, fHeadNeg, fLeftLast, fLeftTrue, fLeftFalse]) := rfl

/-- `MemConsistent k m`: at every cell matching `addr*`, all `k` tapes transition faithfully into
the next configuration's cell `addr*` (or reach `accepted`). -/
@[expose] def ltlMemConsistent (k m : ℕ) : LTL ℕ :=
  LTL.always <| LTL.imp (LTL.and (.var propCellStart) (ltlAtTarget k m))
    (LTL.bigAnd ((List.finRange k).map (ltlTapeConsistent k m)))

theorem ltlMemConsistent_eq (k m : ℕ) :
    ltlMemConsistent k m =
      LTL.always (LTL.imp (LTL.and (.var propCellStart) (ltlAtTarget k m))
        (LTL.bigAnd ((List.finRange k).map (ltlTapeConsistent k m)))) := rfl

/-- Full `O(k * m^2)` LTL winning goal `F accepted ∧ IncCounter ∧ MemConsistent`. -/
@[expose] def atmWinFormula (k m : ℕ) : LTL ℕ :=
  LTL.and (LTL.eventually (.var propAccepted))
    (LTL.and (ltlIncCounter m) (ltlMemConsistent k m))

theorem atmWinFormula_eq (k m : ℕ) :
    atmWinFormula k m =
      LTL.and (LTL.eventually (.var propAccepted))
        (LTL.and (ltlIncCounter m) (ltlMemConsistent k m)) := rfl

/-! ### Concrete `TwoPlayerGame` Construction -/

/-- Involution swapping `0` and `a` (leaving all other indices fixed). -/
@[expose] def swapIdx (a x : ℕ) : ℕ :=
  if x == 0 then a else if x == a then 0 else x

theorem swapIdx_eq (a x : ℕ) :
    swapIdx a x = if x == 0 then a else if x == a then 0 else x := rfl

theorem swapIdx_involutive (a x : ℕ) : swapIdx a (swapIdx a x) = x := by
  unfold swapIdx
  by_cases h0 : x = 0
  · subst h0; by_cases ha : a = 0 <;> simp [ha]
  · by_cases ha : x = a
    · subst ha; simp [h0]
    · simp [h0, ha]

theorem swapIdx_zero (a : ℕ) : swapIdx a 0 = a := by
  unfold swapIdx; simp

theorem swapIdx_self (a : ℕ) : swapIdx a a = 0 := by
  unfold swapIdx; by_cases ha : a = 0 <;> simp [ha]

theorem swapIdx_lt {a x M : ℕ} (ha : a < M) (hx : x < M) : swapIdx a x < M := by
  unfold swapIdx
  split_ifs <;> omega

/-- Pack `(coreIdx, ipos, bitIdx)` into a single flat state index `< Ncore * (n + 2) * (m + 2)`. -/
@[expose] def packState (n m coreIdx ipos bitIdx : ℕ) : ℕ :=
  (coreIdx * (n + 2) + ipos) * (m + 2) + bitIdx

theorem packState_eq (n m coreIdx ipos bitIdx : ℕ) :
    packState n m coreIdx ipos bitIdx = (coreIdx * (n + 2) + ipos) * (m + 2) + bitIdx := rfl

theorem packState_lt {Ncore n m coreIdx ipos bitIdx : ℕ}
    (hc : coreIdx < Ncore) (hi : ipos < n + 2) (hb : bitIdx < m + 2) :
    packState n m coreIdx ipos bitIdx < Ncore * (n + 2) * (m + 2) := by
  unfold packState
  have h1 : coreIdx * (n + 2) + ipos < Ncore * (n + 2) := by
    have hle : coreIdx + 1 ≤ Ncore := hc
    calc coreIdx * (n + 2) + ipos
        < coreIdx * (n + 2) + (n + 2) := by omega
      _ = (coreIdx + 1) * (n + 2) := by ring
      _ ≤ Ncore * (n + 2) := Nat.mul_le_mul_right _ hle
  have hle2 : coreIdx * (n + 2) + ipos + 1 ≤ Ncore * (n + 2) := h1
  calc (coreIdx * (n + 2) + ipos) * (m + 2) + bitIdx
      < (coreIdx * (n + 2) + ipos) * (m + 2) + (m + 2) := by omega
    _ = (coreIdx * (n + 2) + ipos + 1) * (m + 2) := by ring
    _ ≤ Ncore * (n + 2) * (m + 2) := Nat.mul_le_mul_right _ hle2

theorem unpack_packState {n m coreIdx ipos bitIdx : ℕ}
    (hi : ipos < n + 2) (hb : bitIdx < m + 2) :
    packState n m coreIdx ipos bitIdx % (m + 2) = bitIdx ∧
    (packState n m coreIdx ipos bitIdx / (m + 2)) % (n + 2) = ipos ∧
    (packState n m coreIdx ipos bitIdx / (m + 2)) / (n + 2) = coreIdx := by
  unfold packState
  have hdiv1 : ((coreIdx * (n + 2) + ipos) * (m + 2) + bitIdx) / (m + 2) =
      coreIdx * (n + 2) + ipos := by
    rw [Nat.mul_comm _ (m + 2), Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hb,
      Nat.add_zero]
  have hmod1 : ((coreIdx * (n + 2) + ipos) * (m + 2) + bitIdx) % (m + 2) = bitIdx := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
  refine ⟨hmod1, ?_, ?_⟩
  · rw [hdiv1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
  · rw [hdiv1, Nat.mul_comm coreIdx (n + 2), Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hi,
      Nat.add_zero]

/-- Modular coercion `ℕ → Fin N` for any positive `N`. -/
@[expose] def toFinMod (N : ℕ) (hN : 0 < N) (x : ℕ) : Fin N :=
  ⟨x % N, Nat.mod_lt x hN⟩

/-- Fixed-size finite transition kernel taking packed `(coreIdx, aIdx, inSymCode, isBitMMinus1,
isBitM)` and returning `(nextCoreIdx, iposDeltaCode, bitOpCode)`. -/
@[expose] def coreStepPacked {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (arg : Fin (Fintype.card (CoreState k Q)) × Fin (2 * Fintype.card (SysAct k)) ×
      Fin 3 × Bool × Bool) : ℕ × ℕ × ℕ :=
  let Nact1 := Fintype.card (SysAct k)
  have hA1 : 0 < Nact1 := Fintype.card_pos_iff.mpr ⟨(false, fun _ => (none, false))⟩
  let c := eCore.symm arg.1
  let a1Idx : Fin Nact1 := ⟨arg.2.1.val % Nact1, Nat.mod_lt _ hA1⟩
  let a2Bit : Bool := arg.2.1.val / Nact1 != 0
  let res := coreStep atm c (eAct1.symm a1Idx) a2Bit
    (optBoolOfFin3 arg.2.2.1) arg.2.2.2.1 arg.2.2.2.2
  ((eCore res.1).val, res.2.1, res.2.2)

/-- One cell of the `atmToTwoPlayerGame` transition table. -/
@[expose] def atmTransCell {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (initCoreIdx : ℕ)
    (par : List Bool × ℕ × ℕ × ℕ) (aIdx : ℕ) : ℕ :=
  let w := par.1
  let n := w.length
  let m := par.2.1
  let initRaw := packState n m initCoreIdx 1 0
  let raw := swapIdx initRaw par.2.2.2
  let bitIdx := raw % (m + 2)
  let q1 := raw / (m + 2)
  let ipos := q1 % (n + 2)
  let coreIdx := q1 / (n + 2)
  let Ncore := Fintype.card (CoreState k Q)
  let Nact1 := Fintype.card (SysAct k)
  have hC : 0 < Ncore := Fintype.card_pos
  have hA : 0 < 2 * Nact1 := by
    have : 0 < Nact1 := Fintype.card_pos_iff.mpr ⟨(false, fun _ => (none, false))⟩
    omega
  let inSymCode : ℕ :=
    if ipos == 0 || ipos == n + 1 then 0
    else if w.getD (ipos - 1) false then 2 else 1
  let step := coreStepPacked atm eCore eAct1
    (toFinMod Ncore hC coreIdx, toFinMod (2 * Nact1) hA aIdx,
      toFinMod 3 (by decide) inSymCode, bitIdx == m - 1, bitIdx == m)
  let nextCore := step.1
  let iposDelta := step.2.1
  let bitOp := step.2.2
  let nextIpos :=
    if iposDelta == 0 then (if ipos == 0 then 0 else ipos - 1)
    else if iposDelta == 2 then (if ipos == n + 1 then n + 1 else ipos + 1)
    else ipos
  let nextBitIdx :=
    if bitOp == 0 then 0
    else if bitIdx + 1 < m + 2 then bitIdx + 1 else m + 1
  swapIdx initRaw (packState n m nextCore nextIpos nextBitIdx)

theorem atmTransCell_eq {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (initCoreIdx : ℕ) (par : List Bool × ℕ × ℕ × ℕ) (aIdx : ℕ) :
    atmTransCell atm eCore eAct1 initCoreIdx par aIdx =
      let w := par.1
      let n := w.length
      let m := par.2.1
      let initRaw := packState n m initCoreIdx 1 0
      let raw := swapIdx initRaw par.2.2.2
      let bitIdx := raw % (m + 2)
      let q1 := raw / (m + 2)
      let ipos := q1 % (n + 2)
      let coreIdx := q1 / (n + 2)
      let Ncore := Fintype.card (CoreState k Q)
      let Nact1 := Fintype.card (SysAct k)
      have hC : 0 < Ncore := Fintype.card_pos
      have hA : 0 < 2 * Nact1 := by
        have : 0 < Nact1 := Fintype.card_pos_iff.mpr ⟨(false, fun _ => (none, false))⟩
        omega
      let inSymCode : ℕ :=
        if ipos == 0 || ipos == n + 1 then 0
        else if w.getD (ipos - 1) false then 2 else 1
      let step := coreStepPacked atm eCore eAct1
        (toFinMod Ncore hC coreIdx, toFinMod (2 * Nact1) hA aIdx,
          toFinMod 3 (by decide) inSymCode, bitIdx == m - 1, bitIdx == m)
      let nextIpos :=
        if step.2.1 == 0 then (if ipos == 0 then 0 else ipos - 1)
        else if step.2.1 == 2 then (if ipos == n + 1 then n + 1 else ipos + 1)
        else ipos
      let nextBitIdx :=
        if step.2.2 == 0 then 0
        else if bitIdx + 1 < m + 2 then bitIdx + 1 else m + 1
      swapIdx initRaw (packState n m step.1 nextIpos nextBitIdx) := rfl

/-- One bit of the `atmToTwoPlayerGame` labelling table. -/
@[expose] def atmLabelBit {k : ℕ} {Q : Type} [Fintype Q]
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (initCoreIdx : ℕ)
    (par : ℕ × ℕ × ℕ) (p : ℕ) : Bool :=
  let n := par.1
  let m := par.2.1
  let initRaw := packState n m initCoreIdx 1 0
  let raw := swapIdx initRaw par.2.2
  let bitIdx := raw % (m + 2)
  let coreIdx := (raw / (m + 2)) / (n + 2)
  let Ncore := Fintype.card (CoreState k Q)
  have hC : 0 < Ncore := Fintype.card_pos
  let cFin := toFinMod Ncore hC coreIdx
  let isBitZero : Bool := bitIdx == 0
  let isBitIn1ToM : Bool := decide (1 ≤ bitIdx) && decide (bitIdx ≤ m)
  let isBitM : Bool := bitIdx == m
  if p < 5 + 9 * k then
    coreLabelBase (eCore.symm cFin) isBitZero isBitIn1ToM isBitM
      (toFinMod (5 + 9 * k) (by omega) p)
  else
    coreIsAuditTrue (eCore.symm cFin) && isBitIn1ToM && (p == 5 + 9 * k + (bitIdx - 1))

theorem atmLabelBit_eq {k : ℕ} {Q : Type} [Fintype Q]
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (initCoreIdx : ℕ) (par : ℕ × ℕ × ℕ) (p : ℕ) :
    atmLabelBit eCore initCoreIdx par p =
      let n := par.1
      let m := par.2.1
      let initRaw := packState n m initCoreIdx 1 0
      let raw := swapIdx initRaw par.2.2
      let bitIdx := raw % (m + 2)
      let coreIdx := (raw / (m + 2)) / (n + 2)
      let Ncore := Fintype.card (CoreState k Q)
      have hC : 0 < Ncore := Fintype.card_pos
      let cFin := toFinMod Ncore hC coreIdx
      let isBitZero : Bool := bitIdx == 0
      let isBitIn1ToM : Bool := decide (1 ≤ bitIdx) && decide (bitIdx ≤ m)
      let isBitM : Bool := bitIdx == m
      if p < 5 + 9 * k then
        coreLabelBase (eCore.symm cFin) isBitZero isBitIn1ToM isBitM
          (toFinMod (5 + 9 * k) (by omega) p)
      else
        coreIsAuditTrue (eCore.symm cFin) && isBitIn1ToM && (p == 5 + 9 * k + (bitIdx - 1)) := rfl

/-- Concrete 2-player LTL synthesis game simulating `atm` on binary input `w` within space window
`2^(atmAddrBits deg c₁ c₂ w.length)`. -/
@[expose] def atmToTwoPlayerGame {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool) : TwoPlayerGame :=
  let n := w.length
  let m := atmAddrBits deg c₁ c₂ n
  let Ncore := Fintype.card (CoreState k Q)
  let Nact1 := Fintype.card (SysAct k)
  let initCoreIdx := (eCore (.chooseHeads atm.toPTM.toNTM.q₀ .empty true)).val
  let numStates := Ncore * (n + 2) * (m + 2)
  let numProps := 5 + 9 * k + m
  { statesMinusOne := numStates - 1
    propsMinusOne := numProps - 1
    ac1MinusOne := Nact1 - 1
    ac2MinusOne := 1
    transTable := (List.range numStates).map fun sIdx =>
      (List.range (2 * Nact1)).map fun aIdx =>
        atmTransCell atm eCore eAct1 initCoreIdx (w, m, n, sIdx) aIdx
    labelTable := (List.range numStates).map fun sIdx =>
      (List.range numProps).map fun p =>
        atmLabelBit eCore initCoreIdx (n, m, sIdx) p
    goal := atmWinFormula k m }

theorem atmToTwoPlayerGame_eq {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool) :
    atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w =
      let n := w.length
      let m := atmAddrBits deg c₁ c₂ n
      let Ncore := Fintype.card (CoreState k Q)
      let Nact1 := Fintype.card (SysAct k)
      let initCoreIdx := (eCore (.chooseHeads atm.toPTM.toNTM.q₀ .empty true)).val
      let numStates := Ncore * (n + 2) * (m + 2)
      let numProps := 5 + 9 * k + m
      { statesMinusOne := numStates - 1
        propsMinusOne := numProps - 1
        ac1MinusOne := Nact1 - 1
        ac2MinusOne := 1
        transTable := (List.range numStates).map fun sIdx =>
          (List.range (2 * Nact1)).map fun aIdx =>
            atmTransCell atm eCore eAct1 initCoreIdx (w, m, n, sIdx) aIdx
        labelTable := (List.range numStates).map fun sIdx =>
          (List.range numProps).map fun p =>
            atmLabelBit eCore initCoreIdx (n, m, sIdx) p
        goal := atmWinFormula k m } := rfl

/-! ### Semantic Accessor Lemmas for `atmToTwoPlayerGame` -/

theorem atmToTwoPlayerGame_dims {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool) :
    let G := atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w
    let m := atmAddrBits deg c₁ c₂ w.length
    G.statesMinusOne + 1 = Fintype.card (CoreState k Q) * (w.length + 2) * (m + 2) ∧
    G.propsMinusOne + 1 = 5 + 9 * k + m ∧
    G.ac1MinusOne + 1 = Fintype.card (SysAct k) ∧
    G.ac2MinusOne + 1 = 2 ∧
    G.goal = atmWinFormula k m := by
  have hC : 0 < Fintype.card (CoreState k Q) := Fintype.card_pos
  have hA : 0 < Fintype.card (SysAct k) :=
    Fintype.card_pos_iff.mpr ⟨(false, fun _ => (none, false))⟩
  have hS : 0 < Fintype.card (CoreState k Q) * (w.length + 2) *
      (atmAddrBits deg c₁ c₂ w.length + 2) :=
    Nat.mul_pos (Nat.mul_pos hC (Nat.succ_pos _)) (Nat.succ_pos _)
  unfold atmToTwoPlayerGame
  refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl, rfl⟩

/-- Encode `(c, ipos, bitIdx)` into a state index of `atmToTwoPlayerGame`. -/
def atmStateIdx {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (c : CoreState k Q) (ipos : Fin (w.length + 2))
    (bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2)) : ℕ :=
  let initCoreIdx := (eCore (.chooseHeads atm.toPTM.toNTM.q₀ .empty true)).val
  let initRaw := packState w.length (atmAddrBits deg c₁ c₂ w.length) initCoreIdx 1 0
  swapIdx initRaw
    (packState w.length (atmAddrBits deg c₁ c₂ w.length) (eCore c).val ipos.val bitIdx.val)

theorem atmStateIdx_lt {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (c : CoreState k Q) (ipos : Fin (w.length + 2))
    (bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2)) :
    atmStateIdx atm eCore deg c₁ c₂ w c ipos bitIdx <
      Fintype.card (CoreState k Q) * (w.length + 2) * (atmAddrBits deg c₁ c₂ w.length + 2) := by
  unfold atmStateIdx
  exact swapIdx_lt
    (packState_lt (eCore _).isLt (by omega) (by omega))
    (packState_lt (eCore c).isLt ipos.isLt bitIdx.isLt)

theorem atmStateIdx_init {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (deg c₁ c₂ : ℕ) (w : List Bool) :
    atmStateIdx atm eCore deg c₁ c₂ w
      (.chooseHeads atm.toPTM.toNTM.q₀ .empty true) ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 := by
  unfold atmStateIdx
  exact swapIdx_self _

theorem atmStateIdx_injective {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    {c₁' c₂' : CoreState k Q} {i₁ i₂ : Fin (w.length + 2)}
    {b₁ b₂ : Fin (atmAddrBits deg c₁ c₂ w.length + 2)}
    (h : atmStateIdx atm eCore deg c₁ c₂ w c₁' i₁ b₁ =
      atmStateIdx atm eCore deg c₁ c₂ w c₂' i₂ b₂) :
    c₁' = c₂' ∧ i₁ = i₂ ∧ b₁ = b₂ := by
  unfold atmStateIdx at h
  have hp := congrArg (swapIdx (packState w.length (atmAddrBits deg c₁ c₂ w.length)
      (eCore (.chooseHeads atm.toPTM.toNTM.q₀ .empty true)).val 1 0)) h
  rw [swapIdx_involutive, swapIdx_involutive] at hp
  obtain ⟨hb1, hi1, hc1⟩ := unpack_packState i₁.isLt b₁.isLt
  obtain ⟨hb2, hi2, hc2⟩ := unpack_packState i₂.isLt b₂.isLt
  have hb : b₁ = b₂ := Fin.ext (by rw [← hb1, hp, hb2])
  have hi : i₁ = i₂ := Fin.ext (by rw [← hi1, hp, hi2])
  have hc : c₁' = c₂' := eCore.injective (Fin.ext (by rw [← hc1, hp, hc2]))
  exact ⟨hc, hi, hb⟩

theorem atmToTwoPlayerGame_trans_eq {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (c : CoreState k Q) (ipos : Fin (w.length + 2))
    (bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2))
    (a0 : SysAct k) (a1 : Bool) :
    let G := atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w
    let m := atmAddrBits deg c₁ c₂ w.length
    let inSym : Option Bool :=
      if h0 : ipos.val = 0 then none
      else if h1 : ipos.val = w.length + 1 then none
      else some (w.getD (ipos.val - 1) false)
    let res := coreStep atm c a0 a1 inSym (bitIdx.val == m - 1) (bitIdx.val == m)
    let nextIpos : Fin (w.length + 2) :=
      if res.2.1 == 0 then
        ⟨if ipos.val == 0 then 0 else ipos.val - 1, by
          split_ifs <;> have := ipos.isLt <;> omega⟩
      else if res.2.1 == 2 then
        ⟨if ipos.val == w.length + 1 then w.length + 1 else ipos.val + 1, by
          split_ifs with h <;> have := ipos.isLt <;> simp only [beq_iff_eq] at h <;> omega⟩
      else ipos
    let nextBit : Fin (m + 2) :=
      if res.2.2 == 0 then ⟨0, by omega⟩
      else ⟨if bitIdx.val + 1 < m + 2 then bitIdx.val + 1 else m + 1, by split_ifs <;> omega⟩
    G.transRaw (atmStateIdx atm eCore deg c₁ c₂ w c ipos bitIdx)
      ((eAct1 a0).val + Fintype.card (SysAct k) * a1.toNat) =
      atmStateIdx atm eCore deg c₁ c₂ w res.1 nextIpos nextBit := by
  dsimp only
  let m := atmAddrBits deg c₁ c₂ w.length
  let Ncore := Fintype.card (CoreState k Q)
  let Nact1 := Fintype.card (SysAct k)
  let numS := Ncore * (w.length + 2) * (m + 2)
  let sIdx := atmStateIdx atm eCore deg c₁ c₂ w c ipos bitIdx
  let aIdx := (eAct1 a0).val + Nact1 * a1.toNat
  let inSym : Option Bool :=
    if ipos.val = 0 then none
    else if ipos.val = w.length + 1 then none
    else some (w.getD (ipos.val - 1) false)
  let res := coreStep atm c a0 a1 inSym (bitIdx.val == m - 1) (bitIdx.val == m)
  let nextIpos : Fin (w.length + 2) :=
    if res.2.1 == 0 then
      ⟨if ipos.val == 0 then 0 else ipos.val - 1, by
        split_ifs <;> have := ipos.isLt <;> omega⟩
    else if res.2.1 == 2 then
      ⟨if ipos.val == w.length + 1 then w.length + 1 else ipos.val + 1, by
        split_ifs with h <;> have := ipos.isLt <;> simp only [beq_iff_eq] at h <;> omega⟩
    else ipos
  let nextBit : Fin (m + 2) :=
    if res.2.2 == 0 then ⟨0, by omega⟩
    else ⟨if bitIdx.val + 1 < m + 2 then bitIdx.val + 1 else m + 1, by split_ifs <;> omega⟩
  have hA1 : 0 < Nact1 := Fintype.card_pos_iff.mpr ⟨(false, fun _ => (none, false))⟩
  have hsLt : sIdx < Fintype.card (CoreState k Q) * (w.length + 2) *
      (atmAddrBits deg c₁ c₂ w.length + 2) := atmStateIdx_lt atm eCore deg c₁ c₂ w c ipos bitIdx
  have haLt : aIdx < 2 * Fintype.card (SysAct k) := by
    have h0 : (eAct1 a0).val < Fintype.card (SysAct k) := (eAct1 a0).isLt
    cases a1
    · change (eAct1 a0).val + Fintype.card (SysAct k) * 0 < 2 * Fintype.card (SysAct k); omega
    · change (eAct1 a0).val + Fintype.card (SysAct k) * 1 < 2 * Fintype.card (SysAct k); omega
  have hdims := atmToTwoPlayerGame_dims atm eCore eAct1 deg c₁ c₂ w
  rw [TwoPlayerGame.transRaw_eq, hdims.1]
  have hget : ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).transTable.getD sIdx []).getD
      aIdx 0 = atmTransCell atm eCore eAct1
        (eCore (.chooseHeads atm.toPTM.toNTM.q₀ .empty true)).val (w, m, w.length, sIdx) aIdx := by
    unfold atmToTwoPlayerGame
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hsLt,
      List.getElem?_range haLt, Option.map_some, Option.getD_some]
    rfl
  change (((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).transTable.getD sIdx []).getD
      aIdx 0) % numS = atmStateIdx atm eCore deg c₁ c₂ w res.1 nextIpos nextBit
  rw [hget]
  have hnextLt : atmStateIdx atm eCore deg c₁ c₂ w res.1 nextIpos nextBit < numS :=
    atmStateIdx_lt atm eCore deg c₁ c₂ w res.1 nextIpos nextBit
  have hcell : atmTransCell atm eCore eAct1
      (eCore (.chooseHeads atm.toPTM.toNTM.q₀ .empty true)).val (w, m, w.length, sIdx) aIdx =
      atmStateIdx atm eCore deg c₁ c₂ w res.1 nextIpos nextBit := by
    unfold atmTransCell atmStateIdx coreStepPacked toFinMod
    dsimp only [sIdx, atmStateIdx, m]
    rw [swapIdx_involutive]
    obtain ⟨hbu, hiu, hcu⟩ := unpack_packState ipos.isLt bitIdx.isLt
    rw [hbu, hiu, hcu]
    have hcFin : (⟨(eCore c).val % Fintype.card (CoreState k Q),
        Nat.mod_lt _ Fintype.card_pos⟩ : Fin (Fintype.card (CoreState k Q))) =
        eCore c := Fin.ext (Nat.mod_eq_of_lt (eCore c).isLt)
    have haMod : aIdx % (2 * Fintype.card (SysAct k)) = aIdx := Nat.mod_eq_of_lt haLt
    have ha1Mod : aIdx % Fintype.card (SysAct k) = (eAct1 a0).val := by
      dsimp only [aIdx, Nact1]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (eAct1 a0).isLt]
    have ha2Div : (aIdx / Fintype.card (SysAct k) != 0) = a1 := by
      dsimp only [aIdx, Nact1]
      rw [Nat.add_mul_div_left _ _ hA1, Nat.div_eq_of_lt (eAct1 a0).isLt, Nat.zero_add]
      cases a1 <;> rfl
    have hinSym : optBoolOfFin3
        ⟨(if ipos.val == 0 || ipos.val == w.length + 1 then 0
          else if w.getD (ipos.val - 1) false then 2 else 1) % 3,
          Nat.mod_lt _ (by decide)⟩ = inSym := by
      dsimp only [inSym]
      by_cases h0 : ipos.val = 0
      · simp [h0, optBoolOfFin3]
      · by_cases h1 : ipos.val = w.length + 1
        · simp [h1, optBoolOfFin3]
        · cases hw : w.getD (ipos.val - 1) false <;> simp [h0, h1, optBoolOfFin3]
    simp only [hcFin, haMod, ha1Mod, ha2Div, Fin.eta, Equiv.symm_apply_apply, hinSym]
    dsimp only [res, nextIpos, nextBit, m]
    have h1 : (if ((coreStep atm c a0 a1 inSym (bitIdx.val == atmAddrBits deg c₁ c₂ w.length - 1)
        (bitIdx.val == atmAddrBits deg c₁ c₂ w.length)).2.1 == 0) = true then
          (⟨if (ipos.val == 0) = true then 0 else ipos.val - 1, by
            split_ifs <;> have := ipos.isLt <;> omega⟩ : Fin (w.length + 2))
        else if ((coreStep atm c a0 a1 inSym (bitIdx.val == atmAddrBits deg c₁ c₂ w.length - 1)
        (bitIdx.val == atmAddrBits deg c₁ c₂ w.length)).2.1 == 2) = true then
          ⟨if (ipos.val == w.length + 1) = true then w.length + 1 else ipos.val + 1, by
            split_ifs with h <;> have := ipos.isLt <;> simp only [beq_iff_eq] at h <;> omega⟩
        else ipos).val =
        if ((coreStep atm c a0 a1 inSym (bitIdx.val == atmAddrBits deg c₁ c₂ w.length - 1)
        (bitIdx.val == atmAddrBits deg c₁ c₂ w.length)).2.1 == 0) = true then
          if (ipos.val == 0) = true then 0 else ipos.val - 1
        else if ((coreStep atm c a0 a1 inSym (bitIdx.val == atmAddrBits deg c₁ c₂ w.length - 1)
        (bitIdx.val == atmAddrBits deg c₁ c₂ w.length)).2.1 == 2) = true then
          if (ipos.val == w.length + 1) = true then w.length + 1 else ipos.val + 1
        else ipos.val := by
      split_ifs <;> rfl
    have h2 : (if ((coreStep atm c a0 a1 inSym (bitIdx.val == atmAddrBits deg c₁ c₂ w.length - 1)
        (bitIdx.val == atmAddrBits deg c₁ c₂ w.length)).2.2 == 0) = true then
          (⟨0, by omega⟩ : Fin (atmAddrBits deg c₁ c₂ w.length + 2))
        else ⟨if bitIdx.val + 1 < atmAddrBits deg c₁ c₂ w.length + 2 then bitIdx.val + 1
          else atmAddrBits deg c₁ c₂ w.length + 1, by split_ifs <;> omega⟩).val =
        if ((coreStep atm c a0 a1 inSym (bitIdx.val == atmAddrBits deg c₁ c₂ w.length - 1)
        (bitIdx.val == atmAddrBits deg c₁ c₂ w.length)).2.2 == 0) = true then 0
        else if bitIdx.val + 1 < atmAddrBits deg c₁ c₂ w.length + 2 then bitIdx.val + 1
        else atmAddrBits deg c₁ c₂ w.length + 1 := by
      split_ifs <;> rfl
    rw [h1, h2]
  rw [hcell, Nat.mod_eq_of_lt hnextLt]

theorem atmToTwoPlayerGame_label_eq {k : ℕ} {Q : Type} [Fintype Q]
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool)
    (c : CoreState k Q) (ipos : Fin (w.length + 2))
    (bitIdx : Fin (atmAddrBits deg c₁ c₂ w.length + 2))
    (p : ℕ) (hp : p < 5 + 9 * k + atmAddrBits deg c₁ c₂ w.length) :
    let G := atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w
    let m := atmAddrBits deg c₁ c₂ w.length
    G.labelRaw (atmStateIdx atm eCore deg c₁ c₂ w c ipos bitIdx) p =
      if hp0 : p < 5 + 9 * k then
        coreLabelBase c (bitIdx.val == 0)
          (decide (1 ≤ bitIdx.val) && decide (bitIdx.val ≤ m))
          (bitIdx.val == m) ⟨p, hp0⟩
      else
        coreIsAuditTrue c && (decide (1 ≤ bitIdx.val) && decide (bitIdx.val ≤ m)) &&
          (p == 5 + 9 * k + (bitIdx.val - 1)) := by
  dsimp only
  let m := atmAddrBits deg c₁ c₂ w.length
  let sIdx := atmStateIdx atm eCore deg c₁ c₂ w c ipos bitIdx
  have hsLt : sIdx < Fintype.card (CoreState k Q) * (w.length + 2) *
      (atmAddrBits deg c₁ c₂ w.length + 2) := atmStateIdx_lt atm eCore deg c₁ c₂ w c ipos bitIdx
  rw [TwoPlayerGame.labelRaw_eq]
  have hget : ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).labelTable.getD sIdx []).getD
      p false = atmLabelBit eCore
        (eCore (.chooseHeads atm.toPTM.toNTM.q₀ .empty true)).val (w.length, m, sIdx) p := by
    unfold atmToTwoPlayerGame
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hsLt,
      List.getElem?_range hp, Option.map_some, Option.getD_some]
    rfl
  change ((atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).labelTable.getD sIdx []).getD p false = _
  rw [hget]
  unfold atmLabelBit toFinMod
  dsimp only [sIdx, atmStateIdx, m]
  rw [swapIdx_involutive]
  obtain ⟨hbu, -, hcu⟩ := unpack_packState ipos.isLt bitIdx.isLt
  rw [hbu, hcu]
  have hcFin : (⟨(eCore c).val % Fintype.card (CoreState k Q),
      Nat.mod_lt _ Fintype.card_pos⟩ : Fin (Fintype.card (CoreState k Q))) =
      eCore c := Fin.ext (Nat.mod_eq_of_lt (eCore c).isLt)
  simp only [hcFin, Equiv.symm_apply_apply]
  split_ifs with hp0
  · congr 1
    exact Fin.ext (Nat.mod_eq_of_lt hp0)
  · rfl

end

end Papers.arxiv_2307_05076
