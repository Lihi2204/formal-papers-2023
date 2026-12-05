module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, Mathieu Lehaut, "First order
   synthesis for data words revisited", arXiv:2307.04499, https://arxiv.org/abs/2307.04499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04499.Defs
public import Papers.arxiv_2307_04499.Minsky
public import Papers.arxiv_2307_04499.UndecSharedDef
import Papers.arxiv_2307_04499.UndecCommon
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod

/-!
# Profile Semantics and Stabilization for `SharedSynth(FO^2[~])`

This module defines the 2-capped per-process action-count profile `SharedProfile`, proves the exact
semantic equivalence `realize_phiShared_iff` between `w.Models (phiShared M)` and `ProfWin`, and
proves prefix monotonicity and finite stabilization (`sharedProfile_stabilizes`).

## Main definitions

* `Papers.arxiv_2307_04499.SharedProfile`: 2-capped per-process action-count profile.
* `Papers.arxiv_2307_04499.sharedProfile`: profile extracted from a shared data word.
* `Papers.arxiv_2307_04499.ProfWin`: pure profile winning condition.

## Main results

* `Papers.arxiv_2307_04499.realize_phiShared_iff`: exact profile characterization of
  `w.Models (phiShared M)`.
* `Papers.arxiv_2307_04499.sharedProfile_stabilizes`: every finite or infinite word attains its
  full 2-capped profile on a finite prefix.
-/

public section

namespace Papers.arxiv_2307_04499

open Cslib.Logic.FO

/-! ### Pure 2-capped profile abstraction and exact semantic equivalence -/

/-- Shorthand for a shared-process data word over the alphabet of `redShared M`. -/
abbrev SHWord (M : MinskyMachine) (nSE : ℕ) := DataWord (shAS M) 8 0 0 nSE

/-- 2-capped per-process action-count profile of a shared-process word. -/
@[ext]
structure SharedProfile (M : MinskyMachine) (nSE : ℕ) where
  /-- 2-capped count of System action `a` on shared process `p`. -/
  cntS : Fin nSE → Fin (shAS M) → Fin 3
  /-- 2-capped count of Environment action `b` on shared process `p`. -/
  cntE : Fin nSE → Fin 8 → Fin 3

/-- Extract the 2-capped profile of a shared-process data word `w`. -/
noncomputable def sharedProfile {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE) :
    SharedProfile M nSE := by
  classical
  exact
    { cntS := fun p a =>
        if ∃ i j : w.Pos, i ≠ j ∧ w.eventAt i = .inl (a, .inr p) ∧
            w.eventAt j = .inl (a, .inr p) then 2
        else if ∃ i : w.Pos, w.eventAt i = .inl (a, .inr p) then 1 else 0
      cntE := fun p b =>
        if ∃ i j : w.Pos, i ≠ j ∧ w.eventAt i = .inr (b, .inr p) ∧
            w.eventAt j = .inr (b, .inr p) then 2
        else if ∃ i : w.Pos, w.eventAt i = .inr (b, .inr p) then 1 else 0 }

/-- Characterization of `1 ≤ (sharedProfile w).cntS p a`. -/
theorem sharedProfile_cntS_ge1 {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE)
    (p : Fin nSE) (a : Fin (shAS M)) :
    1 ≤ ((sharedProfile w).cntS p a).val ↔ ∃ i : w.Pos, w.eventAt i = .inl (a, .inr p) := by
  classical
  dsimp only [sharedProfile]
  split_ifs with h2 h1
  · obtain ⟨i, _, _, hi, _⟩ := h2
    exact ⟨fun _ => ⟨i, hi⟩, fun _ => by decide⟩
  · exact ⟨fun _ => h1, fun _ => by decide⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩

/-- Characterization of `2 ≤ (sharedProfile w).cntS p a`. -/
theorem sharedProfile_cntS_ge2 {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE)
    (p : Fin nSE) (a : Fin (shAS M)) :
    2 ≤ ((sharedProfile w).cntS p a).val ↔
      ∃ i j : w.Pos, i ≠ j ∧ w.eventAt i = .inl (a, .inr p) ∧ w.eventAt j = .inl (a, .inr p) := by
  classical
  dsimp only [sharedProfile]
  split_ifs with h2 h1
  · exact ⟨fun _ => h2, fun _ => by decide⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩

/-- Characterization of `1 ≤ (sharedProfile w).cntE p b`. -/
theorem sharedProfile_cntE_ge1 {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE)
    (p : Fin nSE) (b : Fin 8) :
    1 ≤ ((sharedProfile w).cntE p b).val ↔ ∃ i : w.Pos, w.eventAt i = .inr (b, .inr p) := by
  classical
  dsimp only [sharedProfile]
  split_ifs with h2 h1
  · obtain ⟨i, _, _, hi, _⟩ := h2
    exact ⟨fun _ => ⟨i, hi⟩, fun _ => by decide⟩
  · exact ⟨fun _ => h1, fun _ => by decide⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩

/-- Characterization of `2 ≤ (sharedProfile w).cntE p b`. -/
theorem sharedProfile_cntE_ge2 {M : MinskyMachine} {nSE : ℕ} (w : SHWord M nSE)
    (p : Fin nSE) (b : Fin 8) :
    2 ≤ ((sharedProfile w).cntE p b).val ↔
      ∃ i j : w.Pos, i ≠ j ∧ w.eventAt i = .inr (b, .inr p) ∧ w.eventAt j = .inr (b, .inr p) := by
  classical
  dsimp only [sharedProfile]
  split_ifs with h2 h1
  · exact ⟨fun _ => h2, fun _ => by decide⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩

/-- Safe 2-capped System count lookup by natural number `a` (returns `0` if `a ≥ shAS M`). -/
@[expose]
def SharedProfile.getS {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE)
    (a : ℕ) : Fin 3 :=
  if h : a < shAS M then P.cntS p ⟨a, h⟩ else 0

/-- Safe 2-capped Environment count lookup by natural number `b` (returns `0` if `b ≥ 8`). -/
@[expose]
def SharedProfile.getE {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE)
    (b : ℕ) : Fin 3 :=
  if h : b < 8 then P.cntE p ⟨b, h⟩ else 0

/-! ### Pure profile predicates mirroring `phiShared` -/

/-- Profile predicate: process `p` has counter-`c` tuple `(x1, y1, x2, y2)`. -/
@[expose]
def ProfCntState {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool)
    (x1 y1 x2 y2 : Fin 3) (p : Fin nSE) : Prop :=
  P.getS p (shA1 M c) = x1 ∧ P.getE p (shB1 c) = y1 ∧
  P.getS p (shA2 M c) = x2 ∧ P.getE p (shB2 c) = y2

/-- Profile predicate: counter `c` is in `INC1`. -/
abbrev ProfINC1 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool) (p : Fin nSE) :=
  ProfCntState P c 1 0 0 0 p
/-- Profile predicate: counter `c` is in `INC2`. -/
abbrev ProfINC2 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool) (p : Fin nSE) :=
  ProfCntState P c 1 1 0 0 p
/-- Profile predicate: counter `c` is in `INC3`. -/
abbrev ProfINC3 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool) (p : Fin nSE) :=
  ProfCntState P c 1 1 1 0 p
/-- Profile predicate: counter `c` is in `ONE`. -/
abbrev ProfONE {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool) (p : Fin nSE) :=
  ProfCntState P c 1 1 1 1 p
/-- Profile predicate: counter `c` is in `DEC1`. -/
abbrev ProfDEC1 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool) (p : Fin nSE) :=
  ProfCntState P c 2 1 1 1 p
/-- Profile predicate: counter `c` is in `DEC2`. -/
abbrev ProfDEC2 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool) (p : Fin nSE) :=
  ProfCntState P c 2 2 1 1 p
/-- Profile predicate: counter `c` is in `DEC3`. -/
abbrev ProfDEC3 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool) (p : Fin nSE) :=
  ProfCntState P c 2 2 2 1 p

/-- Profile predicate: `p` is in mid-increment on counter `c`. -/
@[expose]
def ProfMidInc {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool) (p : Fin nSE) :
    Prop := ProfINC1 P c p ∨ ProfINC2 P c p ∨ ProfINC3 P c p

/-- Profile predicate: `p` is in mid-decrement on counter `c`. -/
@[expose]
def ProfMidDec {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool) (p : Fin nSE) :
    Prop := ProfDEC1 P c p ∨ ProfDEC2 P c p ∨ ProfDEC3 P c p

/-- Profile predicate: `p` is in any intermediate counter state. -/
@[expose]
def ProfMidAny {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) : Prop :=
  (ProfMidInc P false p ∨ ProfMidInc P true p) ∨ (ProfMidDec P false p ∨ ProfMidDec P true p)

/-- Profile predicate: `p` is in `INC1` or `DEC1`. -/
@[expose]
def ProfIs1 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) : Prop :=
  (ProfINC1 P false p ∨ ProfINC1 P true p) ∨ (ProfDEC1 P false p ∨ ProfDEC1 P true p)

/-- Profile predicate: `p` is in `INC2` or `DEC2`. -/
@[expose]
def ProfIs2 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) : Prop :=
  (ProfINC2 P false p ∨ ProfINC2 P true p) ∨ (ProfDEC2 P false p ∨ ProfDEC2 P true p)

/-- Profile predicate: `p` is in `INC3` or `DEC3`. -/
@[expose]
def ProfIs3 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) : Prop :=
  (ProfINC3 P false p ∨ ProfINC3 P true p) ∨ (ProfDEC3 P false p ∨ ProfDEC3 P true p)

/-- Profile predicate: `p` has some System state action `q < M.numStates`. -/
@[expose]
def ProfHasSt {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) : Prop :=
  ∃ q < M.numStates, 1 ≤ (P.getS p q).val

/-- Profile predicate: `p` has some System transition action `k < M.trans.length`. -/
@[expose]
def ProfHasTr {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) : Prop :=
  ∃ k < M.trans.length, 1 ≤ (P.getS p (M.numStates + k)).val

/-- Profile predicate: `p` has a transition with operation `op`. -/
@[expose]
def ProfHasTrOp {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (op : MinskyOp)
    (p : Fin nSE) : Prop :=
  ∃ (k : ℕ) (hk : k < M.trans.length), M.trans[k].op = op ∧ 1 ≤ (P.getS p (M.numStates + k)).val

/-- Profile predicate: `p` has a transition performing `inc` or `dec`. -/
@[expose]
def ProfHasTrIncDec {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) : Prop :=
  (ProfHasTrOp P (.inc false) p ∨ ProfHasTrOp P (.inc true) p) ∨
    (ProfHasTrOp P (.dec false) p ∨ ProfHasTrOp P (.dec true) p)

/-- Profile predicate: `p` has a transition performing `zero`. -/
@[expose]
def ProfHasTrZero {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) : Prop :=
  ProfHasTrOp P (.zero false) p ∨ ProfHasTrOp P (.zero true) p

/-- Profile predicate: `p` has any System control action. -/
@[expose]
def ProfHasSysCtrl {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) : Prop :=
  (ProfHasSt P p ∨ ProfHasTr P p) ∨ (1 ≤ (P.getS p (shSAck M)).val ∨ 1 ≤ (P.getS p (shSFin M)).val)

/-- Profile predicate: `p` has any Environment control action. -/
@[expose]
def ProfHasEnvCtrl {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) : Prop :=
  (1 ≤ (P.getE p shESt).val ∨ 1 ≤ (P.getE p shETr).val) ∨
    (1 ≤ (P.getE p shEAck).val ∨ 1 ≤ (P.getE p shEFin).val)

/-- Profile predicate: `p` has any System counter-`c` action. -/
@[expose]
def ProfHasSysCnt {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool)
    (p : Fin nSE) : Prop := 1 ≤ (P.getS p (shA1 M c)).val ∨ 1 ≤ (P.getS p (shA2 M c)).val

/-- Profile predicate: `p` has any Environment counter-`c` action. -/
@[expose]
def ProfHasEnvCnt {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool)
    (p : Fin nSE) : Prop := 1 ≤ (P.getE p (shB1 c)).val ∨ 1 ≤ (P.getE p (shB2 c)).val

/-- Profile predicate: local System error on process `p`. -/
@[expose]
def ProfLocalSErr {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) : Prop :=
  (((ProfHasSysCtrl P p ∧ ProfHasSysCnt P false p) ∨
    (ProfHasSysCtrl P p ∧ ProfHasSysCnt P true p)) ∨
    (ProfHasSysCnt P false p ∧ ProfHasSysCnt P true p)) ∨
  ((∃ q1 < M.numStates, ∃ q2 < M.numStates, q1 ≠ q2 ∧
      1 ≤ (P.getS p q1).val ∧ 1 ≤ (P.getS p q2).val) ∨
   (∃ k1 < M.trans.length, ∃ k2 < M.trans.length, k1 ≠ k2 ∧
      1 ≤ (P.getS p (M.numStates + k1)).val ∧ 1 ≤ (P.getS p (M.numStates + k2)).val) ∨
   (∃ (k : ℕ) (hk : k < M.trans.length), 1 ≤ (P.getS p (M.numStates + k)).val ∧
      (¬ 1 ≤ (P.getS p M.trans[k].src).val ∨ ¬ 1 ≤ (P.getE p shESt).val)) ∨
   (1 ≤ (P.getS p (shSAck M)).val ∧ (¬ ProfHasTr P p ∨ ¬ 1 ≤ (P.getE p shETr).val)) ∨
   (1 ≤ (P.getS p (shSFin M)).val ∧
      (¬ 1 ≤ (P.getS p (shSAck M)).val ∨ ¬ 1 ≤ (P.getE p shEAck).val))) ∨
  ((2 ≤ (P.getS p (shA1 M false)).val ∧ ¬ 1 ≤ (P.getE p (shB2 false)).val) ∨
   (1 ≤ (P.getS p (shA2 M false)).val ∧ ¬ 1 ≤ (P.getE p (shB1 false)).val) ∨
   (2 ≤ (P.getS p (shA2 M false)).val ∧ ¬ 2 ≤ (P.getE p (shB1 false)).val)) ∨
  ((2 ≤ (P.getS p (shA1 M true)).val ∧ ¬ 1 ≤ (P.getE p (shB2 true)).val) ∨
   (1 ≤ (P.getS p (shA2 M true)).val ∧ ¬ 1 ≤ (P.getE p (shB1 true)).val) ∨
   (2 ≤ (P.getS p (shA2 M true)).val ∧ ¬ 2 ≤ (P.getE p (shB1 true)).val))

/-- Profile predicate: local Environment error on process `p`. -/
@[expose]
def ProfLocalEErr {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) : Prop :=
  (((ProfHasEnvCtrl P p ∧ ¬ ProfHasSysCtrl P p) ∨
    (ProfHasEnvCnt P false p ∧ ¬ ProfHasSysCnt P false p)) ∨
    (ProfHasEnvCnt P true p ∧ ¬ ProfHasSysCnt P true p)) ∨
  ((1 ≤ (P.getE p shESt).val ∧ ¬ ProfHasSt P p) ∨
   (1 ≤ (P.getE p shETr).val ∧ ¬ ProfHasTr P p) ∨
   (1 ≤ (P.getE p shEAck).val ∧ ¬ 1 ≤ (P.getS p (shSAck M)).val) ∨
   (1 ≤ (P.getE p shEFin).val ∧ ¬ 1 ≤ (P.getS p (shSFin M)).val)) ∨
  ((1 ≤ (P.getE p (shB1 false)).val ∧ ¬ 1 ≤ (P.getS p (shA1 M false)).val) ∨
   (2 ≤ (P.getE p (shB1 false)).val ∧ ¬ 2 ≤ (P.getS p (shA1 M false)).val) ∨
   (1 ≤ (P.getE p (shB2 false)).val ∧ ¬ 1 ≤ (P.getS p (shA2 M false)).val) ∨
   (2 ≤ (P.getE p (shB2 false)).val ∧ ¬ 2 ≤ (P.getS p (shA2 M false)).val)) ∨
  ((1 ≤ (P.getE p (shB1 true)).val ∧ ¬ 1 ≤ (P.getS p (shA1 M true)).val) ∨
   (2 ≤ (P.getE p (shB1 true)).val ∧ ¬ 2 ≤ (P.getS p (shA1 M true)).val) ∨
   (1 ≤ (P.getE p (shB2 true)).val ∧ ¬ 1 ≤ (P.getS p (shA2 M true)).val) ∨
   (2 ≤ (P.getE p (shB2 true)).val ∧ ¬ 2 ≤ (P.getS p (shA2 M true)).val))

/-- Profile control phase `C1`. -/
abbrev ProfC1 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :=
  ProfHasSt P p ∧ ¬ 1 ≤ (P.getE p shESt).val
/-- Profile control phase `C2`. -/
abbrev ProfC2 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :=
  (ProfHasSt P p ∧ 1 ≤ (P.getE p shESt).val) ∧ ¬ ProfHasTr P p
/-- Profile control phase `C3`. -/
abbrev ProfC3 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :=
  ProfHasTr P p ∧ ¬ 1 ≤ (P.getE p shETr).val
/-- Profile control phase `C4`. -/
abbrev ProfC4 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :=
  1 ≤ (P.getE p shETr).val ∧ ¬ 1 ≤ (P.getS p (shSAck M)).val
/-- Profile control phase `C5`. -/
abbrev ProfC5 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :=
  1 ≤ (P.getS p (shSAck M)).val ∧ ¬ 1 ≤ (P.getE p shEAck).val
/-- Profile control phase `C6`. -/
abbrev ProfC6 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :=
  1 ≤ (P.getE p shEAck).val ∧ ¬ 1 ≤ (P.getS p (shSFin M)).val
/-- Profile control phase `C7`. -/
abbrev ProfC7 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :=
  1 ≤ (P.getS p (shSFin M)).val ∧ ¬ 1 ≤ (P.getE p shEFin).val
/-- Profile control phase `C8`. -/
abbrev ProfC8 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :=
  1 ≤ (P.getE p shEFin).val
/-- Profile active control process. -/
abbrev ProfActiveCtrl {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :=
  ProfHasSysCtrl P p ∧ ¬ 1 ≤ (P.getE p shEFin).val
/-- Profile active non-`C7` control process. -/
abbrev ProfActiveNonC7 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :=
  ProfHasSysCtrl P p ∧ ¬ 1 ≤ (P.getS p (shSFin M)).val
/-- Profile control phase `C1` or `C2`. -/
abbrev ProfC12 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :=
  ProfHasSt P p ∧ ¬ ProfHasTr P p
/-- Profile control phase `C3..C6`. -/
abbrev ProfC36 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :=
  ProfHasTr P p ∧ ¬ 1 ≤ (P.getS p (shSFin M)).val
/-- Profile control phase `C3..C7`. -/
abbrev ProfC37 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :=
  ProfHasTr P p ∧ ¬ 1 ≤ (P.getE p shEFin).val

/-- Pure profile Environment error predicate mirroring `shEError M`. -/
@[expose]
def ProfEError {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) : Prop :=
  (∃ p, ProfLocalEErr P p) ∨
  ((∃ p, ProfC8 P p) ∧ ¬ ∃ p, ProfActiveCtrl P p) ∨
  ((∃ p, ProfC4 P p ∧ ProfHasTrIncDec P p) ∧ ¬ ∃ p, ProfMidAny P p) ∨
  ((∃ p, ProfC3 P p ∨ ProfC4 P p) ∧ ∃ p, ProfIs2 P p) ∨
  ((∃ p, ProfC6 P p) ∧ ∃ p, ProfIs1 P p ∨ ProfIs2 P p) ∨
  ((∃ p, (ProfC5 P p ∨ ProfC6 P p) ∧ ProfHasTrIncDec P p) ∧ ¬ ∃ p, ProfMidAny P p)

/-- Pure profile System error predicate mirroring `shSError M`. -/
@[expose]
def ProfSError {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) : Prop :=
  (∃ p, ProfLocalSErr P p) ∨
  (¬ ∀ p1 p2, ProfActiveNonC7 P p1 → ProfActiveNonC7 P p2 → p1 = p2) ∨
  (¬ ∀ p1 p2, ProfC7 P p1 → ProfC7 P p2 → p1 = p2) ∨
  ((∃ p, ProfC7 P p) ∧ ∃ p, ProfC36 P p) ∨
  (((∃ p, ProfC7 P p) ∧ ∃ p, ProfC12 P p) ∧ ∃ p, ProfMidAny P p) ∨
  (∃ (k : ℕ) (hk : k < M.trans.length),
    (∃ p, ProfC7 P p ∧ 1 ≤ (P.getS p (M.numStates + k)).val) ∧
    (∃ p, ProfC12 P p ∧ ¬ 1 ≤ (P.getS p M.trans[k].dst).val)) ∨
  (((¬ ∃ p, ProfC8 P p) ∧ ¬ ∃ p, ProfC7 P p) ∧
    ∃ p, ProfC12 P p ∧ ¬ 1 ≤ (P.getS p M.initState).val) ∨
  (¬ ∀ p1 p2, ProfMidAny P p1 → ProfMidAny P p2 → p1 = p2) ∨
  (((∃ p, ProfMidAny P p) ∧ ¬ ∃ p, ProfC37 P p) ∧
    ((∃ p, ProfActiveCtrl P p) ∨ ¬ ∃ p, ProfC8 P p)) ∨
  (((∃ p, ProfC37 P p ∧ ProfHasTrOp P (.zero false) p) ∧
      ((∃ p, ProfMidAny P p) ∨ ∃ p, ProfONE P false p)) ∨
   ((∃ p, ProfC37 P p ∧ ProfHasTrOp P (.zero true) p) ∧
      ((∃ p, ProfMidAny P p) ∨ ∃ p, ProfONE P true p)) ∨
   ((∃ p, ProfC37 P p ∧ ProfHasTrOp P (.inc false) p) ∧
      ∃ p, ProfMidInc P true p ∨ ProfMidDec P false p ∨ ProfMidDec P true p) ∨
   ((∃ p, ProfC37 P p ∧ ProfHasTrOp P (.inc true) p) ∧
      ∃ p, ProfMidInc P false p ∨ ProfMidDec P false p ∨ ProfMidDec P true p) ∨
   ((∃ p, ProfC37 P p ∧ ProfHasTrOp P (.dec false) p) ∧
      ∃ p, ProfMidDec P true p ∨ ProfMidInc P false p ∨ ProfMidInc P true p) ∨
   ((∃ p, ProfC37 P p ∧ ProfHasTrOp P (.dec true) p) ∧
      ∃ p, ProfMidDec P false p ∨ ProfMidInc P false p ∨ ProfMidInc P true p)) ∨
  ((∃ p, ProfC7 P p) ∧ ∃ p, ProfIs1 P p ∨ ProfIs2 P p)

/-- Pure profile Environment-turn predicate mirroring `shETurn M`. -/
@[expose]
def ProfETurn {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) : Prop :=
  (∃ p, ProfC1 P p) ∨
  ((∃ p, ProfC7 P p) ∧ ∃ p, ProfC2 P p) ∨
  (∃ p, ProfC3 P p ∧ ProfHasTrZero P p) ∨
  ((∃ p, ProfC3 P p ∧ ProfHasTrIncDec P p) ∧ ∃ p, ProfIs1 P p) ∨
  ((∃ p, ProfC5 P p) ∧
    ((∃ p, ProfC5 P p ∧ ProfHasTrZero P p) ∨ ∃ p, ProfIs1 P p ∨ ProfIs3 P p)) ∨
  ((∃ p, ProfC7 P p) ∧ ∃ p, ProfIs3 P p)

/-- Pure profile halted predicate mirroring `shHalted M`. -/
@[expose]
def ProfHalted {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) : Prop :=
  ∃ p, ProfC2 P p ∧ 1 ≤ (P.getS p M.haltState).val

/-- Pure profile winning condition equivalent to `w.Models (phiShared M)` (when `0 < nSE`). -/
@[expose]
def ProfWin {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) : Prop :=
  ¬ ProfSError P ∧ (ProfEError P ∨ ProfETurn P ∨ ProfHalted P)


theorem SharedProfile.getS_eq {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE)
    (a : ℕ) : P.getS p a = if h : a < shAS M then P.cntS p ⟨a, h⟩ else 0 := rfl

theorem SharedProfile.getE_eq {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE)
    (b : ℕ) : P.getE p b = if h : b < 8 then P.cntE p ⟨b, h⟩ else 0 := rfl

/-- Decidability of `ProfC8`. -/
instance instDecidableProfC8 {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    Decidable (ProfC8 P p) := by
  unfold ProfC8; infer_instance

/-- Decidability of `ProfONE`. -/
instance instDecidableProfONE {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE)
    (c : Bool) (p : Fin nSE) : Decidable (ProfONE P c p) := by
  unfold ProfONE ProfCntState; infer_instance

theorem profCntState_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool)
    (x1 y1 x2 y2 : Fin 3) (p : Fin nSE) :
    ProfCntState P c x1 y1 x2 y2 p ↔
      P.getS p (shA1 M c) = x1 ∧ P.getE p (shB1 c) = y1 ∧
      P.getS p (shA2 M c) = x2 ∧ P.getE p (shB2 c) = y2 := Iff.rfl

theorem profINC1_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool)
    (p : Fin nSE) :
    ProfINC1 P c p ↔ ProfCntState P c 1 0 0 0 p := Iff.rfl

theorem profINC2_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool)
    (p : Fin nSE) :
    ProfINC2 P c p ↔ ProfCntState P c 1 1 0 0 p := Iff.rfl

theorem profINC3_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool)
    (p : Fin nSE) :
    ProfINC3 P c p ↔ ProfCntState P c 1 1 1 0 p := Iff.rfl

theorem profONE_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool) (p : Fin nSE)
    :
    ProfONE P c p ↔ ProfCntState P c 1 1 1 1 p := Iff.rfl

theorem profDEC1_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool)
    (p : Fin nSE) :
    ProfDEC1 P c p ↔ ProfCntState P c 2 1 1 1 p := Iff.rfl

theorem profDEC2_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool)
    (p : Fin nSE) :
    ProfDEC2 P c p ↔ ProfCntState P c 2 2 1 1 p := Iff.rfl

theorem profDEC3_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool)
    (p : Fin nSE) :
    ProfDEC3 P c p ↔ ProfCntState P c 2 2 2 1 p := Iff.rfl

theorem profMidInc_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool)
    (p : Fin nSE) :
    ProfMidInc P c p ↔ ProfINC1 P c p ∨ ProfINC2 P c p ∨ ProfINC3 P c p := Iff.rfl

theorem profMidDec_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool)
    (p : Fin nSE) :
    ProfMidDec P c p ↔ ProfDEC1 P c p ∨ ProfDEC2 P c p ∨ ProfDEC3 P c p := Iff.rfl

theorem profMidAny_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfMidAny P p ↔
      (ProfMidInc P false p ∨ ProfMidInc P true p) ∨ (ProfMidDec P false p ∨ ProfMidDec P true p) :=
  Iff.rfl

theorem profIs1_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfIs1 P p ↔
      (ProfINC1 P false p ∨ ProfINC1 P true p) ∨ (ProfDEC1 P false p ∨ ProfDEC1 P true p) := Iff.rfl

theorem profIs2_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfIs2 P p ↔
      (ProfINC2 P false p ∨ ProfINC2 P true p) ∨ (ProfDEC2 P false p ∨ ProfDEC2 P true p) := Iff.rfl

theorem profIs3_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfIs3 P p ↔
      (ProfINC3 P false p ∨ ProfINC3 P true p) ∨ (ProfDEC3 P false p ∨ ProfDEC3 P true p) := Iff.rfl

theorem profHasSt_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfHasSt P p ↔ ∃ q < M.numStates, 1 ≤ (P.getS p q).val := Iff.rfl

theorem profHasTr_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfHasTr P p ↔ ∃ k < M.trans.length, 1 ≤ (P.getS p (M.numStates + k)).val := Iff.rfl

theorem profHasTrOp_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (op : MinskyOp)
    (p : Fin nSE) :
    ProfHasTrOp P op p ↔
      ∃ (k : ℕ) (hk : k < M.trans.length),
        M.trans[k].op = op ∧ 1 ≤ (P.getS p (M.numStates + k)).val :=
  Iff.rfl

theorem profHasTrIncDec_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfHasTrIncDec P p ↔
      (ProfHasTrOp P (.inc false) p ∨ ProfHasTrOp P (.inc true) p) ∨
      (ProfHasTrOp P (.dec false) p ∨ ProfHasTrOp P (.dec true) p) := Iff.rfl

theorem profHasTrZero_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfHasTrZero P p ↔ ProfHasTrOp P (.zero false) p ∨ ProfHasTrOp P (.zero true) p := Iff.rfl

theorem profHasSysCtrl_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfHasSysCtrl P p ↔
      (ProfHasSt P p ∨ ProfHasTr P p) ∨
        (1 ≤ (P.getS p (shSAck M)).val ∨ 1 ≤ (P.getS p (shSFin M)).val) :=
  Iff.rfl

theorem profHasEnvCtrl_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfHasEnvCtrl P p ↔
      (1 ≤ (P.getE p shESt).val ∨ 1 ≤ (P.getE p shETr).val) ∨
      (1 ≤ (P.getE p shEAck).val ∨ 1 ≤ (P.getE p shEFin).val) := Iff.rfl

theorem profHasSysCnt_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool)
    (p : Fin nSE) :
    ProfHasSysCnt P c p ↔ 1 ≤ (P.getS p (shA1 M c)).val ∨ 1 ≤ (P.getS p (shA2 M c)).val := Iff.rfl

theorem profHasEnvCnt_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (c : Bool)
    (p : Fin nSE) :
    ProfHasEnvCnt P c p ↔ 1 ≤ (P.getE p (shB1 c)).val ∨ 1 ≤ (P.getE p (shB2 c)).val := Iff.rfl

theorem profLocalSErr_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfLocalSErr P p ↔
      (((ProfHasSysCtrl P p ∧ ProfHasSysCnt P false p) ∨
      (ProfHasSysCtrl P p ∧ ProfHasSysCnt P true p)) ∨
      (ProfHasSysCnt P false p ∧ ProfHasSysCnt P true p)) ∨
      ((∃ q1 < M.numStates, ∃ q2 < M.numStates, q1 ≠ q2 ∧
      1 ≤ (P.getS p q1).val ∧ 1 ≤ (P.getS p q2).val) ∨
      (∃ k1 < M.trans.length, ∃ k2 < M.trans.length, k1 ≠ k2 ∧
      1 ≤ (P.getS p (M.numStates + k1)).val ∧ 1 ≤ (P.getS p (M.numStates + k2)).val) ∨
      (∃ (k : ℕ) (hk : k < M.trans.length), 1 ≤ (P.getS p (M.numStates + k)).val ∧
      (¬ 1 ≤ (P.getS p M.trans[k].src).val ∨ ¬ 1 ≤ (P.getE p shESt).val)) ∨
      (1 ≤ (P.getS p (shSAck M)).val ∧ (¬ ProfHasTr P p ∨ ¬ 1 ≤ (P.getE p shETr).val)) ∨
      (1 ≤ (P.getS p (shSFin M)).val ∧
      (¬ 1 ≤ (P.getS p (shSAck M)).val ∨ ¬ 1 ≤ (P.getE p shEAck).val))) ∨
      ((2 ≤ (P.getS p (shA1 M false)).val ∧ ¬ 1 ≤ (P.getE p (shB2 false)).val) ∨
      (1 ≤ (P.getS p (shA2 M false)).val ∧ ¬ 1 ≤ (P.getE p (shB1 false)).val) ∨
      (2 ≤ (P.getS p (shA2 M false)).val ∧ ¬ 2 ≤ (P.getE p (shB1 false)).val)) ∨
      ((2 ≤ (P.getS p (shA1 M true)).val ∧ ¬ 1 ≤ (P.getE p (shB2 true)).val) ∨
      (1 ≤ (P.getS p (shA2 M true)).val ∧ ¬ 1 ≤ (P.getE p (shB1 true)).val) ∨
      (2 ≤ (P.getS p (shA2 M true)).val ∧ ¬ 2 ≤ (P.getE p (shB1 true)).val)) := Iff.rfl

theorem profLocalEErr_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfLocalEErr P p ↔
      (((ProfHasEnvCtrl P p ∧ ¬ ProfHasSysCtrl P p) ∨
      (ProfHasEnvCnt P false p ∧ ¬ ProfHasSysCnt P false p)) ∨
      (ProfHasEnvCnt P true p ∧ ¬ ProfHasSysCnt P true p)) ∨
      ((1 ≤ (P.getE p shESt).val ∧ ¬ ProfHasSt P p) ∨
      (1 ≤ (P.getE p shETr).val ∧ ¬ ProfHasTr P p) ∨
      (1 ≤ (P.getE p shEAck).val ∧ ¬ 1 ≤ (P.getS p (shSAck M)).val) ∨
      (1 ≤ (P.getE p shEFin).val ∧ ¬ 1 ≤ (P.getS p (shSFin M)).val)) ∨
      ((1 ≤ (P.getE p (shB1 false)).val ∧ ¬ 1 ≤ (P.getS p (shA1 M false)).val) ∨
      (2 ≤ (P.getE p (shB1 false)).val ∧ ¬ 2 ≤ (P.getS p (shA1 M false)).val) ∨
      (1 ≤ (P.getE p (shB2 false)).val ∧ ¬ 1 ≤ (P.getS p (shA2 M false)).val) ∨
      (2 ≤ (P.getE p (shB2 false)).val ∧ ¬ 2 ≤ (P.getS p (shA2 M false)).val)) ∨
      ((1 ≤ (P.getE p (shB1 true)).val ∧ ¬ 1 ≤ (P.getS p (shA1 M true)).val) ∨
      (2 ≤ (P.getE p (shB1 true)).val ∧ ¬ 2 ≤ (P.getS p (shA1 M true)).val) ∨
      (1 ≤ (P.getE p (shB2 true)).val ∧ ¬ 1 ≤ (P.getS p (shA2 M true)).val) ∨
      (2 ≤ (P.getE p (shB2 true)).val ∧ ¬ 2 ≤ (P.getS p (shA2 M true)).val)) := Iff.rfl

theorem profC1_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfC1 P p ↔ ProfHasSt P p ∧ ¬ 1 ≤ (P.getE p shESt).val := Iff.rfl

theorem profC2_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfC2 P p ↔ (ProfHasSt P p ∧ 1 ≤ (P.getE p shESt).val) ∧ ¬ ProfHasTr P p := Iff.rfl

theorem profC3_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfC3 P p ↔ ProfHasTr P p ∧ ¬ 1 ≤ (P.getE p shETr).val := Iff.rfl

theorem profC4_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfC4 P p ↔ 1 ≤ (P.getE p shETr).val ∧ ¬ 1 ≤ (P.getS p (shSAck M)).val := Iff.rfl

theorem profC5_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfC5 P p ↔ 1 ≤ (P.getS p (shSAck M)).val ∧ ¬ 1 ≤ (P.getE p shEAck).val := Iff.rfl

theorem profC6_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfC6 P p ↔ 1 ≤ (P.getE p shEAck).val ∧ ¬ 1 ≤ (P.getS p (shSFin M)).val := Iff.rfl

theorem profC7_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfC7 P p ↔ 1 ≤ (P.getS p (shSFin M)).val ∧ ¬ 1 ≤ (P.getE p shEFin).val := Iff.rfl

theorem profC8_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfC8 P p ↔ 1 ≤ (P.getE p shEFin).val := Iff.rfl

theorem profActiveCtrl_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfActiveCtrl P p ↔ ProfHasSysCtrl P p ∧ ¬ 1 ≤ (P.getE p shEFin).val := Iff.rfl

theorem profActiveNonC7_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfActiveNonC7 P p ↔ ProfHasSysCtrl P p ∧ ¬ 1 ≤ (P.getS p (shSFin M)).val := Iff.rfl

theorem profC12_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfC12 P p ↔ ProfHasSt P p ∧ ¬ ProfHasTr P p := Iff.rfl

theorem profC36_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfC36 P p ↔ ProfHasTr P p ∧ ¬ 1 ≤ (P.getS p (shSFin M)).val := Iff.rfl

theorem profC37_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) (p : Fin nSE) :
    ProfC37 P p ↔ ProfHasTr P p ∧ ¬ 1 ≤ (P.getE p shEFin).val := Iff.rfl

theorem profEError_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) :
    ProfEError P ↔
      (∃ p, ProfLocalEErr P p) ∨
      ((∃ p, ProfC8 P p) ∧ ¬ ∃ p, ProfActiveCtrl P p) ∨
      ((∃ p, ProfC4 P p ∧ ProfHasTrIncDec P p) ∧ ¬ ∃ p, ProfMidAny P p) ∨
      ((∃ p, ProfC3 P p ∨ ProfC4 P p) ∧ ∃ p, ProfIs2 P p) ∨
      ((∃ p, ProfC6 P p) ∧ ∃ p, ProfIs1 P p ∨ ProfIs2 P p) ∨
      ((∃ p, (ProfC5 P p ∨ ProfC6 P p) ∧ ProfHasTrIncDec P p) ∧ ¬ ∃ p, ProfMidAny P p) := Iff.rfl

theorem profSError_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) :
    ProfSError P ↔
      (∃ p, ProfLocalSErr P p) ∨
      (¬ ∀ p1 p2, ProfActiveNonC7 P p1 → ProfActiveNonC7 P p2 → p1 = p2) ∨
      (¬ ∀ p1 p2, ProfC7 P p1 → ProfC7 P p2 → p1 = p2) ∨
      ((∃ p, ProfC7 P p) ∧ ∃ p, ProfC36 P p) ∨
      (((∃ p, ProfC7 P p) ∧ ∃ p, ProfC12 P p) ∧ ∃ p, ProfMidAny P p) ∨
      (∃ (k : ℕ) (hk : k < M.trans.length),
      (∃ p, ProfC7 P p ∧ 1 ≤ (P.getS p (M.numStates + k)).val) ∧
      (∃ p, ProfC12 P p ∧ ¬ 1 ≤ (P.getS p M.trans[k].dst).val)) ∨
      (((¬ ∃ p, ProfC8 P p) ∧ ¬ ∃ p, ProfC7 P p) ∧
      ∃ p, ProfC12 P p ∧ ¬ 1 ≤ (P.getS p M.initState).val) ∨
      (¬ ∀ p1 p2, ProfMidAny P p1 → ProfMidAny P p2 → p1 = p2) ∨
      (((∃ p, ProfMidAny P p) ∧ ¬ ∃ p, ProfC37 P p) ∧
      ((∃ p, ProfActiveCtrl P p) ∨ ¬ ∃ p, ProfC8 P p)) ∨
      (((∃ p, ProfC37 P p ∧ ProfHasTrOp P (.zero false) p) ∧
      ((∃ p, ProfMidAny P p) ∨ ∃ p, ProfONE P false p)) ∨
      ((∃ p, ProfC37 P p ∧ ProfHasTrOp P (.zero true) p) ∧
      ((∃ p, ProfMidAny P p) ∨ ∃ p, ProfONE P true p)) ∨
      ((∃ p, ProfC37 P p ∧ ProfHasTrOp P (.inc false) p) ∧
      ∃ p, ProfMidInc P true p ∨ ProfMidDec P false p ∨ ProfMidDec P true p) ∨
      ((∃ p, ProfC37 P p ∧ ProfHasTrOp P (.inc true) p) ∧
      ∃ p, ProfMidInc P false p ∨ ProfMidDec P false p ∨ ProfMidDec P true p) ∨
      ((∃ p, ProfC37 P p ∧ ProfHasTrOp P (.dec false) p) ∧
      ∃ p, ProfMidDec P true p ∨ ProfMidInc P false p ∨ ProfMidInc P true p) ∨
      ((∃ p, ProfC37 P p ∧ ProfHasTrOp P (.dec true) p) ∧
      ∃ p, ProfMidDec P false p ∨ ProfMidInc P false p ∨ ProfMidInc P true p)) ∨
      ((∃ p, ProfC7 P p) ∧ ∃ p, ProfIs1 P p ∨ ProfIs2 P p) := Iff.rfl

theorem profETurn_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) :
    ProfETurn P ↔
      (∃ p, ProfC1 P p) ∨
      ((∃ p, ProfC7 P p) ∧ ∃ p, ProfC2 P p) ∨
      (∃ p, ProfC3 P p ∧ ProfHasTrZero P p) ∨
      ((∃ p, ProfC3 P p ∧ ProfHasTrIncDec P p) ∧ ∃ p, ProfIs1 P p) ∨
      ((∃ p, ProfC5 P p) ∧
      ((∃ p, ProfC5 P p ∧ ProfHasTrZero P p) ∨ ∃ p, ProfIs1 P p ∨ ProfIs3 P p)) ∨
      ((∃ p, ProfC7 P p) ∧ ∃ p, ProfIs3 P p) := Iff.rfl

theorem profHalted_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) :
    ProfHalted P ↔ ∃ p, ProfC2 P p ∧ 1 ≤ (P.getS p M.haltState).val := Iff.rfl

theorem profWin_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE) :
    ProfWin P ↔ ¬ ProfSError P ∧ (ProfEError P ∨ ProfETurn P ∨ ProfHalted P) := Iff.rfl

end Papers.arxiv_2307_04499
