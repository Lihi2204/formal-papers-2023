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

public import CslibFrontier.Logics.FirstOrder.Raw.Basic
public import CslibFrontier.Logics.FirstOrder.Raw.Primrec
public import CslibFrontier.Logics.FirstOrder.Raw.Sentence
public import Mathlib.Computability.RE

import Mathlib.Tactic.Tauto

/-!
# Data words, first-order logic, and reactive synthesis

Core definitions for the formalization of *First order synthesis for data words revisited*
(Julien Grange and Mathieu Lehaut, `arXiv:2307.04499`, Section 2).

## Main definitions

* `DataWord`: finite or infinite sequence of events over partitioned/shared processes.
* `Dom`: relational structure domain of a data word (positions together with all processes).
* `realizeOpt`: Tarski satisfaction of `Cslib.Logic.FO.RawFormula` on `DataWord` structures,
  handling both nonempty and empty domains and coinciding with `RawFormula.Realize` on nonempty
  domains.
* `IsFOeq`, `IsFOtwoeq`, `IsFOtwoeqord`, `IsFOtwoeqplusone`, `IsFOtwoall`: syntactic fragments
  of first-order logic over data words.
* `Strategy`, `Compatible`, `Fair`, `IsWinning`, `HasPartWin`, `HasSharedWin`: two-player
  reactive synthesis games on data words.
* `PartSynth`, `SharedSynth`: the partitioned and shared synthesis decision problems.
-/

public section

namespace Papers.arxiv_2307_04499

open Cslib.Logic.FO

/-! ### Events and data words -/

/-- A System event `(a, p)` consists of a System action `a : Fin aS` performed on a process
owned by System (`Fin nS`) or shared (`Fin nSE`). -/
abbrev SysEvent (aS nS nSE : ℕ) : Type := Fin aS × (Fin nS ⊕ Fin nSE)

/-- An Environment event `(a, p)` consists of an Environment action `a : Fin aE` performed on a
process owned by Environment (`Fin nE`) or shared (`Fin nSE`). -/
abbrev EnvEvent (aE nE nSE : ℕ) : Type := Fin aE × (Fin nE ⊕ Fin nSE)

/-- An event in the alphabet `Σ = Σ_S ∪ Σ_E`. -/
abbrev Event (aS aE nS nE nSE : ℕ) : Type :=
  SysEvent aS nS nSE ⊕ EnvEvent aE nE nSE

/-- A process identifier in `ℙ = ℙ_S ∪ ℙ_E ∪ ℙ_SE`. -/
abbrev Proc (nS nE nSE : ℕ) : Type := Fin nS ⊕ Fin nE ⊕ Fin nSE

/-- The process on which an event occurs. -/
def Event.proc {aS aE nS nE nSE : ℕ} : Event aS aE nS nE nSE → Proc nS nE nSE
  | .inl (_, .inl p) => .inl p
  | .inl (_, .inr p) => .inr (.inr p)
  | .inr (_, .inl p) => .inr (.inl p)
  | .inr (_, .inr p) => .inr (.inr p)

@[simp]
theorem Event.proc_inl_inl {aS aE nS nE nSE : ℕ} (a : Fin aS) (p : Fin nS) :
    Event.proc (aS := aS) (aE := aE) (nS := nS) (nE := nE) (nSE := nSE)
      (.inl (a, .inl p)) = .inl p := by rfl

@[simp]
theorem Event.proc_inl_inr {aS aE nS nE nSE : ℕ} (a : Fin aS) (p : Fin nSE) :
    Event.proc (aS := aS) (aE := aE) (nS := nS) (nE := nE) (nSE := nSE)
      (.inl (a, .inr p)) = .inr (.inr p) := by rfl

@[simp]
theorem Event.proc_inr_inl {aS aE nS nE nSE : ℕ} (a : Fin aE) (p : Fin nE) :
    Event.proc (aS := aS) (aE := aE) (nS := nS) (nE := nE) (nSE := nSE)
      (.inr (a, .inl p)) = .inr (.inl p) := by rfl

@[simp]
theorem Event.proc_inr_inr {aS aE nS nE nSE : ℕ} (a : Fin aE) (p : Fin nSE) :
    Event.proc (aS := aS) (aE := aE) (nS := nS) (nE := nE) (nSE := nSE)
      (.inr (a, .inr p)) = .inr (.inr p) := by rfl

/-- A finite or infinite data word over `Event aS aE nS nE nSE`. -/
inductive DataWord (aS aE nS nE nSE : ℕ) : Type
  /-- A finite data word. -/
  | fin (l : List (Event aS aE nS nE nSE)) : DataWord aS aE nS nE nSE
  /-- An infinite data word. -/
  | inf (f : ℕ → Event aS aE nS nE nSE) : DataWord aS aE nS nE nSE

namespace DataWord

variable {aS aE nS nE nSE : ℕ}

/-- The type of valid position indices in a data word. -/
@[expose] def Pos : DataWord aS aE nS nE nSE → Type
  | .fin l => Fin l.length
  | .inf _ => ℕ

@[simp]
theorem pos_fin (l : List (Event aS aE nS nE nSE)) :
    (DataWord.fin l).Pos = Fin l.length := rfl

@[simp]
theorem pos_inf (f : ℕ → Event aS aE nS nE nSE) :
    (DataWord.inf f).Pos = ℕ := rfl

/-- The numerical index of a position. -/
def posIdx : {w : DataWord aS aE nS nE nSE} → w.Pos → ℕ
  | .fin _, i => i.val
  | .inf _, i => i

@[simp]
theorem posIdx_fin (l : List (Event aS aE nS nE nSE)) (i : Fin l.length) :
    posIdx (w := .fin l) i = i.val := by rfl

@[simp]
theorem posIdx_inf (f : ℕ → Event aS aE nS nE nSE) (i : ℕ) :
    posIdx (w := .inf f) i = i := by rfl

/-- The event at a position of a data word. -/
def eventAt : (w : DataWord aS aE nS nE nSE) → w.Pos → Event aS aE nS nE nSE
  | .fin l, i => l[i.val]
  | .inf f, i => f i

@[simp]
theorem eventAt_fin (l : List (Event aS aE nS nE nSE)) (i : Fin l.length) :
    (DataWord.fin l).eventAt i = l[i.val] := by rfl

@[simp]
theorem eventAt_inf (f : ℕ → Event aS aE nS nE nSE) (i : ℕ) :
    (DataWord.inf f).eventAt i = f i := by rfl

/-- The finite prefix of length `k` of a data word. -/
def takePrefix : DataWord aS aE nS nE nSE → ℕ → List (Event aS aE nS nE nSE)
  | .fin l, k => l.take k
  | .inf f, k => (List.range k).map f

@[simp]
theorem takePrefix_fin (l : List (Event aS aE nS nE nSE)) (k : ℕ) :
    (DataWord.fin l).takePrefix k = l.take k := by rfl

@[simp]
theorem takePrefix_inf (f : ℕ → Event aS aE nS nE nSE) (k : ℕ) :
    (DataWord.inf f).takePrefix k = (List.range k).map f := by rfl

@[simp]
theorem posIdx_injective {w : DataWord aS aE nS nE nSE} :
    Function.Injective (posIdx (w := w)) := by
  cases w with
  | fin l => intro i j h; exact Fin.ext h
  | inf f => intro i j h; exact h

/-- The domain of the first-order structure associated with `w`: all positions together with all
processes in `ℙ = ℙ_S ∪ ℙ_E ∪ ℙ_SE`. -/
abbrev Dom (w : DataWord aS aE nS nE nSE) : Type := w.Pos ⊕ Proc nS nE nSE

/-- The process associated with an element of `w.Dom`. -/
def domProc {w : DataWord aS aE nS nE nSE} : w.Dom → Proc nS nE nSE
  | .inl i => (w.eventAt i).proc
  | .inr p => p

@[simp]
theorem domProc_inl {w : DataWord aS aE nS nE nSE} (i : w.Pos) :
    w.domProc (.inl i) = (w.eventAt i).proc := by rfl

@[simp]
theorem domProc_inr {w : DataWord aS aE nS nE nSE} (p : Proc nS nE nSE) :
    w.domProc (.inr p) = p := by rfl

/-- Relation symbol for same-process equivalence `~`. -/
def relSim : ℕ := 0

/-- Relation symbol for strict linear order `<` on positions. -/
def relLt : ℕ := 1

/-- Relation symbol for the successor relation `x = y + 1` on positions. -/
def relSucc : ℕ := 2

/-- Relation symbol for System processes `ℙ_S`. -/
def relProcS : ℕ := 3

/-- Relation symbol for Environment processes `ℙ_E`. -/
def relProcE : ℕ := 4

/-- Relation symbol for shared processes `ℙ_SE`. -/
def relProcSE : ℕ := 5

/-- Relation symbol for System action `a`. -/
def relActS (a : ℕ) : ℕ := 6 + 2 * a

/-- Relation symbol for Environment action `a`. -/
def relActE (a : ℕ) : ℕ := 7 + 2 * a

theorem relSim_eq : relSim = 0 := by rfl

theorem relLt_eq : relLt = 1 := by rfl

theorem relSucc_eq : relSucc = 2 := by rfl

theorem relProcS_eq : relProcS = 3 := by rfl

theorem relProcE_eq : relProcE = 4 := by rfl

theorem relProcSE_eq : relProcSE = 5 := by rfl

theorem relActS_eq (a : ℕ) : relActS a = 6 + 2 * a := by rfl

theorem relActE_eq (a : ℕ) : relActE a = 7 + 2 * a := by rfl

/-- Relation interpretation of a data word `w` on its domain `w.Dom`. -/
def interp (w : DataWord aS aE nS nE nSE) (r : ℕ) (xs : List w.Dom) : Prop :=
  if r = relSim then
    match xs with
    | [x, y] => w.domProc x = w.domProc y
    | _ => False
  else if r = relLt then
    match xs with
    | [.inl i, .inl j] => posIdx i < posIdx j
    | _ => False
  else if r = relSucc then
    match xs with
    | [.inl i, .inl j] => posIdx i = posIdx j + 1
    | _ => False
  else if r = relProcS then
    match xs with
    | [.inr (.inl _)] => True
    | _ => False
  else if r = relProcE then
    match xs with
    | [.inr (.inr (.inl _))] => True
    | _ => False
  else if r = relProcSE then
    match xs with
    | [.inr (.inr (.inr _))] => True
    | _ => False
  else if (r - 6) % 2 = 0 then
    match xs with
    | [.inl i] => ∃ (a : Fin aS) (p : Fin nS ⊕ Fin nSE),
        w.eventAt i = .inl (a, p) ∧ a.val = (r - 6) / 2
    | _ => False
  else
    match xs with
    | [.inl i] => ∃ (a : Fin aE) (p : Fin nE ⊕ Fin nSE),
        w.eventAt i = .inr (a, p) ∧ a.val = (r - 6) / 2
    | _ => False

@[simp]
theorem interp_sim (w : DataWord aS aE nS nE nSE) (x y : w.Dom) :
    w.interp relSim [x, y] ↔ w.domProc x = w.domProc y := by
  simp [interp, relSim]

@[simp]
theorem interp_lt_inl (w : DataWord aS aE nS nE nSE) (i j : w.Pos) :
    w.interp relLt [.inl i, .inl j] ↔ posIdx i < posIdx j := by
  simp [interp, relSim, relLt]

@[simp]
theorem interp_lt_inr_left (w : DataWord aS aE nS nE nSE) (p : Proc nS nE nSE) (y : w.Dom) :
    w.interp relLt [.inr p, y] ↔ False := by
  simp [interp, relSim, relLt]

@[simp]
theorem interp_lt_inr_right (w : DataWord aS aE nS nE nSE) (x : w.Dom) (p : Proc nS nE nSE) :
    w.interp relLt [x, .inr p] ↔ False := by
  cases x <;> simp [interp, relSim, relLt]

@[simp]
theorem interp_succ_inl (w : DataWord aS aE nS nE nSE) (i j : w.Pos) :
    w.interp relSucc [.inl i, .inl j] ↔ posIdx i = posIdx j + 1 := by
  simp [interp, relSim, relLt, relSucc]

@[simp]
theorem interp_succ_inr_left (w : DataWord aS aE nS nE nSE) (p : Proc nS nE nSE) (y : w.Dom) :
    w.interp relSucc [.inr p, y] ↔ False := by
  simp [interp, relSim, relLt, relSucc]

@[simp]
theorem interp_succ_inr_right (w : DataWord aS aE nS nE nSE) (x : w.Dom) (p : Proc nS nE nSE) :
    w.interp relSucc [x, .inr p] ↔ False := by
  cases x <;> simp [interp, relSim, relLt, relSucc]

@[simp]
theorem interp_procS (w : DataWord aS aE nS nE nSE) (x : w.Dom) :
    w.interp relProcS [x] ↔ ∃ p : Fin nS, x = .inr (.inl p) := by
  cases x with
  | inl _ => simp [interp, relSim, relLt, relSucc, relProcS]
  | inr p =>
    cases p with
    | inl p => simp [interp, relSim, relLt, relSucc, relProcS]
    | inr p => cases p <;> simp [interp, relSim, relLt, relSucc, relProcS]

@[simp]
theorem interp_procE (w : DataWord aS aE nS nE nSE) (x : w.Dom) :
    w.interp relProcE [x] ↔ ∃ p : Fin nE, x = .inr (.inr (.inl p)) := by
  cases x with
  | inl _ => simp [interp, relSim, relLt, relSucc, relProcS, relProcE]
  | inr p =>
    cases p with
    | inl _ => simp [interp, relSim, relLt, relSucc, relProcS, relProcE]
    | inr p => cases p <;> simp [interp, relSim, relLt, relSucc, relProcS, relProcE]

@[simp]
theorem interp_procSE (w : DataWord aS aE nS nE nSE) (x : w.Dom) :
    w.interp relProcSE [x] ↔ ∃ p : Fin nSE, x = .inr (.inr (.inr p)) := by
  cases x with
  | inl _ => simp [interp, relSim, relLt, relSucc, relProcS, relProcE, relProcSE]
  | inr p =>
    cases p with
    | inl _ => simp [interp, relSim, relLt, relSucc, relProcS, relProcE, relProcSE]
    | inr p => cases p <;> simp [interp, relSim, relLt, relSucc, relProcS, relProcE, relProcSE]

@[simp]
theorem interp_actS (w : DataWord aS aE nS nE nSE) (a : ℕ) (x : w.Dom) :
    w.interp (relActS a) [x] ↔
      ∃ i : w.Pos, x = .inl i ∧ ∃ (a' : Fin aS) (p : Fin nS ⊕ Fin nSE),
        w.eventAt i = .inl (a', p) ∧ a'.val = a := by
  have h0 : relActS a ≠ relSim := by unfold relActS relSim; omega
  have h1 : relActS a ≠ relLt := by unfold relActS relLt; omega
  have h2 : relActS a ≠ relSucc := by unfold relActS relSucc; omega
  have h3 : relActS a ≠ relProcS := by unfold relActS relProcS; omega
  have h4 : relActS a ≠ relProcE := by unfold relActS relProcE; omega
  have h5 : relActS a ≠ relProcSE := by unfold relActS relProcSE; omega
  have hmod : (relActS a - 6) % 2 = 0 := by unfold relActS; omega
  have hdiv : (relActS a - 6) / 2 = a := by unfold relActS; omega
  cases x with
  | inl i =>
    simp [interp, h0, h1, h2, h3, h4, h5, hmod, hdiv]
  | inr p =>
    simp [interp, h0, h1, h2, h3, h4, h5, hmod]

@[simp]
theorem interp_actE (w : DataWord aS aE nS nE nSE) (a : ℕ) (x : w.Dom) :
    w.interp (relActE a) [x] ↔
      ∃ i : w.Pos, x = .inl i ∧ ∃ (a' : Fin aE) (p : Fin nE ⊕ Fin nSE),
        w.eventAt i = .inr (a', p) ∧ a'.val = a := by
  have h0 : relActE a ≠ relSim := by unfold relActE relSim; omega
  have h1 : relActE a ≠ relLt := by unfold relActE relLt; omega
  have h2 : relActE a ≠ relSucc := by unfold relActE relSucc; omega
  have h3 : relActE a ≠ relProcS := by unfold relActE relProcS; omega
  have h4 : relActE a ≠ relProcE := by unfold relActE relProcE; omega
  have h5 : relActE a ≠ relProcSE := by unfold relActE relProcSE; omega
  have hmod : ¬ ((relActE a - 6) % 2 = 0) := by unfold relActE; omega
  have hdiv : (relActE a - 6) / 2 = a := by unfold relActE; omega
  cases x with
  | inl i =>
    simp [interp, h0, h1, h2, h3, h4, h5, hmod, hdiv]
  | inr p =>
    simp [interp, h0, h1, h2, h3, h4, h5, hmod]

end DataWord

/-! ### Satisfaction of first-order formulas (including empty domains) -/

/-- Partial-assignment satisfaction of `RawFormula` in any domain `M` (including empty domains). -/
def realizeOpt {M : Type*} (I : ℕ → List M → Prop) : RawFormula → (ℕ → Option M) → Prop
  | .falsum, _ => False
  | .equal x y, v => ∃ mx my, v x = some mx ∧ v y = some my ∧ mx = my
  | .rel r args, v => ∃ ms : List M, args.map v = ms.map some ∧ I r ms
  | .imp φ ψ, v => realizeOpt I φ v → realizeOpt I ψ v
  | .all x φ, v => ∀ m : M, realizeOpt I φ (Function.update v x (some m))

section RealizeOpt

variable {M : Type*} {I : ℕ → List M → Prop} {v : ℕ → Option M}

@[simp] theorem realizeOpt_falsum : realizeOpt I .falsum v ↔ False := Iff.rfl

@[simp] theorem realizeOpt_equal {x y : ℕ} :
    realizeOpt I (.equal x y) v ↔ ∃ mx my, v x = some mx ∧ v y = some my ∧ mx = my := Iff.rfl

@[simp] theorem realizeOpt_rel {r : ℕ} {args : List ℕ} :
    realizeOpt I (.rel r args) v ↔ ∃ ms : List M, args.map v = ms.map some ∧ I r ms := Iff.rfl

@[simp] theorem realizeOpt_imp {φ ψ : RawFormula} :
    realizeOpt I (.imp φ ψ) v ↔ (realizeOpt I φ v → realizeOpt I ψ v) := Iff.rfl

@[simp] theorem realizeOpt_all {x : ℕ} {φ : RawFormula} :
    realizeOpt I (.all x φ) v ↔ ∀ m : M, realizeOpt I φ (Function.update v x (some m)) := Iff.rfl

@[simp] theorem realizeOpt_neg {φ : RawFormula} :
    realizeOpt I φ.neg v ↔ ¬ realizeOpt I φ v := Iff.rfl

@[simp] theorem realizeOpt_verum : realizeOpt I .verum v ↔ True := by
  simp [RawFormula.verum]

@[simp] theorem realizeOpt_disj {φ ψ : RawFormula} :
    realizeOpt I (.disj φ ψ) v ↔ realizeOpt I φ v ∨ realizeOpt I ψ v := by
  simp only [RawFormula.disj, realizeOpt_imp, realizeOpt_neg]
  tauto

@[simp] theorem realizeOpt_conj {φ ψ : RawFormula} :
    realizeOpt I (.conj φ ψ) v ↔ realizeOpt I φ v ∧ realizeOpt I ψ v := by
  simp only [RawFormula.conj, realizeOpt_imp, realizeOpt_neg]
  tauto

@[simp] theorem realizeOpt_ex {x : ℕ} {φ : RawFormula} :
    realizeOpt I (.ex x φ) v ↔ ∃ m : M, realizeOpt I φ (Function.update v x (some m)) := by
  simp [RawFormula.ex]

@[simp] theorem realizeOpt_iff {φ ψ : RawFormula} :
    realizeOpt I (.iff φ ψ) v ↔ (realizeOpt I φ v ↔ realizeOpt I ψ v) := by
  simp only [RawFormula.iff, realizeOpt_conj, realizeOpt_imp]
  tauto

@[simp] theorem realizeOpt_bigConj {l : List RawFormula} :
    realizeOpt I (.bigConj l) v ↔ ∀ φ ∈ l, realizeOpt I φ v := by
  induction l with
  | nil => simp [RawFormula.bigConj]
  | cons φ l ih => simp [RawFormula.bigConj, ih]

/-- Finite disjunction of a list of formulas. -/
def bigDisj : List RawFormula → RawFormula
  | [] => .falsum
  | φ :: l => .disj φ (bigDisj l)

@[simp] theorem bigDisj_nil : bigDisj [] = .falsum := by rfl

@[simp] theorem bigDisj_cons (φ : RawFormula) (l : List RawFormula) :
    bigDisj (φ :: l) = .disj φ (bigDisj l) := by rfl

@[simp] theorem realizeOpt_bigDisj {l : List RawFormula} :
    realizeOpt I (bigDisj l) v ↔ ∃ φ ∈ l, realizeOpt I φ v := by
  induction l with
  | nil => simp [bigDisj]
  | cons φ l ih => simp [bigDisj, ih]

/-- For a total assignment `some ∘ v`, `realizeOpt` coincides with `RawFormula.Realize`. -/
theorem realizeOpt_comp_some (φ : RawFormula) (v : ℕ → M) :
    realizeOpt I φ (some ∘ v) ↔ φ.Realize I v := by
  induction φ generalizing v with
  | falsum => simp
  | equal x y =>
    simp only [realizeOpt_equal, RawFormula.realize_equal, Function.comp_apply]
    constructor
    · rintro ⟨mx, my, h1, h2, h3⟩
      cases h1; cases h2; exact h3
    · intro h
      exact ⟨v x, v y, rfl, rfl, h⟩
  | rel r args =>
    simp only [realizeOpt_rel, RawFormula.realize_rel]
    constructor
    · rintro ⟨ms, hms, hI⟩
      have hmap : args.map (some ∘ v) = (args.map v).map some := by
        rw [List.map_map]
      rw [hmap] at hms
      have heq : args.map v = ms := List.map_injective_iff.mpr (Option.some_injective M) hms
      rwa [heq]
    · intro hI
      refine ⟨args.map v, ?_, hI⟩
      rw [List.map_map]
  | imp φ ψ ihφ ihψ =>
    simp only [realizeOpt_imp, RawFormula.realize_imp, ihφ, ihψ]
  | all x φ ih =>
    simp only [realizeOpt_all, RawFormula.realize_all]
    constructor <;> intro h m
    · have hupd : Function.update (some ∘ v) x (some m) = some ∘ Function.update v x m := by
        funext z
        by_cases hz : z = x <;> simp [hz]
      rw [← ih, ← hupd]
      exact h m
    · have hupd : Function.update (some ∘ v) x (some m) = some ∘ Function.update v x m := by
        funext z
        by_cases hz : z = x <;> simp [hz]
      rw [hupd, ih]
      exact h m

/-- Satisfaction depends only on the assignment values at free variables. -/
theorem realizeOpt_congr_freeVars (φ : RawFormula) {v₁ v₂ : ℕ → Option M}
    (h : ∀ x ∈ φ.freeVars, v₁ x = v₂ x) :
    realizeOpt I φ v₁ ↔ realizeOpt I φ v₂ := by
  induction φ generalizing v₁ v₂ with
  | falsum => rfl
  | equal x y =>
    have hx : v₁ x = v₂ x := h x (by simp [RawFormula.freeVars])
    have hy : v₁ y = v₂ y := h y (by simp [RawFormula.freeVars])
    simp [realizeOpt, hx, hy]
  | rel r args =>
    have hmap : args.map v₁ = args.map v₂ := List.map_congr_left fun x hx => h x hx
    simp [realizeOpt, hmap]
  | imp φ ψ ihφ ihψ =>
    have h₁ : realizeOpt I φ v₁ ↔ realizeOpt I φ v₂ :=
      ihφ fun x hx => h x (List.mem_append_left _ hx)
    have h₂ : realizeOpt I ψ v₁ ↔ realizeOpt I ψ v₂ :=
      ihψ fun x hx => h x (List.mem_append_right _ hx)
    simp [realizeOpt, h₁, h₂]
  | all x φ ih =>
    simp only [realizeOpt_all]
    refine forall_congr' fun m => ih fun y hy => ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]
      exact h y (RawFormula.mem_freeVars_all.2 ⟨hy, hyx⟩)

/-- Satisfaction of a closed sentence on a data word `w`. -/
def DataWord.Models {aS aE nS nE nSE : ℕ} (w : DataWord aS aE nS nE nSE)
    (φ : RawFormula) : Prop :=
  realizeOpt w.interp φ (fun _ => none)

/-- Unfolding characterization of `DataWord.Models`. -/
theorem DataWord.models_iff {aS aE nS nE nSE : ℕ} (w : DataWord aS aE nS nE nSE)
    (φ : RawFormula) : w.Models φ ↔ realizeOpt w.interp φ (fun _ => none) := by rfl

/-- On a nonempty domain, `DataWord.Models` agrees with `RawFormula.Realize` for sentences. -/
theorem DataWord.models_iff_realize {aS aE nS nE nSE : ℕ} {w : DataWord aS aE nS nE nSE}
    {φ : RawFormula} (hsent : φ.IsSentence) (v : ℕ → w.Dom) :
    w.Models φ ↔ φ.Realize w.interp v := by
  rw [DataWord.Models, ← realizeOpt_comp_some]
  refine realizeOpt_congr_freeVars φ fun x hx => ?_
  rw [RawFormula.IsSentence] at hsent
  rw [hsent] at hx
  cases hx

end RealizeOpt

/-! ### Syntactic fragments of first-order logic on data words -/

/-- Decidable check whether a `(relId, arity)` atom belongs to the data-word vocabulary with
`aS` System actions, `aE` Environment actions, optional `<` (`allowLt`), and optional `+1`
(`allowSucc`). -/
def inVocabBool (aS aE : ℕ) (allowLt allowSucc : Bool) (a : ℕ × ℕ) : Bool :=
  (a.1 == DataWord.relSim && a.2 == 2) ||
  (allowLt && a.1 == DataWord.relLt && a.2 == 2) ||
  (allowSucc && a.1 == DataWord.relSucc && a.2 == 2) ||
  (a.1 == DataWord.relProcS && a.2 == 1) ||
  (a.1 == DataWord.relProcE && a.2 == 1) ||
  (a.1 == DataWord.relProcSE && a.2 == 1) ||
  (a.2 == 1 && 6 ≤ a.1 && (a.1 - 6) % 2 == 0 && (a.1 - 6) / 2 < aS) ||
  (a.2 == 1 && 6 ≤ a.1 && (a.1 - 6) % 2 == 1 && (a.1 - 6) / 2 < aE)

/-- Vocabulary set of `(relId, arity)` pairs for data-word first-order logic. -/
def vocabSet (aS aE : ℕ) (allowLt allowSucc : Bool) : Set (ℕ × ℕ) :=
  {a | inVocabBool aS aE allowLt allowSucc a = true}

/-- Explicit characterization of membership in `vocabSet aS aE allowLt allowSucc`. -/
theorem mem_vocabSet_iff {aS aE : ℕ} {allowLt allowSucc : Bool} {a : ℕ × ℕ} :
    a ∈ vocabSet aS aE allowLt allowSucc ↔
      (a.1 = DataWord.relSim ∧ a.2 = 2) ∨
      (allowLt = true ∧ a.1 = DataWord.relLt ∧ a.2 = 2) ∨
      (allowSucc = true ∧ a.1 = DataWord.relSucc ∧ a.2 = 2) ∨
      (a.1 = DataWord.relProcS ∧ a.2 = 1) ∨
      (a.1 = DataWord.relProcE ∧ a.2 = 1) ∨
      (a.1 = DataWord.relProcSE ∧ a.2 = 1) ∨
      (a.2 = 1 ∧ 6 ≤ a.1 ∧ (a.1 - 6) % 2 = 0 ∧ (a.1 - 6) / 2 < aS) ∨
      (a.2 = 1 ∧ 6 ≤ a.1 ∧ (a.1 - 6) % 2 = 1 ∧ (a.1 - 6) / 2 < aE) := by
  unfold vocabSet inVocabBool
  simp only [Set.mem_ofPred_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    or_assoc, and_assoc]

/-- Explicit characterization of membership in `vocabSet aS aE false false` (`FO[~]`). -/
theorem mem_vocabSet_foeq_iff {aS aE : ℕ} {a : ℕ × ℕ} :
    a ∈ vocabSet aS aE false false ↔
      (a.1 = DataWord.relSim ∧ a.2 = 2) ∨
      (a.1 = DataWord.relProcS ∧ a.2 = 1) ∨
      (a.1 = DataWord.relProcE ∧ a.2 = 1) ∨
      (a.1 = DataWord.relProcSE ∧ a.2 = 1) ∨
      (a.2 = 1 ∧ 6 ≤ a.1 ∧ (a.1 - 6) % 2 = 0 ∧ (a.1 - 6) / 2 < aS) ∨
      (a.2 = 1 ∧ 6 ≤ a.1 ∧ (a.1 - 6) % 2 = 1 ∧ (a.1 - 6) / 2 < aE) := by
  unfold vocabSet inVocabBool
  simp only [Set.mem_ofPred_eq, Bool.false_and, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  tauto

/-- Sentence in `FO[~]` over alphabet `(aS, aE)`. -/
def IsFOeq (aS aE : ℕ) (φ : RawFormula) : Prop :=
  φ.IsSentenceOver (vocabSet aS aE false false)

theorem IsFOeq.isSentence {aS aE : ℕ} {φ : RawFormula} (h : IsFOeq aS aE φ) :
    φ.IsSentence := h.1

theorem IsFOeq.atoms_subset {aS aE : ℕ} {φ : RawFormula} (h : IsFOeq aS aE φ) :
    ∀ a ∈ φ.atoms, a ∈ vocabSet aS aE false false := h.2

/-- Sentence in `FO^2[~]` over alphabet `(aS, aE)`. -/
def IsFOtwoeq (aS aE : ℕ) (φ : RawFormula) : Prop :=
  IsFOeq aS aE φ ∧ φ.varBound ≤ 2

/-- Sentence in `FO^2[~, <]` over alphabet `(aS, aE)`. -/
def IsFOtwoeqord (aS aE : ℕ) (φ : RawFormula) : Prop :=
  φ.IsSentenceOver (vocabSet aS aE true false) ∧ φ.varBound ≤ 2

/-- Sentence in `FO^2[~, +1]` over alphabet `(aS, aE)`. -/
def IsFOtwoeqplusone (aS aE : ℕ) (φ : RawFormula) : Prop :=
  φ.IsSentenceOver (vocabSet aS aE false true) ∧ φ.varBound ≤ 2

/-- Sentence in `FO^2[~, <, +1]` over alphabet `(aS, aE)`. -/
def IsFOtwoall (aS aE : ℕ) (φ : RawFormula) : Prop :=
  φ.IsSentenceOver (vocabSet aS aE true true) ∧ φ.varBound ≤ 2

/-- Boolean recognizer for membership in a data-word FO fragment. -/
def checkFrag (allowLt allowSucc : Bool) (varCap : Option ℕ)
    (aS aE : ℕ) (φ : RawFormula) : Bool :=
  φ.freeVars.isEmpty &&
  φ.atoms.all (inVocabBool aS aE allowLt allowSucc) &&
  match varCap with
  | none => true
  | some k => decide (φ.varBound ≤ k)

theorem checkFrag_eq_true_iff (allowLt allowSucc : Bool) (varCap : Option ℕ)
    (aS aE : ℕ) (φ : RawFormula) :
    checkFrag allowLt allowSucc varCap aS aE φ = true ↔
      φ.IsSentenceOver (vocabSet aS aE allowLt allowSucc) ∧
        match varCap with
        | none => True
        | some k => φ.varBound ≤ k := by
  unfold checkFrag RawFormula.IsSentenceOver RawFormula.IsSentence vocabSet
  cases varCap with
  | none =>
    simp only [Bool.and_true, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
      Set.mem_ofPred_eq, and_true]
  | some k =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq,
      Set.mem_ofPred_eq, and_assoc]

theorem isFOeq_iff (aS aE : ℕ) (φ : RawFormula) :
    IsFOeq aS aE φ ↔ checkFrag false false none aS aE φ = true := by
  rw [checkFrag_eq_true_iff, and_true]; rfl

theorem isFOtwoeq_iff (aS aE : ℕ) (φ : RawFormula) :
    IsFOtwoeq aS aE φ ↔ checkFrag false false (some 2) aS aE φ = true := by
  rw [checkFrag_eq_true_iff]; rfl

theorem isFOtwoeqord_iff (aS aE : ℕ) (φ : RawFormula) :
    IsFOtwoeqord aS aE φ ↔ checkFrag true false (some 2) aS aE φ = true := by
  rw [checkFrag_eq_true_iff]; rfl

theorem isFOtwoeqplusone_iff (aS aE : ℕ) (φ : RawFormula) :
    IsFOtwoeqplusone aS aE φ ↔ checkFrag false true (some 2) aS aE φ = true := by
  rw [checkFrag_eq_true_iff]; rfl

theorem isFOtwoall_iff (aS aE : ℕ) (φ : RawFormula) :
    IsFOtwoall aS aE φ ↔ checkFrag true true (some 2) aS aE φ = true := by
  rw [checkFrag_eq_true_iff]; rfl

private lemma inVocabBool_mono {aS aE : ℕ} {l₁ l₂ s₁ s₂ : Bool} (hl : l₁ → l₂) (hs : s₁ → s₂)
    {a : ℕ × ℕ} (h : inVocabBool aS aE l₁ s₁ a = true) :
    inVocabBool aS aE l₂ s₂ a = true := by
  unfold inVocabBool at h ⊢
  grind

theorem IsFOtwoeq.toFOeq {aS aE : ℕ} {φ : RawFormula} (h : IsFOtwoeq aS aE φ) :
    IsFOeq aS aE φ := h.1

theorem IsFOtwoeq.toFOtwoeqord {aS aE : ℕ} {φ : RawFormula} (h : IsFOtwoeq aS aE φ) :
    IsFOtwoeqord aS aE φ :=
  ⟨⟨h.1.1, fun _ ha => inVocabBool_mono (by simp) (by simp) (h.1.2 _ ha)⟩, h.2⟩

theorem IsFOtwoeq.toFOtwoeqplusone {aS aE : ℕ} {φ : RawFormula} (h : IsFOtwoeq aS aE φ) :
    IsFOtwoeqplusone aS aE φ :=
  ⟨⟨h.1.1, fun _ ha => inVocabBool_mono (by simp) (by simp) (h.1.2 _ ha)⟩, h.2⟩

theorem IsFOtwoeqord.toFOtwoall {aS aE : ℕ} {φ : RawFormula} (h : IsFOtwoeqord aS aE φ) :
    IsFOtwoall aS aE φ :=
  ⟨⟨h.1.1, fun _ ha => inVocabBool_mono (by simp) (by simp) (h.1.2 _ ha)⟩, h.2⟩

theorem IsFOtwoeqplusone.toFOtwoall {aS aE : ℕ} {φ : RawFormula} (h : IsFOtwoeqplusone aS aE φ) :
    IsFOtwoall aS aE φ :=
  ⟨⟨h.1.1, fun _ ha => inVocabBool_mono (by simp) (by simp) (h.1.2 _ ha)⟩, h.2⟩

/-! ### Strategies, compatibility, fairness, and synthesis games -/

/-- A strategy for System maps each finite history to either a System event or `none` (pass). -/
abbrev Strategy (aS aE nS nE nSE : ℕ) : Type :=
  List (Event aS aE nS nE nSE) → Option (SysEvent aS nS nSE)

/-- An execution `w` is compatible with System strategy `S` if every System event played at index
`i` matches `S(w[0..i-1])`, and if `w` is finite then `S(w) = none`. -/
def Compatible {aS aE nS nE nSE : ℕ} (S : Strategy aS aE nS nE nSE) :
    DataWord aS aE nS nE nSE → Prop
  | .fin l =>
      (∀ (i : Fin l.length) (s : SysEvent aS nS nSE),
        l[i.val] = .inl s → S (l.take i.val) = some s) ∧
      S l = none
  | .inf f =>
      ∀ (i : ℕ) (s : SysEvent aS nS nSE),
        f i = .inl s → S ((List.range i).map f) = some s

theorem compatible_fin_iff {aS aE nS nE nSE : ℕ} {S : Strategy aS aE nS nE nSE}
    {l : List (Event aS aE nS nE nSE)} :
    Compatible S (.fin l) ↔
      (∀ (i : Fin l.length) (s : SysEvent aS nS nSE),
        l[i.val] = .inl s → S (l.take i.val) = some s) ∧
      S l = none := by rfl

theorem compatible_inf_iff {aS aE nS nE nSE : ℕ} {S : Strategy aS aE nS nE nSE}
    {f : ℕ → Event aS aE nS nE nSE} :
    Compatible S (.inf f) ↔
      ∀ (i : ℕ) (s : SysEvent aS nS nSE),
        f i = .inl s → S ((List.range i).map f) = some s := by rfl

/-- An execution `w` is fair for System strategy `S` if whenever `S` proposes a move at infinitely
many prefixes, infinitely many System events occur in `w`. (Finite words are vacuously fair.) -/
def Fair {aS aE nS nE nSE : ℕ} (S : Strategy aS aE nS nE nSE) :
    DataWord aS aE nS nE nSE → Prop
  | .fin _ => True
  | .inf f =>
      (∀ N : ℕ, ∃ i ≥ N, (S ((List.range i).map f)).isSome) →
        ∀ N : ℕ, ∃ i ≥ N, (f i).isLeft

@[simp]
theorem fair_fin {aS aE nS nE nSE : ℕ} (S : Strategy aS aE nS nE nSE)
    (l : List (Event aS aE nS nE nSE)) : Fair S (.fin l) := by trivial

theorem fair_inf_iff {aS aE nS nE nSE : ℕ} {S : Strategy aS aE nS nE nSE}
    {f : ℕ → Event aS aE nS nE nSE} :
    Fair S (.inf f) ↔
      ((∀ N : ℕ, ∃ i ≥ N, (S ((List.range i).map f)).isSome) →
        ∀ N : ℕ, ∃ i ≥ N, (f i).isLeft) := by rfl

/-- A System strategy `S` is winning for `φ` if every `S`-compatible fair execution satisfies
`φ`. -/
def IsWinning {aS aE nS nE nSE : ℕ} (S : Strategy aS aE nS nE nSE) (φ : RawFormula) : Prop :=
  ∀ w : DataWord aS aE nS nE nSE, Compatible S w → Fair S w → w.Models φ

theorem isWinning_iff {aS aE nS nE nSE : ℕ} {S : Strategy aS aE nS nE nSE} {φ : RawFormula} :
    IsWinning S φ ↔
      ∀ w : DataWord aS aE nS nE nSE, Compatible S w → Fair S w → w.Models φ := by rfl

/-- System has an `(nS, nE)`-winning strategy for `φ` with partitioned processes (`nSE = 0`). -/
def HasPartWin (aS aE nS nE : ℕ) (φ : RawFormula) : Prop :=
  ∃ S : Strategy aS aE nS nE 0, IsWinning S φ

theorem hasPartWin_iff {aS aE nS nE : ℕ} {φ : RawFormula} :
    HasPartWin aS aE nS nE φ ↔ ∃ S : Strategy aS aE nS nE 0, IsWinning S φ := by rfl

/-- System has an `nSE`-winning strategy for `φ` with shared processes (`nS = nE = 0`). -/
def HasSharedWin (aS aE nSE : ℕ) (φ : RawFormula) : Prop :=
  ∃ S : Strategy aS aE 0 0 nSE, IsWinning S φ

theorem hasSharedWin_iff {aS aE nSE : ℕ} {φ : RawFormula} :
    HasSharedWin aS aE nSE φ ↔ ∃ S : Strategy aS aE 0 0 nSE, IsWinning S φ := by rfl

/-- Input instance to a synthesis decision problem: action counts `(aS, aE)` and formula `φ`. -/
abbrev SynthInst : Type := (ℕ × ℕ) × RawFormula

/-- The partitioned synthesis decision problem `PartSynth(L)`: given `(aS, aE)` and a sentence
`φ ∈ L`, does System have an `(nS, nE)`-winning strategy for `φ` for some `nS, nE : ℕ`? -/
def PartSynth (L : ℕ → ℕ → RawFormula → Prop) (inst : SynthInst) : Prop :=
  L inst.1.1 inst.1.2 inst.2 ∧ ∃ nS nE : ℕ, HasPartWin inst.1.1 inst.1.2 nS nE inst.2

theorem partSynth_iff {L : ℕ → ℕ → RawFormula → Prop} {inst : SynthInst} :
    PartSynth L inst ↔
      L inst.1.1 inst.1.2 inst.2 ∧ ∃ nS nE : ℕ, HasPartWin inst.1.1 inst.1.2 nS nE inst.2 := by
  rfl

/-- The shared synthesis decision problem `SharedSynth(L)`: given `(aS, aE)` and a sentence
`φ ∈ L`, does System have an `nSE`-winning strategy for `φ` for some `nSE : ℕ`? -/
def SharedSynth (L : ℕ → ℕ → RawFormula → Prop) (inst : SynthInst) : Prop :=
  L inst.1.1 inst.1.2 inst.2 ∧ ∃ nSE : ℕ, HasSharedWin inst.1.1 inst.1.2 nSE inst.2

theorem sharedSynth_iff {L : ℕ → ℕ → RawFormula → Prop} {inst : SynthInst} :
    SharedSynth L inst ↔
      L inst.1.1 inst.1.2 inst.2 ∧ ∃ nSE : ℕ, HasSharedWin inst.1.1 inst.1.2 nSE inst.2 := by
  rfl

/-! ### Formula builder helpers and primitive recursiveness -/

/-- Atomic formula `x ~ y`. -/
@[expose] def fSim (x y : ℕ) : RawFormula := .rel DataWord.relSim [x, y]

/-- Atomic formula `x < y`. -/
@[expose] def fLt (x y : ℕ) : RawFormula := .rel DataWord.relLt [x, y]

/-- Atomic formula `x = y + 1`. -/
@[expose] def fSucc (x y : ℕ) : RawFormula := .rel DataWord.relSucc [x, y]

/-- Atomic formula `ℙ_S(x)`. -/
@[expose] def fProcS (x : ℕ) : RawFormula := .rel DataWord.relProcS [x]

/-- Atomic formula `ℙ_E(x)`. -/
@[expose] def fProcE (x : ℕ) : RawFormula := .rel DataWord.relProcE [x]

/-- Atomic formula `ℙ_SE(x)`. -/
@[expose] def fProcSE (x : ℕ) : RawFormula := .rel DataWord.relProcSE [x]

/-- Atomic formula `a_S(x)` for System action `a`. -/
@[expose] def fActS (a x : ℕ) : RawFormula := .rel (DataWord.relActS a) [x]

/-- Atomic formula `a_E(x)` for Environment action `a`. -/
@[expose] def fActE (a x : ℕ) : RawFormula := .rel (DataWord.relActE a) [x]

theorem fSim_eq (x y : ℕ) : fSim x y = .rel DataWord.relSim [x, y] := rfl

theorem fLt_eq (x y : ℕ) : fLt x y = .rel DataWord.relLt [x, y] := rfl

theorem fSucc_eq (x y : ℕ) : fSucc x y = .rel DataWord.relSucc [x, y] := rfl

theorem fProcS_eq (x : ℕ) : fProcS x = .rel DataWord.relProcS [x] := rfl

theorem fProcE_eq (x : ℕ) : fProcE x = .rel DataWord.relProcE [x] := rfl

theorem fProcSE_eq (x : ℕ) : fProcSE x = .rel DataWord.relProcSE [x] := rfl

theorem fActS_eq (a x : ℕ) : fActS a x = .rel (DataWord.relActS a) [x] := rfl

theorem fActE_eq (a x : ℕ) : fActE a x = .rel (DataWord.relActE a) [x] := rfl

theorem primrec_bigDisj : Primrec bigDisj := by
  have heq : bigDisj = fun l => l.foldr RawFormula.disj RawFormula.falsum := by
    funext l
    induction l with
    | nil => rfl
    | cons φ l ih => simp [bigDisj, ih]
  rw [heq]
  have hdisj : Primrec₂ RawFormula.disj :=
    RawFormula.primrec_imp (RawFormula.primrec_neg Primrec.fst) Primrec.snd
  exact Primrec.list_foldr (α := List RawFormula) (β := RawFormula) (σ := RawFormula)
    Primrec.id (Primrec.const RawFormula.falsum)
    (hdisj.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- Primitive recursiveness of `RawFormula.freeVars`. -/
theorem primrec_freeVars : Primrec RawFormula.freeVars := by
  have h : Primrec₂ (fun (_ : Unit) (φ : RawFormula) => φ.freeVars) := by
    refine RawFormula.primrec₂_of_rec (fun _ φ => φ.freeVars)
      (z := fun _ => ([] : List ℕ)) (hz := Primrec.const [])
      (e := fun _ p => [p.1, p.2]) (he := ?_)
      (r := fun _ p => p.2) (hr := Primrec.snd.comp Primrec.snd)
      (i := fun _ p => p.2.1 ++ p.2.2) (hi := ?_)
      (l := fun _ p => p.2.filter (· ≠ p.1.1)) (hl := ?_)
      (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    · exact (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.const ([] : List ℕ)))).to₂
    · exact (Primrec.list_append.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
    · have hstep : Primrec₂ (fun (p : Unit × ((ℕ × RawFormula) × List ℕ)) (q : ℕ × List ℕ) =>
          if q.1 = p.2.1.1 then q.2 else q.1 :: q.2) :=
        (Primrec.ite
          (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
          (Primrec.snd.comp Primrec.snd)
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.snd.comp Primrec.snd))).to₂
      have hfold := Primrec.list_foldr (Primrec.snd.comp Primrec.snd)
        (Primrec.const ([] : List ℕ)) hstep
      have hfold' : Primrec (fun p : Unit × ((ℕ × RawFormula) × List ℕ) =>
          p.2.2.filter (· ≠ p.2.1.1)) := by
        refine hfold.of_eq fun p => ?_
        change p.2.2.foldr (fun y acc => if y = p.2.1.1 then acc else y :: acc) [] =
          p.2.2.filter (· ≠ p.2.1.1)
        induction p.2.2 with
        | nil => rfl
        | cons y ys ih =>
          by_cases hy : y = p.2.1.1 <;> simp [List.filter, hy, ih]
      exact hfold'.to₂
  exact h.comp (Primrec.const ()) Primrec.id

/-- Primitive recursiveness of `inVocabBool`. -/
theorem primrec_inVocabBool (allowLt allowSucc : Bool) :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => inVocabBool p.1.1 p.1.2 allowLt allowSucc p.2) := by
  have haS : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) := Primrec.fst.comp Primrec.fst
  have haE : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) := Primrec.snd.comp Primrec.fst
  have hr : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  have har : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hbEq : ∀ (f g : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ), Primrec f → Primrec g →
      Primrec (fun p => f p == g p) := fun f g hf hg =>
    (Primrec.eq.comp hf hg).decide.of_eq fun p => by
      by_cases h : f p = g p <;> simp [h]
  have hbLe : ∀ (f g : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ), Primrec f → Primrec g →
      Primrec (fun p => decide (f p ≤ g p)) := fun _ _ hf hg => (Primrec.nat_le.comp hf hg).decide
  have hbLt : ∀ (f g : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ), Primrec f → Primrec g →
      Primrec (fun p => decide (f p < g p)) := fun _ _ hf hg => (Primrec.nat_lt.comp hf hg).decide
  have hAnd : ∀ {f g : ((ℕ × ℕ) × (ℕ × ℕ)) → Bool}, Primrec f → Primrec g →
      Primrec (fun p => f p && g p) := fun hf hg => Primrec.and.comp hf hg
  have hOr : ∀ {f g : ((ℕ × ℕ) × (ℕ × ℕ)) → Bool}, Primrec f → Primrec g →
      Primrec (fun p => f p || g p) := fun hf hg => Primrec.or.comp hf hg
  have hsub : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1 - 6) :=
    Primrec.nat_sub.comp hr (Primrec.const 6)
  have hmod : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p.2.1 - 6) % 2) :=
    Primrec.nat_mod.comp hsub (Primrec.const 2)
  have hdiv : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p.2.1 - 6) / 2) :=
    Primrec.nat_div.comp hsub (Primrec.const 2)
  have h1 := hAnd (hbEq _ _ hr (Primrec.const DataWord.relSim)) (hbEq _ _ har (Primrec.const 2))
  have h2 := hAnd (hAnd (Primrec.const allowLt) (hbEq _ _ hr (Primrec.const DataWord.relLt)))
    (hbEq _ _ har (Primrec.const 2))
  have h3 := hAnd (hAnd (Primrec.const allowSucc) (hbEq _ _ hr (Primrec.const DataWord.relSucc)))
    (hbEq _ _ har (Primrec.const 2))
  have h4 := hAnd (hbEq _ _ hr (Primrec.const DataWord.relProcS)) (hbEq _ _ har (Primrec.const 1))
  have h5 := hAnd (hbEq _ _ hr (Primrec.const DataWord.relProcE)) (hbEq _ _ har (Primrec.const 1))
  have h6 := hAnd (hbEq _ _ hr (Primrec.const DataWord.relProcSE)) (hbEq _ _ har (Primrec.const 1))
  have h7 := hAnd (hAnd (hAnd (hbEq _ _ har (Primrec.const 1)) (hbLe _ _ (Primrec.const 6) hr))
    (hbEq _ _ hmod (Primrec.const 0))) (hbLt _ _ hdiv haS)
  have h8 := hAnd (hAnd (hAnd (hbEq _ _ har (Primrec.const 1)) (hbLe _ _ (Primrec.const 6) hr))
    (hbEq _ _ hmod (Primrec.const 1))) (hbLt _ _ hdiv haE)
  exact (hOr (hOr (hOr (hOr (hOr (hOr (hOr h1 h2) h3) h4) h5) h6) h7) h8).of_eq fun _ => rfl

/-- Primitive recursiveness of `checkFrag`. -/
theorem primrec_checkFrag (allowLt allowSucc : Bool) (varCap : Option ℕ) :
    Primrec (fun inst : SynthInst =>
      checkFrag allowLt allowSucc varCap inst.1.1 inst.1.2 inst.2) := by
  have hfv : Primrec (fun inst : SynthInst => inst.2.freeVars.isEmpty) :=
    (Primrec.eq.comp (primrec_freeVars.comp Primrec.snd) (Primrec.const ([] : List ℕ))).decide.of_eq
      fun inst => by cases inst.2.freeVars <;> rfl
  have hatoms : Primrec (fun inst : SynthInst =>
      inst.2.atoms.all (inVocabBool inst.1.1 inst.1.2 allowLt allowSucc)) := by
    have hstep : Primrec₂ (fun (inst : SynthInst) (p : (ℕ × ℕ) × Bool) =>
        inVocabBool inst.1.1 inst.1.2 allowLt allowSucc p.1 && p.2) :=
      (Primrec.and.comp
        ((primrec_inVocabBool allowLt allowSucc).comp
          (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd)).to₂
    refine (Primrec.list_foldr (RawFormula.primrec_atoms.comp Primrec.snd)
      (Primrec.const true) hstep).of_eq fun inst => ?_
    induction inst.2.atoms with
    | nil => rfl
    | cons a l ih => simp [List.all_cons, ih]
  have hbase : Primrec (fun inst : SynthInst =>
      inst.2.freeVars.isEmpty &&
        inst.2.atoms.all (inVocabBool inst.1.1 inst.1.2 allowLt allowSucc)) :=
    Primrec.and.comp hfv hatoms
  cases varCap with
  | none =>
    exact hbase.of_eq fun inst => by simp [checkFrag]
  | some k =>
    have hvb : Primrec (fun inst : SynthInst => decide (inst.2.varBound ≤ k)) :=
      (Primrec.nat_le.comp (RawFormula.primrec_varBound.comp Primrec.snd) (Primrec.const k)).decide
    exact (Primrec.and.comp hbase hvb).of_eq fun inst => by simp [checkFrag]

/-! ### Non-vacuity witnesses -/

/-- Non-degenerate witness: for `aS = 1, aE = 1`, the `FO^2[~]` sentence `∃ x, a_0(x)` is
positively realizable under `PartSynth` (System plays action `0` until it has played once). -/
theorem partSynth_witness_pos :
    PartSynth IsFOtwoeq ((1, 1), RawFormula.ex 0 (fActS 0 0)) := by
  refine ⟨?_, 1, 1, ?_⟩
  · rw [isFOtwoeq_iff]
    decide
  · let σ : Strategy 1 1 1 1 0 := fun h =>
      if h.any Sum.isLeft then none else some (⟨0, by omega⟩, .inl ⟨0, by omega⟩)
    refine ⟨σ, ?_⟩
    intro w hcomp hfair
    cases w with
    | fin l =>
      have hnone : σ l = none := hcomp.2
      have hany : l.any Sum.isLeft = true := by
        by_contra h
        have hf : l.any Sum.isLeft = false := by cases h' : l.any Sum.isLeft <;> simp_all
        have hval : σ l = some (⟨0, by omega⟩, .inl ⟨0, by omega⟩) := by
          dsimp only [σ]
          rw [hf]
          rfl
        rw [hval] at hnone
        cases hnone
      obtain ⟨e, he, hleft⟩ := List.any_eq_true.mp hany
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      cases hval : l[i] with
      | inl s =>
        simp only [DataWord.Models, realizeOpt_ex, fActS, realizeOpt_rel, List.map_cons,
          List.map_nil, Function.update_self]
        refine ⟨.inl ⟨i, hi⟩, [.inl ⟨i, hi⟩], rfl, ?_⟩
        rw [DataWord.interp_actS]
        refine ⟨⟨i, hi⟩, rfl, s.1, s.2, hval, ?_⟩
        omega
      | inr _ => simp [hval] at hleft
    | inf f =>
      have hex : ∃ i : ℕ, (f i).isLeft = true := by
        by_contra hno
        push Not at hno
        have hinf : ∀ N : ℕ, ∃ i ≥ N, (σ ((List.range i).map f)).isSome := by
          intro N
          refine ⟨N, le_rfl, ?_⟩
          have hany : ((List.range N).map f).any Sum.isLeft = false := by
            rw [List.any_eq_false]
            intro e he
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
            have hj := hno j
            cases hf : f j <;> simp [hf] at hj ⊢
          have hval : σ ((List.range N).map f) =
              some (⟨0, by omega⟩, .inl ⟨0, by omega⟩) := by
            dsimp only [σ]
            rw [hany]
            rfl
          simp [hval]
        obtain ⟨i, _, hi⟩ := hfair hinf 0
        exact absurd hi (hno i)
      obtain ⟨i, hi⟩ := hex
      cases hval : f i with
      | inl s =>
        simp only [DataWord.Models, realizeOpt_ex, fActS, realizeOpt_rel, List.map_cons,
          List.map_nil, Function.update_self]
        refine ⟨.inl i, [.inl i], rfl, ?_⟩
        rw [DataWord.interp_actS]
        refine ⟨i, rfl, s.1, s.2, hval, ?_⟩
        omega
      | inr _ => simp [hval] at hi

/-- Non-degenerate negative witness: `⊥` is in `FO^2[~]` and has no partitioned winning strategy. -/
theorem partSynth_witness_neg : ¬ PartSynth IsFOtwoeq ((1, 1), RawFormula.falsum) := by
  rintro ⟨_, nS, nE, σ, hwin⟩
  let pref : ℕ → List (Event 1 1 nS nE 0) :=
    Nat.rec [] (fun _ h => match σ h with | some s => h ++ [.inl s] | none => h)
  by_cases hfin : ∃ k : ℕ, σ (pref k) = none
  · classical
    let k := Nat.find hfin
    have hmin : σ (pref k) = none := Nat.find_spec hfin
    have hlt : ∀ j < k, (σ (pref j)).isSome := by
      intro j hj
      have hne : σ (pref j) ≠ none := Nat.find_min hfin hj
      cases h : σ (pref j) with
      | none => exact absurd h hne
      | some _ => rfl
    have hcomp : Compatible σ (.fin (pref k)) := by
      refine ⟨?_, hmin⟩
      suffices hgen : ∀ m, (∀ j < m, (σ (pref j)).isSome) →
          (pref m).length = m ∧
          ∀ (i : Fin (pref m).length) (s : SysEvent 1 nS 0),
            (pref m)[i.val] = .inl s → σ ((pref m).take i.val) = some s by
        exact (hgen k hlt).2
      intro m hm
      induction m with
      | zero => exact ⟨rfl, fun i => Fin.elim0 i⟩
      | succ m ih =>
        obtain ⟨hlen, hprev⟩ := ih (fun j hj => hm j (Nat.lt_succ_of_lt hj))
        have hsome := hm m (Nat.lt_succ_self m)
        cases hs : σ (pref m) with
        | none => simp [hs] at hsome
        | some s₀ =>
          have hpm : pref (m + 1) = pref m ++ [.inl s₀] := by simp [pref, hs]
          refine ⟨by simp [hpm, hlen], fun i s hi => ?_⟩
          by_cases him : i.val < m
          · have hlt' : i.val < (pref m).length := by omega
            have hget : (pref (m + 1))[i.val] = (pref m)[i.val] := by
              simp [hpm, List.getElem_append_left hlt']
            rw [hget] at hi
            have htake : (pref (m + 1)).take i.val = (pref m).take i.val := by
              simp [hpm, List.take_append_of_le_length (Nat.le_of_lt hlt')]
            rw [htake]
            exact hprev ⟨i.val, hlt'⟩ s hi
          · have hlen' : (pref (m + 1)).length = m + 1 := by simp [hpm, hlen]
            have hieq : i.val = m := by omega
            have hget : (pref (m + 1))[i.val] = .inl s₀ := by
              simp [hpm, hieq, hlen]
            rw [hget] at hi
            cases hi
            have htake : (pref (m + 1)).take i.val = pref m := by
              simp [hpm, hieq, hlen]
            rw [htake, hs]
    exact hwin (.fin (pref k)) hcomp trivial
  · push Not at hfin
    have hlen_step : ∀ m, (pref m).length = m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        have hne := hfin m
        cases hs : σ (pref m) with
        | none => exact absurd hs hne
        | some s₀ => simp [pref, hs, ih]
    let f : ℕ → Event 1 1 nS nE 0 := fun i =>
      (pref (i + 1))[i]'(by rw [hlen_step (i + 1)]; omega)
    have hmap : ∀ m, (List.range m).map f = pref m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, ih]
        have hne := hfin m
        cases hs : σ (pref m) with
        | none => exact absurd hs hne
        | some s₀ =>
          have hpm : pref (m + 1) = pref m ++ [.inl s₀] := by simp [pref, hs]
          have hfm : f m = .inl s₀ := by
            simp [f, hpm, hlen_step m]
          rw [hfm, hpm]
    have hcomp : Compatible σ (.inf f) := by
      intro i s hfi
      rw [hmap i]
      have hne := hfin i
      cases hs : σ (pref i) with
      | none => exact absurd hs hne
      | some s₀ =>
        have hpm : pref (i + 1) = pref i ++ [.inl s₀] := by simp [pref, hs]
        have hfi' : f i = .inl s₀ := by simp [f, hpm, hlen_step i]
        rw [hfi'] at hfi
        cases hfi
        rfl
    have hfair : Fair σ (.inf f) := by
      intro _ N
      refine ⟨N, le_rfl, ?_⟩
      have hne := hfin N
      cases hs : σ (pref N) with
      | none => exact absurd hs hne
      | some s₀ =>
        have hpm : pref (N + 1) = pref N ++ [.inl s₀] := by simp [pref, hs]
        have hfN : f N = .inl s₀ := by simp [f, hpm, hlen_step N]
        simp [hfN]
    exact hwin (.inf f) hcomp hfair

end Papers.arxiv_2307_04499
