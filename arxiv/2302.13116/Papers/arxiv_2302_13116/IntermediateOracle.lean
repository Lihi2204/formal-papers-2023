module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.WordFO
public import Papers.arxiv_2302_13116.CircuitBenchmarks
public import Papers.arxiv_2302_13116.Effectivity
public import Papers.arxiv_2302_13116.VertVPCorr
public import Papers.arxiv_2302_13116.IntermediateColorDefs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oracle-Aided $\mathrm{FO}[+]$ Compilation and Intermediate-VPL Definitions (Section 5.4)

This module provides two foundational components for Section 5.4 of *"The
$\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`):

1. **Oracle-aided first-order logic (`OracleFOFormula`)**: extends `WordFOFormula` with 4-ary
   marked-context oracle predicates `.oracle4 tag x x' y' y` querying
   $w[x..x'] \# w[y'..y] \in O(\mathrm{tag})$, together with matching-predicate substitution
   (`substMatch`) and polynomial-size, constant-depth circuit compilation (`cdReduces_of_oracleFO`)
   into `CDReduces Eα Esum L (disjointUnionLang O)`.
2. **Effective Section 5.4 constructions**: the stabilizer-context languages $M_e$ (`langMe`,
   `langMeHom`), the computable set $\mathcal{Z}$ of reachable non-length-synchronous elements
   (`computeNonSyncReachable`), the colored alphabet $\Upsilon = \Sigma \sqcup \widetilde{\Sigma}
   \sqcup \overline{\Sigma} \sqcup \{\#\}$ (`UpsilonAlpha`, `upsilonVPAlphabet`), the coloring map
   $(\cdot)^\ddagger$ (`colorStair`, `colorContext`, `daggerWord`), the languages $N_e$ (`langNe`,
   `langNeHom`), and the computable vertically visibly pushdown grammars $G_e$ (`computeVVPG`).

## Main definitions

* `OracleFOFormula`, `OracleFOFormula.Realize`, `OracleFOFormula.IsOracleFOArb`,
  `OracleFOFormula.ofWordFO`, `OracleFOFormula.substMatch`
* `langMeHom`, `langMe`, `nonSyncReachableSet`, `computeNonSyncReachable`
* `UpsilonAlpha`, `upsilonVPAlphabet`, `tildeWord`, `barWord`, `uncolorLeft`, `uncolorRight`,
  `colorStair`, `colorContext`, `daggerWord`, `langNeHom`, `langNe`, `computeVVPG`

## Main results

* `OracleFOFormula.cdReduces_of_oracleFO`: oracle-aided $\mathrm{FO}[\mathsf{arb}]$ compiles to
  constant-depth reductions `CDReduces` to `disjointUnionLang O`.
* `mem_computeNonSyncReachable_iff`: exact characterization of $\mathcal{Z}$.
* `nonSyncReachable_nonempty_of_not_ls`: $\mathcal{Z} \neq \emptyset$ when $L$ is not
  length-synchronous.
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Oracle-aided first-order logic over words (`OracleFOFormula`) -/

/-- First-order formulas over finite words `w : List α` augmented with 4-ary marked-context
oracle queries `oracle4 tag x x' y' y` over `O : ι → Language (Option α)`. -/
inductive OracleFOFormula (α ι : Type*) : ℕ → Type _
  /-- Letter predicate: position `x` carries letter `a`. -/
  | letter {m : ℕ} (a : α) (x : Fin m) : OracleFOFormula α ι m
  /-- 1-indexed addition: `v x + v y + 1 = v z`. -/
  | add {m : ℕ} (x y z : Fin m) : OracleFOFormula α ι m
  /-- Binary matching predicate `match(x, y)`. -/
  | matchRel {m : ℕ} (x y : Fin m) : OracleFOFormula α ι m
  /-- Arbitrary numerical predicate of arity `k` on 1-indexed positions. -/
  | numPred {m k : ℕ} (P : (Fin k → ℕ) → Prop) (xs : Fin k → Fin m) : OracleFOFormula α ι m
  /-- Marked-context oracle query: `x ≤ x' < y' ≤ y` and `w[x..x'] # w[y'..y] ∈ O tag`. -/
  | oracle4 {m : ℕ} (tag : ι) (x x' y' y : Fin m) : OracleFOFormula α ι m
  /-- Logical falsehood `⊥`. -/
  | falsum {m : ℕ} : OracleFOFormula α ι m
  /-- Logical implication `φ → ψ`. -/
  | imp {m : ℕ} (φ ψ : OracleFOFormula α ι m) : OracleFOFormula α ι m
  /-- Existential quantification `∃ x, φ`. -/
  | ex {m : ℕ} (φ : OracleFOFormula α ι (m + 1)) : OracleFOFormula α ι m

namespace OracleFOFormula

/-- Satisfaction of an `OracleFOFormula` on a word `w : Fin ℓ → α`, matching relation `M`,
oracle family `O : ι → Language (Option α)`, and assignment `v : Fin m → Fin ℓ`. -/
@[expose] def Realize {α ι : Type*} {ℓ : ℕ} (w : Fin ℓ → α) (M : Fin ℓ → Fin ℓ → Prop)
    (O : ι → Language (Option α)) : {m : ℕ} → OracleFOFormula α ι m → (Fin m → Fin ℓ) → Prop
  | _, .letter a x, v => w (v x) = a
  | _, .add x y z, v => (v x).val + (v y).val + 1 = (v z).val
  | _, .matchRel x y, v => M (v x) (v y)
  | _, .numPred P xs, v => P fun j => (v (xs j)).val + 1
  | _, .oracle4 tag x x' y' y, v =>
      (v x).val ≤ (v x').val ∧ (v x').val < (v y').val ∧ (v y').val ≤ (v y).val ∧
      (((List.ofFn w).drop (v x).val).take ((v x').val - (v x).val + 1)).map some ++ [none] ++
        (((List.ofFn w).drop (v y').val).take ((v y).val - (v y').val + 1)).map some ∈ O tag
  | _, .falsum, _ => False
  | _, .imp φ ψ, v => φ.Realize w M O v → ψ.Realize w M O v
  | _, .ex φ, v => ∃ i : Fin ℓ, φ.Realize w M O (Fin.snoc v i)

@[simp] theorem realize_letter {α ι : Type*} {ℓ m : ℕ} (w : Fin ℓ → α) (M : Fin ℓ → Fin ℓ → Prop)
    (O : ι → Language (Option α)) (a : α) (x : Fin m) (v : Fin m → Fin ℓ) :
    (OracleFOFormula.letter a x).Realize w M O v ↔ w (v x) = a := Iff.rfl
@[simp] theorem realize_add {α ι : Type*} {ℓ m : ℕ} (w : Fin ℓ → α) (M : Fin ℓ → Fin ℓ → Prop)
    (O : ι → Language (Option α)) (x y z : Fin m) (v : Fin m → Fin ℓ) :
    (OracleFOFormula.add (α := α) x y z).Realize w M O v ↔ (v x).val + (v y).val + 1 = (v z).val :=
  Iff.rfl
@[simp] theorem realize_matchRel {α ι : Type*} {ℓ m : ℕ} (w : Fin ℓ → α) (M : Fin ℓ → Fin ℓ → Prop)
    (O : ι → Language (Option α)) (x y : Fin m) (v : Fin m → Fin ℓ) :
    (OracleFOFormula.matchRel (α := α) x y).Realize w M O v ↔ M (v x) (v y) := Iff.rfl
@[simp] theorem realize_numPred {α ι : Type*} {ℓ m k : ℕ} (w : Fin ℓ → α) (M : Fin ℓ → Fin ℓ → Prop)
    (O : ι → Language (Option α)) (P : (Fin k → ℕ) → Prop) (xs : Fin k → Fin m)
    (v : Fin m → Fin ℓ) :
    (OracleFOFormula.numPred (α := α) P xs).Realize w M O v ↔
      P (fun j => (v (xs j)).val + 1) := Iff.rfl
@[simp] theorem realize_oracle4 {α ι : Type*} {ℓ m : ℕ} (w : Fin ℓ → α) (M : Fin ℓ → Fin ℓ → Prop)
    (O : ι → Language (Option α)) (tag : ι) (x x' y' y : Fin m) (v : Fin m → Fin ℓ) :
    (OracleFOFormula.oracle4 tag x x' y' y).Realize w M O v ↔
      (v x).val ≤ (v x').val ∧ (v x').val < (v y').val ∧ (v y').val ≤ (v y).val ∧
      (((List.ofFn w).drop (v x).val).take ((v x').val - (v x).val + 1)).map some ++ [none] ++
        (((List.ofFn w).drop (v y').val).take ((v y).val - (v y').val + 1)).map some ∈ O tag :=
  Iff.rfl
@[simp] theorem realize_falsum {α ι : Type*} {ℓ m : ℕ} (w : Fin ℓ → α) (M : Fin ℓ → Fin ℓ → Prop)
    (O : ι → Language (Option α)) (v : Fin m → Fin ℓ) :
    (OracleFOFormula.falsum (α := α)).Realize w M O v ↔ False := Iff.rfl
@[simp] theorem realize_imp {α ι : Type*} {ℓ m : ℕ} (w : Fin ℓ → α) (M : Fin ℓ → Fin ℓ → Prop)
    (O : ι → Language (Option α)) (φ ψ : OracleFOFormula α ι m) (v : Fin m → Fin ℓ) :
    (φ.imp ψ).Realize w M O v ↔ (φ.Realize w M O v → ψ.Realize w M O v) := Iff.rfl
@[simp] theorem realize_ex {α ι : Type*} {ℓ m : ℕ} (w : Fin ℓ → α) (M : Fin ℓ → Fin ℓ → Prop)
    (O : ι → Language (Option α)) (φ : OracleFOFormula α ι (m + 1)) (v : Fin m → Fin ℓ) :
    φ.ex.Realize w M O v ↔ ∃ i : Fin ℓ, φ.Realize w M O (Fin.snoc v i) := Iff.rfl

/-- Match-free oracle-aided formulas (compilable into constant-depth oracle circuits). -/
@[expose] def IsOracleFOArb {α ι : Type*} : {m : ℕ} → OracleFOFormula α ι m → Prop
  | _, .matchRel _ _ => False
  | _, .imp φ ψ => φ.IsOracleFOArb ∧ ψ.IsOracleFOArb
  | _, .ex φ => φ.IsOracleFOArb
  | _, _ => True

/-- For match-free formulas, realization is independent of `M`. -/
theorem realize_indep_match {α ι : Type*} {ℓ m : ℕ} {w : Fin ℓ → α}
    {M₁ M₂ : Fin ℓ → Fin ℓ → Prop} {O : ι → Language (Option α)}
    {φ : OracleFOFormula α ι m} (h : φ.IsOracleFOArb) (v : Fin m → Fin ℓ) :
    φ.Realize w M₁ O v ↔ φ.Realize w M₂ O v := by
  induction φ with
  | matchRel _ _ => exact False.elim h
  | imp _ _ ih1 ih2 => simp only [Realize, ih1 h.1, ih2 h.2]
  | ex _ ih => simp only [Realize]; exact exists_congr fun i => ih h (Fin.snoc v i)
  | _ => rfl

/-- Language defined by an oracle-aided sentence `φ : OracleFOFormula α ι 0`. -/
@[expose] def language {α ι : Type*} (O : ι → Language (Option α))
    (φ : OracleFOFormula α ι 0) : _root_.Language α :=
  ({ w : List α | φ.Realize (fun i : Fin w.length => w[i]) (fun _ _ => False) O Fin.elim0 } :
    Set (List α))

/-- Language defined by an oracle-aided sentence with a word-dependent matching relation `M`. -/
@[expose] def languageWithMatch {α ι : Type*}
    (M : (w : List α) → Fin w.length → Fin w.length → Prop)
    (O : ι → Language (Option α)) (φ : OracleFOFormula α ι 0) : _root_.Language α :=
  ({ w : List α | φ.Realize (fun i : Fin w.length => w[i]) (M w) O Fin.elim0 } : Set (List α))

/-- Rename free variables along `ρ : Fin m → Fin n`. -/
def rename {α ι : Type*} : {m n : ℕ} → (Fin m → Fin n) →
    OracleFOFormula α ι m → OracleFOFormula α ι n
  | _, _, ρ, .letter a x => .letter a (ρ x)
  | _, _, ρ, .add x y z => .add (ρ x) (ρ y) (ρ z)
  | _, _, ρ, .matchRel x y => .matchRel (ρ x) (ρ y)
  | _, _, ρ, .numPred P xs => .numPred P (ρ ∘ xs)
  | _, _, ρ, .oracle4 tag x x' y' y => .oracle4 tag (ρ x) (ρ x') (ρ y') (ρ y)
  | _, _, _, .falsum => .falsum
  | _, _, ρ, .imp φ ψ => .imp (φ.rename ρ) (ψ.rename ρ)
  | _, _, ρ, .ex φ => .ex (φ.rename (Fin.snoc (Fin.castSucc ∘ ρ) (Fin.last _)))

theorem realize_rename {α ι : Type*} {ℓ m n : ℕ} (w : Fin ℓ → α) (M : Fin ℓ → Fin ℓ → Prop)
    (O : ι → Language (Option α)) (ρ : Fin m → Fin n) (φ : OracleFOFormula α ι m)
    (v : Fin n → Fin ℓ) :
    (φ.rename ρ).Realize w M O v ↔ φ.Realize w M O (v ∘ ρ) := by
  induction φ generalizing n with
  | imp _ _ ih1 ih2 => simp only [rename, Realize, ih1, ih2]
  | ex φ ih =>
    simp only [rename, Realize]
    refine exists_congr fun i => ?_
    rw [ih]
    have hcomp : (Fin.snoc v i) ∘ (Fin.snoc (Fin.castSucc ∘ ρ) (Fin.last n)) =
        Fin.snoc (v ∘ ρ) i := by
      funext k
      refine Fin.lastCases ?_ ?_ k
      · simp
      · intro j; simp [Function.comp_apply]
    rw [hcomp]
  | _ => rfl

theorem IsOracleFOArb.rename {α ι : Type*} {m n : ℕ} {φ : OracleFOFormula α ι m}
    (h : φ.IsOracleFOArb) (ρ : Fin m → Fin n) : (φ.rename ρ).IsOracleFOArb := by
  induction φ generalizing n with
  | matchRel _ _ => exact False.elim h
  | imp _ _ ih1 ih2 => exact ⟨ih1 h.1 ρ, ih2 h.2 ρ⟩
  | ex _ ih => exact ih h _
  | _ => trivial

/-- Embed any `WordFOFormula α m` into `OracleFOFormula α ι m`. -/
def ofWordFO {α ι : Type*} : {m : ℕ} → WordFOFormula α m → OracleFOFormula α ι m
  | _, .letter a x => .letter a x
  | _, .lt x y => .numPred (fun f => f 0 < f 1) ![x, y]
  | _, .add x y z => .add x y z
  | _, .modPred d r x => .numPred (fun f => (f 0 - 1) % d = r) ![x]
  | _, .matchRel x y => .matchRel x y
  | _, .numPred P xs => .numPred P xs
  | _, .falsum => .falsum
  | _, .imp φ ψ => .imp (ofWordFO φ) (ofWordFO ψ)
  | _, .ex φ => .ex (ofWordFO φ)

theorem realize_ofWordFO {α ι : Type*} {ℓ m : ℕ} (w : Fin ℓ → α) (M : Fin ℓ → Fin ℓ → Prop)
    (O : ι → Language (Option α)) (φ : WordFOFormula α m) (v : Fin m → Fin ℓ) :
    (ofWordFO (ι := ι) φ).Realize w M O v ↔ φ.Realize w M v := by
  induction φ with
  | lt x y =>
    simp only [ofWordFO, Realize, WordFOFormula.realize_lt,
          Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  | modPred d r x =>
    simp only [ofWordFO, Realize,
      WordFOFormula.realize_modPred,
          Matrix.cons_val_zero,
      Nat.add_sub_cancel]
  | imp _ _ ih1 ih2 => simp only [ofWordFO, Realize,
        WordFOFormula.realize_imp, ih1, ih2]
  | ex _ ih =>
    simp only [ofWordFO, Realize,
          WordFOFormula.realize_ex]
    exact exists_congr fun i => ih (Fin.snoc v i)
  | _ => rfl

theorem isOracleFOArb_ofWordFO {α ι : Type*} {m : ℕ} {φ : WordFOFormula α m}
    (h : φ.IsFOArb) : (ofWordFO (ι := ι) φ).IsOracleFOArb := by
  induction φ with
  | matchRel _ _ => exact False.elim h
  | imp _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ex _ ih => exact ih h
  | _ => trivial

/-- Derived connectives for `OracleFOFormula`. -/
def not {α ι : Type*} {m : ℕ} (φ : OracleFOFormula α ι m) : OracleFOFormula α ι m :=
  .imp φ .falsum

/-- Truth `⊤`. -/
def top {α ι : Type*} {m : ℕ} : OracleFOFormula α ι m := not .falsum

/-- Conjunction `φ ∧ ψ`. -/
def and {α ι : Type*} {m : ℕ} (φ ψ : OracleFOFormula α ι m) : OracleFOFormula α ι m :=
  not (.imp φ (not ψ))

/-- Disjunction `φ ∨ ψ`. -/
def or {α ι : Type*} {m : ℕ} (φ ψ : OracleFOFormula α ι m) : OracleFOFormula α ι m :=
  .imp (not φ) ψ

/-- Universal quantification `∀ x, φ`. -/
def all {α ι : Type*} {m : ℕ} (φ : OracleFOFormula α ι (m + 1)) : OracleFOFormula α ι m :=
  not (.ex (not φ))

/-- Finite disjunction over a list of oracle formulas. -/
def listOr {α ι : Type*} {m : ℕ} : List (OracleFOFormula α ι m) → OracleFOFormula α ι m
  | [] => .falsum
  | φ :: φs => or φ (listOr φs)

/-- Finite conjunction over a list of oracle formulas. -/
def listAnd {α ι : Type*} {m : ℕ} : List (OracleFOFormula α ι m) → OracleFOFormula α ι m
  | [] => top
  | φ :: φs => and φ (listAnd φs)

@[simp]
theorem realize_not {α ι : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {O : ι → Language (Option α)} {φ : OracleFOFormula α ι m} {v : Fin m → Fin ℓ} :
    (not φ).Realize w M O v ↔ ¬ φ.Realize w M O v := by rfl

@[simp]
theorem realize_top {α ι : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {O : ι → Language (Option α)} {v : Fin m → Fin ℓ} :
    (top : OracleFOFormula α ι m).Realize w M O v := by intro h; exact h

@[simp]
theorem realize_and {α ι : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {O : ι → Language (Option α)} {φ ψ : OracleFOFormula α ι m} {v : Fin m → Fin ℓ} :
    (and φ ψ).Realize w M O v ↔ φ.Realize w M O v ∧ ψ.Realize w M O v := by
  simp only [and, Realize, not]; tauto

@[simp]
theorem realize_or {α ι : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {O : ι → Language (Option α)} {φ ψ : OracleFOFormula α ι m} {v : Fin m → Fin ℓ} :
    (or φ ψ).Realize w M O v ↔ φ.Realize w M O v ∨ ψ.Realize w M O v := by
  simp only [or, Realize, not]; tauto

@[simp]
theorem realize_all {α ι : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {O : ι → Language (Option α)} {φ : OracleFOFormula α ι (m + 1)} {v : Fin m → Fin ℓ} :
    (all φ).Realize w M O v ↔ ∀ i : Fin ℓ, φ.Realize w M O (Fin.snoc v i) := by
  simp only [all, realize_not, Realize, not_exists, Classical.not_not]

theorem realize_listOr {α ι : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {O : ι → Language (Option α)} (l : List (OracleFOFormula α ι m)) (v : Fin m → Fin ℓ) :
    (listOr l).Realize w M O v ↔ ∃ φ ∈ l, φ.Realize w M O v := by
  induction l with
  | nil => simp [listOr]
  | cons φ φs ih => simp [listOr, ih]

theorem realize_listAnd {α ι : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {O : ι → Language (Option α)} (l : List (OracleFOFormula α ι m)) (v : Fin m → Fin ℓ) :
    (listAnd l).Realize w M O v ↔ ∀ φ ∈ l, φ.Realize w M O v := by
  induction l with
  | nil => simp [listAnd]
  | cons φ φs ih => simp [listAnd, ih]

theorem isOracleFOArb_not {α ι : Type*} {m : ℕ} {φ : OracleFOFormula α ι m}
    (h : φ.IsOracleFOArb) : (not φ).IsOracleFOArb := ⟨h, trivial⟩

theorem isOracleFOArb_top {α ι : Type*} {m : ℕ} :
    (top : OracleFOFormula α ι m).IsOracleFOArb := ⟨trivial, trivial⟩

theorem isOracleFOArb_and {α ι : Type*} {m : ℕ} {φ ψ : OracleFOFormula α ι m}
    (h1 : φ.IsOracleFOArb) (h2 : ψ.IsOracleFOArb) : (and φ ψ).IsOracleFOArb :=
  ⟨⟨h1, ⟨h2, trivial⟩⟩, trivial⟩

theorem isOracleFOArb_or {α ι : Type*} {m : ℕ} {φ ψ : OracleFOFormula α ι m}
    (h1 : φ.IsOracleFOArb) (h2 : ψ.IsOracleFOArb) : (or φ ψ).IsOracleFOArb :=
  ⟨⟨h1, trivial⟩, h2⟩

theorem isOracleFOArb_all {α ι : Type*} {m : ℕ} {φ : OracleFOFormula α ι (m + 1)}
    (h : φ.IsOracleFOArb) : (all φ).IsOracleFOArb := ⟨⟨h, trivial⟩, trivial⟩

theorem isOracleFOArb_listOr {α ι : Type*} {m : ℕ} {l : List (OracleFOFormula α ι m)}
    (hl : ∀ φ ∈ l, φ.IsOracleFOArb) : (listOr l).IsOracleFOArb := by
  induction l with
  | nil => trivial
  | cons φ φs ih =>
    exact isOracleFOArb_or (hl φ List.mem_cons_self)
      (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

theorem isOracleFOArb_listAnd {α ι : Type*} {m : ℕ} {l : List (OracleFOFormula α ι m)}
    (hl : ∀ φ ∈ l, φ.IsOracleFOArb) : (listAnd l).IsOracleFOArb := by
  induction l with
  | nil => exact isOracleFOArb_top
  | cons φ φs ih =>
    exact isOracleFOArb_and (hl φ List.mem_cons_self)
      (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

/-- Substitute a 2-variable oracle formula `μ` for every occurrence of `matchRel`. -/
def substMatch {α ι : Type*} (μ : OracleFOFormula α ι 2) :
    {m : ℕ} → OracleFOFormula α ι m → OracleFOFormula α ι m
  | _, .letter a x => .letter a x
  | _, .add x y z => .add x y z
  | _, .matchRel x y => μ.rename ![x, y]
  | _, .numPred P xs => .numPred P xs
  | _, .oracle4 tag x x' y' y => .oracle4 tag x x' y' y
  | _, .falsum => .falsum
  | _, .imp φ ψ => .imp (substMatch μ φ) (substMatch μ ψ)
  | _, .ex φ => .ex (substMatch μ φ)

theorem isOracleFOArb_substMatch {α ι : Type*} {μ : OracleFOFormula α ι 2}
    (hμ : μ.IsOracleFOArb) {m : ℕ} (φ : OracleFOFormula α ι m) :
    (substMatch μ φ).IsOracleFOArb := by
  induction φ with
  | matchRel _ _ => exact hμ.rename _
  | imp _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | ex _ ih => exact ih
  | _ => trivial

theorem realize_substMatch {α ι : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {O : ι → Language (Option α)} {μ : OracleFOFormula α ι 2}
    (hμ_eq : ∀ i j : Fin ℓ, μ.Realize w (fun _ _ => False) O ![i, j] ↔ M i j)
    (φ : OracleFOFormula α ι m) (v : Fin m → Fin ℓ) :
    (substMatch μ φ).Realize w (fun _ _ => False) O v ↔ φ.Realize w M O v := by
  induction φ with
  | matchRel x y =>
    simp only [substMatch, realize_rename, Realize]
    have hcomp : v ∘ ![x, y] = ![v x, v y] := by funext k; fin_cases k <;> rfl
    rw [hcomp, hμ_eq]
  | imp _ _ ih1 ih2 => simp only [substMatch, Realize, ih1, ih2]
  | ex _ ih =>
    simp only [substMatch, Realize]
    exact exists_congr fun i => ih (Fin.snoc v i)
  | _ => rfl

/-! ### Constant-depth oracle circuit compilation (`cdReduces_of_oracleFO`) -/

/-- Lift a `Formula Unbounded.signature n` into `Formula unboundedOracleSignature n`. -/
private def liftFormulaToOracle {n : ℕ} :
    Formula Unbounded.signature n → Formula unboundedOracleSignature n
  | .input i => .input i
  | .gate op args => .gate (.base op) (fun j => liftFormulaToOracle (args j))

private theorem eval_liftFormulaToOracle {n : ℕ} (B : _root_.Language Bool)
    (F : Formula Unbounded.signature n) (x : BitString n) :
    (liftFormulaToOracle F).eval (unboundedOracleInterp B) x =
      F.eval Unbounded.interpretation x := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    simp only [liftFormulaToOracle, Formula.eval_gate, unboundedOracleInterp_base]
    exact congrArg (Unbounded.interpretation op) (funext ih)

private theorem depth_liftFormulaToOracle {n : ℕ} (F : Formula Unbounded.signature n) :
    (liftFormulaToOracle F).depth = F.depth := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    simp only [liftFormulaToOracle, Formula.depth_gate, ih]

private theorem size_liftFormulaToOracle {n : ℕ} (F : Formula Unbounded.signature n) :
    (liftFormulaToOracle F).size = F.size := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    simp only [liftFormulaToOracle, Formula.size_gate, ih]

private theorem cost_liftFormulaToOracle {n : ℕ} (F : Formula Unbounded.signature n) (r : ℕ) :
    (liftFormulaToOracle F).cost (overQueryArity r) = 0 := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    simp only [liftFormulaToOracle, Formula.cost_gate, ih, Finset.sum_const_zero, zero_add,
      overQueryArity_eq, UnboundedOracleOp.queryArity_base,
        Nat.zero_le, ↓reduceIte]

/-- Constant Boolean formula over `unboundedOracleSignature`. -/
private def constOracleFormula {n : ℕ} (b : Bool) : Formula unboundedOracleSignature n :=
  if b then Formula.gate (.base (.and 0)) Fin.elim0
  else Formula.gate (.base (.or 0)) Fin.elim0

private theorem eval_constOracleFormula {n : ℕ} (B : _root_.Language Bool) (b : Bool)
    (x : BitString n) :
    (constOracleFormula b).eval (unboundedOracleInterp B) x = b := by
  cases b <;> simp [constOracleFormula, unboundedOracleInterp_base, Unbounded.interpretation]

private theorem depth_constOracleFormula {n : ℕ} (b : Bool) :
    (constOracleFormula (n := n) b).depth = 1 := by
  cases b <;> simp [constOracleFormula]

private theorem size_constOracleFormula {n : ℕ} (b : Bool) :
    (constOracleFormula (n := n) b).size = 1 := by
  cases b <;> simp [constOracleFormula]

private theorem cost_constOracleFormula {n : ℕ} (b : Bool) (r : ℕ) :
    (constOracleFormula (n := n) b).cost (overQueryArity r) = 0 := by
  cases b <;> simp [constOracleFormula, overQueryArity_eq]

private theorem depthWith_liftFormulaToOracle {n : ℕ} (F : Formula Unbounded.signature n) :
    (liftFormulaToOracle F).depthWith UnboundedOracleOp.queryWeight = 0 := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    simp only [liftFormulaToOracle, Formula.depthWith_gate, UnboundedOracleOp.queryWeight_base,
      add_zero]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ => (ih j).le)

private theorem depthWith_constOracleFormula {n : ℕ} (b : Bool) :
    (constOracleFormula (n := n) b).depthWith UnboundedOracleOp.queryWeight = 0 := by
  cases b <;> simp [constOracleFormula, Formula.depthWith_gate]

/-- Single output bit formula for `compileOracleQuery`. -/
private noncomputable def compileOracleQueryBit {α ι : Type*} (Eα : AlphabetEncoding α)
    (Esum : AlphabetEncoding (ι ⊕ Option α)) (ℓ : ℕ) (tag : ι) (ix ix' iy' iy : Fin ℓ)
    (hord : ix.val ≤ ix'.val ∧ ix'.val < iy'.val ∧ iy'.val ≤ iy.val)
    (p : Fin ((1 + (ix'.val - ix.val + 1) + 1 + (iy.val - iy'.val + 1)) * Esum.width)) :
    Formula unboundedOracleSignature (ℓ * Eα.width) := by
  classical
  let lu : ℕ := ix'.val - ix.val + 1
  let lv : ℕ := iy.val - iy'.val + 1
  let L : ℕ := 1 + lu + 1 + lv
  let pos : ℕ := p.val / Esum.width
  let b : Fin Esum.width := ⟨p.val % Esum.width, Nat.mod_lt _ Esum.pos⟩
  exact
    if pos = 0 then constOracleFormula (Esum.encode (Sum.inl tag) b)
    else if h1 : pos ≤ lu then
      let idx : ℕ := ix.val + (pos - 1)
      let fn : BitString Eα.width → Bool := fun v =>
        if h : ∃ a : α, Eα.encode a = v then
          Esum.encode (Sum.inr (some (Classical.choose h))) b
        else false
      liftFormulaToOracle (unboundedDNF fn fun t => ⟨idx * Eα.width + t.val, by
        have hidx : idx < ℓ := by have := ix'.isLt; omega
        calc idx * Eα.width + t.val < idx * Eα.width + Eα.width :=
              Nat.add_lt_add_left t.isLt _
          _ = (idx + 1) * Eα.width := by ring
          _ ≤ ℓ * Eα.width := Nat.mul_le_mul_right _ hidx⟩)
    else if pos = lu + 1 then constOracleFormula (Esum.encode (Sum.inr none) b)
    else
      let idx : ℕ := iy'.val + (pos - (lu + 2))
      let fn : BitString Eα.width → Bool := fun v =>
        if h : ∃ a : α, Eα.encode a = v then
          Esum.encode (Sum.inr (some (Classical.choose h))) b
        else false
      liftFormulaToOracle (unboundedDNF fn fun t => ⟨idx * Eα.width + t.val, by
        have hp : p.val < Esum.width * L :=
          Nat.lt_of_lt_of_eq p.isLt (Nat.mul_comm L Esum.width)
        have hpos : pos < L := Nat.div_lt_of_lt_mul hp
        have hidx : idx < ℓ := by have := iy.isLt; omega
        calc idx * Eα.width + t.val < idx * Eα.width + Eα.width :=
              Nat.add_lt_add_left t.isLt _
          _ = (idx + 1) * Eα.width := by ring
          _ ≤ ℓ * Eα.width := Nat.mul_le_mul_right _ hidx⟩)

/-- Build the `Formula unboundedOracleSignature (ℓ * Eα.width)` for a single oracle query
`.oracle4 tag x x' y' y` at fixed assignment `v`. -/
private noncomputable def compileOracleQuery {α ι : Type*} (Eα : AlphabetEncoding α)
    (Esum : AlphabetEncoding (ι ⊕ Option α)) (ℓ : ℕ) (tag : ι) (ix ix' iy' iy : Fin ℓ) :
    Formula unboundedOracleSignature (ℓ * Eα.width) :=
  if hord : ix.val ≤ ix'.val ∧ ix'.val < iy'.val ∧ iy'.val ≤ iy.val then
    Formula.gate (.query ((1 + (ix'.val - ix.val + 1) + 1 + (iy.val - iy'.val + 1)) * Esum.width))
      (compileOracleQueryBit Eα Esum ℓ tag ix ix' iy' iy hord)
  else constOracleFormula false

private theorem eval_compileOracleQuery {α ι : Type*} (Eα : AlphabetEncoding α)
    (Esum : AlphabetEncoding (ι ⊕ Option α)) (O : ι → _root_.Language (Option α))
    {ℓ : ℕ} (tag : ι) (ix ix' iy' iy : Fin ℓ) (u : Fin ℓ → α) (x : BitString (ℓ * Eα.width))
    (hx : encodeWord Eα (List.ofFn u) = List.ofFn x) :
    (compileOracleQuery Eα Esum ℓ tag ix ix' iy' iy).eval
      (unboundedOracleInterp (encodeLang Esum (disjointUnionLang O))) x = true ↔
      ix.val ≤ ix'.val ∧ ix'.val < iy'.val ∧ iy'.val ≤ iy.val ∧
      (((List.ofFn u).drop ix.val).take (ix'.val - ix.val + 1)).map some ++ [none] ++
        (((List.ofFn u).drop iy'.val).take (iy.val - iy'.val + 1)).map some ∈ O tag := by
  classical
  unfold compileOracleQuery
  by_cases hord : ix.val ≤ ix'.val ∧ ix'.val < iy'.val ∧ iy'.val ≤ iy.val
  · simp only [hord, ↓reduceDIte, true_and]
    let lu : ℕ := ix'.val - ix.val + 1
    let lv : ℕ := iy.val - iy'.val + 1
    let L : ℕ := 1 + lu + 1 + lv
    let q : ℕ := L * Esum.width
    let uSlice : List α := ((List.ofFn u).drop ix.val).take lu
    let vSlice : List α := ((List.ofFn u).drop iy'.val).take lv
    let qWord : List (ι ⊕ Option α) :=
      Sum.inl tag :: (uSlice.map (Sum.inr ∘ some) ++ [Sum.inr none] ++ vSlice.map (Sum.inr ∘ some))
    have hlu_len : uSlice.length = lu := by have := ix'.isLt; simp [uSlice, lu]; omega
    have hlv_len : vSlice.length = lv := by have := iy.isLt; simp [vSlice, lv]; omega
    have hqWord_len : qWord.length = L := by simp [qWord, L, hlu_len, hlv_len]; omega
    have hqWord_fn : qWord = List.ofFn (fun k : Fin L => qWord[k.val]'(by omega)) :=
      List.ext_getElem (by rw [List.length_ofFn, hqWord_len]) fun t _ _ => by rw [List.getElem_ofFn]
    have hbit_eq : ∀ p : Fin q,
        (compileOracleQueryBit Eα Esum ℓ tag ix ix' iy' iy hord p).eval
          (unboundedOracleInterp (encodeLang Esum (disjointUnionLang O))) x =
        (encodeWord Esum qWord)[p.val]'(by rw [encodeWord_length, hqWord_len]; exact p.isLt) := by
      intro p
      have hpos_lt : p.val / Esum.width < L :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact p.isLt)
      let pos : Fin L := ⟨p.val / Esum.width, hpos_lt⟩
      let b : Fin Esum.width := ⟨p.val % Esum.width, Nat.mod_lt _ Esum.pos⟩
      have hp_eq : pos.val * Esum.width + b.val = p.val := by
        simpa [pos, b, Nat.mul_comm] using Nat.div_add_mod p.val Esum.width
      have hget_enc : (encodeWord Esum qWord)[p.val]'(by
          rw [encodeWord_length, hqWord_len]; exact p.isLt) =
          Esum.encode (qWord[pos.val]'(by omega)) b := by
        have h1 := encodeWord_ofFn_getElem Esum (fun k : Fin L => qWord[k.val]'(by omega)) pos b
          (by rw [← hqWord_fn, encodeWord_length, hqWord_len, hp_eq]; exact p.isLt)
        simpa only [← hqWord_fn, hp_eq] using h1
      rw [hget_enc]
      have hblock_dec : ∀ (idx : ℕ) (hidx : idx < ℓ),
          (fun t : Fin Eα.width => x ⟨idx * Eα.width + t.val, by
            calc idx * Eα.width + t.val < idx * Eα.width + Eα.width :=
                  Nat.add_lt_add_left t.isLt _
              _ = (idx + 1) * Eα.width := by ring
              _ ≤ ℓ * Eα.width := Nat.mul_le_mul_right _ hidx⟩) =
          Eα.encode (u ⟨idx, hidx⟩) := by
        intro idx hidx; funext t
        have hlt_x : idx * Eα.width + t.val < ℓ * Eα.width := by
          calc idx * Eα.width + t.val < idx * Eα.width + Eα.width :=
                Nat.add_lt_add_left t.isLt _
            _ = (idx + 1) * Eα.width := by ring
            _ ≤ ℓ * Eα.width := Nat.mul_le_mul_right _ hidx
        have h1 := encodeWord_ofFn_getElem Eα u ⟨idx, hidx⟩ t (by simp [hlt_x])
        have h2 : (encodeWord Eα (List.ofFn u))[idx * Eα.width + t.val]'(by simp [hlt_x]) =
            x ⟨idx * Eα.width + t.val, hlt_x⟩ := by simp only [hx, List.getElem_ofFn]
        exact h2.symm.trans h1
      unfold compileOracleQueryBit
      dsimp only
      by_cases hp0 : p.val / Esum.width = 0
      · simp only [hp0, ↓reduceIte, eval_constOracleFormula]
        congr 1; simp [pos, hp0, qWord]
      · simp only [hp0, ↓reduceIte]
        by_cases hp1 : p.val / Esum.width ≤ ix'.val - ix.val + 1
        · simp only [hp1, ↓reduceDIte, eval_liftFormulaToOracle, eval_unboundedDNF]
          let idx : ℕ := ix.val + (p.val / Esum.width - 1)
          have hidx : idx < ℓ := by have := ix'.isLt; omega
          have hbl := hblock_dec idx hidx
          have hex : ∃ a : α, Eα.encode a = (fun t : Fin Eα.width =>
              x ⟨idx * Eα.width + t.val, by
                calc idx * Eα.width + t.val < idx * Eα.width + Eα.width :=
                      Nat.add_lt_add_left t.isLt _
                  _ = (idx + 1) * Eα.width := by ring
                  _ ≤ ℓ * Eα.width := Nat.mul_le_mul_right _ hidx⟩) := ⟨u ⟨idx, hidx⟩, hbl.symm⟩
          rw [dite_eq_left_of_eq_true (eq_true hex)]
          have hch : Classical.choose hex = u ⟨idx, hidx⟩ :=
            Eα.injective ((Classical.choose_spec hex).trans hbl)
          rw [hch]
          congr 1
          have hpos_val : pos.val = (p.val / Esum.width - 1) + 1 := by
            dsimp only [pos]; exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp0)).symm
          simp only [qWord, hpos_val, List.getElem_cons_succ, List.append_assoc]
          rw [List.getElem_append_left (by simp [hlu_len]; dsimp only [lu]; omega),
            List.getElem_map]
          simp only [Function.comp_apply, uSlice, List.getElem_take, List.getElem_drop,
            List.getElem_ofFn, idx]
        · simp only [hp1, ↓reduceDIte]
          by_cases hp2 : p.val / Esum.width = ix'.val - ix.val + 1 + 1
          · simp only [hp2, ↓reduceIte, eval_constOracleFormula]
            congr 1
            have hpos_val : pos.val = lu + 1 := by dsimp only [pos, lu]; exact hp2
            simp only [qWord, hpos_val, List.getElem_cons_succ, List.append_assoc]
            rw [List.getElem_append_right (by simp [hlu_len])]
            simp [hlu_len]
          · simp only [hp2, ↓reduceIte, eval_liftFormulaToOracle, eval_unboundedDNF]
            let idx : ℕ := iy'.val + (p.val / Esum.width - (lu + 2))
            have hidx : idx < ℓ := by have := iy.isLt; dsimp only [idx, lu]; omega
            have hbl := hblock_dec idx hidx
            have hex : ∃ a : α, Eα.encode a = (fun t : Fin Eα.width =>
                x ⟨idx * Eα.width + t.val, by
                  calc idx * Eα.width + t.val < idx * Eα.width + Eα.width :=
                        Nat.add_lt_add_left t.isLt _
                    _ = (idx + 1) * Eα.width := by ring
                    _ ≤ ℓ * Eα.width := Nat.mul_le_mul_right _ hidx⟩) := ⟨u ⟨idx, hidx⟩, hbl.symm⟩
            rw [dite_eq_left_of_eq_true (eq_true hex)]
            have hch : Classical.choose hex = u ⟨idx, hidx⟩ :=
              Eα.injective ((Classical.choose_spec hex).trans hbl)
            rw [hch]
            congr 1
            have hpos_val : pos.val = (p.val / Esum.width - 1) + 1 := by dsimp only [pos]; omega
            simp only [qWord, hpos_val, List.getElem_cons_succ, List.append_assoc]
            rw [List.getElem_append_right (by simp [hlu_len]; omega)]
            have hsub : p.val / Esum.width - 1 - (uSlice.map (Sum.inr (α := ι) ∘ some)).length =
                (p.val / Esum.width - (lu + 2)) + 1 := by simp [hlu_len]; omega
            simp only [List.singleton_append, hsub, List.getElem_cons_succ, List.getElem_map]
            simp only [Function.comp_apply, vSlice, List.getElem_take, List.getElem_drop,
              List.getElem_ofFn, idx]
    simp only [Formula.eval_gate, unboundedOracleInterp_query, Language.slice_eq_true_iff]
    have hofFn : List.ofFn (fun p : Fin q =>
        (compileOracleQueryBit Eα Esum ℓ tag ix ix' iy' iy hord p).eval
          (unboundedOracleInterp (encodeLang Esum (disjointUnionLang O))) x) =
        encodeWord Esum qWord :=
      List.ext_getElem (by simp [encodeWord_length, hqWord_len, q]) fun t ht₁ _ => by
        rw [List.getElem_ofFn]
        exact hbit_eq ⟨t, by simp only [List.length_ofFn] at ht₁; exact ht₁⟩
    rw [hofFn, encodeWord_mem_encodeLang, mem_disjointUnionLang]
    have hqWord_eq : qWord = Sum.inl tag ::
        (uSlice.map some ++ [none] ++ vSlice.map some).map Sum.inr := by
      simp [qWord, List.map_append, List.map_map]
    rw [hqWord_eq]
    constructor
    · rintro ⟨tag', w', heq, hw'⟩
      have ⟨h1, h2⟩ := List.cons.inj heq
      cases Sum.inl.inj h1
      have hw_eq := List.map_injective_iff.mpr Sum.inr_injective h2
      rwa [hw_eq]
    · intro hmem
      exact ⟨tag, uSlice.map some ++ [none] ++ vSlice.map some, rfl, hmem⟩
  · simp only [hord, ↓reduceDIte, eval_constOracleFormula, Bool.false_eq_true, false_iff]
    intro h; exact hord ⟨h.1, h.2.1, h.2.2.1⟩

private theorem depth_compileOracleQuery_le {α ι : Type*} (Eα : AlphabetEncoding α)
    (Esum : AlphabetEncoding (ι ⊕ Option α)) (ℓ : ℕ) (tag : ι) (ix ix' iy' iy : Fin ℓ) :
    (compileOracleQuery Eα Esum ℓ tag ix ix' iy' iy).depth ≤ 4 := by
  classical
  unfold compileOracleQuery
  split_ifs with hord
  · rw [Formula.depth_gate]
    refine Nat.add_le_add_right (Finset.sup_le fun p _ => ?_) 1
    unfold compileOracleQueryBit; dsimp only
    split_ifs
    · rw [depth_constOracleFormula]; decide
    · rw [depth_liftFormulaToOracle]; exact depth_unboundedDNF_le _ _
    · rw [depth_constOracleFormula]; decide
    · rw [depth_liftFormulaToOracle]; exact depth_unboundedDNF_le _ _
  · rw [depth_constOracleFormula]; decide

private theorem size_compileOracleQuery_le {α ι : Type*} (Eα : AlphabetEncoding α)
    (Esum : AlphabetEncoding (ι ⊕ Option α)) (ℓ : ℕ) (tag : ι) (ix ix' iy' iy : Fin ℓ) :
    (compileOracleQuery Eα Esum ℓ tag ix ix' iy' iy).size ≤
      (ℓ + 2) * Esum.width * (2 ^ Eα.width * (Eα.width + 1) + 1) + 1 := by
  classical
  let K := 2 ^ Eα.width * (Eα.width + 1) + 1
  unfold compileOracleQuery
  split_ifs with hord
  · rw [Formula.size_gate]
    let q := (1 + (ix'.val - ix.val + 1) + 1 + (iy.val - iy'.val + 1)) * Esum.width
    have hL : 1 + (ix'.val - ix.val + 1) + 1 + (iy.val - iy'.val + 1) ≤ ℓ + 2 := by
      have := iy.isLt; omega
    have hq : q ≤ (ℓ + 2) * Esum.width := Nat.mul_le_mul_right _ hL
    have hsum : ∑ p : Fin q,
        (compileOracleQueryBit Eα Esum ℓ tag ix ix' iy' iy hord p).size ≤ q * K := by
      calc ∑ p : Fin q, (compileOracleQueryBit Eα Esum ℓ tag ix ix' iy' iy hord p).size
          ≤ ∑ _p : Fin q, K := Finset.sum_le_sum fun p _ => by
            unfold compileOracleQueryBit; dsimp only
            split_ifs
            · rw [size_constOracleFormula]; dsimp only [K]; omega
            · rw [size_liftFormulaToOracle]; exact size_unboundedDNF_le _ _
            · rw [size_constOracleFormula]; dsimp only [K]; omega
            · rw [size_liftFormulaToOracle]; exact size_unboundedDNF_le _ _
        _ = q * K := by simp
    have hmul := Nat.mul_le_mul_right K hq
    exact Nat.add_le_add_right (hsum.trans hmul) 1
  · rw [size_constOracleFormula]; omega

private theorem cost_compileOracleQuery {α ι : Type*} (Eα : AlphabetEncoding α)
    (Esum : AlphabetEncoding (ι ⊕ Option α)) (ℓ : ℕ) (tag : ι) (ix ix' iy' iy : Fin ℓ) :
    (compileOracleQuery Eα Esum ℓ tag ix ix' iy' iy).cost
      (overQueryArity ((ℓ + 2) * Esum.width)) = 0 := by
  classical
  unfold compileOracleQuery
  split_ifs with hord
  · rw [Formula.cost_gate]
    let q := (1 + (ix'.val - ix.val + 1) + 1 + (iy.val - iy'.val + 1)) * Esum.width
    have hL : 1 + (ix'.val - ix.val + 1) + 1 + (iy.val - iy'.val + 1) ≤ ℓ + 2 := by
      have := iy.isLt; omega
    have hq : q ≤ (ℓ + 2) * Esum.width := Nat.mul_le_mul_right _ hL
    have hsum : ∑ p : Fin q, (compileOracleQueryBit Eα Esum ℓ tag ix ix' iy' iy hord p).cost
        (overQueryArity ((ℓ + 2) * Esum.width)) = 0 := Finset.sum_eq_zero fun p _ => by
      unfold compileOracleQueryBit; dsimp only
      split_ifs
      · exact cost_constOracleFormula _ _
      · exact cost_liftFormulaToOracle _ _
      · exact cost_constOracleFormula _ _
      · exact cost_liftFormulaToOracle _ _
    change (∑ p : Fin q, (compileOracleQueryBit Eα Esum ℓ tag ix ix' iy' iy hord p).cost
      (overQueryArity ((ℓ + 2) * Esum.width))) + overQueryArity ((ℓ + 2) * Esum.width) (.query q)
      = 0
    simp [hsum, overQueryArity_eq, hq]
  · exact cost_constOracleFormula _ _

private theorem depthWith_compileOracleQuery_le {α ι : Type*} (Eα : AlphabetEncoding α)
    (Esum : AlphabetEncoding (ι ⊕ Option α)) (ℓ : ℕ) (tag : ι) (ix ix' iy' iy : Fin ℓ) :
    (compileOracleQuery Eα Esum ℓ tag ix ix' iy' iy).depthWith
      UnboundedOracleOp.queryWeight ≤ 1 := by
  classical
  unfold compileOracleQuery
  split_ifs with hord
  · rw [Formula.depthWith_gate]
    have hsup : (Finset.univ.sup fun p =>
        (compileOracleQueryBit Eα Esum ℓ tag ix ix' iy' iy hord p).depthWith
          UnboundedOracleOp.queryWeight) = 0 :=
      Nat.eq_zero_of_le_zero <| Finset.sup_le fun p _ => by
        unfold compileOracleQueryBit; dsimp only
        split_ifs
        · exact (depthWith_constOracleFormula _).le
        · exact (depthWith_liftFormulaToOracle _).le
        · exact (depthWith_constOracleFormula _).le
        · exact (depthWith_liftFormulaToOracle _).le
    rw [hsup, zero_add, UnboundedOracleOp.queryWeight_query]
  · rw [depthWith_constOracleFormula false]; exact Nat.zero_le 1

/-- Quantifier depth of an `OracleFOFormula`. -/
private def quantDepth {α ι : Type*} : {m : ℕ} → OracleFOFormula α ι m → ℕ
  | _, .imp φ ψ => max (quantDepth φ) (quantDepth ψ)
  | _, .ex φ => quantDepth φ + 1
  | _, _ => 0

/-- Constant depth bound of compiling `φ` to an oracle formula. -/
private def compileDepthBound {α ι : Type*} : {m : ℕ} → OracleFOFormula α ι m → ℕ
  | _, .letter _ _ => 3
  | _, .oracle4 _ _ _ _ _ => 4
  | _, .imp φ ψ => max (compileDepthBound φ) (compileDepthBound ψ) + 2
  | _, .ex φ => compileDepthBound φ + 1
  | _, _ => 1

/-- Leading size multiplier (per `(ℓ + 1) ^ (quantDepth φ + 1)`). -/
private def compileSizeConst {α ι : Type*} (kα ksum : ℕ) : {m : ℕ} → OracleFOFormula α ι m → ℕ
  | _, .letter _ _ => 2 ^ kα * (kα + 1) + 1
  | _, .oracle4 _ _ _ _ _ => 2 * ksum * (2 ^ kα * (kα + 1) + 1) + 1
  | _, .imp φ ψ => compileSizeConst kα ksum φ + compileSizeConst kα ksum ψ + 2
  | _, .ex φ => compileSizeConst kα ksum φ + 1
  | _, _ => 1

/-- Compile a match-free `OracleFOFormula α ι m` at length `ℓ` and assignment `v` into a
`Formula unboundedOracleSignature (ℓ * Eα.width)`. -/
private noncomputable def compileOracleFO {α ι : Type*} (Eα : AlphabetEncoding α)
    (Esum : AlphabetEncoding (ι ⊕ Option α)) (ℓ : ℕ) :
    {m : ℕ} → OracleFOFormula α ι m → (Fin m → Fin ℓ) →
      Formula unboundedOracleSignature (ℓ * Eα.width)
  | _, .letter a y, v =>
      liftFormulaToOracle (unboundedDNF (fun bs => decide (bs = Eα.encode a)) fun t =>
        ⟨(v y).val * Eα.width + t.val, by
          calc (v y).val * Eα.width + t.val < (v y).val * Eα.width + Eα.width :=
                Nat.add_lt_add_left t.isLt _
            _ = ((v y).val + 1) * Eα.width := by ring
            _ ≤ ℓ * Eα.width := Nat.mul_le_mul_right _ (v y).isLt⟩)
  | _, .add x y z, v => constOracleFormula (decide ((v x).val + (v y).val + 1 = (v z).val))
  | _, .matchRel _ _, _ => constOracleFormula false
  | _, .numPred P xs, v => by
      classical exact constOracleFormula (decide (P fun j => (v (xs j)).val + 1))
  | _, .oracle4 tag x x' y' y, v => compileOracleQuery Eα Esum ℓ tag (v x) (v x') (v y') (v y)
  | _, .falsum, _ => constOracleFormula false
  | _, .imp φ ψ, v =>
      Formula.gate (.base (.or 2))
        ![Formula.gate (.base .not) ![compileOracleFO Eα Esum ℓ φ v],
          compileOracleFO Eα Esum ℓ ψ v]
  | _, .ex φ, v =>
      Formula.gate (.base (.or ℓ)) (fun i : Fin ℓ => compileOracleFO Eα Esum ℓ φ (Fin.snoc v i))

private theorem eval_compileOracleFO {α ι : Type*} (Eα : AlphabetEncoding α)
    (Esum : AlphabetEncoding (ι ⊕ Option α)) (O : ι → _root_.Language (Option α))
    {ℓ m : ℕ} (φ : OracleFOFormula α ι m) (hφ : φ.IsOracleFOArb) (v : Fin m → Fin ℓ)
    (u : Fin ℓ → α) (x : BitString (ℓ * Eα.width))
    (hx : encodeWord Eα (List.ofFn u) = List.ofFn x) :
    (compileOracleFO Eα Esum ℓ φ v).eval
      (unboundedOracleInterp (encodeLang Esum (disjointUnionLang O))) x = true ↔
      φ.Realize u (fun _ _ => False) O v := by
  induction φ with
  | letter a y =>
    simp only [compileOracleFO, eval_liftFormulaToOracle, eval_unboundedDNF, decide_eq_true_eq,
      Realize]
    have hfun : (fun t : Fin Eα.width => x ⟨(v y).val * Eα.width + t.val, by
        calc (v y).val * Eα.width + t.val < (v y).val * Eα.width + Eα.width :=
              Nat.add_lt_add_left t.isLt _
          _ = ((v y).val + 1) * Eα.width := by ring
          _ ≤ ℓ * Eα.width := Nat.mul_le_mul_right _ (v y).isLt⟩) = Eα.encode (u (v y)) := by
      funext t
      have hlt : (v y).val * Eα.width + t.val < ℓ * Eα.width := by
        calc (v y).val * Eα.width + t.val < (v y).val * Eα.width + Eα.width :=
              Nat.add_lt_add_left t.isLt _
          _ = ((v y).val + 1) * Eα.width := by ring
          _ ≤ ℓ * Eα.width := Nat.mul_le_mul_right _ (v y).isLt
      have h1 := encodeWord_ofFn_getElem Eα u (v y) t (by simp [hlt])
      have h2 : (encodeWord Eα (List.ofFn u))[(v y).val * Eα.width + t.val]'(by simp [hlt]) =
          x ⟨(v y).val * Eα.width + t.val, hlt⟩ := by simp only [hx, List.getElem_ofFn]
      exact h2.symm.trans h1
    rw [hfun]
    exact ⟨fun h => Eα.injective h, fun h => by rw [h]⟩
  | add _ _ _ => simp [compileOracleFO, eval_constOracleFormula, Realize]
  | matchRel _ _ => exact False.elim hφ
  | numPred _ _ => simp [compileOracleFO, eval_constOracleFormula, Realize]
  | oracle4 tag x' x'' y'' y' =>
    exact eval_compileOracleQuery Eα Esum O tag (v x') (v x'') (v y'') (v y') u x hx
  | falsum => simp [compileOracleFO, eval_constOracleFormula, Realize]
  | imp φ ψ ih1 ih2 =>
    simp only [compileOracleFO, Formula.eval_gate, unboundedOracleInterp_base,
      Unbounded.interpretation, decide_eq_true_eq, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.not_eq_true', Bool.eq_false_iff,
      ih2 hφ.2, Realize]
    rw [ne_eq, ih1 hφ.1 v]
    tauto
  | ex φ ih =>
    simp only [compileOracleFO, Formula.eval_gate, unboundedOracleInterp_base,
      Unbounded.interpretation, decide_eq_true_eq, Realize]
    exact exists_congr fun i => ih hφ (Fin.snoc v i)

private theorem depth_compileOracleFO_le {α ι : Type*} (Eα : AlphabetEncoding α)
    (Esum : AlphabetEncoding (ι ⊕ Option α)) {ℓ m : ℕ} (φ : OracleFOFormula α ι m)
    (v : Fin m → Fin ℓ) :
    (compileOracleFO Eα Esum ℓ φ v).depth ≤ compileDepthBound φ := by
  induction φ with
  | letter _ _ => rw [compileOracleFO, depth_liftFormulaToOracle]; exact depth_unboundedDNF_le _ _
  | oracle4 _ _ _ _ _ => exact depth_compileOracleQuery_le Eα Esum ℓ _ _ _ _ _
  | imp φ ψ ih1 ih2 =>
    simp only [compileOracleFO, compileDepthBound, Formula.depth_gate]
    have hsup : Finset.univ.sup (fun i : Fin 2 =>
        (![Formula.gate (σ := unboundedOracleSignature) (.base .not)
            ![compileOracleFO Eα Esum ℓ φ v],
           compileOracleFO Eα Esum ℓ ψ v] i).depth) ≤
        max (compileDepthBound φ) (compileDepthBound ψ) + 1 := by
      refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · change (Formula.gate (σ := unboundedOracleSignature) (.base .not)
            ![compileOracleFO Eα Esum ℓ φ v]).depth ≤ _
        rw [Formula.depth_gate]
        have h1 : (Finset.univ.sup fun j : Fin 1 =>
            (![compileOracleFO Eα Esum ℓ φ v] j).depth) ≤ compileDepthBound φ := by
          refine Finset.sup_le fun j _ => ?_; fin_cases j; exact ih1 v
        exact Nat.add_le_add_right (h1.trans (le_max_left _ _)) 1
      · exact (ih2 v).trans ((le_max_right _ _).trans (Nat.le_succ _))
    exact Nat.add_le_add_right hsup 1
  | ex φ ih =>
    simp only [compileOracleFO, compileDepthBound, Formula.depth_gate]
    exact Nat.add_le_add_right (Finset.sup_le fun i _ => ih (Fin.snoc v i)) 1
  | _ => simp [compileOracleFO, compileDepthBound, depth_constOracleFormula]

private theorem size_compileOracleFO_le {α ι : Type*} (Eα : AlphabetEncoding α)
    (Esum : AlphabetEncoding (ι ⊕ Option α)) {ℓ m : ℕ} (φ : OracleFOFormula α ι m)
    (v : Fin m → Fin ℓ) :
    (compileOracleFO Eα Esum ℓ φ v).size ≤
      (ℓ + 1) ^ (quantDepth φ + 1) * compileSizeConst Eα.width Esum.width φ := by
  induction φ with
  | letter a y =>
    simp only [compileOracleFO, size_liftFormulaToOracle, quantDepth, compileSizeConst]
    have h1 := size_unboundedDNF_le (fun bs => decide (bs = Eα.encode a)) (fun t =>
      ⟨(v y).val * Eα.width + t.val, by
        calc (v y).val * Eα.width + t.val < (v y).val * Eα.width + Eα.width :=
              Nat.add_lt_add_left t.isLt _
          _ = ((v y).val + 1) * Eα.width := by ring
          _ ≤ ℓ * Eα.width := Nat.mul_le_mul_right _ (v y).isLt⟩)
    calc _ ≤ 2 ^ Eα.width * (Eα.width + 1) + 1 := h1
      _ = 1 * (2 ^ Eα.width * (Eα.width + 1) + 1) := (one_mul _).symm
      _ ≤ (ℓ + 1) ^ 1 * (2 ^ Eα.width * (Eα.width + 1) + 1) :=
          Nat.mul_le_mul_right _ (by simp)
  | oracle4 tag x x' y' y =>
    simp only [compileOracleFO, quantDepth, compileSizeConst, zero_add, pow_one]
    have h1 := size_compileOracleQuery_le Eα Esum ℓ tag (v x) (v x') (v y') (v y)
    have h2 : ℓ + 2 ≤ 2 * (ℓ + 1) := by omega
    have h3 : (ℓ + 2) * Esum.width * (2 ^ Eα.width * (Eα.width + 1) + 1) ≤
        2 * (ℓ + 1) * Esum.width * (2 ^ Eα.width * (Eα.width + 1) + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
    have h4 : (ℓ + 1) * (2 * Esum.width * (2 ^ Eα.width * (Eα.width + 1) + 1) + 1) =
        2 * (ℓ + 1) * Esum.width * (2 ^ Eα.width * (Eα.width + 1) + 1) + (ℓ + 1) := by ring
    omega
  | imp φ ψ ih1 ih2 =>
    simp only [compileOracleFO, Formula.size_gate, quantDepth, compileSizeConst, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_one]
    have h1 : (compileOracleFO Eα Esum ℓ φ v).size ≤
        (ℓ + 1) ^ (max (quantDepth φ) (quantDepth ψ) + 1) *
          compileSizeConst Eα.width Esum.width φ :=
      (ih1 v).trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (Nat.succ_pos ℓ) (Nat.add_le_add_right (le_max_left _ _) 1)))
    have h2 : (compileOracleFO Eα Esum ℓ ψ v).size ≤
        (ℓ + 1) ^ (max (quantDepth φ) (quantDepth ψ) + 1) *
          compileSizeConst Eα.width Esum.width ψ :=
      (ih2 v).trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (Nat.succ_pos ℓ) (Nat.add_le_add_right (le_max_right _ _) 1)))
    have hpow : 1 ≤ (ℓ + 1) ^ (max (quantDepth φ) (quantDepth ψ) + 1) :=
      Nat.one_le_pow _ _ (Nat.succ_pos ℓ)
    nlinarith
  | ex φ ih =>
    simp only [compileOracleFO, Formula.size_gate, quantDepth, compileSizeConst]
    have hsum : ∑ i : Fin ℓ, (compileOracleFO Eα Esum ℓ φ (Fin.snoc v i)).size ≤
        ℓ * ((ℓ + 1) ^ (quantDepth φ + 1) * compileSizeConst Eα.width Esum.width φ) := by
      calc ∑ i : Fin ℓ, (compileOracleFO Eα Esum ℓ φ (Fin.snoc v i)).size
          ≤ ∑ _i : Fin ℓ,
              ((ℓ + 1) ^ (quantDepth φ + 1) * compileSizeConst Eα.width Esum.width φ) :=
            Finset.sum_le_sum fun i _ => ih (Fin.snoc v i)
        _ = ℓ * ((ℓ + 1) ^ (quantDepth φ + 1) * compileSizeConst Eα.width Esum.width φ) := by simp
    have hle : ℓ * ((ℓ + 1) ^ (quantDepth φ + 1) * compileSizeConst Eα.width Esum.width φ) ≤
        (ℓ + 1) * ((ℓ + 1) ^ (quantDepth φ + 1) * compileSizeConst Eα.width Esum.width φ) :=
      Nat.mul_le_mul_right _ (Nat.le_succ ℓ)
    have h1 : 1 ≤ (ℓ + 1) ^ (quantDepth φ + 2) := Nat.one_le_pow _ _ (Nat.succ_pos ℓ)
    have hpow : (ℓ + 1) ^ (quantDepth φ + 2) = (ℓ + 1) * (ℓ + 1) ^ (quantDepth φ + 1) := by
      rw [pow_succ']
    nlinarith
  | _ =>
    simp only [compileOracleFO, size_constOracleFormula, quantDepth, compileSizeConst, zero_add,
      pow_one, mul_one]
    omega

private theorem cost_compileOracleFO {α ι : Type*} (Eα : AlphabetEncoding α)
    (Esum : AlphabetEncoding (ι ⊕ Option α)) {ℓ m : ℕ} (φ : OracleFOFormula α ι m)
    (v : Fin m → Fin ℓ) :
    (compileOracleFO Eα Esum ℓ φ v).cost (overQueryArity ((ℓ + 2) * Esum.width)) = 0 := by
  induction φ with
  | letter _ _ => exact cost_liftFormulaToOracle _ _
  | oracle4 _ _ _ _ _ => exact cost_compileOracleQuery Eα Esum ℓ _ _ _ _ _
  | imp φ ψ ih1 ih2 =>
    simp only [compileOracleFO, Formula.cost_gate, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_one, ih1 v, ih2 v, overQueryArity_eq,
      UnboundedOracleOp.queryArity_base, Nat.zero_le,
        ↓reduceIte, add_zero]
  | ex φ ih =>
    simp only [compileOracleFO, Formula.cost_gate, overQueryArity_eq,
      UnboundedOracleOp.queryArity_base,
      Nat.zero_le, ↓reduceIte, add_zero]
    exact Finset.sum_eq_zero fun i _ => ih (Fin.snoc v i)
  | _ => exact cost_constOracleFormula _ _

private theorem depthWith_compileOracleFO_le {α ι : Type*} (Eα : AlphabetEncoding α)
    (Esum : AlphabetEncoding (ι ⊕ Option α)) {ℓ m : ℕ} (φ : OracleFOFormula α ι m)
    (v : Fin m → Fin ℓ) :
    (compileOracleFO Eα Esum ℓ φ v).depthWith UnboundedOracleOp.queryWeight ≤ 1 := by
  induction φ with
  | letter _ _ =>
    dsimp only [compileOracleFO]; rw [depthWith_liftFormulaToOracle]; exact Nat.zero_le 1
  | oracle4 _ _ _ _ _ => exact depthWith_compileOracleQuery_le Eα Esum ℓ _ _ _ _ _
  | imp φ ψ ih1 ih2 =>
    simp only [compileOracleFO, Formula.depthWith_gate, UnboundedOracleOp.queryWeight_base,
      add_zero]
    refine Finset.sup_le fun j _ => ?_
    rcases j with ⟨_ | k, hj⟩
    · change (Formula.gate (σ := unboundedOracleSignature) (.base .not)
        ![compileOracleFO Eα Esum ℓ φ v]).depthWith UnboundedOracleOp.queryWeight ≤ 1
      rw [Formula.depthWith_gate, UnboundedOracleOp.queryWeight_base, add_zero]
      exact Finset.sup_le fun t _ => by fin_cases t; exact ih1 v
    · have hk : k = 0 := by change _ < 2 at hj; omega
      subst hk
      exact ih2 v
  | ex φ ih =>
    simp only [compileOracleFO, Formula.depthWith_gate, UnboundedOracleOp.queryWeight_base,
      add_zero]
    exact Finset.sup_le fun i _ => ih (Fin.snoc v i)
  | _ =>
    dsimp only [compileOracleFO]; rw [depthWith_constOracleFormula]; exact Nat.zero_le 1

private theorem realize_congr_length {α ι : Type*} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ = ℓ₂)
    (w₁ : Fin ℓ₁ → α) (w₂ : Fin ℓ₂ → α) (hw : ∀ i : Fin ℓ₁, w₁ i = w₂ (Fin.cast h i))
    (O : ι → _root_.Language (Option α)) (φ : OracleFOFormula α ι 0) :
    φ.Realize w₁ (fun _ _ => False) O Fin.elim0 ↔
      φ.Realize w₂ (fun _ _ => False) O Fin.elim0 := by
  subst h
  have hfun : w₁ = w₂ := funext fun i => hw i
  rw [hfun]

/-- **Oracle-aided $\mathrm{FO}[\mathsf{arb}]$ compilation**: every match-free `OracleFOFormula`
sentence `φ` defines a language constant-depth reducible to `disjointUnionLang O`. -/
theorem cdReduces_of_oracleFO {α ι : Type*} (Eα : AlphabetEncoding α)
    (Esum : AlphabetEncoding (ι ⊕ Option α)) (O : ι → _root_.Language (Option α))
    (φ : OracleFOFormula α ι 0) (hφ : φ.IsOracleFOArb) :
    CDReduces Eα Esum (φ.language O) (disjointUnionLang O) := by
  classical
  let K : ℕ := 2 ^ Eα.width * (Eα.width + 1) + 1
  let D : ℕ := max (compileDepthBound φ) 4 + 1
  let e : ℕ := quantDepth φ + 1
  let C : ℕ := compileSizeConst Eα.width Esum.width φ + K + 2
  refine ⟨D, fun n => C * (n + 1) ^ e + 4, fun n => (n + 2) * Esum.width,
    by fun_prop, by fun_prop, fun n => ?_⟩
  by_cases hdiv : Eα.width ∣ n
  · obtain ⟨ℓ, hℓ⟩ := hdiv
    have hmul : ℓ * Eα.width = n := by rw [Nat.mul_comm, ← hℓ]
    have hℓ_le : ℓ ≤ n := by rw [← hmul]; exact Nat.le_mul_of_pos_right ℓ Eα.pos
    let wmap := Circuit.wiring unboundedOracleSignature
      (fun t : Fin (ℓ * Eα.width) => Fin.cast hmul t)
    let validC : Circuit unboundedOracleSignature n 1 :=
      ((validEncodingCircuit Eα ℓ).mapOp toUnboundedOracle).comp wmap
    let phiC : Circuit unboundedOracleSignature n 1 :=
      (compileOracleFO Eα Esum ℓ φ Fin.elim0).toCircuit.comp wmap
    let fullC : Circuit unboundedOracleSignature n 1 :=
      Unbounded.binCircuit toUnboundedOracle (.and 2) rfl validC phiC
    refine ⟨fullC, fun x => ?_, ?_, ?_, ?_, ?_⟩
    · funext o; rw [Subsingleton.elim o 0, single_apply]
      apply Bool.eq_iff_iff.mpr
      rw [Language.slice_eq_true_iff, mem_encodeLang_iff]
      simp only [fullC, Unbounded.eval_binCircuit_and, Bool.and_eq_true, validC, phiC, wmap,
        Circuit.eval_comp, Circuit.eval_mapOp (I := Unbounded.interpretation),
        Circuit.eval_wiring, Formula.eval_toCircuit, eval_validEncodingCircuit]
      constructor
      · rintro ⟨⟨u, hu⟩, hphi⟩
        refine ⟨List.ofFn u, ?_, ?_⟩
        · have hev := (eval_compileOracleFO Eα Esum O φ hφ Fin.elim0 u
            (x ∘ Fin.cast hmul) hu.symm).mp hphi
          exact (realize_congr_length List.length_ofFn _ u
            (fun i => by simp [Fin.cast]) O φ).mpr hev
        · rw [← hu]
          exact List.ext_getElem (by simp [hmul]) fun i _ _ => by simp
      · rintro ⟨w, hw, henc⟩
        have hwlen : w.length = ℓ := by
          have := congrArg List.length henc
          rw [encodeWord_length, List.length_ofFn, ← hmul] at this
          exact Nat.eq_of_mul_eq_mul_right Eα.pos this
        let u : Fin ℓ → α := fun i => w[i.val]'(by omega)
        have hwu : List.ofFn u = w :=
          List.ext_getElem (by simp [hwlen]) fun i _ _ => by simp [u]
        have hu : List.ofFn (x ∘ Fin.cast hmul) = encodeWord Eα (List.ofFn u) := by
          rw [hwu, henc]
          exact List.ext_getElem (by simp [hmul]) fun i _ _ => by simp
        refine ⟨⟨u, hu⟩, (eval_compileOracleFO Eα Esum O φ hφ Fin.elim0 u
          (x ∘ Fin.cast hmul) hu.symm).mpr ?_⟩
        exact (realize_congr_length hwlen _ u (fun _ => rfl) O φ).mp hw
    · refine (Unbounded.depth_binCircuit_le _ rfl validC phiC).trans ?_
      have hv : validC.depth ≤ 4 :=
        (Circuit.depth_comp_le _ _).trans
          (by rw [Circuit.depth_wiring, Circuit.depth_mapOp]
              exact depth_validEncodingCircuit_le Eα ℓ)
      have hp : phiC.depth ≤ compileDepthBound φ :=
        (Circuit.depth_comp_le _ _).trans
          (by rw [Circuit.depth_wiring]
              exact (Formula.depth_toCircuit_le _).trans
                (depth_compileOracleFO_le Eα Esum φ Fin.elim0))
      dsimp only [D]; omega
    · rw [Unbounded.size_binCircuit]
      have hv : validC.size ≤ ℓ * K + 1 := by
        simp only [validC, wmap, Circuit.size_comp, Circuit.size_mapOp, Circuit.size_wiring,
          zero_add]
        exact size_validEncodingCircuit_le Eα ℓ
      have hp : phiC.size ≤ (ℓ + 1) ^ e * compileSizeConst Eα.width Esum.width φ := by
        simp only [phiC, wmap, Circuit.size_comp, Circuit.size_wiring, zero_add,
          Formula.size_toCircuit]
        exact size_compileOracleFO_le Eα Esum φ Fin.elim0
      have hpow1 : ℓ + 1 ≤ (n + 1) ^ e := by
        calc ℓ + 1 ≤ n + 1 := by omega
          _ = (n + 1) ^ 1 := (pow_one _).symm
          _ ≤ (n + 1) ^ e := Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp only [e]; omega)
      have hpow2 : (ℓ + 1) ^ e ≤ (n + 1) ^ e := Nat.pow_le_pow_left (by omega) _
      have hK1 : ℓ * K ≤ (n + 1) ^ e * K :=
        Nat.mul_le_mul_right K ((Nat.le_succ ℓ).trans hpow1)
      have hC2 : (ℓ + 1) ^ e * compileSizeConst Eα.width Esum.width φ ≤
          (n + 1) ^ e * compileSizeConst Eα.width Esum.width φ :=
        Nat.mul_le_mul_right _ hpow2
      have htot : (ℓ * K + 1) + ((ℓ + 1) ^ e * compileSizeConst Eα.width Esum.width φ) + 1 ≤
          C * (n + 1) ^ e + 4 := by
        dsimp only [C]; nlinarith [Nat.one_le_pow e (n + 1) (Nat.succ_pos n)]
      dsimp only; omega
    · have hvalid_ar : OracleArityAtMost validC ((n + 2) * Esum.width) := by
        refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _) ?_
        rw [oracleArityAtMost_iff]; intro k; exact k.elim0
      have hphi_ar : OracleArityAtMost phiC ((n + 2) * Esum.width) := by
        refine oracleArityAtMost_comp ?_ (by rw [oracleArityAtMost_iff]; intro k; exact k.elim0)
        refine oracleArityAtMost_mono ?_ (Nat.mul_le_mul_right _ (by omega : ℓ + 2 ≤ n + 2))
        refine oracleArityAtMost_of_cost_eq_zero ?_
        rw [Formula.cost_toCircuit]
        exact cost_compileOracleFO Eα Esum φ Fin.elim0
      exact oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
        (oracleArityAtMost_append hvalid_ar hphi_ar)
    · have hvalid_no : NoOracleToOraclePath validC :=
        (oracleFree_comp (oracleFree_mapOp _) (oracleFree_wiring _)).noOracleToOraclePath
      have hphi_no : NoOracleToOraclePath phiC :=
        noOracleToOraclePath_comp_left
          (noOracleToOraclePath_toCircuit _ (depthWith_compileOracleFO_le Eα Esum φ Fin.elim0))
          (oracleFree_wiring _)
      exact noOracleToOraclePath_binCircuit (.and 2) rfl hvalid_no hphi_no
  · refine ⟨(Unbounded.constCircuit (Signature.Hom.id _) false).mapOp toUnboundedOracle,
      fun x => ?_,
      by rw [Circuit.depth_mapOp]
         exact (Unbounded.depth_constCircuit_le false).trans (by dsimp only [D]; omega),
      by rw [Circuit.size_mapOp, Unbounded.size_constCircuit]; dsimp only; omega,
      oracleArityAtMost_mapOp _ _, noOracleToOraclePath_mapOp _⟩
    funext o
    rw [Subsingleton.elim o 0, single_apply, Circuit.eval_mapOp (I := Unbounded.interpretation),
      Unbounded.eval_constCircuit]
    symm; rw [Bool.eq_false_iff]; intro hmem
    rw [Language.slice_eq_true_iff, mem_encodeLang_iff] at hmem
    obtain ⟨w, _, henc⟩ := hmem
    have hlen := congrArg List.length henc
    rw [encodeWord_length, List.length_ofFn] at hlen
    exact hdiv ⟨w.length, by rw [Nat.mul_comm]; exact hlen.symm⟩

end OracleFOFormula

/-! ### Section 5.4 languages $M_e$, computable set $\mathcal{Z}$, alphabet $\Upsilon$, $N_e$, and
grammars $G_e$ -/

/-- Marked stabilizer-context language $M_e$ for an arbitrary $\mathrm{Ext}$-algebra morphism `f`:
$M_e = \{ u \# v \mid (u, v) \in \mathrm{Con}(\Sigma),\; \Delta(u) > 0,\;
e \circ \psi(\mathrm{ext}_{u,v}) = e \}$ (`longversion.tex:5535`). -/
@[expose] def langMeHom {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (f : FreeExtHom V E) (e : E.O) : Language (Option α) :=
  { w | ∃ c : Context V,
      w = c.left.map some ++ [none] ++ c.right.map some ∧
      0 < c.delta ∧ e * f.toFunO c = e }

/-- Marked stabilizer-context language $M_e$ for the syntactic morphism $(\varphi_L, \psi_L)$. -/
abbrev langMe {α : Type*} (V : VPAlphabet α) (L : Language α)
    (e : (syntacticExtAlgebra V L).O) : Language (Option α) :=
  langMeHom (syntacticHom V L) e

/-- The set $\mathcal{Z} = \{ e \in O_L \mid e \text{ is } \varphi_L(L)\text{-reachable and }
\mathcal{U}_e \text{ is not length-synchronous} \}$ (`longversion.tex:5559`). -/
@[expose] def nonSyncReachableSet {α : Type*} (V : VPAlphabet α) (L : Language α) :
    Set (syntacticExtAlgebra V L).O :=
  { e | IsReachableO (syntacticExtAlgebra V L)
        ((syntacticHom V L).toFunR '' { w : WellMatchedWord V | w.val ∈ L }) e ∧
      ¬ IsLengthSynchronousSet (stabCtx (syntacticHom V L) e) }

/-- Computable Parikh semilinear representation of $S_e = \{(|u|, |v|) \mid u \# v \in M_e\}$
obtained by taking the union of `dvpaMarkedParikhRep (dvpaLeUp f g)` over all `g` with
`e * g = e` (`longversion.tex:5544–5557`). -/
def parikhRepMe {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] [FinEnum R] [DecidableEq R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [FinEnum E.O] [DecidableEq E.O] (f : FreeExtHom V E) (e : E.O) : SemilinearRep 2 :=
  let feQ : FinEnum (LeMonoid R E × Option Bool) :=
    @FinEnum.prod (LeMonoid R E) (Option Bool) _ (@finEnumOption Bool finEnumBool)
  let feΓ : FinEnum (Option (LeMonoid R E × Option α) × Bool) :=
    @FinEnum.prod (Option (LeMonoid R E × Option α)) Bool
      (@finEnumOption (LeMonoid R E × Option α)
        (@FinEnum.prod (LeMonoid R E) (Option α) _ finEnumOption))
      finEnumBool
  ((FinEnum.toList E.O).filter fun g => decide (e * g = e)).flatMap fun g =>
    @dvpaMarkedParikhRep α (LeMonoid R E × Option Bool)
      (Option (LeMonoid R E × Option α) × Bool) _ feQ feΓ _ _ V (dvpaLeUp f g)

theorem parikhRepMe_spec {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] [FinEnum R] [DecidableEq R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [FinEnum E.O] [DecidableEq E.O] (f : FreeExtHom V E) (e : E.O) (p : Fin 2 → ℕ) :
    p ∈ (parikhRepMe f e).toSet ↔
      ∃ c : Context V, c ∈ stabCtx f e ∧ 0 < c.delta ∧
        c.left.length = p 0 ∧ c.right.length = p 1 := by
  let feQ : FinEnum (LeMonoid R E × Option Bool) :=
    @FinEnum.prod (LeMonoid R E) (Option Bool) _ (@finEnumOption Bool finEnumBool)
  let feΓ : FinEnum (Option (LeMonoid R E × Option α) × Bool) :=
    @FinEnum.prod (Option (LeMonoid R E × Option α)) Bool
      (@finEnumOption (LeMonoid R E × Option α)
        (@FinEnum.prod (LeMonoid R E) (Option α) _ finEnumOption))
      finEnumBool
  have hsingle : ∀ g : E.O,
      p ∈ (@dvpaMarkedParikhRep α (LeMonoid R E × Option Bool)
        (Option (LeMonoid R E × Option α) × Bool) _ feQ feΓ _ _ V (dvpaLeUp f g)).toSet ↔
      ∃ c : Context V, f.toFunO c = g ∧ 0 < c.delta ∧
        c.left.length = p 0 ∧ c.right.length = p 1 := by
    intro g
    have hsp := @dvpaMarkedParikhRep_spec α (LeMonoid R E × Option Bool)
      (Option (LeMonoid R E × Option α) × Bool) _ feQ _ feΓ _ V (dvpaLeUp f g)
    rw [hsp]
    simp only [Set.mem_ofPred_eq, dvpaLeUp_language]
    constructor
    · rintro ⟨u, v, ⟨c, hceq, hpos, hfg⟩, hp0, hp1⟩
      have hlen_u : u.length = c.left.length := by
        by_contra hne
        wlog hlt : u.length < c.left.length generalizing u v c
        · have hgt : c.left.length < u.length := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
          have hget := congrArg (fun l => l[c.left.length]?) hceq
          have hl : (u.map some ++ [none] ++ v.map some)[c.left.length]? =
              some (some u[c.left.length]) := by
            rw [List.append_assoc, List.getElem?_append_left (by simp [hgt]), List.getElem?_map,
              List.getElem?_eq_getElem hgt]; rfl
          have hr : (c.left.map some ++ [none] ++ c.right.map some)[c.left.length]? =
              some none := by
            rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
          rw [hl, hr] at hget; cases hget
        have hget := congrArg (fun l => l[u.length]?) hceq
        have hl : (u.map some ++ [none] ++ v.map some)[u.length]? = some none := by
          rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
        have hr : (c.left.map some ++ [none] ++ c.right.map some)[u.length]? =
            some (some c.left[u.length]) := by
          rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
            List.getElem?_eq_getElem hlt]; rfl
        rw [hl, hr] at hget; cases hget
      have hlen_v : v.length = c.right.length := by
        have := congrArg List.length hceq
        simp only [List.length_append, List.length_map, List.length_singleton] at this; omega
      exact ⟨c, hfg, hpos, by omega, by omega⟩
    · rintro ⟨c, hfg, hpos, hcl, hcr⟩
      exact ⟨c.left, c.right, ⟨c, rfl, hpos, hfg⟩, hcl.symm, hcr.symm⟩
  simp only [mem_semilinearRep_toSet, parikhRepMe, List.mem_flatMap,
    List.mem_filter, FinEnum.mem_toList, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨Lrep, ⟨g, heg, hLmem⟩, hpL⟩
    obtain ⟨c, hfg, hpos, hcl, hcr⟩ := (hsingle g).mp ⟨Lrep, hLmem, hpL⟩
    exact ⟨c, by change e * f.toFunO c = e; rw [hfg, heg], hpos, hcl, hcr⟩
  · rintro ⟨c, hcstab, hpos, hcl, hcr⟩
    obtain ⟨Lrep, hLmem, hpL⟩ := (hsingle (f.toFunO c)).mpr ⟨c, rfl, hpos, hcl, hcr⟩
    exact ⟨Lrep, ⟨f.toFunO c, hcstab, hLmem⟩, hpL⟩

/-- Computable list of all $F$-reachable elements $e \in O$ whose stabilizer $\mathcal{U}_e$ is
not length-synchronous ($\mathcal{Z}$ in `longversion.tex:5559`). -/
def computeNonSyncReachable {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] [FinEnum R] [DecidableEq R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [FinEnum E.O] [DecidableEq E.O] (f : FreeExtHom V E) (Fb : R → Bool) : List E.O :=
  (FinEnum.toList E.O).filter fun e =>
    isReachableOBool E Fb e && (decideCollinear2 (parikhRepMe f e)).isSome

theorem mem_computeNonSyncReachable_iff {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] [FinEnum R] [DecidableEq R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [FinEnum E.O] [DecidableEq E.O] (f : FreeExtHom V E) (Fb : R → Bool) (e : E.O) :
    e ∈ computeNonSyncReachable f Fb ↔
      IsReachableO E { r | Fb r = true } e ∧ ¬ IsLengthSynchronousSet (stabCtx f e) := by
  have hpos : ∀ v ∈ (parikhRepMe f e).toSet, 0 < v 0 ∧ 0 < v 1 := by
    intro v hv
    obtain ⟨c, _, hd, hcl, hcr⟩ := (parikhRepMe_spec f e v).mp hv
    have ⟨h1, h2⟩ := c.lengths_pos_of_delta_pos hd
    exact ⟨hcl ▸ h1, hcr ▸ h2⟩
  have hcol : (decideCollinear2 (parikhRepMe f e)).isSome = true ↔
      ¬ IsLengthSynchronousSet (stabCtx f e) := by
    cases hres : decideCollinear2 (parikhRepMe f e) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, Classical.not_not]
      have hall := (decideCollinear2_spec (parikhRepMe f e) hpos).2 hres
      intro c₁ h1 c₂ h2 hd₁ hd₂
      exact hall ![c₁.left.length, c₁.right.length]
        ((parikhRepMe_spec f e _).mpr ⟨c₁, h1, hd₁, rfl, rfl⟩)
        ![c₂.left.length, c₂.right.length]
        ((parikhRepMe_spec f e _).mpr ⟨c₂, h2, hd₂, rfl, rfl⟩)
    | some p =>
      simp only [Option.isSome_some, true_iff]
      intro hls
      obtain ⟨hv1, hv2, hne⟩ := (decideCollinear2_spec (parikhRepMe f e) hpos).1 p.1 p.2 hres
      obtain ⟨c₁, hc₁, hd₁, hcl₁, hcr₁⟩ := (parikhRepMe_spec f e p.1).mp hv1
      obtain ⟨c₂, hc₂, hd₂, hcl₂, hcr₂⟩ := (parikhRepMe_spec f e p.2).mp hv2
      have heq := hls c₁ hc₁ c₂ hc₂ hd₁ hd₂
      rw [hcl₁, hcr₁, hcl₂, hcr₂] at heq
      exact hne heq
  simp only [computeNonSyncReachable, List.mem_filter, FinEnum.mem_toList, true_and,
    Bool.and_eq_true, isReachableOBool_iff, hcol]

/-- If `L` is a VPL that is not length-synchronous, then $\mathcal{Z} \neq \emptyset$
(`longversion.tex:5561`). -/
theorem nonSyncReachable_nonempty_of_not_ls {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α} (hvpl : IsVPL V L)
    (hnot : ¬ IsLengthSynchronousVPL V L) : (nonSyncReachableSet V L).Nonempty := by
  obtain ⟨_, hfinO⟩ := finite_syntacticR_of_isVPL hvpl
  have hiff := isLengthSynchronousHom_iff_stabCtx (syntacticHom V L)
    ((syntacticHom V L).toFunR '' { w : WellMatchedWord V | w.val ∈ L })
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  apply hnot
  rw [isLengthSynchronousVPL_iff, hiff]
  intro e hreach
  by_contra hnot_e
  have hmem : e ∈ nonSyncReachableSet V L := ⟨hreach, hnot_e⟩
  rw [hempty] at hmem
  exact hmem

end Papers.arxiv_2302_13116
