module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, "Improved Pseudorandom Generators
   for $\mathsf{AC}^0$ Circuits", arXiv:2301.10102, https://arxiv.org/abs/2301.10102. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Logics.Propositional.DNF
public import CslibFrontier.Probability.Fooling
public import CslibFrontier.Probability.SmallBias
public import CslibFrontier.Probability.KWiseIndependent
public import Cslib.Probability.PMF
import Mathlib.Data.Finset.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Improved $\mathsf{AC}^0$ Pseudorandom Generators

Canonical carriers (reusing `Cslib` and `CslibFrontier` types for bit strings, Boolean functions,
partial assignments, decision trees, propositional DNF/CNF formulas, Walsh-Fourier analysis,
small-bias spaces, and `k`-wise independent hash families), depth-`d` `AC0Formula` syntax,
concrete pseudorandom generator fooling predicates, `k`-wise `p`-bounded random subsets,
random restriction measures `R_p`, and seed-splitting bijections.
-/

public section

namespace Papers.arxiv_2301_10102

open scoped BigOperators

/-! ### Canonical Carrier Aliases -/

/-- `n`-bit Boolean assignments, reusing `Cslib.BitString`. -/
public abbrev Assignment (n : ℕ) : Type := Cslib.BitString n

/-- `n`-variable Boolean functions, reusing `Cslib.BooleanFunction`. -/
public abbrev BoolFunc (n : ℕ) : Type := Cslib.BooleanFunction n

/-- Partial assignments (restrictions) on `Fin n`, reusing `Cslib.BitString.PartialAssignment`. -/
public abbrev Restriction (n : ℕ) : Type := Cslib.BitString.PartialAssignment (Fin n)

/-- Boolean decision trees on `Fin n`, reusing `Cslib.DecisionTree`. -/
public abbrev DecisionTree (n : ℕ) : Type := Cslib.DecisionTree (Fin n) Bool

/-- Propositional literals on `Fin n`, reusing `Cslib.Logic.PL.Literal`. -/
public abbrev Literal (n : ℕ) : Type := Cslib.Logic.PL.Literal (Fin n)

/-- Conjunctive terms on `Fin n`, reusing `Cslib.Logic.PL.Term`. -/
public abbrev Term (n : ℕ) : Type := Cslib.Logic.PL.Term (Fin n)

/-- Disjunctive clauses on `Fin n`, reusing `Cslib.Logic.PL.Clause`. -/
public abbrev Clause (n : ℕ) : Type := Cslib.Logic.PL.Clause (Fin n)

/-- Disjunctive normal form formulas on `Fin n`, reusing `Cslib.Logic.PL.DNF`. -/
public abbrev DNF (n : ℕ) : Type := Cslib.Logic.PL.DNF (Fin n)

/-- Conjunctive normal form formulas on `Fin n`, reusing `Cslib.Logic.PL.CNF`. -/
public abbrev CNF (n : ℕ) : Type := Cslib.Logic.PL.CNF (Fin n)

/-- Decision tree depth complexity of `f : BoolFunc n`, reusing `Cslib.DecisionTree.complexity`. -/
public noncomputable abbrev dtDepth {n : ℕ} (f : BoolFunc n) : ℕ :=
  Cslib.DecisionTree.complexity f

/-- Sign encoding `false ↦ 1, true ↦ -1`, reusing `Cslib.BitString.signVal`. -/
public abbrev boolToSign (b : Bool) : ℝ := Cslib.BitString.signVal b

/-- Walsh-Fourier character `χ_S(x) = ∏_{i ∈ S} signVal (x i)`, reusing `Cslib.BitString.chi`. -/
public abbrev walshChar {n : ℕ} (S : Finset (Fin n)) (x : Assignment n) : ℝ :=
  Cslib.BitString.chi ℝ S x

/-- Real Fourier coefficient `f̂(S)` on `Assignment n`, reusing `Cslib.BitString.fourierCoeff`. -/
public noncomputable abbrev fourierCoeff {n : ℕ} (f : Assignment n → ℝ) (S : Finset (Fin n)) : ℝ :=
  Cslib.BitString.fourierCoeff f S

/-! ### Bitstring, Restriction, and Propositional Formula Helpers -/

/-- Coordinatewise XOR of two `n`-bit assignments. -/
@[expose] def xorAssign {n : ℕ} (x y : Assignment n) : Assignment n :=
  fun i => xor (x i) (y i)

/-- Flip bit `i` of `x : Assignment n`. -/
@[expose] def flipBit {n : ℕ} (x : Assignment n) (i : Fin n) : Assignment n :=
  Function.update x i (!(x i))

/-- Flipping coordinate `i` twice is the identity. -/
theorem flipBit_involutive {n : ℕ} (x : Assignment n) (i : Fin n) :
    flipBit (flipBit x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipBit]
  · simp [flipBit, h]

/-- Flipping coordinate `i` changes coordinate `i` to `!(x i)`. -/
theorem flipBit_same {n : ℕ} (x : Assignment n) (i : Fin n) :
    flipBit x i i = !(x i) := by
  simp [flipBit]

/-- Flipping coordinate `i` preserves every other coordinate `j ≠ i`. -/
theorem flipBit_ne {n : ℕ} (x : Assignment n) {i j : Fin n} (h : j ≠ i) :
    flipBit x i j = x j := by
  simp [flipBit, h]

/-- Action of `flipBit` on Walsh characters: flips sign iff `i ∈ S`. -/
theorem walshChar_flipBit {n : ℕ} (S : Finset (Fin n)) (x : Assignment n) (i : Fin n) :
    walshChar S (flipBit x i) = if i ∈ S then -walshChar S x else walshChar S x := by
  unfold walshChar flipBit
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [Cslib.BitString.chi_update_of_mem hi,
      Cslib.BitString.chi_eq_prod_signVal, Cslib.BitString.chi_eq_prod_signVal,
      ← Finset.mul_prod_erase S _ hi]
    cases hx : x i <;> simp [Cslib.BitString.signVal]
  · simp only [hi, ↓reduceIte]
    rw [Cslib.BitString.chi_update_of_notMem hi]

/-- Restriction of a Boolean function `f` by partial assignment `ρ`: `x ↦ f (ρ.fill x)`. -/
@[expose] def restrictFunc {n : ℕ} (f : BoolFunc n) (ρ : Restriction n) : BoolFunc n :=
  fun x => f (ρ.fill x)

/-- Sequential composition of restrictions: `ρ₁` takes priority over `ρ₂`. -/
@[expose] def compRestr {n : ℕ} (ρ₁ ρ₂ : Restriction n) : Restriction n :=
  fun i => match ρ₁ i with
    | some b => some b
    | none => ρ₂ i

/-- Filling by `compRestr ρ₁ ρ₂` equals applying `ρ₁` after `ρ₂`. -/
theorem fill_compRestr {n : ℕ} (ρ₁ ρ₂ : Restriction n) (x : Assignment n) :
    (compRestr ρ₁ ρ₂).fill x = ρ₁.fill (ρ₂.fill x) := by
  funext i
  unfold compRestr Cslib.BitString.PartialAssignment.fill
  cases h : ρ₁ i <;> simp [h]

/-- Sequential restriction equals restriction by `compRestr`. -/
theorem restrictFunc_compRestr {n : ℕ} (f : BoolFunc n) (ρ₁ ρ₂ : Restriction n) :
    restrictFunc (restrictFunc f ρ₁) ρ₂ = restrictFunc f (compRestr ρ₁ ρ₂) := by
  funext x
  simp only [restrictFunc, fill_compRestr]

/-- Empty restriction is a left identity for `compRestr`. -/
theorem compRestr_empty_left {n : ℕ} (ρ : Restriction n) :
    compRestr Cslib.BitString.PartialAssignment.empty ρ = ρ := by
  funext i
  rfl

/-- Empty restriction is a right identity for `compRestr`. -/
theorem compRestr_empty_right {n : ℕ} (ρ : Restriction n) :
    compRestr ρ Cslib.BitString.PartialAssignment.empty = ρ := by
  funext i
  unfold compRestr Cslib.BitString.PartialAssignment.empty
  cases ρ i <;> rfl

/-- Associativity of `compRestr`. -/
theorem compRestr_assoc {n : ℕ} (ρ₁ ρ₂ ρ₃ : Restriction n) :
    compRestr (compRestr ρ₁ ρ₂) ρ₃ = compRestr ρ₁ (compRestr ρ₂ ρ₃) := by
  funext i
  unfold compRestr
  cases ρ₁ i <;> rfl

/-- `RestrExtends ρ σ` means every variable fixed by `ρ` keeps the same value in `σ`
(i.e. `σ.Extends ρ` in `Cslib.BitString.PartialAssignment`). -/
@[expose] def RestrExtends {n : ℕ} (ρ σ : Restriction n) : Prop :=
  σ.Extends ρ

/-- Characterization of `RestrExtends`. -/
theorem restrExtends_iff {n : ℕ} {ρ σ : Restriction n} :
    RestrExtends ρ σ ↔ ∀ i b, ρ i = some b → σ i = some b := Iff.rfl

/-- Reflexivity of `RestrExtends`. -/
theorem restrExtends_refl {n : ℕ} (ρ : Restriction n) : RestrExtends ρ ρ :=
  Cslib.BitString.PartialAssignment.Extends.refl ρ

/-- Transitivity of `RestrExtends`. -/
theorem restrExtends_trans {n : ℕ} {ρ₁ ρ₂ ρ₃ : Restriction n}
    (h12 : RestrExtends ρ₁ ρ₂) (h23 : RestrExtends ρ₂ ρ₃) : RestrExtends ρ₁ ρ₃ :=
  Cslib.BitString.PartialAssignment.Extends.trans h23 h12

/-- Set-string restriction `Λ[x, *]`: coordinates in `Λ` stay free (`none`), while
coordinates outside `Λ` are fixed to `x` (equal to `PartialAssignment.outside Λ x`). -/
@[expose] def setStrRestr {n : ℕ} (Λ : Finset (Fin n)) (x : Assignment n) : Restriction n :=
  Cslib.BitString.PartialAssignment.outside Λ x

/-- Mixing two assignments across a subset `Λ`: takes `y` on `Λ` and `x` outside `Λ`. -/
@[expose] def setStrMix {n : ℕ} (Λ : Finset (Fin n)) (x y : Assignment n) : Assignment n :=
  fun i => if i ∈ Λ then y i else x i

/-- Free variables of `setStrRestr Λ x` are exactly `Λ`. -/
theorem freeVars_setStrRestr {n : ℕ} (Λ : Finset (Fin n)) (x : Assignment n) :
    (setStrRestr Λ x).free = Λ :=
  Cslib.BitString.PartialAssignment.free_outside Λ x

/-- Filling `setStrRestr Λ x` with `y` yields `setStrMix Λ x y`. -/
theorem apply_setStrRestr {n : ℕ} (Λ : Finset (Fin n)) (x y : Assignment n) :
    (setStrRestr Λ x).fill y = setStrMix Λ x y := by
  funext i
  by_cases hi : i ∈ Λ <;> simp [setStrRestr, setStrMix,
    Cslib.BitString.PartialAssignment.outside, Cslib.BitString.PartialAssignment.fill, hi]

/-- Decoupling identity: averaging over `(x, y)` of `Φ (setStrMix Λ x y)` equals `2^n` times
the sum of `Φ` over a single uniform assignment. -/
theorem sum_setStrMix_decouple {n : ℕ} (Λ : Finset (Fin n)) (Φ : Assignment n → ℝ) :
    (∑ x : Assignment n, ∑ y : Assignment n, Φ (setStrMix Λ x y)) =
      (2 ^ n : ℝ) * ∑ z : Assignment n, Φ z := by
  let e : Assignment n × Assignment n ≃ Assignment n × Assignment n :=
    { toFun := fun p => (setStrMix Λ p.1 p.2, setStrMix Λ p.2 p.1)
      invFun := fun q => (setStrMix Λ q.1 q.2, setStrMix Λ q.2 q.1)
      left_inv := fun p => Prod.ext
        (funext fun i => by by_cases hi : i ∈ Λ <;> simp [setStrMix, hi])
        (funext fun i => by by_cases hi : i ∈ Λ <;> simp [setStrMix, hi])
      right_inv := fun q => Prod.ext
        (funext fun i => by by_cases hi : i ∈ Λ <;> simp [setStrMix, hi])
        (funext fun i => by by_cases hi : i ∈ Λ <;> simp [setStrMix, hi]) }
  have hprod :
      (∑ x : Assignment n, ∑ y : Assignment n, Φ (setStrMix Λ x y)) =
        ∑ p : Assignment n × Assignment n, Φ (setStrMix Λ p.1 p.2) :=
    (Fintype.sum_prod_type fun p : Assignment n × Assignment n => Φ (setStrMix Λ p.1 p.2)).symm
  rw [hprod]
  have hbij := Equiv.sum_comp e (fun q : Assignment n × Assignment n => Φ q.1)
  change (∑ p : Assignment n × Assignment n, Φ (e p).1) = _
  rw [hbij, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum]

/-- Variable index of a literal. -/
abbrev litVar {n : ℕ} (l : Literal n) : Fin n := l.1

/-- Polarity of a literal (`true` for positive `x_i`, `false` for negated `¬x_i`). -/
abbrev litPos {n : ℕ} (l : Literal n) : Bool := l.2

/-- Negate a literal (`Std.Sat.Literal.negate`). -/
abbrev litNeg {n : ℕ} (l : Literal n) : Literal n := Std.Sat.Literal.negate l

/-- Width bound: every term in `F : DNF n` has length at most `k`. -/
@[expose] def DNF.WidthAtMost {n : ℕ} (F : DNF n) (k : ℕ) : Prop :=
  ∀ T ∈ F, T.length ≤ k

/-- Total number of literal occurrences (leaves) in a DNF. -/
@[expose] def dnfLeafCount {n : ℕ} (F : DNF n) : ℕ :=
  (F.map List.length).sum

/-- Total leaf count of a `k`-DNF is bounded by `F.length * k`. -/
theorem dnfLeafCount_le_mul {n k : ℕ} {F : DNF n} (hw : F.WidthAtMost k) :
    dnfLeafCount F ≤ F.length * k := by
  unfold dnfLeafCount
  induction F with
  | nil => simp
  | cons T tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hT : T.length ≤ k := hw T List.mem_cons_self
    have htl : (tl.map List.length).sum ≤ tl.length * k :=
      ih fun U hU => hw U (List.mem_cons_of_mem T hU)
    nlinarith

/-- Evaluate a literal under a restriction: `some true` if satisfied, `some false` if falsified,
`none` if the variable stays free. -/
@[expose] def restrictLit {n : ℕ} (ρ : Restriction n) (l : Literal n) : Option Bool :=
  match ρ l.1 with
  | none => none
  | some b => some (b == l.2)

/-- Restrict a term by `ρ`: returns `none` if any literal is falsified, otherwise `some` of the
surviving free literals. -/
@[expose] def restrictTerm {n : ℕ} (ρ : Restriction n) : Term n → Option (Term n)
  | [] => some []
  | l :: ls =>
    match restrictLit ρ l with
    | some false => none
    | some true => restrictTerm ρ ls
    | none => (restrictTerm ρ ls).map (l :: ·)

/-- Restrict a DNF by `ρ` by dropping falsified terms and removing satisfied literals. -/
@[expose] def restrictDNF {n : ℕ} (ρ : Restriction n) (F : DNF n) : DNF n :=
  F.filterMap (restrictTerm ρ)

/-- Evaluation of `restrictTerm ρ T` matches evaluating `T` on `ρ.fill x`. -/
theorem restrictTerm_eval {n : ℕ} (ρ : Restriction n) (T : Term n) (x : Assignment n) :
    (match restrictTerm ρ T with | none => false | some T' => Cslib.Logic.PL.Term.eval x T') =
      Cslib.Logic.PL.Term.eval (ρ.fill x) T := by
  induction T with
  | nil => rfl
  | cons l ls ih =>
    simp only [restrictTerm, Cslib.Logic.PL.Term.eval_cons]
    cases hρ : ρ l.1 with
    | none =>
      have hrl : restrictLit ρ l = none := by simp [restrictLit, hρ]
      have hfill : ρ.fill x l.1 = x l.1 := Cslib.BitString.PartialAssignment.fill_of_eq_none hρ x
      have hlit : Cslib.Logic.PL.Literal.eval (ρ.fill x) l = Cslib.Logic.PL.Literal.eval x l := by
        simp [Cslib.Logic.PL.Literal.eval, hfill]
      rw [hrl, hlit]
      cases hr : restrictTerm ρ ls with
      | none =>
        rw [hr] at ih
        simp only [Option.map_none, ← ih, Bool.and_false]
      | some T' =>
        rw [hr] at ih
        simp only [Option.map_some, Cslib.Logic.PL.Term.eval_cons, ih]
    | some b =>
      have hrl : restrictLit ρ l = some (b == l.2) := by simp [restrictLit, hρ]
      have hfill : ρ.fill x l.1 = b := Cslib.BitString.PartialAssignment.fill_of_eq_some hρ x
      have hlit : Cslib.Logic.PL.Literal.eval (ρ.fill x) l = (b == l.2) := by
        simp [Cslib.Logic.PL.Literal.eval, hfill]
      rw [hrl, hlit]
      cases hb : (b == l.2)
      · simp
      · simpa using ih

/-- Evaluation of `restrictDNF ρ F` matches `restrictFunc (fun x => F.eval x) ρ`. -/
theorem restrictDNF_eval {n : ℕ} (ρ : Restriction n) (F : DNF n) (x : Assignment n) :
    Cslib.Logic.PL.DNF.eval x (restrictDNF ρ F) = Cslib.Logic.PL.DNF.eval (ρ.fill x) F := by
  induction F with
  | nil => rfl
  | cons T tl ih =>
    simp only [restrictDNF, List.filterMap_cons, Cslib.Logic.PL.DNF.eval_cons]
    have ht := restrictTerm_eval ρ T x
    cases hr : restrictTerm ρ T with
    | none =>
      rw [hr] at ht
      change Cslib.Logic.PL.DNF.eval x (restrictDNF ρ tl) = _
      rw [← ht, Bool.false_or, ih]
    | some T' =>
      rw [hr] at ht
      dsimp only at ht
      change Cslib.Logic.PL.DNF.eval x (T' :: restrictDNF ρ tl) = _
      rw [Cslib.Logic.PL.DNF.eval_cons, ht, ih]

/-- `restrictTerm` never increases term length. -/
theorem restrictTerm_length_le {n : ℕ} (ρ : Restriction n) (T : Term n) {T' : Term n}
    (h : restrictTerm ρ T = some T') : T'.length ≤ T.length := by
  induction T generalizing T' with
  | nil =>
    have heq : T' = [] := (Option.some.inj h).symm
    subst heq
    exact le_rfl
  | cons l ls ih =>
    simp only [restrictTerm] at h
    cases hrl : restrictLit ρ l with
    | none =>
      rw [hrl] at h
      cases hrec : restrictTerm ρ ls with
      | none => rw [hrec] at h; cases h
      | some U =>
        rw [hrec, Option.map_some, Option.some.injEq] at h
        subst h
        have := ih hrec
        simp; omega
    | some b =>
      cases b
      · rw [hrl] at h; cases h
      · rw [hrl] at h
        have := ih h
        simp; omega

/-- `restrictDNF` preserves width bounds. -/
theorem restrictDNF_widthAtMost {n k : ℕ} (ρ : Restriction n) {F : DNF n}
    (hw : F.WidthAtMost k) : (restrictDNF ρ F).WidthAtMost k := by
  intro T' hT'
  rcases List.mem_filterMap.mp hT' with ⟨T, hTF, hrec⟩
  exact le_trans (restrictTerm_length_le ρ T hrec) (hw T hTF)

/-- `restrictDNF` never increases number of terms. -/
theorem restrictDNF_length_le {n : ℕ} (ρ : Restriction n) (F : DNF n) :
    (restrictDNF ρ F).length ≤ F.length :=
  List.length_filterMap_le _ _

/-! ### Bounded-Depth Formulas (`AC0Base`, `AC0Layer`, `AC0Formula`) -/

/-- Depth-`0` base gate: Boolean constant or literal on `Fin n`. -/
inductive AC0Base (n : ℕ) : Type
  | const (b : Bool)
  | lit (l : Literal n)
  deriving DecidableEq

/-- Evaluation of an `AC0Base n` leaf. -/
@[expose] def AC0Base.eval {n : ℕ} : AC0Base n → Assignment n → Bool
  | .const b, _ => b
  | .lit l, x => Cslib.Logic.PL.Literal.eval x l

/-- Negation of an `AC0Base n` leaf. -/
@[expose] def negAC0Base {n : ℕ} : AC0Base n → AC0Base n
  | .const b => .const (!b)
  | .lit l => .lit (litNeg l)

/-- Evaluation of `negAC0Base`. -/
theorem eval_negAC0Base {n : ℕ} (b : AC0Base n) (x : Assignment n) :
    (negAC0Base b).eval x = !(b.eval x) := by
  cases b with
  | const c => rfl
  | lit l => exact Cslib.Logic.PL.Literal.eval_negate x l

/-- Restrict an `AC0Base n` leaf under `ρ`. -/
@[expose] def restrictAC0Base {n : ℕ} (ρ : Restriction n) : AC0Base n → AC0Base n
  | .const b => .const b
  | .lit l =>
    match ρ l.1 with
    | none => .lit l
    | some v => .const (v == l.2)

/-- Evaluation of `restrictAC0Base`. -/
theorem eval_restrictAC0Base {n : ℕ} (ρ : Restriction n) (b : AC0Base n) (x : Assignment n) :
    (restrictAC0Base ρ b).eval x = b.eval (ρ.fill x) := by
  cases b with
  | const c => rfl
  | lit l =>
    cases hρ : ρ l.1 <;>
      simp [restrictAC0Base, AC0Base.eval, Cslib.BitString.PartialAssignment.fill,
        Cslib.Logic.PL.Literal.eval, hρ]

/-- Single unbounded fan-in AND/OR layer over child type `α`, or a base leaf. -/
inductive AC0Layer (n : ℕ) (α : Type) : Type
  | base (b : AC0Base n)
  | bigAnd (cs : List α)
  | bigOr (cs : List α)

/-- Unbounded fan-in formulas of depth at most `d` over `Fin n`. -/
@[expose] def AC0Formula (n : ℕ) : ℕ → Type
  | 0 => AC0Base n
  | d + 1 => AC0Layer n (AC0Formula n d)

/-- Evaluate an `AC0Formula n d` on `x : Assignment n`. -/
@[expose] def AC0Formula.eval {n : ℕ} : {d : ℕ} → AC0Formula n d → Assignment n → Bool
  | 0, b, x => AC0Base.eval b x
  | _ + 1, .base b, x => AC0Base.eval b x
  | _ + 1, .bigAnd cs, x => cs.all (fun c => AC0Formula.eval c x)
  | _ + 1, .bigOr cs, x => cs.any (fun c => AC0Formula.eval c x)

/-- Total gate + leaf count of an `AC0Formula n d`. -/
@[expose] def AC0Formula.size {n : ℕ} : {d : ℕ} → AC0Formula n d → ℕ
  | 0, _ => 1
  | _ + 1, .base _ => 1
  | _ + 1, .bigAnd cs => 1 + (cs.map AC0Formula.size).sum
  | _ + 1, .bigOr cs => 1 + (cs.map AC0Formula.size).sum

/-- Leaf count (at least `1`) of an `AC0Formula n d`. -/
@[expose] def AC0Formula.leafSize {n : ℕ} : {d : ℕ} → AC0Formula n d → ℕ
  | 0, _ => 1
  | _ + 1, .base _ => 1
  | _ + 1, .bigAnd cs => max 1 (cs.map AC0Formula.leafSize).sum
  | _ + 1, .bigOr cs => max 1 (cs.map AC0Formula.leafSize).sum

/-- Every `AC0Formula` has `1 ≤ leafSize`. -/
theorem AC0Formula.one_le_leafSize {n : ℕ} : ∀ {d : ℕ} (F : AC0Formula n d), 1 ≤ F.leafSize
  | 0, _ => le_rfl
  | _ + 1, .base _ => le_rfl
  | _ + 1, .bigAnd _ => le_max_left 1 _
  | _ + 1, .bigOr _ => le_max_left 1 _

/-- Every `AC0Formula` satisfies `leafSize ≤ size`. -/
theorem AC0Formula.leafSize_le_size {n : ℕ} : ∀ {d : ℕ} (F : AC0Formula n d), F.leafSize ≤ F.size
  | 0, _ => le_rfl
  | _ + 1, .base _ => le_rfl
  | d + 1, .bigAnd cs => by
    simp only [AC0Formula.leafSize, AC0Formula.size]
    have hsum : (cs.map (@AC0Formula.leafSize n d)).sum ≤ (cs.map (@AC0Formula.size n d)).sum := by
      induction cs with
      | nil => exact le_rfl
      | cons c tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (AC0Formula.leafSize_le_size c) ih
    omega
  | d + 1, .bigOr cs => by
    simp only [AC0Formula.leafSize, AC0Formula.size]
    have hsum : (cs.map (@AC0Formula.leafSize n d)).sum ≤ (cs.map (@AC0Formula.size n d)).sum := by
      induction cs with
      | nil => exact le_rfl
      | cons c tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (AC0Formula.leafSize_le_size c) ih
    omega

/-- De Morgan negation of an `AC0Formula n d`. -/
@[expose] def negAC0Formula {n : ℕ} : {d : ℕ} → AC0Formula n d → AC0Formula n d
  | 0, b => negAC0Base b
  | _ + 1, .base b => .base (negAC0Base b)
  | _ + 1, .bigAnd cs => .bigOr (cs.map negAC0Formula)
  | _ + 1, .bigOr cs => .bigAnd (cs.map negAC0Formula)

/-- Evaluation of `negAC0Formula`. -/
theorem eval_negAC0Formula {n : ℕ} : ∀ {d : ℕ} (F : AC0Formula n d) (x : Assignment n),
    (negAC0Formula F).eval x = !(F.eval x)
  | 0, b, x => eval_negAC0Base b x
  | _ + 1, .base b, x => eval_negAC0Base b x
  | _ + 1, .bigAnd cs, x => by
    simp only [negAC0Formula, AC0Formula.eval]
    induction cs with
    | nil => rfl
    | cons c tl ih =>
      simp only [List.map_cons, List.any_cons, List.all_cons, eval_negAC0Formula c x, ih,
        Bool.not_and]
  | _ + 1, .bigOr cs, x => by
    simp only [negAC0Formula, AC0Formula.eval]
    induction cs with
    | nil => rfl
    | cons c tl ih =>
      simp only [List.map_cons, List.any_cons, List.all_cons, eval_negAC0Formula c x, ih,
        Bool.not_or]

/-- `negAC0Formula` preserves `leafSize`. -/
theorem leafSize_negAC0Formula {n : ℕ} : ∀ {d : ℕ} (F : AC0Formula n d),
    (negAC0Formula F).leafSize = F.leafSize
  | 0, _ => rfl
  | _ + 1, .base _ => rfl
  | d + 1, .bigAnd cs => by
    simp only [negAC0Formula, AC0Formula.leafSize, List.map_map]
    congr 2
    exact List.map_congr_left fun c _ => leafSize_negAC0Formula c
  | d + 1, .bigOr cs => by
    simp only [negAC0Formula, AC0Formula.leafSize, List.map_map]
    congr 2
    exact List.map_congr_left fun c _ => leafSize_negAC0Formula c

/-- Restrict an `AC0Formula n d` by `ρ`. -/
@[expose] def AC0Formula.restrict {n : ℕ} (ρ : Restriction n) :
    {d : ℕ} → AC0Formula n d → AC0Formula n d
  | 0, b => restrictAC0Base ρ b
  | _ + 1, .base b => .base (restrictAC0Base ρ b)
  | _ + 1, .bigAnd cs => .bigAnd (cs.map (AC0Formula.restrict ρ))
  | _ + 1, .bigOr cs => .bigOr (cs.map (AC0Formula.restrict ρ))

/-- Evaluation of `AC0Formula.restrict`. -/
theorem AC0Formula.eval_restrict {n : ℕ} (ρ : Restriction n) :
    ∀ {d : ℕ} (F : AC0Formula n d) (x : Assignment n),
      (F.restrict ρ).eval x = F.eval (ρ.fill x)
  | 0, b, x => eval_restrictAC0Base ρ b x
  | _ + 1, .base b, x => eval_restrictAC0Base ρ b x
  | _ + 1, .bigAnd cs, x => by
    simp only [AC0Formula.restrict, AC0Formula.eval]
    induction cs with
    | nil => rfl
    | cons c tl ih =>
      simp only [List.map_cons, List.all_cons, AC0Formula.eval_restrict ρ c x, ih]
  | _ + 1, .bigOr cs, x => by
    simp only [AC0Formula.restrict, AC0Formula.eval]
    induction cs with
    | nil => rfl
    | cons c tl ih =>
      simp only [List.map_cons, List.any_cons, AC0Formula.eval_restrict ρ c x, ih]

/-- `AC0Formula.restrict` preserves `size`. -/
theorem AC0Formula.size_restrict {n : ℕ} (ρ : Restriction n) :
    ∀ {d : ℕ} (F : AC0Formula n d), (F.restrict ρ).size = F.size
  | 0, _ => rfl
  | _ + 1, .base _ => rfl
  | d + 1, .bigAnd cs => by
    simp only [AC0Formula.restrict, AC0Formula.size, List.map_map]
    congr 2
    exact List.map_congr_left fun c _ => AC0Formula.size_restrict ρ c
  | d + 1, .bigOr cs => by
    simp only [AC0Formula.restrict, AC0Formula.size, List.map_map]
    congr 2
    exact List.map_congr_left fun c _ => AC0Formula.size_restrict ρ c

/-- Convert a `CNF n` into a depth-`2` `AC0Formula n 2`. -/
@[expose] def cnfToAC0Formula {n : ℕ} (C : CNF n) : AC0Formula n 2 :=
  AC0Layer.bigAnd (C.map fun cl => (AC0Layer.bigOr (cl.map AC0Base.lit) : AC0Formula n 1))

/-- Evaluation of `cnfToAC0Formula C` equals `CNF.eval x C`. -/
theorem eval_cnfToAC0Formula {n : ℕ} (C : CNF n) (x : Assignment n) :
    (cnfToAC0Formula C).eval x = Cslib.Logic.PL.CNF.eval x C := by
  have hcl : ∀ cl : Clause n,
      AC0Formula.eval (d := 1) (AC0Layer.bigOr (cl.map AC0Base.lit)) x =
        Cslib.Logic.PL.Clause.eval x cl := by
    intro cl
    induction cl with
    | nil => rfl
    | cons l ls ihl =>
      change (AC0Base.eval (.lit l) x ||
          AC0Formula.eval (d := 1) (AC0Layer.bigOr (ls.map AC0Base.lit)) x) =
        (Cslib.Logic.PL.Literal.eval x l || Cslib.Logic.PL.Clause.eval x ls)
      rw [ihl]
      rfl
  induction C with
  | nil => rfl
  | cons cl tl ih =>
    change (AC0Formula.eval (d := 1) (AC0Layer.bigOr (cl.map AC0Base.lit)) x &&
        (cnfToAC0Formula tl).eval x) =
      (Cslib.Logic.PL.Clause.eval x cl && Cslib.Logic.PL.CNF.eval x tl)
    rw [hcl cl, ih]

/-! ### Probability Distributions, PRG Fooling, and Bridges to `CslibFrontier` -/

/-- Discrete probability distribution on a finite type `α`. -/
@[expose] def IsProbDist {α : Type*} [Fintype α] (D : α → ℝ) : Prop :=
  (∀ a : α, 0 ≤ D a) ∧ ∑ a : α, D a = 1

/-- Uniform `{0, 1}` expectation `𝔼_{x ~ U_n}[f(x)]` of a Boolean function `f : BoolFunc n`. -/
@[expose] noncomputable def unifBitExp {n : ℕ} (f : BoolFunc n) : ℝ :=
  (1 / (2 ^ n : ℝ)) * ∑ x : Assignment n, if f x then (1 : ℝ) else 0

/-- Seeded `{0, 1}` expectation `𝔼_{z ~ U_s}[f(G(z))]` of `G : Assignment s → Assignment n`. -/
@[expose] noncomputable def prgBitExp {s n : ℕ} (G : Assignment s → Assignment n)
    (f : BoolFunc n) : ℝ :=
  (1 / (2 ^ s : ℝ)) * ∑ z : Assignment s, if f (G z) then (1 : ℝ) else 0

/-- Expectation `𝔼_{x ~ D}[f(x)]` under a distribution `D : Assignment n → ℝ`. -/
@[expose] noncomputable def distBitExp {n : ℕ} (D : Assignment n → ℝ) (f : BoolFunc n) : ℝ :=
  ∑ x : Assignment n, D x * (if f x then (1 : ℝ) else 0)

/-- Pushforward PMF on `Assignment n` induced by `G : Assignment s → Assignment n`. -/
@[expose] noncomputable def prgPushDist {s n : ℕ} (G : Assignment s → Assignment n) :
    Assignment n → ℝ :=
  fun x => (1 / (2 ^ s : ℝ)) * ((Finset.univ.filter fun z : Assignment s => G z = x).card : ℝ)

/-- Concrete PRG fooling predicate: `G : Assignment s → Assignment n` `eps`-fools `C`. -/
@[expose] noncomputable def EpsFools {s n : ℕ} (G : Assignment s → Assignment n)
    (C : Set (BoolFunc n)) (eps : ℝ) : Prop :=
  ∀ f ∈ C, |prgBitExp G f - unifBitExp f| ≤ eps

/-- Distributional fooling predicate over `IsProbDist`. -/
@[expose] noncomputable def DistEpsFools {n : ℕ} (D : Assignment n → ℝ)
    (C : Set (BoolFunc n)) (eps : ℝ) : Prop :=
  IsProbDist D ∧ ∀ f ∈ C, |distBitExp D f - unifBitExp f| ≤ eps

/-- `prgPushDist G` is a valid probability distribution. -/
theorem prgPushDist_isProbDist {s n : ℕ} (G : Assignment s → Assignment n) :
    IsProbDist (prgPushDist G) := by
  refine ⟨fun x => by unfold prgPushDist; positivity, ?_⟩
  unfold prgPushDist
  rw [← Finset.mul_sum]
  have hpart :
      (∑ x : Assignment n, ((Finset.univ.filter fun z : Assignment s => G z = x).card : ℝ)) =
        ((Finset.univ : Finset (Assignment s)).card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Assignment s)))
      (t := (Finset.univ : Finset (Assignment n)))
      (f := G) (fun _ _ => Finset.mem_univ _)).symm
  rw [hpart, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat]
  have h2s : (2 ^ s : ℝ) ≠ 0 := by positivity
  field_simp [h2s]

/-- Expectation under `prgPushDist G` equals `prgBitExp G`. -/
theorem distBitExp_prgPushDist {s n : ℕ} (G : Assignment s → Assignment n) (f : BoolFunc n) :
    distBitExp (prgPushDist G) f = prgBitExp G f := by
  unfold distBitExp prgPushDist prgBitExp
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  have hfib :
      (∑ x : Assignment n,
          ((Finset.univ.filter fun z : Assignment s => G z = x).card : ℝ) *
            (if f x then (1 : ℝ) else 0)) =
        ∑ x : Assignment n,
          ∑ z ∈ Finset.univ.filter (fun z : Assignment s => G z = x),
            (if f (G z) then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hconst :
        (∑ z ∈ Finset.univ.filter (fun z : Assignment s => G z = x),
            (if f (G z) then (1 : ℝ) else 0)) =
          ∑ _z ∈ Finset.univ.filter (fun z : Assignment s => G z = x),
            (if f x then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [(Finset.mem_filter.mp hz).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

/-- Equivalence between seeded `EpsFools` and distributional `DistEpsFools` on `prgPushDist`. -/
theorem epsFools_iff_distEpsFools {s n : ℕ} (G : Assignment s → Assignment n)
    (C : Set (BoolFunc n)) (eps : ℝ) :
    EpsFools G C eps ↔ DistEpsFools (prgPushDist G) C eps := by
  constructor
  · intro h
    refine ⟨prgPushDist_isProbDist G, fun f hf => ?_⟩
    rw [distBitExp_prgPushDist]
    exact h f hf
  · rintro ⟨_, h⟩ f hf
    rw [← distBitExp_prgPushDist]
    exact h f hf

/-- Bridge between `EpsFools` and `Cslib.BitString.Fools` on `bitVal ℝ ∘ f`. -/
theorem epsFools_iff_cslib_fools {s n : ℕ} (G : Assignment s → Assignment n)
    (C : Set (BoolFunc n)) (eps : ℝ) :
    EpsFools G C eps ↔
      ∀ f ∈ C, Cslib.BitString.Fools ((Cslib.Probability.PMF.uniformOfFintype (Assignment s)).map G)
        eps (fun x => Cslib.BitString.bitVal ℝ (f x)) := by
  have hunif : ∀ f : BoolFunc n,
      unifBitExp f = 𝔼 x : Assignment n, Cslib.BitString.bitVal ℝ (f x) := by
    intro f
    unfold unifBitExp
    rw [Fintype.expect_eq_sum_div_card]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    rw [one_div_mul_eq_div]
    have hsum : (∑ x : Assignment n, if f x then (1 : ℝ) else 0) =
        ∑ x : Assignment n, Cslib.BitString.bitVal ℝ (f x) :=
      Finset.sum_congr rfl fun x _ => by cases f x <;> simp [Cslib.BitString.bitVal]
    rw [hsum]
  have hprg : ∀ f : BoolFunc n,
      prgBitExp G f =
        ∑ x : Assignment n,
          (((Cslib.Probability.PMF.uniformOfFintype (Assignment s)).map G) x).toReal *
            Cslib.BitString.bitVal ℝ (f x) := by
    intro f
    rw [← distBitExp_prgPushDist G f]
    unfold distBitExp prgPushDist
    refine Finset.sum_congr rfl fun x _ => ?_
    have hbit : (if f x then (1 : ℝ) else 0) = Cslib.BitString.bitVal ℝ (f x) := by
      cases f x <;> simp [Cslib.BitString.bitVal]
    rw [hbit]
    congr 1
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp)]
    symm
    trans (∑ z : Assignment s, if G z = x then (1 / (2 ^ s : ℝ)) else 0)
    · refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : G z = x
      · subst h
        simp only [↓reduceIte, Cslib.Probability.PMF.uniformOfFintype_apply,
          ENNReal.toReal_inv, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
          Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div]
      · have hne : x ≠ G z := Ne.symm h
        simp only [hne, h, ↓reduceIte, ENNReal.toReal_zero]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  constructor <;> intro h f hf
  · have hf' := h f hf
    rw [hunif f, hprg f] at hf'
    exact hf'
  · have hf' := h f hf
    rw [hunif f, hprg f]
    exact hf'

/-- `unifBitExp f` lies in `[0, 1]`. -/
theorem unifBitExp_bounds {n : ℕ} (f : BoolFunc n) :
    0 ≤ unifBitExp f ∧ unifBitExp f ≤ 1 := by
  unfold unifBitExp
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num), ?_⟩
  have hle : (∑ x : Assignment n, if f x then (1 : ℝ) else 0) ≤ (2 ^ n : ℝ) := by
    calc
      (∑ x : Assignment n, if f x then (1 : ℝ) else 0)
        ≤ ∑ _x : Assignment n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
    _ = (2 ^ n : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
      simp
  have h2n : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  rw [one_div_mul_eq_div, div_le_one h2n]
  exact hle

/-- `distBitExp D f` lies in `[0, 1]` whenever `IsProbDist D`. -/
theorem distBitExp_bounds {n : ℕ} {D : Assignment n → ℝ} (hD : IsProbDist D) (f : BoolFunc n) :
    0 ≤ distBitExp D f ∧ distBitExp D f ≤ 1 := by
  rcases hD with ⟨hnn, hsum⟩
  unfold distBitExp
  refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg (hnn x) (by split_ifs <;> norm_num), ?_⟩
  calc
    (∑ x : Assignment n, D x * (if f x then (1 : ℝ) else 0))
      ≤ ∑ x : Assignment n, D x * 1 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hnn x)
    _ = 1 := by simp [hsum]

/-- Any two probability distributions differ in expectation on `f` by at most `1`. -/
theorem abs_distBitExp_sub_le_one {n : ℕ} {D₁ D₂ : Assignment n → ℝ}
    (h₁ : IsProbDist D₁) (h₂ : IsProbDist D₂) (f : BoolFunc n) :
    |distBitExp D₁ f - distBitExp D₂ f| ≤ 1 := by
  obtain ⟨h10, h11⟩ := distBitExp_bounds h₁ f
  obtain ⟨h20, h21⟩ := distBitExp_bounds h₂ f
  rw [abs_le]
  constructor <;> linarith

/-- Equivalence between `{0, 1}` expectation error and `(1/2)` times `{+1, -1}` (`signVal`)
error. -/
theorem abs_distBitExp_sub_unifBitExp_eq_sign {n : ℕ} {D : Assignment n → ℝ}
    (hD : IsProbDist D) (f : BoolFunc n) :
    |distBitExp D f - unifBitExp f| =
      (1 / 2 : ℝ) *
        |(∑ x : Assignment n, D x * boolToSign (f x)) -
          fourierCoeff (boolToSign ∘ f) ∅| := by
  have hbit : ∀ b : Bool, (if b then (1 : ℝ) else 0) = (1 - boolToSign b) / 2 := by
    intro b; cases b <;> norm_num [boolToSign, Cslib.BitString.signVal]
  have hd : distBitExp D f = (1 / 2 : ℝ) * (1 - ∑ x : Assignment n, D x * boolToSign (f x)) := by
    unfold distBitExp
    simp_rw [hbit]
    have hlin : ∀ x : Assignment n,
        D x * ((1 - boolToSign (f x)) / 2) =
          (1 / 2 : ℝ) * D x - (1 / 2 : ℝ) * (D x * boolToSign (f x)) := fun _ => by ring
    simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.mul_sum, hD.2]
    ring
  have hu : unifBitExp f = (1 / 2 : ℝ) * (1 - fourierCoeff (boolToSign ∘ f) ∅) := by
    unfold unifBitExp fourierCoeff
    rw [Cslib.BitString.fourierCoeff_eq_sum]
    simp_rw [hbit, Cslib.BitString.chi_empty, mul_one, Function.comp_apply]
    have hcard : (∑ _x : Assignment n, (1 : ℝ)) = (2 ^ n : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
      simp
    have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
    have hlin : (∑ x : Assignment n, (1 - boolToSign (f x)) / 2) =
        (1 / 2 : ℝ) * (2 ^ n : ℝ) - (1 / 2 : ℝ) * ∑ x : Assignment n, boolToSign (f x) := by
      have h1 : ∀ x : Assignment n, (1 - boolToSign (f x)) / 2 =
          (1 / 2 : ℝ) * 1 - (1 / 2 : ℝ) * boolToSign (f x) := fun _ => by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hcard]
    rw [hlin, Fintype.card_fin]
    field_simp [h2n]
  rw [hd, hu]
  have hdiff :
      (1 / 2 : ℝ) * (1 - ∑ x : Assignment n, D x * boolToSign (f x)) -
          (1 / 2 : ℝ) * (1 - fourierCoeff (boolToSign ∘ f) ∅) =
        -((1 / 2 : ℝ) *
          ((∑ x : Assignment n, D x * boolToSign (f x)) -
            fourierCoeff (boolToSign ∘ f) ∅)) := by ring
  rw [hdiff, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Seeded `{0, 1}` fooling error equals `(1/2)` times `{+1, -1}` expectation error. -/
theorem abs_prgBitExp_sub_unifBitExp_eq_sign {s n : ℕ}
    (G : Assignment s → Assignment n) (f : BoolFunc n) :
    |prgBitExp G f - unifBitExp f| =
      (1 / 2 : ℝ) *
        |((1 / (2 ^ s : ℝ)) * ∑ z : Assignment s, boolToSign (f (G z))) -
          fourierCoeff (boolToSign ∘ f) ∅| := by
  rw [← distBitExp_prgPushDist, abs_distBitExp_sub_unifBitExp_eq_sign (prgPushDist_isProbDist G)]
  congr 2
  unfold prgPushDist
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 2
  have hfib :
      (∑ x : Assignment n,
          ((Finset.univ.filter fun z : Assignment s => G z = x).card : ℝ) *
            boolToSign (f x)) =
        ∑ x : Assignment n,
          ∑ z ∈ Finset.univ.filter (fun z : Assignment s => G z = x),
            boolToSign (f (G z)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hconst :
        (∑ z ∈ Finset.univ.filter (fun z : Assignment s => G z = x),
            boolToSign (f (G z))) =
          ∑ _z ∈ Finset.univ.filter (fun z : Assignment s => G z = x),
            boolToSign (f x) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [(Finset.mem_filter.mp hz).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

/-- Closure of distributional fooling error under Boolean negation `f ↦ !f`. -/
theorem abs_distBitExp_not {n : ℕ} {D : Assignment n → ℝ} (hD : IsProbDist D) (f : BoolFunc n) :
    |distBitExp D (fun x => !(f x)) - unifBitExp (fun x => !(f x))| =
      |distBitExp D f - unifBitExp f| := by
  have hnot_ind : ∀ b : Bool, (if !b then (1 : ℝ) else 0) = 1 - (if b then 1 else 0) := by
    intro b; cases b <;> norm_num
  have hd : distBitExp D (fun x => !(f x)) = 1 - distBitExp D f := by
    unfold distBitExp
    simp_rw [hnot_ind, mul_sub, mul_one, Finset.sum_sub_distrib, hD.2]
  have hu : unifBitExp (fun x => !(f x)) = 1 - unifBitExp f := by
    unfold unifBitExp
    simp_rw [hnot_ind, Finset.sum_sub_distrib]
    have hcard : (∑ _x : Assignment n, (1 : ℝ)) = (2 ^ n : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
      simp
    have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
    rw [hcard, mul_sub]
    field_simp [h2n]
  rw [hd, hu,
    show (1 - distBitExp D f) - (1 - unifBitExp f) = -(distBitExp D f - unifBitExp f) by ring,
    abs_neg]

/-- Closure of PRG fooling error under Boolean negation `f ↦ !f`. -/
theorem abs_prgBitExp_not {s n : ℕ} (G : Assignment s → Assignment n) (f : BoolFunc n) :
    |prgBitExp G (fun x => !(f x)) - unifBitExp (fun x => !(f x))| =
      |prgBitExp G f - unifBitExp f| := by
  rw [← distBitExp_prgPushDist, ← distBitExp_prgPushDist]
  exact abs_distBitExp_not (prgPushDist_isProbDist G) f

/-- Bitwise XOR shift involutivity `xorAssign (xorAssign x a) a = x`. -/
theorem xorAssign_involutive_right {n : ℕ} (x a : Assignment n) :
    xorAssign (xorAssign x a) a = x := by
  funext i
  unfold xorAssign
  cases x i <;> cases a i <;> rfl

/-- Uniform expectation is invariant under bitwise XOR shifts `x ↦ xorAssign x a`. -/
theorem unifBitExp_xorAssign {n : ℕ} (f : BoolFunc n) (a : Assignment n) :
    unifBitExp (fun x => f (xorAssign x a)) = unifBitExp f := by
  unfold unifBitExp
  congr 1
  let e : Assignment n ≃ Assignment n :=
    { toFun := fun x => xorAssign x a
      invFun := fun x => xorAssign x a
      left_inv := fun x => xorAssign_involutive_right x a
      right_inv := fun x => xorAssign_involutive_right x a }
  exact Equiv.sum_comp e (fun x => if f x then (1 : ℝ) else 0)

/-- Shifting a PRG output by `a : Assignment n` equals testing `f` shifted by `a`. -/
theorem prgBitExp_xorAssign_shift {s n : ℕ} (G : Assignment s → Assignment n)
    (a : Assignment n) (f : BoolFunc n) :
    |prgBitExp (fun z => xorAssign (G z) a) f - unifBitExp f| =
      |prgBitExp G (fun x => f (xorAssign x a)) - unifBitExp (fun x => f (xorAssign x a))| := by
  rw [unifBitExp_xorAssign]
  rfl

/-- Finite convex mixture of distributions on `Assignment n`. -/
@[expose] noncomputable def mixDist {ι : Type*} [Fintype ι] {n : ℕ}
    (w : ι → ℝ) (D : ι → Assignment n → ℝ) : Assignment n → ℝ :=
  fun x => ∑ u : ι, w u * D u x

/-- A convex mixture of probability distributions is a probability distribution. -/
theorem mixDist_isProbDist {ι : Type*} [Fintype ι] {n : ℕ}
    {w : ι → ℝ} (hw : IsProbDist w) {D : ι → Assignment n → ℝ}
    (hD : ∀ u : ι, IsProbDist (D u)) :
    IsProbDist (mixDist w D) := by
  refine ⟨fun x => Finset.sum_nonneg fun u _ => mul_nonneg (hw.1 u) ((hD u).1 x), ?_⟩
  unfold mixDist
  rw [Finset.sum_comm]
  have h1 : ∀ u : ι, (∑ x : Assignment n, w u * D u x) = w u := by
    intro u
    rw [← Finset.mul_sum, (hD u).2, mul_one]
  simp_rw [h1]
  exact hw.2

/-- Convex combinations preserve `DistEpsFools`. -/
theorem distEpsFools_mixDist {ι : Type*} [Fintype ι] {n : ℕ}
    {w : ι → ℝ} (hw : IsProbDist w) {D : ι → Assignment n → ℝ}
    {C : Set (BoolFunc n)} {eps : ℝ}
    (hD : ∀ u : ι, DistEpsFools (D u) C eps) :
    DistEpsFools (mixDist w D) C eps := by
  refine ⟨mixDist_isProbDist hw (fun u => (hD u).1), fun f hf => ?_⟩
  have hexp :
      distBitExp (mixDist w D) f - unifBitExp f =
        ∑ u : ι, w u * (distBitExp (D u) f - unifBitExp f) := by
    unfold distBitExp mixDist
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ u : ι,
        (∑ x : Assignment n, w u * D u x * (if f x then (1 : ℝ) else 0)) =
          w u * ∑ x : Assignment n, D u x * (if f x then (1 : ℝ) else 0) := by
      intro u
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2, one_mul]
  rw [hexp]
  calc
    |∑ u : ι, w u * (distBitExp (D u) f - unifBitExp f)|
      ≤ ∑ u : ι, |w u * (distBitExp (D u) f - unifBitExp f)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u : ι, w u * |distBitExp (D u) f - unifBitExp f| := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [abs_mul, abs_of_nonneg (hw.1 u)]
    _ ≤ ∑ u : ι, w u * eps :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ((hD u).2 f hf) (hw.1 u)
    _ = eps := by rw [← Finset.sum_mul, hw.2, one_mul]

/-- Hybrid telescoping triangle inequality across `w` intermediate distributions. -/
theorem hybrid_distBitExp_bound {n : ℕ} :
    ∀ (w : ℕ) (H : Fin (w + 1) → Assignment n → ℝ) (f : BoolFunc n),
      |distBitExp (H 0) f - distBitExp (H (Fin.last w)) f| ≤
        ∑ i : Fin w, |distBitExp (H i.castSucc) f - distBitExp (H i.succ) f| := by
  intro w
  induction w with
  | zero =>
    intro H f
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0]
    simp
  | succ w ih =>
    intro H f
    have hsplit := abs_sub_le
      (distBitExp (H 0) f)
      (distBitExp (H (Fin.castSucc (Fin.last w))) f)
      (distBitExp (H (Fin.last (w + 1))) f)
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun j => H j.castSucc) f
    have h0eq : (0 : Fin (w + 1)).castSucc = (0 : Fin (w + 2)) := rfl
    have hsucc : (Fin.last w).succ = Fin.last (w + 1) := rfl
    rw [h0eq] at hprev
    have hsum_eq :
        (∑ i : Fin w,
          |distBitExp (H i.castSucc.castSucc) f - distBitExp (H i.succ.castSucc) f|) =
        ∑ i : Fin w,
          |distBitExp (H i.castSucc.castSucc) f - distBitExp (H i.castSucc.succ) f| := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : i.succ.castSucc = i.castSucc.succ := by ext; rfl
      rw [hs]
    rw [hsum_eq] at hprev
    rw [← hsucc] at hsplit ⊢
    linarith

/-! ### Small-Bias, `k`-Wise Independence, `k`-Wise `p`-Boundedness, and `CNFPRGProvider` -/

/-- `G : Assignment s → Assignment n` is `delta`-biased if every nonempty Walsh character has
expectation magnitude at most `delta`. -/
@[expose] noncomputable def IsSmallBias {s n : ℕ} (G : Assignment s → Assignment n)
    (delta : ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty →
    |(1 / (2 ^ s : ℝ)) * ∑ z : Assignment s, walshChar S (G z)| ≤ delta

/-- Equivalence between `IsSmallBias` and `Cslib.BitString.IsSmallBias`. -/
theorem isSmallBias_iff_cslib {s n : ℕ} (G : Assignment s → Assignment n) (delta : ℝ) :
    IsSmallBias G delta ↔
      Cslib.BitString.IsSmallBias delta
        ((Cslib.Probability.PMF.uniformOfFintype (Assignment s)).map G) := by
  have hbias : ∀ S : Finset (Fin n),
      Cslib.BitString.bias ((Cslib.Probability.PMF.uniformOfFintype (Assignment s)).map G) S =
        (1 / (2 ^ s : ℝ)) * ∑ z : Assignment s, walshChar S (G z) := by
    intro S
    rw [Cslib.BitString.bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    rw [one_div_mul_eq_div]
  constructor
  · intro h S hS
    rw [hbias S]
    exact h S hS
  · intro h S hS
    rw [← hbias S]
    exact h S hS

/-- Exact `k`-wise independence of a seeded hash family `H : Assignment s → Fin n → Y`. -/
@[expose] noncomputable def IsKWiseIndependent {s n : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
    (k : ℕ) (H : Assignment s → Fin n → Y) : Prop :=
  ∀ (B : Finset (Fin n)) (target : Fin n → Y), B.card ≤ k →
    ((Finset.univ.filter fun z : Assignment s => ∀ i ∈ B, H z i = target i).card : ℝ) /
      (2 ^ s : ℝ) = (1 / (Fintype.card Y : ℝ)) ^ B.card

/-- Bridge from `Cslib.Probability.IsKWiseIndependentHash` to `IsKWiseIndependent`. -/
theorem isKWiseIndependent_of_cslib {s n : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
    {k : ℕ} {H : Assignment s → Fin n → Y}
    (hH : Cslib.Probability.IsKWiseIndependentHash k H) :
    IsKWiseIndependent k H := by
  intro B target hBk
  have hd := hH.dens_filter_restrict_eq hBk (B.restrict target)
  have hcast :
      (((Finset.univ.filter fun z : Assignment s =>
          B.restrict (H z) = B.restrict target).dens : ℚ≥0) : ℝ) =
      (((((Fintype.card Y : ℚ≥0) ^ B.card)⁻¹ : ℚ≥0)) : ℝ) := by
    exact_mod_cast hd
  have hfilt :
      (Finset.univ.filter fun z : Assignment s => B.restrict (H z) = B.restrict target) =
        Finset.univ.filter fun z : Assignment s => ∀ i ∈ B, H z i = target i := by
    ext z
    simp [Finset.restrict, funext_iff]
  rw [hfilt, Finset.dens] at hcast
  simp only [NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_inv, NNRat.cast_pow,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcast
  push_cast at hcast
  rw [hcast, one_div, inv_pow]

/-- `k`-wise `p`-bounded random subset `Λ : Assignment s → Finset (Fin n)` (Definition 3). -/
@[expose] noncomputable def IsKWisePBounded {s n : ℕ} (k : ℕ) (p : ℝ)
    (Λ : Assignment s → Finset (Fin n)) : Prop :=
  ∀ B : Finset (Fin n), B.card ≤ k →
    ((Finset.univ.filter fun z : Assignment s => B ⊆ Λ z).card : ℝ) / (2 ^ s : ℝ) ≤
      p ^ B.card

/-- Concrete provider of pseudorandom generators for `m`-clause CNFs on `n` variables at
inverse-accuracy scale `epsInv` (error `≤ 1 / epsInv`). Pure computational data (`Type`). -/
structure CNFPRGProvider where
  /-- Seed length `seedLen n m epsInv`. -/
  seedLen : ℕ → ℕ → ℕ → ℕ
  /-- Generator `gen n m epsInv : Assignment (seedLen n m epsInv) → Assignment n`. -/
  gen : (n m epsInv : ℕ) → Assignment (seedLen n m epsInv) → Assignment n

/-- Validity predicate for a `CNFPRGProvider`: `P.gen n m epsInv` `(1 / epsInv)`-fools every
`C : CNF n` of at most `m` clauses (`C.length ≤ m`) whenever `1 ≤ epsInv`. -/
@[expose] noncomputable def CNFPRGProvider.IsValid (P : CNFPRGProvider) : Prop :=
  ∀ (n m epsInv : ℕ), 1 ≤ epsInv →
    EpsFools (P.gen n m epsInv)
      {f : BoolFunc n | ∃ C : CNF n, C.length ≤ m ∧ (fun x => Cslib.Logic.PL.CNF.eval x C) = f}
      (1 / (epsInv : ℝ))

/-! ### Seed Splitting and Binary Encoding Equivalences -/

/-- Split an `(a + b)`-bit seed into `a`-bit and `b`-bit parts. -/
@[expose] def splitAddSeed (a b : ℕ) : Assignment (a + b) ≃ Assignment a × Assignment b where
  toFun z := (fun i => z ⟨i.val, by omega⟩, fun i => z ⟨a + i.val, by omega⟩)
  invFun p i := if h : i.val < a then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - a, by omega⟩
  left_inv z := by
    funext i
    dsimp only
    by_cases h : i.val < a
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      exact congrArg z (Fin.ext (by dsimp only; omega))
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · dsimp only
      simp only [i.isLt, ↓reduceDIte]
    · dsimp only
      have hnot : ¬(a + i.val < a) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg p₂ (Fin.ext (by dsimp only; omega))

/-- Split a `2 * r`-bit seed into two `r`-bit halves. -/
@[expose] def splitTwoSeed (r : ℕ) : Assignment (2 * r) ≃ Assignment r × Assignment r :=
  (Equiv.cast (congrArg Assignment (two_mul r))).trans (splitAddSeed r r)

/-- Binary encoding `Fin (2 ^ b) ≃ Assignment b`. -/
@[expose] def finTwoPowEquivAssign : (b : ℕ) → Fin (2 ^ b) ≃ Assignment b
  | 0 =>
    { toFun := fun _ i => i.elim0
      invFun := fun _ => ⟨0, by decide⟩
      left_inv := fun x => by ext; have hv := x.isLt; omega
      right_inv := fun f => funext fun i => i.elim0 }
  | b + 1 =>
    let e := finTwoPowEquivAssign b
    { toFun := fun x =>
        Fin.cons (decide (x.val % 2 = 1))
          (e ⟨x.val / 2, by
            have hxlt : x.val < 2 ^ (b + 1) := x.isLt
            have hp : 2 ^ (b + 1) = 2 * 2 ^ b := pow_succ' 2 b
            omega⟩)
      invFun := fun f =>
        ⟨(if f 0 then 1 else 0) + 2 * (e.symm (Fin.tail f)).val, by
          have hlt := (e.symm (Fin.tail f)).isLt
          have hp : 2 ^ (b + 1) = 2 * 2 ^ b := pow_succ' 2 b
          cases f 0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩
      left_inv := fun x => by
        ext
        simp only [Fin.cons_zero, Fin.tail_cons, Equiv.symm_apply_apply]
        by_cases hodd : x.val % 2 = 1
        · simp only [hodd, decide_true, ↓reduceIte]; omega
        · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      right_inv := fun f => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]
          have hpar : ∀ (x : Bool) (q : ℕ),
              decide (((if x then 1 else 0) + 2 * q) % 2 = 1) = x := by
            intro x q
            cases x
            · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
              rw [decide_eq_false_iff_not]; omega
            · simp only [↓reduceIte]
              rw [decide_eq_true_eq]; omega
          exact hpar (f 0) (e.symm (Fin.tail f)).val
        · simp only [Fin.cons_succ]
          have hdiv : ((if f 0 then 1 else 0) + 2 * (e.symm (Fin.tail f)).val) / 2 =
              (e.symm (Fin.tail f)).val := by
            cases f 0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
          have hfin : (⟨((if f 0 then 1 else 0) + 2 * (e.symm (Fin.tail f)).val) / 2,
              by
                have hlt := (e.symm (Fin.tail f)).isLt
                cases f 0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩ :
                Fin (2 ^ b)) =
              e.symm (Fin.tail f) := Fin.ext hdiv
          rw [hfin, Equiv.apply_symm_apply]
          rfl }

/-- Explicit product-seed splitting `Assignment (k * r) ≃ (Fin k → Assignment r)`. -/
@[expose] def splitBlocksSeed (k r : ℕ) : Assignment (k * r) ≃ (Fin k → Assignment r) where
  toFun z j u := z ⟨j.val * r + u.val, by
    have hj : j.val + 1 ≤ k := j.isLt
    calc
      j.val * r + u.val < j.val * r + r := Nat.add_lt_add_left u.isLt _
      _ = (j.val + 1) * r := by ring
      _ ≤ k * r := Nat.mul_le_mul_right r hj⟩
  invFun g idx :=
    have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 => by
      subst h0; exact Nat.not_lt_zero idx.val (by simpa using idx.isLt)
    g ⟨idx.val / r, (Nat.div_lt_iff_lt_mul hr0).mpr idx.isLt⟩ ⟨idx.val % r, Nat.mod_lt idx.val hr0⟩
  left_inv z := by
    funext idx
    have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 => by
      subst h0; exact Nat.not_lt_zero idx.val (by simpa using idx.isLt)
    refine congrArg z (Fin.ext ?_)
    dsimp only
    have := Nat.div_add_mod idx.val r
    have : r * (idx.val / r) = idx.val / r * r := mul_comm _ _
    omega
  right_inv g := by
    funext j u
    have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 => by subst h0; exact u.elim0
    have hdiv : (j.val * r + u.val) / r = j.val := by
      rw [mul_comm, Nat.mul_add_div hr0, Nat.div_eq_of_lt u.isLt, add_zero]
    have hmod : (j.val * r + u.val) % r = u.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
    have hj_eq : (⟨(j.val * r + u.val) / r,
        (Nat.div_lt_iff_lt_mul hr0).mpr (by
          have hj : j.val + 1 ≤ k := j.isLt
          calc j.val * r + u.val < j.val * r + r := Nat.add_lt_add_left u.isLt _
            _ = (j.val + 1) * r := by ring
            _ ≤ k * r := Nat.mul_le_mul_right r hj)⟩ : Fin k) = j := Fin.ext hdiv
    have hu_eq : (⟨(j.val * r + u.val) % r, Nat.mod_lt _ hr0⟩ : Fin r) = u := Fin.ext hmod
    exact congrArg₂ g hj_eq hu_eq

/-! ### `R_p` Random Restrictions and Criticality -/

/-- Single-coordinate `R_p` probability weight (`none ↦ p`, `some _ ↦ (1 - p) / 2`). -/
@[expose] noncomputable def rpCoordWeight (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1 - p) / 2

/-- Product `R_p` probability weight on `Restriction n`. -/
@[expose] noncomputable def rpWeight {n : ℕ} (p : ℝ) (ρ : Restriction n) : ℝ :=
  ∏ i : Fin n, rpCoordWeight p (ρ i)

/-- Nonnegativity of `rpWeight` for `0 ≤ p ≤ 1`. -/
theorem rpWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : Restriction n) :
    0 ≤ rpWeight p ρ := by
  unfold rpWeight
  refine Finset.prod_nonneg fun i _ => ?_
  cases ρ i <;> dsimp only [rpCoordWeight] <;> linarith

/-- `rpWeight p` sums to `1` over all restrictions. -/
theorem sum_rpWeight_eq_one {n : ℕ} (p : ℝ) :
    ∑ ρ : Restriction n, rpWeight p ρ = 1 := by
  unfold rpWeight
  rw [(Fintype.prod_sum (fun (_ : Fin n) (o : Option Bool) => rpCoordWeight p o)).symm]
  refine Finset.prod_eq_one fun _ _ => ?_
  have huniv : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by
    ext o; cases o with | none => simp | some b => cases b <;> simp
  rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [rpCoordWeight]
  ring

/-- Decision-tree depth tail `Pr_{ρ ~ R_p}[dtDepth (f|_ρ) ≥ t]`. -/
@[expose] noncomputable def rpDtTail {n : ℕ} (p : ℝ) (f : BoolFunc n) (t : ℕ) : ℝ :=
  ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => t ≤ dtDepth (restrictFunc f ρ)),
    rpWeight p ρ

/-- Criticality predicate: `f` is `lam`-critical if `Pr_{ρ ~ R_p}[DT(f|_ρ) ≥ t] ≤ (p * lam)^t`
for all `0 ≤ p ≤ 1` and all `t : ℕ`. -/
@[expose] noncomputable def IsCritical {n : ℕ} (f : BoolFunc n) (lam : ℝ) : Prop :=
  ∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ t : ℕ, rpDtTail p f t ≤ (p * lam) ^ t

/-- Monotonicity of `IsCritical` in `lam`. -/
theorem IsCritical.mono {n : ℕ} {f : BoolFunc n} {lam₁ lam₂ : ℝ}
    (h : IsCritical f lam₁) (hle : lam₁ ≤ lam₂) : IsCritical f lam₂ := by
  intro p hp0 hp1 t
  refine le_trans (h p hp0 hp1 t) ?_
  by_cases h1 : 0 ≤ p * lam₁
  · exact pow_le_pow_left₀ h1 (mul_le_mul_of_nonneg_left hle hp0) t
  · have htail_nn : 0 ≤ rpDtTail p f t :=
      Finset.sum_nonneg fun ρ _ => rpWeight_nonneg hp0 hp1 ρ
    have hneg : p * lam₁ < 0 := lt_of_not_ge h1
    have ht0 : t = 0 := by
      by_contra ht
      have hodd := h p hp0 hp1 1
      have htail1 : 0 ≤ rpDtTail p f 1 :=
        Finset.sum_nonneg fun ρ _ => rpWeight_nonneg hp0 hp1 ρ
      simp only [pow_one] at hodd
      linarith
    subst ht0
    simp

/-- Hereditary criticality (`∀ ρ : Restriction n, IsCritical (restrictFunc f ρ) lam`). -/
@[expose] noncomputable def IsHereditarilyCritical {n : ℕ} (f : BoolFunc n) (lam : ℝ) : Prop :=
  ∀ ρ : Restriction n, IsCritical (restrictFunc f ρ) lam

/-! ### Semantic Characterization Lemmas -/

/-- `dtDepth` coincides with `Cslib.DecisionTree.complexity`. -/
theorem dtDepth_eq_complexity {n : ℕ} (f : BoolFunc n) :
    dtDepth f = Cslib.DecisionTree.complexity f := rfl

/-- `boolToSign` coincides with `Cslib.BitString.signVal`. -/
theorem boolToSign_eq_signVal (b : Bool) :
    boolToSign b = Cslib.BitString.signVal b := rfl

/-- `walshChar` coincides with `Cslib.BitString.chi ℝ`. -/
theorem walshChar_eq_chi {n : ℕ} (S : Finset (Fin n)) (x : Assignment n) :
    walshChar S x = Cslib.BitString.chi ℝ S x := rfl

/-- `fourierCoeff` coincides with `Cslib.BitString.fourierCoeff`. -/
theorem fourierCoeff_eq_cslib {n : ℕ} (f : Assignment n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff f S = Cslib.BitString.fourierCoeff f S := rfl

/-- Coordinatewise formula for `xorAssign`. -/
theorem xorAssign_eval {n : ℕ} (x y : Assignment n) (i : Fin n) :
    xorAssign x y i = xor (x i) (y i) := rfl

/-- Evaluation of a restricted Boolean function `restrictFunc f ρ`. -/
theorem restrictFunc_eval {n : ℕ} (f : BoolFunc n) (ρ : Restriction n) (x : Assignment n) :
    restrictFunc f ρ x = f (ρ.fill x) := rfl

/-- Coordinatewise match formula for restriction composition `compRestr`. -/
theorem compRestr_eval {n : ℕ} (ρ₁ ρ₂ : Restriction n) (i : Fin n) :
    compRestr ρ₁ ρ₂ i = match ρ₁ i with | some b => some b | none => ρ₂ i := rfl

/-- `compRestr` preserves coordinates already fixed by the first restriction. -/
@[simp] theorem compRestr_of_some {n : ℕ} {ρ₁ ρ₂ : Restriction n} {i : Fin n} {b : Bool}
    (h : ρ₁ i = some b) : compRestr ρ₁ ρ₂ i = some b := by
  simp [compRestr, h]

/-- `compRestr` falls through to the second restriction on coordinates free in the first. -/
@[simp] theorem compRestr_of_none {n : ℕ} {ρ₁ ρ₂ : Restriction n} {i : Fin n}
    (h : ρ₁ i = none) : compRestr ρ₁ ρ₂ i = ρ₂ i := by
  simp [compRestr, h]

/-- `setStrRestr Λ x` coincides with `PartialAssignment.outside Λ x`. -/
theorem setStrRestr_eq_outside {n : ℕ} (Λ : Finset (Fin n)) (x : Assignment n) :
    setStrRestr Λ x = Cslib.BitString.PartialAssignment.outside Λ x := rfl

/-- Evaluation of a negated literal `litNeg l`. -/
theorem litNeg_eval {n : ℕ} (x : Assignment n) (l : Literal n) :
    Cslib.Logic.PL.Literal.eval x (litNeg l) = !(Cslib.Logic.PL.Literal.eval x l) := by
  cases h1 : x l.1 <;> cases h2 : l.2 <;>
    simp [litNeg, Std.Sat.Literal.negate, Cslib.Logic.PL.Literal.eval, h1, h2]

/-- Variable projection of `litNeg l`. -/
theorem litNeg_fst {n : ℕ} (l : Literal n) : (litNeg l).1 = l.1 := rfl

/-- Polarity projection of `litNeg l`. -/
theorem litNeg_snd {n : ℕ} (l : Literal n) : (litNeg l).2 = !l.2 := rfl

/-- Double negation of a literal is the identity. -/
theorem litNeg_litNeg {n : ℕ} (l : Literal n) : litNeg (litNeg l) = l := by
  cases l
  simp [litNeg, Std.Sat.Literal.negate]

/-- Total leaf count of a DNF expressed as a sum of term lengths. -/
theorem dnfLeafCount_eq_sum {n : ℕ} (F : DNF n) :
    dnfLeafCount F = (F.map List.length).sum := rfl

/-- Leaf count of the empty DNF is `0`. -/
@[simp] theorem dnfLeafCount_nil {n : ℕ} : dnfLeafCount (n := n) [] = 0 := rfl

/-- Leaf count of a cons DNF adds the head term's length. -/
@[simp] theorem dnfLeafCount_cons {n : ℕ} (T : Term n) (F : DNF n) :
    dnfLeafCount (T :: F) = T.length + dnfLeafCount F := rfl

/-- `restrictLit` evaluates to `some false` when `ρ` fixes the variable to the opposite polarity. -/
theorem restrictLit_eq_some_false_of_ne {n : ℕ} {ρ : Restriction n} {l : Literal n} {b : Bool}
    (hρ : ρ l.1 = some b) (hne : b ≠ l.2) : restrictLit ρ l = some false := by
  unfold restrictLit
  rw [hρ]
  cases b <;> cases h2 : l.2 <;> simp_all

/-- Restricting the empty term yields `some []`. -/
@[simp] theorem restrictTerm_nil {n : ℕ} (ρ : Restriction n) :
    restrictTerm ρ [] = some [] := rfl

/-- Recursive step equation for `restrictTerm`. -/
theorem restrictTerm_cons {n : ℕ} (ρ : Restriction n) (l : Literal n) (tl : Term n) :
    restrictTerm ρ (l :: tl) =
      match restrictLit ρ l with
      | some false => none
      | some true => restrictTerm ρ tl
      | none => (restrictTerm ρ tl).map (l :: ·) := rfl

/-- `restrictDNF` filters and maps `restrictTerm`. -/
theorem restrictDNF_eq_filterMap {n : ℕ} (ρ : Restriction n) (F : DNF n) :
    restrictDNF ρ F = F.filterMap (restrictTerm ρ) := rfl

/-- Evaluation of a constant `AC0Base`. -/
@[simp] theorem AC0Base.eval_const {n : ℕ} (b : Bool) (x : Assignment n) :
    (AC0Base.const b).eval x = b := rfl

/-- Evaluation of a literal `AC0Base`. -/
@[simp] theorem AC0Base.eval_lit {n : ℕ} (l : Literal n) (x : Assignment n) :
    (AC0Base.lit l).eval x = Cslib.Logic.PL.Literal.eval x l := rfl

/-- Negation of a constant `AC0Base`. -/
@[simp] theorem negAC0Base_const {n : ℕ} (b : Bool) :
    negAC0Base (n := n) (.const b) = .const (!b) := rfl

/-- Negation of a literal `AC0Base`. -/
@[simp] theorem negAC0Base_lit {n : ℕ} (l : Literal n) :
    negAC0Base (.lit l) = .lit (litNeg l) := rfl

/-- Evaluation of a depth-`0` `AC0Formula`. -/
@[simp] theorem AC0Formula.eval_zero {n : ℕ} (b : AC0Base n) (x : Assignment n) :
    AC0Formula.eval (d := 0) b x = b.eval x := rfl

/-- Evaluation of a `.base` node in `AC0Formula n (d + 1)`. -/
@[simp] theorem AC0Formula.eval_base {n d : ℕ} (b : AC0Base n) (x : Assignment n) :
    AC0Formula.eval (d := d + 1) (.base b) x = b.eval x := rfl

/-- Evaluation of a `.bigOr` node in `AC0Formula n (d + 1)`. -/
@[simp] theorem AC0Formula.eval_bigOr {n d : ℕ} (cs : List (AC0Formula n d)) (x : Assignment n) :
    AC0Formula.eval (d := d + 1) (.bigOr cs) x = cs.any (fun c => c.eval x) := rfl

/-- Evaluation of a `.bigAnd` node in `AC0Formula n (d + 1)`. -/
@[simp] theorem AC0Formula.eval_bigAnd {n d : ℕ} (cs : List (AC0Formula n d)) (x : Assignment n) :
    AC0Formula.eval (d := d + 1) (.bigAnd cs) x = cs.all (fun c => c.eval x) := rfl

/-- Size of a depth-`0` `AC0Formula` is `1`. -/
@[simp] theorem AC0Formula.size_zero {n : ℕ} (b : AC0Base n) :
    AC0Formula.size (d := 0) b = 1 := rfl

/-- Negation of a `.bigOr` node yields `.bigAnd` of negated children. -/
@[simp] theorem negAC0Formula_bigOr {n d : ℕ} (cs : List (AC0Formula n d)) :
    negAC0Formula (d := d + 1) (.bigOr cs) = .bigAnd (cs.map negAC0Formula) := rfl

/-- Negation of a `.bigAnd` node yields `.bigOr` of negated children. -/
@[simp] theorem negAC0Formula_bigAnd {n d : ℕ} (cs : List (AC0Formula n d)) :
    negAC0Formula (d := d + 1) (.bigAnd cs) = .bigOr (cs.map negAC0Formula) := rfl

/-- Explicit depth-2 `AC0Formula` representation of `cnfToAC0Formula C`. -/
theorem cnfToAC0Formula_eq {n : ℕ} (C : CNF n) :
    cnfToAC0Formula C =
      AC0Layer.bigAnd (C.map fun cl => AC0Layer.bigOr (cl.map AC0Base.lit)) := rfl

/-- Explicit average formula for `unifBitExp`. -/
theorem unifBitExp_eq_avg {n : ℕ} (f : BoolFunc n) :
    unifBitExp f = (1 / (2 ^ n : ℝ)) * ∑ x : Assignment n, if f x then (1 : ℝ) else 0 := rfl

/-- Explicit average formula for `prgBitExp`. -/
theorem prgBitExp_eq_avg {s n : ℕ} (G : Assignment s → Assignment n) (f : BoolFunc n) :
    prgBitExp G f = (1 / (2 ^ s : ℝ)) * ∑ z : Assignment s, if f (G z) then (1 : ℝ) else 0 := rfl

/-- Coordinate weight of an unassigned coordinate under `R_p`. -/
@[simp] theorem rpCoordWeight_none (p : ℝ) : rpCoordWeight p none = p := rfl

/-- Coordinate weight of an assigned coordinate under `R_p`. -/
@[simp] theorem rpCoordWeight_some (p : ℝ) (b : Bool) :
    rpCoordWeight p (some b) = (1 - p) / 2 := rfl

/-- Product formula for `rpWeight`. -/
theorem rpWeight_eq_prod {n : ℕ} (p : ℝ) (ρ : Restriction n) :
    rpWeight p ρ = ∏ i : Fin n, rpCoordWeight p (ρ i) := rfl

/-- Filtered sum formula for `rpDtTail`. -/
theorem rpDtTail_eq_sum {n : ℕ} (p : ℝ) (f : BoolFunc n) (t : ℕ) :
    rpDtTail p f t =
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => t ≤ dtDepth (restrictFunc f ρ)),
        rpWeight p ρ := rfl

end Papers.arxiv_2301_10102
