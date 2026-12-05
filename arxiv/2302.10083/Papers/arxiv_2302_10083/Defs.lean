module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Udovenko, "DenseQMC: an efficient
   bit-slice implementation of the Quine-McCluskey algorithm", arXiv:2302.10083,
   https://arxiv.org/abs/2302.10083. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for DenseQMC

Core definitions, notation, and foundational lemmas for `arXiv:2302.10083`
("DenseQMC: an efficient bit-slice implementation of the Quine-McCluskey algorithm",
Aleksei Udovenko), covering Section 2 (Definitions 1–3, Example 1), Section 3 (Observation 1,
Example 2), Section 4.1 (Definition 4), and Section 4.2 (Notation 1).

## Main definitions

* `Symbol`: the ternary alphabet `Σ = {0, 1, *}` (`zero`, `one`, `star`).
* `Minterm`: strings `Fin n → Symbol` representing products of literals (Definition 1).
* `Minterm.eval`, `Minterm.toTerm`, `Minterm.weight`, `Minterm.degree`: evaluation, DNF-term
  bridge to `Cslib.Logic.PL.Term`, wildcard count, and literal degree.
* `IsImplicant`, `Minterm.Divides`, `Minterm.ProperDivisor`, `IsPrimeImplicant`,
  `IsRedundantImplicant`: Definitions 2 and 3.
* `Minterm.CompatibleAt`, `Minterm.Compatible`, `Minterm.combineAt`: compatible minterms
  differing at one coordinate and their combination (Observation 1).
* `mergeOp`, `reduceOp`: the ternary Boolean operations `Merge` and `Reduce` (Definition 4).
* `rho`, `rhoVal`: the base-3 bijection `Minterm n ≃ Fin (3 ^ n)` (Notation 1).

## Main results

* `Minterm.eval_toTerm`: exact agreement between `Minterm.eval` and `Cslib.Logic.PL.Term.eval`.
* `Minterm.eval_combineAt`: Observation 1 (`s(x) ∨ t(x) = (s + t)(x)`).
* `exists_compatibleAt_of_isImplicant_weight_pos`: converse of Observation 1.
* `isPrimeImplicant_iff_no_single_star_implicant`: prime implicant characterization via
  single-wildcard generalizations.
* `rhoVal_update_of_zero`: base-3 arithmetic for updating a single ternary coordinate.
-/

public section

namespace Papers.arxiv_2302_10083

/-! ### Section 2: Ternary alphabet and minterms (Definition 1) -/

/-- The ternary alphabet `Σ = {0, 1, *}` for representing minterms, where `star` is the
wildcard symbol (`main.tex:441`). -/
inductive Symbol : Type
  /-- Negated literal (`0`). -/
  | zero
  /-- Positive literal (`1`). -/
  | one
  /-- Absent variable / wildcard (`*`). -/
  | star
  deriving DecidableEq, Repr

namespace Symbol

/-- Numerical digit `ρ(a) ∈ {0, 1, 2}` associated with a ternary symbol (`main.tex:767`). -/
@[expose]
def toFin3 : Symbol → Fin 3
  | .zero => 0
  | .one => 1
  | .star => 2

/-- Inverse of `toFin3`. -/
@[expose]
def ofFin3 : Fin 3 → Symbol
  | ⟨0, _⟩ => .zero
  | ⟨1, _⟩ => .one
  | ⟨2, _⟩ => .star

@[simp] theorem ofFin3_zero : ofFin3 0 = .zero := rfl

/-- Equivalence `Symbol ≃ Fin 3` realizing `ρ(0) = 0, ρ(1) = 1, ρ(*) = 2`. -/
@[expose]
def equivFin3 : Symbol ≃ Fin 3 where
  toFun := toFin3
  invFun := ofFin3
  left_inv a := by cases a <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- `Fintype` instance on `Symbol` transferred from `Fin 3`. -/
instance instFintype : Fintype Symbol :=
  Fintype.ofEquiv (Fin 3) equivFin3.symm

@[simp]
theorem card : Fintype.card Symbol = 3 := by
  rw [Fintype.card_congr equivFin3, Fintype.card_fin]

/-- Natural-number value `ρ(a) ∈ {0, 1, 2}`. -/
@[expose]
def toNat (a : Symbol) : ℕ := a.toFin3.val

@[simp] theorem toNat_zero : Symbol.zero.toNat = 0 := rfl
@[simp] theorem toNat_one : Symbol.one.toNat = 1 := rfl
@[simp] theorem toNat_star : Symbol.star.toNat = 2 := rfl

theorem toNat_lt_three (a : Symbol) : a.toNat < 3 := a.toFin3.isLt

/-- Embed a Boolean bit `{0, 1}` into `Σ = {0, 1, *}`. -/
@[expose]
def ofBool : Bool → Symbol
  | false => .zero
  | true => .one

@[simp] theorem ofBool_false : ofBool false = .zero := rfl
@[simp] theorem ofBool_true : ofBool true = .one := rfl

@[simp] theorem toNat_ofBool (b : Bool) : (ofBool b).toNat = if b then 1 else 0 := by
  cases b <;> rfl

theorem ofBool_ne_star (b : Bool) : ofBool b ≠ .star := by
  cases b <;> decide

theorem ofBool_injective : Function.Injective ofBool := by
  intro a b h
  cases a <;> cases b <;> simp_all [ofBool]

/-- Whether a ternary symbol matches a Boolean bit. -/
@[expose]
def matchesBit : Symbol → Bool → Bool
  | .zero, b => !b
  | .one, b => b
  | .star, _ => true

@[simp] theorem matchesBit_zero (b : Bool) : matchesBit .zero b = !b := rfl
@[simp] theorem matchesBit_one (b : Bool) : matchesBit .one b = b := rfl
@[simp] theorem matchesBit_star (b : Bool) : matchesBit .star b = true := rfl

@[simp]
theorem matchesBit_ofBool (a b : Bool) : matchesBit (ofBool a) b = (a == b) := by
  cases a <;> cases b <;> rfl

end Symbol

/-- A minterm (product of distinct-variable literals) on `n` Boolean variables, represented by its
string `s ∈ Σ^n` (Definition 1, `main.tex:444-451`). -/
abbrev Minterm (n : ℕ) : Type := Fin n → Symbol

namespace Minterm

/-- Embed a bit string `x ∈ {0,1}^n` (`Cslib.BitString n`) as a wildcard-free minterm in `Σ^n`. -/
@[expose]
def ofBitString {n : ℕ} (x : Cslib.BitString n) : Minterm n :=
  fun i ↦ Symbol.ofBool (x i)

@[simp]
theorem ofBitString_apply {n : ℕ} (x : Cslib.BitString n) (i : Fin n) :
    ofBitString x i = Symbol.ofBool (x i) := rfl

theorem ofBitString_injective {n : ℕ} : Function.Injective (@ofBitString n) := by
  intro x y h
  funext i
  exact Symbol.ofBool_injective (congrFun h i)

/-- Evaluate a minterm `s ∈ Σ^n` on an input assignment `x : Cslib.BitString n`
(Definition 1, `main.tex:444-451`). -/
@[expose]
def eval {n : ℕ} (s : Minterm n) (x : Cslib.BitString n) : Bool :=
  decide (∀ i : Fin n, (s i).matchesBit (x i) = true)

theorem eval_eq_true_iff {n : ℕ} (s : Minterm n) (x : Cslib.BitString n) :
    s.eval x = true ↔ ∀ i : Fin n, (s i).matchesBit (x i) = true := by
  simp [eval]

@[simp]
theorem eval_ofBitString {n : ℕ} (x y : Cslib.BitString n) :
    (ofBitString x).eval y = decide (x = y) := by
  cases h : decide (x = y)
  · simp only [decide_eq_false_iff_not] at h
    rw [Bool.eq_false_iff]
    intro he
    rw [eval_eq_true_iff] at he
    apply h
    funext i
    have hi := he i
    simp only [ofBitString, Symbol.matchesBit_ofBool, beq_iff_eq] at hi
    exact hi
  · simp only [decide_eq_true_eq] at h
    subst h
    rw [eval_eq_true_iff]
    intro i
    simp [ofBitString]

/-- Translate a minterm `s ∈ Σ^n` into a `Cslib.Logic.PL.Term (Fin n)` (conjunction of
literals), matching Definition 1 (`main.tex:444-451`). -/
@[expose]
def toTerm {n : ℕ} (s : Minterm n) : Cslib.Logic.PL.Term (Fin n) :=
  (List.finRange n).filterMap fun i ↦
    match s i with
    | .zero => some (i, false)
    | .one => some (i, true)
    | .star => none

/-- Exact semantic agreement between `Minterm.eval` and `Cslib.Logic.PL.Term.eval`. -/
theorem eval_toTerm {n : ℕ} (s : Minterm n) (x : Cslib.BitString n) :
    (s.toTerm).eval x = s.eval x := by
  apply Bool.eq_iff_iff.mpr
  rw [Cslib.Logic.PL.Term.eval_eq_true_iff, eval_eq_true_iff]
  constructor
  · intro h i
    cases hsi : s i with
    | zero =>
      have hmem : (i, false) ∈ s.toTerm := by
        unfold toTerm
        rw [List.mem_filterMap]
        exact ⟨i, List.mem_finRange i, by simp [hsi]⟩
      have hx := h (i, false) hmem
      simp only [Symbol.matchesBit_zero, Bool.not_eq_true']
      exact hx
    | one =>
      have hmem : (i, true) ∈ s.toTerm := by
        unfold toTerm
        rw [List.mem_filterMap]
        exact ⟨i, List.mem_finRange i, by simp [hsi]⟩
      have hx := h (i, true) hmem
      exact hx
    | star => rfl
  · intro h l hl
    simp only [toTerm, List.mem_filterMap, List.mem_finRange, true_and] at hl
    obtain ⟨i, hi⟩ := hl
    cases hsi : s i
    · rw [hsi] at hi
      simp only [Option.some.injEq] at hi
      subst hi
      have hmi := h i
      rw [hsi] at hmi
      simpa using hmi
    · rw [hsi] at hi
      simp only [Option.some.injEq] at hi
      subst hi
      have hmi := h i
      rw [hsi] at hmi
      exact hmi
    · rw [hsi] at hi
      simp at hi

/-- The weight of a minterm: the number of wildcards `*` in `s` (Definition 1,
`main.tex:450`). -/
@[expose]
def weight {n : ℕ} (s : Minterm n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ s i = .star).card

/-- The degree of a minterm: the number of literals (non-wildcards) in `s`
(Definition 1, `main.tex:450`). -/
@[expose]
def degree {n : ℕ} (s : Minterm n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ s i ≠ .star).card

theorem degree_pos_of_ne_star {n : ℕ} {s : Minterm n} {i : Fin n} (h : s i ≠ .star) :
    0 < s.degree :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩

theorem weight_eq_card_filter_star {n : ℕ} (s : Minterm n) :
    s.weight = (Finset.univ.filter fun i : Fin n ↦ s i = .star).card := rfl

theorem weight_add_degree {n : ℕ} (s : Minterm n) : s.weight + s.degree = n := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ s i = .star)
      (Finset.univ.filter fun i : Fin n ↦ s i ≠ .star) := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2
    exact h2 h1
  have hunion : (Finset.univ.filter fun i : Fin n ↦ s i = .star) ∪
      (Finset.univ.filter fun i : Fin n ↦ s i ≠ .star) = Finset.univ := by
    ext i
    simp [em]
  unfold weight degree
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

theorem weight_le {n : ℕ} (s : Minterm n) : s.weight ≤ n := by
  have := weight_add_degree s
  omega

theorem weight_eq_zero_iff {n : ℕ} (s : Minterm n) :
    s.weight = 0 ↔ ∀ i : Fin n, s i ≠ .star := by
  simp [weight, Finset.filter_eq_empty_iff]

theorem weight_eq_zero_iff_exists_ofBitString {n : ℕ} (s : Minterm n) :
    s.weight = 0 ↔ ∃ x : Cslib.BitString n, s = ofBitString x := by
  rw [weight_eq_zero_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ decide (s i = .one), ?_⟩
    funext i
    have hi := h i
    cases hsi : s i with
    | zero => simp [ofBitString, hsi]
    | one => simp [ofBitString, hsi]
    | star => exact absurd hsi hi
  · rintro ⟨x, rfl⟩ i
    exact Symbol.ofBool_ne_star (x i)

@[simp]
theorem weight_ofBitString {n : ℕ} (x : Cslib.BitString n) : (ofBitString x).weight = 0 :=
  (weight_eq_zero_iff_exists_ofBitString _).mpr ⟨x, rfl⟩

/-- Number of `1` symbols in a minterm `s` (used for grouping `L_{w,u}`, `main.tex:529`). -/
@[expose]
def onesCount {n : ℕ} (s : Minterm n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ s i = .one).card

theorem onesCount_eq_card_filter_one {n : ℕ} (s : Minterm n) :
    s.onesCount = (Finset.univ.filter fun i : Fin n ↦ s i = .one).card := rfl

/-- Number of `0` symbols in a minterm `s`. -/
@[expose]
def zerosCount {n : ℕ} (s : Minterm n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ s i = .zero).card

theorem zerosCount_add_onesCount_add_weight {n : ℕ} (s : Minterm n) :
    s.zerosCount + s.onesCount + s.weight = n := by
  have hdisj1 : Disjoint (Finset.univ.filter fun i : Fin n ↦ s i = .zero)
      (Finset.univ.filter fun i : Fin n ↦ s i = .one) := by
    rw [Finset.disjoint_filter]
    intro i _ h0 h1
    rw [h0] at h1
    exact Symbol.noConfusion h1
  have hdisj2 : Disjoint ((Finset.univ.filter fun i : Fin n ↦ s i = .zero) ∪
      (Finset.univ.filter fun i : Fin n ↦ s i = .one))
      (Finset.univ.filter fun i : Fin n ↦ s i = .star) := by
    rw [Finset.disjoint_left]
    intro i hi hstar
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi hstar
    rcases hi with h0 | h1 <;> rw [hstar] at * <;> exact Symbol.noConfusion ‹_›
  have hunion : ((Finset.univ.filter fun i : Fin n ↦ s i = .zero) ∪
      (Finset.univ.filter fun i : Fin n ↦ s i = .one)) ∪
      (Finset.univ.filter fun i : Fin n ↦ s i = .star) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases s i <;> simp
  unfold zerosCount onesCount weight
  rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
    hunion, Finset.card_univ, Fintype.card_fin]

/-- Updating a non-wildcard coordinate to `*` increases the weight by `1`. -/
theorem weight_update_star {n : ℕ} (s : Minterm n) {i : Fin n} (hi : s i ≠ .star) :
    weight (Function.update s i .star) = s.weight + 1 := by
  unfold weight
  have heq : (Finset.univ.filter fun j : Fin n ↦ Function.update s i .star j = .star) =
      insert i (Finset.univ.filter fun j : Fin n ↦ s j = .star) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [heq, Finset.card_insert_of_notMem]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hi

/-- Replacing a wildcard coordinate with a non-wildcard symbol decreases the weight by `1`. -/
theorem weight_update_of_star {n : ℕ} (s : Minterm n) {i : Fin n} (hi : s i = .star)
    {a : Symbol} (ha : a ≠ .star) :
    weight (Function.update s i a) + 1 = s.weight := by
  have h1 : Function.update (Function.update s i a) i .star = s := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [Function.update_of_ne hji]
  have h2 := weight_update_star (Function.update s i a) (i := i) (by simp [ha])
  rw [h1] at h2
  exact h2.symm

/-- A canonical bit string satisfying a minterm `s` (assigning `false` to wildcards). -/
@[expose]
def witnessBitString {n : ℕ} (s : Minterm n) : Cslib.BitString n :=
  fun i ↦ match s i with
    | .zero => false
    | .one => true
    | .star => false

theorem eval_witnessBitString {n : ℕ} (s : Minterm n) : s.eval s.witnessBitString = true := by
  rw [eval_eq_true_iff]
  intro i
  cases hsi : s i <;> simp [witnessBitString, hsi]

/-- `u` divides `s` as a product of literals: every literal present in `u` is also present in `s`
(Definition 3, `main.tex:467-469`). -/
@[expose]
def Divides {n : ℕ} (u s : Minterm n) : Prop :=
  ∀ i : Fin n, u i ≠ .star → u i = s i

instance instDecidableDivides {n : ℕ} (u s : Minterm n) : Decidable (Divides u s) :=
  inferInstanceAs (Decidable (∀ i : Fin n, u i ≠ .star → u i = s i))

/-- `u` is a proper divisor of `s`: `u` divides `s` and `u ≠ s` (Definition 3,
`main.tex:467-469`). -/
@[expose]
def ProperDivisor {n : ℕ} (u s : Minterm n) : Prop :=
  Divides u s ∧ u ≠ s

instance instDecidableProperDivisor {n : ℕ} (u s : Minterm n) : Decidable (ProperDivisor u s) :=
  inferInstanceAs (Decidable (Divides u s ∧ u ≠ s))

theorem divides_refl {n : ℕ} (s : Minterm n) : Divides s s :=
  fun _ _ ↦ rfl

theorem divides_trans {n : ℕ} {u v s : Minterm n} (huv : Divides u v) (hvs : Divides v s) :
    Divides u s := fun i hu ↦ by
  have h1 := huv i hu
  rw [h1]
  exact hvs i (h1 ▸ hu)

/-- `u` divides `s` iff every bit string accepted by `s` is also accepted by `u`. -/
theorem divides_iff_eval_imp {n : ℕ} {u s : Minterm n} :
    Divides u s ↔ ∀ x : Cslib.BitString n, s.eval x = true → u.eval x = true := by
  constructor
  · intro h x hs
    rw [eval_eq_true_iff] at hs ⊢
    intro i
    cases hui : u i with
    | star => rfl
    | zero =>
      have hEq := h i (by simp [hui])
      rw [hui] at hEq
      have hsi := hs i
      rw [← hEq] at hsi
      exact hsi
    | one =>
      have hEq := h i (by simp [hui])
      rw [hui] at hEq
      have hsi := hs i
      rw [← hEq] at hsi
      exact hsi
  · intro h i hui
    by_contra hne
    let b : Bool := match s i with
      | .zero => false
      | .one => true
      | .star => match u i with
        | .zero => true
        | .one => false
        | .star => false
    let x : Cslib.BitString n := Function.update s.witnessBitString i b
    have hsx : s.eval x = true := by
      rw [eval_eq_true_iff]
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [x, Function.update_self]
        cases hsi : s j <;> simp [b, hsi]
      · simp only [x, Function.update_of_ne hji]
        exact (eval_eq_true_iff s s.witnessBitString).mp (eval_witnessBitString s) j
    have hux := (eval_eq_true_iff u x).mp (h x hsx) i
    simp only [x, Function.update_self] at hux
    cases hui' : u i <;> cases hsi' : s i <;> simp_all [b]

theorem divides_update_star {n : ℕ} (s : Minterm n) (i : Fin n) :
    Divides (Function.update s i .star) s := by
  intro j hj
  by_cases hji : j = i
  · subst hji; simp at hj
  · simp [Function.update_of_ne hji]

theorem properDivisor_update_star {n : ℕ} (s : Minterm n) {i : Fin n} (hi : s i ≠ .star) :
    ProperDivisor (Function.update s i .star) s := by
  refine ⟨divides_update_star s i, fun h ↦ hi ?_⟩
  have := congrFun h i
  simp at this
  exact this.symm

theorem properDivisor_exists_coord {n : ℕ} {u s : Minterm n} (h : ProperDivisor u s) :
    ∃ i : Fin n, u i = .star ∧ s i ≠ .star := by
  by_contra hall
  push Not at hall
  apply h.2
  funext i
  by_cases hui : u i = .star
  · rw [hui, hall i hui]
  · exact h.1 i hui

theorem divides_of_properDivisor_update_star {n : ℕ} {u s : Minterm n}
    (h : Divides u s) {i : Fin n} (hui : u i = .star) :
    Divides u (Function.update s i .star) := by
  intro j hj
  by_cases hji : j = i
  · subst hji; exact absurd hui hj
  · rw [Function.update_of_ne hji]
    exact h j hj

/-- Two minterms `s` and `t` are compatible at coordinate `i` if `s i = 0`, `t i = 1`, and
`s j = t j` for all `j ≠ i` (Observation 1 and Algorithm 1, `main.tex:479-511`). -/
@[expose]
def CompatibleAt {n : ℕ} (i : Fin n) (s t : Minterm n) : Prop :=
  s i = .zero ∧ t i = .one ∧ ∀ j : Fin n, j ≠ i → s j = t j

instance instDecidableCompatibleAt {n : ℕ} (i : Fin n) (s t : Minterm n) :
    Decidable (CompatibleAt i s t) :=
  inferInstanceAs (Decidable (s i = .zero ∧ t i = .one ∧ ∀ j, j ≠ i → s j = t j))

/-- Two minterms are compatible if they are compatible at some coordinate `i`. -/
@[expose]
def Compatible {n : ℕ} (s t : Minterm n) : Prop :=
  ∃ i : Fin n, CompatibleAt i s t

instance instDecidableCompatible {n : ℕ} (s t : Minterm n) : Decidable (Compatible s t) :=
  inferInstanceAs (Decidable (∃ i, CompatibleAt i s t))

/-- Combine a minterm at coordinate `i` by replacing position `i` with `*`. -/
@[expose]
def combineAt {n : ℕ} (i : Fin n) (s : Minterm n) : Minterm n :=
  Function.update s i .star

@[simp]
theorem combineAt_self {n : ℕ} (i : Fin n) (s : Minterm n) : combineAt i s i = .star :=
  Function.update_self ..

theorem combineAt_of_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) (s : Minterm n) :
    combineAt i s j = s j :=
  Function.update_of_ne h ..

theorem CompatibleAt.update_zero_combineAt {n : ℕ} {i : Fin n} {s t : Minterm n}
    (h : CompatibleAt i s t) : Function.update (combineAt i s) i .zero = s := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [h.1]
  · rw [Function.update_of_ne hj, combineAt_of_ne hj]

theorem CompatibleAt.update_one_combineAt {n : ℕ} {i : Fin n} {s t : Minterm n}
    (h : CompatibleAt i s t) : Function.update (combineAt i s) i .one = t := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [h.2.1]
  · rw [Function.update_of_ne hj, combineAt_of_ne hj, h.2.2 j hj]

theorem CompatibleAt.unique_coord {n : ℕ} {i j : Fin n} {s t : Minterm n}
    (hi : CompatibleAt i s t) (hj : CompatibleAt j s t) : i = j := by
  by_contra hne
  have h1 := hi.2.2 j (Ne.symm hne)
  rw [hj.1, hj.2.1] at h1
  exact Symbol.noConfusion h1

theorem CompatibleAt.combineAt_eq_right {n : ℕ} {i : Fin n} {s t : Minterm n}
    (h : CompatibleAt i s t) : combineAt i s = combineAt i t := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [combineAt]
  · simp [combineAt, Function.update_of_ne hji, h.2.2 j hji]

theorem CompatibleAt.weight_eq {n : ℕ} {i : Fin n} {s t : Minterm n}
    (h : CompatibleAt i s t) : s.weight = t.weight := by
  have h1 := weight_update_star s (i := i) (by rw [h.1]; decide)
  have h2 := weight_update_star t (i := i) (by rw [h.2.1]; decide)
  have h3 : Function.update s i .star = Function.update t i .star := h.combineAt_eq_right
  rw [h3] at h1
  omega

theorem CompatibleAt.weight_combineAt {n : ℕ} {i : Fin n} {s t : Minterm n}
    (h : CompatibleAt i s t) : (combineAt i s).weight = s.weight + 1 :=
  weight_update_star s (by rw [h.1]; decide)

theorem CompatibleAt.onesCount_eq {n : ℕ} {i : Fin n} {s t : Minterm n}
    (h : CompatibleAt i s t) : t.onesCount = s.onesCount + 1 := by
  unfold onesCount
  have heq : (Finset.univ.filter fun j : Fin n ↦ t j = .one) =
      insert i (Finset.univ.filter fun j : Fin n ↦ s j = .one) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hji : j = i
    · subst hji; simp [h.2.1]
    · simp [hji, h.2.2 j hji]
  rw [heq, Finset.card_insert_of_notMem]
  simp [h.1]

/-- **Observation 1** (`main.tex:479-481`): the disjunction (sum) of two compatible minterms
`s` and `t` differing at coordinate `i` is functionally equivalent to `combineAt i s`. -/
theorem eval_combineAt {n : ℕ} {i : Fin n} {s t : Minterm n}
    (h : CompatibleAt i s t) (x : Cslib.BitString n) :
    (s.eval x || t.eval x) = (combineAt i s).eval x := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, eval_eq_true_iff]
  constructor
  · rintro (hs | ht) j
    · by_cases hji : j = i
      · subst hji; simp [combineAt]
      · simp [combineAt, Function.update_of_ne hji, hs j]
    · by_cases hji : j = i
      · subst hji; simp [combineAt]
      · simp [combineAt, Function.update_of_ne hji, h.2.2 j hji, ht j]
  · intro hu
    cases hxi : x i
    · left
      intro j
      by_cases hji : j = i
      · subst hji; simp [h.1, hxi]
      · have hj := hu j
        simp only [combineAt, Function.update_of_ne hji] at hj
        exact hj
    · right
      intro j
      by_cases hji : j = i
      · subst hji; simp [h.2.1, hxi]
      · have hj := hu j
        simp only [combineAt, Function.update_of_ne hji, h.2.2 j hji] at hj
        exact hj

end Minterm

/-! ### Definitions 2 & 3: Implicants and prime implicants -/

/-- A minterm `s` is an *implicant* of a Boolean function `f : {0,1}^n → {0,1}` if
`s(x) = 1` implies `f(x) = 1` for all `x ∈ {0,1}^n` (Definition 2, `main.tex:463-465`). -/
@[expose]
def IsImplicant {n : ℕ} (f : Cslib.BooleanFunction n) (s : Minterm n) : Prop :=
  ∀ x : Cslib.BitString n, s.eval x = true → f x = true

instance instDecidableIsImplicant {n : ℕ} (f : Cslib.BooleanFunction n) (s : Minterm n) :
    Decidable (IsImplicant f s) :=
  inferInstanceAs (Decidable (∀ x, s.eval x = true → f x = true))

/-- An implicant `s` of `f` is *prime* if no proper divisor of `s` is an implicant of `f`
(Definition 3, `main.tex:467-469`). -/
@[expose]
def IsPrimeImplicant {n : ℕ} (f : Cslib.BooleanFunction n) (s : Minterm n) : Prop :=
  IsImplicant f s ∧ ∀ u : Minterm n, Minterm.ProperDivisor u s → ¬IsImplicant f u

instance instDecidableIsPrimeImplicant {n : ℕ} (f : Cslib.BooleanFunction n) (s : Minterm n) :
    Decidable (IsPrimeImplicant f s) :=
  inferInstanceAs
    (Decidable (IsImplicant f s ∧ ∀ u : Minterm n, Minterm.ProperDivisor u s → ¬IsImplicant f u))

/-- An implicant of `f` is *redundant* if it is an implicant that is not prime, i.e., some
proper divisor is an implicant of `f` (Definition 3, `main.tex:467-469`). -/
@[expose]
def IsRedundantImplicant {n : ℕ} (f : Cslib.BooleanFunction n) (s : Minterm n) : Prop :=
  IsImplicant f s ∧ ∃ u : Minterm n, Minterm.ProperDivisor u s ∧ IsImplicant f u

theorem isImplicant_ofBitString_iff {n : ℕ} (f : Cslib.BooleanFunction n)
    (x : Cslib.BitString n) : IsImplicant f (Minterm.ofBitString x) ↔ f x = true := by
  constructor
  · intro h
    exact h x (by simp)
  · intro hfx y hy
    simp only [Minterm.eval_ofBitString, decide_eq_true_eq] at hy
    exact hy ▸ hfx

/-- Implicants are downward-closed under specialization (if `u` divides `s` and `u` is an
implicant, then `s` is an implicant). -/
theorem IsImplicant.of_divides {n : ℕ} {f : Cslib.BooleanFunction n} {u s : Minterm n}
    (hu : IsImplicant f u) (hdiv : Minterm.Divides u s) : IsImplicant f s :=
  fun x hs ↦ hu x (Minterm.divides_iff_eval_imp.mp hdiv x hs)

/-- Combining two compatible implicants yields an implicant (consequence of Observation 1). -/
theorem IsImplicant.combineAt {n : ℕ} {f : Cslib.BooleanFunction n} {i : Fin n}
    {s t : Minterm n} (hcomp : Minterm.CompatibleAt i s t)
    (hs : IsImplicant f s) (ht : IsImplicant f t) :
    IsImplicant f (Minterm.combineAt i s) := by
  intro x hx
  rw [← Minterm.eval_combineAt hcomp x, Bool.or_eq_true] at hx
  rcases hx with h1 | h2
  · exact hs x h1
  · exact ht x h2

/-- Converse of Observation 1 (`main.tex:488`): any implicant `u` with a wildcard at coordinate `i`
splits into two compatible implicants `u[i ↦ 0]` and `u[i ↦ 1]` of weight `u.weight - 1`. -/
theorem isImplicant_iff_update_zero_and_one {n : ℕ} (f : Cslib.BooleanFunction n)
    (u : Minterm n) {i : Fin n} (hi : u i = .star) :
    IsImplicant f u ↔
      IsImplicant f (Function.update u i .zero) ∧ IsImplicant f (Function.update u i .one) := by
  have hcomp : Minterm.CompatibleAt i (Function.update u i .zero) (Function.update u i .one) := by
    refine ⟨by simp, by simp, fun j hj ↦ by simp [Function.update_of_ne hj]⟩
  have hcomb : Minterm.combineAt i (Function.update u i .zero) = u := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [Minterm.combineAt, hi]
    · simp [Minterm.combineAt, Function.update_of_ne hji]
  constructor
  · intro hu
    refine ⟨hu.of_divides ?_, hu.of_divides ?_⟩
    · intro j hj
      by_cases hji : j = i
      · subst hji; exact absurd hi hj
      · simp [Function.update_of_ne hji]
    · intro j hj
      by_cases hji : j = i
      · subst hji; exact absurd hi hj
      · simp [Function.update_of_ne hji]
  · rintro ⟨h0, h1⟩
    rw [← hcomb]
    exact h0.combineAt hcomp h1

/-- Converse of Observation 1 (`main.tex:488`): any implicant with positive weight is the
combination of two compatible implicants of one lower weight. -/
theorem exists_compatibleAt_of_isImplicant_weight_pos {n : ℕ} {f : Cslib.BooleanFunction n}
    {u : Minterm n} (hu : IsImplicant f u) (hw : 0 < u.weight) :
    ∃ (i : Fin n) (s t : Minterm n),
      Minterm.CompatibleAt i s t ∧ Minterm.combineAt i s = u ∧
      IsImplicant f s ∧ IsImplicant f t ∧ s.weight + 1 = u.weight ∧ t.weight + 1 = u.weight := by
  have hne : (Finset.univ.filter fun i : Fin n ↦ u i = .star).Nonempty :=
    Finset.card_pos.mp hw
  obtain ⟨i, hi⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  refine ⟨i, Function.update u i .zero, Function.update u i .one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by simp, by simp, fun j hj ↦ by simp [Function.update_of_ne hj]⟩
  · funext j
    by_cases hji : j = i
    · subst hji; simp [Minterm.combineAt, hi]
    · simp [Minterm.combineAt, Function.update_of_ne hji]
  · exact ((isImplicant_iff_update_zero_and_one f u hi).mp hu).1
  · exact ((isImplicant_iff_update_zero_and_one f u hi).mp hu).2
  · exact Minterm.weight_update_of_star u hi (by decide)
  · exact Minterm.weight_update_of_star u hi (by decide)

/-- Prime-implicant single-step characterization: an implicant `s` is prime iff replacing no
single non-wildcard coordinate of `s` with `*` yields an implicant. -/
theorem isPrimeImplicant_iff_no_single_star_implicant {n : ℕ}
    (f : Cslib.BooleanFunction n) (s : Minterm n) :
    IsPrimeImplicant f s ↔
      IsImplicant f s ∧ ∀ i : Fin n, s i ≠ .star → ¬IsImplicant f (Function.update s i .star) := by
  constructor
  · rintro ⟨hs, hprime⟩
    exact ⟨hs, fun i hi ↦ hprime _ (Minterm.properDivisor_update_star s hi)⟩
  · rintro ⟨hs, hno⟩
    refine ⟨hs, fun u hu himp ↦ ?_⟩
    obtain ⟨i, hui, hsi⟩ := Minterm.properDivisor_exists_coord hu
    exact hno i hsi (himp.of_divides (Minterm.divides_of_properDivisor_update_star hu.1 hui))

/-! ### Examples 1 and 2 from the paper -/

/-- Example 1 (`main.tex:459-461`): for `n = 5`, the minterm `x₁ x₃'` corresponds to the string
`1*0**` (in 0-based `Fin 5`: coordinate 0 is `1`, coordinate 2 is `0`, others `*`). -/
theorem example_minterm_x1_not_x3 :
    let s : Minterm 5 := ![Symbol.one, Symbol.star, Symbol.zero, Symbol.star, Symbol.star]
    ∀ x : Cslib.BitString 5, s.eval x = (x 0 && !x 2) := by
  intro s x
  apply Bool.eq_iff_iff.mpr
  rw [Minterm.eval_eq_true_iff]
  simp [s, Fin.forall_fin_succ]

/-- Example 2 (`main.tex:484-486`): the sum of `0011*` and `0111*` is `0*11*`. -/
theorem example_combine :
    let s : Minterm 5 := ![Symbol.zero, Symbol.zero, Symbol.one, Symbol.one, Symbol.star]
    let t : Minterm 5 := ![Symbol.zero, Symbol.one, Symbol.one, Symbol.one, Symbol.star]
    let u : Minterm 5 := ![Symbol.zero, Symbol.star, Symbol.one, Symbol.one, Symbol.star]
    Minterm.CompatibleAt (1 : Fin 5) s t ∧ Minterm.combineAt (1 : Fin 5) s = u ∧
      ∀ x : Cslib.BitString 5, (s.eval x || t.eval x) = u.eval x := by
  intro s t u
  have hcomp : Minterm.CompatibleAt (1 : Fin 5) s t := by
    refine ⟨rfl, rfl, fun j hj ↦ ?_⟩
    fin_cases j <;> simp_all [s, t]
  have hcomb : Minterm.combineAt (1 : Fin 5) s = u := by
    funext j
    fin_cases j <;> decide
  refine ⟨hcomp, hcomb, fun x ↦ ?_⟩
  rw [Minterm.eval_combineAt hcomp, hcomb]

/-! ### Section 4.1, Definition 4: `Merge` and `Reduce` -/

/-- The Boolean operation `Merge : F₂³ → F₂³` mapping
`(χ₀, χ₁, χ_*) ↦ (χ₀, χ₁, χ_* ∨ (χ₀ ∧ χ₁))` (Definition 4, `main.tex:600-608`). -/
@[expose]
def mergeOp (v : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (v.1, v.2.1, v.2.2 || (v.1 && v.2.1))

/-- The Boolean operation `Reduce : F₂³ → F₂³` mapping
`(χ₀, χ₁, χ_*) ↦ (χ₀ ∧ ¬χ_*, χ₁ ∧ ¬χ_*, χ_*)` (Definition 4, `main.tex:600-608`). -/
@[expose]
def reduceOp (v : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (v.1 && !v.2.2, v.2.1 && !v.2.2, v.2.2)

@[simp]
theorem mergeOp_fst (a b c : Bool) : (mergeOp (a, b, c)).1 = a := rfl

@[simp]
theorem mergeOp_snd_fst (a b c : Bool) : (mergeOp (a, b, c)).2.1 = b := rfl

@[simp]
theorem mergeOp_snd_snd (a b c : Bool) : (mergeOp (a, b, c)).2.2 = (c || (a && b)) := rfl

@[simp]
theorem reduceOp_fst (a b c : Bool) : (reduceOp (a, b, c)).1 = (a && !c) := rfl

@[simp]
theorem reduceOp_snd_fst (a b c : Bool) : (reduceOp (a, b, c)).2.1 = (b && !c) := rfl

@[simp]
theorem reduceOp_snd_snd (a b c : Bool) : (reduceOp (a, b, c)).2.2 = c := rfl

/-! ### Section 4.2, Notation 1: Base-3 encoding `ρ : Σ^n ≃ Fin (3^n)` -/

/-- Base-3 integer encoding `ρ(s) = ∑_{i=0}^{n-1} 3^i · ρ(s_i)` of a minterm `s ∈ Σ^n`
(Notation 1, `main.tex:766-768`). -/
@[expose]
def rhoVal {n : ℕ} (s : Minterm n) : ℕ :=
  ∑ i : Fin n, 3 ^ i.val * (s i).toNat

/-- Sum expansion of `rhoVal`. -/
theorem rhoVal_eq_sum {n : ℕ} (s : Minterm n) :
    rhoVal s = ∑ i : Fin n, 3 ^ i.val * (s i).toNat := rfl

/-- Base-3 value of a wildcard-free bit-string minterm. -/
theorem rhoVal_ofBitString {n : ℕ} (x : Cslib.BitString n) :
    rhoVal (Minterm.ofBitString x) = ∑ i : Fin n, if x i then 3 ^ i.val else 0 := by
  unfold rhoVal
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hxi : x i <;> simp [hxi]

/-- Decode an integer `k < 3^n` back into its base-3 minterm in `Σ^n`. -/
@[expose]
def ofRhoVal (n k : ℕ) : Minterm n :=
  fun i ↦ Symbol.ofFin3 ⟨(k / 3 ^ i.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- If the `i`-th base-3 digit of `k` is `0`, then `ofRhoVal n k i = .zero`. -/
theorem ofRhoVal_eq_zero_of_mod_zero {n k : ℕ} {i : Fin n} (h : (k / 3 ^ i.val) % 3 = 0) :
    ofRhoVal n k i = .zero := by
  simp [ofRhoVal, h]

theorem rhoVal_lt {n : ℕ} (s : Minterm n) : rhoVal s < 3 ^ n := by
  induction n with
  | zero => simp [rhoVal]
  | succ n ih =>
    unfold rhoVal
    rw [Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin n, 3 ^ i.val * (s i.castSucc).toNat < 3 ^ n :=
      ih (fun i ↦ s i.castSucc)
    have hlast : (s (Fin.last n)).toNat ≤ 2 :=
      Nat.le_of_lt_succ (Symbol.toNat_lt_three _)
    have h1 : 3 ^ n * (s (Fin.last n)).toNat ≤ 3 ^ n * 2 :=
      Nat.mul_le_mul_left (3 ^ n) hlast
    have hpow : 3 ^ (n + 1) = 3 ^ n + 3 ^ n * 2 := by ring
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

theorem rhoVal_div_mod {n : ℕ} (s : Minterm n) (i : Fin n) :
    (rhoVal s / 3 ^ i.val) % 3 = (s i).toNat := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    unfold rhoVal
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hprev_lt : ∑ j : Fin n, 3 ^ j.val * (s j.castSucc).toNat < 3 ^ n :=
      rhoVal_lt (fun j ↦ s j.castSucc)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_last]
      rw [Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ n),
        Nat.div_eq_of_lt hprev_lt, zero_add]
      exact Nat.mod_eq_of_lt (Symbol.toNat_lt_three _)
    · simp only [Fin.val_castSucc]
      have hpow : 3 ^ n = 3 ^ j.val * 3 ^ (n - j.val) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt j.isLt)]
      have hpow3 : 3 ∣ 3 ^ (n - j.val) :=
        dvd_pow_self 3 (Nat.sub_ne_zero_of_lt j.isLt)
      rw [hpow, mul_assoc,
        Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ j.val)]
      obtain ⟨q, hq⟩ := hpow3
      rw [hq, mul_assoc, Nat.add_mul_mod_self_left]
      exact ih (fun k ↦ s k.castSucc) j

theorem ofRhoVal_rhoVal {n : ℕ} (s : Minterm n) : ofRhoVal n (rhoVal s) = s := by
  funext i
  unfold ofRhoVal
  have h := rhoVal_div_mod s i
  have hfin : (⟨(rhoVal s / 3 ^ i.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
      (s i).toFin3 := Fin.ext h
  rw [hfin]
  exact Symbol.equivFin3.left_inv (s i)

theorem rhoVal_ofRhoVal {n k : ℕ} (hk : k < 3 ^ n) : rhoVal (ofRhoVal n k) = k := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hk
    subst hk
    simp [rhoVal]
  | succ n ih =>
    unfold rhoVal
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ofRhoVal]
    have hlow : k % 3 ^ n < 3 ^ n := Nat.mod_lt _ (by positivity)
    have hhi : k / 3 ^ n < 3 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [pow_succ'] at hk
      exact hk
    have hterm : ∑ i : Fin n,
        3 ^ i.val * (Symbol.ofFin3 ⟨(k / 3 ^ i.val) % 3, Nat.mod_lt _ (by decide)⟩).toNat =
        rhoVal (ofRhoVal n (k % 3 ^ n)) := by
      unfold rhoVal ofRhoVal
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 3
      have hpow : 3 ^ n = 3 ^ i.val * 3 ^ (n - i.val) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt i.isLt)]
      have hdiv : (k % 3 ^ n) / 3 ^ i.val = (k / 3 ^ i.val) % 3 ^ (n - i.val) := by
        rw [hpow, Nat.mod_mul_right_div_self]
      have hdvd : 3 ∣ 3 ^ (n - i.val) := dvd_pow_self 3 (Nat.sub_ne_zero_of_lt i.isLt)
      apply Fin.ext
      simp only [hdiv, Nat.mod_mod_of_dvd _ hdvd]
    rw [hterm, ih hlow]
    have hsym : (Symbol.ofFin3 ⟨(k / 3 ^ n) % 3, Nat.mod_lt _ (by decide)⟩).toNat = k / 3 ^ n := by
      have : (Symbol.ofFin3 ⟨(k / 3 ^ n) % 3, Nat.mod_lt _ (by decide)⟩).toFin3 =
          ⟨(k / 3 ^ n) % 3, Nat.mod_lt _ (by decide)⟩ :=
        Symbol.equivFin3.right_inv _
      simp only [Symbol.toNat, this]
      exact Nat.mod_eq_of_lt hhi
    rw [hsym, add_comm, Nat.div_add_mod]

/-- The canonical base-3 bijection `ρ : Σ^n ≃ Fin (3^n)` (Notation 1, `main.tex:766-768`). -/
@[expose]
def rho (n : ℕ) : Minterm n ≃ Fin (3 ^ n) where
  toFun s := ⟨rhoVal s, rhoVal_lt s⟩
  invFun k := ofRhoVal n k.val
  left_inv := ofRhoVal_rhoVal
  right_inv k := Fin.ext (rhoVal_ofRhoVal k.isLt)

@[simp]
theorem rho_val {n : ℕ} (s : Minterm n) : (rho n s).val = rhoVal s := rfl

@[simp]
theorem rho_symm_apply {n : ℕ} (k : Fin (3 ^ n)) : (rho n).symm k = ofRhoVal n k.val := rfl

/-- Updating coordinate `i` from `0` to `a` adds `3^i · ρ(a)` to `ρ(s)`. -/
theorem rhoVal_update_of_zero {n : ℕ} (s : Minterm n) {i : Fin n} (hi : s i = .zero)
    (a : Symbol) :
    rhoVal (Function.update s i a) = rhoVal s + 3 ^ i.val * a.toNat := by
  unfold rhoVal
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsum : ∑ j ∈ Finset.univ.erase i, 3 ^ j.val * (Function.update s i a j).toNat =
      ∑ j ∈ Finset.univ.erase i, 3 ^ j.val * (s j).toNat :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsum, Function.update_self, hi, Symbol.toNat_zero, mul_zero, zero_add, add_comm]

/-- Updating coordinate `i` from `0` to `1` adds `3^i` to `ρ(s)`. -/
theorem rhoVal_update_one_of_zero {n : ℕ} (s : Minterm n) {i : Fin n} (hi : s i = .zero) :
    rhoVal (Function.update s i .one) = rhoVal s + 3 ^ i.val := by
  simpa using rhoVal_update_of_zero s hi .one

/-- Updating coordinate `i` from `0` to `*` adds `2 · 3^i` to `ρ(s)`. -/
theorem rhoVal_update_star_of_zero {n : ℕ} (s : Minterm n) {i : Fin n} (hi : s i = .zero) :
    rhoVal (Function.update s i .star) = rhoVal s + 2 * 3 ^ i.val := by
  have h := rhoVal_update_of_zero s hi .star
  simp only [Symbol.toNat_star] at h
  omega

/-- Indicator vector `I_f : Fin (3^n) → Bool` of the support of a Boolean function `f`,
embedded in `Σ^n` via `ofBitString` (with `0` at all strings containing wildcards). -/
@[expose]
def supportIndicator {n : ℕ} (f : Cslib.BooleanFunction n) : Fin (3 ^ n) → Bool :=
  fun k ↦
    let s := (rho n).symm k
    decide (∃ x : Cslib.BitString n, s = Minterm.ofBitString x ∧ f x = true)

theorem supportIndicator_rho {n : ℕ} (f : Cslib.BooleanFunction n) (s : Minterm n) :
    supportIndicator f (rho n s) =
      decide (∃ x : Cslib.BitString n, s = Minterm.ofBitString x ∧ f x = true) := by
  simp [supportIndicator]

theorem supportIndicator_rho_ofBitString {n : ℕ} (f : Cslib.BooleanFunction n)
    (x : Cslib.BitString n) :
    supportIndicator f (rho n (Minterm.ofBitString x)) = f x := by
  simp only [supportIndicator, Equiv.symm_apply_apply]
  cases hfx : f x
  · simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro y hy
    have hxy := Minterm.ofBitString_injective hy
    subst hxy
    simp [hfx]
  · simp only [decide_eq_true_eq]
    exact ⟨x, rfl, hfx⟩

theorem supportIndicator_rho_of_weight_pos {n : ℕ} (f : Cslib.BooleanFunction n)
    {s : Minterm n} (hw : 0 < s.weight) :
    supportIndicator f (rho n s) = false := by
  simp only [supportIndicator, Equiv.symm_apply_apply, decide_eq_false_iff_not,
    not_exists, not_and]
  intro x hx
  have := congrArg Minterm.weight hx
  simp at this
  omega

/-- Indicator vector `O_f : Fin (3^n) → Bool` of the prime implicants of `f`. -/
@[expose]
def primeImplicantIndicator {n : ℕ} (f : Cslib.BooleanFunction n) : Fin (3 ^ n) → Bool :=
  fun k ↦ decide (IsPrimeImplicant f ((rho n).symm k))

@[simp]
theorem primeImplicantIndicator_rho {n : ℕ} (f : Cslib.BooleanFunction n) (s : Minterm n) :
    primeImplicantIndicator f (rho n s) = decide (IsPrimeImplicant f s) := by
  simp [primeImplicantIndicator]

/-- Indicator vector of all implicants of `f`. -/
@[expose]
def implicantIndicator {n : ℕ} (f : Cslib.BooleanFunction n) : Fin (3 ^ n) → Bool :=
  fun k ↦ decide (IsImplicant f ((rho n).symm k))

@[simp]
theorem implicantIndicator_rho {n : ℕ} (f : Cslib.BooleanFunction n) (s : Minterm n) :
    implicantIndicator f (rho n s) = decide (IsImplicant f s) := by
  simp [implicantIndicator]

end Papers.arxiv_2302_10083
