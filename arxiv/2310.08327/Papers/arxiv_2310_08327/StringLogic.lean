module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Fang Chen, David Chocholatý, Vojtěch
   Havlena, Lukáš Holík, Ondřej Lengál, Juraj Síč, "Z3-Noodler: An Automata-based String Solver
   (Technical Report)", arXiv:2310.08327, https://arxiv.org/abs/2310.08327. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Languages.MyhillNerode
public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Computability.Language
public import Mathlib.Computability.RegularExpressions

import Mathlib.Tactic.Linarith

/-!
# Logic of Strings and Extended Regular Expressions

Formalizes Appendix A (`\label{sec:string-logic}`, `main.tex:1314-1346`) and the regular-constraint
foundations of Section 3 (`main.tex:811-822, 845-850`) from `arXiv:2310.08327`,
*"Z3-Noodler: An Automata-based String Solver (Technical Report)"*.

## Main definitions

* `Papers.arxiv_2310_08327.ExtRegex`: extended regular expressions enriched with intersection
  and complement (Appendix A, footnote 1, `main.tex:1336`).
* `Papers.arxiv_2310_08327.strSubstr`, `strAt`, `strIndexOf`, `strReplace`: standard SMT-LIB
  string operations on `List Σ`.
* `Papers.arxiv_2310_08327.StringTerm`, `IntTerm`, `StringAtom`, `IntAtom`, `Formula`: syntax
  of the string-and-LIA fragment of Appendix A (`main.tex:1323-1329`).
* `Papers.arxiv_2310_08327.Valuation`, `Formula.Satisfies`, `Formula.Satisfiable`,
  `Formula.Valid`: SMT-LIB semantics over `List Σ` and `ℤ`.

## Main results

* `extRegex_isRegular`, `extRegex_nfa_exists`, `extRegex_minimal_dfa_exists`: every extended
  regular expression denotes a regular language accepted by a finite-state `Cslib` NFA and has a
  unique finite minimal deterministic automaton.
* `extRegex_eq_iff_nfa_equiv`, `extRegex_eq_iff_symmDiff_empty`,
  `extRegex_eq_iff_universality`: reductions of regular expression (dis)equations to NFA
  equivalence, symmetric-difference emptiness, and universality (`main.tex:845-850`).
* Exact semantic characterizations of `strSubstr`, `strAt`, `strIndexOf`, and `strReplace`.
-/

public section

namespace Papers.arxiv_2310_08327

open Cslib.Automata Cslib.Automata.Acceptor
open scoped Computability Language

universe u v w

/-! ### Extended regular expressions -/

/-- Extended regular expressions over an alphabet `Σ`, enriched with intersection (`inter`) and
complement (`compl`) as in Appendix A (`main.tex:1336`). -/
inductive ExtRegex (α : Type u) : Type u where
  /-- The empty language `∅`. -/
  | zero : ExtRegex α
  /-- The singleton empty-word language `{ε}`. -/
  | epsilon : ExtRegex α
  /-- The singleton single-character language `{[a]}`. -/
  | char (a : α) : ExtRegex α
  /-- Union `R₁ ∪ R₂`. -/
  | union (r₁ r₂ : ExtRegex α) : ExtRegex α
  /-- Concatenation `R₁ · R₂`. -/
  | concat (r₁ r₂ : ExtRegex α) : ExtRegex α
  /-- Kleene star `R*`. -/
  | star (r : ExtRegex α) : ExtRegex α
  /-- Intersection `R₁ ∩ R₂`. -/
  | inter (r₁ r₂ : ExtRegex α) : ExtRegex α
  /-- Complement `Rᶜ` over `Σ*`. -/
  | compl (r : ExtRegex α) : ExtRegex α
  deriving DecidableEq

namespace ExtRegex

variable {α : Type u}

/-- The universal extended regular expression `Σ* = ∅ᶜ`. -/
def univ : ExtRegex α := .compl .zero

/-- Extended regular expression matching a concrete word `w : List Σ`. -/
def ofWord : List α → ExtRegex α
  | [] => .epsilon
  | a :: w => .concat (.char a) (ofWord w)

/-- Embed a standard Mathlib `RegularExpression Σ` into `ExtRegex Σ`. -/
def ofRegularExpression : RegularExpression α → ExtRegex α
  | .zero => .zero
  | .epsilon => .epsilon
  | .char a => .char a
  | .plus r₁ r₂ => .union (ofRegularExpression r₁) (ofRegularExpression r₂)
  | .comp r₁ r₂ => .concat (ofRegularExpression r₁) (ofRegularExpression r₂)
  | .star r => .star (ofRegularExpression r)

/-- Language denotation of an extended regular expression in `Mathlib`'s `Language Σ`. -/
def denote : ExtRegex α → Language α
  | .zero => 0
  | .epsilon => 1
  | .char a => {[a]}
  | .union r₁ r₂ => r₁.denote + r₂.denote
  | .concat r₁ r₂ => r₁.denote * r₂.denote
  | .star r => r.denote∗
  | .inter r₁ r₂ => r₁.denote ⊓ r₂.denote
  | .compl r => r.denoteᶜ

@[simp]
theorem denote_zero : (ExtRegex.zero : ExtRegex α).denote = 0 := by rfl

@[simp]
theorem denote_epsilon : (ExtRegex.epsilon : ExtRegex α).denote = 1 := by rfl

@[simp]
theorem denote_char (a : α) : (ExtRegex.char a).denote = {[a]} := by rfl

@[simp]
theorem denote_union (r₁ r₂ : ExtRegex α) :
    (ExtRegex.union r₁ r₂).denote = r₁.denote + r₂.denote := by rfl

@[simp]
theorem denote_concat (r₁ r₂ : ExtRegex α) :
    (ExtRegex.concat r₁ r₂).denote = r₁.denote * r₂.denote := by rfl

@[simp]
theorem denote_star (r : ExtRegex α) : (ExtRegex.star r).denote = r.denote∗ := by rfl

@[simp]
theorem denote_inter (r₁ r₂ : ExtRegex α) :
    (ExtRegex.inter r₁ r₂).denote = r₁.denote ⊓ r₂.denote := by rfl

@[simp]
theorem denote_compl (r : ExtRegex α) : (ExtRegex.compl r).denote = r.denoteᶜ := by rfl

@[simp]
theorem denote_univ : (ExtRegex.univ : ExtRegex α).denote = ⊤ := by
  simp only [univ, denote_compl, denote_zero]
  ext w
  change w ∉ (∅ : Set (List α)) ↔ True
  simp

@[simp]
theorem denote_ofWord (w : List α) : (ExtRegex.ofWord w).denote = {w} := by
  induction w with
  | nil =>
    simp only [ofWord, denote_epsilon]
    rfl
  | cons a w ih =>
    simp only [ofWord, denote_concat, denote_char, ih]
    ext u
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      change x = [a] at hx
      change y = w at hy
      subst hx hy
      rfl
    · intro hu
      change u = a :: w at hu
      subst hu
      exact ⟨[a], rfl, w, rfl, rfl⟩

/-- Embedding a `RegularExpression` into `ExtRegex` preserves its language denotation. -/
@[simp]
theorem denote_ofRegularExpression (r : RegularExpression α) :
    (ofRegularExpression r).denote = r.matches' := by
  induction r with
  | zero => rfl
  | epsilon => rfl
  | char a => rfl
  | plus r₁ r₂ ih₁ ih₂ => simp [ofRegularExpression, ih₁, ih₂]
  | comp r₁ r₂ ih₁ ih₂ => simp [ofRegularExpression, ih₁, ih₂]
  | star r ih => simp [ofRegularExpression, ih]

end ExtRegex

/-- Every extended regular expression denotes a regular language (`Cslib.Language.IsRegular`). -/
theorem extRegex_isRegular {α : Type} (r : ExtRegex α) : r.denote.IsRegular := by
  induction r with
  | zero => exact Cslib.Language.IsRegular.zero
  | epsilon => exact Cslib.Language.IsRegular.one
  | char a => exact Cslib.Language.IsRegular.char a
  | union _ _ ih₁ ih₂ => exact Cslib.Language.IsRegular.add ih₁ ih₂
  | concat _ _ ih₁ ih₂ => exact Cslib.Language.IsRegular.mul ih₁ ih₂
  | star _ ih => exact Cslib.Language.IsRegular.kstar ih
  | inter _ _ ih₁ ih₂ => exact Cslib.Language.IsRegular.inf ih₁ ih₂
  | compl _ ih => exact Cslib.Language.IsRegular.compl ih

/-- Every extended regular expression is accepted by some finite-state `Cslib` NFA
(`main.tex:812-813`). -/
theorem extRegex_nfa_exists {α : Type} (r : ExtRegex α) :
    ∃ (State : Type) (_ : Finite State) (na : NA.FinAcc State α),
      language na = r.denote :=
  Cslib.Language.IsRegular.iff_nfa.mp (extRegex_isRegular r)

/-- Every extended regular expression admits a unique finite minimal deterministic automaton up to
state bijection (`main.tex:820-822`, using `Cslib`'s Myhill–Nerode minimization). -/
theorem extRegex_minimal_dfa_exists {α : Type} (r : ExtRegex α) :
    Finite (r.denote.NerodeQuotient) ∧
      language r.denote.NerodeCongruenceDA = r.denote ∧
      ∀ (State : Type) [Finite State] (M : DA.FinAcc State α),
        M.IsMinimalAutomaton r.denote →
        ∃! φ : State ≃ r.denote.NerodeQuotient, ∀ x, φ (M.mtr M.start x) = ⟦x⟧ := by
  have hreg := extRegex_isRegular r
  refine ⟨hreg.finite_nerodeQuotient, Language.nerodeCongruenceDA_language_eq r.denote, ?_⟩
  intro State _ M hmin
  exact DA.FinAcc.unique_minimal r.denote hreg hmin

/-- Regular expression equality reduces to language equivalence of corresponding NFAs
(`main.tex:845-850`). -/
theorem extRegex_eq_iff_nfa_equiv {α : Type u} {Q₁ Q₂ : Type*}
    {r₁ r₂ : ExtRegex α} {na₁ : NA.FinAcc Q₁ α} {na₂ : NA.FinAcc Q₂ α}
    (h₁ : language na₁ = r₁.denote) (h₂ : language na₂ = r₂.denote) :
    r₁.denote = r₂.denote ↔ language na₁ = language na₂ := by
  rw [h₁, h₂]

/-- Regular expression equality holds iff the symmetric difference language is empty. -/
theorem extRegex_eq_iff_symmDiff_empty {α : Type u} (r₁ r₂ : ExtRegex α) :
    r₁.denote = r₂.denote ↔
      (r₁.denote ⊓ r₂.denoteᶜ) + (r₂.denote ⊓ r₁.denoteᶜ) = 0 := by
  constructor
  · intro h
    rw [h]
    ext w
    change (w ∈ r₂.denote ∧ w ∉ r₂.denote) ∨ (w ∈ r₂.denote ∧ w ∉ r₂.denote) ↔ False
    tauto
  · intro h
    ext w
    have hw : w ∉ (r₁.denote ⊓ r₂.denoteᶜ) + (r₂.denote ⊓ r₁.denoteᶜ) := by
      rw [h]
      exact Set.notMem_empty w
    change ¬((w ∈ r₁.denote ∧ w ∉ r₂.denote) ∨ (w ∈ r₂.denote ∧ w ∉ r₁.denote)) at hw
    tauto

/-- Regular expression equality reduces to two universality checks
`R₁ᶜ ∪ R₂ = Σ*` and `R₂ᶜ ∪ R₁ = Σ*` (`main.tex:848-850`). -/
theorem extRegex_eq_iff_universality {α : Type u} (r₁ r₂ : ExtRegex α) :
    r₁.denote = r₂.denote ↔
      (r₁.denoteᶜ + r₂.denote = ⊤) ∧ (r₂.denoteᶜ + r₁.denote = ⊤) := by
  constructor
  · intro h
    rw [h]
    constructor <;> (ext w; change (w ∉ r₂.denote ∨ w ∈ r₂.denote) ↔ True; tauto)
  · rintro ⟨h₁, h₂⟩
    ext w
    have hw₁ : w ∈ r₁.denoteᶜ + r₂.denote := by rw [h₁]; trivial
    have hw₂ : w ∈ r₂.denoteᶜ + r₁.denote := by rw [h₂]; trivial
    change w ∉ r₁.denote ∨ w ∈ r₂.denote at hw₁
    change w ∉ r₂.denote ∨ w ∈ r₁.denote at hw₂
    tauto

/-! ### Standard SMT-LIB string operations -/

section StringOps

variable {α : Type u}

/-- Standard SMT-LIB `str.substr s i n`: returns `[]` if `i < 0`, `n ≤ 0`, or `i ≥ s.length`,
and otherwise takes at most `n` characters starting at offset `i`. -/
def strSubstr (s : List α) (i n : ℤ) : List α :=
  if 0 ≤ i ∧ 0 < n ∧ i < s.length then
    (s.drop i.toNat).take n.toNat
  else
    []

/-- Standard SMT-LIB `str.at s i`: the length-1 substring at index `i`, or `[]` out of bounds. -/
def strAt (s : List α) (i : ℤ) : List α :=
  strSubstr s i 1

/-- Auxiliary leftmost-occurrence search for `p` in `s` starting at current offset `k`. -/
private def firstIndexAux [DecidableEq α] (p : List α) : ℕ → List α → Option ℕ
  | k, [] => if p = [] then some k else none
  | k, a :: s =>
    if p <+: (a :: s) then some k else firstIndexAux p (k + 1) s

/-- Standard SMT-LIB `str.indexof s p` (from offset 0): returns the smallest index `k ≥ 0`
where `p` occurs as a prefix of `s.drop k`, or `-1` if `p` does not occur in `s`. -/
def strIndexOf [DecidableEq α] (s p : List α) : ℤ :=
  match firstIndexAux p 0 s with
  | some k => (k : ℤ)
  | none => -1

/-- Standard SMT-LIB `str.replace s p r`: replaces the first (leftmost) occurrence of `p` in `s`
with `r`, or leaves `s` unchanged if `p` does not occur in `s`. -/
def strReplace [DecidableEq α] (s p r : List α) : List α :=
  match firstIndexAux p 0 s with
  | some k => s.take k ++ r ++ s.drop (k + p.length)
  | none => s

/-- `strAt s i` coincides with `strSubstr s i 1`. -/
theorem strAt_eq_strSubstr_one (s : List α) (i : ℤ) :
    strAt s i = strSubstr s i 1 := by rfl

/-- Out-of-bounds or non-positive-length `strSubstr` returns the empty word. -/
theorem strSubstr_eq_nil_of_not_in_bounds {s : List α} {i n : ℤ}
    (h : ¬(0 ≤ i ∧ 0 < n ∧ i < s.length)) : strSubstr s i n = [] := by
  simp [strSubstr, h]

/-- In-bounds `strSubstr` equals `(s.drop i.toNat).take n.toNat`. -/
theorem strSubstr_of_in_bounds {s : List α} {i n : ℤ}
    (hi0 : 0 ≤ i) (hn : 0 < n) (hi : i < s.length) :
    strSubstr s i n = (s.drop i.toNat).take n.toNat := by
  simp [strSubstr, hi0, hn, hi]

/-- Length of `strSubstr s i n` when in bounds. -/
theorem strSubstr_length_of_in_bounds {s : List α} {i n : ℤ}
    (hi0 : 0 ≤ i) (hn : 0 < n) (hi : i < s.length) :
    (strSubstr s i n).length = min n.toNat (s.length - i.toNat) := by
  rw [strSubstr_of_in_bounds hi0 hn hi, List.length_take, List.length_drop]

private theorem firstIndexAux_some_iff [DecidableEq α] (p : List α) :
    ∀ (s : List α) (k m : ℕ),
      firstIndexAux p k s = some m ↔
        k ≤ m ∧ m - k ≤ s.length ∧ p <+: s.drop (m - k) ∧
          ∀ j < m - k, ¬(p <+: s.drop j)
  | [], k, m => by
    simp only [firstIndexAux, List.length_nil]
    constructor
    · intro h
      by_cases hp : p = []
      · simp only [hp, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp [hp]
      · simp [hp] at h
    · rintro ⟨hkm, hmk, hpref, _⟩
      have hsub : m - k = 0 := Nat.le_zero.mp hmk
      have hm : m = k := by omega
      have hp : p = [] := List.prefix_nil.mp (by simpa [hsub] using hpref)
      simp [hp, hm]
  | a :: s, k, m => by
    simp only [firstIndexAux]
    by_cases hhead : p <+: (a :: s)
    · simp only [hhead, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h
        subst h
        simp [hhead]
      · rintro ⟨hkm, _, _, hmin⟩
        by_contra hne
        have hpos : 0 < m - k := by omega
        exact hmin 0 hpos (by simpa using hhead)
    · simp only [hhead, ↓reduceIte]
      rw [firstIndexAux_some_iff p s (k + 1) m]
      constructor
      · rintro ⟨hk1m, hle, hpref, hmin⟩
        have hkm : k ≤ m := by omega
        have hsub : m - k = (m - (k + 1)) + 1 := by omega
        refine ⟨hkm, by simp only [List.length_cons]; omega, ?_, ?_⟩
        · simpa [hsub] using hpref
        · intro j hj
          cases j with
          | zero => simpa using hhead
          | succ j' =>
            have hj' : j' < m - (k + 1) := by omega
            simpa using hmin j' hj'
      · rintro ⟨hkm, hle, hpref, hmin⟩
        have hne : m ≠ k := by
          intro hmk
          subst hmk
          exact hhead (by simpa using hpref)
        have hk1m : k + 1 ≤ m := by omega
        have hsub : m - k = (m - (k + 1)) + 1 := by omega
        refine ⟨hk1m, by simp only [List.length_cons] at hle; omega, ?_, ?_⟩
        · simpa [hsub] using hpref
        · intro j hj
          have hj1 : j + 1 < m - k := by omega
          simpa using hmin (j + 1) hj1

private theorem firstIndexAux_none_iff [DecidableEq α] (p : List α) :
    ∀ (s : List α) (k : ℕ),
      firstIndexAux p k s = none ↔ ¬(p <:+: s)
  | [], k => by
    simp only [firstIndexAux]
    by_cases hp : p = []
    · simp [hp]
    · simp [hp, List.infix_nil]
  | a :: s, k => by
    simp only [firstIndexAux]
    by_cases hhead : p <+: (a :: s)
    · simp only [hhead, ↓reduceIte, reduceCtorEq, false_iff, not_not]
      exact hhead.isInfix
    · simp only [hhead, ↓reduceIte]
      rw [firstIndexAux_none_iff p s (k + 1)]
      constructor
      · intro hnot hinf
        rcases hinf with ⟨u, v, huv⟩
        cases u with
        | nil =>
          exact hhead ⟨v, by simpa using huv⟩
        | cons b u' =>
          have htail : u' ++ p ++ v = s := by
            have := congrArg List.tail huv
            simpa using this
          exact hnot ⟨u', v, htail⟩
      · intro hnot hinf
        rcases hinf with ⟨u, v, huv⟩
        exact hnot ⟨a :: u, v, by simpa [List.cons_append] using huv⟩

/-- `strIndexOf s p = -1` if and only if `p` does not occur as a substring of `s`. -/
theorem strIndexOf_eq_neg_one_iff [DecidableEq α] (s p : List α) :
    strIndexOf s p = -1 ↔ ¬(p <:+: s) := by
  unfold strIndexOf
  cases h : firstIndexAux p 0 s with
  | none =>
    simp [(firstIndexAux_none_iff p s 0).mp h]
  | some k =>
    have hspec := (firstIndexAux_some_iff p s 0 k).mp h
    have hinf : p <:+: s := by
      rcases hspec.2.2.1 with ⟨v, hv⟩
      refine ⟨s.take k, v, ?_⟩
      have hdrop : s.take k ++ s.drop k = s := List.take_append_drop k s
      rw [List.append_assoc, show p ++ v = s.drop k from by simpa using hv, hdrop]
    have hne : (k : ℤ) ≠ -1 := by omega
    simp [hne, hinf]

/-- `strIndexOf s p` equals a nonnegative integer `m` iff `m` is the least index where `p`
appears as a prefix of `s.drop m`. -/
theorem strIndexOf_eq_natCast_iff [DecidableEq α] (s p : List α) (m : ℕ) :
    strIndexOf s p = (m : ℤ) ↔
      m ≤ s.length ∧ p <+: s.drop m ∧ ∀ j < m, ¬(p <+: s.drop j) := by
  unfold strIndexOf
  cases h : firstIndexAux p 0 s with
  | none =>
    have hnot := (firstIndexAux_none_iff p s 0).mp h
    have hne : (-1 : ℤ) ≠ (m : ℤ) := by omega
    simp only [hne, false_iff]
    rintro ⟨_, ⟨v, hv⟩, _⟩
    exact hnot ⟨s.take m, v, by rw [List.append_assoc, hv, List.take_append_drop]⟩
  | some k =>
    have hspec := (firstIndexAux_some_iff p s 0 k).mp h
    simp only [Nat.zero_le, Nat.sub_zero, true_and] at hspec
    constructor
    · intro hkm
      have hkeq : k = m := Int.ofNat.inj hkm
      subst hkeq
      exact hspec
    · rintro ⟨hmle, hpref, hmin⟩
      have hkeq : k = m := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hmin k hlt hspec.2.1
        · exact hspec.2.2 m hgt hpref
      simp [hkeq]

/-- `0 ≤ strIndexOf s p` if and only if `p` occurs in `s` (`p <:+: s`). -/
theorem strIndexOf_nonneg_iff [DecidableEq α] (s p : List α) :
    0 ≤ strIndexOf s p ↔ p <:+: s := by
  unfold strIndexOf
  cases h : firstIndexAux p 0 s with
  | none =>
    have hnot := (firstIndexAux_none_iff p s 0).mp h
    simp [hnot]
  | some k =>
    have hspec := (firstIndexAux_some_iff p s 0 k).mp h
    have hinf : p <:+: s := by
      rcases hspec.2.2.1 with ⟨v, hv⟩
      exact ⟨s.take k, v, by rw [List.append_assoc, show p ++ v = s.drop k from by simpa using hv,
        List.take_append_drop]⟩
    simp [hinf]

/-- If `p` does not occur in `s`, then `strReplace s p r = s`. -/
theorem strReplace_of_not_isInfix [DecidableEq α] {s p r : List α} (h : ¬(p <:+: s)) :
    strReplace s p r = s := by
  unfold strReplace
  rw [(firstIndexAux_none_iff p s 0).mpr h]

/-- If `p` first occurs in `s` at index `k`, then `s = u ++ p ++ v` with `u.length = k` and
`strReplace s p r = u ++ r ++ v`. -/
theorem strReplace_of_first_occ [DecidableEq α] {s p r : List α} {k : ℕ}
    (hk : strIndexOf s p = (k : ℤ)) :
    ∃ u v : List α, u.length = k ∧ s = u ++ p ++ v ∧ strReplace s p r = u ++ r ++ v := by
  have hspec := (strIndexOf_eq_natCast_iff s p k).mp hk
  have haux : firstIndexAux p 0 s = some k :=
    (firstIndexAux_some_iff p s 0 k).mpr ⟨Nat.zero_le k, by simpa using hspec⟩
  rcases hspec.2.1 with ⟨v, hv⟩
  refine ⟨s.take k, v, List.length_take_of_le hspec.1, ?_, ?_⟩
  · rw [List.append_assoc, hv, List.take_append_drop]
  · unfold strReplace
    rw [haux]
    have hdrop : s.drop (k + p.length) = v := by
      rw [← List.drop_drop, ← hv, List.drop_left]
    simp only [hdrop]

end StringOps

/-! ### Syntax and semantics of the Appendix A string logic -/

mutual

/-- String terms (`t_s`) from Appendix A (`main.tex:1327`): variables, string constants,
concatenation, `substr`, `at`, and `replace`. -/
inductive StringTerm (α : Type u) (Xₛ : Type v) (Xᵢ : Type w) : Type (max u v w) where
  /-- String variable `v_s ∈ 𝕏_s`. -/
  | var (v : Xₛ) : StringTerm α Xₛ Xᵢ
  /-- Concrete string literal `w ∈ Σ*`. -/
  | const (w : List α) : StringTerm α Xₛ Xᵢ
  /-- Concatenation `t₁ · t₂`. -/
  | concat (t₁ t₂ : StringTerm α Xₛ Xᵢ) : StringTerm α Xₛ Xᵢ
  /-- Substring extraction `substr(t_s, t_i, t_j)`. -/
  | substr (s : StringTerm α Xₛ Xᵢ) (i n : IntTerm α Xₛ Xᵢ) : StringTerm α Xₛ Xᵢ
  /-- Character extraction `at(t_s, t_i)`. -/
  | atIdx (s : StringTerm α Xₛ Xᵢ) (i : IntTerm α Xₛ Xᵢ) : StringTerm α Xₛ Xᵢ
  /-- First-occurrence replacement `replace(t_s, t_p, t_r)`. -/
  | replace (s p r : StringTerm α Xₛ Xᵢ) : StringTerm α Xₛ Xᵢ

/-- Integer terms (`t_i`) from Appendix A (`main.tex:1328, 1341-1343`): integer variables,
integer constants, addition, multiplication, `len(t_s)`, and `indexof(t_s, t_p)`. -/
inductive IntTerm (α : Type u) (Xₛ : Type v) (Xᵢ : Type w) : Type (max u v w) where
  /-- Integer variable `v_i ∈ 𝕏_i`. -/
  | var (v : Xᵢ) : IntTerm α Xₛ Xᵢ
  /-- Integer constant `k ∈ ℤ`. -/
  | const (k : ℤ) : IntTerm α Xₛ Xᵢ
  /-- Integer addition `t₁ + t₂` (LIA term constructor used in `len(t₁ · t₂) = len(t₁) + len(t₂)`,
  `main.tex:741-742, 1341`). -/
  | add (t₁ t₂ : IntTerm α Xₛ Xᵢ) : IntTerm α Xₛ Xᵢ
  /-- Integer multiplication `t₁ · t₂` (literal grammar production at `main.tex:1328`). -/
  | mul (t₁ t₂ : IntTerm α Xₛ Xᵢ) : IntTerm α Xₛ Xᵢ
  /-- String length `len(t_s)`. -/
  | len (s : StringTerm α Xₛ Xᵢ) : IntTerm α Xₛ Xᵢ
  /-- First-occurrence index `indexof(t_s, t_p)`. -/
  | indexOf (s p : StringTerm α Xₛ Xᵢ) : IntTerm α Xₛ Xᵢ

end

/-- String atomic formulae (`φ_s`) from Appendix A (`main.tex:1325`). -/
inductive StringAtom (α : Type u) (Xₛ : Type v) (Xᵢ : Type w) : Type (max u v w) where
  /-- Word equation `t₁ = t₂`. -/
  | eq (t₁ t₂ : StringTerm α Xₛ Xᵢ) : StringAtom α Xₛ Xᵢ
  /-- Regular membership `t_s ∈ R`. -/
  | mem (t : StringTerm α Xₛ Xᵢ) (r : ExtRegex α) : StringAtom α Xₛ Xᵢ
  /-- Regular language equality `R₁ = R₂`. -/
  | regEq (r₁ r₂ : ExtRegex α) : StringAtom α Xₛ Xᵢ
  /-- Substring predicate `contains(t₁, t₂)`. -/
  | contains (s sub : StringTerm α Xₛ Xᵢ) : StringAtom α Xₛ Xᵢ
  /-- Prefix predicate `prefix(t₁, t₂)` (`t₁` is a prefix of `t₂`). -/
  | prefixOf (pre s : StringTerm α Xₛ Xᵢ) : StringAtom α Xₛ Xᵢ
  /-- Suffix predicate `suffix(t₁, t₂)` (`t₁` is a suffix of `t₂`). -/
  | suffixOf (suf s : StringTerm α Xₛ Xᵢ) : StringAtom α Xₛ Xᵢ

/-- Integer atomic formulae (`φ_i`) from Appendix A (`main.tex:1326`). -/
inductive IntAtom (α : Type u) (Xₛ : Type v) (Xᵢ : Type w) : Type (max u v w) where
  /-- Integer inequality `t₁ ≤ t₂`. -/
  | le (t₁ t₂ : IntTerm α Xₛ Xᵢ) : IntAtom α Xₛ Xᵢ

/-- String-and-integer formulae (`φ`) from Appendix A (`main.tex:1324`). -/
inductive Formula (α : Type u) (Xₛ : Type v) (Xᵢ : Type w) : Type (max u v w) where
  /-- Integer atomic formula `φ_i`. -/
  | intAtom (a : IntAtom α Xₛ Xᵢ) : Formula α Xₛ Xᵢ
  /-- String atomic formula `φ_s`. -/
  | strAtom (a : StringAtom α Xₛ Xᵢ) : Formula α Xₛ Xᵢ
  /-- Conjunction `φ₁ ∧ φ₂`. -/
  | and (φ₁ φ₂ : Formula α Xₛ Xᵢ) : Formula α Xₛ Xᵢ
  /-- Negation `¬φ`. -/
  | not (φ : Formula α Xₛ Xᵢ) : Formula α Xₛ Xᵢ

/-- Derived integer equality `t₁ = t₂` encoded as `t₁ ≤ t₂ ∧ t₂ ≤ t₁`. -/
def Formula.intEq {α : Type u} {Xₛ : Type v} {Xᵢ : Type w}
    (t₁ t₂ : IntTerm α Xₛ Xᵢ) : Formula α Xₛ Xᵢ :=
  .and (.intAtom (.le t₁ t₂)) (.intAtom (.le t₂ t₁))

/-- Derived implication `φ₁ → φ₂` encoded as `¬(φ₁ ∧ ¬φ₂)`. -/
def Formula.imp {α : Type u} {Xₛ : Type v} {Xᵢ : Type w}
    (φ₁ φ₂ : Formula α Xₛ Xᵢ) : Formula α Xₛ Xᵢ :=
  .not (.and φ₁ (.not φ₂))

/-- Variable assignment mapping string variables `Xₛ` to `List Σ` and integer variables `Xᵢ`
to `ℤ` (`main.tex:1319-1320`). -/
@[ext]
structure Valuation (α : Type u) (Xₛ : Type v) (Xᵢ : Type w) where
  /-- Interpretation of string variables over `Σ*`. -/
  strVal : Xₛ → List α
  /-- Interpretation of integer variables over `ℤ`. -/
  intVal : Xᵢ → ℤ

section Eval

variable {α : Type u} {Xₛ : Type v} {Xᵢ : Type w}

mutual

/-- Evaluate a `StringTerm` under a valuation `ν`. -/
def evalStringTerm [DecidableEq α] (ν : Valuation α Xₛ Xᵢ) :
    StringTerm α Xₛ Xᵢ → List α
  | .var v => ν.strVal v
  | .const w => w
  | .concat t₁ t₂ => evalStringTerm ν t₁ ++ evalStringTerm ν t₂
  | .substr s i n =>
      strSubstr (evalStringTerm ν s) (evalIntTermAux ν i).down (evalIntTermAux ν n).down
  | .atIdx s i => strAt (evalStringTerm ν s) (evalIntTermAux ν i).down
  | .replace s p r =>
      strReplace (evalStringTerm ν s) (evalStringTerm ν p) (evalStringTerm ν r)

private def evalIntTermAux [DecidableEq α] (ν : Valuation α Xₛ Xᵢ) :
    IntTerm α Xₛ Xᵢ → ULift.{u} ℤ
  | .var v => ULift.up (ν.intVal v)
  | .const k => ULift.up k
  | .add t₁ t₂ => ULift.up ((evalIntTermAux ν t₁).down + (evalIntTermAux ν t₂).down)
  | .mul t₁ t₂ => ULift.up ((evalIntTermAux ν t₁).down * (evalIntTermAux ν t₂).down)
  | .len s => ULift.up ((evalStringTerm ν s).length : ℤ)
  | .indexOf s p => ULift.up (strIndexOf (evalStringTerm ν s) (evalStringTerm ν p))

end

/-- Evaluate an `IntTerm` under a valuation `ν`. -/
def evalIntTerm [DecidableEq α] (ν : Valuation α Xₛ Xᵢ) (t : IntTerm α Xₛ Xᵢ) : ℤ :=
  (evalIntTermAux ν t).down

@[simp]
theorem evalStringTerm_var [DecidableEq α] (ν : Valuation α Xₛ Xᵢ) (v : Xₛ) :
    evalStringTerm ν (.var v) = ν.strVal v := by rfl

@[simp]
theorem evalStringTerm_const [DecidableEq α] (ν : Valuation α Xₛ Xᵢ) (w : List α) :
    evalStringTerm ν (.const w) = w := by rfl

@[simp]
theorem evalStringTerm_concat [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (t₁ t₂ : StringTerm α Xₛ Xᵢ) :
    evalStringTerm ν (.concat t₁ t₂) = evalStringTerm ν t₁ ++ evalStringTerm ν t₂ := by rfl

@[simp]
theorem evalStringTerm_substr [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (s : StringTerm α Xₛ Xᵢ) (i n : IntTerm α Xₛ Xᵢ) :
    evalStringTerm ν (.substr s i n) =
      strSubstr (evalStringTerm ν s) (evalIntTerm ν i) (evalIntTerm ν n) := by rfl

@[simp]
theorem evalStringTerm_atIdx [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (s : StringTerm α Xₛ Xᵢ) (i : IntTerm α Xₛ Xᵢ) :
    evalStringTerm ν (.atIdx s i) = strAt (evalStringTerm ν s) (evalIntTerm ν i) := by rfl

@[simp]
theorem evalStringTerm_replace [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (s p r : StringTerm α Xₛ Xᵢ) :
    evalStringTerm ν (.replace s p r) =
      strReplace (evalStringTerm ν s) (evalStringTerm ν p) (evalStringTerm ν r) := by rfl

@[simp]
theorem evalIntTerm_var [DecidableEq α] (ν : Valuation α Xₛ Xᵢ) (v : Xᵢ) :
    evalIntTerm ν (.var v) = ν.intVal v := by rfl

@[simp]
theorem evalIntTerm_const [DecidableEq α] (ν : Valuation α Xₛ Xᵢ) (k : ℤ) :
    evalIntTerm ν (.const k) = k := by rfl

@[simp]
theorem evalIntTerm_add [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (t₁ t₂ : IntTerm α Xₛ Xᵢ) :
    evalIntTerm ν (.add t₁ t₂) = evalIntTerm ν t₁ + evalIntTerm ν t₂ := by rfl

@[simp]
theorem evalIntTerm_mul [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (t₁ t₂ : IntTerm α Xₛ Xᵢ) :
    evalIntTerm ν (.mul t₁ t₂) = evalIntTerm ν t₁ * evalIntTerm ν t₂ := by rfl

@[simp]
theorem evalIntTerm_len [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (s : StringTerm α Xₛ Xᵢ) :
    evalIntTerm ν (.len s) = ((evalStringTerm ν s).length : ℤ) := by rfl

@[simp]
theorem evalIntTerm_indexOf [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (s p : StringTerm α Xₛ Xᵢ) :
    evalIntTerm ν (.indexOf s p) =
      strIndexOf (evalStringTerm ν s) (evalStringTerm ν p) := by rfl

/-- Evaluate a `StringAtom` under `ν`. -/
def evalStringAtom [DecidableEq α] (ν : Valuation α Xₛ Xᵢ) : StringAtom α Xₛ Xᵢ → Prop
  | .eq t₁ t₂ => evalStringTerm ν t₁ = evalStringTerm ν t₂
  | .mem t r => evalStringTerm ν t ∈ r.denote
  | .regEq r₁ r₂ => r₁.denote = r₂.denote
  | .contains s sub => evalStringTerm ν sub <:+: evalStringTerm ν s
  | .prefixOf pre s => evalStringTerm ν pre <+: evalStringTerm ν s
  | .suffixOf suf s => evalStringTerm ν suf <:+ evalStringTerm ν s

/-- Evaluate an `IntAtom` under `ν`. -/
def evalIntAtom [DecidableEq α] (ν : Valuation α Xₛ Xᵢ) : IntAtom α Xₛ Xᵢ → Prop
  | .le t₁ t₂ => evalIntTerm ν t₁ ≤ evalIntTerm ν t₂

/-- Satisfaction relation `ν ⊨ φ` for string-and-integer formulae. -/
def Formula.Satisfies [DecidableEq α] (ν : Valuation α Xₛ Xᵢ) : Formula α Xₛ Xᵢ → Prop
  | .intAtom a => evalIntAtom ν a
  | .strAtom a => evalStringAtom ν a
  | .and φ₁ φ₂ => φ₁.Satisfies ν ∧ φ₂.Satisfies ν
  | .not φ => ¬φ.Satisfies ν

/-- Satisfiability of a formula: existence of a valuation `ν` with `ν ⊨ φ`. -/
def Formula.Satisfiable [DecidableEq α] (φ : Formula α Xₛ Xᵢ) : Prop :=
  ∃ ν : Valuation α Xₛ Xᵢ, φ.Satisfies ν

/-- Validity of a formula: every valuation `ν` satisfies `φ`. -/
def Formula.Valid [DecidableEq α] (φ : Formula α Xₛ Xᵢ) : Prop :=
  ∀ ν : Valuation α Xₛ Xᵢ, φ.Satisfies ν

@[simp]
theorem evalStringAtom_eq [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (t₁ t₂ : StringTerm α Xₛ Xᵢ) :
    evalStringAtom ν (.eq t₁ t₂) ↔ evalStringTerm ν t₁ = evalStringTerm ν t₂ := by rfl

@[simp]
theorem evalStringAtom_mem [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (t : StringTerm α Xₛ Xᵢ) (r : ExtRegex α) :
    evalStringAtom ν (.mem t r) ↔ evalStringTerm ν t ∈ r.denote := by rfl

@[simp]
theorem evalStringAtom_regEq [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (r₁ r₂ : ExtRegex α) :
    evalStringAtom ν (.regEq r₁ r₂) ↔ r₁.denote = r₂.denote := by rfl

@[simp]
theorem evalStringAtom_contains [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (s sub : StringTerm α Xₛ Xᵢ) :
    evalStringAtom ν (.contains s sub) ↔ evalStringTerm ν sub <:+: evalStringTerm ν s := by
  rfl

@[simp]
theorem evalStringAtom_prefixOf [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (pre s : StringTerm α Xₛ Xᵢ) :
    evalStringAtom ν (.prefixOf pre s) ↔ evalStringTerm ν pre <+: evalStringTerm ν s := by
  rfl

@[simp]
theorem evalStringAtom_suffixOf [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (suf s : StringTerm α Xₛ Xᵢ) :
    evalStringAtom ν (.suffixOf suf s) ↔ evalStringTerm ν suf <:+ evalStringTerm ν s := by
  rfl

@[simp]
theorem evalIntAtom_le [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (t₁ t₂ : IntTerm α Xₛ Xᵢ) :
    evalIntAtom ν (.le t₁ t₂) ↔ evalIntTerm ν t₁ ≤ evalIntTerm ν t₂ := by rfl

@[simp]
theorem Formula.satisfies_intAtom [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (a : IntAtom α Xₛ Xᵢ) :
    (Formula.intAtom a).Satisfies ν ↔ evalIntAtom ν a := by rfl

@[simp]
theorem Formula.satisfies_strAtom [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (a : StringAtom α Xₛ Xᵢ) :
    (Formula.strAtom a).Satisfies ν ↔ evalStringAtom ν a := by rfl

@[simp]
theorem Formula.satisfies_and [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (φ₁ φ₂ : Formula α Xₛ Xᵢ) :
    (Formula.and φ₁ φ₂).Satisfies ν ↔ φ₁.Satisfies ν ∧ φ₂.Satisfies ν := by rfl

@[simp]
theorem Formula.satisfies_not [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (φ : Formula α Xₛ Xᵢ) :
    (Formula.not φ).Satisfies ν ↔ ¬φ.Satisfies ν := by rfl

/-- Characterization of `Formula.Satisfiable`. -/
theorem Formula.satisfiable_iff [DecidableEq α] (φ : Formula α Xₛ Xᵢ) :
    φ.Satisfiable ↔ ∃ ν : Valuation α Xₛ Xᵢ, φ.Satisfies ν := by rfl

/-- Characterization of `Formula.Valid`. -/
theorem Formula.valid_iff [DecidableEq α] (φ : Formula α Xₛ Xᵢ) :
    φ.Valid ↔ ∀ ν : Valuation α Xₛ Xᵢ, φ.Satisfies ν := by rfl

/-- Characterization of derived integer equality `Formula.intEq`. -/
theorem Formula.satisfies_intEq [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (t₁ t₂ : IntTerm α Xₛ Xᵢ) :
    (Formula.intEq t₁ t₂).Satisfies ν ↔ evalIntTerm ν t₁ = evalIntTerm ν t₂ := by
  simp only [Formula.intEq, satisfies_and, satisfies_intAtom, evalIntAtom_le]
  exact le_antisymm_iff.symm

/-- Characterization of derived implication `Formula.imp`. -/
theorem Formula.satisfies_imp [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (φ₁ φ₂ : Formula α Xₛ Xᵢ) :
    (Formula.imp φ₁ φ₂).Satisfies ν ↔ (φ₁.Satisfies ν → φ₂.Satisfies ν) := by
  simp only [Formula.imp, satisfies_not, satisfies_and]
  tauto

end Eval

end Papers.arxiv_2310_08327
