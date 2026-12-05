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

public import Papers.arxiv_2310_08327.StringLogic

/-!
# Axiom Saturation and Preprocessing Soundness

Formalizes the axiom-saturation rules (`\label{sec:axiomatization}`, `main.tex:733-769`) and
length-based preprocessing inferences (`main.tex:857-872`) from Section 3 of `arXiv:2310.08327`.

## Main definitions

* `Papers.arxiv_2310_08327.containsWordRegex`: extended regular expression `Σ* · {w} · Σ*`
  encoding substring containment of a concrete word `w`.
* `Papers.arxiv_2310_08327.lenNonnegAxiom`, `lenConcatAxiom`, `lenEqAxiom`: length axioms
  injected during axiom saturation (`main.tex:741-743`).
* `Papers.arxiv_2310_08327.substrPrefixSuffixSpec`: prefix/suffix/length characterization of
  general `substr(s, i, n)` (`main.tex:766-768`).

## Main results

* `saturate_preserves_satisfies`, `saturate_equisatisfiable`: conjoining entailed axioms or
  replacing predicates by equivalent constraints preserves models and satisfiability.
* `lenNonnegAxiom_valid`, `lenConcatAxiom_valid`, `lenEqAxiom_valid`: soundness of all three
  length axioms (`main.tex:741-743`).
* `not_contains_const_iff_not_mem_regex`, `not_contains_abc_iff`: soundness and equivalence of
  negative-contains saturation `¬contains(s, w) ↔ s ∉ Σ* · w · Σ*` (`main.tex:760-762`).
* `substr_one_eq_at`, `substr_four_one_eq_at`: concrete `substr(s, i, 1) = at(s, i)` rewrite
  (`main.tex:765`).
* `substr_iff_prefix_suffix_spec`: complete prefix/suffix/length equivalence for general
  `substr(s, t_i, t_j)` (`main.tex:766-768`).
* `append_eq_of_length_eq`, `append_eq_of_length_eq_right`, `length_equiv_split_valid`:
  soundness of length-equivalence preprocessing (`xy = zw ∧ len(x) = len(z) → x = z ∧ y = w`,
  `main.tex:864-866`).
* `unsat_of_distinct_head_const`, `unsat_of_self_nonempty_suffix`: early unsatisfiability
  detection rules (`main.tex:867`).
-/

public section

namespace Papers.arxiv_2310_08327

open scoped Computability Language

universe u v w

variable {α : Type u} {Xₛ : Type v} {Xᵢ : Type w}

/-! ### General axiom saturation and equivalence replacement -/

/-- Conjoining any formula `ψ` semantically entailed by `φ` preserves satisfaction for every
valuation (`main.tex:734-740`). -/
theorem saturate_preserves_satisfies [DecidableEq α] {φ ψ : Formula α Xₛ Xᵢ}
    (hent : ∀ ν, φ.Satisfies ν → ψ.Satisfies ν) (ν : Valuation α Xₛ Xᵢ) :
    (Formula.and φ ψ).Satisfies ν ↔ φ.Satisfies ν := by
  simp only [Formula.satisfies_and]
  exact ⟨And.left, fun h ↦ ⟨h, hent ν h⟩⟩

/-- Conjoining a valid theory axiom preserves satisfiability. -/
theorem saturate_valid_equisatisfiable [DecidableEq α] {φ ψ : Formula α Xₛ Xᵢ}
    (hvalid : ψ.Valid) :
    (Formula.and φ ψ).Satisfiable ↔ φ.Satisfiable := by
  rw [Formula.satisfiable_iff, Formula.satisfiable_iff]
  rw [Formula.valid_iff] at hvalid
  simp only [Formula.satisfies_and]
  constructor
  · rintro ⟨ν, hφ, _⟩
    exact ⟨ν, hφ⟩
  · rintro ⟨ν, hφ⟩
    exact ⟨ν, hφ, hvalid ν⟩

/-- Replacing a formula `φ` by an equivalent conjunction `ψ` (as in `main.tex:754-769`)
preserves satisfiability. -/
theorem equiv_formula_equisatisfiable [DecidableEq α] {φ ψ : Formula α Xₛ Xᵢ}
    (heq : ∀ ν, φ.Satisfies ν ↔ ψ.Satisfies ν) :
    φ.Satisfiable ↔ ψ.Satisfiable := by
  rw [Formula.satisfiable_iff, Formula.satisfiable_iff]
  constructor
  · rintro ⟨ν, h⟩
    exact ⟨ν, (heq ν).mp h⟩
  · rintro ⟨ν, h⟩
    exact ⟨ν, (heq ν).mpr h⟩

/-! ### Length axioms (`main.tex:741-743`) -/

/-- Length non-negativity axiom `0 ≤ len(t)` (`main.tex:741`). -/
def lenNonnegAxiom (t : StringTerm α Xₛ Xᵢ) : Formula α Xₛ Xᵢ :=
  .intAtom (.le (.const 0) (.len t))

/-- Length concatenation axiom `len(t₁ · t₂) = len(t₁) + len(t₂)` (`main.tex:741-742`). -/
def lenConcatAxiom (t₁ t₂ : StringTerm α Xₛ Xᵢ) : Formula α Xₛ Xᵢ :=
  Formula.intEq (.len (.concat t₁ t₂)) (.add (.len t₁) (.len t₂))

/-- Word-equation length implication `t₁ = t₂ → len(t₁) = len(t₂)` (`main.tex:743`). -/
def lenEqAxiom (t₁ t₂ : StringTerm α Xₛ Xᵢ) : Formula α Xₛ Xᵢ :=
  Formula.imp (.strAtom (.eq t₁ t₂)) (Formula.intEq (.len t₁) (.len t₂))

/-- Soundness of `len(t) ≥ 0` (`main.tex:741`). -/
theorem lenNonnegAxiom_valid [DecidableEq α] (t : StringTerm α Xₛ Xᵢ) :
    (lenNonnegAxiom t).Valid := by
  rw [Formula.valid_iff]
  intro ν
  simp only [lenNonnegAxiom, Formula.satisfies_intAtom, evalIntAtom_le, evalIntTerm_const,
    evalIntTerm_len]
  exact Int.natCast_nonneg _

/-- Soundness of `len(t₁ · t₂) = len(t₁) + len(t₂)` (`main.tex:741-742`). -/
theorem lenConcatAxiom_valid [DecidableEq α] (t₁ t₂ : StringTerm α Xₛ Xᵢ) :
    (lenConcatAxiom t₁ t₂).Valid := by
  rw [Formula.valid_iff]
  intro ν
  simp only [lenConcatAxiom, Formula.satisfies_intEq, evalIntTerm_len, evalStringTerm_concat,
    evalIntTerm_add, List.length_append, Nat.cast_add]

/-- Soundness of `t₁ = t₂ → len(t₁) = len(t₂)` (`main.tex:743`). -/
theorem lenEqAxiom_valid [DecidableEq α] (t₁ t₂ : StringTerm α Xₛ Xᵢ) :
    (lenEqAxiom t₁ t₂).Valid := by
  rw [Formula.valid_iff]
  intro ν
  simp only [lenEqAxiom, Formula.satisfies_imp, Formula.satisfies_strAtom, evalStringAtom_eq,
    Formula.satisfies_intEq, evalIntTerm_len]
  intro h
  rw [h]

/-! ### String predicate saturation (`main.tex:754-769`) -/

/-- Extended regular expression `Σ* · {w} · Σ*` matching all words containing `w` as a
substring (`main.tex:760-762`). -/
def containsWordRegex (w : List α) : ExtRegex α :=
  .concat (.concat .univ (.ofWord w)) .univ

/-- A word `s` belongs to `(containsWordRegex w).denote` iff `w` is an infix of `s`. -/
theorem mem_containsWordRegex_iff (s w : List α) :
    s ∈ (containsWordRegex w).denote ↔ w <:+: s := by
  simp only [containsWordRegex, ExtRegex.denote_concat, ExtRegex.denote_univ,
    ExtRegex.denote_ofWord]
  constructor
  · rintro ⟨uv, ⟨u, _, w', hw', rfl⟩, v, _, rfl⟩
    change w' = w at hw'
    subst hw'
    exact ⟨u, v, rfl⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨u ++ w, ⟨u, trivial, w, rfl, rfl⟩, v, trivial, rfl⟩

/-- Negative-contains saturation (`main.tex:760-762`): `¬contains(s, w)` is semantically
equivalent to the regular membership constraint `s ∈ (Σ* · {w} · Σ*)ᶜ`. -/
theorem not_contains_const_iff_not_mem_regex [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (s : StringTerm α Xₛ Xᵢ) (w : List α) :
    (Formula.not (.strAtom (.contains s (.const w)))).Satisfies ν ↔
      (Formula.strAtom (.mem s (.compl (containsWordRegex w)))).Satisfies ν := by
  simp only [Formula.satisfies_not, Formula.satisfies_strAtom, evalStringAtom_contains,
    evalStringTerm_const, evalStringAtom_mem, ExtRegex.denote_compl]
  change ¬(w <:+: evalStringTerm ν s) ↔ evalStringTerm ν s ∉ (containsWordRegex w).denote
  rw [mem_containsWordRegex_iff]

/-- Concrete paper example (`main.tex:760-762`): `¬contains(s, "abc")` is equivalent to
`s ∈ (Σ* · "abc" · Σ*)ᶜ`. -/
theorem not_contains_abc_iff (ν : Valuation Char Xₛ Xᵢ) (s : StringTerm Char Xₛ Xᵢ) :
    (Formula.not (.strAtom (.contains s (.const ['a', 'b', 'c'])))).Satisfies ν ↔
      (Formula.strAtom (.mem s (.compl (containsWordRegex ['a', 'b', 'c'])))).Satisfies ν :=
  not_contains_const_iff_not_mem_regex ν s ['a', 'b', 'c']

/-- Concrete length-1 `substr` rewrite (`main.tex:765`): `substr(s, i, 1) = at(s, i)` for every
string term `s` and integer term `i`. -/
theorem substr_one_eq_at [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (s : StringTerm α Xₛ Xᵢ) (i : IntTerm α Xₛ Xᵢ) :
    evalStringTerm ν (.substr s i (.const 1)) = evalStringTerm ν (.atIdx s i) := by
  simp only [evalStringTerm_substr, evalIntTerm_const, evalStringTerm_atIdx,
    strAt_eq_strSubstr_one]

/-- Paper's concrete specialization (`main.tex:765`): `substr(s, 4, 1) = at(s, 4)`. -/
theorem substr_four_one_eq_at [DecidableEq α] (ν : Valuation α Xₛ Xᵢ)
    (s : StringTerm α Xₛ Xᵢ) :
    evalStringTerm ν (.substr s (.const 4) (.const 1)) =
      evalStringTerm ν (.atIdx s (.const 4)) :=
  substr_one_eq_at ν s (.const 4)

/-- Prefix/suffix/length characterization of general `y = substr(s, i, n)` (`main.tex:766-768`):
out of bounds or non-positive length forces `y = []`; in bounds, `s = p ++ y ++ q` where
`len(p) = i`, and `len(y) = n` when `i + n ≤ len(s)` while `q = []` when `len(s) < i + n`. -/
def substrPrefixSuffixSpec (s y : List α) (i n : ℤ) : Prop :=
  (¬(0 ≤ i ∧ 0 < n ∧ i < s.length) → y = []) ∧
    (0 ≤ i ∧ 0 < n ∧ i < s.length →
      ∃ p q : List α,
        s = p ++ y ++ q ∧
        (p.length : ℤ) = i ∧
        (i + n ≤ s.length → (y.length : ℤ) = n) ∧
        (s.length < i + n → q = []))

/-- Exact equivalence between `y = strSubstr s i n` and the prefix/suffix/length formula
`substrPrefixSuffixSpec s y i n` (`main.tex:766-768`). -/
theorem substr_iff_prefix_suffix_spec (s y : List α) (i n : ℤ) :
    y = strSubstr s i n ↔ substrPrefixSuffixSpec s y i n := by
  constructor
  · rintro rfl
    refine ⟨fun hnot ↦ strSubstr_eq_nil_of_not_in_bounds hnot, ?_⟩
    rintro ⟨hi0, hn, hi⟩
    rw [strSubstr_of_in_bounds hi0 hn hi]
    refine ⟨s.take i.toNat, (s.drop i.toNat).drop n.toNat, ?_, ?_, ?_, ?_⟩
    · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    · have hle : i.toNat ≤ s.length := by omega
      rw [List.length_take_of_le hle]
      omega
    · intro hsum
      have hle : n.toNat ≤ (s.drop i.toNat).length := by
        rw [List.length_drop]
        omega
      rw [List.length_take_of_le hle]
      omega
    · intro hgt
      apply List.drop_eq_nil_of_le
      rw [List.length_drop]
      omega
  · rintro ⟨hout, hin⟩
    by_cases hcond : 0 ≤ i ∧ 0 < n ∧ i < s.length
    · rcases hin hcond with ⟨p, q, hs, hp, hle, hgt⟩
      rcases hcond with ⟨hi0, hn, hi⟩
      rw [strSubstr_of_in_bounds hi0 hn hi]
      have hpnat : p.length = i.toNat := by omega
      have hdrop : s.drop i.toNat = y ++ q := by
        rw [hs, List.append_assoc, ← hpnat, List.drop_left]
      rw [hdrop]
      by_cases hsum : i + n ≤ s.length
      · have hynat : y.length = n.toNat := by
          have := hle hsum
          omega
        rw [← hynat, List.take_left]
      · have hq : q = [] := hgt (by omega)
        subst hq
        rw [List.append_nil]
        have hyle : y.length ≤ n.toNat := by
          have hslen : s.length = p.length + y.length := by
            rw [hs, List.append_nil, List.length_append]
          omega
        exact (List.take_of_length_le hyle).symm
    · rw [strSubstr_eq_nil_of_not_in_bounds hcond]
      exact hout hcond

/-! ### Length-equivalence preprocessing & early unsatisfiability (`main.tex:857-872`) -/

/-- Left length-equivalence preprocessing rule (`main.tex:864-866`):
from `x ++ y = z ++ w` and `x.length = z.length`, infer `x = z ∧ y = w`. -/
theorem append_eq_of_length_eq {x y z w : List α}
    (heq : x ++ y = z ++ w) (hlen : x.length = z.length) :
    x = z ∧ y = w :=
  List.append_inj heq hlen

/-- Right length-equivalence preprocessing rule: from `x ++ y = z ++ w` and `y.length = w.length`,
infer `x = z ∧ y = w`. -/
theorem append_eq_of_length_eq_right {x y z w : List α}
    (heq : x ++ y = z ++ w) (hlen : y.length = w.length) :
    x = z ∧ y = w := by
  have htotal : x.length + y.length = z.length + w.length := by
    simpa [List.length_append] using congrArg List.length heq
  have hxlen : x.length = z.length := by omega
  exact List.append_inj heq hxlen

/-- Formula-level soundness of the length-equivalence preprocessing rule (`main.tex:864-866`):
from `x · y = z · w` and `len(x) = len(z)`, both `x = z` and `y = w` follow validly. -/
theorem length_equiv_split_valid [DecidableEq α] (x y z w : StringTerm α Xₛ Xᵢ) :
    (Formula.imp
      (.and (.strAtom (.eq (.concat x y) (.concat z w))) (Formula.intEq (.len x) (.len z)))
      (.and (.strAtom (.eq x z)) (.strAtom (.eq y w)))).Valid := by
  rw [Formula.valid_iff]
  intro ν
  simp only [Formula.satisfies_imp, Formula.satisfies_and, Formula.satisfies_strAtom,
    evalStringAtom_eq, evalStringTerm_concat, Formula.satisfies_intEq, evalIntTerm_len]
  rintro ⟨heq, hlen⟩
  exact append_eq_of_length_eq heq (Int.ofNat.inj hlen)

/-- Early unsatisfiability check (`main.tex:867`): an equation whose two sides start with
distinct concrete characters `a ≠ b` is unsatisfiable. -/
theorem unsat_of_distinct_head_const [DecidableEq α] {a b : α} (hab : a ≠ b)
    (u v : StringTerm α Xₛ Xᵢ) :
    ¬(Formula.strAtom (.eq (.concat (.const [a]) u) (.concat (.const [b]) v))).Satisfiable := by
  rw [Formula.satisfiable_iff]
  rintro ⟨ν, h⟩
  simp only [Formula.satisfies_strAtom, evalStringAtom_eq, evalStringTerm_concat,
    evalStringTerm_const, List.singleton_append, List.cons.injEq] at h
  exact hab h.1

/-- Early unsatisfiability check (`main.tex:867`): an equation `x = x · w` with `w ≠ []`
is unsatisfiable. -/
theorem unsat_of_self_nonempty_suffix [DecidableEq α] (x : StringTerm α Xₛ Xᵢ)
    {w : List α} (hw : w ≠ []) :
    ¬(Formula.strAtom (.eq x (.concat x (.const w)))).Satisfiable := by
  rw [Formula.satisfiable_iff]
  rintro ⟨ν, h⟩
  simp only [Formula.satisfies_strAtom, evalStringAtom_eq, evalStringTerm_concat,
    evalStringTerm_const] at h
  have hlen := congrArg List.length h
  rw [List.length_append] at hlen
  have hw0 : w.length = 0 := by omega
  exact hw (List.eq_nil_of_length_eq_zero hw0)

end Papers.arxiv_2310_08327
