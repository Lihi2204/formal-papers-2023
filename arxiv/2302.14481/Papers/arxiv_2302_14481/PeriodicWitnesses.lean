module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Jana Lepšová,
   "Dumont-Thomas complement numeration systems for $\mathbb{Z}$", arXiv:2302.14481,
   https://arxiv.org/abs/2302.14481, DOI: https://doi.org/10.5281/zenodo.14340125. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14481.ExampleCheckers
public import PaperLib.Combinatorics.Words.TribonacciWord
public import PaperLib.Computability.AutomaticSequence.ThueMorse

import Mathlib.Tactic.FinCases

/-!
# Concrete Substitutions, Two-Sided Periodic Points, and Joint Non-Vacuity Witnesses

Formalization of the concrete substitutions and two-sided periodic points studied in Sections 1,
3.1, 4, 5, 7, and 9 of Labbé–Lepšová (`arXiv:2302.14481`), together with a joint non-vacuity
witness across the main theorems:

* Six substitutions: `thueMorseWordMorphism` (`ψ_TM`), `twoUniformMorphism` (`ψ_2`),
  `WordMorphism.fibonacci` (`φ`), `List.tribMorphism` (`ψ_T`), `introMorphism` (`μ`), and
  `nonPrimMorphism` (`ρ`, proved non-primitive via `not_isPrimitive_nonPrimMorphism`).
* Seven two-sided periodic points: `alphaTM` (`ψ_TM`, seed `a|a`, period `2`), `betaTwoUnif`
  (`ψ_2`, seed `b|a`, period `1`), `gammaFib` and `deltaFib` (`φ`, seeds `b|a` and `a|a`,
  period `2`, proved distinct via `gammaFib_ne_deltaFib`), `tauTrib` (`ψ_T`, seed `c|a`,
  period `3`), `chiIntro` (`μ`, seed `c|a`, period `1`), and `xiNonPrim` (`ρ`, seed `b|a`,
  period `1`), with `IsTwoSidedPeriod`, exact minimal `twoSidedPeriod`, and `IsGrowingSeed`.
* Joint non-vacuity witness `nonvacuity_all_sections` exercising `PeriodicDT`, `ComplementRep`,
  `AutomaticAndZd`, and `TotalOrder` simultaneously on concrete periodic points.

## Main declarations

* `thueMorseWordMorphism`, `twoUniformMorphism`, `introMorphism`, `nonPrimMorphism`,
  `not_isPrimitive_nonPrimMorphism`, `isGrowingLetter_fibonacci_true`.
* `alphaTM`, `betaTwoUnif`, `gammaFib`, `deltaFib`, `gammaFib_ne_deltaFib`, `tauTrib`,
  `chiIntro`, `xiNonPrim`, and their `*_spec`, `isTwoSidedPeriod_*`, `twoSidedPeriod_*`,
  `isGrowingSeed_*` theorems.
* `nonvacuity_all_sections`.

## Source correspondence

Corresponds to `main.tex`:
* Introduction (`fig:intro-graph`, L215–317) & Section 5 (`sec:examples`, L1440–1509):
  `thueMorseWordMorphism`, `twoUniformMorphism`, `introMorphism`, `nonPrimMorphism`, `alphaTM`,
  `betaTwoUnif`, `gammaFib`, `deltaFib`, `tauTrib`, `chiIntro`, `xiNonPrim`.
* Joint non-vacuity across `PeriodicDT`, `ComplementRep`, `AutomaticAndZd`, `TotalOrder`:
  `nonvacuity_all_sections`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_14481

open AutomaticSequence WordMorphism

section SubstitutionsAndWitnesses

/-- Thue–Morse word morphism `ψ_TM : false ↦ [false, true], true ↦ [true, false]` viewed as a
`WordMorphism Bool` via `TauCeti.thueMorseMorphism`. -/
def thueMorseWordMorphism : WordMorphism Bool :=
  WordMorphism.ofUniformMorphism TauCeti.thueMorseMorphism

/-- Definitional expansion of `thueMorseWordMorphism`. -/
theorem thueMorseWordMorphism_def :
    thueMorseWordMorphism = WordMorphism.ofUniformMorphism TauCeti.thueMorseMorphism := by
  rw [thueMorseWordMorphism]

/-- Explicit letter images of `thueMorseWordMorphism`. -/
theorem thueMorseWordMorphism_mapLetter (b : Bool) :
    thueMorseWordMorphism.mapLetter b = [b, !b] := by
  rw [thueMorseWordMorphism_def, WordMorphism.ofUniformMorphism_mapLetter,
    TauCeti.UniformMorphism.wordBlock_def]
  simp [List.finRange_succ, TauCeti.thueMorseMorphism_block]

/-- `thueMorseWordMorphism` is `2`-uniform. -/
theorem isUniform_thueMorseWordMorphism : thueMorseWordMorphism.IsUniform 2 :=
  isUniform_ofUniformMorphism TauCeti.thueMorseMorphism

/-- `thueMorseWordMorphism` is a substitution. -/
theorem isSubstitution_thueMorseWordMorphism : thueMorseWordMorphism.IsSubstitution :=
  isUniform_thueMorseWordMorphism.isSubstitution le_rfl

/-- Exact maximum image length `thueMorseWordMorphism.maxImageLen = 2`. -/
theorem maxImageLen_thueMorseWordMorphism : thueMorseWordMorphism.maxImageLen = 2 := by
  rw [maxImageLen_eq_of_mapLetter thueMorseWordMorphism_mapLetter]
  decide

/-- Positive `maxImageLen` instance for `thueMorseWordMorphism`. -/
scoped instance instNeZeroMaxImageLenThueMorse :
    NeZero thueMorseWordMorphism.maxImageLen :=
  ⟨by rw [maxImageLen_thueMorseWordMorphism]; decide⟩

/-- The `2`-uniform morphism `ψ_2` on `Fin 3`: `0 ↦ [0, 1]`, `1 ↦ [2, 1]`, `2 ↦ [0, 2]`. -/
def twoUniformMorphism : WordMorphism (Fin 3) :=
  ⟨fun a ↦ match a.1 with | 0 => [0, 1] | 1 => [2, 1] | _ => [0, 2]⟩

/-- Definitional expansion of `twoUniformMorphism`. -/
theorem twoUniformMorphism_def :
    twoUniformMorphism =
      ⟨fun a ↦ match a.1 with | 0 => [0, 1] | 1 => [2, 1] | _ => [0, 2]⟩ := by
  rw [twoUniformMorphism]; rfl

/-- Explicit letter images of `twoUniformMorphism`. -/
theorem twoUniformMorphism_mapLetter (a : Fin 3) :
    twoUniformMorphism.mapLetter a =
      match a.1 with | 0 => [0, 1] | 1 => [2, 1] | _ => [0, 2] := by
  rw [twoUniformMorphism_def]

/-- `twoUniformMorphism` is `2`-uniform. -/
theorem isUniform_twoUniformMorphism : twoUniformMorphism.IsUniform 2 := by
  rw [isUniform_iff]
  intro a
  rw [twoUniformMorphism_mapLetter]
  fin_cases a <;> rfl

/-- `twoUniformMorphism` is a substitution. -/
theorem isSubstitution_twoUniformMorphism : twoUniformMorphism.IsSubstitution :=
  isUniform_twoUniformMorphism.isSubstitution le_rfl

/-- Exact maximum image length `twoUniformMorphism.maxImageLen = 2`. -/
theorem maxImageLen_twoUniformMorphism : twoUniformMorphism.maxImageLen = 2 := by
  rw [maxImageLen_eq_of_mapLetter twoUniformMorphism_mapLetter]
  decide

/-- Positive `maxImageLen` instance for `twoUniformMorphism`. -/
scoped instance instNeZeroMaxImageLenTwoUnif :
    NeZero twoUniformMorphism.maxImageLen :=
  ⟨by rw [maxImageLen_twoUniformMorphism]; decide⟩

/-- Exact maximum image length `WordMorphism.fibonacci.maxImageLen = 2`. -/
theorem maxImageLen_fibonacci : WordMorphism.fibonacci.maxImageLen = 2 := by
  rw [maxImageLen_eq_of_mapLetter WordMorphism.fibonacci_mapLetter]
  decide

/-- Positive `maxImageLen` instance for `WordMorphism.fibonacci`. -/
scoped instance instNeZeroMaxImageLenFib :
    NeZero WordMorphism.fibonacci.maxImageLen :=
  ⟨by rw [maxImageLen_fibonacci]; decide⟩

/-- The letter `true` is growing under `WordMorphism.fibonacci`. -/
theorem isGrowingLetter_fibonacci_true : WordMorphism.fibonacci.IsGrowingLetter true := by
  refine isGrowingLetter_of_two_le_length_pow (m := 2) (fun b ↦ ?_) true
  cases b <;> decide

/-- Pattern-matching letter-image formula for `List.tribMorphism`. -/
theorem tribMorphism_mapLetter_aux (a : Fin 3) :
    List.tribMorphism.mapLetter a =
      match a.1 with | 0 => [0, 1] | 1 => [0, 2] | _ => [0] := by
  fin_cases a <;> simp

/-- Exact maximum image length `List.tribMorphism.maxImageLen = 2`. -/
theorem maxImageLen_tribMorphism : List.tribMorphism.maxImageLen = 2 := by
  rw [maxImageLen_eq_of_mapLetter tribMorphism_mapLetter_aux]
  decide

/-- Positive `maxImageLen` instance for `List.tribMorphism`. -/
scoped instance instNeZeroMaxImageLenTrib :
    NeZero List.tribMorphism.maxImageLen :=
  ⟨by rw [maxImageLen_tribMorphism]; decide⟩

/-- `0` is growing under `List.tribMorphism`. -/
theorem isGrowingLetter_tribMorphism_zero : List.tribMorphism.IsGrowingLetter 0 :=
  isGrowingLetter_iff.mpr List.isProlongable_tribMorphism.2

/-- `2` is growing under `List.tribMorphism`. -/
theorem isGrowingLetter_tribMorphism_two : List.tribMorphism.IsGrowingLetter 2 := by
  refine isGrowingLetter_of_two_le_length_pow (m := 3) (fun a ↦ ?_) 2
  fin_cases a <;> decide

/-- `List.tribMorphism` is a substitution. -/
theorem isSubstitution_tribMorphism : List.tribMorphism.IsSubstitution :=
  isSubstitution_iff.mpr
    ⟨isNonErasing_iff.mpr fun a ↦ by fin_cases a <;> simp, 0, isGrowingLetter_tribMorphism_zero⟩

/-- The introduction morphism `μ` on `Fin 3`: `0 ↦ [0, 1, 2]`, `1 ↦ [2]`, `2 ↦ [0, 2]`. -/
def introMorphism : WordMorphism (Fin 3) :=
  ⟨fun a ↦ match a.1 with | 0 => [0, 1, 2] | 1 => [2] | _ => [0, 2]⟩

/-- Definitional expansion of `introMorphism`. -/
theorem introMorphism_def :
    introMorphism =
      ⟨fun a ↦ match a.1 with | 0 => [0, 1, 2] | 1 => [2] | _ => [0, 2]⟩ := by
  rw [introMorphism]; rfl

/-- Explicit letter images of `introMorphism`. -/
theorem introMorphism_mapLetter (a : Fin 3) :
    introMorphism.mapLetter a =
      match a.1 with | 0 => [0, 1, 2] | 1 => [2] | _ => [0, 2] := by
  rw [introMorphism_def]

/-- Exact maximum image length `introMorphism.maxImageLen = 3`. -/
theorem maxImageLen_introMorphism : introMorphism.maxImageLen = 3 := by
  rw [maxImageLen_eq_of_mapLetter introMorphism_mapLetter]
  decide

/-- Positive `maxImageLen` instance for `introMorphism`. -/
scoped instance instNeZeroMaxImageLenIntro :
    NeZero introMorphism.maxImageLen :=
  ⟨by rw [maxImageLen_introMorphism]; decide⟩

/-- Every letter of `introMorphism` is growing. -/
theorem isGrowingLetter_introMorphism (a : Fin 3) : introMorphism.IsGrowingLetter a := by
  refine isGrowingLetter_of_two_le_length_pow (m := 2) (fun c ↦ ?_) a
  simp only [WordMorphism.pow_succ, comp_mapLetter, WordMorphism.pow_zero_mapLetter,
    expand_cons, expand_nil, List.append_nil, introMorphism_mapLetter]
  fin_cases c <;> decide

/-- `introMorphism` is a substitution. -/
theorem isSubstitution_introMorphism : introMorphism.IsSubstitution :=
  isSubstitution_iff.mpr
    ⟨isNonErasing_iff.mpr fun a ↦ by rw [introMorphism_mapLetter]; fin_cases a <;> simp,
      0, isGrowingLetter_introMorphism 0⟩

/-- The non-primitive morphism `ρ` on `Fin 3`: `0 ↦ [0, 2]`, `1 ↦ [2, 1]`, `2 ↦ [2]`. -/
def nonPrimMorphism : WordMorphism (Fin 3) :=
  ⟨fun a ↦ match a.1 with | 0 => [0, 2] | 1 => [2, 1] | _ => [2]⟩

/-- Definitional expansion of `nonPrimMorphism`. -/
theorem nonPrimMorphism_def :
    nonPrimMorphism =
      ⟨fun a ↦ match a.1 with | 0 => [0, 2] | 1 => [2, 1] | _ => [2]⟩ := by
  rw [nonPrimMorphism]; rfl

/-- Explicit letter images of `nonPrimMorphism`. -/
theorem nonPrimMorphism_mapLetter (a : Fin 3) :
    nonPrimMorphism.mapLetter a =
      match a.1 with | 0 => [0, 2] | 1 => [2, 1] | _ => [2] := by
  rw [nonPrimMorphism_def]

/-- Exact maximum image length `nonPrimMorphism.maxImageLen = 2`. -/
theorem maxImageLen_nonPrimMorphism : nonPrimMorphism.maxImageLen = 2 := by
  rw [maxImageLen_eq_of_mapLetter nonPrimMorphism_mapLetter]
  decide

/-- Positive `maxImageLen` instance for `nonPrimMorphism`. -/
scoped instance instNeZeroMaxImageLenNonPrim :
    NeZero nonPrimMorphism.maxImageLen :=
  ⟨by rw [maxImageLen_nonPrimMorphism]; decide⟩

/-- Explicit iterate `ρ^k(2) = [2]`. -/
theorem iterWord_nonPrimMorphism_two (k : ℕ) : nonPrimMorphism.iterWord 2 k = [2] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterWord_succ, ih, expand_cons, expand_nil, List.append_nil, nonPrimMorphism_mapLetter]
    rfl

private lemma expand_nonPrimMorphism_replicate_two (k : ℕ) :
    nonPrimMorphism.expand (List.replicate k 2) = List.replicate k 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, expand_cons, ih, nonPrimMorphism_mapLetter]
    rfl

/-- Explicit iterate `ρ^k(0) = 0 :: List.replicate k 2`. -/
theorem iterWord_nonPrimMorphism_zero (k : ℕ) :
    nonPrimMorphism.iterWord 0 k = 0 :: List.replicate k 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterWord_succ, ih, expand_cons, expand_nonPrimMorphism_replicate_two,
      nonPrimMorphism_mapLetter]
    rfl

/-- Explicit iterate `ρ^k(1) = List.replicate k 2 ++ [1]`. -/
theorem iterWord_nonPrimMorphism_one (k : ℕ) :
    nonPrimMorphism.iterWord 1 k = List.replicate k 2 ++ [1] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterWord_succ, ih, expand_append, expand_nonPrimMorphism_replicate_two,
      expand_singleton, nonPrimMorphism_mapLetter]
    change List.replicate k 2 ++ [2, 1] = List.replicate (k + 1) 2 ++ [1]
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]

/-- `0` is growing under `nonPrimMorphism`. -/
theorem isGrowingLetter_nonPrimMorphism_zero : nonPrimMorphism.IsGrowingLetter 0 :=
  isGrowingLetter_iff.mpr fun n ↦
    ⟨n, by rw [iterWord_nonPrimMorphism_zero, List.length_cons, List.length_replicate]; omega⟩

/-- `1` is growing under `nonPrimMorphism`. -/
theorem isGrowingLetter_nonPrimMorphism_one : nonPrimMorphism.IsGrowingLetter 1 :=
  isGrowingLetter_iff.mpr fun n ↦
    ⟨n, by rw [iterWord_nonPrimMorphism_one, List.length_append, List.length_replicate,
      List.length_singleton]; omega⟩

/-- `nonPrimMorphism` is a substitution. -/
theorem isSubstitution_nonPrimMorphism : nonPrimMorphism.IsSubstitution :=
  isSubstitution_iff.mpr
    ⟨isNonErasing_iff.mpr fun a ↦ by rw [nonPrimMorphism_mapLetter]; fin_cases a <;> simp,
      0, isGrowingLetter_nonPrimMorphism_zero⟩

/-- `nonPrimMorphism` is not primitive (`0` never appears in `ρ^k(2) = [2]`). -/
theorem not_isPrimitive_nonPrimMorphism : ¬ nonPrimMorphism.IsPrimitive := by
  rw [isPrimitive_iff]
  rintro ⟨k, hk⟩
  have h := hk 0 2
  rw [← iterWord_eq_mapLetter_pow, iterWord_nonPrimMorphism_two] at h
  simp at h

/-- Periodic point `α ∈ Per(ψ_TM)` of period `2` with seed `false | false`. -/
noncomputable def alphaTM : ℤ → Bool :=
  (existsUnique_twoSidedPeriod_of_seed isSubstitution_thueMorseWordMorphism.nonErasing
    (by decide : 0 < 2) (isUniform_thueMorseWordMorphism.isGrowingLetter le_rfl false)
    (isUniform_thueMorseWordMorphism.isGrowingLetter le_rfl false)
    (by
      simp only [WordMorphism.pow_succ, comp_mapLetter, WordMorphism.pow_zero_mapLetter,
        expand_cons, expand_nil, List.append_nil, thueMorseWordMorphism_mapLetter]
      decide)
    (by
      simp only [WordMorphism.pow_succ, comp_mapLetter, WordMorphism.pow_zero_mapLetter,
        expand_cons, expand_nil, List.append_nil, thueMorseWordMorphism_mapLetter]
      decide)).choose

/-- Defining specification of `alphaTM`. -/
theorem alphaTM_spec :
    IsTwoSidedPeriod thueMorseWordMorphism alphaTM 2 ∧
      alphaTM (-1) = false ∧ alphaTM 0 = false :=
  (existsUnique_twoSidedPeriod_of_seed isSubstitution_thueMorseWordMorphism.nonErasing
    (by decide : 0 < 2) (isUniform_thueMorseWordMorphism.isGrowingLetter le_rfl false)
    (isUniform_thueMorseWordMorphism.isGrowingLetter le_rfl false)
    (by
      simp only [WordMorphism.pow_succ, comp_mapLetter, WordMorphism.pow_zero_mapLetter,
        expand_cons, expand_nil, List.append_nil, thueMorseWordMorphism_mapLetter]
      decide)
    (by
      simp only [WordMorphism.pow_succ, comp_mapLetter, WordMorphism.pow_zero_mapLetter,
        expand_cons, expand_nil, List.append_nil, thueMorseWordMorphism_mapLetter]
      decide)).choose_spec.1

/-- `alphaTM` has two-sided period `2` under `thueMorseWordMorphism`. -/
theorem isTwoSidedPeriod_alphaTM : IsTwoSidedPeriod thueMorseWordMorphism alphaTM 2 :=
  alphaTM_spec.1

/-- Left seed letter `alphaTM (-1) = false`. -/
theorem alphaTM_neg_one : alphaTM (-1) = false := alphaTM_spec.2.1

/-- Right seed letter `alphaTM 0 = false`. -/
theorem alphaTM_zero : alphaTM 0 = false := alphaTM_spec.2.2

/-- `alphaTM` is two-sided periodic under `thueMorseWordMorphism`. -/
theorem isTwoSidedPeriodic_alphaTM : IsTwoSidedPeriodic thueMorseWordMorphism alphaTM := by
  rw [isTwoSidedPeriodic_def]
  exact ⟨2, isTwoSidedPeriod_alphaTM⟩

/-- Exact minimal two-sided period `twoSidedPeriod` of `alphaTM` is `2`. -/
theorem twoSidedPeriod_alphaTM :
    twoSidedPeriod thueMorseWordMorphism isTwoSidedPeriodic_alphaTM = 2 := by
  refine twoSidedPeriod_eq_of_lt_not_suffix isTwoSidedPeriod_alphaTM fun q hq0 hq2 ↦ ?_
  have hq1 : q = 1 := by omega
  subst hq1
  rw [alphaTM_neg_one, pow_one, thueMorseWordMorphism_mapLetter]
  decide

/-- Seed letters of `alphaTM` are growing under `thueMorseWordMorphism`. -/
theorem isGrowingSeed_alphaTM : IsGrowingSeed thueMorseWordMorphism alphaTM :=
  isGrowingSeed_iff.mpr
    ⟨isUniform_thueMorseWordMorphism.isGrowingLetter le_rfl _,
     isUniform_thueMorseWordMorphism.isGrowingLetter le_rfl _⟩

/-- Periodic point `β ∈ Per(ψ_2)` of period `1` with seed `1 | 0`. -/
noncomputable def betaTwoUnif : ℤ → Fin 3 :=
  (existsUnique_twoSidedPeriod_of_seed isSubstitution_twoUniformMorphism.nonErasing
    (by decide : 0 < 1) (isUniform_twoUniformMorphism.isGrowingLetter le_rfl 0)
    (isUniform_twoUniformMorphism.isGrowingLetter le_rfl 1)
    (by rw [WordMorphism.pow_one, twoUniformMorphism_mapLetter]; decide)
    (by rw [WordMorphism.pow_one, twoUniformMorphism_mapLetter]; decide)).choose

/-- Defining specification of `betaTwoUnif`. -/
theorem betaTwoUnif_spec :
    IsTwoSidedPeriod twoUniformMorphism betaTwoUnif 1 ∧
      betaTwoUnif (-1) = 1 ∧ betaTwoUnif 0 = 0 :=
  (existsUnique_twoSidedPeriod_of_seed isSubstitution_twoUniformMorphism.nonErasing
    (by decide : 0 < 1) (isUniform_twoUniformMorphism.isGrowingLetter le_rfl 0)
    (isUniform_twoUniformMorphism.isGrowingLetter le_rfl 1)
    (by rw [WordMorphism.pow_one, twoUniformMorphism_mapLetter]; decide)
    (by rw [WordMorphism.pow_one, twoUniformMorphism_mapLetter]; decide)).choose_spec.1

/-- `betaTwoUnif` has two-sided period `1` under `twoUniformMorphism`. -/
theorem isTwoSidedPeriod_betaTwoUnif : IsTwoSidedPeriod twoUniformMorphism betaTwoUnif 1 :=
  betaTwoUnif_spec.1

/-- Left seed letter `betaTwoUnif (-1) = 1`. -/
theorem betaTwoUnif_neg_one : betaTwoUnif (-1) = 1 := betaTwoUnif_spec.2.1

/-- Right seed letter `betaTwoUnif 0 = 0`. -/
theorem betaTwoUnif_zero : betaTwoUnif 0 = 0 := betaTwoUnif_spec.2.2

/-- `betaTwoUnif` is two-sided periodic under `twoUniformMorphism`. -/
theorem isTwoSidedPeriodic_betaTwoUnif : IsTwoSidedPeriodic twoUniformMorphism betaTwoUnif := by
  rw [isTwoSidedPeriodic_def]
  exact ⟨1, isTwoSidedPeriod_betaTwoUnif⟩

/-- Exact minimal two-sided period `twoSidedPeriod` of `betaTwoUnif` is `1`. -/
theorem twoSidedPeriod_betaTwoUnif :
    twoSidedPeriod twoUniformMorphism isTwoSidedPeriodic_betaTwoUnif = 1 :=
  twoSidedPeriod_eq_of_lt_not_suffix isTwoSidedPeriod_betaTwoUnif fun q hq0 hq1 ↦ by omega

/-- Seed letters of `betaTwoUnif` are growing under `twoUniformMorphism`. -/
theorem isGrowingSeed_betaTwoUnif : IsGrowingSeed twoUniformMorphism betaTwoUnif :=
  isGrowingSeed_iff.mpr
    ⟨isUniform_twoUniformMorphism.isGrowingLetter le_rfl _,
     isUniform_twoUniformMorphism.isGrowingLetter le_rfl _⟩

/-- Periodic point `γ ∈ Per(φ)` of Fibonacci of period `2` with seed `true | false` (`b|a`). -/
noncomputable def gammaFib : ℤ → Bool :=
  (existsUnique_twoSidedPeriod_of_seed WordMorphism.isSubstitution_fibonacci.nonErasing
    (by decide : 0 < 2) WordMorphism.isGrowingLetter_fibonacci_false
    isGrowingLetter_fibonacci_true (by decide) (by decide)).choose

/-- Defining specification of `gammaFib`. -/
theorem gammaFib_spec :
    IsTwoSidedPeriod WordMorphism.fibonacci gammaFib 2 ∧
      gammaFib (-1) = true ∧ gammaFib 0 = false :=
  (existsUnique_twoSidedPeriod_of_seed WordMorphism.isSubstitution_fibonacci.nonErasing
    (by decide : 0 < 2) WordMorphism.isGrowingLetter_fibonacci_false
    isGrowingLetter_fibonacci_true (by decide) (by decide)).choose_spec.1

/-- `gammaFib` has two-sided period `2` under `WordMorphism.fibonacci`. -/
theorem isTwoSidedPeriod_gammaFib : IsTwoSidedPeriod WordMorphism.fibonacci gammaFib 2 :=
  gammaFib_spec.1

/-- Left seed letter `gammaFib (-1) = true`. -/
theorem gammaFib_neg_one : gammaFib (-1) = true := gammaFib_spec.2.1

/-- Right seed letter `gammaFib 0 = false`. -/
theorem gammaFib_zero : gammaFib 0 = false := gammaFib_spec.2.2

/-- `gammaFib` is two-sided periodic under `WordMorphism.fibonacci`. -/
theorem isTwoSidedPeriodic_gammaFib : IsTwoSidedPeriodic WordMorphism.fibonacci gammaFib := by
  rw [isTwoSidedPeriodic_def]
  exact ⟨2, isTwoSidedPeriod_gammaFib⟩

/-- Exact minimal two-sided period `twoSidedPeriod` of `gammaFib` is `2`. -/
theorem twoSidedPeriod_gammaFib :
    twoSidedPeriod WordMorphism.fibonacci isTwoSidedPeriodic_gammaFib = 2 := by
  refine twoSidedPeriod_eq_of_lt_not_suffix isTwoSidedPeriod_gammaFib fun q hq0 hq2 ↦ ?_
  have hq1 : q = 1 := by omega
  subst hq1
  rw [gammaFib_neg_one, pow_one]
  decide

/-- Seed letters of `gammaFib` are growing under `WordMorphism.fibonacci`. -/
theorem isGrowingSeed_gammaFib : IsGrowingSeed WordMorphism.fibonacci gammaFib := by
  rw [isGrowingSeed_iff, gammaFib_neg_one, gammaFib_zero]
  exact ⟨isGrowingLetter_fibonacci_true, WordMorphism.isGrowingLetter_fibonacci_false⟩

/-- Periodic point `δ ∈ Per(φ)` of Fibonacci of period `2` with seed `false | false` (`a|a`). -/
noncomputable def deltaFib : ℤ → Bool :=
  (existsUnique_twoSidedPeriod_of_seed WordMorphism.isSubstitution_fibonacci.nonErasing
    (by decide : 0 < 2) WordMorphism.isGrowingLetter_fibonacci_false
    WordMorphism.isGrowingLetter_fibonacci_false (by decide) (by decide)).choose

/-- Defining specification of `deltaFib`. -/
theorem deltaFib_spec :
    IsTwoSidedPeriod WordMorphism.fibonacci deltaFib 2 ∧
      deltaFib (-1) = false ∧ deltaFib 0 = false :=
  (existsUnique_twoSidedPeriod_of_seed WordMorphism.isSubstitution_fibonacci.nonErasing
    (by decide : 0 < 2) WordMorphism.isGrowingLetter_fibonacci_false
    WordMorphism.isGrowingLetter_fibonacci_false (by decide) (by decide)).choose_spec.1

/-- `deltaFib` has two-sided period `2` under `WordMorphism.fibonacci`. -/
theorem isTwoSidedPeriod_deltaFib : IsTwoSidedPeriod WordMorphism.fibonacci deltaFib 2 :=
  deltaFib_spec.1

/-- Left seed letter `deltaFib (-1) = false`. -/
theorem deltaFib_neg_one : deltaFib (-1) = false := deltaFib_spec.2.1

/-- Right seed letter `deltaFib 0 = false`. -/
theorem deltaFib_zero : deltaFib 0 = false := deltaFib_spec.2.2

/-- `deltaFib` is two-sided periodic under `WordMorphism.fibonacci`. -/
theorem isTwoSidedPeriodic_deltaFib : IsTwoSidedPeriodic WordMorphism.fibonacci deltaFib := by
  rw [isTwoSidedPeriodic_def]
  exact ⟨2, isTwoSidedPeriod_deltaFib⟩

/-- Exact minimal two-sided period `twoSidedPeriod` of `deltaFib` is `2`. -/
theorem twoSidedPeriod_deltaFib :
    twoSidedPeriod WordMorphism.fibonacci isTwoSidedPeriodic_deltaFib = 2 := by
  refine twoSidedPeriod_eq_of_lt_not_suffix isTwoSidedPeriod_deltaFib fun q hq0 hq2 ↦ ?_
  have hq1 : q = 1 := by omega
  subst hq1
  rw [deltaFib_neg_one, pow_one]
  decide

/-- Seed letters of `deltaFib` are growing under `WordMorphism.fibonacci`. -/
theorem isGrowingSeed_deltaFib : IsGrowingSeed WordMorphism.fibonacci deltaFib := by
  rw [isGrowingSeed_iff, deltaFib_neg_one, deltaFib_zero]
  exact ⟨WordMorphism.isGrowingLetter_fibonacci_false,
    WordMorphism.isGrowingLetter_fibonacci_false⟩

/-- `gammaFib` and `deltaFib` are distinct two-sided periodic points of Fibonacci of period `2`. -/
theorem gammaFib_ne_deltaFib : gammaFib ≠ deltaFib := by
  intro h
  have h1 := congrFun h (-1)
  rw [gammaFib_neg_one, deltaFib_neg_one] at h1
  cases h1

/-- Periodic point `τ ∈ Per(ψ_T)` of Tribonacci of period `3` with seed `2 | 0` (`c|a`). -/
noncomputable def tauTrib : ℤ → Fin 3 :=
  (existsUnique_twoSidedPeriod_of_seed isSubstitution_tribMorphism.nonErasing
    (by decide : 0 < 3) isGrowingLetter_tribMorphism_zero isGrowingLetter_tribMorphism_two
    (by decide) (by decide)).choose

/-- Defining specification of `tauTrib`. -/
theorem tauTrib_spec :
    IsTwoSidedPeriod List.tribMorphism tauTrib 3 ∧ tauTrib (-1) = 2 ∧ tauTrib 0 = 0 :=
  (existsUnique_twoSidedPeriod_of_seed isSubstitution_tribMorphism.nonErasing
    (by decide : 0 < 3) isGrowingLetter_tribMorphism_zero isGrowingLetter_tribMorphism_two
    (by decide) (by decide)).choose_spec.1

/-- `tauTrib` has two-sided period `3` under `List.tribMorphism`. -/
theorem isTwoSidedPeriod_tauTrib : IsTwoSidedPeriod List.tribMorphism tauTrib 3 :=
  tauTrib_spec.1

/-- Left seed letter `tauTrib (-1) = 2`. -/
theorem tauTrib_neg_one : tauTrib (-1) = 2 := tauTrib_spec.2.1

/-- Right seed letter `tauTrib 0 = 0`. -/
theorem tauTrib_zero : tauTrib 0 = 0 := tauTrib_spec.2.2

/-- `tauTrib` is two-sided periodic under `List.tribMorphism`. -/
theorem isTwoSidedPeriodic_tauTrib : IsTwoSidedPeriodic List.tribMorphism tauTrib := by
  rw [isTwoSidedPeriodic_def]
  exact ⟨3, isTwoSidedPeriod_tauTrib⟩

/-- Exact minimal two-sided period `twoSidedPeriod` of `tauTrib` is `3`. -/
theorem twoSidedPeriod_tauTrib :
    twoSidedPeriod List.tribMorphism isTwoSidedPeriodic_tauTrib = 3 := by
  refine twoSidedPeriod_eq_of_lt_not_suffix isTwoSidedPeriod_tauTrib fun q hq0 hq3 ↦ ?_
  rw [tauTrib_neg_one]
  rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl <;> decide

/-- Seed letters of `tauTrib` are growing under `List.tribMorphism`. -/
theorem isGrowingSeed_tauTrib : IsGrowingSeed List.tribMorphism tauTrib := by
  rw [isGrowingSeed_iff, tauTrib_neg_one, tauTrib_zero]
  exact ⟨isGrowingLetter_tribMorphism_two, isGrowingLetter_tribMorphism_zero⟩

/-- Periodic point `χ ∈ Per(μ)` of `introMorphism` of period `1` with seed `2 | 0` (`c|a`). -/
noncomputable def chiIntro : ℤ → Fin 3 :=
  (existsUnique_twoSidedPeriod_of_seed isSubstitution_introMorphism.nonErasing
    (by decide : 0 < 1) (isGrowingLetter_introMorphism 0) (isGrowingLetter_introMorphism 2)
    (by rw [WordMorphism.pow_one, introMorphism_mapLetter]; decide)
    (by rw [WordMorphism.pow_one, introMorphism_mapLetter]; decide)).choose

/-- Defining specification of `chiIntro`. -/
theorem chiIntro_spec :
    IsTwoSidedPeriod introMorphism chiIntro 1 ∧ chiIntro (-1) = 2 ∧ chiIntro 0 = 0 :=
  (existsUnique_twoSidedPeriod_of_seed isSubstitution_introMorphism.nonErasing
    (by decide : 0 < 1) (isGrowingLetter_introMorphism 0) (isGrowingLetter_introMorphism 2)
    (by rw [WordMorphism.pow_one, introMorphism_mapLetter]; decide)
    (by rw [WordMorphism.pow_one, introMorphism_mapLetter]; decide)).choose_spec.1

/-- `chiIntro` has two-sided period `1` under `introMorphism`. -/
theorem isTwoSidedPeriod_chiIntro : IsTwoSidedPeriod introMorphism chiIntro 1 :=
  chiIntro_spec.1

/-- Left seed letter `chiIntro (-1) = 2`. -/
theorem chiIntro_neg_one : chiIntro (-1) = 2 := chiIntro_spec.2.1

/-- Right seed letter `chiIntro 0 = 0`. -/
theorem chiIntro_zero : chiIntro 0 = 0 := chiIntro_spec.2.2

/-- `chiIntro` is two-sided periodic under `introMorphism`. -/
theorem isTwoSidedPeriodic_chiIntro : IsTwoSidedPeriodic introMorphism chiIntro := by
  rw [isTwoSidedPeriodic_def]
  exact ⟨1, isTwoSidedPeriod_chiIntro⟩

/-- Exact minimal two-sided period `twoSidedPeriod` of `chiIntro` is `1`. -/
theorem twoSidedPeriod_chiIntro :
    twoSidedPeriod introMorphism isTwoSidedPeriodic_chiIntro = 1 :=
  twoSidedPeriod_eq_of_lt_not_suffix isTwoSidedPeriod_chiIntro fun q hq0 hq1 ↦ by omega

/-- Seed letters of `chiIntro` are growing under `introMorphism`. -/
theorem isGrowingSeed_chiIntro : IsGrowingSeed introMorphism chiIntro :=
  isGrowingSeed_iff.mpr
    ⟨isGrowingLetter_introMorphism _, isGrowingLetter_introMorphism _⟩

/-- Periodic point `ξ ∈ Per(ρ)` of `nonPrimMorphism` of period `1` with seed `1 | 0` (`b|a`). -/
noncomputable def xiNonPrim : ℤ → Fin 3 :=
  (existsUnique_twoSidedPeriod_of_seed isSubstitution_nonPrimMorphism.nonErasing
    (by decide : 0 < 1) isGrowingLetter_nonPrimMorphism_zero isGrowingLetter_nonPrimMorphism_one
    (by rw [WordMorphism.pow_one, nonPrimMorphism_mapLetter]; decide)
    (by rw [WordMorphism.pow_one, nonPrimMorphism_mapLetter]; decide)).choose

/-- Defining specification of `xiNonPrim`. -/
theorem xiNonPrim_spec :
    IsTwoSidedPeriod nonPrimMorphism xiNonPrim 1 ∧ xiNonPrim (-1) = 1 ∧ xiNonPrim 0 = 0 :=
  (existsUnique_twoSidedPeriod_of_seed isSubstitution_nonPrimMorphism.nonErasing
    (by decide : 0 < 1) isGrowingLetter_nonPrimMorphism_zero isGrowingLetter_nonPrimMorphism_one
    (by rw [WordMorphism.pow_one, nonPrimMorphism_mapLetter]; decide)
    (by rw [WordMorphism.pow_one, nonPrimMorphism_mapLetter]; decide)).choose_spec.1

/-- `xiNonPrim` has two-sided period `1` under `nonPrimMorphism`. -/
theorem isTwoSidedPeriod_xiNonPrim : IsTwoSidedPeriod nonPrimMorphism xiNonPrim 1 :=
  xiNonPrim_spec.1

/-- Left seed letter `xiNonPrim (-1) = 1`. -/
theorem xiNonPrim_neg_one : xiNonPrim (-1) = 1 := xiNonPrim_spec.2.1

/-- Right seed letter `xiNonPrim 0 = 0`. -/
theorem xiNonPrim_zero : xiNonPrim 0 = 0 := xiNonPrim_spec.2.2

/-- `xiNonPrim` is two-sided periodic under `nonPrimMorphism`. -/
theorem isTwoSidedPeriodic_xiNonPrim : IsTwoSidedPeriodic nonPrimMorphism xiNonPrim := by
  rw [isTwoSidedPeriodic_def]
  exact ⟨1, isTwoSidedPeriod_xiNonPrim⟩

/-- Exact minimal two-sided period `twoSidedPeriod` of `xiNonPrim` is `1`. -/
theorem twoSidedPeriod_xiNonPrim :
    twoSidedPeriod nonPrimMorphism isTwoSidedPeriodic_xiNonPrim = 1 :=
  twoSidedPeriod_eq_of_lt_not_suffix isTwoSidedPeriod_xiNonPrim fun q hq0 hq1 ↦ by omega

/-- Seed letters of `xiNonPrim` are growing under `nonPrimMorphism`. -/
theorem isGrowingSeed_xiNonPrim : IsGrowingSeed nonPrimMorphism xiNonPrim := by
  rw [isGrowingSeed_iff, xiNonPrim_neg_one, xiNonPrim_zero]
  exact ⟨isGrowingLetter_nonPrimMorphism_one, isGrowingLetter_nonPrimMorphism_zero⟩

/-- Joint non-vacuity witness across `PeriodicDT`, `ComplementRep`, `AutomaticAndZd`, and
`TotalOrder` realized simultaneously on the Tribonacci periodic point `tauTrib`, the non-primitive
periodic point `xiNonPrim`, the `2`-uniform point `betaTwoUnif`, and the distinct `ℤ^2` Fibonacci
points `![gammaFib, deltaFib]`. -/
theorem nonvacuity_all_sections :
    (∀ n : ℤ, (twoSidedAutomaton List.tribMorphism 2 0).eval
        (rep isSubstitution_tribMorphism isTwoSidedPeriodic_tauTrib isGrowingSeed_tauTrib n) =
        some (some (tauTrib n))) ∧
      (∀ ⦃m n : ℤ⦄, m < n →
        complementLT isSubstitution_nonPrimMorphism.two_le_maxImageLen
          (rep isSubstitution_nonPrimMorphism isTwoSidedPeriodic_xiNonPrim
            isGrowingSeed_xiNonPrim m)
          (rep isSubstitution_nonPrimMorphism isTwoSidedPeriodic_xiNonPrim
            isGrowingSeed_xiNonPrim n)) ∧
      (∀ n : ℤ, n ≠ 0 → n ≠ -1 →
        let q := uQuotientWithPeriod 1 isTwoSidedPeriod_betaTwoUnif isGrowingSeed_betaTwoUnif n
        let r := uRemainderWithPeriod 1 isTwoSidedPeriod_betaTwoUnif isGrowingSeed_betaTwoUnif n
        ∀ (hn0 : n ≠ 0) (hn1 : n ≠ -1),
          n = (2 ^ 1 : ℤ) * q hn0 hn1 + r hn0 hn1 ∧ r hn0 hn1 < 2 ^ 1) ∧
      (∀ n : Fin 2 → ℤ, ∀ i : Fin 2,
        let u : Fin 2 → ℤ → Bool := ![gammaFib, deltaFib]
        (twoSidedAutomaton WordMorphism.fibonacci ((u i) (-1)) ((u i) 0)).eval
          ((repZdWithPeriod WordMorphism.isSubstitution_fibonacci 2 (u := u)
            (Fin.forall_fin_two.mpr ⟨isTwoSidedPeriod_gammaFib, isTwoSidedPeriod_deltaFib⟩)
            (Fin.forall_fin_two.mpr ⟨isGrowingSeed_gammaFib, isGrowingSeed_deltaFib⟩)
            n).map (· i)) =
          some (some (u i (n i)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [tauTrib_neg_one, tauTrib_zero] using
      twoSidedAutomaton_eval_rep isSubstitution_tribMorphism isTwoSidedPeriodic_tauTrib
        isGrowingSeed_tauTrib
  · exact rep_strictMono isSubstitution_nonPrimMorphism isTwoSidedPeriodic_xiNonPrim
      isGrowingSeed_xiNonPrim
  · intro n hn0 hn1
    exact fun _ _ ↦ uQuotientWithPeriod_of_isUniform isUniform_twoUniformMorphism 1
      isTwoSidedPeriod_betaTwoUnif isGrowingSeed_betaTwoUnif hn0 hn1
  · intro n i
    let u : Fin 2 → ℤ → Bool := ![gammaFib, deltaFib]
    exact eval_coord_repZdWithPeriod WordMorphism.isSubstitution_fibonacci 2 (u := u)
      (Fin.forall_fin_two.mpr ⟨isTwoSidedPeriod_gammaFib, isTwoSidedPeriod_deltaFib⟩)
      (Fin.forall_fin_two.mpr ⟨isGrowingSeed_gammaFib, isGrowingSeed_deltaFib⟩) n i

end SubstitutionsAndWitnesses

end Papers.arxiv_2302_14481
