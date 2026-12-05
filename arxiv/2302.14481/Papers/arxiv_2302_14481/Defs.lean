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

public import PaperLib.Combinatorics.Words.DumontThomas
public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Computability.AutomaticSequence.StateComplexity

/-!
# Preliminaries, Automata, and Periodic Points for Dumont–Thomas Complement Systems

Foundational definitions and preliminary results from Sections 2 and 6 of Labbé–Lepšová
(`arXiv:2302.14481`):

* Digit alphabet `Fin η.maxImageLen` with canonical `digitZero` and `digitOne` for substitutions.
* The substitution DFAO / partial DFA `letterAutomaton η a` ($\mathcal{A}_{\eta,a}$, Section 2)
  and its two-sided extension `twoSidedAutomaton η b a` ($\mathcal{A}_{\eta,b|a}$, Section 6),
  together with transition-evaluation identities and regularity of their accepted languages.
* Left-infinite substitution action `expandLeft` (via reversal duality with `expandRight`),
  two-sided action `expandTwoSided`, right-, left-, and two-sided periodic points
  `IsRightPeriod`, `IsLeftPeriod`, `IsTwoSidedPeriod`, minimal period `twoSidedPeriod`,
  `IsGrowingSeed`, and unique construction `existsUnique_twoSidedPeriod_of_seed` of a periodic
  point from a growing seed.

## Source correspondence

Corresponds to `main.tex` Sections 2 & 6:
* Section 2 (lines 471–549): `flipLeft`, `unflipLeft`, `leftSlice`, `expandLeft`,
  `expandTwoSided`, `IsRightPeriod`, `IsRightPeriodic`, `IsLeftPeriod`, `IsLeftPeriodic`,
  `IsTwoSidedPeriod`, `IsTwoSidedPeriodic`, `twoSidedPeriod`, `IsGrowingSeed`,
  `existsUnique_twoSidedPeriod_of_seed`, `digitZero`, `digitOne`, `letterAutomaton`.
* Section 6 (lines 1563–1662, Equations (6.1)–(6.2)): `twoSidedAutomaton`,
  `twoSidedAutomaton_eval_zero_cons`, `twoSidedAutomaton_eval_one_cons`,
  `twoSidedAutomaton_eval_append_of_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_14481

open AutomaticSequence WordMorphism

section DigitsAndAutomata

variable {A : Type*} [Fintype A]

/-- Digit `0` in `Fin η.maxImageLen` for any substitution `η`. -/
def digitZero {η : WordMorphism A} (hη : η.IsSubstitution) : Fin η.maxImageLen :=
  ⟨0, by have := hη.two_le_maxImageLen; omega⟩

/-- Digit `1` in `Fin η.maxImageLen` for any substitution `η`. -/
def digitOne {η : WordMorphism A} (hη : η.IsSubstitution) : Fin η.maxImageLen :=
  ⟨1, hη.two_le_maxImageLen⟩

theorem digitZero_def {η : WordMorphism A} (hη : η.IsSubstitution) :
    digitZero hη = ⟨0, by have := hη.two_le_maxImageLen; omega⟩ := by rw [digitZero]

theorem digitOne_def {η : WordMorphism A} (hη : η.IsSubstitution) :
    digitOne hη = ⟨1, hη.two_le_maxImageLen⟩ := by rw [digitOne]

@[simp, grind =]
theorem val_digitZero {η : WordMorphism A} (hη : η.IsSubstitution) :
    (digitZero hη).1 = 0 := by rw [digitZero_def]

@[simp, grind =]
theorem val_digitOne {η : WordMorphism A} (hη : η.IsSubstitution) :
    (digitOne hη).1 = 1 := by rw [digitOne_def]

/-- `digitZero hη` and `digitOne hη` are distinct digits for every substitution `η`. -/
theorem digitZero_ne_digitOne {η : WordMorphism A} (hη : η.IsSubstitution) :
    digitZero hη ≠ digitOne hη := by
  intro h
  have := congrArg Fin.val h
  simp at this

/-- `digitZero hη < digitOne hη` in `Fin η.maxImageLen`. -/
theorem digitZero_lt_digitOne {η : WordMorphism A} (hη : η.IsSubstitution) :
    digitZero hη < digitOne hη := by
  change (digitZero hη).1 < (digitOne hη).1
  simp

/-- The partial DFA `\mathcal{A}_{\eta, a}` associated with a morphism `η` and initial letter `a`.
Transitions follow `δ(b, i) = η(b)[i]` whenever `i < |η(b)|`, with all states accepting. -/
def letterAutomaton (η : WordMorphism A) (a : A) :
    PartialDFA (Fin η.maxImageLen) A where
  step b i := (η.mapLetter b)[i.1]?
  start := a
  accept := Set.univ

theorem letterAutomaton_def (η : WordMorphism A) (a : A) :
    letterAutomaton η a =
      { step := fun b i ↦ (η.mapLetter b)[i.1]?
        start := a
        accept := Set.univ } := by
  rw [letterAutomaton]

@[simp, grind =]
theorem letterAutomaton_step (η : WordMorphism A) (a b : A) (i : Fin η.maxImageLen) :
    (letterAutomaton η a).step b i = (η.mapLetter b)[i.1]? := by
  rw [letterAutomaton_def]

@[simp, grind =]
theorem letterAutomaton_start (η : WordMorphism A) (a : A) :
    (letterAutomaton η a).start = a := by
  rw [letterAutomaton_def]

@[simp, grind =]
theorem letterAutomaton_accept (η : WordMorphism A) (a : A) :
    (letterAutomaton η a).accept = Set.univ := by
  rw [letterAutomaton_def]

/-- Evaluating `letterAutomaton η a` from state `some b` equals evaluating `letterAutomaton η b`
from its start state. -/
theorem letterAutomaton_evalFrom_some (η : WordMorphism A) (a b : A)
    (w : List (Fin η.maxImageLen)) :
    (letterAutomaton η a).evalFrom (some b) w = (letterAutomaton η b).eval w := by
  rw [PartialDFA.eval_def, letterAutomaton_start]
  induction w generalizing b with
  | nil => simp
  | cons d w ih =>
    rw [PartialDFA.evalFrom_some_cons, PartialDFA.evalFrom_some_cons,
      letterAutomaton_step, letterAutomaton_step]
    cases (η.mapLetter b)[d.1]? with
    | none => simp
    | some c => exact ih c

/-- Membership in `(letterAutomaton η a).accepts` holds iff evaluation does not hit `none`. -/
theorem mem_accepts_letterAutomaton_iff (η : WordMorphism A) (a : A)
    (w : List (Fin η.maxImageLen)) :
    w ∈ (letterAutomaton η a).accepts ↔ ((letterAutomaton η a).eval w).isSome := by
  simp [PartialDFA.mem_accepts_iff, Option.isSome_iff_exists]

/-- The language accepted by `letterAutomaton η a` is regular. -/
theorem isRegular_accepts_letterAutomaton (η : WordMorphism A) (a : A) :
    (letterAutomaton η a).accepts.IsRegular :=
  Language.isRegular_iff.mpr
    ⟨Option A, inferInstance, (letterAutomaton η a).toDFA,
      (PartialDFA.accepts_eq_toDFA_accepts _).symm⟩

/-- The two-sided automaton `\mathcal{A}_{\eta, b|a}` on `Option A` (`none` = start state,
`some c` = letter state `c`), sending `start` to `a` on `0` and to `b` on `1`. -/
def twoSidedAutomaton (η : WordMorphism A) (b a : A) :
    PartialDFA (Fin η.maxImageLen) (Option A) where
  step s i := match s with
    | none => if i.1 = 0 then some (some a) else if i.1 = 1 then some (some b) else none
    | some c => ((η.mapLetter c)[i.1]?).map Option.some
  start := none
  accept := Set.range Option.some

theorem twoSidedAutomaton_def (η : WordMorphism A) (b a : A) :
    twoSidedAutomaton η b a =
      { step := fun s i ↦ match s with
          | none => if i.1 = 0 then some (some a) else if i.1 = 1 then some (some b) else none
          | some c => ((η.mapLetter c)[i.1]?).map Option.some
        start := none
        accept := Set.range Option.some } := by
  rw [twoSidedAutomaton]
  rfl

@[simp, grind =]
theorem twoSidedAutomaton_start (η : WordMorphism A) (b a : A) :
    (twoSidedAutomaton η b a).start = none := by
  rw [twoSidedAutomaton_def]

@[simp, grind =]
theorem twoSidedAutomaton_accept (η : WordMorphism A) (b a : A) :
    (twoSidedAutomaton η b a).accept = Set.range Option.some := by
  rw [twoSidedAutomaton_def]

@[simp, grind =]
theorem twoSidedAutomaton_step_none (η : WordMorphism A) (b a : A)
    (i : Fin η.maxImageLen) :
    (twoSidedAutomaton η b a).step none i =
      if i.1 = 0 then some (some a) else if i.1 = 1 then some (some b) else none := by
  rw [twoSidedAutomaton_def]

@[simp, grind =]
theorem twoSidedAutomaton_step_some (η : WordMorphism A) (b a c : A)
    (i : Fin η.maxImageLen) :
    (twoSidedAutomaton η b a).step (some c) i = ((η.mapLetter c)[i.1]?).map Option.some := by
  rw [twoSidedAutomaton_def]

/-- The empty word is not accepted by `twoSidedAutomaton η b a`. -/
theorem nil_notMem_accepts_twoSidedAutomaton (η : WordMorphism A) (b a : A) :
    [] ∉ (twoSidedAutomaton η b a).accepts := by
  simp [PartialDFA.mem_accepts_iff]

/-- Evaluation of `twoSidedAutomaton η b a` from `some (some c)` matches
`letterAutomaton η c`. -/
theorem twoSidedAutomaton_evalFrom_some_some (η : WordMorphism A) (b a c : A)
    (w : List (Fin η.maxImageLen)) :
    (twoSidedAutomaton η b a).evalFrom (some (some c)) w =
      ((letterAutomaton η c).eval w).map Option.some := by
  induction w generalizing c with
  | nil => simp [PartialDFA.eval_def]
  | cons d w ih =>
    rw [PartialDFA.evalFrom_some_cons, PartialDFA.eval_def, letterAutomaton_start,
      PartialDFA.evalFrom_some_cons, twoSidedAutomaton_step_some, letterAutomaton_step]
    cases (η.mapLetter c)[d.1]? with
    | none => simp
    | some c' =>
      rw [letterAutomaton_evalFrom_some, Option.map_some, ih c']

/-- Reading leading digit `0` in `twoSidedAutomaton η b a` enters `letterAutomaton η a`. -/
theorem twoSidedAutomaton_eval_zero_cons (η : WordMorphism A) (hη : η.IsSubstitution)
    (b a : A) (w : List (Fin η.maxImageLen)) :
    (twoSidedAutomaton η b a).eval (digitZero hη :: w) =
      ((letterAutomaton η a).eval w).map Option.some := by
  rw [PartialDFA.eval_def, twoSidedAutomaton_start, PartialDFA.evalFrom_some_cons,
    twoSidedAutomaton_step_none]
  simp only [val_digitZero, ↓reduceIte]
  exact twoSidedAutomaton_evalFrom_some_some η b a a w

/-- Reading leading digit `1` in `twoSidedAutomaton η b a` enters `letterAutomaton η b`. -/
theorem twoSidedAutomaton_eval_one_cons (η : WordMorphism A) (hη : η.IsSubstitution)
    (b a : A) (w : List (Fin η.maxImageLen)) :
    (twoSidedAutomaton η b a).eval (digitOne hη :: w) =
      ((letterAutomaton η b).eval w).map Option.some := by
  rw [PartialDFA.eval_def, twoSidedAutomaton_start, PartialDFA.evalFrom_some_cons,
    twoSidedAutomaton_step_none]
  simp only [val_digitOne, one_ne_zero, ↓reduceIte]
  exact twoSidedAutomaton_evalFrom_some_some η b a b w

/-- If `w` steers `twoSidedAutomaton η b a` to `some c`, then `w ++ u` continues via
`letterAutomaton η c` on `u`. -/
theorem twoSidedAutomaton_eval_append_of_eq (η : WordMorphism A) (b a c : A)
    {w u : List (Fin η.maxImageLen)}
    (hw : (twoSidedAutomaton η b a).eval w = some (some c)) :
    (twoSidedAutomaton η b a).eval (w ++ u) =
      ((letterAutomaton η c).eval u).map Option.some := by
  rw [PartialDFA.eval_def, PartialDFA.evalFrom_append, ← PartialDFA.eval_def, hw]
  exact twoSidedAutomaton_evalFrom_some_some η b a c u

/-- Characterization of acceptance by `twoSidedAutomaton η b a` via leading digit `0`/`1` and
acceptance in `letterAutomaton η a` / `letterAutomaton η b`. -/
theorem mem_accepts_twoSidedAutomaton_iff (η : WordMorphism A) (hη : η.IsSubstitution)
    (b a : A) {w : List (Fin η.maxImageLen)} :
    w ∈ (twoSidedAutomaton η b a).accepts ↔
      ∃ v : List (Fin η.maxImageLen),
        (w = digitZero hη :: v ∧ v ∈ (letterAutomaton η a).accepts) ∨
          (w = digitOne hη :: v ∧ v ∈ (letterAutomaton η b).accepts) := by
  constructor
  · intro hw
    rcases w with _ | ⟨d, v⟩
    · exact absurd hw (nil_notMem_accepts_twoSidedAutomaton η b a)
    · rcases (PartialDFA.mem_accepts_iff _ _).mp hw with ⟨s, hsacc, hseval⟩
      rw [PartialDFA.eval_def, twoSidedAutomaton_start, PartialDFA.evalFrom_some_cons,
        twoSidedAutomaton_step_none] at hseval
      by_cases hd0 : d.1 = 0
      · have hd : d = digitZero hη := Fin.ext (by simp [hd0])
        simp only [hd0, ↓reduceIte] at hseval
        rw [twoSidedAutomaton_evalFrom_some_some] at hseval
        rcases Option.map_eq_some_iff.1 hseval with ⟨c, hceval, _⟩
        refine ⟨v, Or.inl ⟨hd ▸ rfl, (PartialDFA.mem_accepts_iff _ _).mpr ⟨c, by simp, hceval⟩⟩⟩
      · by_cases hd1 : d.1 = 1
        · have hd : d = digitOne hη := Fin.ext (by simp [hd1])
          simp only [hd1, one_ne_zero, ↓reduceIte] at hseval
          rw [twoSidedAutomaton_evalFrom_some_some] at hseval
          rcases Option.map_eq_some_iff.1 hseval with ⟨c, hceval, _⟩
          refine ⟨v, Or.inr ⟨hd ▸ rfl, (PartialDFA.mem_accepts_iff _ _).mpr ⟨c, by simp, hceval⟩⟩⟩
        · simp only [hd0, hd1, ↓reduceIte, PartialDFA.evalFrom_none] at hseval
          cases hseval
  · rintro ⟨v, ⟨rfl, hv⟩ | ⟨rfl, hv⟩⟩
    · rcases (PartialDFA.mem_accepts_iff _ _).mp hv with ⟨c, _, hceval⟩
      refine (PartialDFA.mem_accepts_iff _ _).mpr ⟨some c, ⟨c, rfl⟩, ?_⟩
      rw [twoSidedAutomaton_eval_zero_cons, hceval, Option.map_some]
    · rcases (PartialDFA.mem_accepts_iff _ _).mp hv with ⟨c, _, hceval⟩
      refine (PartialDFA.mem_accepts_iff _ _).mpr ⟨some c, ⟨c, rfl⟩, ?_⟩
      rw [twoSidedAutomaton_eval_one_cons, hceval, Option.map_some]

/-- The language accepted by `twoSidedAutomaton η b a` is regular. -/
theorem isRegular_accepts_twoSidedAutomaton (η : WordMorphism A) (b a : A) :
    (twoSidedAutomaton η b a).accepts.IsRegular :=
  Language.isRegular_iff.mpr
    ⟨Option (Option A), inferInstance, (twoSidedAutomaton η b a).toDFA,
      (PartialDFA.accepts_eq_toDFA_accepts _).symm⟩

end DigitsAndAutomata

section LeftAndTwoSidedWords

variable {A : Type*}

/-- Reversal bijection sending a left-infinite word `v : { i : ℤ // i < 0 } → A` to the
right-infinite word `k ↦ v (-1 - k)`. -/
def flipLeft (v : { i : ℤ // i < 0 } → A) (k : ℕ) : A :=
  v ⟨-1 - (k : ℤ), by omega⟩

theorem flipLeft_def (v : { i : ℤ // i < 0 } → A) (k : ℕ) :
    flipLeft v k = v ⟨-1 - (k : ℤ), by omega⟩ := by rw [flipLeft]

@[simp, grind =]
theorem flipLeft_apply (v : { i : ℤ // i < 0 } → A) (k : ℕ) :
    flipLeft v k = v ⟨-1 - (k : ℤ), by omega⟩ := flipLeft_def v k

/-- Inverse bijection sending a right-infinite word `w : ℕ → A` to a left-infinite word
`i ↦ w (-1 - i).toNat`. -/
def unflipLeft (w : ℕ → A) (i : { i : ℤ // i < 0 }) : A :=
  w (-1 - i.1).toNat

theorem unflipLeft_def (w : ℕ → A) (i : { i : ℤ // i < 0 }) :
    unflipLeft w i = w (-1 - i.1).toNat := by rw [unflipLeft]

@[simp, grind =]
theorem unflipLeft_apply (w : ℕ → A) (i : { i : ℤ // i < 0 }) :
    unflipLeft w i = w (-1 - i.1).toNat := unflipLeft_def w i

@[simp]
theorem flipLeft_unflipLeft (w : ℕ → A) : flipLeft (unflipLeft w) = w := by
  funext k
  simp only [flipLeft_apply, unflipLeft_apply]
  congr 1
  omega

@[simp]
theorem unflipLeft_flipLeft (v : { i : ℤ // i < 0 } → A) : unflipLeft (flipLeft v) = v := by
  funext ⟨i, hi⟩
  simp only [unflipLeft_apply, flipLeft_apply]
  congr 1
  ext
  dsimp only
  omega

/-- Finite suffix `v_{-m} ⋯ v_{-1}` of length `m` at the origin of a left-infinite word `v`. -/
def leftSlice (v : { i : ℤ // i < 0 } → A) (m : ℕ) : List A :=
  (List.infPrefix (flipLeft v) m).reverse

theorem leftSlice_def (v : { i : ℤ // i < 0 } → A) (m : ℕ) :
    leftSlice v m = (List.infPrefix (flipLeft v) m).reverse := by rw [leftSlice]

@[simp]
theorem leftSlice_zero (v : { i : ℤ // i < 0 } → A) : leftSlice v 0 = [] := by
  simp [leftSlice_def]

theorem leftSlice_one (v : { i : ℤ // i < 0 } → A) :
    leftSlice v 1 = [v ⟨-1, by omega⟩] := by
  simp [leftSlice_def, List.infPrefix_one]

@[simp]
theorem length_leftSlice (v : { i : ℤ // i < 0 } → A) (m : ℕ) :
    (leftSlice v m).length = m := by
  simp [leftSlice_def]

/-- Entry `(leftSlice v m)[j]` equals `v (-(m : ℤ) + j)` for `j < m`. -/
theorem getElem_leftSlice (v : { i : ℤ // i < 0 } → A) {m j : ℕ} (hj : j < m) :
    (leftSlice v m)[j]'(by simp [hj]) = v ⟨-(m : ℤ) + j, by omega⟩ := by
  simp only [leftSlice_def, List.getElem_reverse, List.length_infPrefix,
    List.getElem_infPrefix, flipLeft_apply]
  congr 1
  ext
  dsimp only
  omega

/-- For a two-sided word `u : ℤ → A`, `leftSlice` coincides with `InfiniteWord.biSlice u (-m) m`.
-/
theorem leftSlice_eq_biSlice (u : ℤ → A) (m : ℕ) :
    leftSlice (fun j : { i : ℤ // i < 0 } ↦ u j.1) m = InfiniteWord.biSlice u (-(m : ℤ)) m := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [length_leftSlice] at hj
  rw [getElem_leftSlice _ hj, InfiniteWord.getElem_biSlice]

/-- Action of a non-erasing morphism `η` on a left-infinite word `v : { i : ℤ // i < 0 } → A`. -/
def expandLeft (η : WordMorphism A) (hη : η.IsNonErasing)
    (v : { i : ℤ // i < 0 } → A) : { i : ℤ // i < 0 } → A :=
  unflipLeft (η.reverse.expandRight hη.reverse (flipLeft v))

theorem expandLeft_def (η : WordMorphism A) (hη : η.IsNonErasing)
    (v : { i : ℤ // i < 0 } → A) :
    expandLeft η hη v = unflipLeft (η.reverse.expandRight hη.reverse (flipLeft v)) := by
  rw [expandLeft]

@[simp]
theorem flipLeft_expandLeft (η : WordMorphism A) (hη : η.IsNonErasing)
    (v : { i : ℤ // i < 0 } → A) :
    flipLeft (expandLeft η hη v) = η.reverse.expandRight hη.reverse (flipLeft v) := by
  rw [expandLeft_def, flipLeft_unflipLeft]

/-- Suffix invariance of `expandLeft` on all finite origin suffixes `leftSlice v m`. -/
theorem leftSlice_expandLeft_length_expand (η : WordMorphism A) (hη : η.IsNonErasing)
    (v : { i : ℤ // i < 0 } → A) (m : ℕ) :
    leftSlice (expandLeft η hη v) (η.expand (leftSlice v m)).length =
      η.expand (leftSlice v m) := by
  have h1 := infPrefix_expandRight_length_expand η.reverse hη.reverse (flipLeft v) m
  have hexp_rev : (η.reverse.expand (List.infPrefix (flipLeft v) m)).reverse =
      η.expand (List.infPrefix (flipLeft v) m).reverse := by
    conv_lhs => rw [← List.reverse_reverse (List.infPrefix (flipLeft v) m), expand_reverse,
      List.reverse_reverse]
  have hlen : (η.reverse.expand (List.infPrefix (flipLeft v) m)).length =
      (η.expand (leftSlice v m)).length := by
    rw [← List.length_reverse (as := η.reverse.expand (List.infPrefix (flipLeft v) m)), hexp_rev,
      leftSlice_def]
  rw [leftSlice_def, flipLeft_expandLeft, ← hlen, h1, hexp_rev, leftSlice_def]

private lemma pow_reverse_aux (η : WordMorphism A) (m : ℕ) :
    (η.pow m).reverse = η.reverse.pow m := by
  induction m with
  | zero => ext a; simp [pow_zero]
  | succ m ih =>
    ext a
    rw [pow_succ, reverse_mapLetter, comp_mapLetter, pow_succ, comp_mapLetter, ← ih,
      reverse_mapLetter, expand_reverse]

private lemma expandRight_congr_aux {η₁ η₂ : WordMorphism A} (h : η₁ = η₂)
    (h₁ : η₁.IsNonErasing) (h₂ : η₂.IsNonErasing) (u : ℕ → A) :
    η₁.expandRight h₁ u = η₂.expandRight h₂ u := by
  subst h
  rfl

/-- Composition law `expandLeft` for morphism powers. -/
theorem expandLeft_pow_add (η : WordMorphism A) (hη : η.IsNonErasing) (p q : ℕ)
    (v : { i : ℤ // i < 0 } → A) :
    expandLeft (η.pow p) (hη.pow p) (expandLeft (η.pow q) (hη.pow q) v) =
      expandLeft (η.pow (p + q)) (hη.pow (p + q)) v := by
  have hp := pow_reverse_aux η p
  have hq := pow_reverse_aux η q
  have hpq := pow_reverse_aux η (p + q)
  rw [← unflipLeft_flipLeft (expandLeft (η.pow p) (hη.pow p) _),
    ← unflipLeft_flipLeft (expandLeft (η.pow (p + q)) (hη.pow (p + q)) v)]
  congr 1
  rw [flipLeft_expandLeft, flipLeft_expandLeft, flipLeft_expandLeft,
    expandRight_congr_aux hq ((hη.pow q).reverse) (hη.reverse.pow q) (flipLeft v),
    expandRight_congr_aux hp ((hη.pow p).reverse) (hη.reverse.pow p) _,
    expandRight_congr_aux hpq ((hη.pow (p + q)).reverse) (hη.reverse.pow (p + q)) (flipLeft v)]
  exact expandRight_pow_add η.reverse hη.reverse p q (flipLeft v)

/-- Action of a non-erasing morphism `η` on a two-sided infinite word `u : ℤ → A`, preserving the
origin split between `u_{-1}` and `u_0`. -/
def expandTwoSided (η : WordMorphism A) (hη : η.IsNonErasing) (u : ℤ → A) (i : ℤ) : A :=
  if h : 0 ≤ i then η.expandRight hη (fun k : ℕ ↦ u k) i.toNat
  else expandLeft η hη (fun j : { j : ℤ // j < 0 } ↦ u j.1) ⟨i, Int.lt_of_not_ge h⟩

theorem expandTwoSided_of_nonneg (η : WordMorphism A) (hη : η.IsNonErasing) (u : ℤ → A)
    {i : ℤ} (hi : 0 ≤ i) :
    expandTwoSided η hη u i = η.expandRight hη (fun k : ℕ ↦ u k) i.toNat := by
  simp only [expandTwoSided, hi, ↓reduceDIte]

theorem expandTwoSided_of_neg (η : WordMorphism A) (hη : η.IsNonErasing) (u : ℤ → A)
    {i : ℤ} (hi : i < 0) :
    expandTwoSided η hη u i =
      expandLeft η hη (fun j : { j : ℤ // j < 0 } ↦ u j.1) ⟨i, hi⟩ := by
  simp only [expandTwoSided, Int.not_le.2 hi, ↓reduceDIte]

/-- Composition law `expandTwoSided` for morphism powers. -/
theorem expandTwoSided_pow_add (η : WordMorphism A) (hη : η.IsNonErasing) (p q : ℕ)
    (u : ℤ → A) :
    expandTwoSided (η.pow p) (hη.pow p) (expandTwoSided (η.pow q) (hη.pow q) u) =
      expandTwoSided (η.pow (p + q)) (hη.pow (p + q)) u := by
  funext i
  rcases le_or_gt 0 i with hi | hi
  · have hfn : (fun k : ℕ ↦ expandTwoSided (η.pow q) (hη.pow q) u k) =
        (η.pow q).expandRight (hη.pow q) (fun k : ℕ ↦ u k) := by
      funext k
      rw [expandTwoSided_of_nonneg (η.pow q) (hη.pow q) u (Int.natCast_nonneg k),
        Int.toNat_natCast]
    rw [expandTwoSided_of_nonneg (η.pow p) (hη.pow p) _ hi,
      expandTwoSided_of_nonneg (η.pow (p + q)) (hη.pow (p + q)) u hi, hfn]
    exact congrFun (expandRight_pow_add η hη p q (fun k : ℕ ↦ u k)) i.toNat
  · have hfn : (fun j : { j : ℤ // j < 0 } ↦ expandTwoSided (η.pow q) (hη.pow q) u j.1) =
        expandLeft (η.pow q) (hη.pow q) (fun j : { j : ℤ // j < 0 } ↦ u j.1) := by
      funext ⟨j, hj⟩
      exact expandTwoSided_of_neg (η.pow q) (hη.pow q) u hj
    rw [expandTwoSided_of_neg (η.pow p) (hη.pow p) _ hi,
      expandTwoSided_of_neg (η.pow (p + q)) (hη.pow (p + q)) u hi, hfn]
    exact congrFun (expandLeft_pow_add η hη p q (fun j : { j : ℤ // j < 0 } ↦ u j.1)) ⟨i, hi⟩

end LeftAndTwoSidedWords

section PeriodicPointsAndSeeds

variable {A : Type*}

/-- A right-infinite word `u : ℕ → A` is periodic of period `p ≥ 1` under `η` if `η` is
non-erasing and `η^p(u) = u`. -/
def IsRightPeriod (η : WordMorphism A) (u : ℕ → A) (p : ℕ) : Prop :=
  0 < p ∧ ∃ hη : η.IsNonErasing, (η.pow p).expandRight (hη.pow p) u = u

theorem isRightPeriod_def (η : WordMorphism A) (u : ℕ → A) (p : ℕ) :
    IsRightPeriod η u p =
      (0 < p ∧ ∃ hη : η.IsNonErasing, (η.pow p).expandRight (hη.pow p) u = u) := by
  rw [IsRightPeriod]

/-- `u ∈ Per_{\mathbb{Z}_{\ge 0}}(η)`: right-infinite periodic points of `η`. -/
def IsRightPeriodic (η : WordMorphism A) (u : ℕ → A) : Prop :=
  ∃ p : ℕ, IsRightPeriod η u p

theorem isRightPeriodic_def (η : WordMorphism A) (u : ℕ → A) :
    IsRightPeriodic η u = ∃ p : ℕ, IsRightPeriod η u p := by rw [IsRightPeriodic]

/-- A left-infinite word `v` is periodic of period `p ≥ 1` under `η` if `η` is non-erasing and
`η^p(v) = v`. -/
def IsLeftPeriod (η : WordMorphism A) (v : { i : ℤ // i < 0 } → A) (p : ℕ) : Prop :=
  0 < p ∧ ∃ hη : η.IsNonErasing, expandLeft (η.pow p) (hη.pow p) v = v

theorem isLeftPeriod_def (η : WordMorphism A) (v : { i : ℤ // i < 0 } → A) (p : ℕ) :
    IsLeftPeriod η v p =
      (0 < p ∧ ∃ hη : η.IsNonErasing, expandLeft (η.pow p) (hη.pow p) v = v) := by
  rw [IsLeftPeriod]

/-- `v ∈ Per_{\mathbb{Z}_{< 0}}(η)`: left-infinite periodic points of `η`. -/
def IsLeftPeriodic (η : WordMorphism A) (v : { i : ℤ // i < 0 } → A) : Prop :=
  ∃ p : ℕ, IsLeftPeriod η v p

theorem isLeftPeriodic_def (η : WordMorphism A) (v : { i : ℤ // i < 0 } → A) :
    IsLeftPeriodic η v = ∃ p : ℕ, IsLeftPeriod η v p := by rw [IsLeftPeriodic]

/-- A two-sided word `u : ℤ → A` is periodic of period `p ≥ 1` under `η` if `η` is non-erasing
and `η^p(u) = u`. -/
def IsTwoSidedPeriod (η : WordMorphism A) (u : ℤ → A) (p : ℕ) : Prop :=
  0 < p ∧ ∃ hη : η.IsNonErasing, expandTwoSided (η.pow p) (hη.pow p) u = u

theorem isTwoSidedPeriod_def (η : WordMorphism A) (u : ℤ → A) (p : ℕ) :
    IsTwoSidedPeriod η u p =
      (0 < p ∧ ∃ hη : η.IsNonErasing, expandTwoSided (η.pow p) (hη.pow p) u = u) := by
  rw [IsTwoSidedPeriod]

/-- `u ∈ Per(η)`: two-sided periodic points of `η`. -/
def IsTwoSidedPeriodic (η : WordMorphism A) (u : ℤ → A) : Prop :=
  ∃ p : ℕ, IsTwoSidedPeriod η u p

theorem isTwoSidedPeriodic_def (η : WordMorphism A) (u : ℤ → A) :
    IsTwoSidedPeriodic η u = ∃ p : ℕ, IsTwoSidedPeriod η u p := by rw [IsTwoSidedPeriodic]

/-- The minimal period `p ≥ 1` of a two-sided periodic point `u`. -/
noncomputable def twoSidedPeriod (η : WordMorphism A) {u : ℤ → A}
    (hu : IsTwoSidedPeriodic η u) : ℕ :=
  by classical exact Nat.find hu

theorem twoSidedPeriod_pos (η : WordMorphism A) {u : ℤ → A} (hu : IsTwoSidedPeriodic η u) :
    0 < twoSidedPeriod η hu := by
  classical exact (Nat.find_spec hu).1

theorem isTwoSidedPeriod_twoSidedPeriod (η : WordMorphism A) {u : ℤ → A}
    (hu : IsTwoSidedPeriodic η u) :
    IsTwoSidedPeriod η u (twoSidedPeriod η hu) := by
  classical exact Nat.find_spec hu

theorem twoSidedPeriod_le (η : WordMorphism A) {u : ℤ → A} (hu : IsTwoSidedPeriodic η u)
    {p : ℕ} (hp : IsTwoSidedPeriod η u p) : twoSidedPeriod η hu ≤ p := by
  classical exact Nat.find_min' hu hp

/-- A two-sided word `u : ℤ → A` has a growing seed under `η` if both `u (-1)` and `u 0` are
growing letters of `η`. -/
def IsGrowingSeed (η : WordMorphism A) (u : ℤ → A) : Prop :=
  η.IsGrowingLetter (u (-1)) ∧ η.IsGrowingLetter (u 0)

theorem isGrowingSeed_def (η : WordMorphism A) (u : ℤ → A) :
    IsGrowingSeed η u = (η.IsGrowingLetter (u (-1)) ∧ η.IsGrowingLetter (u 0)) := by
  rw [IsGrowingSeed]

@[simp, grind =]
theorem isGrowingSeed_iff {η : WordMorphism A} {u : ℤ → A} :
    IsGrowingSeed η u ↔ η.IsGrowingLetter (u (-1)) ∧ η.IsGrowingLetter (u 0) := by
  rw [isGrowingSeed_def]

/-- Restriction of a two-sided period-`p` point to `ℕ` has right period `p`. -/
theorem IsTwoSidedPeriod.right {η : WordMorphism A} {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriod η u p) : IsRightPeriod η (fun k : ℕ ↦ u k) p := by
  rcases hu with ⟨hp, hη, heq⟩
  refine ⟨hp, hη, funext fun k ↦ ?_⟩
  have hk := congrFun heq (k : ℤ)
  rw [expandTwoSided_of_nonneg _ _ _ (Int.natCast_nonneg k), Int.toNat_natCast] at hk
  exact hk

/-- Restriction of a two-sided period-`p` point to `{ i : ℤ // i < 0 }` has left period `p`. -/
theorem IsTwoSidedPeriod.left {η : WordMorphism A} {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriod η u p) : IsLeftPeriod η (fun j : { i : ℤ // i < 0 } ↦ u j.1) p := by
  rcases hu with ⟨hp, hη, heq⟩
  refine ⟨hp, hη, funext fun ⟨i, hi⟩ ↦ ?_⟩
  have h1 := congrFun heq i
  rw [expandTwoSided_of_neg _ _ _ hi] at h1
  exact h1

/-- A right-infinite period-`p` point is fixed by `η^p`. -/
theorem IsRightPeriod.isRightFixed {η : WordMorphism A} {u : ℕ → A} {p : ℕ}
    (hu : IsRightPeriod η u p) : (η.pow p).IsRightFixed u := by
  rcases hu.2 with ⟨hη, heq⟩
  exact (isRightFixed_def _ _).mpr ⟨hη.pow p, heq⟩

/-- For a right-infinite period-`p` point `u`, `[u 0] <+: η^p(u 0)` and every `η^{pℓ}(u 0)`
prefixes `u`. -/
theorem IsRightPeriod.prefix_pow {η : WordMorphism A} {u : ℕ → A} {p : ℕ}
    (hu : IsRightPeriod η u p) : [u 0] <+: (η.pow p).mapLetter (u 0) := by
  rcases hu with ⟨_, hη, heq⟩
  have hfix : (η.pow p).IsRightFixed u := (isRightFixed_def _ _).mpr ⟨hη.pow p, heq⟩
  have h1 := hfix.infPrefix_iterWord 1
  rw [iterWord_one] at h1
  have hpos := (hη.pow p).length_mapLetter_pos (u 0)
  have hpref : List.infPrefix u 1 <+: (η.pow p).mapLetter (u 0) := by
    rw [← h1]
    exact List.infPrefix_prefix_of_le hpos
  simpa [List.infPrefix_one] using hpref

/-- For a right-infinite period-`p` point `u`, `u_0 ⋯ u_{|η^{pℓ}(u 0)|-1} = η^{pℓ}(u 0)`. -/
theorem IsRightPeriod.infPrefix_iterWord_mul {η : WordMorphism A} {u : ℕ → A} {p : ℕ}
    (hu : IsRightPeriod η u p) (ℓ : ℕ) :
    List.infPrefix u (η.iterWord (u 0) (p * ℓ)).length = η.iterWord (u 0) (p * ℓ) := by
  have h1 := hu.isRightFixed.infPrefix_iterWord ℓ
  rwa [iterWord_eq_mapLetter_pow, ← pow_mul, ← iterWord_eq_mapLetter_pow] at h1

private lemma pow_reverse_eq (η : WordMorphism A) (m : ℕ) :
    (η.pow m).reverse = η.reverse.pow m := by
  induction m with
  | zero => ext a; simp [pow_zero]
  | succ m ih =>
    ext a
    rw [pow_succ, reverse_mapLetter, comp_mapLetter, pow_succ, comp_mapLetter, ← ih,
      reverse_mapLetter, expand_reverse]

private lemma expandRight_congr {η₁ η₂ : WordMorphism A} (h : η₁ = η₂)
    (h₁ : η₁.IsNonErasing) (h₂ : η₂.IsNonErasing) (u : ℕ → A) :
    η₁.expandRight h₁ u = η₂.expandRight h₂ u := by
  subst h
  rfl

/-- For a left-infinite period-`p` point `v`, `[v (-1)] <:+ η^p(v (-1))`. -/
theorem IsLeftPeriod.suffix_pow {η : WordMorphism A} {v : { i : ℤ // i < 0 } → A} {p : ℕ}
    (hu : IsLeftPeriod η v p) : [v ⟨-1, by omega⟩] <:+ (η.pow p).mapLetter (v ⟨-1, by omega⟩) := by
  rcases hu with ⟨hp, hη, heq⟩
  have hrevpow : (η.pow p).reverse = η.reverse.pow p := pow_reverse_eq η p
  have hright : IsRightPeriod η.reverse (flipLeft v) p := by
    refine ⟨hp, hη.reverse, ?_⟩
    have hflip := congrArg flipLeft heq
    rw [flipLeft_expandLeft] at hflip
    rw [← expandRight_congr hrevpow (hη.pow p).reverse (hη.reverse.pow p) (flipLeft v)]
    exact hflip
  have hpref := hright.prefix_pow
  rw [← hrevpow, reverse_mapLetter] at hpref
  rcases hpref with ⟨t, ht⟩
  have ht' := congrArg List.reverse ht
  rw [List.reverse_reverse, List.reverse_append, List.reverse_singleton] at ht'
  have hv0 : flipLeft v 0 = v ⟨-1, by omega⟩ := by
    rw [flipLeft_apply]; congr 1
  rw [hv0] at ht'
  exact ⟨t.reverse, ht'⟩

/-- For a left-infinite period-`p` point `v`, `v_{-|η^{pℓ}(v(-1))|} ⋯ v_{-1} = η^{pℓ}(v(-1))`. -/
theorem IsLeftPeriod.leftSlice_iterWord_mul {η : WordMorphism A}
    {v : { i : ℤ // i < 0 } → A} {p : ℕ} (hu : IsLeftPeriod η v p) (ℓ : ℕ) :
    leftSlice v (η.iterWord (v ⟨-1, by omega⟩) (p * ℓ)).length =
      η.iterWord (v ⟨-1, by omega⟩) (p * ℓ) := by
  rcases hu with ⟨hp, hη, heq⟩
  have hrevpow : (η.pow p).reverse = η.reverse.pow p := pow_reverse_eq η p
  have hright : IsRightPeriod η.reverse (flipLeft v) p := by
    refine ⟨hp, hη.reverse, ?_⟩
    have hflip := congrArg flipLeft heq
    rw [flipLeft_expandLeft] at hflip
    rw [← expandRight_congr hrevpow (hη.pow p).reverse (hη.reverse.pow p) (flipLeft v)]
    exact hflip
  have hpref := hright.infPrefix_iterWord_mul ℓ
  have hv0 : flipLeft v 0 = v ⟨-1, by omega⟩ := by
    rw [flipLeft_apply]; congr 1
  have hrev_iter : η.reverse.iterWord (flipLeft v 0) (p * ℓ) =
      (η.iterWord (v ⟨-1, by omega⟩) (p * ℓ)).reverse := by
    rw [hv0, iterWord_def, iterWord_def]
    conv_lhs =>
      rw [show [v ⟨-1, by omega⟩] = [v ⟨-1, by omega⟩].reverse from rfl, expand_pow_reverse]
  rw [hrev_iter, List.length_reverse] at hpref
  rw [leftSlice_def, hpref, List.reverse_reverse]

/-- Existence and uniqueness of a two-sided period-`p` point from a growing seed `b | a` satisfying
`[a] <+: η^p(a)` and `[b] <:+ η^p(b)`. -/
theorem existsUnique_twoSidedPeriod_of_seed {η : WordMorphism A} (hη : η.IsNonErasing)
    {p : ℕ} (hp : 0 < p) {a b : A} (ha : η.IsGrowingLetter a) (hb : η.IsGrowingLetter b)
    (hpref : [a] <+: (η.pow p).mapLetter a) (hsuf : [b] <:+ (η.pow p).mapLetter b) :
    ∃! u : ℤ → A, IsTwoSidedPeriod η u p ∧ u (-1) = b ∧ u 0 = a := by
  have hrevpow : (η.pow p).reverse = η.reverse.pow p := pow_reverse_eq η p
  have hprol_a : (η.pow p).IsProlongable a :=
    isProlongable_iff_prefix_and_isGrowingLetter.mpr ⟨hpref, hη.isGrowingLetter_pow ha hp⟩
  have hprol_b : ((η.pow p).reverse).IsProlongable b := by
    refine isProlongable_iff_prefix_and_isGrowingLetter.mpr ⟨?_, ?_⟩
    · rcases hsuf with ⟨t, ht⟩
      refine ⟨t.reverse, ?_⟩
      rw [reverse_mapLetter, ← ht, List.reverse_append, List.reverse_singleton]
    · rw [hrevpow]
      exact hη.reverse.isGrowingLetter_pow hb.reverse hp
  let uR : ℕ → A := (η.pow p).fixedPoint hprol_a
  let uL : ℕ → A := ((η.pow p).reverse).fixedPoint hprol_b
  let u : ℤ → A := fun i ↦ if 0 ≤ i then uR i.toNat else uL (-1 - i).toNat
  have huR_fix : (η.pow p).IsRightFixed uR := isRightFixed_fixedPoint (hη.pow p) hprol_a
  have huL_fix : ((η.pow p).reverse).IsRightFixed uL :=
    isRightFixed_fixedPoint (hη.pow p).reverse hprol_b
  have hu0 : u 0 = a := by simp [u, uR]
  have hu1 : u (-1) = b := by simp [u, uL]
  have hu_per : IsTwoSidedPeriod η u p := by
    refine ⟨hp, hη, funext fun i ↦ ?_⟩
    rcases le_or_gt 0 i with hi | hi
    · have hfn : (fun k : ℕ ↦ u k) = uR := by funext k; simp [u]
      rw [expandTwoSided_of_nonneg _ _ _ hi, hfn]
      obtain ⟨_, huR_eq⟩ := (isRightFixed_def _ _).mp huR_fix
      have h1 := congrFun huR_eq i.toNat
      simpa only [u, hi, ↓reduceIte] using h1
    · have hfn : flipLeft (fun j : { j : ℤ // j < 0 } ↦ u j.1) = uL := by
        funext k
        simp only [flipLeft_apply, u]
        split_ifs with h
        · omega
        · congr 1; omega
      rw [expandTwoSided_of_neg _ _ _ hi, expandLeft_def, unflipLeft_apply, hfn]
      obtain ⟨_, huL_eq⟩ := (isRightFixed_def _ _).mp huL_fix
      have h1 := congrFun huL_eq (-1 - i).toNat
      simpa only [u, show ¬ 0 ≤ i by omega, ↓reduceIte] using h1
  refine ⟨u, ⟨hu_per, hu1, hu0⟩, ?_⟩
  rintro u' ⟨hu'_per, hu'1, hu'0⟩
  funext i
  rcases le_or_gt 0 i with hi | hi
  · have hu'R : (fun k : ℕ ↦ u' k) = uR := by
      rw [eq_fixedPoint_iff hprol_a]
      intro k
      have h1 := hu'_per.right.isRightFixed.infPrefix_iterWord k
      rwa [show u' ((0 : ℕ) : ℤ) = a from hu'0] at h1
    have hval := congrFun hu'R i.toNat
    simp only [u, hi, ↓reduceIte, Int.toNat_of_nonneg hi] at hval ⊢
    exact hval
  · have hflip_fix : ((η.pow p).reverse).IsRightFixed
        (flipLeft (fun j : { j : ℤ // j < 0 } ↦ u' j.1)) := by
      rcases hu'_per.left with ⟨_, hη', heq⟩
      refine (isRightFixed_def _ _).mpr ⟨(hη'.pow p).reverse, ?_⟩
      have h1 := congrArg flipLeft heq
      rwa [flipLeft_expandLeft] at h1
    have hu'L : flipLeft (fun j : { j : ℤ // j < 0 } ↦ u' j.1) = uL := by
      rw [eq_fixedPoint_iff hprol_b]
      intro k
      have h1 := hflip_fix.infPrefix_iterWord k
      have hv0 : flipLeft (fun j : { j : ℤ // j < 0 } ↦ u' j.1) 0 = b := by
        rw [flipLeft_apply]
        have hidx0 : (-1 - ((0 : ℕ) : ℤ)) = -1 := by omega
        simpa only [hidx0] using hu'1
      rwa [hv0] at h1
    have hval := congrFun hu'L (-1 - i).toNat
    simp only [flipLeft_apply, u, show ¬ 0 ≤ i by omega, ↓reduceIte] at hval ⊢
    have hidx : (-1 - ((-1 - i).toNat : ℤ)) = i := by omega
    rwa [hidx] at hval

end PeriodicPointsAndSeeds

end Papers.arxiv_2302_14481
