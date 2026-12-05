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

public import Papers.arxiv_2302_14481.TwosComplement
public import Papers.arxiv_2302_14481.FibonacciComplement
public import Papers.arxiv_2302_14481.PeriodicWitnesses

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Identification of the Fibonacci Dumont–Thomas and Complement Numeration Systems

Formalization of Section 9.2 Proposition 9.2 (`prop:rep_equality`, `main.tex:2345-2383`) of
Labbé–Lepšová (`arXiv:2302.14481`), identifying the Dumont–Thomas complement numeration system
`rep_γ` of the period-`2` two-sided Fibonacci word `γ` (seed `b | a`) with `repFc`:

* Unique existence `existsUnique_gammaFib` and minimal period computation
  `twoSidedPeriod_fib_eq_two`.
* Automaton language characterization `accepts_twoSidedAutomaton_fibonacci` and neutral words
  `wMin_fibonacci`, `wMax_fibonacci`.
* Proposition 9.2 in period-`2`, minimal-period, and `gammaFib` specializations
  (`repWithPeriod_fib_eq_repFc`, `rep_fib_eq_repFc`, `rep_gammaFib_eq_repFc`).

## Main declarations

* `existsUnique_gammaFib`, `twoSidedPeriod_fib_eq_two`.
* `accepts_twoSidedAutomaton_fibonacci`, `map_accepts_twoSidedAutomaton_fibonacci`,
  `wMin_fibonacci`, `wMax_fibonacci`.
* `repWithPeriod_fib_eq_repFc`, `rep_fib_eq_repFc`, `rep_gammaFib_eq_repFc`.

## Source correspondence

Corresponds to `main.tex` Section 9.2 (`prop:rep_equality`,
L2345–2383):
* Automaton language `L(A_{φ, b|a}) = D^* \ D^* 11 D^*` and `W_min = 00`, `W_max = 01`:
  `accepts_twoSidedAutomaton_fibonacci`, `wMin_fibonacci`, `wMax_fibonacci`.
* Proposition 9.2 (`prop:rep_equality`, L2349–2383):
  `repWithPeriod_fib_eq_repFc`, `rep_fib_eq_repFc`, `rep_gammaFib_eq_repFc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_14481

open AutomaticSequence WordMorphism

section Prop9_2

private lemma fin_fib_cases (d : Fin fibonacci.maxImageLen) :
    d = digitZero isSubstitution_fibonacci ∨ d = digitOne isSubstitution_fibonacci := by
  have hmax : fibonacci.maxImageLen = 2 := maxImageLen_fibonacci
  rcases d with ⟨k, hk⟩
  have hk2 : k = 0 ∨ k = 1 := by omega
  rcases hk2 with rfl | rfl
  · exact Or.inl (Fin.ext (by simp))
  · exact Or.inr (Fin.ext (by simp))

private lemma finCast_digitZero :
    Fin.cast maxImageLen_fibonacci (digitZero isSubstitution_fibonacci) = (0 : Fin 2) :=
  Fin.ext (by simp)

private lemma finCast_digitOne :
    Fin.cast maxImageLen_fibonacci (digitOne isSubstitution_fibonacci) = (1 : Fin 2) :=
  Fin.ext (by simp)

private lemma finCast_symm_zero :
    Fin.cast maxImageLen_fibonacci.symm (0 : Fin 2) = digitZero isSubstitution_fibonacci :=
  Fin.ext (by simp)

private lemma finCast_symm_one :
    Fin.cast maxImageLen_fibonacci.symm (1 : Fin 2) = digitOne isSubstitution_fibonacci :=
  Fin.ext (by simp)

private lemma map_finCast_comp_symm (w : List (Fin 2)) :
    (w.map (Fin.cast maxImageLen_fibonacci.symm)).map (Fin.cast maxImageLen_fibonacci) = w := by
  rw [List.map_map, show Fin.cast maxImageLen_fibonacci ∘ Fin.cast maxImageLen_fibonacci.symm =
    _root_.id by funext x; ext; simp, List.map_id]

private lemma map_finCast_symm_comp (w : List (Fin fibonacci.maxImageLen)) :
    (w.map (Fin.cast maxImageLen_fibonacci)).map (Fin.cast maxImageLen_fibonacci.symm) = w := by
  rw [List.map_map, show Fin.cast maxImageLen_fibonacci.symm ∘ Fin.cast maxImageLen_fibonacci =
    _root_.id by funext x; ext; simp, List.map_id]

private lemma prefix_map_finCast_iff {d₁ d₂ : ℕ} (h : d₁ = d₂) {p u : List (Fin d₁)} :
    p.map (Fin.cast h) <+: u.map (Fin.cast h) ↔ p <+: u := by
  subst h; simp

private lemma infix_map_finCast_iff {d₁ d₂ : ℕ} (h : d₁ = d₂) {p u : List (Fin d₁)} :
    p.map (Fin.cast h) <:+: u.map (Fin.cast h) ↔ p <:+: u := by
  subst h; simp

private lemma repWithPeriod_congr_period {A : Type*} [Fintype A] {η : WordMorphism A}
    (hη : η.IsSubstitution) {u : ℤ → A} {p₁ p₂ : ℕ} (hp : p₁ = p₂)
    (hu₁ : IsTwoSidedPeriod η u p₁) (hu₂ : IsTwoSidedPeriod η u p₂)
    (hseed : IsGrowingSeed η u) (n : ℤ) :
    repWithPeriod hη p₁ hu₁ hseed n = repWithPeriod hη p₂ hu₂ hseed n := by
  subst hp
  rfl

private lemma not_infix_pair_cons_of_ne {α : Type*} {a b : α} (hab : a ≠ b) (v : List α) :
    ¬ ([b, b] <:+: (a :: v)) ↔ ¬ ([b, b] <:+: v) := by
  constructor
  · intro h ⟨s, t, hst⟩
    exact h ⟨a :: s, t, by simp [hst]⟩
  · intro h ⟨s, t, hst⟩
    cases s with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
      exact hab hst.1.symm
    | cons _ s' =>
      simp only [List.cons_append, List.cons.injEq] at hst
      exact h ⟨s', t, hst.2⟩

private lemma not_infix_pair_cons_self {α : Type*} (b : α) (v : List α) :
    ¬ ([b, b] <:+: (b :: v)) ↔ ¬ ([b] <+: v) ∧ ¬ ([b, b] <:+: v) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩
      exact h ⟨[], t, by simp [ht]⟩
    · rintro ⟨s, t, hst⟩
      exact h ⟨b :: s, t, by simp [hst]⟩
  · rintro ⟨hp, hi⟩ ⟨s, t, hst⟩
    cases s with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at hst
      exact hp ⟨t, hst⟩
    | cons _ s' =>
      simp only [List.cons_append, List.cons.injEq] at hst
      exact hi ⟨s', t, hst.2⟩

/-- Unique existence of the two-sided Fibonacci word `γ` of period `2` with seed `b | a`
(`true | false`). -/
theorem existsUnique_gammaFib :
    ∃! u : ℤ → Bool, IsTwoSidedPeriod fibonacci u 2 ∧ u (-1) = true ∧ u 0 = false := by
  refine existsUnique_twoSidedPeriod_of_seed isSubstitution_fibonacci.nonErasing (by decide)
    isGrowingLetter_fibonacci_false isGrowingLetter_fibonacci_true ?_ ?_
  · exact ⟨[true, false], rfl⟩
  · exact ⟨[false], rfl⟩

/-- Any two-sided period-`2` point of `WordMorphism.fibonacci` with `γ (-1) = true` has minimal
two-sided period `2`. -/
theorem twoSidedPeriod_fib_eq_two {γ : ℤ → Bool}
    (hper : IsTwoSidedPeriodic fibonacci γ) (h2 : IsTwoSidedPeriod fibonacci γ 2)
    (h1 : γ (-1) = true) : twoSidedPeriod fibonacci hper = 2 := by
  have hpos := twoSidedPeriod_pos fibonacci hper
  have hle := twoSidedPeriod_le fibonacci hper h2
  have hne1 : ¬ IsTwoSidedPeriod fibonacci γ 1 := by
    intro hp1
    have hsuf := hp1.left.suffix_pow
    change [γ (-1)] <:+ (fibonacci.pow 1).mapLetter (γ (-1)) at hsuf
    rw [h1, pow_one, fibonacci_mapLetter] at hsuf
    exact absurd hsuf (by decide)
  have hne : twoSidedPeriod fibonacci hper ≠ 1 := fun heq ↦
    hne1 (heq ▸ isTwoSidedPeriod_twoSidedPeriod fibonacci hper)
  omega

private lemma letterAutomaton_fibonacci_evalFrom_isSome (x : Bool)
    (v : List (Fin fibonacci.maxImageLen)) :
    (((letterAutomaton fibonacci x).evalFrom (some false) v).isSome ↔
      ¬ ([digitOne isSubstitution_fibonacci, digitOne isSubstitution_fibonacci] <:+: v)) ∧
    (((letterAutomaton fibonacci x).evalFrom (some true) v).isSome ↔
      ¬ ([digitOne isSubstitution_fibonacci] <+: v) ∧
        ¬ ([digitOne isSubstitution_fibonacci, digitOne isSubstitution_fibonacci] <:+: v)) := by
  induction v with
  | nil => simp
  | cons d v ih =>
    rcases fin_fib_cases d with rfl | rfl
    · have hs0 : (letterAutomaton fibonacci x).step false (digitZero isSubstitution_fibonacci) =
          some false := by
        simp [letterAutomaton_step, fibonacci_mapLetter]
      have hs1 : (letterAutomaton fibonacci x).step true (digitZero isSubstitution_fibonacci) =
          some false := by
        simp [letterAutomaton_step, fibonacci_mapLetter]
      have hne : digitZero isSubstitution_fibonacci ≠ digitOne isSubstitution_fibonacci :=
        digitZero_ne_digitOne isSubstitution_fibonacci
      rw [PartialDFA.evalFrom_some_cons, hs0, PartialDFA.evalFrom_some_cons, hs1,
        not_infix_pair_cons_of_ne hne, ih.1]
      refine ⟨Iff.rfl, ?_⟩
      constructor
      · intro h
        refine ⟨?_, h⟩
        rintro ⟨t, ht⟩
        exact hne (List.cons.inj ht).1.symm
      · rintro ⟨_, h⟩; exact h
    · have hs0 : (letterAutomaton fibonacci x).step false (digitOne isSubstitution_fibonacci) =
          some true := by
        simp [letterAutomaton_step, fibonacci_mapLetter]
      have hs1 : (letterAutomaton fibonacci x).step true (digitOne isSubstitution_fibonacci) =
          none := by
        simp [letterAutomaton_step, fibonacci_mapLetter]
      rw [PartialDFA.evalFrom_some_cons, hs0, PartialDFA.evalFrom_some_cons, hs1,
        PartialDFA.evalFrom_none, not_infix_pair_cons_self, ih.2]
      refine ⟨Iff.rfl, ?_⟩
      simp

/-- Characterization of `(twoSidedAutomaton fibonacci true false).accepts`:
exactly the nonempty words without two consecutive `1`s (`D^+ \ D^* 11 D^*`). -/
theorem accepts_twoSidedAutomaton_fibonacci :
    (twoSidedAutomaton fibonacci true false).accepts =
      { w : List (Fin fibonacci.maxImageLen) |
        w ≠ [] ∧
        ¬ ([digitOne isSubstitution_fibonacci, digitOne isSubstitution_fibonacci] <:+: w) } := by
  ext w
  change w ∈ (twoSidedAutomaton fibonacci true false).accepts ↔
    w ≠ [] ∧ ¬ ([digitOne isSubstitution_fibonacci, digitOne isSubstitution_fibonacci] <:+: w)
  rw [mem_accepts_twoSidedAutomaton_iff fibonacci isSubstitution_fibonacci]
  have hacc0 : ∀ v : List (Fin fibonacci.maxImageLen),
      v ∈ (letterAutomaton fibonacci false).accepts ↔
        ¬ ([digitOne isSubstitution_fibonacci, digitOne isSubstitution_fibonacci] <:+: v) := by
    intro v
    rw [mem_accepts_letterAutomaton_iff, PartialDFA.eval_def, letterAutomaton_start]
    exact (letterAutomaton_fibonacci_evalFrom_isSome false v).1
  have hacc1 : ∀ v : List (Fin fibonacci.maxImageLen),
      v ∈ (letterAutomaton fibonacci true).accepts ↔
        ¬ ([digitOne isSubstitution_fibonacci] <+: v) ∧
        ¬ ([digitOne isSubstitution_fibonacci, digitOne isSubstitution_fibonacci] <:+: v) := by
    intro v
    rw [mem_accepts_letterAutomaton_iff, PartialDFA.eval_def, letterAutomaton_start]
    exact (letterAutomaton_fibonacci_evalFrom_isSome true v).2
  constructor
  · rintro ⟨v, ⟨rfl, hv⟩ | ⟨rfl, hv⟩⟩
    · refine ⟨by simp, ?_⟩
      rw [not_infix_pair_cons_of_ne (digitZero_ne_digitOne isSubstitution_fibonacci)]
      exact (hacc0 v).mp hv
    · refine ⟨by simp, ?_⟩
      rw [not_infix_pair_cons_self]
      exact (hacc1 v).mp hv
  · rintro ⟨hne, h11⟩
    rcases w with _ | ⟨d, v⟩
    · exact absurd rfl hne
    · rcases fin_fib_cases d with rfl | rfl
      · rw [not_infix_pair_cons_of_ne (digitZero_ne_digitOne isSubstitution_fibonacci)] at h11
        exact ⟨v, Or.inl ⟨rfl, (hacc0 v).mpr h11⟩⟩
      · rw [not_infix_pair_cons_self] at h11
        exact ⟨v, Or.inr ⟨rfl, (hacc1 v).mpr h11⟩⟩

/-- Cast version of `accepts_twoSidedAutomaton_fibonacci` over `Fin 2`. -/
theorem map_accepts_twoSidedAutomaton_fibonacci :
    (fun w : List (Fin fibonacci.maxImageLen) ↦ w.map (Fin.cast maxImageLen_fibonacci)) ''
        (twoSidedAutomaton fibonacci true false).accepts =
      { w : List (Fin 2) | w ≠ [] ∧ ¬ ([1, 1] <:+: w) } := by
  ext w
  simp only [Set.mem_image, accepts_twoSidedAutomaton_fibonacci]
  rw [show (w ∈ ({ u : List (Fin 2) | u ≠ [] ∧ ¬ ([1, 1] <:+: u) } : Set (List (Fin 2))) ↔
      w ≠ [] ∧ ¬ ([1, 1] <:+: w)) from Iff.rfl]
  have hmem : ∀ u : List (Fin fibonacci.maxImageLen),
      (u ∈ ({ v : List (Fin fibonacci.maxImageLen) |
        v ≠ [] ∧ ¬ ([digitOne isSubstitution_fibonacci,
          digitOne isSubstitution_fibonacci] <:+: v) } :
          Language (Fin fibonacci.maxImageLen)) ↔
        u ≠ [] ∧ ¬ ([digitOne isSubstitution_fibonacci,
          digitOne isSubstitution_fibonacci] <:+: u)) := fun _ ↦ Iff.rfl
  simp_rw [hmem]
  constructor
  · rintro ⟨u, ⟨hu_ne, hu11⟩, rfl⟩
    refine ⟨by simp [hu_ne], ?_⟩
    have heq : ([1, 1] : List (Fin 2)) =
        [digitOne isSubstitution_fibonacci, digitOne isSubstitution_fibonacci].map
          (Fin.cast maxImageLen_fibonacci) := by
      simp [finCast_digitOne]
    rw [heq, infix_map_finCast_iff maxImageLen_fibonacci]
    exact hu11
  · rintro ⟨hw_ne, hw11⟩
    refine ⟨w.map (Fin.cast maxImageLen_fibonacci.symm), ⟨by simp [hw_ne], ?_⟩,
      map_finCast_comp_symm w⟩
    have heq : [digitOne isSubstitution_fibonacci, digitOne isSubstitution_fibonacci] =
        ([1, 1] : List (Fin 2)).map (Fin.cast maxImageLen_fibonacci.symm) := by
      simp [finCast_symm_one]
    rw [heq, infix_map_finCast_iff maxImageLen_fibonacci.symm]
    exact hw11

/-- Neutral minimum word `W_min = [0, 0]` for Fibonacci at `p = 2`. -/
theorem wMin_fibonacci :
    wMin fibonacci isSubstitution_fibonacci.nonErasing 2 (by decide) false =
      [digitZero isSubstitution_fibonacci, digitZero isSubstitution_fibonacci] := by
  rw [wMin_eq_replicate isSubstitution_fibonacci 2 (by decide) false]
  rfl

/-- Neutral maximum word `W_max = [0, 1]` for Fibonacci at `p = 2` and seed `true` (`b`). -/
theorem wMax_fibonacci :
    wMax fibonacci isSubstitution_fibonacci.nonErasing 2 (by decide) true =
      [digitZero isSubstitution_fibonacci, digitOne isSubstitution_fibonacci] := by
  let seq : Fin 2 → List Bool × Bool := ![([false], true), ([], false)]
  have hseq : fibonacci.IsLetterAdmissibleSeq true seq := by
    refine isLetterAdmissibleSeq_iff.mpr ⟨isAdmissibleSeq_iff.mpr fun i hi ↦ ?_, fun _ ↦ ?_⟩
    · fin_cases i
      · exact ⟨[], rfl⟩
      · simp at hi
    · exact ⟨[], rfl⟩
  have hiter : fibonacci.iterWord true 2 = [false, true] := rfl
  have hsum : fibonacci.admissibleLengthSum seq = (fibonacci.iterWord true 2).length - 1 := by
    rw [hiter]
    simp [admissibleLengthSum_def, seq]
  rw [wMax_def, tail_eq_admissibleDigits_of_sum_eq fibonacci 2 (by decide) true _ _ hseq hsum]
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [length_admissibleDigits] at hj
  interval_cases j <;> exact Fin.ext (by simp [seq])

private lemma eq_repFc_of_fib_period_two {γ : ℤ → Bool}
    (hγ2 : IsTwoSidedPeriod fibonacci γ 2) (hγ_neg1 : γ (-1) = true) (hγ_0 : γ 0 = false) :
    have hseed : IsGrowingSeed fibonacci γ := by
      rw [isGrowingSeed_iff, hγ_neg1, hγ_0]
      exact ⟨isGrowingLetter_fibonacci_true, isGrowingLetter_fibonacci_false⟩
    (fun n ↦ (repWithPeriod isSubstitution_fibonacci 2 hγ2 hseed n).map
      (Fin.cast maxImageLen_fibonacci)) = repFc := by
  intro hseed
  let hψ := isSubstitution_fibonacci
  let hmax := maxImageLen_fibonacci
  let f : ℤ → List (Fin 2) := fun n ↦
    (repWithPeriod hψ 2 hγ2 hseed n).map (Fin.cast hmax)
  have hf_mono : ∀ ⦃m n : ℤ⦄, m < n → complementLT (le_refl 2) (f m) (f n) := fun m n hmn ↦
    (complementLT_map_finCast hmax hψ.two_le_maxImageLen (le_refl 2)).mp
      (repWithPeriod_strictMono hψ 2 hγ2 hseed hmn)
  have hf_zero : f 0 = [0] := by
    simp [f, repWithPeriod_zero, finCast_digitZero]
  have hrange_f : Set.range f = langFc := by
    ext w
    have hinv : w ∈ Set.range f ↔
        w.map (Fin.cast hmax.symm) ∈ Set.range (repWithPeriod hψ 2 hγ2 hseed) := by
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨n, (map_finCast_symm_comp (repWithPeriod hψ 2 hγ2 hseed n)).symm⟩
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 := congrArg (List.map (Fin.cast hmax)) hn
        exact h1.trans (map_finCast_comp_symm w)
    rw [hinv, mem_range_repWithPeriod_iff hψ 2 hγ2 hseed, mem_langFc_iff]
    dsimp only
    rw [hγ_neg1, hγ_0, wMin_fibonacci, wMax_fibonacci, accepts_twoSidedAutomaton_fibonacci]
    change (∃ ℓ : ℕ, (w.map (Fin.cast hmax.symm)).length = ℓ * 2 + 1) ∧
        (w.map (Fin.cast hmax.symm) ≠ [] ∧
          ¬ ([digitOne hψ, digitOne hψ] <:+: w.map (Fin.cast hmax.symm))) ∧
        ¬ ([digitZero hψ, digitZero hψ, digitZero hψ] <+: w.map (Fin.cast hmax.symm)) ∧
        ¬ ([digitOne hψ, digitZero hψ, digitOne hψ] <+: w.map (Fin.cast hmax.symm)) ↔
      Odd w.length ∧ ¬ ([1, 1] <:+: w) ∧ ¬ ([0, 0, 0] <+: w) ∧ ¬ ([1, 0, 1] <+: w)
    have hodd : (∃ ℓ : ℕ, (w.map (Fin.cast hmax.symm)).length = ℓ * 2 + 1) ↔ Odd w.length := by
      simp only [List.length_map, Odd]
      constructor
      · rintro ⟨ℓ, hℓ⟩; exact ⟨ℓ, by omega⟩
      · rintro ⟨ℓ, hℓ⟩; exact ⟨ℓ, by omega⟩
    have hne_u : (w.map (Fin.cast hmax.symm) ≠ []) ↔ w ≠ [] := by simp
    have h11_inf : ([digitOne hψ, digitOne hψ] <:+: w.map (Fin.cast hmax.symm)) ↔
        ([1, 1] <:+: w) := by
      have heq : ([digitOne hψ, digitOne hψ] : List (Fin fibonacci.maxImageLen)) =
          ([1, 1] : List (Fin 2)).map (Fin.cast hmax.symm) := by
        simp [finCast_symm_one]
      rw [heq, infix_map_finCast_iff hmax.symm]
    have h000_u : ([digitZero hψ, digitZero hψ, digitZero hψ] <+: w.map (Fin.cast hmax.symm)) ↔
        ([0, 0, 0] <+: w) := by
      have heq : ([digitZero hψ, digitZero hψ, digitZero hψ] : List (Fin fibonacci.maxImageLen)) =
          ([0, 0, 0] : List (Fin 2)).map (Fin.cast hmax.symm) := by
        simp [Fin.ext_iff]
      rw [heq, prefix_map_finCast_iff hmax.symm]
    have h101_u : ([digitOne hψ, digitZero hψ, digitOne hψ] <+: w.map (Fin.cast hmax.symm)) ↔
        ([1, 0, 1] <+: w) := by
      have heq : ([digitOne hψ, digitZero hψ, digitOne hψ] : List (Fin fibonacci.maxImageLen)) =
          ([1, 0, 1] : List (Fin 2)).map (Fin.cast hmax.symm) := by
        simp [finCast_symm_one, Fin.ext_iff]
      rw [heq, prefix_map_finCast_iff hmax.symm]
    rw [hodd, hne_u, h11_inf, h000_u, h101_u]
    constructor
    · rintro ⟨ho, ⟨_, h11⟩, h000, h101⟩
      exact ⟨ho, h11, h000, h101⟩
    · rintro ⟨ho, h11, h000, h101⟩
      have hne : w ≠ [] := by intro hw0; subst hw0; simp at ho
      exact ⟨ho, ⟨hne, h11⟩, h000, h101⟩
  exact eq_of_strictMono_range_zero (complementLT_irrefl (le_refl 2))
    (complementLT_trans (le_refl 2)) hf_mono repFc_strictMono
    (hrange_f.trans range_repFc.symm) (hf_zero.trans repFc_zero.symm)

/-- Period-`2` identification with `repFc`: for any two-sided period-`2` point `γ` of
`WordMorphism.fibonacci` with seed `b | a` (`γ (-1) = true`, `γ 0 = false`), `repWithPeriod`
coincides with `repFc`. -/
theorem repWithPeriod_fib_eq_repFc {γ : ℤ → Bool}
    (hγ : IsTwoSidedPeriod fibonacci γ 2 ∧ γ (-1) = true ∧ γ 0 = false) :
    have hseed : IsGrowingSeed fibonacci γ := by
      rw [isGrowingSeed_iff, hγ.2.1, hγ.2.2]
      exact ⟨isGrowingLetter_fibonacci_true, isGrowingLetter_fibonacci_false⟩
    (fun n ↦ (repWithPeriod isSubstitution_fibonacci 2 hγ.1 hseed n).map
      (Fin.cast maxImageLen_fibonacci)) = repFc :=
  eq_repFc_of_fib_period_two hγ.1 hγ.2.1 hγ.2.2

/-- Canonical identification with `repFc`: for any two-sided period-`2` point `γ` of
`WordMorphism.fibonacci` with seed `b | a` (`γ (-1) = true`, `γ 0 = false`),
`twoSidedPeriod = 2` and `rep` coincides with `repFc`. -/
theorem rep_fib_eq_repFc {γ : ℤ → Bool}
    (hγ : IsTwoSidedPeriod fibonacci γ 2 ∧ γ (-1) = true ∧ γ 0 = false) :
    have hseed : IsGrowingSeed fibonacci γ := by
      rw [isGrowingSeed_iff, hγ.2.1, hγ.2.2]
      exact ⟨isGrowingLetter_fibonacci_true, isGrowingLetter_fibonacci_false⟩
    (fun n ↦ (rep isSubstitution_fibonacci
      (by rw [isTwoSidedPeriodic_def]; exact ⟨2, hγ.1⟩) hseed n).map
      (Fin.cast maxImageLen_fibonacci)) = repFc := by
  intro hseed
  let hper : IsTwoSidedPeriodic fibonacci γ := by
    rw [isTwoSidedPeriodic_def]
    exact ⟨2, hγ.1⟩
  have hp : twoSidedPeriod fibonacci hper = 2 :=
    twoSidedPeriod_fib_eq_two hper hγ.1 hγ.2.1
  have hrep : (fun n ↦ (rep isSubstitution_fibonacci hper hseed n).map
        (Fin.cast maxImageLen_fibonacci)) =
      (fun n ↦ (repWithPeriod isSubstitution_fibonacci 2 hγ.1 hseed n).map
        (Fin.cast maxImageLen_fibonacci)) := by
    funext n
    rw [rep_def, repWithPeriod_congr_period isSubstitution_fibonacci hp
      (isTwoSidedPeriod_twoSidedPeriod fibonacci hper) hγ.1]
  rw [hrep]
  exact repWithPeriod_fib_eq_repFc hγ

/-- Identification of `rep` for `gammaFib` with `repFc`. -/
theorem rep_gammaFib_eq_repFc :
    (fun n ↦ (rep isSubstitution_fibonacci isTwoSidedPeriodic_gammaFib
      isGrowingSeed_gammaFib n).map (Fin.cast maxImageLen_fibonacci)) = repFc :=
  rep_fib_eq_repFc ⟨isTwoSidedPeriod_gammaFib, gammaFib_neg_one, gammaFib_zero⟩

end Prop9_2

end Papers.arxiv_2302_14481
