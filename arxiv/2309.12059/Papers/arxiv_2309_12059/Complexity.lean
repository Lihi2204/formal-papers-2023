module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anantha Padmanabha, Luc Segoufin, Cristina
   Sirangelo, "A Dichotomy in the Complexity of Consistent Query Answering for Two Atom Queries
   With Self-Join", arXiv:2309.12059, https://arxiv.org/abs/2309.12059, DOI:
   https://doi.org/10.1145/3651137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12059.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Complexity membership theorems for `certain(q)` and `Cert_k`

This file proves the core data-complexity membership results from `arXiv:2309.12059` under the
canonical binary Turing-machine encoding `encDB`:

## Main results

* `certain_mem_coNP`: for every two-atom query `q`, `CertainLang q ∈ coNP (encDB S.arity)`.
* `certain_mem_P_of_redundant`: if `¬NonRedundant q` (i.e., `q` is equivalent over consistent
  databases to a single atom), then `CertainLang q ∈ P (encDB S.arity)`.
* `certK_mem_P`: for every fixed query `q` and fixed `k : ℕ`, `CertKLang q k ∈ P (encDB S.arity)`.
-/

public section

namespace Papers.arxiv_2309_12059

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Boolean checkers for facts, keys, and queries -/

/-- Conjunction of a Boolean predicate over `Fin n`. -/
@[expose] def natFinAll : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f =>
    f ⟨n, Nat.lt_succ_self n⟩ && natFinAll n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

theorem natFinAll_eq_true_iff : ∀ {n : ℕ} {f : Fin n → Bool},
    natFinAll n f = true ↔ ∀ i : Fin n, f i = true
  | 0, _ => by simp [natFinAll]
  | n + 1, f => by
    simp only [natFinAll, Bool.and_eq_true, natFinAll_eq_true_iff]
    constructor
    · rintro ⟨hn, hprev⟩ i
      by_cases hi : i.1 = n
      · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
        exact this ▸ hn
      · exact hprev ⟨i.1, by omega⟩
    · intro h
      exact ⟨h ⟨n, Nat.lt_succ_self n⟩, fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩⟩

theorem computableInPolyTime_natFinAll {α : Type} {encIn : α ↪ List Bool} :
    ∀ {n : ℕ} {f : α → Fin n → Bool},
      (∀ i, ComputableInPolyTime (fun a => f a i) encIn encBool) →
      ComputableInPolyTime (fun a => natFinAll n (f a)) encIn encBool
  | 0, _, _ => by
    simp only [natFinAll]
    fun_prop
  | n + 1, f, hf => by
    simp only [natFinAll]
    have h1 := hf ⟨n, Nat.lt_succ_self n⟩
    have h2 := computableInPolyTime_natFinAll (n := n)
      (f := fun a i => f a ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (fun i => hf ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    fun_prop

/-- Boolean equality test on `ℕ`-valued facts of arity `k`. -/
@[expose] def factEqBool {k : ℕ} (a b : Fact ℕ k) : Bool :=
  natFinAll k fun i => decide (a i = b i)

theorem factEqBool_eq_true_iff {k : ℕ} {a b : Fact ℕ k} :
    factEqBool a b = true ↔ a = b := by
  simp [factEqBool, natFinAll_eq_true_iff, funext_iff]

theorem computableInPolyTime_factEqBool (k : ℕ) :
    ComputableInPolyTime (fun p : Fact ℕ k × Fact ℕ k => factEqBool p.1 p.2)
      (encPair (encFact k) (encFact k)) encBool := by
  unfold factEqBool
  refine computableInPolyTime_natFinAll fun i => ?_
  have h1 : ComputableInPolyTime (fun p : Fact ℕ k × Fact ℕ k => p.1 i)
      (encPair (encFact k) (encFact k)) encNat :=
    (ComputableInPolyTime.pi_apply encNat i).comp (ComputableInPolyTime.fst _ _)
  have h2 : ComputableInPolyTime (fun p : Fact ℕ k × Fact ℕ k => p.2 i)
      (encPair (encFact k) (encFact k)) encNat :=
    (ComputableInPolyTime.pi_apply encNat i).comp (ComputableInPolyTime.snd _ _)
  fun_prop

/-- Boolean key-equality test on `ℕ`-valued facts of schema `S`. -/
@[expose] def keyEqBool (S : Schema) (a b : Fact ℕ S.arity) : Bool :=
  natFinAll S.keyArity fun i =>
    decide (a ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ =
            b ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩)

theorem keyEqBool_eq_true_iff {S : Schema} {a b : Fact ℕ S.arity} :
    keyEqBool S a b = true ↔ KeyEq S a b := by
  simp [keyEqBool, natFinAll_eq_true_iff, keyEq_iff_bkey_eq, funext_iff, bkey_apply]

theorem computableInPolyTime_keyEqBool (S : Schema) :
    ComputableInPolyTime (fun p : Fact ℕ S.arity × Fact ℕ S.arity => keyEqBool S p.1 p.2)
      (encPair (encFact S.arity) (encFact S.arity)) encBool := by
  unfold keyEqBool
  refine computableInPolyTime_natFinAll fun i => ?_
  let j : Fin S.arity := ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩
  have h1 : ComputableInPolyTime (fun p : Fact ℕ S.arity × Fact ℕ S.arity => p.1 j)
      (encPair (encFact S.arity) (encFact S.arity)) encNat :=
    (ComputableInPolyTime.pi_apply encNat j).comp (ComputableInPolyTime.fst _ _)
  have h2 : ComputableInPolyTime (fun p : Fact ℕ S.arity × Fact ℕ S.arity => p.2 j)
      (encPair (encFact S.arity) (encFact S.arity)) encNat :=
    (ComputableInPolyTime.pi_apply encNat j).comp (ComputableInPolyTime.snd _ _)
  fun_prop

/-- Boolean single-atom matching test. -/
@[expose] def matchesAtomBool {S : Schema} (A : Atom S.arity) (a : Fact ℕ S.arity) : Bool :=
  natFinAll S.arity fun i => natFinAll S.arity fun j =>
    if A i = A j then decide (a i = a j) else true

theorem matchesAtomBool_eq_true_iff {S : Schema} {A : Atom S.arity} {a : Fact ℕ S.arity} :
    matchesAtomBool A a = true ↔ MatchesAtom A a := by
  rw [matchesAtom_iff]
  simp only [matchesAtomBool, natFinAll_eq_true_iff]
  constructor
  · intro h i j hij
    have := h i j
    simp only [hij, ↓reduceIte, decide_eq_true_eq] at this
    exact this
  · intro h i j
    split_ifs with hij
    · simp only [decide_eq_true_eq]
      exact h i j hij
    · rfl

theorem computableInPolyTime_matchesAtomBool {S : Schema} (A : Atom S.arity) :
    ComputableInPolyTime (matchesAtomBool A) (encFact S.arity) encBool := by
  unfold matchesAtomBool
  refine computableInPolyTime_natFinAll fun i => computableInPolyTime_natFinAll fun j => ?_
  by_cases hij : A i = A j
  · simp only [hij, ite_true]
    have h1 := ComputableInPolyTime.pi_apply (Index := Fin S.arity) encNat i
    have h2 := ComputableInPolyTime.pi_apply (Index := Fin S.arity) encNat j
    fun_prop
  · simp only [hij, ite_false]
    fun_prop

/-- Boolean ordered-pair matching test `q(a, b)`. -/
@[expose] def matchesPairBool {S : Schema} (q : Query S) (a b : Fact ℕ S.arity) : Bool :=
  matchesAtomBool q.atomA a &&
  matchesAtomBool q.atomB b &&
  natFinAll S.arity fun i => natFinAll S.arity fun j =>
    if q.atomA i = q.atomB j then decide (a i = b j) else true

theorem matchesPairBool_eq_true_iff {S : Schema} {q : Query S} {a b : Fact ℕ S.arity} :
    matchesPairBool q a b = true ↔ MatchesPair q a b := by
  rw [matchesPair_iff]
  simp only [matchesPairBool, Bool.and_eq_true, matchesAtomBool_eq_true_iff, matchesAtom_iff,
    natFinAll_eq_true_iff]
  constructor
  · rintro ⟨⟨hAA, hBB⟩, hAB⟩
    refine ⟨hAA, hBB, fun i j hij => ?_⟩
    have := hAB i j
    simp only [hij, ↓reduceIte, decide_eq_true_eq] at this
    exact this
  · rintro ⟨hAA, hBB, hAB⟩
    refine ⟨⟨hAA, hBB⟩, fun i j => ?_⟩
    split_ifs with hij
    · simp only [decide_eq_true_eq]
      exact hAB i j hij
    · rfl

theorem computableInPolyTime_matchesPairBool {S : Schema} (q : Query S) :
    ComputableInPolyTime (fun p : Fact ℕ S.arity × Fact ℕ S.arity => matchesPairBool q p.1 p.2)
      (encPair (encFact S.arity) (encFact S.arity)) encBool := by
  unfold matchesPairBool
  have hA : ComputableInPolyTime
      (fun p : Fact ℕ S.arity × Fact ℕ S.arity => matchesAtomBool q.atomA p.1)
      (encPair (encFact S.arity) (encFact S.arity)) encBool :=
    (computableInPolyTime_matchesAtomBool q.atomA).comp (ComputableInPolyTime.fst _ _)
  have hB : ComputableInPolyTime
      (fun p : Fact ℕ S.arity × Fact ℕ S.arity => matchesAtomBool q.atomB p.2)
      (encPair (encFact S.arity) (encFact S.arity)) encBool :=
    (computableInPolyTime_matchesAtomBool q.atomB).comp (ComputableInPolyTime.snd _ _)
  have hAB : ComputableInPolyTime
      (fun p : Fact ℕ S.arity × Fact ℕ S.arity =>
        natFinAll S.arity fun i => natFinAll S.arity fun j =>
          if q.atomA i = q.atomB j then decide (p.1 i = p.2 j) else true)
      (encPair (encFact S.arity) (encFact S.arity)) encBool := by
    refine computableInPolyTime_natFinAll fun i => computableInPolyTime_natFinAll fun j => ?_
    by_cases hij : q.atomA i = q.atomB j
    · simp only [hij, ite_true]
      have h1 : ComputableInPolyTime (fun p : Fact ℕ S.arity × Fact ℕ S.arity => p.1 i)
          (encPair (encFact S.arity) (encFact S.arity)) encNat :=
        (ComputableInPolyTime.pi_apply encNat i).comp (ComputableInPolyTime.fst _ _)
      have h2 : ComputableInPolyTime (fun p : Fact ℕ S.arity × Fact ℕ S.arity => p.2 j)
          (encPair (encFact S.arity) (encFact S.arity)) encNat :=
        (ComputableInPolyTime.pi_apply encNat j).comp (ComputableInPolyTime.snd _ _)
      fun_prop
    · simp only [hij, ite_false]
      fun_prop
  fun_prop

/-- Boolean unordered-pair matching test `q{a, b}`. -/
@[expose] def matchesUnordBool {S : Schema} (q : Query S) (a b : Fact ℕ S.arity) : Bool :=
  matchesPairBool q a b || matchesPairBool q b a

theorem matchesUnordBool_eq_true_iff {S : Schema} {q : Query S} {a b : Fact ℕ S.arity} :
    matchesUnordBool q a b = true ↔ MatchesUnord q a b := by
  simp [matchesUnordBool, matchesPairBool_eq_true_iff, matchesUnord_iff]

theorem computableInPolyTime_matchesUnordBool {S : Schema} (q : Query S) :
    ComputableInPolyTime (fun p : Fact ℕ S.arity × Fact ℕ S.arity => matchesUnordBool q p.1 p.2)
      (encPair (encFact S.arity) (encFact S.arity)) encBool := by
  unfold matchesUnordBool
  have h1 := computableInPolyTime_matchesPairBool q
  have h2 : ComputableInPolyTime
      (fun p : Fact ℕ S.arity × Fact ℕ S.arity => matchesPairBool q p.2 p.1)
      (encPair (encFact S.arity) (encFact S.arity)) encBool :=
    (computableInPolyTime_matchesPairBool q).comp
      ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.fst _ _))
  fun_prop

/-! ### `certain(q) ∈ coNP` -/

private def consistentBool (S : Schema) (r : List (Fact ℕ S.arity)) : Bool :=
  r.all fun a => r.all fun b => !(keyEqBool S a b) || factEqBool a b

private theorem consistentBool_eq_true_iff {S : Schema} {r : List (Fact ℕ S.arity)} :
    consistentBool S r = true ↔ Consistent S r.toFinset := by
  simp only [consistentBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, keyEqBool_eq_true_iff, factEqBool_eq_true_iff, consistent_iff,
    List.mem_toFinset]
  constructor
  · intro h a ha b hb hab
    rcases h a ha b hb with hne | heq
    · exact absurd hab hne
    · exact heq
  · intro h a ha b hb
    by_cases hab : KeyEq S a b
    · exact Or.inr (h a ha b hb hab)
    · exact Or.inl hab

private theorem computableInPolyTime_pairFactProj (S : Schema) :
    ComputableInPolyTime
      (fun p : (List (Fact ℕ S.arity) × Fact ℕ S.arity) × Fact ℕ S.arity => (p.1.2, p.2))
      (encPair (encPair (encDB S.arity) (encFact S.arity)) (encFact S.arity))
      (encPair (encFact S.arity) (encFact S.arity)) := by
  fun_prop

private theorem computableInPolyTime_consistentBool (S : Schema) :
    ComputableInPolyTime (consistentBool S) (encDB S.arity) encBool := by
  unfold consistentBool
  have hinner : ComputableInPolyTime
      (fun p : (List (Fact ℕ S.arity) × Fact ℕ S.arity) × Fact ℕ S.arity =>
        !(keyEqBool S p.1.2 p.2) || factEqBool p.1.2 p.2)
      (encPair (encPair (encDB S.arity) (encFact S.arity)) (encFact S.arity)) encBool := by
    have hk := (computableInPolyTime_keyEqBool S).comp (computableInPolyTime_pairFactProj S)
    have hf := (computableInPolyTime_factEqBool S.arity).comp (computableInPolyTime_pairFactProj S)
    fun_prop
  have hmid : ComputableInPolyTime
      (fun p : List (Fact ℕ S.arity) × Fact ℕ S.arity =>
        p.1.all fun b => !(keyEqBool S p.2 b) || factEqBool p.2 b)
      (encPair (encDB S.arity) (encFact S.arity)) encBool :=
    ComputableInPolyTime.allWithInput (ComputableInPolyTime.fst _ _) hinner
  exact ComputableInPolyTime.allWithInput ComputableInPolyTime.id' hmid

private def coversBool (S : Schema) (L r : List (Fact ℕ S.arity)) : Bool :=
  L.all fun a => r.any fun b => keyEqBool S a b

private theorem coversBool_eq_true_iff {S : Schema} {L r : List (Fact ℕ S.arity)} :
    coversBool S L r = true ↔ ∀ a ∈ L.toFinset, ∃ b ∈ r.toFinset, KeyEq S a b := by
  simp [coversBool, keyEqBool_eq_true_iff]

private theorem computableInPolyTime_coversBool (S : Schema) :
    ComputableInPolyTime (fun p : List (Fact ℕ S.arity) × List (Fact ℕ S.arity) =>
        coversBool S p.1 p.2)
      (encPair (encDB S.arity) (encDB S.arity)) encBool := by
  unfold coversBool
  have hinner : ComputableInPolyTime
      (fun p : ((List (Fact ℕ S.arity) × List (Fact ℕ S.arity)) × Fact ℕ S.arity) ×
          Fact ℕ S.arity => keyEqBool S p.1.2 p.2)
      (encPair (encPair (encPair (encDB S.arity) (encDB S.arity)) (encFact S.arity))
        (encFact S.arity)) encBool := by
    have hp : ComputableInPolyTime
        (fun p : ((List (Fact ℕ S.arity) × List (Fact ℕ S.arity)) × Fact ℕ S.arity) ×
            Fact ℕ S.arity => (p.1.2, p.2))
        (encPair (encPair (encPair (encDB S.arity) (encDB S.arity)) (encFact S.arity))
          (encFact S.arity))
        (encPair (encFact S.arity) (encFact S.arity)) := by fun_prop
    exact (computableInPolyTime_keyEqBool S).comp hp
  have hmid : ComputableInPolyTime
      (fun p : (List (Fact ℕ S.arity) × List (Fact ℕ S.arity)) × Fact ℕ S.arity =>
        p.1.2.any fun b => keyEqBool S p.2 b)
      (encPair (encPair (encDB S.arity) (encDB S.arity)) (encFact S.arity)) encBool :=
    ComputableInPolyTime.anyWithInput
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) hinner
  exact ComputableInPolyTime.allWithInput (ComputableInPolyTime.fst _ _) hmid

private def satisfiesBool {S : Schema} (q : Query S) (r : List (Fact ℕ S.arity)) : Bool :=
  r.any fun a => r.any fun b => matchesPairBool q a b

private theorem satisfiesBool_eq_true_iff {S : Schema} {q : Query S}
    {r : List (Fact ℕ S.arity)} :
    satisfiesBool q r = true ↔ Satisfies q r.toFinset := by
  simp [satisfiesBool, matchesPairBool_eq_true_iff, satisfies_iff]

private theorem computableInPolyTime_satisfiesBool {S : Schema} (q : Query S) :
    ComputableInPolyTime (satisfiesBool q) (encDB S.arity) encBool := by
  unfold satisfiesBool
  have hinner : ComputableInPolyTime
      (fun p : (List (Fact ℕ S.arity) × Fact ℕ S.arity) × Fact ℕ S.arity =>
        matchesPairBool q p.1.2 p.2)
      (encPair (encPair (encDB S.arity) (encFact S.arity)) (encFact S.arity)) encBool :=
    (computableInPolyTime_matchesPairBool q).comp (computableInPolyTime_pairFactProj S)
  have hmid : ComputableInPolyTime
      (fun p : List (Fact ℕ S.arity) × Fact ℕ S.arity =>
        p.1.any fun b => matchesPairBool q p.2 b)
      (encPair (encDB S.arity) (encFact S.arity)) encBool :=
    ComputableInPolyTime.anyWithInput (ComputableInPolyTime.fst _ _) hinner
  exact ComputableInPolyTime.anyWithInput ComputableInPolyTime.id' hmid

/-- For every two-atom query `q`, `certain(q)` is in `coNP` (`main.tex:364-365`). -/
theorem certain_mem_coNP {S : Schema} (q : Query S) :
    CertainLang q ∈ coNP (encDB S.arity) := by
  rw [mem_coNP]
  have hset : (CertainLang q)ᶜ =
      {L : List (Fact ℕ S.arity) | ∃ r : Finset (Fact ℕ S.arity),
        (∀ a ∈ r, a ∈ L) ∧ (IsRepair S L.toFinset r ∧ ¬Satisfies q r)} := by
    ext L
    simp only [Set.mem_compl_iff, mem_certainLang_iff, Set.mem_ofPred_eq, certain_iff]
    push Not
    constructor
    · rintro ⟨r, hr, hnsat⟩
      exact ⟨r, fun a ha => List.mem_toFinset.mp ((isRepair_iff.mp hr).1 ha), hr, hnsat⟩
    · rintro ⟨r, -, hr, hnsat⟩
      exact ⟨r, hr, hnsat⟩
  rw [hset]
  let check : List (Fact ℕ S.arity) × List (Fact ℕ S.arity) → Bool :=
    fun p => consistentBool S p.2 && coversBool S p.1 p.2 && !(satisfiesBool q p.2)
  have hcheck : ComputableInPolyTime check
      (encWithEntries (encDB S.arity) (encFact S.arity)) encBool := by
    have hcon := (computableInPolyTime_consistentBool S).comp
      (ComputableInPolyTime.snd (encDB S.arity) (encDB S.arity))
    have hcov := computableInPolyTime_coversBool S
    have hsat := (computableInPolyTime_satisfiesBool q).comp
      (ComputableInPolyTime.snd (encDB S.arity) (encDB S.arity))
    change ComputableInPolyTime
      (fun p : List (Fact ℕ S.arity) × List (Fact ℕ S.arity) =>
        consistentBool S p.2 && coversBool S p.1 p.2 && !(satisfiesBool q p.2))
      (encPair (encDB S.arity) (encDB S.arity)) encBool
    fun_prop
  refine mem_NP_of_subsetWitness ComputableInPolyTime.id' hcheck ?_
  intro L r _ hrsub
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    consistentBool_eq_true_iff, coversBool_eq_true_iff, satisfiesBool_eq_true_iff, isRepair_iff]
  have hsub : r.toFinset ⊆ L.toFinset := by
    intro a ha
    exact List.mem_toFinset.mpr (hrsub a (List.mem_toFinset.mp ha))
  tauto

/-! ### Polynomial-time decidability for redundant / 1-atom-equivalent queries -/

private theorem mem_P_exists_block_forall {S : Schema} {pred : Fact ℕ S.arity → Bool}
    (hpred : ComputableInPolyTime pred (encFact S.arity) encBool) :
    {L : List (Fact ℕ S.arity) |
      ∃ a ∈ L.toFinset, ∀ b ∈ L.toFinset, KeyEq S a b → pred b = true} ∈ P (encDB S.arity) := by
  let dec : List (Fact ℕ S.arity) → Bool :=
    fun L => L.any fun a => L.all fun b => !(keyEqBool S a b) || pred b
  rw [mem_P]
  refine ⟨dec, ?_, fun L => ?_⟩
  · have hinner : ComputableInPolyTime
        (fun p : (List (Fact ℕ S.arity) × Fact ℕ S.arity) × Fact ℕ S.arity =>
          !(keyEqBool S p.1.2 p.2) || pred p.2)
        (encPair (encPair (encDB S.arity) (encFact S.arity)) (encFact S.arity)) encBool := by
      have hk := (computableInPolyTime_keyEqBool S).comp (computableInPolyTime_pairFactProj S)
      have hPb := hpred.comp
        (ComputableInPolyTime.snd (encPair (encDB S.arity) (encFact S.arity)) (encFact S.arity))
      fun_prop
    have hmid : ComputableInPolyTime
        (fun p : List (Fact ℕ S.arity) × Fact ℕ S.arity =>
          p.1.all fun b => !(keyEqBool S p.2 b) || pred b)
        (encPair (encDB S.arity) (encFact S.arity)) encBool :=
      ComputableInPolyTime.allWithInput (ComputableInPolyTime.fst _ _) hinner
    exact ComputableInPolyTime.anyWithInput ComputableInPolyTime.id' hmid
  · simp only [Set.mem_ofPred_eq, dec, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, keyEqBool_eq_true_iff, List.mem_toFinset]
    constructor
    · rintro ⟨a, ha, hall⟩
      refine ⟨a, ha, fun b hb => ?_⟩
      by_cases hab : KeyEq S a b
      · exact Or.inr (hall b hb hab)
      · exact Or.inl hab
    · rintro ⟨a, ha, hall⟩
      refine ⟨a, ha, fun b hb hab => ?_⟩
      rcases hall b hb with hne | hPb
      · exact absurd hab hne
      · exact hPb

private theorem certain_iff_exists_block_forall {α : Type*} {S : Schema}
    {q : Query S} {D : Database α S.arity} {pred : Fact α S.arity → Prop}
    (hchar : ∀ r, Consistent S r → (Satisfies q r ↔ ∃ a ∈ r, pred a)) :
    Certain q D ↔ ∃ a ∈ D, ∀ b ∈ D, KeyEq S a b → pred b := by
  classical
  constructor
  · intro hcert
    by_contra hno
    push Not at hno
    choose pick hpickD hpickEq hpickNotP using hno
    let good : Database α S.arity := D.filter fun a => ¬pred a
    have hcov : ∀ a ∈ D, ∃ b ∈ good, KeyEq S a b := fun a ha =>
      ⟨pick a ha, Finset.mem_filter.mpr ⟨hpickD a ha, hpickNotP a ha⟩, hpickEq a ha⟩
    obtain ⟨r₀, -, hr₀rep⟩ := exists_repair_supset (D := good) (s := ∅)
      (Finset.empty_subset _) (fun _ h => absurd h (Finset.notMem_empty _))
    have hr₀ : IsRepair S D r₀ := by
      rw [isRepair_iff]
      refine ⟨((isRepair_iff.mp hr₀rep).1).trans (Finset.filter_subset _ _),
        (isRepair_iff.mp hr₀rep).2.1, fun a ha => ?_⟩
      obtain ⟨b, hbS, hab⟩ := hcov a ha
      obtain ⟨c, hcr₀, hbc⟩ := (isRepair_iff.mp hr₀rep).2.2 b hbS
      exact ⟨c, hcr₀, hab.trans hbc⟩
    obtain ⟨a, har₀, hPa⟩ := (hchar r₀ (isRepair_iff.mp hr₀).2.1).mp (hcert r₀ hr₀)
    exact (Finset.mem_filter.mp ((isRepair_iff.mp hr₀rep).1 har₀)).2 hPa
  · rintro ⟨a, haD, hall⟩ r hr
    rw [hchar r (isRepair_iff.mp hr).2.1]
    obtain ⟨b, hbr, hab⟩ := (isRepair_iff.mp hr).2.2 a haD
    exact ⟨b, hbr, hall b ((isRepair_iff.mp hr).1 hbr) hab⟩

/-- If `q` is redundant (equivalent over consistent databases to a single atom, `main.tex:375-382`),
then `certain(q)` is in `P`. -/
theorem certain_mem_P_of_redundant {S : Schema} {q : Query S} (hred : ¬NonRedundant q) :
    CertainLang q ∈ P (encDB S.arity) := by
  rw [nonRedundant_iff] at hred
  by_cases hkey : bkey S q.atomA = bkey S q.atomB
  · have heq : CertainLang q =
        {L : List (Fact ℕ S.arity) |
          ∃ a ∈ L.toFinset, ∀ b ∈ L.toFinset, KeyEq S a b → matchesPairBool q b b = true} := by
      ext L
      simp only [mem_certainLang_iff, Set.mem_ofPred_eq, matchesPairBool_eq_true_iff]
      refine certain_iff_exists_block_forall fun r hcon => ?_
      constructor
      · rintro ⟨a, ha, b, hb, ⟨μ, hA, hB⟩⟩
        have hab : KeyEq S a b := KeyEq.of_bkey_eq (funext fun i => by
          have hi := congrFun hkey i
          simp only [bkey_apply] at hi ⊢
          rw [← hA, ← hB, hi])
        have heqab : a = b := hcon a ha b hb hab
        subst heqab
        exact ⟨a, ha, μ, hA, hB⟩
      · rintro ⟨a, ha, haa⟩
        exact ⟨a, ha, a, ha, haa⟩
    rw [heq]
    have hdiag : ComputableInPolyTime (fun a : Fact ℕ S.arity => matchesPairBool q a a)
        (encFact S.arity) encBool :=
      (computableInPolyTime_matchesPairBool q).comp
        (ComputableInPolyTime.id'.prod ComputableInPolyTime.id')
    exact mem_P_exists_block_forall hdiag
  · by_cases hA : ∃ h : ℕ → ℕ, (∀ i, h (q.atomA i) = q.atomA i) ∧ (∀ i, h (q.atomB i) = q.atomA i)
    · rcases hA with ⟨h, hhA, hhB⟩
      have heq : CertainLang q =
          {L : List (Fact ℕ S.arity) |
            ∃ a ∈ L.toFinset, ∀ b ∈ L.toFinset, KeyEq S a b →
              matchesAtomBool q.atomA b = true} := by
        ext L
        simp only [mem_certainLang_iff, Set.mem_ofPred_eq, matchesAtomBool_eq_true_iff]
        refine certain_iff_exists_block_forall fun r _ => ?_
        constructor
        · rintro ⟨a, ha, _, _, ⟨μ, hμA, _⟩⟩
          exact ⟨a, ha, μ, hμA⟩
        · rintro ⟨a, ha, μ, hμA⟩
          exact ⟨a, ha, a, ha, μ ∘ h, fun i => by simp [hhA i, hμA i],
            fun i => by simp [hhB i, hμA i]⟩
      rw [heq]
      exact mem_P_exists_block_forall (computableInPolyTime_matchesAtomBool q.atomA)
    · have hB : ∃ h : ℕ → ℕ,
          (∀ i, h (q.atomA i) = q.atomB i) ∧ (∀ i, h (q.atomB i) = q.atomB i) := by
        by_contra hno
        exact hred ⟨hkey, hA, hno⟩
      rcases hB with ⟨h, hhA, hhB⟩
      have heq : CertainLang q =
          {L : List (Fact ℕ S.arity) |
            ∃ a ∈ L.toFinset, ∀ b ∈ L.toFinset, KeyEq S a b →
              matchesAtomBool q.atomB b = true} := by
        ext L
        simp only [mem_certainLang_iff, Set.mem_ofPred_eq, matchesAtomBool_eq_true_iff]
        refine certain_iff_exists_block_forall fun r _ => ?_
        constructor
        · rintro ⟨_, _, b, hb, ⟨μ, _, hμB⟩⟩
          exact ⟨b, hb, μ, hμB⟩
        · rintro ⟨b, hb, μ, hμB⟩
          exact ⟨b, hb, b, hb, μ ∘ h, fun i => by simp [hhA i, hμB i],
            fun i => by simp [hhB i, hμB i]⟩
      rw [heq]
      exact mem_P_exists_block_forall (computableInPolyTime_matchesAtomBool q.atomB)

/-! ### `CertKLang q k ∈ P` (greedy fixpoint algorithm `C_q^k`) -/

private def enumFactLists {α : Type*} (L : List α) : ℕ → List (List α)
  | 0 => [[]]
  | m + 1 =>
    let prev := enumFactLists L m
    prev ++ L.flatMap fun a => prev.map fun s => a :: s

private theorem nil_mem_enumFactLists {α : Type*} (L : List α) :
    ∀ m, [] ∈ enumFactLists L m
  | 0 => by simp [enumFactLists]
  | m + 1 => List.mem_append_left _ (nil_mem_enumFactLists L m)

private theorem enumFactLists_headD {α : Type*} (L : List α) :
    ∀ m, (enumFactLists L m).headD [] = []
  | 0 => rfl
  | m + 1 => by
    unfold enumFactLists
    have hne : enumFactLists L m ≠ [] := List.ne_nil_of_mem (nil_mem_enumFactLists L m)
    cases h : enumFactLists L m with
    | nil => exact absurd h hne
    | cons x xs =>
      have hx := enumFactLists_headD L m
      rw [h] at hx
      exact hx

private theorem length_enumFactLists_le {α : Type*} (L : List α) :
    ∀ m, (enumFactLists L m).length ≤ (L.length + 1) ^ m
  | 0 => by simp [enumFactLists]
  | m + 1 => by
    have ih := length_enumFactLists_le L m
    simp only [enumFactLists, List.length_append, List.length_flatMap, List.length_map,
      List.map_const', List.sum_replicate, smul_eq_mul]
    calc
      (enumFactLists L m).length + L.length * (enumFactLists L m).length
        = (L.length + 1) * (enumFactLists L m).length := by ring
      _ ≤ (L.length + 1) * (L.length + 1) ^ m := Nat.mul_le_mul_left _ ih
      _ = (L.length + 1) ^ (m + 1) := by ring

private theorem mem_enumFactLists_iff {α : Type*} {L : List α} :
    ∀ {m : ℕ} {s : List α},
      s ∈ enumFactLists L m ↔ s.length ≤ m ∧ ∀ a ∈ s, a ∈ L
  | 0, s => by
    cases s with
    | nil => simp [enumFactLists]
    | cons a s => simp [enumFactLists]
  | m + 1, s => by
    simp only [enumFactLists, List.mem_append, List.mem_flatMap, List.mem_map,
      mem_enumFactLists_iff]
    constructor
    · rintro (⟨hlen, hmem⟩ | ⟨a, haL, t, ⟨hlen, hmem⟩, rfl⟩)
      · exact ⟨Nat.le_succ_of_le hlen, hmem⟩
      · refine ⟨Nat.succ_le_succ hlen, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact haL
        · exact hmem x hxt
    · rintro ⟨hlen, hmem⟩
      cases s with
      | nil => exact Or.inl ⟨Nat.zero_le _, by simp⟩
      | cons a t =>
        exact Or.inr ⟨a, hmem a List.mem_cons_self, t,
          ⟨Nat.le_of_succ_le_succ hlen, fun x hx => hmem x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

private theorem computableInPolyTime_enumFactLists (d : ℕ) :
    ∀ m, ComputableInPolyTime (fun L : List (Fact ℕ d) => enumFactLists L m)
      (encDB d) (encList (encDB d))
  | 0 => by
    simp only [enumFactLists]
    exact ComputableInPolyTime.const [[]]
  | m + 1 => by
    have ih := computableInPolyTime_enumFactLists d m
    simp only [enumFactLists]
    fun_prop

private def allKSets (S : Schema) (k : ℕ) (L : List (Fact ℕ S.arity)) :
    List (List (Fact ℕ S.arity)) :=
  (enumFactLists L k).filter (consistentBool S)

private theorem computableInPolyTime_allKSets (S : Schema) (k : ℕ) :
    ComputableInPolyTime (allKSets S k) (encDB S.arity) (encList (encDB S.arity)) :=
  (ComputableInPolyTime.filter (computableInPolyTime_consistentBool S)).comp
    (computableInPolyTime_enumFactLists S.arity k)

private def listSubsetBool {d : ℕ} (s t : List (Fact ℕ d)) : Bool :=
  s.all fun a => t.any fun b => factEqBool a b

private theorem listSubsetBool_eq_true_iff {d : ℕ} {s t : List (Fact ℕ d)} :
    listSubsetBool s t = true ↔ s.toFinset ⊆ t.toFinset := by
  simp [listSubsetBool, factEqBool_eq_true_iff, Finset.subset_iff]

private theorem computableInPolyTime_listSubsetBool (d : ℕ) :
    ComputableInPolyTime (fun p : List (Fact ℕ d) × List (Fact ℕ d) => listSubsetBool p.1 p.2)
      (encPair (encDB d) (encDB d)) encBool := by
  unfold listSubsetBool
  have hinner : ComputableInPolyTime
      (fun p : ((List (Fact ℕ d) × List (Fact ℕ d)) × Fact ℕ d) × Fact ℕ d =>
        factEqBool p.1.2 p.2)
      (encPair (encPair (encPair (encDB d) (encDB d)) (encFact d)) (encFact d)) encBool := by
    have hp : ComputableInPolyTime
        (fun p : ((List (Fact ℕ d) × List (Fact ℕ d)) × Fact ℕ d) × Fact ℕ d => (p.1.2, p.2))
        (encPair (encPair (encPair (encDB d) (encDB d)) (encFact d)) (encFact d))
        (encPair (encFact d) (encFact d)) := by fun_prop
    exact (computableInPolyTime_factEqBool d).comp hp
  have hmid : ComputableInPolyTime
      (fun p : (List (Fact ℕ d) × List (Fact ℕ d)) × Fact ℕ d =>
        p.1.2.any fun b => factEqBool p.2 b)
      (encPair (encPair (encDB d) (encDB d)) (encFact d)) encBool :=
    ComputableInPolyTime.anyWithInput
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) hinner
  exact ComputableInPolyTime.allWithInput (ComputableInPolyTime.fst _ _) hmid

private def deltaStep {S : Schema} (L : List (Fact ℕ S.arity))
    (ks : List (List (Fact ℕ S.arity))) (mask : List Bool) : List Bool :=
  ks.zipIdx.map fun p =>
    mask.getD p.2 false ||
    L.any fun rep =>
      L.all fun u =>
        !(keyEqBool S rep u) ||
        (ks.zipIdx.any fun q => mask.getD q.2 false && listSubsetBool q.1 (u :: p.1))

private theorem length_deltaStep {S : Schema} (L : List (Fact ℕ S.arity))
    (ks : List (List (Fact ℕ S.arity))) (mask : List Bool) :
    (deltaStep L ks mask).length = ks.length := by
  simp [deltaStep]

private def deltaInit {S : Schema} (q : Query S) (ks : List (List (Fact ℕ S.arity))) :
    List Bool :=
  ks.map (satisfiesBool q)

private theorem length_deltaInit {S : Schema} (q : Query S) (ks : List (List (Fact ℕ S.arity))) :
    (deltaInit q ks).length = ks.length := by
  simp [deltaInit]

private def certKDecider {S : Schema} (q : Query S) (k : ℕ) (L : List (Fact ℕ S.arity)) : Bool :=
  let ks := allKSets S k L
  let finalMask := ((deltaStep L ks)^[ks.length]) (deltaInit q ks)
  finalMask.headD false

private theorem deltaStep_mono_bit {S : Schema} (L : List (Fact ℕ S.arity))
    (ks : List (List (Fact ℕ S.arity))) (mask : List Bool) {i : ℕ} (hi : i < ks.length)
    (h : mask.getD i false = true) :
    (deltaStep L ks mask).getD i false = true := by
  have hlen : i < (deltaStep L ks mask).length := by simpa [length_deltaStep] using hi
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [deltaStep, List.getElem_map, List.getElem_zipIdx, zero_add, Bool.or_eq_true]
  exact Or.inl h

private theorem deltaIter_sound {S : Schema} (q : Query S) (k : ℕ) (L : List (Fact ℕ S.arity)) :
    ∀ (t : ℕ) (i : ℕ) (hi : i < (allKSets S k L).length),
      (((deltaStep L (allKSets S k L))^[t]) (deltaInit q (allKSets S k L))).getD i false = true →
      DeltaK q k L.toFinset ((allKSets S k L)[i]).toFinset
  | 0, i, hi, hbit => by
    have hks_mem : (allKSets S k L)[i] ∈ allKSets S k L := List.getElem_mem hi
    rcases List.mem_filter.mp hks_mem with ⟨henum, hcon⟩
    rcases (mem_enumFactLists_iff.mp henum) with ⟨hlen, hmemL⟩
    have hisK : IsKSet S k L.toFinset ((allKSets S k L)[i]).toFinset :=
      ⟨fun a ha => List.mem_toFinset.mpr (hmemL a (List.mem_toFinset.mp ha)),
        (List.toFinset_card_le _).trans hlen, consistentBool_eq_true_iff.mp hcon⟩
    have hlen' : i < (deltaInit q (allKSets S k L)).length := by
      simpa [length_deltaInit] using hi
    rw [Function.iterate_zero_apply, List.getD_eq_getElem _ _ hlen'] at hbit
    simp only [deltaInit, List.getElem_map] at hbit
    exact DeltaK.base hisK (satisfiesBool_eq_true_iff.mp hbit)
  | t + 1, i, hi, hbit => by
    rw [Function.iterate_succ_apply'] at hbit
    set ks := allKSets S k L
    set prev := ((deltaStep L ks)^[t]) (deltaInit q ks)
    have hlen' : i < (deltaStep L ks prev).length := by simpa [length_deltaStep] using hi
    rw [List.getD_eq_getElem _ _ hlen'] at hbit
    simp only [deltaStep, List.getElem_map, List.getElem_zipIdx, zero_add, Bool.or_eq_true] at hbit
    rcases hbit with hprev | hstep
    · exact deltaIter_sound q k L t i hi hprev
    · have hks_mem : ks[i] ∈ allKSets S k L := List.getElem_mem hi
      rcases List.mem_filter.mp hks_mem with ⟨henum, hcon⟩
      rcases (mem_enumFactLists_iff.mp henum) with ⟨hlen, hmemL⟩
      have hisK : IsKSet S k L.toFinset (ks[i]).toFinset :=
        ⟨fun a ha => List.mem_toFinset.mpr (hmemL a (List.mem_toFinset.mp ha)),
          (List.toFinset_card_le _).trans hlen, consistentBool_eq_true_iff.mp hcon⟩
      rw [List.any_eq_true] at hstep
      rcases hstep with ⟨rep, hrepL, hall⟩
      refine DeltaK.step_of_exists (bkey S rep) hisK
        (Finset.mem_image.mpr ⟨rep, List.mem_toFinset.mpr hrepL, rfl⟩) ?_
      intro u huB
      rcases Finset.mem_filter.mp huB with ⟨huL, hukey⟩
      have hu := List.all_eq_true.mp hall u (List.mem_toFinset.mp huL)
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        keyEqBool_eq_true_iff] at hu
      rcases hu with hne | hany
      · exact absurd hukey.symm hne
      · rw [List.any_eq_true] at hany
        rcases hany with ⟨⟨s, j⟩, hsj, hbitsub⟩
        simp only [Bool.and_eq_true, listSubsetBool_eq_true_iff] at hbitsub
        have hj : j < ks.length := by
          have := (List.mem_zipIdx hsj).2.1
          omega
        have hs : ks[j] = s := by
          have := (List.mem_zipIdx hsj).2.2
          simpa using this.symm
        refine ⟨(ks[j]).toFinset, ?_, deltaIter_sound q k L t j hj hbitsub.1⟩
        rw [hs]
        simpa [List.toFinset_cons] using hbitsub.2

private theorem exists_index_of_isKSet {S : Schema} {k : ℕ} {L : List (Fact ℕ S.arity)}
    {K : Database ℕ S.arity} (hK : IsKSet S k L.toFinset K) :
    ∃ (i : ℕ) (hi : i < (allKSets S k L).length), ((allKSets S k L)[i]).toFinset = K := by
  let s := K.toList
  have hs_len : s.length ≤ k := by simpa [s] using hK.2.1
  have hs_mem : ∀ a ∈ s, a ∈ L := fun a ha =>
    List.mem_toFinset.mp (hK.1 (Finset.mem_toList.mp ha))
  have hs_fin : s.toFinset = K := Finset.toList_toFinset K
  have hs_con : consistentBool S s = true := consistentBool_eq_true_iff.mpr (hs_fin ▸ hK.2.2)
  have hs_in : s ∈ allKSets S k L :=
    List.mem_filter.mpr ⟨mem_enumFactLists_iff.mpr ⟨hs_len, hs_mem⟩, hs_con⟩
  obtain ⟨i, hi, his⟩ := List.getElem_of_mem hs_in
  exact ⟨i, hi, his.symm ▸ hs_fin⟩

private theorem list_count_true_eq_card_filter :
    ∀ (n : ℕ) (l : List Bool), l.length = n →
      l.count true = ((Finset.range n).filter fun i => l.getD i false = true).card
  | 0, l, hl => by
    cases l with
    | nil => simp
    | cons _ _ => simp at hl
  | n + 1, l, hl => by
    cases hrev : l.reverse with
    | nil =>
      have : l = [] := List.reverse_eq_nil_iff.mp hrev
      subst this; simp at hl
    | cons b rest =>
      have hl_eq : l = rest.reverse ++ [b] := by
        simpa [hrev] using (List.reverse_reverse l).symm
      have hrest_len : rest.reverse.length = n := by
        have : rest.reverse.length + 1 = n + 1 := by simpa [hl_eq] using hl
        omega
      rw [Finset.range_add_one, Finset.filter_insert]
      have hrest_eq : (Finset.range n).filter (fun i => l.getD i false = true) =
          (Finset.range n).filter (fun i => rest.reverse.getD i false = true) := by
        refine Finset.filter_congr fun i hi => ?_
        have hin : i < rest.reverse.length := hrest_len ▸ Finset.mem_range.mp hi
        have hin' : i < l.length := by rw [hl]; exact Nat.lt_succ_of_lt (Finset.mem_range.mp hi)
        rw [List.getD_eq_getElem _ _ hin', List.getD_eq_getElem _ _ hin]
        simp [hl_eq, List.getElem_append_left hin]
      have hlast : l.getD n false = b := by
        have hn : n < l.length := by omega
        rw [List.getD_eq_getElem _ _ hn]
        simp [hl_eq, hrest_len]
      rw [List.count_eq_countP, hl_eq, List.countP_append, ← List.count_eq_countP,
        list_count_true_eq_card_filter n rest.reverse hrest_len, ← hl_eq, hrest_eq, hlast]
      cases b <;> simp

private theorem deltaIter_fixpoint {S : Schema} (q : Query S) (k : ℕ)
    (L : List (Fact ℕ S.arity)) :
    let ks := allKSets S k L
    let m := ((deltaStep L ks)^[ks.length]) (deltaInit q ks)
    deltaStep L ks m = m := by
  intro ks m
  let f : List Bool → List Bool := deltaStep L ks
  let init := deltaInit q ks
  have hlen : ∀ t, ((f^[t]) init).length = ks.length := fun t => by
    cases t with
    | zero => exact length_deltaInit q ks
    | succ t => rw [Function.iterate_succ_apply']; exact length_deltaStep L ks _
  have hmono : ∀ t i, i < ks.length →
      ((f^[t]) init).getD i false = true → ((f^[t + 1]) init).getD i false = true := by
    intro t i hi h
    rw [Function.iterate_succ_apply']
    exact deltaStep_mono_bit L ks _ hi h
  have hcnt_le : ∀ t, ((f^[t]) init).count true ≤ ks.length := fun t =>
    List.count_le_length.trans (hlen t).le
  have hcnt_mono : ∀ t, ((f^[t]) init).count true ≤ ((f^[t + 1]) init).count true := by
    intro t
    rw [list_count_true_eq_card_filter _ _ (hlen t),
      list_count_true_eq_card_filter _ _ (hlen (t + 1))]
    refine Finset.card_le_card fun i hi => ?_
    rcases Finset.mem_filter.mp hi with ⟨hr, ht⟩
    exact Finset.mem_filter.mpr ⟨hr, hmono t i (Finset.mem_range.mp hr) ht⟩
  have heq_of_cnt : ∀ t, ((f^[t]) init).count true = ((f^[t + 1]) init).count true →
      (f^[t + 1]) init = (f^[t]) init := by
    intro t hcnt
    have hsub : ((Finset.range ks.length).filter fun i => ((f^[t]) init).getD i false = true) ⊆
        ((Finset.range ks.length).filter fun i => ((f^[t + 1]) init).getD i false = true) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hr, ht⟩
      exact Finset.mem_filter.mpr ⟨hr, hmono t i (Finset.mem_range.mp hr) ht⟩
    have hcard_eq : ((Finset.range ks.length).filter fun i =>
          ((f^[t]) init).getD i false = true).card =
        ((Finset.range ks.length).filter fun i =>
          ((f^[t + 1]) init).getD i false = true).card := by
      rw [← list_count_true_eq_card_filter _ _ (hlen t),
        ← list_count_true_eq_card_filter _ _ (hlen (t + 1)), hcnt]
    have hset_eq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    refine List.ext_getElem (by rw [hlen, hlen]) fun i hi1 hi2 => ?_
    have hi : i < ks.length := by rwa [hlen] at hi1
    have h1 : (((f^[t + 1]) init)[i] = true) ↔ (((f^[t]) init)[i] = true) := by
      have hmem : i ∈ (Finset.range ks.length).filter
            (fun j => ((f^[t + 1]) init).getD j false = true) ↔
          i ∈ (Finset.range ks.length).filter (fun j => ((f^[t]) init).getD j false = true) := by
        rw [hset_eq]
      simp only [Finset.mem_filter, Finset.mem_range, hi, true_and,
        List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at hmem
      exact hmem
    cases hA : ((f^[t + 1]) init)[i] <;> cases hB : ((f^[t]) init)[i] <;> simp_all
  have hex : ∃ t ≤ ks.length, ((f^[t]) init).count true = ((f^[t + 1]) init).count true := by
    by_contra hno
    push Not at hno
    have hge : ∀ t ≤ ks.length + 1, t ≤ ((f^[t]) init).count true := by
      intro t
      induction t with
      | zero => intro _; exact Nat.zero_le _
      | succ t ih =>
        intro ht
        have hlt : ((f^[t]) init).count true < ((f^[t + 1]) init).count true :=
          lt_of_le_of_ne (hcnt_mono t) (hno t (by omega))
        have := ih (by omega)
        omega
    have := hge (ks.length + 1) le_rfl
    have := hcnt_le (ks.length + 1)
    omega
  obtain ⟨t, ht, hcnt⟩ := hex
  have hfix : f ((f^[t]) init) = (f^[t]) init := by
    simpa [Function.iterate_succ_apply'] using heq_of_cnt t hcnt
  have hstay : ∀ d, (f^[t + d]) init = (f^[t]) init := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
  have hm : m = (f^[t]) init := by
    change (f^[ks.length]) init = (f^[t]) init
    have : ks.length = t + (ks.length - t) := by omega
    rw [this, hstay]
  rw [hm]
  exact hfix

private theorem deltaIter_complete {S : Schema} {q : Query S} {k : ℕ}
    {L : List (Fact ℕ S.arity)} {K : Database ℕ S.arity} (hK : DeltaK q k L.toFinset K) :
    ∀ (i : ℕ) (hi : i < (allKSets S k L).length), ((allKSets S k L)[i]).toFinset = K →
      (((deltaStep L (allKSets S k L))^[((allKSets S k L).length)])
        (deltaInit q (allKSets S k L))).getD i false = true := by
  set ks := allKSets S k L
  set m := ((deltaStep L ks)^[ks.length]) (deltaInit q ks)
  have hfix : deltaStep L ks m = m := deltaIter_fixpoint q k L
  have hmono_t : ∀ t i (hi : i < ks.length),
      (deltaInit q ks).getD i false = true →
      (((deltaStep L ks)^[t]) (deltaInit q ks)).getD i false = true := by
    intro t
    induction t with
    | zero => intro _ _ h; exact h
    | succ t ih =>
      intro i hi h
      rw [Function.iterate_succ_apply']
      exact deltaStep_mono_bit L ks _ hi (ih i hi h)
  induction hK with
  | base _ hsat =>
    intro i hi hfin
    refine hmono_t ks.length i hi ?_
    have hlen' : i < (deltaInit q ks).length := by simpa [length_deltaInit] using hi
    rw [List.getD_eq_getElem _ _ hlen']
    simp only [deltaInit, List.getElem_map, satisfiesBool_eq_true_iff, hfin]
    exact hsat
  | step κ f _ hκ hsub hdel ih =>
    intro i hi hfin
    rw [← hfix]
    have hlen' : i < (deltaStep L ks m).length := by simpa [length_deltaStep] using hi
    rw [List.getD_eq_getElem _ _ hlen']
    simp only [deltaStep, List.getElem_map, List.getElem_zipIdx, zero_add, Bool.or_eq_true]
    right
    rcases Finset.mem_image.mp hκ with ⟨rep, hrepD, rfl⟩
    rw [List.any_eq_true]
    refine ⟨rep, List.mem_toFinset.mp hrepD, List.all_eq_true.mpr fun u huL => ?_⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, keyEqBool_eq_true_iff]
    by_cases hukey : KeyEq S rep u
    · right
      have huB : u ∈ blockByKey S L.toFinset (bkey S rep) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huL, hukey.symm⟩
      obtain ⟨j, hj, hjfin⟩ := exists_index_of_isKSet (hdel u huB).isKSet
      rw [List.any_eq_true]
      refine ⟨(ks[j], j), ?_, ?_⟩
      · have hjz : j < ks.zipIdx.length := by simpa using hj
        simpa [List.getElem_zipIdx] using List.getElem_mem hjz
      · simp only [Bool.and_eq_true, listSubsetBool_eq_true_iff, List.toFinset_cons, hfin]
        exact ⟨ih u huB j hj hjfin, by simpa [ks, hjfin] using hsub u huB⟩
    · exact Or.inl hukey

private theorem certKDecider_eq_true_iff {S : Schema} (q : Query S) (k : ℕ)
    (L : List (Fact ℕ S.arity)) :
    certKDecider q k L = true ↔ CertK q k L.toFinset := by
  have hnil_mem : [] ∈ allKSets S k L := by
    refine List.mem_filter.mpr ⟨mem_enumFactLists_iff.mpr ⟨Nat.zero_le _, by simp⟩, ?_⟩
    simp [consistentBool]
  have hks_pos : 0 < (allKSets S k L).length := List.length_pos_of_mem hnil_mem
  have h0_eq : (allKSets S k L)[0]'hks_pos = [] := by
    have h0_enum : (enumFactLists L k).headD [] = [] := enumFactLists_headD L k
    cases he : enumFactLists L k with
    | nil =>
      have := nil_mem_enumFactLists L k
      rw [he] at this
      exact absurd this (List.not_mem_nil)
    | cons x xs =>
      rw [he] at h0_enum
      simp only [List.headD_cons] at h0_enum
      subst h0_enum
      have hcon : consistentBool S [] = true := by simp [consistentBool]
      simp [allKSets, he, hcon]
  have hmask_pos : 0 < (((deltaStep L (allKSets S k L))^[((allKSets S k L).length)])
      (deltaInit q (allKSets S k L))).length := by
    cases hlen : (allKSets S k L).length with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply', length_deltaStep]
      omega
  have hhead : certKDecider q k L =
      (((deltaStep L (allKSets S k L))^[((allKSets S k L).length)])
        (deltaInit q (allKSets S k L))).getD 0 false := by
    simp only [certKDecider]
    generalize hfm : ((deltaStep L (allKSets S k L))^[((allKSets S k L).length)])
        (deltaInit q (allKSets S k L)) = fm at hmask_pos ⊢
    rw [List.getD_eq_getElem _ _ hmask_pos]
    cases fm with
    | nil => simp at hmask_pos
    | cons b bs => rfl
  rw [hhead]
  constructor
  · intro h
    have hd := deltaIter_sound q k L (allKSets S k L).length 0 hks_pos h
    simpa [certK_iff, h0_eq] using hd
  · intro h
    exact deltaIter_complete h 0 hks_pos (by simp [h0_eq])

private theorem computableInPolyTime_deltaStep (S : Schema) :
    ComputableInPolyTime
      (fun p : (List (Fact ℕ S.arity) × List (List (Fact ℕ S.arity))) × List Bool =>
        deltaStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encDB S.arity) (encList (encDB S.arity))) encBits) encBits := by
  have hk := computableInPolyTime_keyEqBool S
  have hs := computableInPolyTime_listSubsetBool S.arity
  have hk' : ∀ {α : Type} {encIn : α ↪ List Bool}
      {f g : α → Fact ℕ S.arity},
      ComputableInPolyTime f encIn (encFact S.arity) →
      ComputableInPolyTime g encIn (encFact S.arity) →
      ComputableInPolyTime (fun x => keyEqBool S (f x) (g x)) encIn encBool :=
    fun hf hg => hk.comp (hf.prod hg)
  have hs' : ∀ {α : Type} {encIn : α ↪ List Bool}
      {f g : α → List (Fact ℕ S.arity)},
      ComputableInPolyTime f encIn (encDB S.arity) →
      ComputableInPolyTime g encIn (encDB S.arity) →
      ComputableInPolyTime (fun x => listSubsetBool (f x) (g x)) encIn encBool :=
    fun hf hg => hs.comp (hf.prod hg)
  unfold deltaStep
  refine ComputableInPolyTime.mapToBitsWithInput (by fun_prop) ?_
  have h1 : ComputableInPolyTime
      (fun x : ((List (Fact ℕ S.arity) × List (List (Fact ℕ S.arity))) × List Bool) ×
          (List (Fact ℕ S.arity) × ℕ) =>
        x.1.1.1.any fun rep => x.1.1.1.all fun u => !(keyEqBool S rep u) ||
          x.1.1.2.zipIdx.any fun q => x.1.2.getD q.2 false && listSubsetBool q.1 (u :: x.2.1))
      (encPair (encPair (encPair (encDB S.arity) (encList (encDB S.arity))) encBits)
        (encPair (encDB S.arity) encUnary)) encBool := by
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    have hk_u : ComputableInPolyTime
        (fun x : ((((List (Fact ℕ S.arity) × List (List (Fact ℕ S.arity))) × List Bool) ×
            (List (Fact ℕ S.arity) × ℕ)) × Fact ℕ S.arity) × Fact ℕ S.arity =>
          keyEqBool S x.1.2 x.2)
        (encPair (encPair (encPair (encPair (encPair (encDB S.arity) (encList (encDB S.arity)))
          encBits) (encPair (encDB S.arity) encUnary)) (encFact S.arity)) (encFact S.arity))
        encBool :=
      hk' (by fun_prop) (by fun_prop)
    have h2 : ComputableInPolyTime
        (fun x : ((((List (Fact ℕ S.arity) × List (List (Fact ℕ S.arity))) × List Bool) ×
            (List (Fact ℕ S.arity) × ℕ)) × Fact ℕ S.arity) × Fact ℕ S.arity =>
          x.1.1.1.1.2.zipIdx.any fun q =>
            x.1.1.1.2.getD q.2 false && listSubsetBool q.1 (x.2 :: x.1.1.2.1))
        (encPair (encPair (encPair (encPair (encPair (encDB S.arity) (encList (encDB S.arity)))
          encBits) (encPair (encDB S.arity) encUnary)) (encFact S.arity)) (encFact S.arity))
        encBool := by
      refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
      have hs_q : ComputableInPolyTime
          (fun x : (((((List (Fact ℕ S.arity) × List (List (Fact ℕ S.arity))) × List Bool) ×
              (List (Fact ℕ S.arity) × ℕ)) × Fact ℕ S.arity) × Fact ℕ S.arity) ×
              (List (Fact ℕ S.arity) × ℕ) =>
            listSubsetBool x.2.1 (x.1.2 :: x.1.1.1.2.1))
          (encPair (encPair (encPair (encPair (encPair (encPair (encDB S.arity)
            (encList (encDB S.arity))) encBits) (encPair (encDB S.arity) encUnary))
            (encFact S.arity)) (encFact S.arity)) (encPair (encDB S.arity) encUnary))
          encBool :=
        hs' (by fun_prop) (by fun_prop)
      fun_prop
    fun_prop
  fun_prop

/-- For every fixed two-atom query `q` and fixed `k : ℕ`, the greedy fixpoint algorithm `C_q^k`
decides `CertKLang q k` in polynomial time (`main.tex:504-530`). -/
theorem certK_mem_P {S : Schema} (q : Query S) (k : ℕ) :
    CertKLang q k ∈ P (encDB S.arity) := by
  rw [mem_P]
  refine ⟨certKDecider q k, ?_, fun L => (certKDecider_eq_true_iff q k L).symm⟩
  have hks := computableInPolyTime_allKSets S k
  have hpar : ComputableInPolyTime
      (fun L : List (Fact ℕ S.arity) => (L, allKSets S k L))
      (encDB S.arity) (encPair (encDB S.arity) (encList (encDB S.arity))) :=
    ComputableInPolyTime.id'.prod hks
  have hcount : ComputableInPolyTime
      (fun L : List (Fact ℕ S.arity) => (allKSets S k L).length)
      (encDB S.arity) encUnary :=
    (ComputableInPolyTime.length (encDB S.arity)).comp hks
  have hinit : ComputableInPolyTime
      (fun L : List (Fact ℕ S.arity) => deltaInit q (allKSets S k L))
      (encDB S.arity) encBits := by
    unfold deltaInit
    exact ComputableInPolyTime.mapToBitsWithInput hks
      ((computableInPolyTime_satisfiesBool q).comp (ComputableInPolyTime.snd _ _))
  have hiter : ComputableInPolyTime
      (fun L : List (Fact ℕ S.arity) =>
        ((deltaStep L (allKSets S k L))^[((allKSets S k L).length)])
          (deltaInit q (allKSets S k L)))
      (encDB S.arity) encBits := by
    refine ComputableInPolyTime.iterateWith
      (step := fun p mask => deltaStep p.1 p.2 mask)
      hpar hcount hinit (computableInPolyTime_deltaStep S)
      (bound := fun L => (L.length + 1) ^ k) ?_ ?_
    · refine PolyBounded.of_forall_le 1 k fun L => ?_
      have hlen : L.length ≤ (encDB S.arity L).length :=
        length_le_length_encList (encFact S.arity) L
      have hpow : (L.length + 1) ^ k ≤ ((encDB S.arity L).length + 1) ^ k :=
        Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) k
      simpa using hpow
    · intro L i _
      simp only [encBits_apply]
      have hlen : (((deltaStep L (allKSets S k L))^[i])
          (deltaInit q (allKSets S k L))).length = (allKSets S k L).length := by
        cases i with
        | zero => exact length_deltaInit q _
        | succ i => rw [Function.iterate_succ_apply']; exact length_deltaStep L _ _
      rw [hlen]
      exact (List.length_filter_le _ _).trans (length_enumFactLists_le L k)
  exact (ComputableInPolyTime.headD false).comp hiter

end Papers.arxiv_2309_12059
