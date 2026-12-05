module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz,
   "Synchronizing Many Filesystems in Near Linear Time", arXiv:2302.09666 (v1),
   https://arxiv.org/abs/2302.09666. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09666.Canonical
import Mathlib.Data.List.Sort

/-!
# Parent-Consistent Lexicographic Order, Up-Pointers, and Canonical Set Algorithms

Formalization of parent-consistent lexicographic node orders, lowest proper ancestors, Tardos's
linear-time `up`-pointer construction, canonical-set recognition, canonical-set ordering, and the
concrete canonical and non-canonical path-namespace examples from `arXiv:2302.09666v1`, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_09666.IsLexConsistent`,
  `Papers.arxiv_2302_09666.instIsLexConsistentPathNode`
* `Papers.arxiv_2302_09666.lowestProperAncestor`, `Papers.arxiv_2302_09666.algAddUp`,
  `Papers.arxiv_2302_09666.algAddUpChase`, `Papers.arxiv_2302_09666.algAddUpChain`,
  `Papers.arxiv_2302_09666.algAddUpTotalSteps`,
  `Papers.arxiv_2302_09666.algAddUpTotalSteps_le`
* `Papers.arxiv_2302_09666.algIsCanonical`,
  `Papers.arxiv_2302_09666.algIsCanonical_eq_true_iff`,
  `Papers.arxiv_2302_09666.algCheckCanonicalSet`,
  `Papers.arxiv_2302_09666.algCheckCanonicalSet_eq_true_iff`
* `Papers.arxiv_2302_09666.algOrderSeq`, `Papers.arxiv_2302_09666.isCanonicalSeq_algOrderSeq`,
  `Papers.arxiv_2302_09666.algOrderCanonicalSet`,
  `Papers.arxiv_2302_09666.isCanonicalSeq_algOrderCanonicalSet`
* `Papers.arxiv_2302_09666.eq_of_isCanonicalSeq_of_comparable`,
  `Papers.arxiv_2302_09666.nonCanonicalExample1`,
  `Papers.arxiv_2302_09666.nonCanonicalExample2`,
  `Papers.arxiv_2302_09666.isCanonicalSeq_and_toFinset_eq_exampleSetE_iff`

## Source correspondence

* `\label{sec:algorithms}` (lines 1234–1253, 1302–1306): `IsLexConsistent`,
  `instIsLexConsistentPathNode`, `sortCmdFinset`.
* `\label{alg:add-up}`, `\label{code:1}` (Section 4.1, lines 1260–1310): `lowestProperAncestor`,
  `lowestProperAncestor_eq_some_of_parent_eq_some`, `algAddUp`, `algAddUpChase`, `algAddUp_spec`,
  `lowestProperAncestor_eq_none_of_algAddUp_eq_none`,
  `lowestProperAncestor_eq_some_of_algAddUp_eq_some`, `algAddUpChain`, `algAddUpTotalSteps_le`,
  `algAddUpTotalDiscards_le`.
* `\label{alg:canonical}`, `\label{code:2}` (Section 4.2, lines 1314–1364): `algIsCanonical`,
  `algIsCanonical_eq_true_iff`, `algCheckCanonicalSet`, `algCheckCanonicalSet_eq_true_iff`.
* `\label{alg:ordering}`, `\label{code:3}` (Section 4.2, lines 1366–1406): `algOrderSeq`,
  `isCanonicalSeq_algOrderSeq`, `algOrderCanonicalSet`, `isCanonicalSeq_algOrderCanonicalSet`.
* `\label{def:canonical}`, `\label{eq:example}` (Section 2.4, lines 766–822):
  `nonCanonicalExample1`, `not_isCanonicalSet_nonCanonicalExample1`, `nonCanonicalExample2`,
  `not_isCanonicalSet_nonCanonicalExample2`, `eq_of_isCanonicalSeq_of_comparable`,
  `isCanonicalSeq_and_toFinset_eq_exampleSetE_iff`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2302_09666

/-! ### 1. Parent-Consistent Lexicographic Order and Decidability -/

/-- A linear order on a `ForestNamespace` is parent-consistent (lexicographic / DFS pre-order) if
proper ancestors strictly precede descendants and every subtree forms an order-convex interval. -/
class IsLexConsistent (N : Type*) [ForestNamespace N] [LinearOrder N] : Prop where
  /-- Every proper ancestor strictly precedes its descendants. -/
  lt_of_isProperAncestor : ∀ ⦃a b : N⦄, IsProperAncestor a b → a < b
  /-- Subtrees are convex: any node strictly between `a` and a descendant `c` of `a` lies
  strictly below `a`. -/
  isProperAncestor_of_lt_of_lt :
    ∀ ⦃a b c : N⦄, IsProperAncestor a c → a < b → b < c → IsProperAncestor a b

section LexConsistentLemmas
variable {N : Type*} [ForestNamespace N] [LinearOrder N] [IsLexConsistent N]

/-- Any ancestor of `b` is less than or equal to `b` in a parent-consistent order. -/
theorem le_of_isAncestor {a b : N} (h : IsAncestor a b) : a ≤ b :=
  (isAncestor_iff_isProperAncestor_or_eq.mp h).elim
    (fun hab ↦ le_of_lt (IsLexConsistent.lt_of_isProperAncestor hab)) fun heq ↦ heq ▸ le_rfl

/-- Any node weakly between `a` and a descendant `c` of `a` is a descendant of `a`. -/
theorem isAncestor_of_le_of_le {a b c : N} (hac : IsAncestor a c) (hab : a ≤ b) (hbc : b ≤ c) :
    IsAncestor a b := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · exact isAncestor_refl a
  · rcases eq_or_lt_of_le hbc with rfl | hbc'
    · exact hac
    · exact isAncestor_of_isProperAncestor (IsLexConsistent.isProperAncestor_of_lt_of_lt
        (isProperAncestor_iff_isAncestor_and_ne.mpr ⟨hac, ne_of_lt (lt_trans hab' hbc')⟩)
        hab' hbc')

end LexConsistentLemmas

private lemma list_lex_of_prefix_ne {α : Type*} [LinearOrder α] :
    ∀ {xs ys : List α}, xs <+: ys → xs ≠ ys → List.Lex (· < ·) xs ys
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, _, _ => List.Lex.nil
  | x :: xs, _ :: ys, ⟨t, ht⟩, hne => by
    simp only [List.cons_append, List.cons.injEq] at ht; rcases ht with ⟨rfl, rfl⟩
    exact List.Lex.cons (list_lex_of_prefix_ne ⟨t, rfl⟩ fun h ↦ hne (congrArg (x :: ·) h))

private lemma list_prefix_of_lex_of_lex {α : Type*} [LinearOrder α] :
    ∀ {xs ys zs : List α}, xs <+: zs → List.Lex (· < ·) xs ys → List.Lex (· < ·) ys zs → xs <+: ys
  | [], _, _, _, _, _ => List.nil_prefix
  | _ :: xs, ys, _, ⟨t, rfl⟩, hxy, hyz => by
    cases ys with
    | nil => nomatch hxy
    | cons _ ys =>
      cases hxy with
      | rel hlt => cases hyz with
        | rel hlt' => exact absurd hlt' (lt_asymm hlt)
        | cons => exact absurd rfl (ne_of_lt hlt)
      | cons hxy' => cases hyz with
        | rel hlt' => exact absurd rfl (ne_of_lt hlt')
        | cons hyz' =>
          exact List.cons_prefix_cons.mpr ⟨rfl, list_prefix_of_lex_of_lex ⟨t, rfl⟩ hxy' hyz'⟩

/-- Concrete top-down lexicographic path order on `PathNode` is parent-consistent. -/
instance instIsLexConsistentPathNode : IsLexConsistent PathNode where
  lt_of_isProperAncestor {a b} hab := by
    rcases (PathNode.isProperAncestor_iff a b).mp hab with ⟨hpref, hne⟩
    exact (PathNode.lt_iff_lex a b).mpr (list_lex_of_prefix_ne hpref fun hrev ↦
      hne (PathNode.ext (List.reverse_injective hrev)))
  isProperAncestor_of_lt_of_lt {a b c} hac hab hbc := by
    rcases (PathNode.isProperAncestor_iff a c).mp hac with ⟨hpref, _⟩
    exact (PathNode.isProperAncestor_iff a b).mpr
      ⟨list_prefix_of_lex_of_lex hpref ((PathNode.lt_iff_lex a b).mp hab)
        ((PathNode.lt_iff_lex b c).mp hbc), ne_of_lt hab⟩

section Decidability

/-- Computable decidability of `IsProperAncestor` by climbing `ForestNamespace.parent`. -/
instance instDecidableRelIsProperAncestor {N : Type*} [ForestNamespace N] [DecidableEq N] :
    DecidableRel (IsProperAncestor (N := N)) := fun m n ↦
  have hwf : WellFounded (fun p x : N ↦ ForestNamespace.parent x = some p) :=
    Subrelation.wf (fun {_ _} hp ↦ by
      change depth _ < depth _; rw [depth_of_parent_eq_some hp]; exact Nat.lt_succ_self _)
      (measure (depth (N := N))).wf
  hwf.fix (C := fun x ↦ Decidable (IsProperAncestor m x))
    (fun x ih ↦ match hp : ForestNamespace.parent x with
      | none => isFalse fun h ↦ by
          rcases isProperAncestor_iff_exists_parent.mp h with ⟨_, hp', _⟩; simp [hp] at hp'
      | some p =>
          if hmp : m = p then isTrue (hmp ▸ isProperAncestor_of_parent_eq_some hp)
          else match ih p hp with
            | isTrue hanc =>
              isTrue (isProperAncestor_iff_parent_or_exists.mpr (Or.inr ⟨p, hp, hanc⟩))
            | isFalse hnanc => isFalse fun h ↦ by
                rcases isProperAncestor_iff_parent_or_exists.mp h with hp' | ⟨p', hp', hmp'⟩
                · exact hmp (Option.some.inj (hp'.symm.trans hp))
                · cases hp.symm.trans hp'; exact hnanc hmp') n

/-- Computable decidability of `IsAncestor`. -/
instance instDecidableRelIsAncestor {N : Type*} [ForestNamespace N] [DecidableEq N] :
    DecidableRel (IsAncestor (N := N)) := fun m n ↦
  decidable_of_iff (IsProperAncestor m n ∨ m = n) isAncestor_iff_isProperAncestor_or_eq.symm

/-- Computable decidability of `Cmd.IsNull`. -/
instance Cmd.instDecidableIsNull {N C : Type*} [DecidableEq C] (σ : Cmd N C) :
    Decidable σ.IsNull := decidable_of_iff (σ.input = σ.output) (Cmd.isNull_iff σ).symm

/-- Computable decidability of `Cmd.IsConstructor`. -/
instance Cmd.instDecidableIsConstructor {N C : Type*} (σ : Cmd N C) :
    Decidable σ.IsConstructor :=
  decidable_of_iff (σ.input.tp < σ.output.tp) (Cmd.isConstructor_iff σ).symm

/-- Computable decidability of `Cmd.IsDestructor`. -/
instance Cmd.instDecidableIsDestructor {N C : Type*} (σ : Cmd N C) :
    Decidable σ.IsDestructor :=
  decidable_of_iff (σ.output.tp < σ.input.tp) (Cmd.isDestructor_iff σ).symm

/-- Computable decidability of `IsConstructorPair`. -/
instance instDecidableRelIsConstructorPair {N C : Type*} [ForestNamespace N] [DecidableEq N]
    [DecidableEq C] : DecidableRel (IsConstructorPair (N := N) (C := C)) := fun σ τ ↦
  decidable_of_iff (ForestNamespace.parent τ.node = some σ.node ∧
    σ.input ≠ .dir ∧ σ.output = .dir ∧ τ.input = .empty ∧ τ.output ≠ .empty)
    isConstructorPair_iff.symm

/-- Computable decidability of `IsDestructorPair`. -/
instance instDecidableRelIsDestructorPair {N C : Type*} [ForestNamespace N] [DecidableEq N]
    [DecidableEq C] : DecidableRel (IsDestructorPair (N := N) (C := C)) := fun σ τ ↦
  decidable_of_iff (ForestNamespace.parent σ.node = some τ.node ∧
    σ.input ≠ .empty ∧ σ.output = .empty ∧ τ.input = .dir ∧ τ.output ≠ .dir)
    isDestructorPair_iff.symm

end Decidability

/-! ### 2. Lowest Proper Ancestor and the `up` Pointer Structure -/

section LowestProperAncestor
variable {N : Type*} [ForestNamespace N]

private lemma exists_lowestProperAncestor_aux {S : Finset N} {n : N}
    (hex : ∃ m ∈ S, IsProperAncestor m n) :
    ∃ p ∈ S, IsProperAncestor p n ∧ ∀ m ∈ S, IsProperAncestor m n → IsAncestor m p := by
  classical
  have hfind : ∃ k : ℕ, ∃ p ∈ S, parentIter (k + 1) n = some p := by
    rcases hex with ⟨m, hmS, hmn⟩; rcases isProperAncestor_iff.mp hmn with ⟨i, hi, hiter⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact ⟨k, m, hmS, by simpa [Nat.add_comm] using hiter⟩
  let k₀ := Nat.find hfind
  rcases Nat.find_spec hfind with ⟨p, hpS, hp_iter⟩
  refine ⟨p, hpS, isProperAncestor_iff.mpr ⟨k₀ + 1, Nat.zero_lt_succ k₀, hp_iter⟩,
    fun m hmS hmn ↦ ?_⟩
  rcases isProperAncestor_iff.mp hmn with ⟨i, hi, hm_iter⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hk_iter : parentIter (k + 1) n = some m := by simpa [Nat.add_comm] using hm_iter
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.find_min' hfind ⟨m, hmS, hk_iter⟩)
  have hadd : (k₀ + d) + 1 = (k₀ + 1) + d := by omega
  rw [hadd, parentIter_add, hp_iter, Option.bind_some] at hk_iter
  exact isAncestor_iff.mpr ⟨d, hk_iter⟩

/-- Uniqueness of the lowest proper ancestor of `n` in `S`. -/
theorem lowestProperAncestor_unique {S : Finset N} {n p₁ p₂ : N}
    (h₁ : p₁ ∈ S ∧ IsProperAncestor p₁ n ∧ ∀ m ∈ S, IsProperAncestor m n → IsAncestor m p₁)
    (h₂ : p₂ ∈ S ∧ IsProperAncestor p₂ n ∧ ∀ m ∈ S, IsProperAncestor m n → IsAncestor m p₂) :
    p₁ = p₂ :=
  isAncestor_antisymm (h₂.2.2 p₁ h₁.1 h₁.2.1) (h₁.2.2 p₂ h₂.1 h₂.2.1)

/-- The semantic lowest proper ancestor of `n` within a finite node set `S`, or `none` if no node
in `S` is strictly above `n`. -/
noncomputable def lowestProperAncestor (S : Finset N) (n : N) : Option N := by
  classical
  exact if h : ∃ p ∈ S, IsProperAncestor p n ∧ ∀ m ∈ S, IsProperAncestor m n → IsAncestor m p
    then some h.choose else none

@[simp]
theorem lowestProperAncestor_eq_none_iff {S : Finset N} {n : N} :
    lowestProperAncestor S n = none ↔ ∀ m ∈ S, ¬ IsProperAncestor m n := by
  classical
  unfold lowestProperAncestor; split_ifs with h
  · rcases h with ⟨p, hpS, hpn, _⟩
    exact ⟨False.elim, fun hall ↦ absurd hpn (hall p hpS)⟩
  · exact ⟨fun _ m hmS hmn ↦ h (exists_lowestProperAncestor_aux ⟨m, hmS, hmn⟩), fun _ ↦ rfl⟩

@[simp]
theorem lowestProperAncestor_eq_some_iff {S : Finset N} {n p : N} :
    lowestProperAncestor S n = some p ↔
      p ∈ S ∧ IsProperAncestor p n ∧ ∀ m ∈ S, IsProperAncestor m n → IsAncestor m p := by
  classical
  unfold lowestProperAncestor; split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun heq ↦ heq ▸ h.choose_spec, fun hp ↦ lowestProperAncestor_unique h.choose_spec hp⟩
  · exact ⟨False.elim, fun hp ↦ absurd ⟨p, hp⟩ h⟩

@[simp]
theorem lowestProperAncestor_empty (n : N) : lowestProperAncestor (∅ : Finset N) n = none := by
  simp

/-- If the immediate parent `p` of `n` is in `S`, then `lowestProperAncestor S n = some p`. -/
theorem lowestProperAncestor_eq_some_of_parent_eq_some {S : Finset N} {n p : N}
    (hp : ForestNamespace.parent n = some p) (hpS : p ∈ S) :
    lowestProperAncestor S n = some p :=
  lowestProperAncestor_eq_some_iff.mpr ⟨hpS, isProperAncestor_of_parent_eq_some hp,
    fun _ _ hmn ↦ isAncestor_parent_of_isProperAncestor hmn hp⟩

end LowestProperAncestor

section AlgAddUp
variable {N C : Type*} [ForestNamespace N]

private def algAddUpLoop [DecidableEq N] (seq : List (Cmd N C)) (i : Fin seq.length)
    (up : ∀ j : Fin seq.length, j < i →
      {o : Option (Fin seq.length) // ∀ u, o = some u → u < j})
    (cand : {c : Option (Fin seq.length) // ∀ u, c = some u → u < i}) :
    {o : Option (Fin seq.length) // ∀ u, o = some u → u < i} :=
  match hcand : cand.1 with
  | none => ⟨none, by simp⟩
  | some u =>
    have hu : u < i := cand.2 u hcand
    if IsProperAncestor seq[u].node seq[i].node then
      ⟨some u, fun _ h ↦ Option.some.inj h ▸ hu⟩
    else
      let next := up u hu
      algAddUpLoop seq i up ⟨next.1, fun v hv ↦ lt_trans (next.2 v hv) hu⟩
termination_by match cand.1 with | none => 0 | some u => u.1 + 1
decreasing_by
  cases hnext : (up u hu).1 with
  | none => rw [hcand]; exact Nat.zero_lt_succ u.1
  | some v => rw [hcand]; exact Nat.succ_lt_succ ((up u hu).2 v hnext)

private def algAddUpBounded [DecidableEq N] (seq : List (Cmd N C)) (i : Fin seq.length) :
    {o : Option (Fin seq.length) // ∀ u, o = some u → u < i} :=
  if h0 : i.1 = 0 then ⟨none, by simp⟩
  else algAddUpLoop seq i (fun j _ ↦ algAddUpBounded seq j)
    ⟨some ⟨i.1 - 1, by omega⟩, fun u hu ↦ by cases hu; change i.1 - 1 < i.1; omega⟩
termination_by i.1

/-- Tardos's `up`-pointer construction on a command list `seq`, mapping each index `i` to the
index of the first ancestor found along the `up`-chain starting at `i - 1`, or `none`. -/
def algAddUp [DecidableEq N] (seq : List (Cmd N C)) (i : Fin seq.length) :
    Option (Fin seq.length) := (algAddUpBounded seq i).1

/-- Every non-`none` `up` pointer strictly decreases the list index. -/
theorem algAddUp_lt [DecidableEq N] {seq : List (Cmd N C)} {i u : Fin seq.length}
    (h : algAddUp seq i = some u) : u < i := (algAddUpBounded seq i).2 u h

private lemma algAddUp_measure_lt [DecidableEq N] (seq : List (Cmd N C)) (u : Fin seq.length) :
    (match algAddUp seq u with | none => 0 | some v => v.1 + 1) < u.1 + 1 := by
  cases h : algAddUp seq u with
  | none => exact Nat.zero_lt_succ u.1
  | some v => exact Nat.succ_lt_succ (algAddUp_lt h)

/-- Pointer-chasing inner loop searching `cand`, `up(cand)`, `up(up(cand))`, ... for the first
command node strictly above `target`. -/
def algAddUpChase [DecidableEq N] (seq : List (Cmd N C)) (target : N) :
    Option (Fin seq.length) → Option (Fin seq.length)
  | none => none
  | some u =>
    if IsProperAncestor seq[u].node target then some u
    else algAddUpChase seq target (algAddUp seq u)
termination_by cand => match cand with | none => 0 | some u => u.1 + 1
decreasing_by exact algAddUp_measure_lt seq u

@[simp]
theorem algAddUpChase_none [DecidableEq N] (seq : List (Cmd N C)) (target : N) :
    algAddUpChase seq target none = none := by unfold algAddUpChase; rfl

@[simp]
theorem algAddUpChase_some [DecidableEq N] (seq : List (Cmd N C)) (target : N)
    (u : Fin seq.length) :
    algAddUpChase seq target (some u) =
      if IsProperAncestor seq[u].node target then some u
      else algAddUpChase seq target (algAddUp seq u) := by
  conv_lhs => unfold algAddUpChase

private lemma algAddUpLoop_eq_chase [DecidableEq N] (seq : List (Cmd N C)) (i : Fin seq.length)
    (cand : {c : Option (Fin seq.length) // ∀ u, c = some u → u < i}) :
    (algAddUpLoop seq i (fun j _ ↦ algAddUpBounded seq j) cand).1 =
      algAddUpChase seq seq[i].node cand.1 := by
  rcases cand with ⟨c, hc⟩
  induction hn : (match c with | none => 0 | some u => u.1 + 1) using Nat.strongRecOn
    generalizing c with
  | ind _ ih =>
    subst hn; cases c with
    | none => unfold algAddUpLoop; simp
    | some u =>
      unfold algAddUpLoop; simp only [algAddUpChase_some]
      split_ifs with hanc
      · rfl
      · exact ih _ (algAddUp_measure_lt seq u) (algAddUp seq u) _ rfl

@[simp]
theorem algAddUp_zero [DecidableEq N] (seq : List (Cmd N C)) (h0 : 0 < seq.length) :
    algAddUp seq ⟨0, h0⟩ = none := by unfold algAddUp algAddUpBounded; simp

theorem algAddUp_succ [DecidableEq N] (seq : List (Cmd N C)) {k : ℕ} (hk : k + 1 < seq.length) :
    algAddUp seq ⟨k + 1, hk⟩ = algAddUpChase seq seq[k + 1].node (some ⟨k, by omega⟩) := by
  unfold algAddUp algAddUpBounded
  simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
  exact algAddUpLoop_eq_chase seq ⟨k + 1, hk⟩ _

/-- The right-boundary index sequence `u, up(u), up(up(u)), ...` determined by `algAddUp seq`. -/
def algAddUpChain [DecidableEq N] (seq : List (Cmd N C)) :
    Option (Fin seq.length) → List (Fin seq.length)
  | none => []
  | some u => u :: algAddUpChain seq (algAddUp seq u)
termination_by cand => match cand with | none => 0 | some u => u.1 + 1
decreasing_by exact algAddUp_measure_lt seq u

@[simp]
theorem algAddUpChain_none [DecidableEq N] (seq : List (Cmd N C)) :
    algAddUpChain seq none = [] := by unfold algAddUpChain; rfl

@[simp]
theorem algAddUpChain_some [DecidableEq N] (seq : List (Cmd N C)) (u : Fin seq.length) :
    algAddUpChain seq (some u) = u :: algAddUpChain seq (algAddUp seq u) := by
  conv_lhs => unfold algAddUpChain

/-- Number of `else`-branch pointer discards executed by `algAddUpChase seq target cand`. -/
def algAddUpChaseDiscards [DecidableEq N] (seq : List (Cmd N C)) (target : N) :
    Option (Fin seq.length) → ℕ
  | none => 0
  | some u =>
    if IsProperAncestor seq[u].node target then 0
    else 1 + algAddUpChaseDiscards seq target (algAddUp seq u)
termination_by cand => match cand with | none => 0 | some u => u.1 + 1
decreasing_by exact algAddUp_measure_lt seq u

/-- Number of inner-loop checks executed by `algAddUpChase seq target cand`. -/
def algAddUpChaseSteps [DecidableEq N] (seq : List (Cmd N C)) (target : N)
    (cand : Option (Fin seq.length)) : ℕ :=
  algAddUpChaseDiscards seq target cand + 1

/-- Discard count (`upCommand <- upCommand.up` transitions) at index `i` of `algAddUp`. -/
def algAddUpIndexDiscards [DecidableEq N] (seq : List (Cmd N C)) (i : Fin seq.length) : ℕ :=
  if h0 : i.1 = 0 then 0 else algAddUpChaseDiscards seq seq[i].node (some ⟨i.1 - 1, by omega⟩)

/-- Step count for processing index `i` in the outer pass of `algAddUp`. -/
def algAddUpIndexSteps [DecidableEq N] (seq : List (Cmd N C)) (i : Fin seq.length) : ℕ :=
  algAddUpIndexDiscards seq i + 1

/-- Total number of `up`-links compared and discarded across the entire pass of `algAddUp`. -/
def algAddUpTotalDiscards [DecidableEq N] (seq : List (Cmd N C)) : ℕ :=
  ((List.finRange seq.length).map (algAddUpIndexDiscards seq)).sum

/-- Total inner/outer step count across the entire left-to-right pass of `algAddUp` on `seq`. -/
def algAddUpTotalSteps [DecidableEq N] (seq : List (Cmd N C)) : ℕ :=
  ((List.finRange seq.length).map (algAddUpIndexSteps seq)).sum

@[simp]
theorem algAddUpChaseDiscards_none [DecidableEq N] (seq : List (Cmd N C)) (target : N) :
    algAddUpChaseDiscards seq target none = 0 := by
  unfold algAddUpChaseDiscards; rfl

@[simp]
theorem algAddUpChaseDiscards_some [DecidableEq N] (seq : List (Cmd N C)) (target : N)
    (u : Fin seq.length) :
    algAddUpChaseDiscards seq target (some u) =
      if IsProperAncestor seq[u].node target then 0
      else 1 + algAddUpChaseDiscards seq target (algAddUp seq u) := by
  conv_lhs => unfold algAddUpChaseDiscards

theorem algAddUpChaseSteps_def [DecidableEq N] (seq : List (Cmd N C)) (target : N)
    (cand : Option (Fin seq.length)) :
    algAddUpChaseSteps seq target cand = algAddUpChaseDiscards seq target cand + 1 := by
  unfold algAddUpChaseSteps; rfl

theorem algAddUpIndexDiscards_def [DecidableEq N] (seq : List (Cmd N C)) (i : Fin seq.length) :
    algAddUpIndexDiscards seq i =
      if h0 : i.1 = 0 then 0
      else algAddUpChaseDiscards seq seq[i].node (some ⟨i.1 - 1, by omega⟩) := by
  unfold algAddUpIndexDiscards; rfl

theorem algAddUpIndexSteps_def [DecidableEq N] (seq : List (Cmd N C)) (i : Fin seq.length) :
    algAddUpIndexSteps seq i = algAddUpIndexDiscards seq i + 1 := by
  unfold algAddUpIndexSteps; rfl

theorem algAddUpTotalDiscards_def [DecidableEq N] (seq : List (Cmd N C)) :
    algAddUpTotalDiscards seq =
      ((List.finRange seq.length).map (algAddUpIndexDiscards seq)).sum := by
  unfold algAddUpTotalDiscards; rfl

theorem algAddUpTotalSteps_def [DecidableEq N] (seq : List (Cmd N C)) :
    algAddUpTotalSteps seq =
      ((List.finRange seq.length).map (algAddUpIndexSteps seq)).sum := by
  unfold algAddUpTotalSteps; rfl

private lemma algAddUpChaseDiscards_potential [DecidableEq N] (seq : List (Cmd N C)) (target : N)
    (cand : Option (Fin seq.length)) :
    algAddUpChaseDiscards seq target cand +
      (algAddUpChain seq (algAddUpChase seq target cand)).length =
      (algAddUpChain seq cand).length := by
  induction hn : (match cand with | none => 0 | some u => u.1 + 1) using Nat.strongRecOn
    generalizing cand with
  | ind _ ih =>
    subst hn; cases cand with
    | none => unfold algAddUpChaseDiscards; simp
    | some u =>
      unfold algAddUpChaseDiscards
      simp only [algAddUpChase_some, algAddUpChain_some, List.length_cons]
      split_ifs with hanc
      · simp [algAddUpChain_some]
      · have hrec := ih _ (algAddUp_measure_lt seq u) (algAddUp seq u) rfl
        omega

private lemma sum_prefix_discards_potential [DecidableEq N] (seq : List (Cmd N C)) :
    ∀ m (hm : m ≤ seq.length),
      (((List.finRange seq.length).take m).map (algAddUpIndexDiscards seq)).sum +
        (if hpos : 0 < m then (algAddUpChain seq (some ⟨m - 1, by omega⟩)).length else 0) = m
  | 0, _ => by simp
  | m + 1, hm => by
    have hlt : m < seq.length := Nat.lt_of_succ_le hm
    have htake : (List.finRange seq.length).take (m + 1) =
        (List.finRange seq.length).take m ++ [⟨m, hlt⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hlt)]; simp
    rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have ih := sum_prefix_discards_potential seq m (Nat.le_of_lt hlt)
    cases m with
    | zero =>
      simp only [Nat.lt_irrefl, ↓reduceDIte, Nat.add_zero] at ih
      rw [ih]; simp [algAddUpIndexDiscards, algAddUpChain_some, algAddUp_zero]
    | succ k =>
      simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at ih ⊢
      have hstep : algAddUpIndexDiscards seq ⟨k + 1, hlt⟩ =
          algAddUpChaseDiscards seq seq[k + 1].node (some ⟨k, by omega⟩) := by
        simp [algAddUpIndexDiscards]
      have hpot := algAddUpChaseDiscards_potential seq seq[k + 1].node (some ⟨k, by omega⟩)
      have hchain : (algAddUpChain seq (some ⟨k + 1, hlt⟩)).length = 1 +
          (algAddUpChain seq
            (algAddUpChase seq seq[k + 1].node (some ⟨k, by omega⟩))).length := by
        rw [algAddUpChain_some, List.length_cons, algAddUp_succ seq hlt]; omega
      omega

/-- Each `up`-link is compared and discarded in the `else` branch at most once across the pass:
total discards are at most `seq.length`. -/
theorem algAddUpTotalDiscards_le [DecidableEq N] (seq : List (Cmd N C)) :
    algAddUpTotalDiscards seq ≤ seq.length := by
  have h := sum_prefix_discards_potential seq seq.length le_rfl
  rw [show (List.finRange seq.length).take seq.length = List.finRange seq.length by simp] at h
  unfold algAddUpTotalDiscards; omega

/-- Linear amortized running-time bound for `algAddUp`: total step count is at most
`2 * seq.length`. -/
theorem algAddUpTotalSteps_le [DecidableEq N] (seq : List (Cmd N C)) :
    algAddUpTotalSteps seq ≤ 2 * seq.length := by
  have hsum : ∀ l : List (Fin seq.length), (l.map (algAddUpIndexSteps seq)).sum =
      (l.map (algAddUpIndexDiscards seq)).sum + l.length := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih,
        algAddUpIndexSteps]; omega
  have h := algAddUpTotalDiscards_le seq
  unfold algAddUpTotalSteps algAddUpTotalDiscards at *
  rw [hsum, List.length_finRange]; omega

end AlgAddUp

section AlgAddUpCorrectness
variable {N C : Type*} [ForestNamespace N] [LinearOrder N] [IsLexConsistent N] [DecidableEq N]

omit [ForestNamespace N] [IsLexConsistent N] [DecidableEq N] in
private lemma node_le_of_index_le {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node))
    {i j : Fin seq.length} (hij : i ≤ j) : seq[i].node ≤ seq[j].node :=
  (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
    (List.pairwise_iff_getElem.mp hsorted) i.1 j.1 i.2 j.2 hlt

omit [DecidableEq N] in
private lemma index_lt_of_isProperAncestor_getElem {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node))
    {j i : Fin seq.length} (hanc : IsProperAncestor seq[j].node seq[i].node) : j < i := by
  by_contra hge
  exact not_lt_of_ge (node_le_of_index_le hsorted (not_lt.mp hge))
    (IsLexConsistent.lt_of_isProperAncestor hanc)

private lemma algAddUp_index_spec {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node)) (i : Fin seq.length) :
    match algAddUp seq i with
    | none => ∀ j : Fin seq.length, ¬ IsProperAncestor seq[j].node seq[i].node
    | some u => u < i ∧ IsProperAncestor seq[u].node seq[i].node ∧
        ∀ j : Fin seq.length, IsProperAncestor seq[j].node seq[i].node →
          IsAncestor seq[j].node seq[u].node := by
  rcases i with ⟨i, hi⟩
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero =>
      rw [algAddUp_zero seq hi]; intro j hj
      exact Nat.not_lt_zero j.1 (index_lt_of_isProperAncestor_getElem hsorted hj)
    | succ k =>
      rw [algAddUp_succ seq hi]
      suffices hchase : ∀ (cand : Option (Fin seq.length)),
          (∀ c, cand = some c → c.1 < k + 1) →
          (∀ j : Fin seq.length, IsProperAncestor seq[j].node seq[k + 1].node →
            match cand with | none => False | some c => seq[j].node ≤ seq[c].node) →
          match algAddUpChase seq seq[k + 1].node cand with
          | none => ∀ j : Fin seq.length, ¬ IsProperAncestor seq[j].node seq[k + 1].node
          | some u => u < ⟨k + 1, hi⟩ ∧ IsProperAncestor seq[u].node seq[k + 1].node ∧
              ∀ j : Fin seq.length, IsProperAncestor seq[j].node seq[k + 1].node →
                IsAncestor seq[j].node seq[u].node by
        refine hchase (some ⟨k, by omega⟩) (fun _ hc ↦ by cases hc; exact Nat.lt_succ_self k)
          fun j hj ↦ ?_
        have hjlt : j < ⟨k + 1, hi⟩ := index_lt_of_isProperAncestor_getElem hsorted hj
        exact node_le_of_index_le hsorted (j := ⟨k, by omega⟩) (Nat.le_of_lt_succ hjlt)
      intro cand hcand_lt hinv
      induction hn : (match cand with | none => 0 | some c => c.1 + 1) using Nat.strongRecOn
        generalizing cand with
      | ind _ ihm =>
        subst hn; cases cand with
        | none => simp only [algAddUpChase_none]; exact fun j hj ↦ hinv j hj
        | some c =>
          have hc_lt : c.1 < k + 1 := hcand_lt c rfl
          rw [algAddUpChase_some]; split_ifs with hanc
          · refine ⟨hc_lt, hanc, fun j hj ↦ ?_⟩
            rcases isAncestor_or_isAncestor_of_isAncestor (isAncestor_of_isProperAncestor hj)
                (isAncestor_of_isProperAncestor hanc) with h1 | h2
            · exact h1
            · exact (isAncestor_iff_isProperAncestor_or_eq.mp h2).elim
                (fun h2' ↦ absurd (IsLexConsistent.lt_of_isProperAncestor h2')
                  (not_lt_of_ge (hinv j hj)))
                fun heq ↦ heq ▸ isAncestor_refl _
          · have hjc : ∀ j : Fin seq.length, IsProperAncestor seq[j].node seq[k + 1].node →
                IsProperAncestor seq[j].node seq[c].node := fun j hj ↦ by
              have hjlt : seq[j].node < seq[c].node :=
                lt_of_le_of_ne (hinv j hj) fun heq ↦ hanc (heq ▸ hj)
              have hcle : seq[c].node ≤ seq[k + 1].node :=
                node_le_of_index_le hsorted (i := c) (j := ⟨k + 1, hi⟩) (Nat.le_of_lt hc_lt)
              exact (eq_or_lt_of_le hcle).elim (fun hceq ↦ hceq.symm ▸ hj) fun hclt ↦
                IsLexConsistent.isProperAncestor_of_lt_of_lt hj hjlt hclt
            have ih_c := ih c.1 hc_lt c.2
            refine ihm _ (algAddUp_measure_lt seq c) (algAddUp seq c)
              (fun v hv ↦ lt_trans (algAddUp_lt hv) hc_lt) (fun j hj ↦ ?_) rfl
            cases hup : algAddUp seq c with
            | none => rw [hup] at ih_c; exact ih_c j (hjc j hj)
            | some v => rw [hup] at ih_c; exact le_of_isAncestor (ih_c.2.2 j (hjc j hj))

/-- Correctness of `algAddUp` (`none` case) on a node-sorted command list. -/
theorem lowestProperAncestor_eq_none_of_algAddUp_eq_none {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node)) {i : Fin seq.length}
    (h : algAddUp seq i = none) :
    lowestProperAncestor (seq.map Cmd.node).toFinset seq[i].node = none := by
  have hspec := algAddUp_index_spec hsorted i; rw [h] at hspec
  rw [lowestProperAncestor_eq_none_iff]; intro m hm
  rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨σ, hσ, rfl⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hσ
  exact hspec ⟨j, hj⟩

/-- Correctness of `algAddUp` (`some u` case) on a node-sorted command list. -/
theorem lowestProperAncestor_eq_some_of_algAddUp_eq_some {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node)) {i u : Fin seq.length}
    (h : algAddUp seq i = some u) :
    u < i ∧ lowestProperAncestor (seq.map Cmd.node).toFinset seq[i].node = some seq[u].node := by
  have hspec := algAddUp_index_spec hsorted i; rw [h] at hspec
  refine ⟨hspec.1, lowestProperAncestor_eq_some_iff.mpr
    ⟨List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem u.2)), hspec.2.1,
      fun m hm hmn ↦ ?_⟩⟩
  rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨σ, hσ, rfl⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hσ
  exact hspec.2.2 ⟨j, hj⟩ hmn

/-- Correctness of `algAddUp` stated over `seq.toFinset.image Cmd.node` (`none` case). -/
theorem lowestProperAncestor_image_eq_none_of_algAddUp_eq_none [DecidableEq C]
    {seq : List (Cmd N C)} (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node))
    {i : Fin seq.length} (h : algAddUp seq i = none) :
    lowestProperAncestor (seq.toFinset.image Cmd.node) seq[i].node = none := by
  rw [show seq.toFinset.image Cmd.node = (seq.map Cmd.node).toFinset by ext x; simp]
  exact lowestProperAncestor_eq_none_of_algAddUp_eq_none hsorted h

/-- Correctness of `algAddUp` stated over `seq.toFinset.image Cmd.node` (`some u` case). -/
theorem lowestProperAncestor_image_eq_some_of_algAddUp_eq_some [DecidableEq C]
    {seq : List (Cmd N C)} (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node))
    {i u : Fin seq.length} (h : algAddUp seq i = some u) :
    u < i ∧
      lowestProperAncestor (seq.toFinset.image Cmd.node) seq[i].node = some seq[u].node := by
  rw [show seq.toFinset.image Cmd.node = (seq.map Cmd.node).toFinset by ext x; simp]
  exact lowestProperAncestor_eq_some_of_algAddUp_eq_some hsorted h

/-- Unified specification of `algAddUp`: mapping the returned index to its command node yields
the exact `lowestProperAncestor` of `seq[i].node` among all command nodes in `seq`. -/
theorem algAddUp_spec [DecidableEq C] {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node)) (i : Fin seq.length) :
    (algAddUp seq i).map (fun u ↦ seq[u].node) =
      lowestProperAncestor (seq.toFinset.image Cmd.node) seq[i].node := by
  cases h : algAddUp seq i with
  | none => exact (lowestProperAncestor_image_eq_none_of_algAddUp_eq_none hsorted h).symm
  | some u => exact (lowestProperAncestor_image_eq_some_of_algAddUp_eq_some hsorted h).2.symm

end AlgAddUpCorrectness

/-! ### 3. Checking Whether a Command Set Is Canonical -/

section CheckingCanonical

/-- Linear-scan check of whether a node-sorted command sequence `seq` has distinct command nodes,
no null commands, and valid parent-child constructor/destructor pairs along `algAddUp seq`. -/
def algIsCanonical {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (seq : List (Cmd N C)) : Bool :=
  let up := algAddUp seq
  (List.finRange seq.length).all fun i ↦
    decide (¬ seq[i].IsNull) &&
    (if h : 0 < i.1 then decide (seq[i.1 - 1].node ≠ seq[i].node) else true) &&
    match up i with
    | none => true
    | some u => decide (IsConstructorPair seq[u] seq[i] ∨ IsDestructorPair seq[i] seq[u])

theorem algIsCanonical_def {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (seq : List (Cmd N C)) :
    algIsCanonical seq =
      (List.finRange seq.length).all fun i ↦
        decide (¬ seq[i].IsNull) &&
        (if h : 0 < i.1 then decide (seq[i.1 - 1].node ≠ seq[i].node) else true) &&
        match algAddUp seq i with
        | none => true
        | some u =>
          decide (IsConstructorPair seq[u] seq[i] ∨ IsDestructorPair seq[i] seq[u]) := by
  unfold algIsCanonical; rfl

private lemma pairwise_lt_of_pairwise_le_and_adj_ne {N C : Type*} [LinearOrder N]
    {seq : List (Cmd N C)} (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node))
    (hadj : ∀ k (hk : k + 1 < seq.length), seq[k].node ≠ seq[k + 1].node) :
    seq.Pairwise (fun σ τ ↦ σ.node < τ.node) := by
  rw [List.pairwise_iff_getElem] at hsorted ⊢
  intro i j hi hj hij
  obtain ⟨d, hd, rfl⟩ : ∃ d ≥ 1, j = i + d := ⟨j - i, by omega, by omega⟩
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · exact lt_of_le_of_ne (hsorted i (i + 1) hi hj (by omega)) (hadj i hj)
    · exact lt_trans (ih hdpos (by omega) (by omega))
        (lt_of_le_of_ne (hsorted (i + d) (i + (d + 1)) (by omega) hj (by omega))
          (hadj (i + d) hj))

/-- Correctness of `algIsCanonical`: on any node-sorted command list `seq`, `algIsCanonical seq`
returns `true` if and only if `seq` is duplicate-free and `seq.toFinset` is canonical. -/
theorem algIsCanonical_eq_true_iff {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq N] [DecidableEq C] {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node)) :
    algIsCanonical seq = true ↔ seq.Nodup ∧ IsCanonicalSet seq.toFinset := by
  rw [algIsCanonical_def, List.all_eq_true]
  constructor
  · intro hall
    have hnull_idx : ∀ i : Fin seq.length, ¬ seq[i].IsNull := fun i ↦ by
      have hi := hall i (List.mem_finRange i)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1.1
    have hadj : ∀ k (hk : k + 1 < seq.length), seq[k].node ≠ seq[k + 1].node := fun k hk ↦ by
      have hi := hall ⟨k + 1, hk⟩ (List.mem_finRange ⟨k + 1, hk⟩)
      simp only [Bool.and_eq_true, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel,
        decide_eq_true_eq] at hi
      exact hi.1.2
    have hup_pair : ∀ (i u : Fin seq.length), algAddUp seq i = some u →
        IsConstructorPair seq[u] seq[i] ∨ IsDestructorPair seq[i] seq[u] := fun i u hup ↦ by
      have hi := hall i (List.mem_finRange i)
      simp only [Bool.and_eq_true, hup, decide_eq_true_eq] at hi; exact hi.2
    have hstrict := pairwise_lt_of_pairwise_le_and_adj_ne hsorted hadj
    have hnodup : seq.Nodup := List.nodup_iff_injective_getElem.mpr fun i j hij ↦ by
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · exact absurd (congrArg Cmd.node hij)
          (ne_of_lt ((List.pairwise_iff_getElem.mp hstrict) i.1 j.1 i.2 j.2 hlt))
      · exact Fin.ext heq
      · exact absurd (congrArg Cmd.node hij.symm)
          (ne_of_lt ((List.pairwise_iff_getElem.mp hstrict) j.1 i.1 j.2 i.2 hgt))
    have hinj : ∀ ⦃σ τ : Cmd N C⦄, σ ∈ seq.toFinset → τ ∈ seq.toFinset →
        σ.node = τ.node → σ = τ := fun σ τ hσ hτ hn ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hσ)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hτ)
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd hn (ne_of_lt ((List.pairwise_iff_getElem.mp hstrict) i j hi hj hlt))
      · rfl
      · exact absurd hn.symm (ne_of_lt ((List.pairwise_iff_getElem.mp hstrict) j i hj hi hgt))
    refine ⟨hnodup, isCanonicalSet_iff_parent_connected.mpr ⟨fun σ hσ ↦ ?_, hinj, ?_, ?_⟩⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hσ)
      exact hnull_idx ⟨i, hi⟩
    · intro σ τ p hσ hτ hστ hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hτ)
      cases hup : algAddUp seq ⟨i, hi⟩ with
      | none =>
        have hnone : lowestProperAncestor (seq.toFinset.image Cmd.node) seq[i].node = none :=
          lowestProperAncestor_image_eq_none_of_algAddUp_eq_none hsorted (i := ⟨i, hi⟩) hup
        exact absurd hστ (lowestProperAncestor_eq_none_iff.mp hnone σ.node
          (Finset.mem_image_of_mem Cmd.node hσ))
      | some u =>
        have hpar_u : ForestNamespace.parent seq[i].node = some seq[u].node :=
          (hup_pair ⟨i, hi⟩ u hup).elim (fun hc ↦ (isConstructorPair_iff.mp hc).1)
            fun hd ↦ (isDestructorPair_iff.mp hd).1
        exact ⟨seq[u], List.mem_toFinset.mpr (List.getElem_mem u.2),
          Option.some.inj (hpar_u.symm.trans hp)⟩
    · intro σ τ hσ hτ hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hτ)
      have hlpa := lowestProperAncestor_eq_some_of_parent_eq_some hp
        (Finset.mem_image_of_mem Cmd.node hσ)
      cases hup : algAddUp seq ⟨i, hi⟩ with
      | none =>
        have hnone : lowestProperAncestor (seq.toFinset.image Cmd.node) seq[i].node = none :=
          lowestProperAncestor_image_eq_none_of_algAddUp_eq_none hsorted (i := ⟨i, hi⟩) hup
        rw [hnone] at hlpa; nomatch hlpa
      | some u =>
        have hsome : lowestProperAncestor (seq.toFinset.image Cmd.node) seq[i].node =
            some seq[u].node :=
          (lowestProperAncestor_image_eq_some_of_algAddUp_eq_some hsorted (i := ⟨i, hi⟩) hup).2
        have hu_eq : seq[u] = σ := hinj (List.mem_toFinset.mpr (List.getElem_mem u.2)) hσ
          (Option.some.inj (hsome.symm.trans hlpa))
        exact (hu_eq ▸ hup_pair ⟨i, hi⟩ u hup).elim
          (fun hc ↦ Or.inl (execOrder_iff.mpr (Or.inr hc)))
          fun hd ↦ Or.inr (execOrder_iff.mpr (Or.inl hd))
  · rintro ⟨hnodup, hA⟩ i _
    rcases isCanonicalSet_iff_parent_connected.mp hA with ⟨hnull, hinj, hpar, _⟩
    have hiA : seq[i] ∈ seq.toFinset := List.mem_toFinset.mpr (List.getElem_mem i.2)
    have h1 : decide (¬ seq[i].IsNull) = true := decide_eq_true (hnull seq[i] hiA)
    have h2 :
        (if h : 0 < i.1 then decide (seq[i.1 - 1].node ≠ seq[i].node) else true) = true := by
      split_ifs with h0
      · refine decide_eq_true fun hn ↦ ?_
        have heq : seq[i.1 - 1] = seq[i] :=
          hinj (List.mem_toFinset.mpr (List.getElem_mem (by omega))) hiA hn
        have hinj_get := List.nodup_iff_injective_getElem.mp hnodup
        have hfin : (⟨i.1 - 1, by omega⟩ : Fin seq.length) = i :=
          @hinj_get ⟨i.1 - 1, by omega⟩ i heq
        have hval := congrArg Fin.val hfin; dsimp at hval; omega
      · rfl
    rw [h1, h2, Bool.true_and, Bool.true_and]
    cases hup : algAddUp seq i with
    | none => rfl
    | some u =>
      have hu_spec := (lowestProperAncestor_image_eq_some_of_algAddUp_eq_some hsorted hup).2
      have hanc : IsProperAncestor seq[u].node seq[i].node :=
        (lowestProperAncestor_eq_some_iff.mp hu_spec).2.1
      rcases isProperAncestor_iff_exists_parent.mp hanc with ⟨p, hp, _⟩
      have huA : seq[u] ∈ seq.toFinset := List.mem_toFinset.mpr (List.getElem_mem u.2)
      obtain ⟨ρ, hρA, rfl⟩ := hpar huA hiA hanc hp
      have hlpa := lowestProperAncestor_eq_some_of_parent_eq_some hp
        (Finset.mem_image_of_mem Cmd.node hρA)
      have hp' : ForestNamespace.parent seq[i].node = some seq[u].node :=
        Option.some.inj (hu_spec.symm.trans hlpa) ▸ hp
      exact decide_eq_true
        (isConstructorPair_or_isDestructorPair_of_parent_of_isCanonicalSet hA huA hiA hp')

/-- Node-lexicographic merge sort of a finite command set `A`. -/
noncomputable def sortCmdFinset {N C : Type*} [LinearOrder N]
    (A : Finset (Cmd N C)) : List (Cmd N C) :=
  A.toList.mergeSort (fun σ τ ↦ decide (σ.node ≤ τ.node))

theorem sortCmdFinset_def {N C : Type*} [LinearOrder N] (A : Finset (Cmd N C)) :
    sortCmdFinset A = A.toList.mergeSort (fun σ τ ↦ decide (σ.node ≤ τ.node)) := by
  unfold sortCmdFinset; rfl

theorem nodup_sortCmdFinset {N C : Type*} [LinearOrder N] (A : Finset (Cmd N C)) :
    (sortCmdFinset A).Nodup :=
  (List.mergeSort_perm A.toList _).nodup_iff.mpr A.nodup_toList

@[simp]
theorem mem_sortCmdFinset {N C : Type*} [LinearOrder N] {A : Finset (Cmd N C)} {σ : Cmd N C} :
    σ ∈ sortCmdFinset A ↔ σ ∈ A := by
  rw [sortCmdFinset_def, List.mem_mergeSort, Finset.mem_toList]

@[simp]
theorem toFinset_sortCmdFinset {N C : Type*} [LinearOrder N] [DecidableEq N] [DecidableEq C]
    (A : Finset (Cmd N C)) : (sortCmdFinset A).toFinset = A := by ext σ; simp

theorem pairwise_node_le_sortCmdFinset {N C : Type*} [LinearOrder N] (A : Finset (Cmd N C)) :
    (sortCmdFinset A).Pairwise (fun σ τ ↦ σ.node ≤ τ.node) := by
  rw [sortCmdFinset_def]
  exact (List.pairwise_mergeSort
    (le := fun σ τ : Cmd N C ↦ decide (σ.node ≤ τ.node))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a.node b.node)
    A.toList).imp (by simp)

/-- Set-level decision procedure checking whether a finite command set `A` is canonical by sorting
commands by node and running `algIsCanonical`. -/
noncomputable def algCheckCanonicalSet {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq N] [DecidableEq C] (A : Finset (Cmd N C)) : Bool :=
  algIsCanonical (sortCmdFinset A)

theorem algCheckCanonicalSet_def {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq N] [DecidableEq C] (A : Finset (Cmd N C)) :
    algCheckCanonicalSet A = algIsCanonical (sortCmdFinset A) := by
  unfold algCheckCanonicalSet; rfl

/-- `algCheckCanonicalSet A` returns `true` if and only if `A` is a canonical command set. -/
@[simp]
theorem algCheckCanonicalSet_eq_true_iff {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq N] [DecidableEq C] (A : Finset (Cmd N C)) :
    algCheckCanonicalSet A = true ↔ IsCanonicalSet A := by
  rw [algCheckCanonicalSet_def, algIsCanonical_eq_true_iff (pairwise_node_le_sortCmdFinset A),
    toFinset_sortCmdFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨nodup_sortCmdFinset A, h⟩⟩

end CheckingCanonical

/-! ### 4. Ordering a Canonical Command Set into a Canonical Sequence -/

section OrderingCanonical

/-- Two-pass ordering of a node-sorted command list: constructors in forward (top-down) order
followed by non-constructors in reverse (bottom-up) order. -/
def algOrderSeq {N C : Type*} (seq : List (Cmd N C)) : List (Cmd N C) :=
  seq.filter (fun σ ↦ decide σ.IsConstructor) ++
    seq.reverse.filter (fun σ ↦ !decide σ.IsConstructor)

theorem algOrderSeq_def {N C : Type*} (seq : List (Cmd N C)) :
    algOrderSeq seq =
      seq.filter (fun σ ↦ decide σ.IsConstructor) ++
        seq.reverse.filter (fun σ ↦ !decide σ.IsConstructor) := by
  unfold algOrderSeq; rfl

@[simp]
theorem mem_algOrderSeq {N C : Type*} {seq : List (Cmd N C)} {σ : Cmd N C} :
    σ ∈ algOrderSeq seq ↔ σ ∈ seq := by
  rw [algOrderSeq_def, List.mem_append, List.mem_filter, List.mem_filter, List.mem_reverse]
  cases decide σ.IsConstructor <;> simp

theorem nodup_algOrderSeq {N C : Type*} {seq : List (Cmd N C)} (hnodup : seq.Nodup) :
    (algOrderSeq seq).Nodup := by
  rw [algOrderSeq_def, List.nodup_append]
  refine ⟨hnodup.filter _, (List.nodup_reverse.mpr hnodup).filter _, fun x hx y hy hxy ↦ ?_⟩
  subst hxy
  have h1 := (List.mem_filter.mp hx).2; have h2 := (List.mem_filter.mp hy).2
  simp [h1] at h2

@[simp]
theorem toFinset_algOrderSeq {N C : Type*} [DecidableEq N] [DecidableEq C]
    (seq : List (Cmd N C)) : (algOrderSeq seq).toFinset = seq.toFinset := by ext σ; simp

private lemma honorsExecOrder_iff_pairwise_not_rev {N C : Type*} [ForestNamespace N]
    {α : List (Cmd N C)} :
    HonorsExecOrder α ↔ α.Pairwise (fun a b ↦ ¬ ExecOrder b a) := by
  rw [honorsExecOrder_iff, List.pairwise_iff_getElem]
  refine ⟨fun h i j hi hj hij ho ↦ Nat.lt_asymm hij (h hj hi ho), fun h i j hi hj ho ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  exacts [hij, absurd ho (execOrder_irrefl _), absurd ho (h j i hj hi hji)]

/-- Correctness of `algOrderSeq`: for any duplicate-free node-sorted list `seq` whose command set
is canonical, `algOrderSeq seq` is a canonical sequence with the same command finset. -/
theorem isCanonicalSeq_algOrderSeq {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq N] [DecidableEq C] {seq : List (Cmd N C)}
    (hnodup : seq.Nodup) (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node))
    (hA : IsCanonicalSet seq.toFinset) :
    IsCanonicalSeq (algOrderSeq seq) := by
  have hinj := (isCanonicalSet_iff.mp hA).2.1
  have hinj_get := List.nodup_iff_injective_getElem.mp hnodup
  have hstrict : seq.Pairwise (fun σ τ ↦ σ.node < τ.node) := by
    rw [List.pairwise_iff_getElem] at hsorted ⊢
    refine fun i j hi hj hij ↦ lt_of_le_of_ne (hsorted i j hi hj hij) fun hn ↦ ?_
    have heq := hinj (List.mem_toFinset.mpr (List.getElem_mem hi))
      (List.mem_toFinset.mpr (List.getElem_mem hj)) hn
    exact Nat.ne_of_lt hij (congrArg Fin.val (@hinj_get ⟨i, hi⟩ ⟨j, hj⟩ heq))
  refine isCanonicalSeq_iff.mpr ⟨nodup_algOrderSeq hnodup,
    by rw [toFinset_algOrderSeq]; exact hA, ?_⟩
  rw [honorsExecOrder_iff_pairwise_not_rev, algOrderSeq_def, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · have hsub : (seq.filter (fun σ ↦ decide σ.IsConstructor)).Pairwise
        (fun a b ↦ a.node < b.node ∧ a.IsConstructor ∧ b.IsConstructor) :=
      List.pairwise_filter.mpr (hstrict.imp fun {_ _} hlt ha hb ↦
        ⟨hlt, of_decide_eq_true ha, of_decide_eq_true hb⟩)
    exact hsub.imp fun {_ b} ⟨hlt, _, hbc⟩ ho ↦ (execOrder_iff.mp ho).elim
      (fun hd ↦ Cmd.not_isConstructor_and_isDestructor b
        ⟨hbc, (isDestructor_and_isDestructor_of_isDestructorPair hd).1⟩)
      fun hc ↦ lt_asymm hlt (IsLexConsistent.lt_of_isProperAncestor
        (isProperAncestor_of_parent_eq_some (isConstructorPair_iff.mp hc).1))
  · have hrev : seq.reverse.Pairwise (fun a b ↦ b.node < a.node) :=
      List.pairwise_reverse.mpr hstrict
    have hsub : (seq.reverse.filter (fun σ ↦ !decide σ.IsConstructor)).Pairwise
        (fun a b ↦ b.node < a.node ∧ ¬ a.IsConstructor ∧ ¬ b.IsConstructor) :=
      List.pairwise_filter.mpr (hrev.imp fun {_ _} hgt ha hb ↦
        ⟨hgt, by simpa using ha, by simpa using hb⟩)
    exact hsub.imp fun {_ _} ⟨hgt, _, hbnc⟩ ho ↦ (execOrder_iff.mp ho).elim
      (fun hd ↦ lt_asymm hgt (IsLexConsistent.lt_of_isProperAncestor
        (isProperAncestor_of_parent_eq_some (isDestructorPair_iff.mp hd).1)))
      fun hc ↦ hbnc (isConstructor_and_isConstructor_of_isConstructorPair hc).1
  · intro a ha b hb ho
    have hac : a.IsConstructor := of_decide_eq_true (List.mem_filter.mp ha).2
    have hbnc : ¬ b.IsConstructor := by simpa using (List.mem_filter.mp hb).2
    exact (execOrder_iff.mp ho).elim
      (fun hd ↦ Cmd.not_isConstructor_and_isDestructor a
        ⟨hac, (isDestructor_and_isDestructor_of_isDestructorPair hd).2⟩)
      fun hc ↦ hbnc (isConstructor_and_isConstructor_of_isConstructorPair hc).1

/-- Specialization of `isCanonicalSeq_algOrderSeq` to lists with strictly increasing nodes. -/
theorem isCanonicalSeq_algOrderSeq_of_pairwise_lt {N C : Type*} [ForestNamespace N]
    [LinearOrder N] [IsLexConsistent N] [DecidableEq N] [DecidableEq C] {seq : List (Cmd N C)}
    (hstrict : seq.Pairwise (fun σ τ ↦ σ.node < τ.node))
    (hA : IsCanonicalSet seq.toFinset) : IsCanonicalSeq (algOrderSeq seq) :=
  isCanonicalSeq_algOrderSeq
    (hstrict.imp fun {_ _} hlt h ↦ ne_of_lt hlt (congrArg Cmd.node h))
    (hstrict.imp fun {_ _} ↦ le_of_lt) hA

/-- Set-level ordering algorithm producing a canonical command sequence from any canonical set `A`
by sorting by node and applying `algOrderSeq`. -/
noncomputable def algOrderCanonicalSet {N C : Type*} [LinearOrder N]
    (A : Finset (Cmd N C)) : List (Cmd N C) :=
  algOrderSeq (sortCmdFinset A)

theorem algOrderCanonicalSet_def {N C : Type*} [LinearOrder N] (A : Finset (Cmd N C)) :
    algOrderCanonicalSet A = algOrderSeq (sortCmdFinset A) := by
  unfold algOrderCanonicalSet; rfl

@[simp]
theorem toFinset_algOrderCanonicalSet {N C : Type*} [LinearOrder N] [DecidableEq N]
    [DecidableEq C] (A : Finset (Cmd N C)) : (algOrderCanonicalSet A).toFinset = A := by
  rw [algOrderCanonicalSet_def, toFinset_algOrderSeq, toFinset_sortCmdFinset]

/-- Correctness of `algOrderCanonicalSet`: if `A` is canonical, `algOrderCanonicalSet A` is a
canonical sequence with underlying set `A`. -/
theorem isCanonicalSeq_algOrderCanonicalSet {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq N] [DecidableEq C] {A : Finset (Cmd N C)}
    (hA : IsCanonicalSet A) :
    IsCanonicalSeq (algOrderCanonicalSet A) ∧ (algOrderCanonicalSet A).toFinset = A := by
  refine ⟨?_, toFinset_algOrderCanonicalSet A⟩
  rw [algOrderCanonicalSet_def]
  exact isCanonicalSeq_algOrderSeq (nodup_sortCmdFinset A) (pairwise_node_le_sortCmdFinset A)
    (by rwa [toFinset_sortCmdFinset])

end OrderingCanonical

/-! ### 5. Uniqueness on Comparable Sets and Concrete Path-Namespace Examples -/

section UniquenessAndExamples

private lemma index_lt_of_execPath_of_isCanonicalSeq {N C : Type*} [ForestNamespace N]
    [DecidableEq N] [DecidableEq C] {α : List (Cmd N C)} (hα : IsCanonicalSeq α)
    {i j : ℕ} (hi : i < α.length) (hj : j < α.length)
    (hp : ExecPath α.toFinset (α[i]'hi) (α[j]'hj)) : i < j := by
  have hord := honorsExecOrder_iff.mp (isCanonicalSeq_iff.mp hα).2.2
  suffices hgen : ∀ {x y : Cmd N C}, ExecPath α.toFinset x y →
      ∀ {i j : ℕ} (hi : i < α.length) (hj : j < α.length), α[i]'hi = x → α[j]'hj = y → i < j from
    hgen hp hi hj rfl rfl
  intro x y hxy; rw [execPath_iff] at hxy
  induction hxy with
  | single hs => intro i j hi hj hx hy; subst hx hy; exact hord hi hj hs.2.2
  | @tail b c _ hbc ih =>
    intro i j hi hj hx hy; subst hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hbc.1)
    exact Nat.lt_trans (ih hi hk hx rfl) (hord hk hj hbc.2.2)

private lemma pairwise_execPath_of_isCanonicalSeq_of_comparable {N C : Type*} [ForestNamespace N]
    [DecidableEq N] [DecidableEq C] {α : List (Cmd N C)} (hα : IsCanonicalSeq α)
    (hcomp : ∀ σ ∈ α.toFinset, ∀ τ ∈ α.toFinset, Comparable σ.node τ.node) :
    α.Pairwise (ExecPath α.toFinset) := by
  rcases isCanonicalSeq_iff.mp hα with ⟨hnodup, hA, _⟩
  rcases isCanonicalSet_iff.mp hA with ⟨_, hinj, hconn⟩
  have hinj_get := List.nodup_iff_injective_getElem.mp hnodup
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij
  have hiA : α[i] ∈ α.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
  have hjA : α[j] ∈ α.toFinset := List.mem_toFinset.mpr (List.getElem_mem hj)
  have hne_node : α[i].node ≠ α[j].node := fun hn ↦
    Nat.ne_of_lt hij (congrArg Fin.val (@hinj_get ⟨i, hi⟩ ⟨j, hj⟩ (hinj hiA hjA hn)))
  have hchain := isExecConnected_iff.mp hconn hiA hjA hne_node (hcomp _ hiA _ hjA)
  exact (execChain_iff.mp hchain).elim
    id fun hp ↦ absurd (index_lt_of_execPath_of_isCanonicalSeq hα hj hi hp) (Nat.lt_asymm hij)

/-- If all command nodes in a canonical set are pairwise comparable, then its canonical sequence
ordering is unique. -/
theorem eq_of_isCanonicalSeq_of_comparable {N C : Type*} [ForestNamespace N]
    [DecidableEq N] [DecidableEq C] {α β : List (Cmd N C)}
    (hα : IsCanonicalSeq α) (hβ : IsCanonicalSeq β) (hset : α.toFinset = β.toFinset)
    (hcomp : ∀ σ ∈ α.toFinset, ∀ τ ∈ α.toFinset, Comparable σ.node τ.node) : α = β := by
  have hpwα := pairwise_execPath_of_isCanonicalSeq_of_comparable hα hcomp
  have hpwβ : β.Pairwise (ExecPath α.toFinset) :=
    hset ▸ pairwise_execPath_of_isCanonicalSeq_of_comparable hβ (hset ▸ hcomp)
  have : Std.Irrefl (ExecPath α.toFinset) := ⟨fun _ ↦ execPath_irrefl⟩
  have : Std.Antisymm (ExecPath α.toFinset) := ⟨fun _ _ h₁ h₂ ↦ absurd h₂ (execPath_asymm h₁)⟩
  exact List.Pairwise.eq_of_mem_iff hpwα hpwβ fun σ ↦ by
    rw [← List.mem_toFinset, ← List.mem_toFinset, hset]

/-- First non-canonical three-command example on `/a/b` and `/a/c`, containing a null command and
two distinct commands on `/a/c`. -/
def nonCanonicalExample1 {C : Type*} [DecidableEq C] (f₀ f₅ : C) : Finset (Cmd PathNode C) :=
  let pA := PathNode.root.child "a"
  {⟨pA.child "b", .dir, .file f₅⟩, ⟨pA.child "c", .file f₀, .empty⟩,
    ⟨pA.child "c", .file f₅, .file f₅⟩}

theorem nonCanonicalExample1_def {C : Type*} [DecidableEq C] (f₀ f₅ : C) :
    nonCanonicalExample1 f₀ f₅ =
      {⟨(PathNode.root.child "a").child "b", .dir, .file f₅⟩,
        ⟨(PathNode.root.child "a").child "c", .file f₀, .empty⟩,
        ⟨(PathNode.root.child "a").child "c", .file f₅, .file f₅⟩} := by
  unfold nonCanonicalExample1; rfl

/-- `nonCanonicalExample1 f₀ f₅` fails the non-null condition, hence is not canonical. -/
theorem not_isCanonicalSet_nonCanonicalExample1 {C : Type*} [DecidableEq C] (f₀ f₅ : C) :
    ¬ IsCanonicalSet (nonCanonicalExample1 f₀ f₅) := fun hcan ↦ by
  let σ₃ : Cmd PathNode C := ⟨(PathNode.root.child "a").child "c", .file f₅, .file f₅⟩
  exact (isCanonicalSet_iff.mp hcan).1 σ₃ (by simp [nonCanonicalExample1_def, σ₃])
    ((Cmd.isNull_iff σ₃).mpr rfl)

/-- `nonCanonicalExample1 f₀ f₅` also violates single-command-per-node on `/a/c`. -/
theorem exists_same_node_ne_nonCanonicalExample1 {C : Type*} [DecidableEq C] (f₀ f₅ : C) :
    ∃ σ ∈ nonCanonicalExample1 f₀ f₅, ∃ τ ∈ nonCanonicalExample1 f₀ f₅,
      σ ≠ τ ∧ σ.node = τ.node := by
  refine ⟨⟨(PathNode.root.child "a").child "c", .file f₀, .empty⟩, ?_,
    ⟨(PathNode.root.child "a").child "c", .file f₅, .file f₅⟩, ?_, ?_, rfl⟩
  · simp [nonCanonicalExample1_def]
  · simp [nonCanonicalExample1_def]
  · intro h; injection h with _ _ hout; nomatch hout

/-- Second non-canonical three-command example on `/a/b/c/d`, `/a`, and `/a/b`, missing the
intermediate command on `/a/b/c`. -/
def nonCanonicalExample2 {C : Type*} [DecidableEq C] (f_s : C) : Finset (Cmd PathNode C) :=
  let pA := PathNode.root.child "a"; let pAB := pA.child "b"; let pABC := pAB.child "c"
  {⟨pABC.child "d", .file f_s, .empty⟩, ⟨pA, .dir, .file f_s⟩, rmdir pAB}

theorem nonCanonicalExample2_def {C : Type*} [DecidableEq C] (f_s : C) :
    nonCanonicalExample2 f_s =
      {⟨(((PathNode.root.child "a").child "b").child "c").child "d", .file f_s, .empty⟩,
        ⟨PathNode.root.child "a", .dir, .file f_s⟩,
        rmdir ((PathNode.root.child "a").child "b")} := by
  unfold nonCanonicalExample2; rfl

/-- The first and third commands of `nonCanonicalExample2 f_s` are not `ExecChain`-connected. -/
theorem not_execChain_nonCanonicalExample2 {C : Type*} [DecidableEq C] (f_s : C) :
    ¬ ExecChain (nonCanonicalExample2 f_s)
      ⟨(((PathNode.root.child "a").child "b").child "c").child "d", .file f_s, .empty⟩
      (rmdir ((PathNode.root.child "a").child "b")) := by
  let pA := PathNode.root.child "a"; let pAB := pA.child "b"; let pABC := pAB.child "c"
  let σ₁ : Cmd PathNode C := ⟨pABC.child "d", .file f_s, .empty⟩
  have hno_out : ∀ τ ∈ nonCanonicalExample2 f_s, ¬ ExecOrder σ₁ τ := fun τ hτ ho ↦ by
    simp only [nonCanonicalExample2_def, Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases execOrder_iff.mp ho with hd | hc
    · have hp : some pABC = some τ.node := (isDestructorPair_iff.mp hd).1
      rcases hτ with rfl | rfl | rfl <;>
        (dsimp at hp
         exact absurd (congrArg (fun p ↦ p.components.length) (Option.some.inj hp)) (by decide))
    · nomatch (isConstructorPair_iff.mp hc).2.2.1
  have hno_in : ∀ τ ∈ nonCanonicalExample2 f_s, ¬ ExecOrder τ σ₁ := fun τ hτ ho ↦ by
    simp only [nonCanonicalExample2_def, Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases execOrder_iff.mp ho with hd | hc
    · have hp := (isDestructorPair_iff.mp hd).1
      rcases hτ with rfl | rfl | rfl
      · exact parent_ne_self _ hp
      · have hc : ([] : List String) = ["d", "c", "b", "a"] :=
          congrArg PathNode.components (Option.some.inj hp)
        nomatch hc
      · have hc : ["a"] = ["d", "c", "b", "a"] :=
          congrArg PathNode.components (Option.some.inj hp)
        nomatch hc
    · have hp : some pABC = some τ.node := (isConstructorPair_iff.mp hc).1
      rcases hτ with rfl | rfl | rfl <;>
        (dsimp at hp
         exact absurd (congrArg (fun p ↦ p.components.length) (Option.some.inj hp)) (by decide))
  intro hchain; rcases execChain_iff.mp hchain with hp | hp
  · suffices hfirst : ∀ {y},
        Relation.TransGen
          (fun a b ↦ a ∈ nonCanonicalExample2 f_s ∧ b ∈ nonCanonicalExample2 f_s ∧ ExecOrder a b)
          σ₁ y → False from hfirst (execPath_iff.mp hp)
    intro y hy; induction hy with
    | single hs => exact hno_out _ hs.2.1 hs.2.2
    | tail _ _ ih => exact ih
  · cases execPath_iff.mp hp with
    | single hs => exact hno_in _ hs.1 hs.2.2
    | tail _ hs => exact hno_in _ hs.1 hs.2.2

/-- The second and third commands of `nonCanonicalExample2 f_s` are `ExecChain`-connected. -/
theorem execChain_nonCanonicalExample2_second_third {C : Type*} [DecidableEq C] (f_s : C) :
    ExecChain (nonCanonicalExample2 f_s)
      ⟨PathNode.root.child "a", .dir, .file f_s⟩
      (rmdir ((PathNode.root.child "a").child "b")) :=
  execChain_iff.mpr (Or.inr (execPath_iff.mpr (.single
    ⟨by simp [nonCanonicalExample2_def], by simp [nonCanonicalExample2_def],
      execOrder_iff.mpr (Or.inl (isDestructorPair_iff.mpr ⟨rfl, by simp, rfl, rfl, by simp⟩))⟩)))

/-- `nonCanonicalExample2 f_s` is not a canonical command set. -/
theorem not_isCanonicalSet_nonCanonicalExample2 {C : Type*} [DecidableEq C] (f_s : C) :
    ¬ IsCanonicalSet (nonCanonicalExample2 f_s) := fun hcan ↦ by
  let pA := PathNode.root.child "a"; let pAB := pA.child "b"; let pABC := pAB.child "c"
  let σ₁ : Cmd PathNode C := ⟨pABC.child "d", .file f_s, .empty⟩
  let σ₃ : Cmd PathNode C := rmdir pAB
  have hanc : IsProperAncestor pAB (pABC.child "d") :=
    isProperAncestor_iff.mpr ⟨2, by omega, by simp [ForestNamespace.parent]; rfl⟩
  have hcomp : Comparable σ₁.node σ₃.node :=
    comparable_iff.mpr (Or.inr (isAncestor_of_isProperAncestor hanc))
  have hne : σ₁.node ≠ σ₃.node := fun h ↦ by
    have hc : ["d", "c", "b", "a"] = ["b", "a"] := congrArg PathNode.components h
    nomatch hc
  exact not_execChain_nonCanonicalExample2 f_s (isExecConnected_iff.mp
    (isCanonicalSet_iff.mp hcan).2.2 (by simp [nonCanonicalExample2_def])
    (by simp [nonCanonicalExample2_def]) hne hcomp)

/-- Adding `rmdir (/a/b/c)` to `nonCanonicalExample2 f_s` yields the canonical set
`exampleSetE f_s`. -/
theorem insert_rmdir_nonCanonicalExample2_eq_exampleSetE {C : Type*} [DecidableEq C] (f_s : C) :
    insert (rmdir (((PathNode.root.child "a").child "b").child "c")) (nonCanonicalExample2 f_s) =
      exampleSetE f_s := by
  let pA := PathNode.root.child "a"; let pAB := pA.child "b"; let pABC := pAB.child "c"
  ext σ
  rw [nonCanonicalExample2_def]
  change σ ∈ insert (rmdir pABC) _ ↔ σ ∈ ([⟨pABC.child "d", .file f_s, .empty⟩,
    rmdir pABC, rmdir pAB, ⟨pA, .dir, .file f_s⟩] : List (Cmd PathNode C)).toFinset
  simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false]
  tauto

/-- Uniqueness of the canonical ordering of `exampleSetE c`: `exampleSeqE c` is the unique
canonical sequence whose command set is `exampleSetE c`. -/
theorem isCanonicalSeq_and_toFinset_eq_exampleSetE_iff {C : Type*} [DecidableEq C] (c : C)
    (α : List (Cmd PathNode C)) :
    IsCanonicalSeq α ∧ α.toFinset = exampleSetE c ↔ α = exampleSeqE c := by
  refine ⟨fun ⟨hα, hset⟩ ↦ ?_, fun h ↦ h ▸ ⟨isCanonicalSeq_exampleSeqE c, rfl⟩⟩
  let pA := PathNode.root.child "a"; let pAB := pA.child "b"
  let pABC := pAB.child "c"; let pD := pABC.child "d"
  have hanc_all : ∀ σ ∈ exampleSetE c, IsAncestor σ.node pD := fun σ hσ ↦ by
    change σ ∈ ([⟨pD, .file c, .empty⟩, rmdir pABC, rmdir pAB,
      ⟨pA, .dir, .file c⟩] : List (Cmd PathNode C)).toFinset at hσ
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl | rfl
    · exact isAncestor_iff.mpr ⟨0, by simp⟩
    · exact isAncestor_iff.mpr ⟨1, by simp [ForestNamespace.parent]; rfl⟩
    · exact isAncestor_iff.mpr ⟨2, by simp [ForestNamespace.parent]; rfl⟩
    · exact isAncestor_iff.mpr ⟨3, by simp [ForestNamespace.parent]; rfl⟩
  refine eq_of_isCanonicalSeq_of_comparable hα (isCanonicalSeq_exampleSeqE c) hset ?_
  intro σ hσ τ hτ; rw [hset] at hσ hτ
  exact comparable_iff.mpr
    (isAncestor_or_isAncestor_of_isAncestor (hanc_all σ hσ) (hanc_all τ hτ))

/-- Direct `PathNode` composition check: `algCheckCanonicalSet (exampleSetE c) = true`. -/
theorem algCheckCanonicalSet_exampleSetE {C : Type*} [DecidableEq C] (c : C) :
    algCheckCanonicalSet (exampleSetE c) = true :=
  (algCheckCanonicalSet_eq_true_iff _).mpr (isCanonicalSet_exampleSetE c)

/-- Direct `PathNode` composition check: `algOrderCanonicalSet (exampleSetE c)` yields
`exampleSeqE c` and is semantically equivalent to it. -/
theorem algOrderCanonicalSet_exampleSetE {C : Type*} [DecidableEq C] (c : C) :
    algOrderCanonicalSet (exampleSetE c) = exampleSeqE c ∧
      IsCanonicalSeq (algOrderCanonicalSet (exampleSetE c)) ∧
      SemEquiv (algOrderCanonicalSet (exampleSetE c)) (exampleSeqE c) := by
  have ⟨hcan, hset⟩ := isCanonicalSeq_algOrderCanonicalSet (isCanonicalSet_exampleSetE c)
  have heq := (isCanonicalSeq_and_toFinset_eq_exampleSetE_iff c _).mp ⟨hcan, hset⟩
  exact ⟨heq, hcan, heq ▸ semEquiv_refl _⟩

end UniquenessAndExamples

end Papers.arxiv_2302_09666
end
