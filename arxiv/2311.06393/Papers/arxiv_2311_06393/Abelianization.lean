module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Saha and K. V. Krishna,
   "A Branch Group in a Class of Non-Contracting Weakly Regular Branch Groups",
   arXiv:2311.06393 (v1), https://arxiv.org/abs/2311.06393v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ArithmeticLattice.Arithmetic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Papers.arxiv_2311_06393.RelatorFree

import TauCeti.GroupTheory.Abelianization.Basic

/-!
# Exponent Sums, Abelianization, Non-Just-Infiniteness, and the Word Problem for $G_d$

This module formalizes the first half of Section 4 of Sagar Saha and
K. V. Krishna (`arXiv:2311.06393v1`), establishing:
1. Vanishing of signed generator exponent sums $|w|_{a_i} = 0$ for every relator $w$ of $G_d$ when
   $d \ge 3$ is odd, together with the induced exponent-sum homomorphisms `sahaGroupExpSumHom` and
   `sahaGroupTotalExpSumHom`.
2. Refutation of exponent-sum vanishing for even $d$ via the $G_4$ relator `evenRelatorWord4`.
3. Identification of `[G_d, G_d]` with the kernel of `sahaGroupExpSumHom` and explicit
   isomorphisms `Abelianization (sahaGroup d) ≃* (Fin d → Multiplicative ℤ)` and
   `sahaGroup d ⧸ commutator (sahaGroup d) ≃* (Fin d → Multiplicative ℤ)` for odd $d \ge 3$.
4. Non-just-infiniteness of $G_d$ for odd $d \ge 3$ (`not_isJustInfinite_sahaGroup`).
5. An executable wreath-recursion word-problem decision algorithm `sahaWordProblem` implementing
   the paper's `Id-Br` procedure, together with soundness, completeness, and decidable word
   equality `decideSahaSignedEvalEq`.

## Main declarations

- `signedExpSum_eq_zero_of_sahaSignedEval_eq_one`, `signedExpSum_eq_of_sahaSignedEval_eq`,
  `signedTotalExpSum_eq_zero_of_sahaSignedEval_eq_one`, `sahaGroupExpSumHom`,
  `sahaGroupExpSumHom_surjective`, `sahaGroupTotalExpSumHom`
- `exists_sahaSignedEval_eq_one_signedExpSum_ne_zero_four`,
  `not_forall_signedExpSum_eq_zero_of_sahaSignedEval_eq_one_four`
- `commutator_sahaGroup_eq_ker_expSumHom`, `mem_commutator_sahaGroup_iff_expSumHom`,
  `sahaSignedEval_mem_commutator_sahaGroup_iff`, `sahaGroupAbelianizationMulEquiv`,
  `sahaGroupQuotCommutatorMulEquiv`
- `commutator_sahaGroup_ne_bot`, `infinite_sahaGroup`, `not_isJustInfinite_sahaGroup`
- `sahaWordProblem`, `sahaWordProblem_eq_true_iff`, `decideSahaSignedEvalEq`,
  `decideSahaSignedEvalEq_eq_true_iff`, `decidableSahaSignedEvalEqOne`,
  `decidableSahaSignedEvalEq`

## Source correspondence

- `main.tex` (`arXiv:2311.06393v1`), Section 4:
  - Theorem : `signedExpSum_eq_zero_of_sahaSignedEval_eq_one`,
    `signedTotalExpSum_eq_zero_of_sahaSignedEval_eq_one`, `sahaGroupExpSumHom`,
    `sahaGroupTotalExpSumHom`.
  - Remark 4.2: `exists_sahaSignedEval_eq_one_signedExpSum_ne_zero_four`,
    `not_forall_signedExpSum_eq_zero_of_sahaSignedEval_eq_one_four`.
  - Theorem : `commutator_sahaGroup_eq_ker_expSumHom`,
    `sahaGroupAbelianizationMulEquiv`, `sahaGroupQuotCommutatorMulEquiv`.
  - Corollary 4.4: `not_isJustInfinite_sahaGroup`.
  - Theorem 4.5 (`Id-Br` algorithm): `sahaWordProblem`, `sahaWordProblem_eq_true_iff`,
    `decideSahaSignedEvalEq`, `decideSahaSignedEvalEq_eq_true_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_06393

open TreeAut
open scoped commutatorElement

section ExponentSumsAndCyclicShifts

private theorem mul_eq_one_comm_group {G : Type*} [Group G] {a b : G} :
    a * b = 1 ↔ b * a = 1 :=
  ⟨fun h ↦ by
    have ha : a = b⁻¹ := eq_inv_of_mul_eq_one_left h
    rw [ha, mul_inv_cancel],
   fun h ↦ by
    have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_left h
    rw [hb, mul_inv_cancel]⟩

private theorem sahaSignedEval_reduce {d : ℕ} (w : List (Fin d × Bool)) :
    sahaSignedEval (FreeGroup.reduce w) = sahaSignedEval w := by
  rw [sahaSignedEval_eq_freeGroupLift, FreeGroup.reduce.self, ← sahaSignedEval_eq_freeGroupLift]

private theorem signedExpSum_eq_of_red_step {d : ℕ} {w₁ w₂ : List (Fin d × Bool)}
    (h : FreeGroup.Red.Step w₁ w₂) (i : Fin d) :
    signedExpSum w₁ i = signedExpSum w₂ i := by
  cases h with
  | not =>
    rename_i u v j b
    rw [signedExpSum_append, signedExpSum_append, signedExpSum_cons, signedExpSum_cons]
    have hzero : literalExp (j, b) i + literalExp (j, !b) i = 0 := by
      rcases b <;> rw [literalExp_def, literalExp_def] <;> split_ifs <;> simp
    omega

private theorem signedExpSum_eq_of_red {d : ℕ} {w₁ w₂ : List (Fin d × Bool)}
    (h : FreeGroup.Red w₁ w₂) (i : Fin d) :
    signedExpSum w₁ i = signedExpSum w₂ i := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (signedExpSum_eq_of_red_step hstep i)

private theorem signedExpSum_reduce {d : ℕ} (w : List (Fin d × Bool)) (i : Fin d) :
    signedExpSum (FreeGroup.reduce w) i = signedExpSum w i :=
  (signedExpSum_eq_of_red FreeGroup.reduce.red i).symm

/-- Locate the first adjacent `(true, false)` sign pair in a signed word, returning `(prefix, rest)`
when found. -/
def sahaSplitAtTrueFalse {α : Type*} :
    List (α × Bool) → Option (List (α × Bool) × List (α × Bool))
  | (a, true) :: (b, false) :: rest => some ([], (a, true) :: (b, false) :: rest)
  | x :: y :: rest => (sahaSplitAtTrueFalse (y :: rest)).map fun p ↦ (x :: p.1, p.2)
  | _ => none

private theorem sahaSplitAtTrueFalse_eq_some_spec {α : Type*} :
    ∀ {w u v : List (α × Bool)},
      sahaSplitAtTrueFalse w = some (u, v) →
        w = u ++ v ∧ ∃ (j i : α) (rest : List (α × Bool)), v = (j, true) :: (i, false) :: rest
  | [], _, _, h => by simp [sahaSplitAtTrueFalse] at h
  | [_], _, _, h => by simp [sahaSplitAtTrueFalse] at h
  | (a, true) :: (b, false) :: rest, u, v, h => by
    simp only [sahaSplitAtTrueFalse, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, a, b, rest, rfl⟩
  | (a, true) :: (b, true) :: rest, u, v, h => by
    simp only [sahaSplitAtTrueFalse, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨u', v'⟩, hrec, hpair⟩
    have hsplit := sahaSplitAtTrueFalse_eq_some_spec hrec
    cases hpair
    exact ⟨by simp [hsplit.1], hsplit.2⟩
  | (a, false) :: y :: rest, u, v, h => by
    simp only [sahaSplitAtTrueFalse, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨u', v'⟩, hrec, hpair⟩
    have hsplit := sahaSplitAtTrueFalse_eq_some_spec hrec
    cases hpair
    exact ⟨by simp [hsplit.1], hsplit.2⟩

private theorem sahaSplitAtTrueFalse_none_head_false {α : Type*} :
    ∀ {x : α × Bool} {rest : List (α × Bool)},
      sahaSplitAtTrueFalse (x :: rest) = none →
      (∃ p ∈ x :: rest, p.2 = false) →
      x.2 = false
  | (a, false), _, _, _ => rfl
  | (a, true), [], _, ⟨p, hp, hpf⟩ => by
    simp only [List.mem_singleton] at hp
    subst hp
    simp at hpf
  | (a, true), (b, false) :: rest, hnone, _ => by
    simp [sahaSplitAtTrueFalse] at hnone
  | (a, true), (b, true) :: rest, hnone, ⟨p, hp, hpf⟩ => by
    simp only [sahaSplitAtTrueFalse, Option.map_eq_none_iff] at hnone
    have hp' : p ∈ (b, true) :: rest := by
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · simp at hpf
      · exact List.mem_cons.mpr hp'
    have hfalse := sahaSplitAtTrueFalse_none_head_false hnone ⟨p, hp', hpf⟩
    simp at hfalse

private theorem sahaSplitAtTrueFalse_none_last_true {α : Type*} :
    ∀ {w : List (α × Bool)},
      sahaSplitAtTrueFalse w = none →
      (∃ p ∈ w, p.2 = true) →
      ∃ (u : List (α × Bool)) (j : α), w = u ++ [(j, true)]
  | [], _, ⟨_, hp, _⟩ => by simp at hp
  | [(j, b)], _, ⟨p, hp, hpt⟩ => by
    simp only [List.mem_singleton] at hp
    subst hp
    cases b
    · simp at hpt
    · exact ⟨[], j, rfl⟩
  | x :: y :: rest, hnone, ⟨p, hp, hpt⟩ => by
    have hrec : sahaSplitAtTrueFalse (y :: rest) = none := by
      rcases x with ⟨a, _ | _⟩ <;> rcases y with ⟨b, _ | _⟩
      · simpa [sahaSplitAtTrueFalse] using hnone
      · simpa [sahaSplitAtTrueFalse] using hnone
      · simp [sahaSplitAtTrueFalse] at hnone
      · simpa [sahaSplitAtTrueFalse] using hnone
    by_cases hy : ∃ q ∈ y :: rest, q.2 = true
    · obtain ⟨u, j, hu⟩ := sahaSplitAtTrueFalse_none_last_true hrec hy
      exact ⟨x :: u, j, by rw [hu, List.cons_append]⟩
    · exfalso
      have hx_true : x.2 = true := by
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hpt
        · exact absurd ⟨p, List.mem_cons.mpr hp', hpt⟩ hy
      have hy_false : y.2 = false := by
        by_contra hyt
        exact hy ⟨y, by simp, Bool.eq_true_of_not_eq_false hyt⟩
      rcases x with ⟨a, bx⟩
      rcases y with ⟨b, by_⟩
      simp only at hx_true hy_false
      subst hx_true hy_false
      simp [sahaSplitAtTrueFalse] at hnone

/-- Cyclically shift a signed word to place a `(true, false)` transition at the front. -/
def sahaCyclicTrueFalseShift {α : Type*} (w : List (α × Bool)) : List (α × Bool) :=
  match sahaSplitAtTrueFalse w with
  | some (u, v) => v ++ u
  | none =>
    match w.reverse with
    | p :: revInit => p :: revInit.reverse
    | [] => []

private theorem length_sahaCyclicTrueFalseShift {α : Type*} (w : List (α × Bool)) :
    (sahaCyclicTrueFalseShift w).length = w.length := by
  dsimp only [sahaCyclicTrueFalseShift]
  cases hsplit : sahaSplitAtTrueFalse w with
  | some uv =>
    have hspec := (sahaSplitAtTrueFalse_eq_some_spec hsplit).1
    rw [List.length_append, add_comm, ← List.length_append, ← hspec]
  | none =>
    cases hrev : w.reverse with
    | nil =>
      rw [List.reverse_eq_nil_iff] at hrev
      subst hrev
      rfl
    | cons p revInit =>
      have hw_len : w.length = revInit.length + 1 := by
        rw [← List.length_reverse, hrev, List.length_cons]
      simp [hw_len]

private theorem sahaCyclicTrueFalseShift_spec {α : Type*} {w : List (α × Bool)}
    (ht : ∃ p ∈ w, p.2 = true) (hf : ∃ p ∈ w, p.2 = false) :
    ∃ (u v : List (α × Bool)),
      w = u ++ v ∧
      sahaCyclicTrueFalseShift w = v ++ u ∧
      ∃ (j i : α) (rest : List (α × Bool)), v ++ u = (j, true) :: (i, false) :: rest := by
  cases hsplit : sahaSplitAtTrueFalse w with
  | some uv =>
    rcases uv with ⟨u, v⟩
    obtain ⟨hw, j, i, rest, hveq⟩ := sahaSplitAtTrueFalse_eq_some_spec hsplit
    refine ⟨u, v, hw, ?_, j, i, rest ++ u, ?_⟩
    · simp [sahaCyclicTrueFalseShift, hsplit]
    · rw [hveq]
      rfl
  | none =>
    obtain ⟨u, j, rfl⟩ := sahaSplitAtTrueFalse_none_last_true hsplit ht
    have hu_false : ∃ p ∈ u, p.2 = false := by
      rcases hf with ⟨p, hp, hpf⟩
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact ⟨p, hp, hpf⟩
      · simp at hpf
    rcases u with _ | ⟨⟨i, b⟩, rest⟩
    · simp at hu_false
    · obtain ⟨p, hp, hpf⟩ := hu_false
      have hp' : p ∈ ((i, b) :: rest) ++ [(j, true)] := List.mem_append_left _ hp
      have hb : b = false := sahaSplitAtTrueFalse_none_head_false hsplit ⟨p, hp', hpf⟩
      subst hb
      refine ⟨(i, false) :: rest, [(j, true)], rfl, ?_, j, i, rest, rfl⟩
      rw [sahaCyclicTrueFalseShift, hsplit]
      simp

private theorem length_reduce_sahaSectionWord_pair_le_one {d : ℕ} {j i : Fin d}
    (hji : j ≠ i) (x : Fin d) :
    (FreeGroup.reduce (sahaSectionWord [(j, true), (i, false)] x)).length ≤ 1 := by
  rw [sahaSectionWord_cons, sahaSectionWord_cons, sahaSectionWord_nil, sahaWordPerm_cons,
    sahaWordPerm_nil, mul_one, List.append_nil, Equiv.Perm.one_apply]
  by_cases hxi : x = i
  · have hs1 : sahaLiteralSection (i, false) i = [(cycSucc i, false)] := by
      rw [sahaLiteralSection_def]
      simp
    rw [hxi, Equiv.swap_apply_left, hs1]
    by_cases hcj : cycSucc i = j
    · have hs2 : sahaLiteralSection (cycSucc i, true) (cycSucc i) = [(cycSucc i, true)] := by
        rw [sahaLiteralSection_def]
        simp
      rw [← hcj, hs2]
      simp
    · have hcc : cycSucc i ≠ cycSucc j := fun h ↦ hji (cycSucc_injective h).symm
      have hs2 : sahaLiteralSection (j, true) (cycSucc i) = [] := by
        rw [sahaLiteralSection_def]
        simp [hcj, hcc]
      rw [hs2, List.nil_append]
      exact FreeGroup.reduce.red.length_le
  · by_cases hxs : x = cycSucc i
    · have hs1 : sahaLiteralSection (i, false) (cycSucc i) = [(i, false)] := by
        rw [sahaLiteralSection_def]
        simp
      rw [hxs, Equiv.swap_apply_right, hs1, sahaLiteralSection_def]
      by_cases hcj : i = cycSucc j
      · rw [hcj]
        by_cases hself : cycSucc j = j
        · rw [hself]
          simp
        · simp [hself]
      · simp only [hji.symm, hcj, ↓reduceIte, List.nil_append]
        exact FreeGroup.reduce.red.length_le
    · have hs1 : sahaLiteralSection (i, false) x = [] := by
        rw [sahaLiteralSection_def]
        simp [hxi, hxs]
      rw [hs1, List.append_nil]
      exact FreeGroup.reduce.red.length_le.trans (length_sahaLiteralSection_le_one _ _)

private theorem length_reduce_sahaSectionWord_cons_true_false_lt {d : ℕ}
    {j i : Fin d} (hji : j ≠ i) (rest : List (Fin d × Bool)) (x : Fin d) :
    (FreeGroup.reduce (sahaSectionWord ((j, true) :: (i, false) :: rest) x)).length <
      ((j, true) :: (i, false) :: rest).length := by
  change (FreeGroup.reduce (sahaSectionWord ([(j, true), (i, false)] ++ rest) x)).length <
    rest.length + 2
  rw [sahaSectionWord_append]
  set M := sahaSectionWord [(j, true), (i, false)] (sahaWordPerm rest x)
  set R := sahaSectionWord rest x
  have hmk : FreeGroup.mk (M ++ R) = FreeGroup.mk (FreeGroup.reduce M ++ R) := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, FreeGroup.reduce.self]
  rw [FreeGroup.reduce.sound hmk]
  have hred : (FreeGroup.reduce (FreeGroup.reduce M ++ R)).length ≤
      (FreeGroup.reduce M ++ R).length := FreeGroup.reduce.red.length_le
  have hM : (FreeGroup.reduce M).length ≤ 1 := length_reduce_sahaSectionWord_pair_le_one hji _
  have hR : R.length ≤ rest.length := length_sahaSectionWord_le rest x
  rw [List.length_append] at hred
  omega

private theorem sahaSignedEval_ne_one_of_all_true {d : ℕ} (hd : 3 ≤ d)
    {w : List (Fin d × Bool)} (hw : w ≠ []) (htrue : ∀ p ∈ w, p.2 = true) :
    sahaSignedEval w ≠ 1 := by
  have hw_eq : ∀ u : List (Fin d × Bool), (∀ p ∈ u, p.2 = true) →
      u = (u.map Prod.fst).map (·, true) := by
    intro u hu
    induction u with
    | nil => rfl
    | cons p u ih =>
      rcases p with ⟨a, b⟩
      have hb : b = true := hu (a, b) (by simp)
      subst hb
      rw [List.map_cons, List.map_cons, ← ih (fun q hq ↦ hu q (by simp [hq]))]
  have hne : w.map Prod.fst ≠ [] := by simpa using hw
  rw [hw_eq w htrue, sahaSignedEval_map_true]
  exact sahaPosEval_ne_one hd hne

private theorem sahaSignedEval_ne_one_of_all_false {d : ℕ} (hd : 3 ≤ d)
    {w : List (Fin d × Bool)} (hw : w ≠ []) (hfalse : ∀ p ∈ w, p.2 = false) :
    sahaSignedEval w ≠ 1 := by
  intro heval
  have hinv_ne : FreeGroup.invRev w ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [FreeGroup.invRev, List.length_reverse, List.length_map, List.length_nil,
      List.length_eq_zero_iff] at hlen
    exact hw hlen
  have hinv_true : ∀ p ∈ FreeGroup.invRev w, p.2 = true := by
    intro p hp
    rw [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    simp [hfalse q hq]
  have hinv_eval : sahaSignedEval (FreeGroup.invRev w) = 1 := by
    rw [sahaSignedEval_invRev, heval, inv_one]
  exact sahaSignedEval_ne_one_of_all_true hd hinv_ne hinv_true hinv_eval

end ExponentSumsAndCyclicShifts

/-! ### 1. Vanishing of Exponent Sums on Relators and Abelianization (Theorems 4.1 & 4.3) -/

section AbelianizationSection

/-- For odd $d \ge 3$, every signed word `w` evaluating to the identity in $G_d$ has zero
exponent sum $|w|_{a_i} = 0$ for every generator index $i \in \mathrm{Fin}\,d$. -/
theorem signedExpSum_eq_zero_of_sahaSignedEval_eq_one {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {w : List (Fin d × Bool)} (hw : sahaSignedEval w = 1) (i : Fin d) :
    signedExpSum w i = 0 := by
  suffices ∀ (n : ℕ) (u : List (Fin d × Bool)), u.length = n → sahaSignedEval u = 1 →
      ∀ k : Fin d, signedExpSum u k = 0 from
    this w.length w rfl hw i
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hlen hu_eval k
    by_cases hnil : u = []
    · subst hnil
      simp
    · have ht : ∃ p ∈ u, p.2 = true := by
        by_contra hnt
        push Not at hnt
        have hfalse : ∀ p ∈ u, p.2 = false := fun p hp ↦ Bool.eq_false_iff.mpr (hnt p hp)
        exact sahaSignedEval_ne_one_of_all_false hd hnil hfalse hu_eval
      have hf : ∃ p ∈ u, p.2 = false := by
        by_contra hnf
        push Not at hnf
        have htrue : ∀ p ∈ u, p.2 = true := fun p hp ↦ Bool.eq_true_of_not_eq_false (hnf p hp)
        exact sahaSignedEval_ne_one_of_all_true hd hnil htrue hu_eval
      obtain ⟨u₁, u₂, rfl, hshift, j, i', rest, hform⟩ := sahaCyclicTrueFalseShift_spec ht hf
      have heval_shift : sahaSignedEval (u₂ ++ u₁) = 1 := by
        rwa [sahaSignedEval_append, mul_eq_one_comm_group, ← sahaSignedEval_append]
      have hexp_shift : ∀ m : Fin d, signedExpSum (u₂ ++ u₁) m = signedExpSum (u₁ ++ u₂) m := by
        intro m
        rw [signedExpSum_append, signedExpSum_append, add_comm]
      have hlen_shift : (u₂ ++ u₁).length = n := by
        rwa [List.length_append, add_comm, ← List.length_append]
      rw [← hexp_shift k]
      rw [hform] at heval_shift hlen_shift
      by_cases hji : j = i'
      · subst hji
        have hrest_eval : sahaSignedEval rest = 1 := by
          simpa [sahaSignedEval_cons, mul_assoc] using heval_shift
        have hrest_lt : rest.length < n := by
          simp only [List.length_cons] at hlen_shift
          omega
        have hrest_exp : signedExpSum rest k = 0 := ih rest.length hrest_lt rest rfl hrest_eval k
        rw [hform, signedExpSum_cons, signedExpSum_cons, literalExp_def, literalExp_def, hrest_exp]
        split_ifs <;> simp
      · have hsec_zero : ∀ x m : Fin d,
            signedExpSum (sahaSectionWord ((j, true) :: (i', false) :: rest) x) m = 0 := by
          intro x m
          set s := FreeGroup.reduce (sahaSectionWord ((j, true) :: (i', false) :: rest) x)
          have hs_lt : s.length < n :=
            hlen_shift ▸ length_reduce_sahaSectionWord_cons_true_false_lt hji rest x
          have hs_eval : sahaSignedEval s = 1 := by
            rw [sahaSignedEval_reduce, sahaSignedEval_sahaSectionWord, heval_shift,
              one_restrictLetter]
          rw [← signedExpSum_reduce]
          exact ih s.length hs_lt s rfl hs_eval m
        have hsum_zero : ∀ m : Fin d,
            ∑ x : Fin d,
              signedExpSum (sahaSectionWord ((j, true) :: (i', false) :: rest) x) m = 0 :=
          fun m ↦ Finset.sum_eq_zero fun x _ ↦ hsec_zero x m
        rw [hform]
        exact signedExpSum_eq_zero_of_odd (by omega) hodd hsum_zero k

/-- For odd $d \ge 3$, two signed words evaluating to the same element of $G_d$ have identical
generator exponent sums on every generator $i \in \mathrm{Fin}\,d$. -/
theorem signedExpSum_eq_of_sahaSignedEval_eq {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {w₁ w₂ : List (Fin d × Bool)} (h : sahaSignedEval w₁ = sahaSignedEval w₂) (i : Fin d) :
    signedExpSum w₁ i = signedExpSum w₂ i := by
  have heval : sahaSignedEval (w₁ ++ FreeGroup.invRev w₂) = 1 := by
    rw [sahaSignedEval_append, sahaSignedEval_invRev, h, mul_inv_cancel]
  have hzero := signedExpSum_eq_zero_of_sahaSignedEval_eq_one hd hodd heval i
  rw [signedExpSum_append, signedExpSum_invRev] at hzero
  omega

/-- For odd $d \ge 3$, every relator word `w` of $G_d$ has zero total exponent sum $|w|_A = 0$. -/
theorem signedTotalExpSum_eq_zero_of_sahaSignedEval_eq_one {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {w : List (Fin d × Bool)} (hw : sahaSignedEval w = 1) :
    signedTotalExpSum w = 0 := by
  rw [signedTotalExpSum_def]
  exact Finset.sum_eq_zero fun i _ ↦ signedExpSum_eq_zero_of_sahaSignedEval_eq_one hd hodd hw i

/-- Well-defined exponent-sum homomorphism $G_d \to \mathbb{Z}^d$ (into `Fin d → Multiplicative ℤ`)
for odd $d \ge 3$, sending `sahaSignedEval w` to `fun i ↦ Multiplicative.ofAdd (signedExpSum w i)`.
-/
noncomputable def sahaGroupExpSumHom {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    sahaGroup d →* (Fin d → Multiplicative ℤ) where
  toFun g i := Multiplicative.ofAdd
    (signedExpSum (Classical.choose (mem_sahaGroup_iff_exists_sahaSignedEval.mp g.2)) i)
  map_one' := by
    ext i
    have hspec : sahaSignedEval
        (Classical.choose (mem_sahaGroup_iff_exists_sahaSignedEval.mp (1 : sahaGroup d).2)) =
        1 :=
      (Classical.choose_spec (mem_sahaGroup_iff_exists_sahaSignedEval.mp (1 : sahaGroup d).2))
    simp [signedExpSum_eq_zero_of_sahaSignedEval_eq_one hd hodd hspec i]
  map_mul' g₁ g₂ := by
    ext i
    set w₁ := Classical.choose (mem_sahaGroup_iff_exists_sahaSignedEval.mp g₁.2)
    set w₂ := Classical.choose (mem_sahaGroup_iff_exists_sahaSignedEval.mp g₂.2)
    set w₁₂ := Classical.choose (mem_sahaGroup_iff_exists_sahaSignedEval.mp (g₁ * g₂).2)
    have h₁ : sahaSignedEval w₁ = g₁.1 :=
      Classical.choose_spec (mem_sahaGroup_iff_exists_sahaSignedEval.mp g₁.2)
    have h₂ : sahaSignedEval w₂ = g₂.1 :=
      Classical.choose_spec (mem_sahaGroup_iff_exists_sahaSignedEval.mp g₂.2)
    have h₁₂ : sahaSignedEval w₁₂ = (g₁ * g₂).1 :=
      Classical.choose_spec (mem_sahaGroup_iff_exists_sahaSignedEval.mp (g₁ * g₂).2)
    have heq : sahaSignedEval w₁₂ = sahaSignedEval (w₁ ++ w₂) := by
      rw [h₁₂, Subgroup.coe_mul, ← h₁, ← h₂, sahaSignedEval_append]
    rw [Pi.mul_apply, ← ofAdd_add, ← signedExpSum_append]
    exact congrArg Multiplicative.ofAdd (signedExpSum_eq_of_sahaSignedEval_eq hd hodd heq i)

@[simp, grind =]
theorem sahaGroupExpSumHom_apply_sahaSignedEval {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (w : List (Fin d × Bool)) (i : Fin d) :
    sahaGroupExpSumHom hd hodd ⟨sahaSignedEval w, sahaSignedEval_mem_sahaGroup w⟩ i =
      Multiplicative.ofAdd (signedExpSum w i) := by
  change Multiplicative.ofAdd (signedExpSum _ i) = Multiplicative.ofAdd (signedExpSum w i)
  have hspec := Classical.choose_spec (mem_sahaGroup_iff_exists_sahaSignedEval.mp
    (sahaSignedEval_mem_sahaGroup w))
  exact congrArg Multiplicative.ofAdd (signedExpSum_eq_of_sahaSignedEval_eq hd hodd hspec i)

@[simp, grind =]
theorem sahaGroupExpSumHom_apply_sahaGen {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (i j : Fin d) :
    sahaGroupExpSumHom hd hodd ⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩ j =
      Multiplicative.ofAdd (if i = j then 1 else 0) := by
  have hgen : (⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩ : sahaGroup d) =
      ⟨sahaSignedEval [(i, true)], sahaSignedEval_mem_sahaGroup [(i, true)]⟩ := by
    ext1
    simp
  rw [hgen, sahaGroupExpSumHom_apply_sahaSignedEval, signedExpSum_singleton, literalExp_def]
  simp

/-- For odd $d \ge 3$, `sahaGroupExpSumHom hd hodd : sahaGroup d →* (Fin d → Multiplicative ℤ)` is
surjective. -/
theorem sahaGroupExpSumHom_surjective {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    Function.Surjective (sahaGroupExpSumHom hd hodd) := by
  intro f
  let a : Fin d → sahaGroup d := fun i ↦ ⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩
  refine ⟨((List.finRange d).map fun i ↦ a i ^ (f i).toAdd).prod, ?_⟩
  ext j
  have hprod_eval : ∀ (L : List (Fin d)) (k : Fin d),
      sahaGroupExpSumHom hd hodd (L.map fun i ↦ a i ^ (f i).toAdd).prod k =
        (L.map fun i ↦ (sahaGroupExpSumHom hd hodd (a i) k) ^ (f i).toAdd).prod := by
    intro L k
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons, map_mul, map_zpow, Pi.mul_apply, Pi.pow_apply, ih,
        List.map_cons, List.prod_cons]
  rw [hprod_eval]
  have hterm : (fun i ↦ sahaGroupExpSumHom hd hodd (a i) j ^ (f i).toAdd) =
      fun i ↦ if i = j then f j else 1 := by
    ext1 i
    simp only [a, sahaGroupExpSumHom_apply_sahaGen]
    split_ifs with hij
    · subst hij
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    · simp
  simp [hterm, ← Fin.prod_univ_def]

/-- Total exponent-sum homomorphism $G_d \to \mathbb{Z}$ (into `Multiplicative ℤ`) for odd
$d \ge 3$, sending `sahaSignedEval w` to `Multiplicative.ofAdd (signedTotalExpSum w)`. -/
noncomputable def sahaGroupTotalExpSumHom {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    sahaGroup d →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (∑ i : Fin d, (sahaGroupExpSumHom hd hodd g i).toAdd)
  map_one' := by simp
  map_mul' g₁ g₂ := by simp [Finset.sum_add_distrib, ofAdd_add]

@[simp, grind =]
theorem sahaGroupTotalExpSumHom_apply_sahaSignedEval {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (w : List (Fin d × Bool)) :
    sahaGroupTotalExpSumHom hd hodd ⟨sahaSignedEval w, sahaSignedEval_mem_sahaGroup w⟩ =
      Multiplicative.ofAdd (signedTotalExpSum w) := by
  change Multiplicative.ofAdd _ = Multiplicative.ofAdd (signedTotalExpSum w)
  simp [sahaGroupExpSumHom_apply_sahaSignedEval, signedTotalExpSum_def]

@[simp, grind =]
theorem sahaGroupTotalExpSumHom_apply_sahaGen {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (i : Fin d) :
    sahaGroupTotalExpSumHom hd hodd ⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩ =
      Multiplicative.ofAdd 1 := by
  change Multiplicative.ofAdd _ = Multiplicative.ofAdd 1
  simp [sahaGroupExpSumHom_apply_sahaGen]

/-- When $d = 4$ (even), there exists a signed word (`evenRelatorWord4`) evaluating to $1$ in $G_4$
whose generator exponent sums are all nonzero. -/
theorem exists_sahaSignedEval_eq_one_signedExpSum_ne_zero_four :
    ∃ w : List (Fin 4 × Bool), sahaSignedEval w = 1 ∧ ∀ i : Fin 4, signedExpSum w i ≠ 0 :=
  ⟨evenRelatorWord4, sahaSignedEval_evenRelatorWord4, signedExpSum_evenRelatorWord4_ne_zero⟩

/-- Direct refutation at $d = 4$ of the odd-$d$ exponent-sum vanishing property for relators of
$G_d$. -/
theorem not_forall_signedExpSum_eq_zero_of_sahaSignedEval_eq_one_four :
    ¬ (∀ w : List (Fin 4 × Bool), sahaSignedEval w = 1 → ∀ i : Fin 4, signedExpSum w i = 0) :=
  fun h ↦ signedExpSum_evenRelatorWord4_ne_zero 0
    (h evenRelatorWord4 sahaSignedEval_evenRelatorWord4 0)

private theorem abelianization_of_sahaSignedEval {d : ℕ} (w : List (Fin d × Bool)) :
    Group.Abelianization.of (⟨sahaSignedEval w, sahaSignedEval_mem_sahaGroup w⟩ : sahaGroup d) =
      ∏ i : Fin d, (Group.Abelianization.of ⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩) ^
        signedExpSum w i := by
  induction w with
  | nil =>
    have h1 : (⟨sahaSignedEval ([] : List (Fin d × Bool)),
        sahaSignedEval_mem_sahaGroup []⟩ : sahaGroup d) = 1 :=
      Subtype.ext sahaSignedEval_nil
    simp only [h1, map_one, signedExpSum_nil, zpow_zero, Finset.prod_const_one]
  | cons p w ih =>
    rcases p with ⟨j, b⟩
    have hmul :
        (⟨sahaSignedEval ((j, b) :: w), sahaSignedEval_mem_sahaGroup _⟩ : sahaGroup d) =
          ⟨sahaLiteralEval (j, b), sahaSignedEval_mem_sahaGroup [(j, b)]⟩ *
            ⟨sahaSignedEval w, sahaSignedEval_mem_sahaGroup w⟩ := by
      ext1
      simp
    have hlit :
        Group.Abelianization.of
            (⟨sahaLiteralEval (j, b), sahaSignedEval_mem_sahaGroup [(j, b)]⟩ : sahaGroup d) =
          ∏ i : Fin d, (Group.Abelianization.of ⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩) ^
            literalExp (j, b) i := by
      have hsingle : ∀ i : Fin d, i ≠ j →
          (Group.Abelianization.of (⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩ : sahaGroup d)) ^
            literalExp (j, b) i = 1 := by
        intro i hij
        simp [literalExp_def, hij.symm]
      rw [Finset.prod_eq_single j (fun i _ hij ↦ hsingle i hij)
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp only [literalExp_def, ↓reduceIte]
      cases b with
      | true => simp
      | false =>
        have hlit_eq : (⟨sahaLiteralEval (j, false),
            sahaSignedEval_mem_sahaGroup [(j, false)]⟩ : sahaGroup d) =
            (⟨sahaGen d j, sahaGen_mem_sahaGroup d j⟩ : sahaGroup d)⁻¹ :=
          Subtype.ext (sahaLiteralEval_false j)
        rw [hlit_eq, map_inv]
        simp
    rw [hmul, map_mul, hlit, ih, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_add, signedExpSum_cons]

/-- For odd $d \ge 3$, the commutator subgroup of $G_d$ equals the kernel of `sahaGroupExpSumHom`.
-/
theorem commutator_sahaGroup_eq_ker_expSumHom {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    commutator (sahaGroup d) = (sahaGroupExpSumHom hd hodd).ker := by
  refine le_antisymm (Group.Abelianization.commutator_le_ker _) fun g hg ↦ ?_
  rw [MonoidHom.mem_ker] at hg
  obtain ⟨w, hw⟩ := mem_sahaGroup_iff_exists_sahaSignedEval.mp g.2
  have hg_eq : g = ⟨sahaSignedEval w, sahaSignedEval_mem_sahaGroup w⟩ := Subtype.ext hw.symm
  rw [hg_eq] at hg ⊢
  have hexp : ∀ i : Fin d, signedExpSum w i = 0 := by
    intro i
    have hi := congrFun hg i
    simpa [sahaGroupExpSumHom_apply_sahaSignedEval] using hi
  rw [← Group.Abelianization.of_eq_one_iff, abelianization_of_sahaSignedEval]
  simp [hexp]

/-- For odd $d \ge 3$, an element `g : sahaGroup d` lies in `commutator (sahaGroup d)` iff all
coordinates of `sahaGroupExpSumHom hd hodd g` are `1`. -/
@[grind =]
theorem mem_commutator_sahaGroup_iff_expSumHom {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (g : sahaGroup d) :
    g ∈ commutator (sahaGroup d) ↔ ∀ i : Fin d, sahaGroupExpSumHom hd hodd g i = 1 := by
  rw [commutator_sahaGroup_eq_ker_expSumHom hd hodd, MonoidHom.mem_ker, funext_iff]
  rfl

/-- For odd $d \ge 3$, the evaluation of a signed word `w` lies in `commutator (sahaGroup d)` iff
every generator exponent sum `signedExpSum w i` is zero. -/
theorem sahaSignedEval_mem_commutator_sahaGroup_iff {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (w : List (Fin d × Bool)) :
    (⟨sahaSignedEval w, sahaSignedEval_mem_sahaGroup w⟩ : sahaGroup d) ∈
        commutator (sahaGroup d) ↔
      ∀ i : Fin d, signedExpSum w i = 0 := by
  rw [mem_commutator_sahaGroup_iff_expSumHom hd hodd]
  simp [ofAdd_eq_one]

/-- For odd $d \ge 3$, the abelianization of $G_d$ is isomorphic to $\mathbb{Z}^d$
(`Fin d → Multiplicative ℤ`). -/
noncomputable def sahaGroupAbelianizationMulEquiv {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    Group.Abelianization (sahaGroup d) ≃* (Fin d → Multiplicative ℤ) where
  toFun := Group.Abelianization.lift (sahaGroupExpSumHom hd hodd)
  invFun f := ∏ i : Fin d,
    (Group.Abelianization.of ⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩) ^ (f i).toAdd
  left_inv x := by
    refine QuotientGroup.induction_on x fun g ↦ ?_
    obtain ⟨w, hw⟩ := mem_sahaGroup_iff_exists_sahaSignedEval.mp g.2
    have hg_eq : g = ⟨sahaSignedEval w, sahaSignedEval_mem_sahaGroup w⟩ := Subtype.ext hw.symm
    change (∏ i : Fin d, (Group.Abelianization.of ⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩) ^
      (sahaGroupExpSumHom hd hodd g i).toAdd) = Group.Abelianization.of g
    rw [hg_eq, abelianization_of_sahaSignedEval]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [sahaGroupExpSumHom_apply_sahaSignedEval]
  right_inv f := by
    ext j
    change (Group.Abelianization.lift (sahaGroupExpSumHom hd hodd)
      (∏ i : Fin d, (Group.Abelianization.of ⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩) ^
        (f i).toAdd)) j = f j
    rw [map_prod, Finset.prod_apply]
    have hterm : ∀ i : Fin d,
        (Group.Abelianization.lift (sahaGroupExpSumHom hd hodd)
          ((Group.Abelianization.of ⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩) ^ (f i).toAdd)) j =
          if i = j then f j else 1 := by
      intro i
      rw [map_zpow, Group.Abelianization.lift_apply_of, Pi.pow_apply,
        sahaGroupExpSumHom_apply_sahaGen]
      split_ifs with hij
      · subst hij
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
      · simp
    simp [hterm]
  map_mul' := map_mul _

@[simp, grind =]
theorem sahaGroupAbelianizationMulEquiv_of {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (g : sahaGroup d) :
    sahaGroupAbelianizationMulEquiv hd hodd (Group.Abelianization.of g) =
      sahaGroupExpSumHom hd hodd g := rfl

@[grind =]
theorem sahaGroupAbelianizationMulEquiv_of_sahaGen {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (i j : Fin d) :
    sahaGroupAbelianizationMulEquiv hd hodd
        (Group.Abelianization.of ⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩) j =
      Multiplicative.ofAdd (if i = j then 1 else 0) := by
  simp

theorem sahaGroupAbelianizationMulEquiv_of_sahaSignedEval {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (w : List (Fin d × Bool)) (i : Fin d) :
    sahaGroupAbelianizationMulEquiv hd hodd
        (Group.Abelianization.of ⟨sahaSignedEval w, sahaSignedEval_mem_sahaGroup w⟩) i =
      Multiplicative.ofAdd (signedExpSum w i) := by
  simp

@[simp, grind =]
theorem sahaGroupAbelianizationMulEquiv_symm_apply {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (f : Fin d → Multiplicative ℤ) :
    (sahaGroupAbelianizationMulEquiv hd hodd).symm f =
      ∏ i : Fin d, (Group.Abelianization.of ⟨sahaGen d i,
        sahaGen_mem_sahaGroup d i⟩) ^ (f i).toAdd :=
  rfl

/-- For odd $d \ge 3$, the quotient $G_d / G_d'$ is isomorphic to $\mathbb{Z}^d$
(`Fin d → Multiplicative ℤ`). -/
noncomputable def sahaGroupQuotCommutatorMulEquiv {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    sahaGroup d ⧸ commutator (sahaGroup d) ≃* (Fin d → Multiplicative ℤ) :=
  sahaGroupAbelianizationMulEquiv hd hodd

@[simp, grind =]
theorem sahaGroupQuotCommutatorMulEquiv_mk {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (g : sahaGroup d) :
    sahaGroupQuotCommutatorMulEquiv hd hodd (QuotientGroup.mk g) =
      sahaGroupExpSumHom hd hodd g := rfl

@[simp, grind =]
theorem sahaGroupQuotCommutatorMulEquiv_symm_apply {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (f : Fin d → Multiplicative ℤ) :
    (sahaGroupQuotCommutatorMulEquiv hd hodd).symm f =
      ((List.finRange d).map fun i ↦
        (QuotientGroup.mk ⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩ :
          sahaGroup d ⧸ commutator (sahaGroup d)) ^ (f i).toAdd).prod := by
  change (sahaGroupAbelianizationMulEquiv hd hodd).symm f =
    ((List.finRange d).map fun i ↦
      (Group.Abelianization.of ⟨sahaGen d i, sahaGen_mem_sahaGroup d i⟩) ^ (f i).toAdd).prod
  rw [sahaGroupAbelianizationMulEquiv_symm_apply, Fin.prod_univ_def]

/-- For $d \ge 3$, the commutator subgroup of $G_d$ is nontrivial, witnessed by
`⁅a_0, a_1⁆ ≠ 1`. -/
theorem commutator_sahaGroup_ne_bot {d : ℕ} (hd : 3 ≤ d) : commutator (sahaGroup d) ≠ ⊥ := by
  intro hbot
  let a₀ : sahaGroup d := ⟨sahaGen d ⟨0, by omega⟩, sahaGen_mem_sahaGroup d _⟩
  let a₁ : sahaGroup d := ⟨sahaGen d ⟨1, by omega⟩, sahaGen_mem_sahaGroup d _⟩
  have hmem : ⁅a₀, a₁⁆ ∈ commutator (sahaGroup d) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a₀) (Subgroup.mem_top a₁)
  rw [hbot, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
  have htree := congrArg (fun g : sahaGroup d ↦ g.1.firstLevelPerm ⟨0, by omega⟩) hmem
  have hcs0 : cycSucc (⟨0, by omega⟩ : Fin d) = ⟨1, by omega⟩ := cycSucc_of_succ_lt (by omega)
  have hcs1 : cycSucc (⟨1, by omega⟩ : Fin d) = ⟨2, by omega⟩ := cycSucc_of_succ_lt hd
  have hne01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hne02 : (⟨0, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hne12 : (⟨1, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  simp only [a₀, a₁, Subgroup.coe_mul, firstLevelPerm_mul, Equiv.Perm.mul_apply,
    firstLevelPerm_sahaGen, hcs0, hcs1, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hne01 hne02] at htree
  exact hne12 htree

/-- For $d \ge 3$, the group $G_d$ is infinite. -/
theorem infinite_sahaGroup {d : ℕ} (hd : 3 ≤ d) : Infinite (sahaGroup d) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨sahaGen d ⟨0, by omega⟩, sahaGen_mem_sahaGroup d _⟩ : sahaGroup d) ^ n) ?_
  intro m n hmn
  by_contra hne
  wlog hlt : m < n
  · exact this hd hmn.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hpow : (sahaGen d ⟨0, by omega⟩) ^ (n - m) = 1 := by
    have hm_coe : (sahaGen d ⟨0, by omega⟩) ^ m = (sahaGen d ⟨0, by omega⟩) ^ n :=
      congrArg Subtype.val hmn
    have hdiff : n = n - m + m := (Nat.sub_add_cancel hlt.le).symm
    rw [hdiff, pow_add] at hm_coe
    exact mul_right_cancel (hm_coe.symm.trans (one_mul _).symm)
  exact not_isOfFinOrder_sahaGen hd ⟨0, by omega⟩
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n - m, Nat.sub_pos_of_lt hlt, hpow⟩)

/-- For odd $d \ge 3$, the group $G_d$ is not just-infinite. -/
theorem not_isJustInfinite_sahaGroup {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    ¬ Group.IsJustInfinite (sahaGroup d) := by
  intro hji
  rcases hji.normal_eq_bot_or_finiteIndex (commutator (sahaGroup d)) inferInstance with hbot | hfin
  · exact commutator_sahaGroup_ne_bot hd hbot
  · have hq_fin : Finite (sahaGroup d ⧸ commutator (sahaGroup d)) :=
      Subgroup.finite_quotient_of_finiteIndex
    have hzd_fin : Finite (Fin d → Multiplicative ℤ) :=
      Finite.of_equiv _ (sahaGroupQuotCommutatorMulEquiv hd hodd).toEquiv
    have hzd_inf : Infinite (Fin d → Multiplicative ℤ) := by
      refine Infinite.of_injective (fun (z : ℤ) (_ : Fin d) ↦ Multiplicative.ofAdd z) ?_
      intro a b hab
      exact Multiplicative.ofAdd.injective (congrFun hab ⟨0, by omega⟩)
    exact not_finite (Fin d → Multiplicative ℤ)

end AbelianizationSection

/-! ### 2. Computable Word-Problem Algorithm for $G_d$ (Theorem 4.5) -/

section WordProblem

private theorem all_wordPerm_eq_true_iff {d : ℕ} (w : List (Fin d × Bool)) :
    ((List.finRange d).all fun x ↦ sahaWordPerm w x == x) = true ↔ sahaWordPerm w = 1 := by
  simp only [List.all_eq_true, List.mem_finRange, beq_iff_eq, forall_true_left]
  exact ⟨fun h ↦ Equiv.ext h, fun h x ↦ by rw [h, Equiv.Perm.one_apply]⟩

private theorem all_expSum_eq_true_iff {d : ℕ} (w : List (Fin d × Bool)) :
    ((List.finRange d).all fun i ↦ signedExpSum w i == 0) = true ↔
      ∀ i : Fin d, signedExpSum w i = 0 := by
  simp only [List.all_eq_true, List.mem_finRange, beq_iff_eq, forall_true_left]

private theorem exists_true_and_false_of_forall_signedExpSum_eq_zero {d : ℕ}
    {w : List (Fin d × Bool)} (hw : w ≠ []) (hzero : ∀ i : Fin d, signedExpSum w i = 0) :
    (∃ p ∈ w, p.2 = true) ∧ (∃ p ∈ w, p.2 = false) := by
  have htot_zero : signedTotalExpSum w = 0 := by
    rw [signedTotalExpSum_def]
    exact Finset.sum_eq_zero fun i _ ↦ hzero i
  have htot_true : ∀ u : List (Fin d × Bool), (∀ p ∈ u, p.2 = true) →
      signedTotalExpSum u = u.length := by
    intro u hu
    induction u with
    | nil => simp
    | cons p u ih =>
      have hp : p.2 = true := hu p (by simp)
      rw [signedTotalExpSum_cons, hp, Bool.cond_true, List.length_cons,
        ih (fun q hq ↦ hu q (by simp [hq]))]
      omega
  have htot_false : ∀ u : List (Fin d × Bool), (∀ p ∈ u, p.2 = false) →
      signedTotalExpSum u = -(u.length : ℤ) := by
    intro u hu
    induction u with
    | nil => simp
    | cons p u ih =>
      have hp : p.2 = false := hu p (by simp)
      rw [signedTotalExpSum_cons, hp, Bool.cond_false, List.length_cons,
        ih (fun q hq ↦ hu q (by simp [hq]))]
      omega
  have hlen_pos : 0 < w.length := List.length_pos_iff.mpr hw
  refine ⟨?_, ?_⟩
  · by_contra hnt
    push Not at hnt
    have hall : ∀ p ∈ w, p.2 = false := fun p hp ↦ Bool.eq_false_iff.mpr (hnt p hp)
    have hneg := htot_false w hall
    omega
  · by_contra hnf
    push Not at hnf
    have hall : ∀ p ∈ w, p.2 = true := fun p hp ↦ Bool.eq_true_of_not_eq_false (hnf p hp)
    have hpos := htot_true w hall
    omega

/-- Fuel-indexed auxiliary step for the `Id-Br` word-problem decision procedure `sahaWordProblem`.
-/
def sahaWordProblemFuel (d : ℕ) : ℕ → List (Fin d × Bool) → Bool
  | 0, _ => false
  | fuel + 1, w =>
    if !((List.finRange d).all fun x ↦ sahaWordPerm w x == x) then false
    else if !((List.finRange d).all fun i ↦ signedExpSum w i == 0) then false
    else match w with
      | [] => true
      | a :: t =>
        match sahaCyclicTrueFalseShift (a :: t) with
        | (j, true) :: (i, false) :: rest =>
          if j = i then
            sahaWordProblemFuel d fuel (FreeGroup.reduce rest)
          else
            (List.finRange d).all fun x ↦
              sahaWordProblemFuel d fuel
                (FreeGroup.reduce (sahaSectionWord ((j, true) :: (i, false) :: rest) x))
        | _ => false

/-- Computable wreath-recursion decision procedure (`Id-Br`) for the word problem in $G_d$:
checks first-level permutation triviality and zero exponent sums, cyclically shifts a nonempty
word to expose an inverse-adjacent block `[(j, true), (i, false)]` (corresponding to $a_i^{-1} a_j$
in left-to-right order), cancels if `j = i`, and recurses on the freely reduced first-level
sections. -/
def sahaWordProblem (d : ℕ) (w : List (Fin d × Bool)) : Bool :=
  sahaWordProblemFuel d (w.length + 1) w

private theorem sahaWordProblemFuel_eq_true_iff {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    ∀ (n : ℕ) (u : List (Fin d × Bool)), u.length < n →
      (sahaWordProblemFuel d n u = true ↔ sahaSignedEval u = 1)
  | 0, u, hlt => by omega
  | n + 1, u, hlt => by
    rw [sahaWordProblemFuel.eq_def]
    by_cases hperm : ((List.finRange d).all fun x ↦ sahaWordPerm u x == x) = true
    · simp only [hperm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hperm1 : sahaWordPerm u = 1 := (all_wordPerm_eq_true_iff u).mp hperm
      by_cases hexp : ((List.finRange d).all fun i ↦ signedExpSum u i == 0) = true
      · simp only [hexp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hzero : ∀ i : Fin d, signedExpSum u i = 0 := (all_expSum_eq_true_iff u).mp hexp
        cases hu : u with
        | nil => simp
        | cons a t =>
          have hne : a :: t ≠ [] := List.cons_ne_nil a t
          obtain ⟨ht, hf⟩ := exists_true_and_false_of_forall_signedExpSum_eq_zero hne
            (hu ▸ hzero)
          obtain ⟨u₁, u₂, hu_eq, hshift, j, i, rest, hform⟩ := sahaCyclicTrueFalseShift_spec ht hf
          have hw' : sahaCyclicTrueFalseShift (a :: t) = (j, true) :: (i, false) :: rest :=
            hshift.trans hform
          have heval_shift :
              sahaSignedEval ((j, true) :: (i, false) :: rest) = 1 ↔
                sahaSignedEval (a :: t) = 1 := by
            rw [← hform, sahaSignedEval_append, mul_eq_one_comm_group, ← sahaSignedEval_append,
              ← hu_eq]
          have hperm_shift : sahaWordPerm ((j, true) :: (i, false) :: rest) = 1 := by
            rw [← hform, sahaWordPerm_append, mul_eq_one_comm_group, ← sahaWordPerm_append, ← hu_eq,
              ← hu]
            exact hperm1
          have hlen_shift : ((j, true) :: (i, false) :: rest).length = (a :: t).length := by
            rw [← hw', length_sahaCyclicTrueFalseShift]
          dsimp only
          rw [hw']
          dsimp only
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte]
            have hred_lt : (FreeGroup.reduce rest).length < n := by
              have hred : (FreeGroup.reduce rest).length ≤ rest.length :=
                FreeGroup.reduce.red.length_le
              rw [hu] at hlt
              simp only [List.length_cons] at hlen_shift hlt
              omega
            rw [sahaWordProblemFuel_eq_true_iff hd hodd n _ hred_lt, sahaSignedEval_reduce,
              ← heval_shift]
            simp [sahaSignedEval_cons]
          · simp only [hji, ↓reduceIte, List.all_eq_true, List.mem_finRange, forall_true_left]
            have hih_sec : ∀ x : Fin d,
                sahaWordProblemFuel d n
                    (FreeGroup.reduce (sahaSectionWord ((j, true) :: (i, false) :: rest) x)) =
                  true ↔
                (sahaSignedEval ((j, true) :: (i, false) :: rest)).restrictLetter x = 1 := by
              intro x
              have hsec_lt :
                  (FreeGroup.reduce
                    (sahaSectionWord ((j, true) :: (i, false) :: rest) x)).length < n := by
                have h1 := length_reduce_sahaSectionWord_cons_true_false_lt hji rest x
                rw [hlen_shift, ← hu] at h1
                omega
              rw [sahaWordProblemFuel_eq_true_iff hd hodd n _ hsec_lt, sahaSignedEval_reduce,
                sahaSignedEval_sahaSectionWord]
            simp_rw [hih_sec, ← heval_shift]
            constructor
            · intro hsec
              rw [← wreathMk_firstLevelPerm_restrictLetter
                  (sahaSignedEval ((j, true) :: (i, false) :: rest))]
              have hp1 :
                  (sahaSignedEval ((j, true) :: (i, false) :: rest)).firstLevelPerm = 1 := by
                rw [firstLevelPerm_sahaSignedEval, hperm_shift]
              have hr1 :
                  (sahaSignedEval ((j, true) :: (i, false) :: rest)).restrictLetter = 1 :=
                funext hsec
              rw [hp1, hr1, wreathMk_one]
            · intro hev x
              rw [hev, one_restrictLetter]
      · have hexp_false : ((List.finRange d).all fun i ↦ signedExpSum u i == 0) = false :=
          Bool.eq_false_iff.mpr hexp
        simp only [hexp_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hu_eval
        apply hexp
        rw [all_expSum_eq_true_iff]
        exact signedExpSum_eq_zero_of_sahaSignedEval_eq_one hd hodd hu_eval
    · have hperm_false : ((List.finRange d).all fun x ↦ sahaWordPerm u x == x) = false :=
        Bool.eq_false_iff.mpr hperm
      simp only [hperm_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro hu_eval
      apply hperm
      rw [all_wordPerm_eq_true_iff, ← firstLevelPerm_sahaSignedEval, hu_eval, firstLevelPerm_one]

/-- For odd $d \ge 3$, `sahaWordProblem d w` returns `true` if and only if the signed word `w`
evaluates to the identity automorphism $1$ in $G_d$. -/
theorem sahaWordProblem_eq_true_iff {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (w : List (Fin d × Bool)) :
    sahaWordProblem d w = true ↔ sahaSignedEval w = 1 :=
  sahaWordProblemFuel_eq_true_iff hd hodd (w.length + 1) w (Nat.lt_succ_self w.length)

/-- Computable decision procedure for equality of two signed words in $G_d$, reducing
`sahaSignedEval w₁ = sahaSignedEval w₂` to `sahaWordProblem d (w₁ ++ FreeGroup.invRev w₂)`. -/
def decideSahaSignedEvalEq (d : ℕ) (w₁ w₂ : List (Fin d × Bool)) : Bool :=
  sahaWordProblem d (w₁ ++ FreeGroup.invRev w₂)

/-- For odd $d \ge 3$, `decideSahaSignedEvalEq d w₁ w₂` returns `true` if and only if `w₁` and
`w₂` evaluate to the same element of $G_d$. -/
theorem decideSahaSignedEvalEq_eq_true_iff {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (w₁ w₂ : List (Fin d × Bool)) :
    decideSahaSignedEvalEq d w₁ w₂ = true ↔ sahaSignedEval w₁ = sahaSignedEval w₂ := by
  rw [decideSahaSignedEvalEq, sahaWordProblem_eq_true_iff hd hodd, sahaSignedEval_append,
    sahaSignedEval_invRev, mul_inv_eq_one]

/-- Constructive `Decidable` witness for `sahaSignedEval w = 1` when $d \ge 3$ is odd, backed by
`sahaWordProblem`. -/
def decidableSahaSignedEvalEqOne {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (w : List (Fin d × Bool)) : Decidable (sahaSignedEval w = 1) :=
  decidable_of_iff (sahaWordProblem d w = true) (sahaWordProblem_eq_true_iff hd hodd w)

/-- Constructive `Decidable` witness for word equality `sahaSignedEval w₁ = sahaSignedEval w₂` in
$G_d$ when $d \ge 3$ is odd, backed by `decideSahaSignedEvalEq`. -/
def decidableSahaSignedEvalEq {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (w₁ w₂ : List (Fin d × Bool)) : Decidable (sahaSignedEval w₁ = sahaSignedEval w₂) :=
  decidable_of_iff (decideSahaSignedEvalEq d w₁ w₂ = true)
    (decideSahaSignedEvalEq_eq_true_iff hd hodd w₁ w₂)

end WordProblem

end Papers.arxiv_2311_06393
