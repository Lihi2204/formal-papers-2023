module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Raymond, "Shifts of finite type on
   locally finite groups", arXiv:2304.07582v2, https://arxiv.org/abs/2304.07582v2, DOI:
   https://doi.org/10.1017/etds.2024.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07582.GrigorchukWreath
public import TauCeti.GroupTheory.LocallyFinite

import Mathlib.Algebra.Group.ULift

/-!
# Word-Length Contraction, 2-Power Torsion, and Non-Local-Finiteness of Grigorchuk's Group

This module completes the analysis of Grigorchuk's first group `GrigorchukGroup` under standard Lean
axioms, proving by alternating word reduction and wreath-recursion length contraction that every
element of `GrigorchukGroup` has finite $2$-power order (`IsMulTorsion GrigorchukGroup`). Combining
this torsion property with finite generation and infiniteness from
`Papers.«arxiv-2304.07582».GrigorchukWreath`, we deduce that `GrigorchukGroup` is not locally
finite (`¬ TauCeti.Group.IsLocallyFinite GrigorchukGroup`) and lift it to a universe-polymorphic
witness of a finitely generated, countable, infinite torsion group.

## Main declarations

* `Papers.«arxiv-2304.07582».exists_pow_two_pow_eq_one_grigorchukGroup`: every element of
  `GrigorchukGroup` has order dividing a power of $2$.
* `Papers.«arxiv-2304.07582».isMulTorsion_grigorchukGroup`: `GrigorchukGroup` is a periodic
  (torsion) group.
* `Papers.«arxiv-2304.07582».not_isLocallyFinite_grigorchukGroup`: `GrigorchukGroup` is not locally
  finite.
* `Papers.«arxiv-2304.07582».exists_fg_countable_infinite_isMulTorsion_group`: universe-polymorphic
  witness under standard Lean axioms of a finitely generated, countable, infinite torsion group that
  is not locally finite.

## Source correspondence

* `main.tex` (`arXiv:2304.07582`):
  - Section 2.1 (`\label{DEF}`, line 109, periodic/atypical/locally typical groups)
  - Section 4.2.3 (`\label{LF-sft_ent}`, lines 1047--1056) and Section 5 (`\label{FR}`,
    lines 1129--1138, finitely generated infinite periodic groups vs. locally finite groups):
    `exists_pow_two_pow_eq_one_grigorchukGroup`, `isMulTorsion_grigorchukGroup`,
    `not_isLocallyFinite_grigorchukGroup`, `exists_fg_countable_infinite_isMulTorsion_group`.

-/

public section

namespace Papers.arxiv_2304_07582

/-! ### 1. Alternating word reduction -/

private def IsAlt : List GrigGen → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => (x.isNone ≠ y.isNone) ∧ IsAlt (y :: rest)

private lemma isAlt_tail : ∀ {x : GrigGen} {rest : List GrigGen}, IsAlt (x :: rest) → IsAlt rest
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

private lemma isAlt_of_cons_congr {x y : GrigGen} (h : x.isNone = y.isNone)
    {rest : List GrigGen} :
    IsAlt (x :: rest) ↔ IsAlt (y :: rest) := by
  cases rest with
  | nil => simp [IsAlt]
  | cons z zs => simp [IsAlt, h]

private def reduceCons (x : GrigGen) : List GrigGen → List GrigGen
  | [] => [x]
  | y :: rest =>
    if x.isNone ≠ y.isNone then x :: y :: rest
    else if x = y then rest
    else
      match x, y with
      | some i, some j => some (-(i + j)) :: rest
      | _, _ => rest

private lemma isAlt_reduceCons (x : GrigGen) {w : List GrigGen} (hw : IsAlt w) :
    IsAlt (reduceCons x w) := by
  cases w with
  | nil => trivial
  | cons y rest =>
    dsimp only [reduceCons]
    split_ifs with h1 h2
    · exact ⟨h1, hw⟩
    · exact isAlt_tail hw
    · cases x with
      | none =>
        cases y with
        | none => exact False.elim (h2 rfl)
        | some j => exact False.elim (h1 (by simp))
      | some i =>
        cases y with
        | none => exact False.elim (h1 (by simp))
        | some j =>
          dsimp only
          exact (isAlt_of_cons_congr (x := some (-(i + j))) (y := some j) rfl).mpr hw

private lemma evalGrigWord_reduceCons (x : GrigGen) (w : List GrigGen) :
    evalGrigWord (reduceCons x w) = evalGrigGen x * evalGrigWord w := by
  cases w with
  | nil => simp [reduceCons]
  | cons y rest =>
    dsimp only [reduceCons]
    split_ifs with h1 h2
    · simp
    · subst h2
      simp [← mul_assoc]
    · cases x with
      | none =>
        cases y with
        | none => exact False.elim (h2 rfl)
        | some _ => exact False.elim (h1 (by simp))
      | some i =>
        cases y with
        | none => exact False.elim (h1 (by simp))
        | some j =>
          have hij : i ≠ j := fun h ↦ h2 (congrArg some h)
          simp [← mul_assoc, grigBCD_mul_of_ne hij]

private lemma length_reduceCons_le (x : GrigGen) (w : List GrigGen) :
    (reduceCons x w).length ≤ w.length + 1 := by
  cases w with
  | nil => simp [reduceCons]
  | cons y rest =>
    dsimp only [reduceCons]
    split_ifs with h1 h2
    · simp
    · simp
      omega
    · cases x <;> cases y <;> simp <;> omega

private def reduceWord : List GrigGen → List GrigGen :=
  List.foldr reduceCons []

private lemma isAlt_reduceWord (w : List GrigGen) : IsAlt (reduceWord w) := by
  induction w with
  | nil => trivial
  | cons x xs ih => exact isAlt_reduceCons x ih

private lemma evalGrigWord_reduceWord (w : List GrigGen) :
    evalGrigWord (reduceWord w) = evalGrigWord w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [evalGrigWord_cons]
    change evalGrigWord (reduceCons x (reduceWord xs)) = evalGrigGen x * evalGrigWord xs
    rw [evalGrigWord_reduceCons, ih]

private lemma length_reduceWord_le (w : List GrigGen) : (reduceWord w).length ≤ w.length := by
  induction w with
  | nil => simp [reduceWord]
  | cons x xs ih =>
    exact (length_reduceCons_le x (reduceWord xs)).trans (Nat.succ_le_succ ih)

/-! ### 2. Wreath-recursion length contraction for alternating words -/

private def HasTwoPowOrder (g : Equiv.Perm (ℕ → Bool)) : Prop :=
  ∃ k : ℕ, g ^ (2 ^ k) = 1

private lemma hasTwoPowOrder_mul_comm (u v : Equiv.Perm (ℕ → Bool)) :
    HasTwoPowOrder (u * v) ↔ HasTwoPowOrder (v * u) := by
  suffices ∀ a b : Equiv.Perm (ℕ → Bool), HasTwoPowOrder (a * b) → HasTwoPowOrder (b * a) from
    ⟨this u v, this v u⟩
  rintro a b ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hconj : b * a = b * (a * b) * b⁻¹ := by group
  rw [hconj, conj_pow, hk, mul_one, mul_inv_cancel]

private lemma hasTwoPowOrder_of_sq {g : Equiv.Perm (ℕ → Bool)} (h : HasTwoPowOrder (g ^ 2)) :
    HasTwoPowOrder g := by
  rcases h with ⟨k, hk⟩
  exact ⟨k + 1, by rw [pow_succ', pow_mul, hk]⟩

private lemma hasTwoPowOrder_of_mem_stab (g : levelOneStab)
    (h₀ : HasTwoPowOrder (stabBranch false g)) (h₁ : HasTwoPowOrder (stabBranch true g)) :
    HasTwoPowOrder g.1 := by
  rcases h₀ with ⟨k₀, hk₀⟩
  rcases h₁ with ⟨k₁, hk₁⟩
  refine ⟨max k₀ k₁, ?_⟩
  have hpow : g ^ (2 ^ max k₀ k₁) = 1 := by
    rw [stab_eq_one_iff]
    refine ⟨?_, ?_⟩
    · rw [map_pow, show max k₀ k₁ = k₀ + (max k₀ k₁ - k₀) by omega, pow_add, pow_mul, hk₀, one_pow]
    · rw [map_pow, show max k₀ k₁ = k₁ + (max k₀ k₁ - k₁) by omega, pow_add, pow_mul, hk₁, one_pow]
  exact congrArg Subtype.val hpow

private def pairsWord : List (Fin 3) → List GrigGen
  | [] => []
  | i :: xs => none :: some i :: pairsWord xs

private def evalPairs (xs : List (Fin 3)) : Equiv.Perm (ℕ → Bool) :=
  evalGrigWord (pairsWord xs)

private lemma length_pairsWord (xs : List (Fin 3)) : (pairsWord xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [pairsWord, ih]; omega

private lemma pairsWord_append (xs ys : List (Fin 3)) :
    pairsWord (xs ++ ys) = pairsWord xs ++ pairsWord ys := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [pairsWord, ih]

private lemma evalPairs_append (xs ys : List (Fin 3)) :
    evalPairs (xs ++ ys) = evalPairs xs * evalPairs ys := by
  rw [evalPairs, pairsWord_append, evalGrigWord_append]
  rfl

private def branchLetter : Bool → Fin 3 → List GrigGen
  | false, 2 => []
  | false, _ => [none]
  | true, i => [some (i + 1)]

private lemma evalGrigWord_branchLetter (b : Bool) (i : Fin 3) :
    evalGrigWord (branchLetter b i) = stabBranch b ⟨grigBCD i, grigBCD_mem_stab i⟩ := by
  symm
  rw [stabBranch_eq_iff]
  intro y
  cases b with
  | false =>
    fin_cases i <;> simp [branchLetter, grigBCD_consBool_false]
  | true =>
    simpa [branchLetter] using grigBCD_consBool_true i y

private def branchWord (b : Bool) : List (Fin 3) → List GrigGen
  | [] => []
  | i :: xs => branchLetter (!b) i ++ branchWord (!b) xs

private lemma length_branchLetter_le (b : Bool) (i : Fin 3) : (branchLetter b i).length ≤ 1 := by
  cases b <;> fin_cases i <;> decide

private lemma length_branchWord_le (b : Bool) (xs : List (Fin 3)) :
    (branchWord b xs).length ≤ xs.length := by
  induction xs generalizing b with
  | nil => simp [branchWord]
  | cons i xs ih =>
    simp only [branchWord, List.length_append, List.length_cons]
    have h1 := length_branchLetter_le (!b) i
    have h2 := ih (!b)
    omega

private lemma branchWord_append_of_odd :
    ∀ {xs : List (Fin 3)}, Odd xs.length → ∀ (b : Bool) (ys : List (Fin 3)),
      branchWord b (xs ++ ys) = branchWord b xs ++ branchWord (!b) ys
  | [], h, _, _ => by
    rcases h with ⟨k, hk⟩
    simp at hk
  | [i], _, b, ys => by simp [branchWord]
  | i :: j :: xs', h, b, ys => by
    have hodd : Odd xs'.length := by
      rcases h with ⟨k, hk⟩
      simp at hk
      exact ⟨k - 1, by omega⟩
    simp [branchWord, branchWord_append_of_odd hodd b ys, List.append_assoc]

private lemma evalPairs_mem_stab_and_branch :
    ∀ (xs : List (Fin 3)), Even xs.length →
      ∃ h : evalPairs xs ∈ levelOneStab, ∀ b : Bool,
        stabBranch b ⟨evalPairs xs, h⟩ = evalGrigWord (branchWord b xs)
  | [], _ =>
    have h0 : evalPairs [] = 1 := by simp [evalPairs, pairsWord]
    ⟨h0 ▸ levelOneStab.one_mem, fun b ↦ by
      have hsub : (⟨evalPairs [], h0 ▸ levelOneStab.one_mem⟩ : levelOneStab) = 1 := Subtype.ext h0
      rw [hsub, map_one]; simp [branchWord]⟩
  | [_], hev => by
    rcases hev with ⟨k, hk⟩
    simp at hk
    omega
  | i :: j :: xs, hev => by
    have hev' : Even xs.length := by
      rcases hev with ⟨k, hk⟩
      simp at hk
      exact ⟨k - 1, by omega⟩
    rcases evalPairs_mem_stab_and_branch xs hev' with ⟨hxs, hbr⟩
    have hpair : evalPairs [i, j] = (grigA * grigBCD i * grigA) * grigBCD j := by
      simp [evalPairs, pairsWord, mul_assoc]
    have hpS : evalPairs [i, j] ∈ levelOneStab := by
      rw [hpair]
      exact mul_mem (conjA_mem_stab (grigBCD_mem_stab i)) (grigBCD_mem_stab j)
    have hall : evalPairs (i :: j :: xs) = evalPairs [i, j] * evalPairs xs :=
      evalPairs_append [i, j] xs
    refine ⟨hall ▸ mul_mem hpS hxs, fun b ↦ ?_⟩
    have hsub : (⟨evalPairs (i :: j :: xs), hall ▸ mul_mem hpS hxs⟩ : levelOneStab) =
        ⟨evalPairs [i, j], hpS⟩ * ⟨evalPairs xs, hxs⟩ := Subtype.ext hall
    rw [hsub, map_mul, hbr b]
    have hpB : stabBranch b ⟨evalPairs [i, j], hpS⟩ =
        evalGrigWord (branchLetter (!b) i ++ branchLetter b j) := by
      let gi : levelOneStab := ⟨grigBCD i, grigBCD_mem_stab i⟩
      have hsub2 : (⟨evalPairs [i, j], hpS⟩ : levelOneStab) =
          ⟨grigA * gi.1 * grigA, conjA_mem_stab gi.2⟩ *
            ⟨grigBCD j, grigBCD_mem_stab j⟩ := Subtype.ext hpair
      rw [hsub2, map_mul, stabBranch_conjA b gi, ← evalGrigWord_branchLetter,
        ← evalGrigWord_branchLetter, evalGrigWord_append]
    rw [hpB, ← evalGrigWord_append]
    simp [branchWord, List.append_assoc]

private lemma length_branchWord_pair_le (xs : List (Fin 3)) :
    (branchWord false xs).length + (branchWord true xs).length ≤ 2 * xs.length := by
  have h₀ := length_branchWord_le false xs
  have h₁ := length_branchWord_le true xs
  omega

private lemma length_branchWord_pair_lt_of_mem_two :
    ∀ {xs : List (Fin 3)}, (2 : Fin 3) ∈ xs →
      (branchWord false xs).length + (branchWord true xs).length < 2 * xs.length
  | i :: xs, hmem => by
    simp only [branchWord, List.length_append, List.length_cons, Bool.not_false, Bool.not_true]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hle := length_branchWord_pair_le xs
      have h2 : (branchLetter true 2).length + (branchLetter false 2).length = 1 := rfl
      omega
    · have hlt := length_branchWord_pair_lt_of_mem_two hmem'
      have hle : (branchLetter true i).length + (branchLetter false i).length ≤ 2 := by
        have h₀ := length_branchLetter_le true i
        have h₁ := length_branchLetter_le false i
        omega
      omega

private def oddStep : List (Fin 3) → List (Fin 3)
  | [] => []
  | [_] => []
  | _ :: b :: ys => (b + 1) :: oddStep ys

private lemma oddStep_append_of_even :
    ∀ {u : List (Fin 3)}, Even u.length → ∀ v, oddStep (u ++ v) = oddStep u ++ oddStep v
  | [], _, _ => rfl
  | [_], hev, _ => by
    rcases hev with ⟨k, hk⟩
    simp at hk
    omega
  | a :: b :: u, hev, v => by
    have hev' : Even u.length := by
      rcases hev with ⟨k, hk⟩
      simp at hk
      exact ⟨k - 1, by omega⟩
    simp [oddStep, oddStep_append_of_even hev' v]

private lemma length_oddStep_of_even :
    ∀ {ys : List (Fin 3)}, Even ys.length → 2 * (oddStep ys).length = ys.length
  | [], _ => rfl
  | [_], hev => by
    rcases hev with ⟨k, hk⟩
    simp at hk
    omega
  | _ :: _ :: ys, hev => by
    have hev' : Even ys.length := by
      rcases hev with ⟨k, hk⟩
      simp at hk
      exact ⟨k - 1, by omega⟩
    have ih := length_oddStep_of_even hev'
    simp [oddStep]
    omega

private lemma branchWord_true_eq_pairsWord_oddStep :
    ∀ {ys : List (Fin 3)}, Even ys.length → (2 : Fin 3) ∉ ys →
      branchWord true ys = pairsWord (oddStep ys)
  | [], _, _ => rfl
  | [_], hev, _ => by
    rcases hev with ⟨k, hk⟩
    simp at hk
    omega
  | a :: b :: ys, hev, hno2 => by
    have hev' : Even ys.length := by
      rcases hev with ⟨k, hk⟩
      simp at hk
      exact ⟨k - 1, by omega⟩
    have ha : a ≠ 2 := fun h ↦ hno2 (by simp [h])
    have hno2' : (2 : Fin 3) ∉ ys := fun h ↦ hno2 (by simp [h])
    have hla : branchLetter false a = [none] := by
      fin_cases a <;> simp_all [branchLetter]
    change branchLetter false a ++ (branchLetter true b ++ branchWord true ys) =
      none :: some (b + 1) :: pairsWord (oddStep ys)
    rw [hla, branchWord_true_eq_pairsWord_oddStep hev' hno2']
    rfl

private lemma succ_mem_oddStep_double {xs : List (Fin 3)} (hodd : Odd xs.length) {k : Fin 3}
    (hk : k ∈ xs) : k + 1 ∈ oddStep (xs ++ xs) := by
  obtain ⟨pre, suf, rfl⟩ := List.mem_iff_append.mp hk
  rcases Nat.even_or_odd pre.length with hev | hoddPre
  · have hoddXP : Odd ((pre ++ k :: suf) ++ pre).length := by
      rcases hodd with ⟨m, hm⟩
      rcases hev with ⟨r, hr⟩
      refine ⟨m + r, ?_⟩
      rw [List.length_append, hm, hr]
      omega
    have hne : (pre ++ k :: suf) ++ pre ≠ [] := by
      intro hnil
      simp [hnil] at hoddXP
    let u := ((pre ++ k :: suf) ++ pre).dropLast
    let last := ((pre ++ k :: suf) ++ pre).getLast hne
    have hu : (pre ++ k :: suf) ++ pre = u ++ [last] := (List.dropLast_append_getLast hne).symm
    have hevU : Even u.length := by
      rcases hoddXP with ⟨m, hm⟩
      rw [hu, List.length_append, List.length_singleton] at hm
      exact ⟨m, by omega⟩
    have hsplit : (pre ++ k :: suf) ++ (pre ++ k :: suf) = u ++ (last :: k :: suf) := by
      calc (pre ++ k :: suf) ++ (pre ++ k :: suf)
          = ((pre ++ k :: suf) ++ pre) ++ (k :: suf) := by simp [List.append_assoc]
        _ = (u ++ [last]) ++ (k :: suf) := by rw [hu]
        _ = u ++ (last :: k :: suf) := by simp [List.append_assoc]
    rw [hsplit, oddStep_append_of_even hevU]
    simp [oddStep]
  · have hne : pre ≠ [] := by
      intro hnil
      simp [hnil] at hoddPre
    let u := pre.dropLast
    let last := pre.getLast hne
    have hu : pre = u ++ [last] := (List.dropLast_append_getLast hne).symm
    have hevU : Even u.length := by
      rcases hoddPre with ⟨m, hm⟩
      rw [hu, List.length_append, List.length_singleton] at hm
      exact ⟨m, by omega⟩
    have hsplit : (pre ++ k :: suf) ++ (pre ++ k :: suf) =
        u ++ (last :: k :: (suf ++ (pre ++ k :: suf))) := by
      nth_rw 1 [hu]
      simp [List.append_assoc]
    rw [hsplit, oddStep_append_of_even hevU]
    simp [oddStep]

private lemma hasTwoPowOrder_evalPairs_of_mem_two {xs : List (Fin 3)} (hodd : Odd xs.length)
    (hmem : (2 : Fin 3) ∈ xs)
    (ih : ∀ u : List GrigGen, IsAlt u → u.length < 2 * xs.length →
      HasTwoPowOrder (evalGrigWord u)) :
    HasTwoPowOrder (evalPairs xs) := by
  apply hasTwoPowOrder_of_sq
  have hsq : evalPairs xs ^ 2 = evalPairs (xs ++ xs) := by
    rw [sq, evalPairs_append]
  rw [hsq]
  have hev : Even (xs ++ xs).length := ⟨xs.length, by simp⟩
  rcases evalPairs_mem_stab_and_branch (xs ++ xs) hev with ⟨hS, hbr⟩
  refine hasTwoPowOrder_of_mem_stab ⟨evalPairs (xs ++ xs), hS⟩ ?_ ?_
  · rw [hbr false, ← evalGrigWord_reduceWord]
    apply ih (reduceWord (branchWord false (xs ++ xs))) (isAlt_reduceWord _)
    refine (length_reduceWord_le _).trans_lt ?_
    rw [branchWord_append_of_odd hodd false xs, List.length_append, Bool.not_false]
    exact length_branchWord_pair_lt_of_mem_two hmem
  · rw [hbr true, ← evalGrigWord_reduceWord]
    apply ih (reduceWord (branchWord true (xs ++ xs))) (isAlt_reduceWord _)
    refine (length_reduceWord_le _).trans_lt ?_
    rw [branchWord_append_of_odd hodd true xs, List.length_append, Bool.not_true, add_comm]
    exact length_branchWord_pair_lt_of_mem_two hmem

private lemma hasTwoPowOrder_evalPairs_of_oddStep {xs : List (Fin 3)} (hodd : Odd xs.length)
    (hno2 : (2 : Fin 3) ∉ xs) (hzs : HasTwoPowOrder (evalPairs (oddStep (xs ++ xs)))) :
    HasTwoPowOrder (evalPairs xs) := by
  apply hasTwoPowOrder_of_sq
  have hsq : evalPairs xs ^ 2 = evalPairs (xs ++ xs) := by
    rw [sq, evalPairs_append]
  rw [hsq]
  have hev : Even (xs ++ xs).length := ⟨xs.length, by simp⟩
  have hno2' : (2 : Fin 3) ∉ xs ++ xs := by simp [hno2]
  rcases evalPairs_mem_stab_and_branch (xs ++ xs) hev with ⟨hS, hbr⟩
  have htrue : HasTwoPowOrder (evalGrigWord (branchWord true (xs ++ xs))) := by
    rwa [branchWord_true_eq_pairsWord_oddStep hev hno2']
  have hfalse : HasTwoPowOrder (evalGrigWord (branchWord false (xs ++ xs))) := by
    rw [branchWord_append_of_odd hodd false xs, evalGrigWord_append, Bool.not_false,
      hasTwoPowOrder_mul_comm, ← evalGrigWord_append]
    have htr := branchWord_append_of_odd hodd true xs
    rw [Bool.not_true] at htr
    rwa [← htr]
  exact hasTwoPowOrder_of_mem_stab ⟨evalPairs (xs ++ xs), hS⟩ (hbr false ▸ hfalse)
    (hbr true ▸ htrue)

private lemma isNone_head_last_of_isAlt :
    ∀ {w : List GrigGen} (hw : w ≠ []), IsAlt w →
      ((Odd w.length → (w.head hw).isNone = (w.getLast hw).isNone) ∧
        (Even w.length → (w.head hw).isNone ≠ (w.getLast hw).isNone))
  | [_], _, _ => ⟨fun _ ↦ rfl, fun hev ↦ by rcases hev with ⟨k, hk⟩; simp at hk; omega⟩
  | x :: y :: rest, _, hal => by
    obtain ⟨hxy, hal'⟩ := hal
    obtain ⟨ihOdd, ihEven⟩ := isNone_head_last_of_isAlt (List.cons_ne_nil y rest) hal'
    have hlast : (x :: y :: rest).getLast (List.cons_ne_nil x _) =
        (y :: rest).getLast (List.cons_ne_nil y rest) := rfl
    refine ⟨fun hodd ↦ ?_, fun hev ↦ ?_⟩
    · have hev' : Even (y :: rest).length := by
        rcases hodd with ⟨k, hk⟩
        rw [List.length_cons] at hk
        exact ⟨k, by omega⟩
      have hy := ihEven hev'
      rw [hlast]
      cases hx : x.isNone <;> cases hyb : y.isNone <;>
        cases hl : ((y :: rest).getLast (List.cons_ne_nil y rest)).isNone <;> simp_all
    · have hodd' : Odd (y :: rest).length := by
        rcases hev with ⟨k, hk⟩
        rw [List.length_cons] at hk
        exact ⟨k - 1, by omega⟩
      have hy := ihOdd hodd'
      rw [hlast, ← hy]
      exact hxy

private lemma exists_pairsWord_of_isAlt :
    ∀ {w : List GrigGen}, IsAlt w → Even w.length → (∀ hw : w ≠ [], w.head hw = none) →
      ∃ xs : List (Fin 3), w = pairsWord xs
  | [], _, _, _ => ⟨[], rfl⟩
  | [_], _, hev, _ => by rcases hev with ⟨k, hk⟩; simp at hk; omega
  | x :: y :: rest, hal, hev, hhead => by
    have hx : x = none := hhead (List.cons_ne_nil x _)
    subst hx
    obtain ⟨hxy, hal'⟩ := hal
    cases y with
    | none => exact False.elim (hxy rfl)
    | some i =>
      have hev' : Even rest.length := by
        rcases hev with ⟨k, hk⟩
        simp only [List.length_cons] at hk
        exact ⟨k - 1, by omega⟩
      have hrestHead : ∀ hr : rest ≠ [], rest.head hr = none := by
        intro hr
        cases rest with
        | nil => exact False.elim (hr rfl)
        | cons z zs =>
          have hz : (some i).isNone ≠ z.isNone := hal'.1
          cases z with
          | none => rfl
          | some _ => exact False.elim (hz rfl)
      obtain ⟨xs, rfl⟩ := exists_pairsWord_of_isAlt (isAlt_tail hal') hev' hrestHead
      exact ⟨i :: xs, rfl⟩

private lemma isAlt_snoc {u : List GrigGen} (hu : IsAlt u) (x : GrigGen)
    (hlast : ∀ h : u ≠ [], (u.getLast h).isNone ≠ x.isNone) : IsAlt (u ++ [x]) := by
  induction u with
  | nil => trivial
  | cons a as ih =>
    cases as with
    | nil => exact ⟨hlast (List.cons_ne_nil a []), trivial⟩
    | cons b bs =>
      exact ⟨hu.1, ih hu.2 fun h ↦ hlast (List.cons_ne_nil a _)⟩

private def mulSameKind (a b : GrigGen) : List GrigGen :=
  if a = b then []
  else match a, b with
    | some i, some j => [some (-(i + j))]
    | _, _ => []

private lemma evalGrigWord_mulSameKind {a b : GrigGen} (h : a.isNone = b.isNone) :
    evalGrigGen a * evalGrigGen b = evalGrigWord (mulSameKind a b) := by
  dsimp only [mulSameKind]
  split_ifs with heq
  · subst heq
    simp
  · cases a with
    | none =>
      cases b with
      | none => exact False.elim (heq rfl)
      | some _ => simp at h
    | some i =>
      cases b with
      | none => simp at h
      | some j =>
        have hij : i ≠ j := fun hij ↦ heq (congrArg some hij)
        simp [grigBCD_mul_of_ne hij]

private lemma length_mulSameKind_le (a b : GrigGen) : (mulSameKind a b).length ≤ 1 := by
  dsimp only [mulSameKind]
  split_ifs with heq
  · simp
  · cases a <;> cases b <;> simp

private lemma hasTwoPowOrder_evalGrigWord_of_isAlt (w : List GrigGen) (hw : IsAlt w) :
    HasTwoPowOrder (evalGrigWord w) := by
  suffices ∀ n : ℕ, ∀ u : List GrigGen, IsAlt u → u.length = n →
      HasTwoPowOrder (evalGrigWord u) from
    this w.length w hw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu hlen
    subst hlen
    rcases u with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [sq]⟩
    · rcases Nat.even_or_odd (x :: y :: rest).length with hev | hodd
      · have reduceToPairs : ∃ xs : List (Fin 3),
            2 * xs.length = (x :: y :: rest).length ∧
              (HasTwoPowOrder (evalPairs xs) →
                HasTwoPowOrder (evalGrigWord (x :: y :: rest))) := by
          cases x with
          | none =>
            obtain ⟨xs, hxs⟩ := exists_pairsWord_of_isAlt hu hev (fun _ ↦ rfl)
            refine ⟨xs, ?_, fun h ↦ hxs ▸ h⟩
            rw [hxs, length_pairsWord]
          | some i =>
            let rot := (y :: rest) ++ [some i]
            have hlastNe : ((some i :: y :: rest).head (List.cons_ne_nil _ _)).isNone ≠
                ((some i :: y :: rest).getLast (List.cons_ne_nil _ _)).isNone :=
              (isNone_head_last_of_isAlt (List.cons_ne_nil _ _) hu).2 hev
            have hrotAlt : IsAlt rot := by
              refine isAlt_snoc hu.2 (some i) fun _ ↦ ?_
              exact hlastNe.symm
            have hrotEv : Even rot.length := by simpa [rot] using hev
            have hyNone : y = none := by
              cases y with
              | none => rfl
              | some _ => exact False.elim (hu.1 rfl)
            obtain ⟨xs, hxs⟩ := exists_pairsWord_of_isAlt hrotAlt hrotEv (by simp [rot, hyNone])
            refine ⟨xs, ?_, fun h ↦ ?_⟩
            · have hl : rot.length = (some i :: y :: rest).length := by simp [rot]
              rw [← hl, hxs, length_pairsWord]
            · have hrotEq : evalGrigWord rot = evalPairs xs := by rw [hxs]; rfl
              have hmul : evalGrigWord (some i :: y :: rest) =
                  evalGrigWord [some i] * evalGrigWord (y :: rest) := by simp
              rw [hmul, hasTwoPowOrder_mul_comm, ← evalGrigWord_append]
              exact hrotEq ▸ h
        obtain ⟨xs, hxsLen, hxsImp⟩ := reduceToPairs
        apply hxsImp
        have hxsNe : xs ≠ [] := by
          intro hnil
          simp [hnil] at hxsLen
        rcases Nat.even_or_odd xs.length with hevXS | hoddXS
        · rcases evalPairs_mem_stab_and_branch xs hevXS with ⟨hS, hbr⟩
          have hxsPos : 0 < xs.length := List.length_pos_of_ne_nil hxsNe
          refine hasTwoPowOrder_of_mem_stab ⟨evalPairs xs, hS⟩ ?_ ?_
          · rw [hbr false, ← evalGrigWord_reduceWord]
            let w₀ := reduceWord (branchWord false xs)
            have hw₀le : w₀.length ≤ xs.length :=
              (length_reduceWord_le _).trans (length_branchWord_le false xs)
            exact ih w₀.length (by omega) w₀ (isAlt_reduceWord _) rfl
          · rw [hbr true, ← evalGrigWord_reduceWord]
            let w₁ := reduceWord (branchWord true xs)
            have hw₁le : w₁.length ≤ xs.length :=
              (length_reduceWord_le _).trans (length_branchWord_le true xs)
            exact ih w₁.length (by omega) w₁ (isAlt_reduceWord _) rfl
        · have ihPairs : ∀ zs : List (Fin 3), 2 * zs.length = 2 * xs.length →
              ∀ v : List GrigGen, IsAlt v → v.length < 2 * zs.length →
                HasTwoPowOrder (evalGrigWord v) :=
            fun zs hzs v hv hvlen ↦ ih v.length (by omega) v hv rfl
          by_cases h2 : (2 : Fin 3) ∈ xs
          · exact hasTwoPowOrder_evalPairs_of_mem_two hoddXS h2 (ihPairs xs rfl)
          · let zs := oddStep (xs ++ xs)
            have hzsLen : zs.length = xs.length := by
              have h2z : 2 * zs.length = (xs ++ xs).length :=
                length_oddStep_of_even (ys := xs ++ xs) ⟨xs.length, by simp⟩
              rw [List.length_append] at h2z
              omega
            have hoddZS : Odd zs.length := hzsLen ▸ hoddXS
            apply hasTwoPowOrder_evalPairs_of_oddStep hoddXS h2
            by_cases h2z : (2 : Fin 3) ∈ zs
            · exact hasTwoPowOrder_evalPairs_of_mem_two hoddZS h2z (ihPairs zs (by omega))
            · have h1z : (1 : Fin 3) ∈ zs ∨ (1 : Fin 3) ∈ xs := by
                by_cases h1 : (1 : Fin 3) ∈ xs
                · exact Or.inr h1
                · left
                  have hheadMem : xs.head hxsNe ∈ xs := List.head_mem hxsNe
                  have h0 : xs.head hxsNe = 0 := by
                    generalize xs.head hxsNe = c at hheadMem
                    fin_cases c
                    · rfl
                    · exact False.elim (h1 hheadMem)
                    · exact False.elim (h2 hheadMem)
                  have h0mem : (0 : Fin 3) ∈ xs := h0 ▸ hheadMem
                  exact succ_mem_oddStep_double hoddXS h0mem
              rcases h1z with h1z | h1x
              · let ws := oddStep (zs ++ zs)
                have hwsLen : ws.length = zs.length := by
                  have h2w : 2 * ws.length = (zs ++ zs).length :=
                    length_oddStep_of_even (ys := zs ++ zs) ⟨zs.length, by simp⟩
                  rw [List.length_append] at h2w
                  omega
                have h2w : (2 : Fin 3) ∈ ws := succ_mem_oddStep_double hoddZS h1z
                exact hasTwoPowOrder_evalPairs_of_oddStep hoddZS h2z
                  (hasTwoPowOrder_evalPairs_of_mem_two (hwsLen ▸ hoddZS) h2w
                    (ihPairs ws (by omega)))
              · exact False.elim (h2z (succ_mem_oddStep_double hoddXS h1x))
      · have hne : y :: rest ≠ [] := List.cons_ne_nil y rest
        let mid := (y :: rest).dropLast
        let last := (y :: rest).getLast hne
        have hsplit : y :: rest = mid ++ [last] := (List.dropLast_append_getLast hne).symm
        have hisNone : x.isNone = last.isNone :=
          (isNone_head_last_of_isAlt (List.cons_ne_nil x _) hu).1 hodd
        let tail2 := mulSameKind last x
        have htailEval : evalGrigGen last * evalGrigGen x = evalGrigWord tail2 :=
          evalGrigWord_mulSameKind hisNone.symm
        have htailLen : tail2.length ≤ 1 := length_mulSameKind_le last x
        have hmidLen : mid.length + 1 = (y :: rest).length := by
          have := congrArg List.length hsplit
          simpa using this.symm
        have heval : HasTwoPowOrder (evalGrigWord (mid ++ tail2)) →
            HasTwoPowOrder (evalGrigWord (x :: y :: rest)) := by
          intro h
          have hmul : evalGrigWord (x :: y :: rest) =
              evalGrigGen x * evalGrigWord (y :: rest) := evalGrigWord_cons x (y :: rest)
          rw [hmul, hasTwoPowOrder_mul_comm, hsplit, evalGrigWord_append, mul_assoc]
          have hlast : evalGrigWord [last] * evalGrigGen x = evalGrigWord tail2 := by
            simpa using htailEval
          rwa [hlast, ← evalGrigWord_append]
        apply heval
        rw [← evalGrigWord_reduceWord]
        refine ih _ ?_ _ (isAlt_reduceWord _) rfl
        have hred := length_reduceWord_le (mid ++ tail2)
        rw [List.length_append] at hred
        simp only [List.length_cons] at hmidLen ⊢
        omega

/-! ### 3. 2-power torsion, non-local-finiteness, and universe-polymorphic witness -/

/-- Every element of `GrigorchukGroup` has order dividing a power of $2$. -/
theorem exists_pow_two_pow_eq_one_grigorchukGroup (g : GrigorchukGroup) :
    ∃ k : ℕ, g ^ (2 ^ k) = 1 := by
  obtain ⟨w, hw⟩ := exists_evalGrigWord_eq g.2
  obtain ⟨k, hk⟩ := hasTwoPowOrder_evalGrigWord_of_isAlt (reduceWord w) (isAlt_reduceWord w)
  refine ⟨k, Subtype.ext ?_⟩
  change g.1 ^ (2 ^ k) = 1
  rwa [← hw, ← evalGrigWord_reduceWord]

/-- `GrigorchukGroup` is a torsion (periodic) group: every element has finite order. -/
theorem isMulTorsion_grigorchukGroup : IsMulTorsion GrigorchukGroup := fun g ↦ by
  obtain ⟨k, hk⟩ := exists_pow_two_pow_eq_one_grigorchukGroup g
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2 ^ k, by positivity, hk⟩

/-- `GrigorchukGroup` is not locally finite, since it is finitely generated and infinite. -/
theorem not_isLocallyFinite_grigorchukGroup :
    ¬ TauCeti.Group.IsLocallyFinite GrigorchukGroup := by
  rw [TauCeti.Group.isLocallyFinite_iff_forall_fg]
  push Not
  refine ⟨⊤, ?_, Infinite.of_injective Subgroup.topEquiv.symm Subgroup.topEquiv.symm.injective⟩
  exact Group.fg_of_surjective (f := Subgroup.topEquiv.symm.toMonoidHom)
    (by simpa using Subgroup.topEquiv.symm.surjective)

universe u in
/-- Witness under standard Lean axioms of a finitely generated, countable, infinite torsion group
in any universe `Type u` (which is consequently not locally finite). -/
theorem exists_fg_countable_infinite_isMulTorsion_group :
    ∃ (G : Type u) (_ : Group G),
      Group.FG G ∧ Countable G ∧ Infinite G ∧ IsMulTorsion G ∧
        ¬ TauCeti.Group.IsLocallyFinite G := by
  let e : ULift.{u} GrigorchukGroup ≃* GrigorchukGroup := MulEquiv.ulift
  have hfg : Group.FG (ULift.{u} GrigorchukGroup) :=
    Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have hinf : Infinite (ULift.{u} GrigorchukGroup) :=
    Infinite.of_injective e.symm e.symm.injective
  have htor : IsMulTorsion (ULift.{u} GrigorchukGroup) := fun g ↦ by
    obtain ⟨k, hk⟩ := exists_pow_two_pow_eq_one_grigorchukGroup (e g)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2 ^ k, by positivity, e.injective ?_⟩
    rw [map_pow, hk, map_one]
  have hnlf : ¬ TauCeti.Group.IsLocallyFinite (ULift.{u} GrigorchukGroup) := by
    rw [TauCeti.Group.isLocallyFinite_iff_forall_fg]
    push Not
    refine ⟨⊤, ?_, Infinite.of_injective Subgroup.topEquiv.symm Subgroup.topEquiv.symm.injective⟩
    exact Group.fg_of_surjective (f := Subgroup.topEquiv.symm.toMonoidHom)
      (by simpa using Subgroup.topEquiv.symm.surjective)
  exact ⟨ULift.{u} GrigorchukGroup, inferInstance, hfg, inferInstance, hinf, htor, hnlf⟩

end Papers.arxiv_2304_07582
